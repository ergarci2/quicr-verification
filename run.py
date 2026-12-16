"""Run named Quint tests and exhaustively check the declared cases with TLC."""

from __future__ import annotations

import argparse
import hashlib
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
from collections.abc import Iterator
from pathlib import Path
from typing import NamedTuple, NotRequired, TypedDict, cast

SUITE_ROOT = Path(__file__).resolve().parent
TOOLCHAIN_LOCK: dict[str, dict[str, str]] = json.loads(
    (SUITE_ROOT / "toolchain-lock.json").read_text(encoding="utf-8")
)
QUINT_VERSION = TOOLCHAIN_LOCK["quint"]["version"]
APALACHE_VERSION = TOOLCHAIN_LOCK["quint"]["apalache_version"]
APALACHE_JAR_SHA256 = TOOLCHAIN_LOCK["quint"]["apalache_jar_sha256"]
NO_FAIR_EXECUTION = "q_noFairExecution"
TLC_INITIAL_STATES = re.compile(
    r"^Finished computing initial states: ([0-9,]+) distinct states? generated\b",
    re.MULTILINE,
)
TLC_INVARIANT_VIOLATION = re.compile(
    r"^Error: Invariant (\w+) is violated(?:\.| by the initial state:)$",
    re.MULTILINE,
)
TLC_TEMPORAL_VIOLATION = re.compile(
    r"^Error: Temporal property (\w+) was violated\.$", re.MULTILINE
)
TLC_CONFIG_TOKEN = re.compile(r'\\\*[^\n]*|\(\*|"(?:\\.|[^"\\])*"|\w+|\S')
TLC_BLOCK_COMMENT_BOUNDARY = re.compile(r"\(\*|\*\)")
TLC_PROPERTY_DIRECTIVES = {"PROPERTY", "PROPERTIES"}
TLC_CHECK_DIRECTIVES = TLC_PROPERTY_DIRECTIVES | {
    "INVARIANT",
    "INVARIANTS",
    "POSTCONDITION",
    "POSTCONDITIONS",
    "_POSSIBLE",
}
TLC_CONFIG_DIRECTIVES = TLC_CHECK_DIRECTIVES | {
    "SPECIFICATION",
    "INIT",
    "NEXT",
    "CONSTANT",
    "CONSTANTS",
    "CONSTRAINT",
    "CONSTRAINTS",
    "ACTION_CONSTRAINT",
    "ACTION_CONSTRAINTS",
    "CHECK_DEADLOCK",
    "VIEW",
    "SYMMETRY",
    "ALIAS",
    "_PERIODIC",
    "_RL_REWARD",
}


class RunnerArgs(argparse.Namespace):
    quint: str
    jar: Path | None
    project: str | None
    component: str | None
    output_dir: Path
    timeout: int


class Case(TypedDict):
    name: str
    module: str
    config: str
    expect: str
    invariant: NotRequired[str]


class NamedTest(TypedDict):
    module: str
    name: str


class CompiledModel(NamedTuple):
    path: Path
    fair_configs: frozenset[Path]


def parse_args() -> RunnerArgs:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--quint", default="quint", help="Path to the Quint CLI")
    parser.add_argument(
        "--jar", type=Path, help="Path to the pinned Apalache JAR with TLC"
    )
    parser.add_argument("--project", help="Run one project directory")
    parser.add_argument("--component", help="Run components with this directory name")
    parser.add_argument(
        "--output-dir", type=Path, default=SUITE_ROOT / "results" / "quint"
    )
    parser.add_argument(
        "--timeout",
        type=int,
        default=120,
        help="Seconds per TLC case or Quint command (scaled by test count for a test module)",
    )
    return parser.parse_args(namespace=RunnerArgs())


def find_manifests(project: str | None, component: str | None) -> list[Path]:
    return [
        path
        for path in sorted(SUITE_ROOT.glob("*/*/cases.json"))
        if (project is None or path.parent.parent.name == project)
        and (component is None or path.parent.name == component)
    ]


def check_quint_version(args: RunnerArgs) -> None:
    result = subprocess.run(
        [args.quint, "--version"],
        capture_output=True,
        text=True,
        timeout=args.timeout,
        check=True,
    )
    version = result.stdout.strip()
    if version != QUINT_VERSION:
        raise ValueError(
            f"Quint CLI at {args.quint} reports version {version!r}. "
            f"Expected {QUINT_VERSION}."
        )


def apalache_jar_path(args: RunnerArgs) -> Path:
    quint_home = Path(os.environ.get("QUINT_HOME", Path.home() / ".quint"))
    return (
        args.jar
        or quint_home
        / f"apalache-dist-{APALACHE_VERSION}"
        / "apalache/lib/apalache.jar"
    ).resolve()


def check_apalache_jar(jar: Path) -> None:
    if not jar.is_file():
        raise FileNotFoundError(
            f"Apalache jar not found at {jar}. Use --jar to specify its path."
        )
    with jar.open("rb") as bundle:
        digest = hashlib.file_digest(bundle, "sha256").hexdigest()
    if digest != APALACHE_JAR_SHA256:
        raise ValueError(
            f"Apalache JAR at {jar} has SHA-256 {digest}. "
            f"Expected {APALACHE_JAR_SHA256}."
        )


def resolve_case_file(component: Path, value: str) -> Path:
    for directory in (component, SUITE_ROOT):
        path = directory / value
        if path.is_file():
            return path.resolve()
    raise FileNotFoundError(f"Case file not found: {value}")


def load_cases(manifest: Path) -> list[Case]:
    cases = json.loads(manifest.read_text(encoding="utf-8"))
    if not isinstance(cases, list):
        raise TypeError(f"Expected a case list in {manifest}")
    cases = cast("list[Case]", cases)
    names: set[str] = set()
    for case in cases:
        name = case["name"]
        if name in names:
            raise ValueError(f"Duplicate case name {name!r} in {manifest}")
        names.add(name)
    return cases


def load_named_tests(manifest: Path) -> list[NamedTest]:
    if not manifest.is_file():
        return []
    tests = json.loads(manifest.read_text(encoding="utf-8"))
    if not isinstance(tests, list):
        raise TypeError(f"Expected a named test list in {manifest}")
    return cast("list[NamedTest]", tests)


def declared_test_names(module: Path, args: RunnerArgs) -> set[str]:
    with tempfile.TemporaryDirectory(prefix="quicr-test-") as scratch:
        ir = Path(scratch) / "module.json"
        subprocess.run(
            [args.quint, "parse", str(module), "--out", str(ir)],
            cwd=module.parent,
            timeout=args.timeout,
            check=True,
        )
        parsed = json.loads(ir.read_text(encoding="utf-8"))

    for declaration_module in parsed["modules"]:
        if declaration_module["name"] == module.stem:
            return {
                declaration["name"]
                for declaration in declaration_module["declarations"]
                if declaration.get("qualifier") == "run"
            }
    raise ValueError(f"Quint did not find module {module.stem} in {module}")


def run_named_tests(manifests: list[Path], args: RunnerArgs) -> bool:
    passed = True
    for manifest in manifests:
        component = manifest.parent
        test_manifest = component / "tests.json"
        registered: dict[Path, set[str]] = {}
        for test in load_named_tests(test_manifest):
            module = resolve_case_file(component, test["module"])
            registered.setdefault(module, set()).add(test["name"])
        for module in sorted(component.glob("*Test.qnt")):
            if module.resolve() not in registered:
                print(
                    f"Missing named tests for {module.relative_to(SUITE_ROOT)} "
                    f"in {test_manifest.relative_to(SUITE_ROOT)}.",
                    file=sys.stderr,
                )
                passed = False
        for module, names in registered.items():
            declared = declared_test_names(module, args)
            if declared != names:
                print(
                    f"Named test mismatch for {module.relative_to(SUITE_ROOT)} "
                    f"in {test_manifest.relative_to(SUITE_ROOT)} "
                    f"(unlisted: {', '.join(sorted(declared - names)) or 'none'}, "
                    f"undeclared: {', '.join(sorted(names - declared)) or 'none'}).",
                    file=sys.stderr,
                )
                passed = False
            module_path = module.relative_to(SUITE_ROOT)
            print(f"Running Quint tests in {module_path}", flush=True)
            alternatives = "|".join(re.escape(name) for name in sorted(names))
            timeout = args.timeout * len(names)
            try:
                result = subprocess.run(
                    [
                        args.quint,
                        "test",
                        "--backend=typescript",
                        "--match",
                        f"^(?:{alternatives})$",
                        str(module),
                    ],
                    cwd=module.parent,
                    timeout=timeout,
                    check=False,
                )
            except subprocess.TimeoutExpired:
                print(
                    f"Quint tests in {module_path} timed out after {timeout} seconds "
                    f"({', '.join(sorted(names))}).",
                    file=sys.stderr,
                )
                passed = False
            else:
                if result.returncode != 0:
                    passed = False
    return passed


def tlc_config_tokens(config: str) -> Iterator[re.Match[str]]:
    offset = 0
    while token := TLC_CONFIG_TOKEN.search(config, offset):
        offset = token.end()
        if token[0] == "(*":
            depth = 1
            for boundary in TLC_BLOCK_COMMENT_BOUNDARY.finditer(config, offset):
                depth += 1 if boundary[0] == "(*" else -1
                if depth == 0:
                    offset = boundary.end()
                    break
            else:
                break
        elif not token[0].startswith(r"\*"):
            yield token


def fair_execution_config(config: str) -> str | None:
    sections = [
        token
        for token in tlc_config_tokens(config)
        if token[0] in TLC_CONFIG_DIRECTIVES
    ]
    if not any(section[0] in TLC_PROPERTY_DIRECTIVES for section in sections):
        return None

    # Keep the behavior specification and its inputs. Checking only <>FALSE
    # lets TLC reach the liveness check even for cases that violate an invariant.
    parts = [config[: sections[0].start()]]
    ends = [section.start() for section in sections[1:]] + [len(config)]
    for section, end in zip(sections, ends, strict=True):
        if section[0] not in TLC_CHECK_DIRECTIVES:
            parts.append(config[section.start() : end])
    parts.append(f"\nPROPERTY {NO_FAIR_EXECUTION}\n")
    return "".join(parts)


def compile_model(
    model: Path, configs: list[Path], directory: Path, args: RunnerArgs
) -> CompiledModel:
    if model.suffix != ".qnt":
        raise ValueError(f"Expected a Quint model: {model}")
    result = subprocess.run(
        [
            args.quint,
            "compile",
            str(model),
            "--target=tlaplus",
            "--apalache-version",
            APALACHE_VERSION,
        ],
        cwd=directory,
        capture_output=True,
        text=True,
        timeout=args.timeout,
        check=False,
    )
    # Compiler progress can share stdout with the generated TLA+ module.
    translated = re.search(
        rf"(^-+ MODULE {re.escape(model.stem)} -+\n.*?)\n(=+)$",
        result.stdout,
        flags=re.MULTILINE | re.DOTALL,
    )
    if result.returncode != 0 or translated is None:
        raise ValueError(
            f"Quint could not compile {model}:\n{result.stdout}{result.stderr}"
        )

    body, footer = translated.groups()
    # Read the names TLC sees. Apalache annotates declarations with type comments
    # and the compiler flattens imported variables into this module.
    variables = []
    for declaration in re.findall(
        r"^VARIABLES?\b(.*(?:\n[ \t].*)*)", body, flags=re.MULTILINE
    ):
        names = re.sub(r"\(\*.*?\*\)", "", declaration, flags=re.DOTALL)
        identifiers = [name.strip() for name in names.split(",")]
        if not all(re.fullmatch(r"[A-Za-z_]\w*", name) for name in identifiers):
            raise ValueError(
                f"Invalid TLA+ variable declaration in {model}: {declaration}"
            )
        variables.extend(identifiers)

    source = model.read_text(encoding="utf-8")
    configs_by_spec: dict[str, list[Path]] = {}
    for config in configs:
        tokens = tlc_config_tokens(config.read_text(encoding="utf-8"))
        if not any(token[0] == "SPECIFICATION" for token in tokens):
            raise ValueError(f"Missing SPECIFICATION directive in {config}")
        name = next(tokens, None)
        if name is None or not re.fullmatch(r"[A-Za-z_]\w*", name[0]):
            raise ValueError(f"Invalid SPECIFICATION name in {config}")
        configs_by_spec.setdefault(name[0], []).append(config)

    # Quint compiles init separately from transition and temporal operators.
    # Build TLC's behavior formulas from those operators, including stuttering.
    # A case's selected specification can add fairness via <Spec>Fairness.
    variables_tuple = f"<<{', '.join(variables)}>>"
    definitions = [f"{NO_FAIR_EXECUTION} == <>FALSE"]
    fair_configs: set[Path] = set()
    for name in sorted(configs_by_spec):
        fairness = f"{name}Fairness"
        spec = rf"{name} == q_init /\ [][q_step]_{variables_tuple}"
        if re.search(rf"^[ \t]*temporal {fairness} =", source, flags=re.MULTILINE):
            spec += f" /\\ {fairness}"
            fair_configs.update(configs_by_spec[name])
        elif name != "Spec":
            raise ValueError(f"Missing Quint fairness definition {fairness} in {model}")
        definitions.append(spec)

    compiled = directory / f"{model.stem}.tla"
    compiled.write_text("\n".join([body, *definitions, footer, ""]), encoding="utf-8")
    return CompiledModel(compiled, frozenset(fair_configs))


def run_tlc(
    module: Path, config: Path, jar: Path, timeout: int
) -> tuple[int | None, str]:
    # TLC's -deadlock flag disables deadlock checking for these finite scenarios.
    command = [
        "java",
        "-XX:+UseParallelGC",
        "-cp",
        str(jar),
        "tlc2.TLC",
        "-workers",
        "1",
        "-deadlock",
    ]

    with tempfile.TemporaryDirectory(prefix="quicr-tlc-") as metadata_dir:
        command.extend(["-metadir", metadata_dir, "-config", str(config), module.name])
        try:
            result = subprocess.run(
                command,
                cwd=module.parent,
                stdout=subprocess.PIPE,
                stderr=subprocess.STDOUT,
                text=True,
                timeout=timeout,
                check=False,
            )
            return result.returncode, result.stdout
        except subprocess.TimeoutExpired as error:
            partial_output = error.stdout
            if isinstance(partial_output, bytes):
                partial_output = partial_output.decode(errors="replace")
            return None, (
                partial_output or ""
            ) + f"\nTLC timed out after {timeout} seconds.\n"


def run_case(
    case: Case,
    component: Path,
    module: CompiledModel,
    config: Path,
    jar: Path,
    output_dir: Path,
    timeout: int,
) -> bool:
    name = case["name"]
    if not re.fullmatch(r"[A-Za-z][A-Za-z0-9_-]*", name):
        raise ValueError(f"Invalid case name: {name}")

    returncode, output = run_tlc(module.path, config, jar, timeout)
    log_path = output_dir / component / f"{name}.txt"
    log_path.parent.mkdir(parents=True, exist_ok=True)
    log_path.write_text(output, encoding="utf-8")

    expectation = case["expect"]
    if expectation == "pass":
        passed = returncode == 0 and "No error has been found" in output
        if passed:
            initial_states = TLC_INITIAL_STATES.search(output)
            passed = (
                initial_states is not None
                and int(initial_states[1].replace(",", "")) > 0
            )
            if not passed:
                expectation = "pass requires a positive initial-state count"
    elif expectation == "violation":
        invariant = case.get("invariant")
        if invariant is None:
            raise ValueError(f"Missing expected invariant for {name}")
        violation = TLC_INVARIANT_VIOLATION.search(output)
        passed = (
            returncode == 12 and violation is not None and violation[1] == invariant
        )
    else:
        raise ValueError(f"Invalid expectation for {name}: {expectation}")

    if (
        passed
        and config in module.fair_configs
        and (probe_config := fair_execution_config(config.read_text(encoding="utf-8")))
        is not None
    ):
        with tempfile.TemporaryDirectory(prefix="quicr-tlc-fair-") as scratch:
            probe = Path(scratch) / "FairExecution.cfg"
            probe.write_text(probe_config, encoding="utf-8")
            returncode, output = run_tlc(module.path, probe, jar, timeout)
        probe_log = log_path.parent / "fair-executions" / log_path.name
        probe_log.parent.mkdir(exist_ok=True)
        probe_log.write_text(output, encoding="utf-8")
        witness = TLC_TEMPORAL_VIOLATION.search(output)
        passed = (
            returncode == 13 and witness is not None and witness[1] == NO_FAIR_EXECUTION
        )
        if not passed:
            log_path = probe_log
            expectation = (
                "no fair execution"
                if returncode == 0 and "No error has been found" in output
                else "fair execution check failed"
            )

    outcome = "PASS" if passed else "FAIL"
    print(f"{outcome} {component.as_posix()}/{name} ({expectation})")
    if not passed:
        print(f"  TLC output: {log_path}")
    return passed


def main() -> int:
    args = parse_args()
    executable = shutil.which(args.quint)
    if executable is None:
        raise FileNotFoundError(
            f"Quint CLI not found: {args.quint}. Use --quint to specify its path."
        )
    args.quint = str(Path(executable).resolve())
    check_quint_version(args)
    components = find_manifests(args.project, args.component)
    if not components:
        raise ValueError("No matching component manifests found")

    cases: list[tuple[Case, Path, Path, Path]] = []
    configs_by_model: dict[Path, list[Path]] = {}
    for manifest in components:
        component = manifest.parent
        for case in load_cases(manifest):
            model = resolve_case_file(component, case["module"])
            config = resolve_case_file(component, case["config"])
            if model.parent != config.parent:
                raise ValueError(
                    f"Model and config must share a directory: {case['name']}"
                )
            configs_by_model.setdefault(model, []).append(config)
            cases.append((case, component.relative_to(SUITE_ROOT), model, config))

    jar = apalache_jar_path(args)
    jar_checked = args.jar is not None or jar.exists()
    if jar_checked:
        check_apalache_jar(jar)

    named_tests_passed = run_named_tests(components, args)
    with tempfile.TemporaryDirectory(prefix="quicr-quint-") as scratch:
        compiled = {}
        for model, configs in configs_by_model.items():
            directory = Path(scratch) / model.parent.relative_to(SUITE_ROOT)
            directory.mkdir(parents=True, exist_ok=True)
            compiled[model] = compile_model(model, configs, directory, args)
            # Quint downloads Apalache during the first compilation on a cold cache.
            if not jar_checked:
                check_apalache_jar(jar)
                jar_checked = True
        matched = sum(
            run_case(
                case,
                component,
                compiled[model],
                config,
                jar,
                args.output_dir,
                args.timeout,
            )
            for case, component, model, config in cases
        )

    total = len(cases)
    expected_violations = sum(case["expect"] == "violation" for case, *_ in cases)
    print(
        f"{matched}/{total} cases matched expectations "
        f"({total - expected_violations} no-violation runs, "
        f"{expected_violations} expected counterexamples)"
    )
    return 0 if named_tests_passed and matched == total else 1


if __name__ == "__main__":
    try:
        sys.exit(main())
    except (
        FileNotFoundError,
        subprocess.CalledProcessError,
        subprocess.TimeoutExpired,
        TypeError,
        ValueError,
    ) as error:
        print(error, file=sys.stderr)
        sys.exit(2)
