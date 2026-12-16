import json
import subprocess
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

from run import (
    NO_FAIR_EXECUTION,
    Case,
    CompiledModel,
    RunnerArgs,
    compile_model,
    fair_execution_config,
    find_manifests,
    load_cases,
    run_case,
    run_named_tests,
)


class ProjectDiscoveryTest(unittest.TestCase):
    def test_selects_project_and_component(self) -> None:
        with (
            tempfile.TemporaryDirectory() as scratch,
            patch("run.SUITE_ROOT", Path(scratch)),
        ):
            root = Path(scratch)
            first = root / "libquicr" / "session" / "cases.json"
            second = root / "moq-web" / "session" / "cases.json"
            third = root / "moq-web" / "transport" / "cases.json"
            legacy = root / "session" / "cases.json"
            for manifest in (first, second, third, legacy):
                manifest.parent.mkdir(parents=True, exist_ok=True)
                manifest.write_text("[]", encoding="utf-8")

            self.assertEqual(find_manifests(None, None), [first, second, third])
            self.assertEqual(find_manifests("moq-web", None), [second, third])
            self.assertEqual(find_manifests(None, "session"), [first, second])
            self.assertEqual(find_manifests("moq-web", "session"), [second])
            self.assertEqual(find_manifests("libquicr", "transport"), [])


class CaseManifestTest(unittest.TestCase):
    def test_rejects_duplicate_case_names(self) -> None:
        case: Case = {
            "name": "shared-name",
            "module": "Model.qnt",
            "config": "First.cfg",
            "expect": "pass",
        }
        with tempfile.TemporaryDirectory() as scratch:
            manifest = Path(scratch) / "cases.json"
            manifest.write_text(
                json.dumps([case, {**case, "config": "Second.cfg"}]),
                encoding="utf-8",
            )
            with self.assertRaisesRegex(
                ValueError, "Duplicate case name 'shared-name'"
            ):
                load_cases(manifest)


class NamedTestManifestTest(unittest.TestCase):
    def test_runs_registered_tests_once_per_module(self) -> None:
        with tempfile.TemporaryDirectory() as scratch:
            root = Path(scratch).resolve()
            module = root / "ExampleTest.qnt"
            module.touch()
            (root / "tests.json").write_text(
                json.dumps(
                    [
                        {"module": module.name, "name": "secondTest"},
                        {"module": module.name, "name": "firstTest"},
                    ]
                ),
                encoding="utf-8",
            )
            with (
                patch("run.SUITE_ROOT", root),
                patch(
                    "run.declared_test_names", return_value={"firstTest", "secondTest"}
                ),
                patch(
                    "run.subprocess.run",
                    return_value=subprocess.CompletedProcess([], 0),
                ) as quint,
                patch("builtins.print"),
            ):
                self.assertTrue(
                    run_named_tests(
                        [root / "cases.json"], RunnerArgs(quint="quint", timeout=10)
                    )
                )
            quint.assert_called_once_with(
                [
                    "quint",
                    "test",
                    "--backend=typescript",
                    "--match",
                    "^(?:firstTest|secondTest)$",
                    str(module),
                ],
                cwd=root,
                timeout=20,
                check=False,
            )

    def test_manifest_must_include_every_run_in_the_test_module(self) -> None:
        with tempfile.TemporaryDirectory() as scratch:
            root = Path(scratch).resolve()
            component = root / "libquicr" / "session"
            component.mkdir(parents=True)
            module = component / "SessionTest.qnt"
            module.touch()
            (component / "tests.json").write_text(
                '[{"module": "SessionTest.qnt", "name": "listedTest"}]',
                encoding="utf-8",
            )

            def quint(
                command: list[str], **_kwargs: object
            ) -> subprocess.CompletedProcess[str]:
                if command[1] == "parse":
                    Path(command[-1]).write_text(
                        """{"modules": [
                            {"name": "Session", "declarations": [
                                {"qualifier": "run", "name": "importedTest"}
                            ]},
                            {"name": "SessionTest", "declarations": [
                                {"qualifier": "val", "name": "helper"},
                                {"qualifier": "run", "name": "listedTest"},
                                {"qualifier": "run", "name": "unlistedRun"}
                            ]}
                        ]}""",
                        encoding="utf-8",
                    )
                return subprocess.CompletedProcess(command, 0)

            with (
                patch("run.SUITE_ROOT", root),
                patch("run.subprocess.run", side_effect=quint),
                patch("builtins.print") as report,
            ):
                self.assertFalse(
                    run_named_tests(
                        [component / "cases.json"],
                        RunnerArgs(quint="quint", timeout=120),
                    )
                )
            self.assertIn(
                "unlisted: unlistedRun, undeclared: none", str(report.call_args_list[0])
            )


def run_case_fixture(directory: Path, case: Case, compiled: CompiledModel) -> bool:
    with patch("builtins.print"):
        return run_case(
            case,
            Path("libquicr/session"),
            compiled,
            directory / case["config"],
            directory / "apalache.jar",
            directory,
            120,
        )


class RunCaseTest(unittest.TestCase):
    def test_violation_matches_tlc_header_and_exit_code(self) -> None:
        case: Case = {
            "name": "expected-violation",
            "module": "Safety.qnt",
            "config": "Safety.cfg",
            "expect": "violation",
            "invariant": "Expected",
        }
        header = "Error: Invariant Expected is violated."
        misleading_trace = (
            "Error: Invariant Actual is violated.\n"
            '/\\ diagnostic = "Invariant Expected is violated"'
        )
        with tempfile.TemporaryDirectory() as scratch:
            directory = Path(scratch)
            for result, expected in [
                ((12, header), True),
                (
                    (12, "Error: Invariant Expected is violated by the initial state:"),
                    True,
                ),
                ((12, misleading_trace), False),
                ((0, header), False),
            ]:
                with (
                    self.subTest(result=result),
                    patch("run.run_tlc", return_value=result),
                ):
                    self.assertEqual(
                        run_case_fixture(
                            directory,
                            case,
                            CompiledModel(directory / "Safety.tla", frozenset()),
                        ),
                        expected,
                    )

    def test_success_requires_at_least_one_initial_state(self) -> None:
        case: Case = {
            "name": "initial-states",
            "module": "InitialStates.qnt",
            "config": "InitialStates.cfg",
            "expect": "pass",
        }
        with tempfile.TemporaryDirectory() as scratch:
            directory = Path(scratch)
            for initial_report, expected in [
                ("0 distinct states generated", False),
                ("1 distinct state generated", True),
                ("1,234 distinct states generated", True),
                ("", False),
            ]:
                initial_line = (
                    f"Finished computing initial states: {initial_report} at 2026-01-01.\n"
                    if initial_report
                    else ""
                )
                with (
                    self.subTest(initial_report=initial_report),
                    patch(
                        "run.run_tlc",
                        return_value=(0, initial_line + "No error has been found"),
                    ),
                ):
                    self.assertEqual(
                        run_case_fixture(
                            directory,
                            case,
                            CompiledModel(directory / "InitialStates.tla", frozenset()),
                        ),
                        expected,
                    )


class CompileModelTest(unittest.TestCase):
    def test_stuttering_tuple_includes_imported_variables(self) -> None:
        # Apalache flattens the imported variable and emits its own declaration.
        translation = r"""---- MODULE ImportedState ----
VARIABLE
  (*
    @type: Bool;
  *)
  local

VARIABLE
  (*
    @type: Int;
  *)
  clock_ticks

q_init == local = FALSE /\ clock_ticks = 0
q_step == local' = TRUE /\ clock_ticks' = clock_ticks + 1
====
"""
        result = subprocess.CompletedProcess(
            ["quint", "compile"], 0, stdout=translation, stderr=""
        )
        with tempfile.TemporaryDirectory() as scratch:
            directory = Path(scratch)
            (directory / "Clock.qnt").write_text(
                """module Clock {
  var ticks: int
  action init = ticks' = 0
  action step = ticks' = ticks + 1
}
""",
                encoding="utf-8",
            )
            model = directory / "ImportedState.qnt"
            model.write_text(
                """module ImportedState {
  import Clock as clock from "./Clock"
  var local : bool
  action init = all { clock::init, local' = false }
  action step = all { clock::step, local' = true }
}
""",
                encoding="utf-8",
            )
            config = model.with_suffix(".cfg")
            config.write_text("SPECIFICATION Spec\n", encoding="utf-8")
            args = RunnerArgs(quint="quint", timeout=120)

            with patch("run.subprocess.run", return_value=result):
                compiled = compile_model(model, [config], directory, args)

            self.assertIn(
                r"Spec == q_init /\ [][q_step]_<<local, clock_ticks>>",
                compiled.path.read_text(encoding="utf-8").splitlines(),
            )


class FairExecutionConfigTest(unittest.TestCase):
    def test_probe_preserves_specification_and_inputs(self) -> None:
        config = r"""SPECIFICATION FairSpec
CONSTANTS Limit = 2
          Mode = "PROPERTY"
INVARIANT TypeOK
INVARIANTS
  Safety
  NoLoss
PROPERTY EventuallyDone
PROPERTIES
  EventuallyClosed
  EventuallyDrained
CONSTRAINT Bounded
ACTION_CONSTRAINT ValidStep
CHECK_DEADLOCK FALSE
"""
        self.assertEqual(
            fair_execution_config(config),
            """SPECIFICATION FairSpec
CONSTANTS Limit = 2
          Mode = "PROPERTY"
CONSTRAINT Bounded
ACTION_CONSTRAINT ValidStep
CHECK_DEADLOCK FALSE

"""
            f"PROPERTY {NO_FAIR_EXECUTION}\n",
        )

    def test_invariant_only_case_needs_no_probe(self) -> None:
        config = r"""SPECIFICATION Spec
CONSTANT Label = "PROPERTY"
\* PROPERTY EventuallyDone
(* Outer comment (* nested comment *)
   PROPERTIES EventuallyClosed
*)
INVARIANT TypeOK
"""
        self.assertIsNone(fair_execution_config(config))

    def test_temporal_case_skips_probe_when_selected_spec_has_no_fairness(self) -> None:
        with tempfile.TemporaryDirectory() as scratch:
            directory = Path(scratch)
            model = directory / "Progress.qnt"
            model.write_text(
                """module Progress {
  var done: bool
  action init = done' = false
  action step = done' = true
  temporal FairSpecFairness = weakFair(step, done)
  temporal EventuallyDone = eventually(done)
}
""",
                encoding="utf-8",
            )
            config = directory / "plain.cfg"
            fair_config = directory / "fair.cfg"
            config.write_text(
                "SPECIFICATION Spec\nPROPERTY EventuallyDone\n", encoding="utf-8"
            )
            fair_config.write_text(
                r"""(* Previously selected:
SPECIFICATION StaleSpec
(* nested comment: SPECIFICATION AnotherSpec *)
*)
\* SPECIFICATION CommentedSpec
CONSTANT Label = "SPECIFICATION"
SPECIFICATION (* current choice *) FairSpec
PROPERTY EventuallyDone
""",
                encoding="utf-8",
            )
            result = subprocess.CompletedProcess(
                ["quint", "compile"],
                0,
                stdout="---- MODULE Progress ----\nVARIABLE done\n====\n",
                stderr="",
            )
            with patch("run.subprocess.run", return_value=result):
                compiled = compile_model(
                    model,
                    [config, fair_config],
                    directory,
                    RunnerArgs(quint="quint", timeout=120),
                )
            self.assertEqual(compiled.fair_configs, frozenset({fair_config}))

            case: Case = {
                "name": "plain",
                "module": model.name,
                "config": config.name,
                "expect": "pass",
            }
            jar = directory / "apalache.jar"
            with patch(
                "run.run_tlc",
                return_value=(
                    0,
                    (
                        "Finished computing initial states: 1 distinct state generated\n"
                        "No error has been found"
                    ),
                ),
            ) as tlc:
                self.assertTrue(run_case_fixture(directory, case, compiled))
            tlc.assert_called_once_with(compiled.path, config, jar, 120)
            self.assertTrue((directory / "libquicr/session/plain.txt").is_file())

    def test_case_requires_the_fair_execution_counterexample(self) -> None:
        with tempfile.TemporaryDirectory() as scratch:
            directory = Path(scratch)
            config = directory / "Fair.cfg"
            config.write_text(
                "SPECIFICATION Spec\nINVARIANT Safety\nPROPERTY EventuallyDone\n",
                encoding="utf-8",
            )
            case: Case = {
                "name": "fair",
                "module": "Fair.qnt",
                "config": config.name,
                "expect": "violation",
                "invariant": "Safety",
            }
            invariant_violation = (12, "Error: Invariant Safety is violated.")
            header = f"Error: Temporal property {NO_FAIR_EXECUTION} was violated."
            wrong_witness = "Error: Temporal property EventuallyDone was violated."
            misleading_trace = (
                f'{wrong_witness}\n/\\ diagnostic = "Temporal property '
                f'{NO_FAIR_EXECUTION} was violated"'
            )
            for result, expected in [
                ((13, header), True),
                ((0, "No error has been found"), False),
                ((0, header), False),
                ((13, wrong_witness), False),
                ((13, misleading_trace), False),
            ]:
                with (
                    self.subTest(probe_result=result),
                    patch("run.run_tlc", side_effect=[invariant_violation, result]),
                ):
                    self.assertEqual(
                        run_case_fixture(
                            directory,
                            case,
                            CompiledModel(directory / "Fair.tla", frozenset({config})),
                        ),
                        expected,
                    )
