# Quicr verification

Bounded Quint models and TLC cases for the Quicr projects.

## Draft and wire profiles

- [libquicr](libquicr/README.md)
- [moq-fabric](moq-fabric/README.md)
- [LAPS](laps/README.md)
- [Moat](moat/README.md)
- [cat-token](cat-token/README.md)
- [Catapult](catapult/README.md)
- [moq-web](moq-web/README.md)

## Run the suite

Use `just`, Node.js with npm, uv, and Java 21 or newer on your `PATH`. uv selects the Python version in [`.python-version`](.python-version). The runner supports Python 3.14 or newer.

```sh
npm install --prefix .local/quint @informalsystems/quint@0.35.0
just verify
just check
```

`just verify` runs the named Quint tests with the Rust evaluator and checks the models with TLC. For model checking, Quint uses Apalache to compile the models to TLA+, and the runner invokes TLC to check them. Both Apalache and TLC run on Java.

Quint downloads the Rust evaluator and the Apalache bundle that includes TLC on first use. The [toolchain lock](toolchain-lock.json) records the Quint and Apalache versions and the JAR checksum.

Use `just verify --project libquicr` or `just verify --component lifecycle` to run a subset. Test logs go to `results/quint/`.

`just check` runs the Python unit tests, Ruff formatting and lint checks, and strict Pyrefly.
