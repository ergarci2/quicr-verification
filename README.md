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

Use npm, uv, and Java. The project supports Python 3.14 or newer, and uv selects the version in [`.python-version`](.python-version). The runner checks Quint and the Apalache bundle that supplies TLC against the [toolchain lock](toolchain-lock.json).

```sh
npm install --prefix .local/quint @informalsystems/quint@0.35.0
uv run --locked --no-dev python run.py --quint .local/quint/node_modules/.bin/quint
```

Use `--project libquicr` or `--component lifecycle` to run a subset. Quint downloads the pinned Apalache bundle on first use. Test logs go to `results/quint/`.

## Check the runner

```sh
uv run --locked python -m unittest
uv run --locked ruff format --check
uv run --locked ruff check
uv run --locked pyrefly check
```
