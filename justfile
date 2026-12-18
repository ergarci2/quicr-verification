set positional-arguments

# Run Python unit tests, Ruff, and strict Pyrefly.
check:
    uv run --locked python -m unittest
    uv run --locked ruff format --check
    uv run --locked ruff check
    uv run --locked pyrefly check

# Run named Quint tests and TLC cases.
verify *args:
    uv run --locked --no-dev python run.py --quint .local/quint/node_modules/.bin/quint "$@"
