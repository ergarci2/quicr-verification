#!/usr/bin/env bash
set -euo pipefail
if [[ "$#" -ne 3 ]]; then
    echo 'Usage: repeat.sh MOQ_WEB_SOURCE PLAYWRIGHT_INSTALL CHROME_BINARY' >&2
    exit 2
fi
cd "$(dirname "$0")"
trial_dir=$(mktemp -d "$PWD/repeat.XXXXXX")
cp wire.mjs server server-cert.pem server-key.pem "$trial_dir/"
cd "$trial_dir"

# Use distinct UDP ports for each mode and retain logs from each trial.
for run in 1 2 3; do
    if WT_PORT=$((45680 + run)) node wire.mjs "$@" >"baseline-${run}.log" 2>&1; then
        echo "Baseline run $run unexpectedly passed" >&2
        exit 1
    fi
    rg -q '^CHROME log BROWSER WEBTRANSPORT ready$' "baseline-${run}.log"
    rg -q '^NATIVE SETUP received$' "baseline-${run}.log"
    awk '
        /^CHROME log TRANSPORT SETUP event bytes 25$/ { setup = NR }
        /^CHROME log BROWSER WEBTRANSPORT ready$/ { connected = NR }
        END { exit !(setup && connected && setup < connected) }
    ' "baseline-${run}.log"
    rg -q '^page.evaluate: Error: Draft 18 SETUP timed out$' "baseline-${run}.log"
    mv net-log.json "baseline-${run}.net.json"
    printf 'Baseline run %s reproduced early SETUP timeout\n' "$run"

    DELAY_READS=1 WT_PORT=$((45690 + run)) node wire.mjs "$@" >"delayed-${run}.log" 2>&1
    rg -q '^BROWSER OBJECT VERIFIED' "delayed-${run}.log"
    mv net-log.json "delayed-${run}.net.json"
    printf 'Delayed-reader run %s verified SETUP, SUBSCRIBE_OK and exact object\n' "$run"
done
printf 'Evidence directory %s\n' "$trial_dir"
