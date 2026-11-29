#!/usr/bin/env bash
# Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
set -euo pipefail
if (( $# > 1 )); then
    echo 'Usage: bash comparator/check.sh [path-to-nanoda-0.4.32]' >&2
    exit 2
fi
configs=(main-comparison.json counterexample-comparison.json single-square.json)
here=$(cd -- "$(dirname -- "$0")" && pwd)
lean_dir="$here/../lean"
scratch=$(mktemp -d)
trap 'rm -rf -- "$scratch"' EXIT
cp -R -- "$lean_dir/Holland" "$lean_dir/Holland.lean" "$lean_dir/lean-toolchain" \
    "$lean_dir/lake-manifest.json" "$scratch/"
cp -- "$here"/*.lean "$here"/*.json "$here/lakefile.toml" "$scratch/"
if (( $# == 1 )); then
    python3 -I - "$1" "$scratch" "${configs[@]}" <<'PY'
import hashlib
import json
import os
from pathlib import Path
import sys

checker = Path(sys.argv[1]).resolve(strict=True)
if not checker.is_file() or not os.access(checker, os.X_OK):
    raise SystemExit(f"Expected an executable checker at {checker}")
print("External nanoda SHA-256", hashlib.sha256(checker.read_bytes()).hexdigest(), flush=True)
for filename in sys.argv[3:]:
    path = Path(sys.argv[2]) / filename
    config = json.loads(path.read_text())
    config["external_kernels"] = {"nanoda": [str(checker)]}
    path.write_text(json.dumps(config, indent=2) + "\n")
PY
fi
cd -- "$scratch"
lake exe cache get
for config in "${configs[@]}"; do
    lake comparator --config="$config"
    lake comparator --config="$config" --paranoid
done
