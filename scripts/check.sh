#!/bin/sh
set -eu
cd "$(dirname "$0")/.."
python3 scripts/check_sources.py
python3 scripts/import_vectors.py --check
lake build
lake build Tests.Regressions
python3 scripts/check_axioms.py
lake exe vectors
cargo run --locked --release --manifest-path reference/Cargo.toml

# Projected checks
lake build Solution.Projected.Submission
lake exe projected2
