#!/usr/bin/env bash
# Export proof data from Lean, then compute all metrics and tables.
set -euo pipefail
cd "$(dirname "$0")/.."
lake env lean ProofDist/RunExport.lean 2>&1 | tee export_log.txt
python3 analysis/lean_study.py
python3 analysis/independence_check.py
python3 analysis/spearman_roles.py
python3 analysis/cross_theorem.py
python3 analysis/make_radar.py && python3 analysis/make_radar.py --vertical || echo "(radar figure skipped: needs matplotlib)"
(cd paper && latexmk -pdf -interaction=nonstopmode main.tex >/dev/null && echo "paper/main.pdf rebuilt")
