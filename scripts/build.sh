#!/usr/bin/env bash
# Fetch Mathlib's pre-built cache and compile the proofs; log goes to build_log.txt
set -o pipefail
cd "$(dirname "$0")/.."
lake exe cache get 2>&1 | tail -n 3
lake build 2>&1 | tee build_log.txt
echo "exit status: ${PIPESTATUS[0]}" | tee -a build_log.txt
