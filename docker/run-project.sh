#!/usr/bin/env bash
set -euo pipefail

SCRIPT_DIR="$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)"

"${SCRIPT_DIR}/run.sh" bash -lc "
  coq_makefile -f _CoqProject -o Makefile
  make
  make -C extraction
"
