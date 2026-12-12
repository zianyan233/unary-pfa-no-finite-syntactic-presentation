#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export PYTHONDONTWRITEBYTECODE=1 PYTHONHASHSEED=0
python3 -c 'import sys; __debug__ or sys.exit("Python assertions disabled"); print("Pure Python with exact rational arithmetic; assertions enabled.")'
python3 exact.py
