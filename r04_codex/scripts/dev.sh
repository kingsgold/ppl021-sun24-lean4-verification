#!/usr/bin/env bash
# Run the complete cold replay in the original fleet reservation.
set -euo pipefail
exec taskset -c "${BUILD_CPU:-46}" python3 -B scripts/audit.py
