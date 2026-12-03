#!/usr/bin/env bash
set -euo pipefail

if [[ $# -lt 1 ]]; then
  echo "Usage: $0 <day-number> [input-file]" >&2
  exit 1
fi

DAY="$1"
shift

echo "Building project..."
lake build

echo "Verifying proof for Day ${DAY}..."
lake exe verify "$DAY"

echo "Running verified solver for Day ${DAY}..."
lake exe aoc "$DAY" "$@"
