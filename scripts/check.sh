#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
lake build
for source in ReverseLittlewoodOfford/*.lean ReverseLittlewoodOfford.lean; do
  echo "Elaborating $source"
  lake env lean -DwarningAsError=true "$source"
done
lake env lean scripts/LibraryTypes.lean
lake env lean scripts/Targets.lean
lake env lean scripts/Audit.lean
