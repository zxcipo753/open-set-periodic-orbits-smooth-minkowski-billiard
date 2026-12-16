#!/usr/bin/env bash
# Run from the package directory. The named gate must pass before the package build.
set -euo pipefail
export PATH="$HOME/.elan/bin:$PATH" LEAN_NUM_THREADS=4
a=audit_4k_pass
run() {
  local name="$1" status=0
  shift
  printf '%s %s\n' "$(date -u +%FT%TZ)" "$*" | tee -a "$a/commands.log"
  "$@" > "$a/$name.log" 2>&1 || status=$?
  echo "$status" > "$a/$name.exit"
  printf '%s %s exit=%s\n' "$(date -u +%FT%TZ)" "$name" "$status" | tee -a "$a/commands.log"
  tail -5 "$a/$name.log"
  return "$status"
}
run integrity shasum -a 256 -c .v3/specs.sha256
run gate lake --wfail build MinkowskiBilliardLean.V3.EdgeGate
run verifyGate python3 "$a/verify.py" gate
run audit lake --wfail build MinkowskiBilliardLean Audit
run verify python3 "$a/verify.py"
cp .v3/roots.txt .v3/modules.txt .v3/specs.sha256 "$a/"
run lake lake --wfail build
if grep -Ei '(warning|error):' "$a/lake.log"; then exit 1; fi
export LEAN_NUM_THREADS=1
run export lake env python3 "$a/export.py"
shasum -a 256 .v3/project.ndjson > "$a/export.sha256"
gzip -n -c -3 .v3/project.ndjson > "$a/project.ndjson.gz"
run gzip gzip -t "$a/project.ndjson.gz"
run coverage python3 "$a/coverage.py"
run leanchecker lake env leanchecker --from-export .v3/project.ndjson
run leanchecker-paranoid lake env leanchecker-paranoid --from-export .v3/project.ndjson
run nanoda lake env nanoda_bin "$a/nanoda.json" < .v3/project.ndjson
shasum -a 256 -c "$a/export.sha256"
