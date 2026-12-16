# Replaying the Minkowski billiard proofs

All paths below are relative to the package root. The package uses Lean 4.35.0 and pins Mathlib in `lake-manifest.json`. The tool hashes in `tools.sha256` refer to the executables in the recorded release toolchain's bin directory.

## What the checks cover

* `gate.log` checks the types and axiom dependencies of the original conjunction, the six direct V3 theorems, and the planar boundary estimate. Its input is `MinkowskiBilliardLean/V3/EdgeGate.lean`.
* `audit.log` records the package and Audit build. The protected audit enumerates all declarations in every imported project module, rejects project axioms, checks transitive axiom dependencies, and locates direct proofs by their exact result types. Its 37 explicit dependency prints complement the eight in the gate.
* `roots.txt` contains every named root selected by the audit. The exporter receives each distinct name once and follows all dependencies. The archive includes the full resulting NDJSON. The coverage script checks names of declarations, including members of inductive blocks, rather than counting name-table references as proofs.
* `lake.log`, `leanchecker.log`, `leanchecker-paranoid.log` and `nanoda.log` record the four checks. Each has a matching `.exit` file. Both Lean checkers read the uncompressed export. The stock Rust checker reads those same bytes from standard input with a strict three-axiom allowlist.
* `sources.sha256` covers the source tree, the two copies of the audit, and the build configuration. `inheritance.py` also verifies the previous checkpoint by removing only the exact import and Lake target additions in memory. It never writes to a source file.

## Verify existing evidence

Run from the package root with the evidence directory in place.

```sh
shasum -a 256 -c audit_4k_pass/sources.sha256
shasum -a 256 -c audit_4k_pass/evidence.sha256
python3 audit_4k_pass/inheritance.py
python3 audit_4k_pass/verify.py
gzip -dc audit_4k_pass/project.ndjson.gz > .v3/project.ndjson
shasum -a 256 -c audit_4k_pass/export.sha256
python3 audit_4k_pass/coverage.py
```

## Repeat the checks

Use a fresh copy of the package to preserve the original logs. The script writes results in its own evidence directory and stops on failure.

```sh
bash audit_4k_pass/check.sh
```

The guarded build starts with the named module. The full package build occurs only once the gate and dependency checks have passed. Export, compression, coverage, and all three export replays use the resulting environment. A different toolchain or host may produce a bytewise different export. Check its own root coverage and replay logs.
