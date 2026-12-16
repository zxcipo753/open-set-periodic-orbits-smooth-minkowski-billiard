# Formal Verification Summary (Lean 4)

All headline theorems of the manuscript (`V3.theorem_1`, `V3.theorem_2`, `V3.theorem_3`, `V3.corollary_1`, `V3.theorem_4`, `V3.theorem_5`, together with the earlier `main_theorems` bundle) are formally proved in Lean 4.35.0 against Mathlib revision `56a005855ea17e0b0958f73ec801ae140b0a1679` with zero `sorry`, zero `admit`, zero project axioms, and zero `native_decide`.

## Verification Matrix

| Check | Exit | Result |
|---|---:|---|
| `lake --wfail build` | `0` | Passed with zero warnings (509 production modules, 11,791 declarations, 8,856 theorems) |
| `leanchecker --from-export` | `0` | Accepted full export (75,752 declarations) |
| `leanchecker-paranoid --from-export` | `0` | Accepted full export (75,752 declarations) |
| Stock Rust `nanoda_bin` | `0` | Checked 75,752 declarations with zero errors |

- **Axioms**: Every exported headline theorem depends strictly on Lean's three standard axioms `[propext, Classical.choice, Quot.sound]`.
- **Full export archive**: `minkowski_billiard_v310_export.ndjson.gz` (136 MB; uncompressed 752,103,968 bytes, SHA-256 `603dd5e94ce562ac5ea96c367b6b4c82a45a8a7909c3f6fc20b720ad2368ae3e`; compressed SHA-256 `a32b8e6ba41cbf2d35c6c7a6b916631963582ed3580a097aacc537f3024c9d5f`) is attached to the GitHub `v3.1.0` Release assets for independent replay.
- **Audit evidence**: See `audit_4k_pass/` (`audit.log`, `gate.log`, `lake.log`, `leanchecker.log`, `leanchecker-paranoid.log`, `nanoda.log`, `sources.sha256`, `specs.sha256`, `evidence.sha256`).
