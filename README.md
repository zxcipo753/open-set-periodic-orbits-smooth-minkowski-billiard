# Open sets of periodic orbits in smooth Minkowski billiards

[![Lean 4 Verified](https://img.shields.io/badge/Lean%204-13%20V4%20%2B%202%20V3%20Theorems%20%7C%204%2F4%20Kernels%20%7C%20Nanoda%2085%2C167%20decls-brightgreen)](lean/VERIFICATION_SUMMARY.md)

**Authors:** Peiwei Wu, Qian Peng (corresponding author: `qianpeng@student.unimelb.edu.au`)

## Overview
This repository contains the complete 53-page manuscript (`main.tex`, `main.pdf`), standalone verification scripts (`verify/`), and the complete quadruple-kernel-verified Lean 4 formalization (`lean/`) for *Open sets of periodic orbits in smooth Minkowski billiards*.

## Lean 4 Formal Verification (v4.0.0)
- **Coverage**: All 13 `V4` headline theorems (`V4.theorem_1`, `V4.theorem_2i`, `V4.theorem_2ii`, `V4.linear_period_tails`, `V4.theorem_2iii`, `V4.theorem_2`, `V4.proposition_1`, `V4.theorem_4`, `V4.theorem_5`, `V4.corollary_2`, `V4.proposition_2`, `V4.curvature_rank_bound`, `V4.planar_two_curved`) plus `V3.theorem_3` and `V3.corollary_1`, together with 10 native definitional (`rfl`) specification gates in `lean/MinkowskiBilliardLean/V4/SpecGate.lean`.
- **Integrity**: `593` `.lean` files (`143,451` lines), `0 sorry`, `0` custom axioms, `0 native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only.
- **4-Kernel Checks**: `lake build --wfail` (0 errors, 0 warnings), `leanchecker`, `leanchecker-paranoid`, and Rust `nanoda_bin 0.4.19` (`85,167` declarations checked with no errors; see [`lean/VERIFICATION_SUMMARY.md`](lean/VERIFICATION_SUMMARY.md) and [`lean/VERIFICATION_MANIFEST.txt`](lean/VERIFICATION_MANIFEST.txt)).

## Build
```bash
tectonic -X compile main.tex
```
