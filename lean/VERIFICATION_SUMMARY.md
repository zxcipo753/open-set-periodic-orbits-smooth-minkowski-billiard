# Lean 4 Quadruple-Kernel Verification Summary (v4.0.0)

- **Toolchain**: `leanprover/lean4:v4.35.0` (Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`)
- **Scale**: `593` `.lean` files (`143,451` lines), `590` compiled modules, `20,451` declarations, `16,101` theorem declarations
- **Integrity**: `0 sorry`, `0` custom axioms, `0 native_decide`; standard axioms `[propext, Classical.choice, Quot.sound]` only
- **Quadruple-Kernel Checks**:
  1. `lake build --wfail MinkowskiBilliardLean Audit` — **PASS** (`0` errors, `0` warnings)
  2. `lake env leanchecker MinkowskiBilliardLean Audit` — **PASS** (`exit 0`)
  3. `lake env leanchecker-paranoid MinkowskiBilliardLean Audit` — **PASS** (`exit 0`)
  4. Rust `nanoda_bin 0.4.19` (`unpermitted_axiom_hard_error: true`, `audit/nanoda_config.json`) — **PASS**, checking **`85,167` declarations with no errors** (`audit/kernel4_nanoda.log`)
- **Verified Scope**: All `13` `V4` headline theorems (`V4.theorem_1`, `V4.theorem_2i`, `V4.theorem_2ii`, `V4.linear_period_tails`, `V4.theorem_2iii`, `V4.theorem_2`, `V4.proposition_1`, `V4.theorem_4`, `V4.theorem_5`, `V4.corollary_2`, `V4.proposition_2`, `V4.curvature_rank_bound`, `V4.planar_two_curved`) plus `V3.theorem_3` and `V3.corollary_1` and `10` native definitional (`rfl`) specification gates in `MinkowskiBilliardLean/V4/SpecGate.lean`.
  - Precise scope notes: In Theorem 1, one smooth norm is fixed per threshold `Q` while the smooth bounded convex table may depend on the period `q` (matching the manuscript). In Theorem 2(i), time reversal is proved inside the construction (`V4/NonagonReversed.lean`) while the public proposition asserts disjointness, regularity, and the strict area bounds `> 1/650`. In Theorem 2(iii), the period-44 family certifies existence over `ℚ(√2)` via an alternate witness rather than the printed polygon data. Proposition 2 formalizes the finite 36-coordinate semialgebraic equivalence without claiming a decision of feasibility.
