module

public import MinkowskiBilliardLean.V4.Prop1Planar
public import MinkowskiBilliardLean.V4.Prop1HighDim

/-! Final assembly of **Proposition 1 (`v4.0.0`, Differentiability threshold `C^{k-1,α}`)**:
- For `d = 2`: `controlOrder 2 - 1 = 3`, `returnOrder 2 = 3`, proved in `V4.Prop1Planar`.
- For `d ≥ 3`: `controlOrder d - 1 = 2`, `returnOrder d = 2`, proved in `V4.Prop1HighDim`. -/

@[expose] public section
noncomputable section
namespace MinkowskiBilliard.V4

open V3

/-- **Proposition 1 (`v4.0.0`, Differentiability threshold `C^{k-1,α}`)**:
For every `d ≥ 2`, `0 < α < 1`, and `ε > 0`, there exist a smooth reversible strongly
convex norm within `ε` of Euclidean in `C^{k-1,α}(S^{d-1})` and a smooth positively
curved table admitting a regular triangular orbit of order `> r` (and `≥ 5` when `d = 2`). -/
theorem proposition_1 : Proposition1 := by
  intro d hd α hα0 hα1 ε hε
  by_cases hd2 : d = 2
  · subst hd2
    have hc : controlOrder 2 - 1 = 3 := by decide
    have hr : returnOrder 2 = 3 := by decide
    rw [hc, hr]; simp only [↓reduceIte]
    exact Prop1P.proposition_1_planar hα0 hα1 hε
  · have hd3 : 3 ≤ d := by omega
    have hc : controlOrder d - 1 = 2 := by simp [controlOrder, hd2]
    have hr : returnOrder d = 2 := by simp [returnOrder, hd2]
    rw [hc, hr]; simp only [hd2, ↓reduceIte]
    exact Prop1HD.proposition_1_highdim hd3 hα0 hα1 hε

end MinkowskiBilliard.V4
