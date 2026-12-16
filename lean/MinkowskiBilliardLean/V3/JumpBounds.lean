module

public import MinkowskiBilliardLean.V3.SmallTurn

/-! Uniform jump and transverse support bounds from the prescribed second derivative distance. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff
namespace MinkowskiBilliard.V3.Triangle


open scoped RealInnerProductSpace
variable {d k : ℕ} {F G : Gauge d} {x z : V d} {ε : ℝ}

theorem turn_error (hF : SmoothNorm F) (hG : SmoothNorm G)
    (he : (G : V d → ℝ) = norm) (hk : 2 ≤ k) (hc : Circular.Close k ε F)
    (hε : 0 ≤ ε) (hx : ‖x‖ = 1) (hz : ‖z‖ = 1) :
    ‖errorP F G z - errorP F G x‖ ≤ 4*ε*‖z-x‖ ∧
    |(errorP F G z - errorP F G x) z| ≤ 8*ε*‖z-x‖^2 := by
  rcases le_or_gt ‖z-x‖ (1/2) with h|h
  · obtain ⟨h₁,h₂⟩ := small_turn hF hG he hk hc hε hz h
    exact ⟨h₁.trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)),
      h₂.trans (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _))⟩
  have h₀ : ‖errorP F G z - errorP F G x‖ ≤ 2*ε :=
    (norm_sub_le _ _).trans ((add_le_add (unit_error he hk hc hz).1
      (unit_error he hk hc hx).1).trans_eq (two_mul ε).symm)
  constructor
  · exact h₀.trans (by nlinarith)
  rw [← Real.norm_eq_abs]
  refine ((errorP F G z - errorP F G x).le_opNorm z).trans ?_
  rw [hz,mul_one]
  exact h₀.trans (by nlinarith [mul_le_mul_of_nonneg_left (show 1/4 ≤ ‖z-x‖^2 by nlinarith) hε])

theorem round_unit (he : (G : V d → ℝ) = norm) (hx : ‖x‖ = 1) (w : V d) :
    momentum G x w = ⟪x,w⟫ := by
  have hn : x ≠ 0 := norm_ne_zero_iff.mp (by rw [hx]; norm_num)
  simpa only [hx,one_mul] using Equilateral.momentum_norm he hn w

theorem jump_bounds (hF : SmoothNorm F) (hk : 2 ≤ k) (hc : Circular.Close k ε F)
    (hε : 0 ≤ ε) (hε' : ε ≤ 1/32) (hx : ‖x‖ = 1) (hz : ‖z‖ = 1) :
    ‖momentum F z - momentum F x‖ ≤ 2*‖z-x‖ ∧
    ‖z-x‖^2 / 4 ≤ (momentum F z - momentum F x) z := by
  obtain ⟨G,hG,he⟩ := Equilateral.round_exists d
  obtain ⟨h₁,h₂⟩ := turn_error hF hG he hk hc hε hx hz
  have h₃ : ‖momentum G z - momentum G x‖ ≤ ‖z-x‖ := by
    apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro w
    rw [sub_apply,round_unit he hx,round_unit he hz,← inner_sub_left]
    exact norm_inner_le_norm _ _
  have h₄ : (momentum G z - momentum G x) z = ‖z-x‖^2 / 2 := by
    rw [sub_apply,round_unit he hx,round_unit he hz,real_inner_self_eq_norm_sq,
      norm_sub_sq_real,hz,hx,real_inner_comm x z]
    ring
  have h₅ : momentum F z - momentum F x =
      (errorP F G z - errorP F G x) + (momentum G z - momentum G x) := by
    unfold errorP
    abel
  rw [h₅,add_apply,h₄]
  constructor
  · refine (norm_add_le _ _).trans ((add_le_add h₁ h₃).trans ?_)
    nlinarith [norm_nonneg (z-x)]
  linarith [(abs_le.mp h₂).1,mul_le_mul_of_nonneg_right hε' (sq_nonneg ‖z-x‖)]

end MinkowskiBilliard.V3.Triangle
