module

public import MinkowskiBilliardLean.MixedVariation

/-! Passing from profile bounds to uniform estimates for the native multilinear jets. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff
namespace MinkowskiBilliard

namespace Smoothing
open Real

variable {d : ℕ} {L T : V d →L[ℝ] ℝ} {x : V d} {η : ℝ} {H : ℝ → ℝ}

def JetsNear (ε : ℝ) (f g : V d → ℝ) (x : V d) : Prop :=
  ∀ k ≤ 2, dist (iteratedFDeriv ℝ k f x) (iteratedFDeriv ℝ k g x) ≤ ε

theorem JetsNear.congr {ε : ℝ} {f g f' g' : V d → ℝ}
    (h : JetsNear ε f g x) (hf : f' =ᶠ[𝓝 x] f) (hg : g' =ᶠ[𝓝 x] g) :
    JetsNear ε f' g' x := by
  intro k hk
  rw [(hf.iteratedFDeriv (𝕜 := ℝ) k).eq_of_nhds,(hg.iteratedFDeriv (𝕜 := ℝ) k).eq_of_nhds]
  exact h k hk

theorem jet_bound (hH : StrongProfile H) (hclose : WithinTwo η H) (hη : 0 < η)
    (hsq : ∀ y, ‖y‖^2 = L y^2 + T y^2)
    (hx : ‖x‖ = 1) (hp : 0 < L x) (ht : |ratio L T x| ≤ 1) :
    JetsNear (8*η) (liftProfile L T H) (liftProfile L T circ) x := by
  have hL (v : V d) : |L v| ≤ ‖v‖ := by nlinarith [sq_abs (L v),hsq v,sq_nonneg (T v),norm_nonneg v]
  have hT (v : V d) : |T v| ≤ ‖v‖ := by nlinarith [sq_abs (T v),hsq v,sq_nonneg (L v),norm_nonneg v]
  have hs (v : V d) : |T v - ratio L T x * L v| ≤ 2*‖v‖ := by
    apply (abs_sub _ _).trans
    rw [abs_mul]
    linarith [hT v,mul_le_mul ht (hL v) (abs_nonneg _) zero_le_one]
  have hlo : 1 ≤ 2 * L x := by
    have he := ht
    rw [ratio,abs_div,abs_of_pos hp,div_le_one hp] at he
    have hsqx := hsq x
    rw [hx] at hsqx
    nlinarith [sq_abs (T x),abs_nonneg (T x)]
  obtain ⟨h₀,h₁,h₂⟩ := hclose (ratio L T x)
  intro k hk
  have ha := (lift_smooth (T := T) hH hp.ne').of_le (by simp : (k:ℕ∞ω) ≤ ∞)
  have hb := (lift_smooth (T := T) circ_strong hp.ne').of_le (by simp : (k:ℕ∞ω) ≤ ∞)
  rw [dist_eq_norm,← iteratedFDeriv_sub_apply ha hb]
  have : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  rcases this with rfl|rfl|rfl
  · rw [norm_iteratedFDeriv_zero,Pi.sub_apply,liftProfile,liftProfile,← mul_sub,
      Real.norm_eq_abs,abs_mul]
    have hu := mul_le_mul ((hL x).trans_eq hx) h₀ (abs_nonneg _) zero_le_one
    linarith
  · rw [norm_iteratedFDeriv_one]
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro v
    rw [first_error hH hp.ne',Real.norm_eq_abs]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul]
    have hu := mul_le_mul (hL v) h₀ (abs_nonneg _) (norm_nonneg v)
    have hv := mul_le_mul h₁ (hs v) (abs_nonneg _) hη.le
    linarith [mul_nonneg hη.le (norm_nonneg v)]
  · rw [← norm_iteratedFDeriv_fderiv (n := 1),norm_iteratedFDeriv_one]
    apply ContinuousLinearMap.opNorm_le_bound₂ _ (by positivity)
    intro v w
    rw [second_error hH hp.ne',Real.norm_eq_abs,abs_div,abs_of_pos hp,div_le_iff₀ hp,abs_mul,abs_mul]
    have hu := mul_le_mul (mul_le_mul h₂ (hs v) (abs_nonneg _) hη.le) (hs w) (abs_nonneg _)
      (by positivity)
    have hv := mul_le_mul_of_nonneg_left hlo (by positivity : 0 ≤ 4*η*‖v‖*‖w‖)
    linarith

end Smoothing
end MinkowskiBilliard
