module

public import MinkowskiBilliardLean.SupportProfile

/-! Uniform derivative estimates for a cutoff at a variable radius. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff
namespace MinkowskiBilliard

namespace Smoothing
open Real

def bump (t : ℝ) := smoothTransition (2 - 2*t^2)
def cutoff (δ t : ℝ) := bump (t / δ)

theorem bump_smooth : ContDiff ℝ ∞ bump :=
  (smoothTransition.contDiff (n := ⊤)).comp
    (show ContDiff ℝ ∞ (fun t : ℝ => 2-2*t^2) by fun_prop)

theorem cutoff_smooth (δ : ℝ) : ContDiff ℝ ∞ (cutoff δ) :=
  bump_smooth.comp (contDiff_id.div_const δ)

theorem cutoff_one (δ : ℝ) : ∀ᶠ t in 𝓝 (0:ℝ), cutoff δ t = 1 := by
  have hc : ContinuousAt (fun t : ℝ => 2-2*(t/δ)^2) 0 := by fun_prop
  filter_upwards [hc.eventually (lt_mem_nhds (show 1 < 2-2*((0:ℝ)/δ)^2 by norm_num))]
    with t ht
  exact smoothTransition.one_of_one_le (le_of_lt ht)

theorem cutoff_zero {δ t : ℝ} (hδ : 0 < δ) (ht : δ ≤ |t|) : cutoff δ t = 0 := by
  have he : 1 ≤ |t/δ| := by rw [abs_div,abs_of_pos hδ]; exact (one_le_div hδ).mpr ht
  exact smoothTransition.zero_of_nonpos (by nlinarith [sq_abs (t/δ)] : 2-2*(t/δ)^2 ≤ 0)

theorem cutoff_deriv (δ t : ℝ) :
    deriv (cutoff δ) t = deriv bump (t/δ)/δ := by
  have h := (bump_smooth.differentiable (by simp) _).hasDerivAt.comp t
    ((hasDerivAt_id' t).div_const δ)
  exact h.deriv.trans (by ring)

theorem cutoff_second (δ t : ℝ) :
    deriv (deriv (cutoff δ)) t = deriv (deriv bump) (t/δ)/δ^2 := by
  rw [funext (cutoff_deriv δ)]
  have h := (((contDiff_infty_iff_deriv.mp bump_smooth).2.differentiable (by simp) _).hasDerivAt.comp t
    ((hasDerivAt_id' t).div_const δ)).div_const δ
  exact h.deriv.trans (by ring)

def CutoffBound (B : ℝ) : Prop :=
  1 ≤ B ∧ ∀ δ t : ℝ, 0 < δ → |t| ≤ δ →
    |cutoff δ t| ≤ B ∧ |deriv (cutoff δ) t| ≤ B/δ ∧ |deriv (deriv (cutoff δ)) t| ≤ B/δ^2

theorem cutoff_bound : ∃ B, CutoffBound B := by
  have hd := (contDiff_infty_iff_deriv.mp bump_smooth).2
  obtain ⟨A,hA⟩ := (isCompact_Icc (a := (-1:ℝ)) (b := 1)).exists_bound_of_continuousOn
    hd.continuous.continuousOn
  obtain ⟨C,hC⟩ := (isCompact_Icc (a := (-1:ℝ)) (b := 1)).exists_bound_of_continuousOn
    (hd.continuous_deriv (by simp)).continuousOn
  refine ⟨max 1 (max A C),le_max_left _ _,fun δ t hδ ht => ?_⟩
  have hu : t/δ ∈ Icc (-1:ℝ) 1 := by
    apply abs_le.mp
    rw [abs_div,abs_of_pos hδ]
    exact (div_le_one hδ).mpr ht
  rw [cutoff_deriv,cutoff_second,abs_div,abs_div,abs_of_pos hδ,abs_of_pos (sq_pos_of_pos hδ)]
  refine ⟨?_,div_le_div_of_nonneg_right ?_ hδ.le,div_le_div_of_nonneg_right ?_ (sq_nonneg δ)⟩
  · unfold cutoff bump
    rw [abs_of_nonneg (smoothTransition.nonneg _)]
    exact (smoothTransition.le_one _).trans (le_max_left _ _)
  · rw [← Real.norm_eq_abs]
    exact (hA _ hu).trans ((le_max_left _ _).trans (le_max_right _ _))
  · rw [← Real.norm_eq_abs]
    exact (hC _ hu).trans ((le_max_right _ _).trans (le_max_right _ _))

theorem derivative_control {f : ℝ → ℝ} {δ C : ℝ} (hδ : 0 < δ) (hC : 0 ≤ C)
    (hz : f 0 = 0) (h : ∀ t, |t| ≤ δ → DifferentiableAt ℝ f t ∧ |deriv f t| ≤ C)
    {t : ℝ} (ht : |t| ≤ δ) : |f t| ≤ C * δ := by
  have ha (x : ℝ) (hx : x ∈ Icc (-δ) δ) := h x (abs_le.mpr hx)
  have he := (convex_Icc (-δ) δ).norm_image_sub_le_of_norm_deriv_le
    (fun x hx => (ha x hx).1) (fun x hx => (Real.norm_eq_abs _).trans_le (ha x hx).2)
    (show (0:ℝ) ∈ Icc (-δ) δ from ⟨by linarith,hδ.le⟩) (abs_le.mp ht)
  simpa only [hz,sub_zero,Real.norm_eq_abs] using he.trans
    (mul_le_mul_of_nonneg_left (by simpa [Real.norm_eq_abs] using ht : ‖t - 0‖ ≤ δ) hC)

end Smoothing
end MinkowskiBilliard
