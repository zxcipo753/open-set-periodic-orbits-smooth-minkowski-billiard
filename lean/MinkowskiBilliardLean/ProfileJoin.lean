module

public import MinkowskiBilliardLean.SupportProfile

/-! A regularized maximum with exact agreement away from the transition strip. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff
namespace MinkowskiBilliard

namespace Smoothing
open Real

def blendArg (δ : ℝ) (u w : ℝ → ℝ) (t : ℝ) := (u t - w t) / δ + 1 - ramp 1
def blend (δ : ℝ) (u w : ℝ → ℝ) (t : ℝ) := w t + δ * ramp (blendArg δ u w t)

variable {u w : ℝ → ℝ} {δ t : ℝ}

theorem ramp_one : ramp 1 ≤ 1 := by
  have h := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) (show (0:ℝ) ≤ 1 by norm_num)
    (smoothTransition.continuous.intervalIntegrable 0 1)
    (continuous_const.intervalIntegrable 0 1) (fun x _ => smoothTransition.le_one x)
  simpa [ramp,primitive] using h

theorem blend_left (hδ : 0 < δ) (h : δ ≤ u t - w t) : blend δ u w t = u t := by
  have hh := (one_le_div hδ).mpr h
  have ha : 1 ≤ blendArg δ u w t := by unfold blendArg; linarith [ramp_one]
  have hr := ramp_linear le_rfl ha
  unfold blend
  rw [show ramp (blendArg δ u w t) = (u t - w t)/δ by unfold blendArg at hr ⊢; linarith,
    mul_div_cancel₀ _ hδ.ne']
  ring

theorem blend_right (hδ : 0 < δ) (h : δ ≤ w t - u t) : blend δ u w t = w t := by
  have hh : (u t - w t)/δ ≤ -1 := (div_le_iff₀ hδ).mpr (by linarith)
  have ha : blendArg δ u w t ≤ 0 := by unfold blendArg; linarith [ramp_nonneg 1]
  simp [blend,ramp_vanish ha]

theorem blend_profile (hδ : 0 < δ) (hu : ContDiff ℝ ∞ u)
    (hu₂ : ∀ t, 0 < deriv (deriv u) t) (hw : StrongProfile w) :
    StrongProfile (blend δ u w) := by
  have hg : ContDiff ℝ ∞ (blendArg δ u w) :=
    ((((hu.sub hw.1).div_const δ).add contDiff_const).sub contDiff_const)
  refine ⟨hw.1.add (contDiff_const.mul (ramp_smooth.comp hg)), fun s =>
    ⟨add_pos_of_pos_of_nonneg (hw.2 s).1 (mul_nonneg hδ.le (ramp_nonneg _)),?_⟩⟩
  have dg (r : ℝ) : HasDerivAt (blendArg δ u w) ((deriv u r - deriv w r)/δ) r :=
    (((((hu.differentiable (by simp) r).hasDerivAt.sub
      (hw.1.differentiable (by simp) r).hasDerivAt).div_const δ).add_const 1).sub_const (ramp 1))
  have db : deriv (blend δ u w) = fun r => deriv w r +
      smoothTransition (blendArg δ u w r) * (deriv u r - deriv w r) := by
    ext r
    have h := ((hw.1.differentiable (by simp) r).hasDerivAt.add
      (((ramp_deriv _).comp r (dg r)).const_mul δ))
    refine h.deriv.trans ?_
    field_simp
  have ds := (smoothTransition.contDiff (n := ⊤)).differentiable (by simp)
    (blendArg δ u w s)
  have dw := ((contDiff_infty_iff_deriv.mp hw.1).2.differentiable (by simp) s).hasDerivAt
  have du := ((contDiff_infty_iff_deriv.mp hu).2.differentiable (by simp) s).hasDerivAt
  have h := dw.add ((ds.hasDerivAt.comp s (dg s)).mul (du.sub dw))
  rw [db]
  refine lt_of_lt_of_eq ?_ h.deriv.symm
  let z := blendArg δ u w s
  have hm : 0 ≤ deriv smoothTransition z := smoothTransition.monotone.deriv_nonneg
  have hl := smoothTransition.nonneg z
  have hr := smoothTransition.le_one z
  have hx : 0 < smoothTransition z * deriv (deriv u) s +
      (1 - smoothTransition z) * deriv (deriv w) s := by
    rcases hl.eq_or_lt with he|he
    · rw [← he]; simpa using (hw.2 s).2
    · exact add_pos_of_pos_of_nonneg (mul_pos he (hu₂ s))
        (mul_nonneg (sub_nonneg.mpr hr) (hw.2 s).2.le)
  have hy := mul_nonneg (div_nonneg hm hδ.le) (sq_nonneg (deriv u s - deriv w s))
  simp only [comp_apply,Pi.sub_apply]
  unfold z at hx hy
  exact lt_of_lt_of_eq (add_pos_of_pos_of_nonneg hx hy) (by ring)

end Smoothing
end MinkowskiBilliard
