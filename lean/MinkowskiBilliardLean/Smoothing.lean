module

public import MinkowskiBilliardLean.UnitVelocity
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! One-dimensional smoothing used to preserve whole contact germs. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff
namespace MinkowskiBilliard

open Real
namespace Smoothing

def primitive (f : ℝ → ℝ) (t : ℝ) := ∫ x in (0:ℝ)..t, f x

theorem primitive_deriv {f : ℝ → ℝ} (hf : Continuous f) (t : ℝ) :
    HasDerivAt (primitive f) (f t) t :=
  intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable _ _)
    hf.stronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt

theorem smooth_primitive {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (primitive f) := by
  rw [contDiff_infty_iff_deriv]
  exact ⟨fun t => (primitive_deriv hf.continuous t).differentiableAt, by
    rwa [show deriv (primitive f) = f from funext fun t => (primitive_deriv hf.continuous t).deriv]⟩

theorem convex_primitive {f : ℝ → ℝ} (hf : Continuous f) (hm : Monotone f) :
    ConvexOn ℝ univ (primitive f) := by
  apply Monotone.convexOn_univ_of_deriv (fun t => (primitive_deriv hf t).differentiableAt)
  rwa [show deriv (primitive f) = f from funext fun t => (primitive_deriv hf t).deriv]

def ramp := primitive smoothTransition

theorem ramp_deriv (t : ℝ) : HasDerivAt ramp (smoothTransition t) t :=
  primitive_deriv smoothTransition.continuous t

theorem ramp_smooth : ContDiff ℝ ∞ ramp :=
  smooth_primitive (smoothTransition.contDiff (n := ⊤))

theorem ramp_convex : ConvexOn ℝ univ ramp :=
  convex_primitive smoothTransition.continuous smoothTransition.monotone

theorem ramp_mono : Monotone ramp :=
  monotone_of_hasDerivAt_nonneg ramp_deriv smoothTransition.nonneg

theorem ramp_vanish {t : ℝ} (ht : t ≤ 0) : ramp t = 0 := by
  have h : EqOn smoothTransition (fun _ => 0) (uIcc 0 t) := by
    rw [uIcc_of_ge ht]
    exact fun _ hx => smoothTransition.zero_of_nonpos hx.2
  unfold ramp primitive
  rw [intervalIntegral.integral_congr h, intervalIntegral.integral_const,smul_zero]

theorem ramp_nonneg (t : ℝ) : 0 ≤ ramp t := by
  rcases le_total t 0 with h|h
  · exact (ramp_vanish h).ge
  · exact (ramp_vanish le_rfl).symm.trans_le (ramp_mono h)

theorem ramp_strict : StrictMonoOn ramp (Ici 0) := by
  apply strictMonoOn_of_deriv_pos (convex_Ici _) ramp_smooth.continuous.continuousOn
  intro x hx
  rw [interior_Ici] at hx
  rw [(ramp_deriv _).deriv]
  exact smoothTransition.pos_of_pos hx

theorem ramp_lt {x y : ℝ} (hy : 0 < y) : ramp x < ramp y ↔ x < y := by
  refine ⟨fun h => lt_of_not_ge fun hg => h.not_ge (ramp_mono hg), fun h => ?_⟩
  rcases le_total 0 x with h₀|h₀
  · exact ramp_strict h₀ hy.le h
  · exact (ramp_mono h₀).trans_lt (ramp_strict le_rfl hy.le hy)

theorem ramp_linear {x y : ℝ} (hx : 1 ≤ x) (hy : 1 ≤ y) : ramp y - ramp x = y - x := by
  have h : EqOn smoothTransition (fun _ => 1) (uIcc x y) :=
    fun _ ht => smoothTransition.one_of_one_le ((le_min hx hy).trans ht.1)
  rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => ramp_deriv t)
    (smoothTransition.continuous.intervalIntegrable x y),intervalIntegral.integral_congr h,
    intervalIntegral.integral_const,smul_eq_mul,mul_one]

def clip (t : ℝ) := t + ramp (-t-1) - ramp (t-1)

theorem clip_smooth : ContDiff ℝ ∞ clip := by
  unfold clip
  exact (contDiff_id.add (ramp_smooth.comp (contDiff_id.neg.sub contDiff_const))).sub
    (ramp_smooth.comp (contDiff_id.sub contDiff_const))

theorem clip_mono : Monotone clip := by
  apply monotone_of_deriv_nonneg (clip_smooth.differentiable (by simp))
  intro t
  have h₁ := (ramp_deriv (-t-1)).comp t ((hasDerivAt_id' t).neg.sub_const 1)
  have h₂ := (ramp_deriv (t-1)).comp t ((hasDerivAt_id' t).sub_const 1)
  have hd : HasDerivAt clip
      (1 + smoothTransition (-t-1)*(-1) - smoothTransition (t-1)*1) t :=
    ((hasDerivAt_id' t).add h₁).sub h₂
  rw [hd.deriv]
  rcases le_total t 1 with h|h
  · rw [smoothTransition.zero_of_nonpos (sub_nonpos.mpr h)]
    linarith [smoothTransition.le_one (-t-1)]
  · rw [smoothTransition.zero_of_nonpos (by linarith : -t-1 ≤ 0)]
    linarith [smoothTransition.le_one (t-1)]

theorem clip_id {t : ℝ} (h : |t| ≤ 1) : clip t = t := by
  obtain ⟨hl,hu⟩ := abs_le.mp h
  rw [clip, ramp_vanish (by linarith : -t-1 ≤ 0), ramp_vanish (by linarith : t-1 ≤ 0)]
  ring

theorem clip_bound (t : ℝ) : |clip t| ≤ 2 := by
  have upper (x : ℝ) : clip x ≤ 2 := by
    have h₂ : clip 2 ≤ 2 := by
      rw [clip,ramp_vanish (by norm_num : -(2:ℝ)-1 ≤ 0)]
      linarith [ramp_nonneg (2-1)]
    rcases le_total x 2 with h|h
    · exact (clip_mono h).trans h₂
    rw [clip,ramp_vanish (by linarith : -x-1 ≤ 0)]
    linarith [ramp_linear le_rfl (show 1 ≤ x-1 by linarith),ramp_nonneg 1]
  have he : clip (-t) = -clip t := by unfold clip; rw [neg_neg]; ring
  exact abs_le.mpr ⟨by linarith [upper (-t)],upper t⟩

end Smoothing
end MinkowskiBilliard
