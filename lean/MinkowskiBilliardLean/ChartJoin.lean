module

public import MinkowskiBilliardLean.ProfileJoin
public import MinkowskiBilliardLean.ProfileNorm
public import MinkowskiBilliardLean.ShearedBall

/-! A regularized maximum preserves positive definite Hessians on any finite-dimensional chart. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff
namespace MinkowskiBilliard

namespace Caps
open Real Smoothing

variable {d : ℕ} {x v : V d} {f g : V d → ℝ}


def StrongAt (f : V d → ℝ) (x : V d) : Prop :=
  ContDiffAt ℝ ∞ f x ∧ ∀ v, v ≠ 0 → 0 < hessianDiag f x v

def Strong (f : V d → ℝ) : Prop := ∀ x, 0 < f x ∧ StrongAt f x

structure Local (f : V d → ℝ) : Prop where
  near : ∀ᶠ y in 𝓝 0, StrongAt f y
  one : f 0 = 1
  critical : fderiv ℝ f 0 = 0

theorem StrongAt.congr (hg : StrongAt g x) (he : f =ᶠ[𝓝 x] g) : StrongAt f x :=
  ⟨hg.1.congr_of_eventuallyEq he,fun v hv => by rw [hessian_congr he]; exact hg.2 v hv⟩

theorem line_second (hf : ContDiffAt ℝ ∞ f x) (v : V d) :
    deriv (deriv (fun t : ℝ => f (x+t • v))) 0 = hessianDiag f x v := by
  have hh : ContDiffAt ℝ ∞ f (x + (0:ℝ) • v) := by simpa
  simpa only [zero_smul,add_zero] using (dd_line hh).deriv

theorem blend_second {δ : ℝ} {u w : ℝ → ℝ} (hδ : 0 < δ)
    (hu : ContDiffAt ℝ ∞ u 0) (hu₂ : 0 < deriv (deriv u) 0)
    (hw : ContDiffAt ℝ ∞ w 0) (hw₂ : 0 < deriv (deriv w) 0) :
    0 < deriv (deriv (blend δ u w)) 0 := by
  have dg (r : ℝ) (h : DifferentiableAt ℝ u r) (h' : DifferentiableAt ℝ w r) :
      HasDerivAt (blendArg δ u w) ((deriv u r - deriv w r)/δ) r :=
    (((h.hasDerivAt.sub h'.hasDerivAt).div_const δ).add_const 1).sub_const (ramp 1)
  have db : deriv (blend δ u w) =ᶠ[𝓝 0] fun r => deriv w r +
      smoothTransition (blendArg δ u w r) * (deriv u r - deriv w r) := by
    filter_upwards [(hu.of_le (by simp : (1:ℕ∞ω) ≤ ∞)).eventually (by simp),
      (hw.of_le (by simp : (1:ℕ∞ω) ≤ ∞)).eventually (by simp)] with r hu' hw'
    have du := hu'.differentiableAt one_ne_zero
    have dw := hw'.differentiableAt one_ne_zero
    have h := dw.hasDerivAt.add (((ramp_deriv _).comp r (dg r du dw)).const_mul δ)
    refine h.deriv.trans ?_
    field_simp
  have ds := (smoothTransition.contDiff (n := ⊤)).differentiable (by simp) (blendArg δ u w 0)
  have dw := ((smooth_deriv hw).differentiableAt (by simp)).hasDerivAt
  have du := ((smooth_deriv hu).differentiableAt (by simp)).hasDerivAt
  have h := dw.add ((ds.hasDerivAt.comp 0 (dg 0 (hu.differentiableAt (by simp))
    (hw.differentiableAt (by simp)))).mul (du.sub dw))
  rw [db.deriv_eq]
  refine lt_of_lt_of_eq ?_ h.deriv.symm
  let z := blendArg δ u w 0
  have hm : 0 ≤ deriv smoothTransition z := smoothTransition.monotone.deriv_nonneg
  have hl := smoothTransition.nonneg z
  have hr := smoothTransition.le_one z
  have hx : 0 < smoothTransition z * deriv (deriv u) 0 +
      (1 - smoothTransition z) * deriv (deriv w) 0 := by
    rcases hl.eq_or_lt with he|he
    · rw [← he]; simpa using hw₂
    · exact add_pos_of_pos_of_nonneg (mul_pos he hu₂)
        (mul_nonneg (sub_nonneg.mpr hr) hw₂.le)
  have hy := mul_nonneg (div_nonneg hm hδ.le) (sq_nonneg (deriv u 0 - deriv w 0))
  simp only [comp_apply,Pi.sub_apply]
  unfold z at hx hy
  exact lt_of_lt_of_eq (add_pos_of_pos_of_nonneg hx hy) (by ring)

def join (δ : ℝ) (f g : V d → ℝ) (x : V d) :=
  g x + δ * ramp ((f x - g x)/δ + 1 - ramp 1)

variable {δ : ℝ}

theorem join_left (hδ : 0 < δ) (h : δ ≤ f x - g x) : join δ f g x = f x :=
  blend_left (u := fun _ => f x) (w := fun _ => g x) (t := 0) hδ h

theorem join_right (hδ : 0 < δ) (h : δ ≤ g x - f x) : join δ f g x = g x :=
  blend_right (u := fun _ => f x) (w := fun _ => g x) (t := 0) hδ h

theorem join_pos (hδ : 0 < δ) (hg : 0 < g x) : 0 < join δ f g x :=
  add_pos_of_pos_of_nonneg hg (mul_nonneg hδ.le (ramp_nonneg _))

theorem join_strong (hδ : 0 < δ) (hf : StrongAt f x) (hg : StrongAt g x) :
    StrongAt (join δ f g) x := by
  have hs : ContDiffAt ℝ ∞ (join δ f g) x := hg.1.add (contDiffAt_const.mul
    (ramp_smooth.contDiffAt.comp x ((((hf.1.sub hg.1).div_const δ).add contDiffAt_const).sub
      contDiffAt_const)))
  refine ⟨hs,fun v hv => ?_⟩
  rw [← line_second hs]
  apply blend_second (u := fun t => f (x+t • v)) (w := fun t => g (x+t • v)) hδ
  · exact (show ContDiffAt ℝ ∞ f (x+(0:ℝ) • v) by simpa using hf.1).comp
      (f := fun t : ℝ => x+t • v) 0 (by fun_prop)
  · rw [line_second hf.1]; exact hf.2 v hv
  · exact (show ContDiffAt ℝ ∞ g (x+(0:ℝ) • v) by simpa using hg.1).comp
      (f := fun t : ℝ => x+t • v) 0 (by fun_prop)
  · rw [line_second hg.1]; exact hg.2 v hv

end Caps
end MinkowskiBilliard
