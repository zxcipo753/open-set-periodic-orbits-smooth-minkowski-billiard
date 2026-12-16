module

public import MinkowskiBilliardLean.V3.NinePolar

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff
namespace MinkowskiBilliard.Nine.Wide

open Real

theorem at_level {z : V 2} (hz : z ∈ frontier Ω) : potential z = Smoothing.ramp 0.005 :=
  le_antisymm (closure_lt_subset_le potential_smooth.continuous continuous_const hz.1)
    (le_of_not_gt fun h => hz.2 (by rw [table_convex.1.2.2.1.interior_eq]; exact h))

theorem radial_pos {z : V 2} (hz : z ∈ frontier Ω) :
    0 < fderiv ℝ potential z z := by
  have h := convex_deriv_bound potential_convex (potential_smooth.differentiable (by simp) z) 0
  rw [zero_sub,map_neg,at_level hz] at h
  linarith [show potential 0 < Smoothing.ramp 0.005 from zero_mem]

theorem potential_support {x y : V 2} (hx : x ∈ frontier Ω) (hy : y ∈ frontier Ω) :
    fderiv ℝ potential x (y-x) ≤ 0 := by
  have h := convex_deriv_bound potential_convex (potential_smooth.differentiable (by simp) x) y
  rwa [at_level hy,at_level hx,sub_self] at h

def implicitWall (p : ℝ × ℝ) := potential (p.2 • compass p.1)

theorem implicit_diff : ContDiff ℝ ∞ implicitWall :=
  potential_smooth.comp (contDiff_snd.smul (compass_smooth.comp contDiff_fst))

theorem radius_inv (t : ℝ) :
    (fderiv ℝ implicitWall (t,radius t) ∘L .inr ℝ ℝ ℝ).IsInvertible := by
  let p := (t,radius t)
  have hp : 0 < fderiv ℝ potential (polar t) (compass t) := by
    have h := radial_pos (polar_front t)
    rw [show polar t = radius t • compass t by rfl,map_smul,smul_eq_mul] at h
    exact pos_of_mul_pos_right h (radius_pos t).le
  apply Caps.invertible _ rfl
  intro y hy
  let v := fun z : ℝ => (t,z)
  have hv : HasFDerivAt v (.inr ℝ ℝ ℝ) (radius t) :=
    (hasFDerivAt_const t (radius t)).prodMk (hasFDerivAt_id _)
  have he := ((implicit_diff.differentiable (by simp) p).hasFDerivAt.comp
    (radius t) hv)
  have hh := (potential_smooth.differentiable (by simp) (polar t)).hasFDerivAt.comp
    (radius t) ((hasFDerivAt_id (𝕜 := ℝ) (radius t)).smul_const (compass t))
  rw [show (fderiv ℝ implicitWall (t,radius t) ∘L .inr ℝ ℝ ℝ) = _ from he.unique hh] at hy
  change fderiv ℝ potential (polar t) (y • compass t) = 0 at hy
  rw [map_smul,smul_eq_mul] at hy
  exact (mul_eq_zero.mp hy).resolve_right hp.ne'

theorem radius_smooth : ContDiff ℝ ∞ radius := by
  apply contDiff_iff_contDiffAt.mpr
  intro t
  have hf := implicit_diff.contDiffAt (x := (t,radius t))
  have h := hf.contDiffAt_implicitFunction (by simp) (radius_inv t)
  refine h.congr_of_eventuallyEq ?_
  have hc : ContinuousAt (fun s => (s,radius s)) t :=
    continuousAt_id.prodMk radius_cont.continuousAt
  filter_upwards [hc.eventually
    (hf.eventually_apply_eq_iff_implicitFunction (by simp) (radius_inv t))] with s hs
  exact ((hs.mp ((at_level (polar_front s)).trans (at_level (polar_front t)).symm))).symm

theorem polar_smooth : ContDiff ℝ ∞ polar := radius_smooth.smul compass_smooth

theorem polar_deriv (t : ℝ) :
    deriv polar t = radius t • turn t + deriv radius t • compass t :=
  (((radius_smooth.differentiable (by simp) t).hasDerivAt).smul (compass_deriv t)).deriv

theorem polar_regular (t : ℝ) : deriv polar t ≠ 0 := by
  intro h
  have he := congrArg (inner ℝ (turn t)) h
  rw [polar_deriv,inner_add_right,inner_smul_right,inner_smul_right,turn_unit,
    turn_perp,mul_one,mul_zero,add_zero,inner_zero_right] at he
  exact (radius_pos t).ne' he

theorem seam (i : Idx) : polar 0 ∉ patchSet i := by
  intro h
  have h' := (patch_bounds h).2.2.1
  have he : polar 0 = radius 0 • w 0 := by simp [polar,compass]
  by_cases hi : i = 0
  · subst i
    have hg := (proj_bound (wn 0) _).trans_lt h'
    rw [he,q,inner_sub_right,inner_smul_right,inner_smul_right,ww,mul_one,mul_one] at hg
    have hh : 1 < 1/(2*b) :=
      (lt_div_iff₀ (mul_pos two_pos b_pos)).mpr (by linarith [b_small])
    linarith [(abs_lt.mp hg).2,radius_pos 0]
  · have hn : i.val ≠ 0 := fun he => hi (Fin.ext he)
    have hh := sin_bound (2*(i.val:ℤ)) (by omega)
    push_cast at hh
    have hg := (proj_bound (en 0) _).trans_lt h'
    rw [he,q,inner_sub_right,inner_smul_right,inner_smul_right,ew,mul_zero,zero_sub,
      abs_neg,abs_mul,abs_neg,abs_of_pos (one_div_pos.mpr (mul_pos two_pos b_pos))] at hg
    have ha : inner ℝ (e 0) (w i) = -sin (2*i.val*α) := by
      simp [e,w, PiLp.inner_apply,Fin.sum_univ_two]
    rw [ha,abs_neg,one_div,inv_mul_lt_iff₀ (mul_pos two_pos b_pos)] at hg
    linarith [b_pos]

end MinkowskiBilliard.Nine.Wide
