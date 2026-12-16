module

public import MinkowskiBilliardLean.V3.NineSquare
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.Convex.Gauge
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import MinkowskiBilliardLean.LocalInversion

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff
namespace MinkowskiBilliard.Nine.Wide

open Real

/-- Clockwise traversal with seam on the positive vertical axis. -/
def compass (t : ℝ) := sin t • e 0 + cos t • w 0
def turn (t : ℝ) := cos t • e 0 + (-sin t) • w 0

theorem compass_smooth : ContDiff ℝ ∞ compass :=
  (contDiff_sin.smul contDiff_const).add (contDiff_cos.smul contDiff_const)

theorem compass_deriv (t : ℝ) : HasDerivAt compass (turn t) t :=
  ((hasDerivAt_sin t).smul_const _).add ((hasDerivAt_cos t).smul_const _)

theorem compass_norm (t : ℝ) : ‖compass t‖ = 1 := by
  apply unit_norm
  rw [compass,frame]
  nlinarith [sin_sq_add_cos_sq t]

theorem turn_unit (t : ℝ) : inner ℝ (turn t) (turn t) = 1 := by
  rw [turn,frame]
  nlinarith [sin_sq_add_cos_sq t]

theorem turn_perp (t : ℝ) : inner ℝ (turn t) (compass t) = 0 := by
  rw [turn,compass,frame]; ring

theorem compass_period : Periodic compass (2*π) := by
  intro t
  simp [compass]

theorem compass_injective : InjOn compass (Ico 0 (2*π)) := by
  intro t ht s hs h
  have he := congrArg (inner ℝ (e 0)) h
  have hw := congrArg (inner ℝ (w 0)) h
  simp only [compass, inner_add_right,inner_smul_right,ee,ew,we,ww,
    mul_zero,mul_one,add_zero,zero_add] at he hw
  have h₁ : cos (π-t) = cos (π-s) := by rw [cos_pi_sub,cos_pi_sub,hw]
  have h₂ : sin (π-t) = sin (π-s) := by rw [sin_pi_sub,sin_pi_sub,he]
  have hh := congrArg Angle.toReal (Angle.cos_sin_inj h₁ h₂)
  have ha {x : ℝ} (hx : x ∈ Ico 0 (2*π)) : ((π-x:ℝ) : Angle).toReal = π-x :=
    Angle.toReal_coe_eq_self_iff.mpr ⟨by linarith [hx.2],by linarith [hx.1]⟩
  rw [ha ht,ha hs] at hh
  linarith

theorem compass_surj (z : V 2) (hz : z ≠ 0) :
    ∃ t ∈ Ico 0 (2*π), ∃ r : ℝ, 0 < r ∧ z = r • compass t := by
  let a := inner ℝ (e 0) z
  let u := inner ℝ (w 0) z
  let p := Complex.mk (-u) a
  have h : p ≠ 0 := by
    intro he
    have h₁ : a = 0 := congrArg Complex.im he
    have h₂ : -u = 0 := congrArg Complex.re he
    have hb : a • e 0 + u • w 0 = z := basis_ew 0 z
    rw [h₁,neg_eq_zero.mp h₂,zero_smul,zero_smul,zero_add] at hb
    exact hz hb.symm
  have ha := Complex.arg_mem_Ioc p
  refine ⟨π-p.arg,⟨by linarith [ha.2],by linarith [ha.1]⟩,‖p‖,norm_pos_iff.mpr h,?_⟩
  rw [compass,sin_pi_sub,cos_pi_sub,smul_add,smul_smul,smul_smul,Complex.norm_mul_sin_arg,
    mul_neg,Complex.norm_mul_cos_arg]
  change z = a • e 0 + -(-u) • w 0
  rw [neg_neg]
  exact (basis_ew 0 z).symm

theorem Ω_nhds : Ω ∈ 𝓝 (0:V 2) := table_convex.1.2.2.1.mem_nhds zero_mem

theorem gauge_front {z : V 2} : gauge Ω z = 1 ↔ z ∈ frontier Ω :=
  gauge_eq_one_iff_mem_frontier table_convex.2 Ω_nhds

theorem front_ne {z : V 2} (hz : z ∈ frontier Ω) : z ≠ 0 := by
  intro he
  have h := gauge_front.mpr hz
  rw [he,gauge_zero] at h
  exact zero_ne_one h

theorem gauge_compass (t : ℝ) : 0 < gauge Ω (compass t) := by
  apply (gauge_pos (absorbent_nhds_zero Ω_nhds)
    ((NormedSpace.isVonNBounded_iff ℝ).mpr table_convex.1.1)).mpr
  intro he
  have h := compass_norm t
  rw [he,norm_zero] at h
  exact zero_ne_one h

def radius (t : ℝ) := (gauge Ω (compass t))⁻¹
def polar (t : ℝ) := radius t • compass t

theorem radius_pos (t : ℝ) : 0 < radius t := inv_pos.mpr (gauge_compass t)
theorem radius_cont : Continuous radius :=
  ((continuous_gauge table_convex.2 Ω_nhds).comp compass_smooth.continuous).inv₀
    (fun t => (gauge_compass t).ne')

theorem polar_front (t : ℝ) : polar t ∈ frontier Ω := by
  rw [← gauge_front, polar,gauge_smul_of_nonneg (radius_pos t).le,smul_eq_mul,radius,
    inv_mul_cancel₀ (gauge_compass t).ne']

theorem polar_period : Periodic polar (2*π) := by
  intro t
  rw [polar,polar,radius,radius,compass_period t]

theorem polar_bij : BijOn polar (Ico 0 (2*π)) (frontier Ω) := by
  refine ⟨fun t _ => polar_front t,?_,?_⟩
  · intro t ht s hs h
    have he := congrArg norm h
    rw [polar,polar,norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
      abs_of_pos (radius_pos t),abs_of_pos (radius_pos s),compass_norm,compass_norm,
      mul_one,mul_one] at he
    rw [polar,polar,he] at h
    exact compass_injective ht hs (smul_right_injective (M := V 2) (radius_pos s).ne' h)
  · intro z hz
    obtain ⟨t,ht,r,hr,rfl⟩ := compass_surj z (front_ne hz)
    have he := gauge_front.mpr hz
    rw [gauge_smul_of_nonneg hr.le,smul_eq_mul] at he
    exact ⟨t,ht,by rw [polar,radius,← eq_inv_of_mul_eq_one_left he]⟩

end MinkowskiBilliard.Nine.Wide
