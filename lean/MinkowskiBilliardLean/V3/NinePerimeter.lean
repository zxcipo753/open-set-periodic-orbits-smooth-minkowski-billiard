module

public import MinkowskiBilliardLean.V3.NineLength
public import Mathlib.Analysis.Real.Pi.Bounds

/-! A tangent to the table misses its inner disk. Projecting the polar
radius onto the normal bounds the angular speed without a perimeter
monotonicity theorem. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff
namespace MinkowskiBilliard.Nine.Wide

open Real Smoothing

theorem inner_ball {z : V 2} (hz : ‖z‖ ≤ 1.35) : z ∈ Ω := by
  have he (i : Idx) : term i z = 0 := by
    apply ramp_vanish
    have ht : |tangentCoord i z| ≤ 1.35 := (proj_bound (en i) z).trans hz
    have hw : wall i z ≤ 1.35 :=
      (neg_le_abs _).trans ((proj_bound (wn i) _).trans hz)
    have h : 1.455 ≤ 1/(2*b) := by
      rw [le_div_iff₀ (mul_pos two_pos b_pos)]
      linarith [b_box.2]
    rw [level,map_sub,wall_q]
    linarith [(abs_le.mp (graph_height i z)).2]
  change potential z < _
  have hr : rad z ≤ 0 := by unfold rad; nlinarith [norm_nonneg z]
  rw [potential,ramp_vanish hr]
  simp only [he,Finset.sum_const_zero,add_zero]
  exact (ramp_vanish le_rfl).symm.trans_lt ((ramp_lt (by norm_num : (0:ℝ) < 0.005)).mpr
    (by norm_num))

theorem polar_tangent (t : ℝ) :
    fderiv ℝ potential (polar t) (deriv polar t) = 0 := by
  have hd := (potential_smooth.differentiable (by simp) (polar t)).hasFDerivAt.comp_hasDerivAt t
    (polar_smooth.differentiable (by simp) t).hasDerivAt
  have he : potential ∘ polar = fun _ => ramp 0.005 :=
    funext fun s => at_level (polar_front s)
  rw [he] at hd
  exact hd.unique (hasDerivAt_const t _)

theorem tangent_clearance (t r : ℝ) : 1.35 < ‖polar t - r • deriv polar t‖ := by
  by_contra! h
  have hm : potential (polar t - r • deriv polar t) < ramp 0.005 := inner_ball h
  have hd := convex_deriv_bound potential_convex (potential_smooth.differentiable
    (by simp) (polar t)) (polar t - r • deriv polar t)
  rw [sub_right_comm,sub_self,zero_sub,map_neg,map_smul,polar_tangent,smul_zero,
    neg_zero,at_level (polar_front t)] at hd
  linarith

theorem polar_norm (t : ℝ) : ‖polar t‖ = radius t := by
  rw [polar,norm_smul,Real.norm_eq_abs,abs_of_pos (radius_pos t),compass_norm,mul_one]

theorem gram (t : ℝ) :
    ‖polar t‖^2 * speed t ^ 2 - (inner ℝ (polar t) (deriv polar t))^2 = radius t ^ 4 := by
  have hc : inner ℝ (compass t) (compass t) = 1 := by
    rw [real_inner_self_eq_norm_sq,compass_norm,one_pow]
  have hp : inner ℝ (compass t) (turn t) = 0 := by rw [real_inner_comm,turn_perp]
  rw [polar_norm,speed,← real_inner_self_eq_norm_sq,polar_deriv,polar]
  simp only [inner_add_right,inner_add_left,real_inner_smul_left,inner_smul_right,
    turn_unit,hc,turn_perp,hp]
  ring

theorem speed_bound (t : ℝ) : speed t ≤ 5/3 := by
  let r := inner ℝ (polar t) (deriv polar t) / (speed t)^2
  have hn := (speed_pos t).ne'
  have h : ‖polar t - r • deriv polar t‖^2 * speed t^2 = radius t^4 := by
    rw [← gram,norm_sub_sq_real,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,
      inner_smul_right]
    change (‖polar t‖^2 - 2 * (r * inner ℝ (polar t) (deriv polar t)) +
      r^2 * speed t^2) * speed t^2 = _
    unfold r
    field_simp
    ring
  have he : ‖polar t - r • deriv polar t‖ * speed t = radius t^2 := by
    apply (sq_eq_sq₀ (mul_nonneg (norm_nonneg _) (speed_pos t).le) (sq_nonneg _)).mp
    rw [mul_pow, h]
    ring
  have hr := frontier_norm (polar_front t)
  rw [polar_norm] at hr
  nlinarith [mul_lt_mul_of_pos_right (tangent_clearance t r) (speed_pos t),radius_pos t]

theorem perimeter_bound : perimeterL ≤ 10.5 := by
  let f := fun t => (5/3:ℝ)*t - lengthTo t
  have hd (t : ℝ) : HasDerivAt f (5/3 - speed t) t := by
    have h := ((hasDerivAt_id' t).const_mul (5/3)).sub
      (length_smooth.differentiable (by simp) t).hasDerivAt
    rw [mul_one,length_rate] at h
    exact h
  have hm := monotone_of_deriv_nonneg (fun t => (hd t).differentiableAt)
    (fun t => (hd t).deriv.symm ▸ sub_nonneg.mpr (speed_bound t))
  have he := hm two_pi_pos.le
  unfold f at he
  rw [length_zero] at he
  unfold perimeterL
  linarith [pi_lt_d2]

end MinkowskiBilliard.Nine.Wide
