module

public import MinkowskiBilliardLean.V4.Odd4n3.OddPeriods

/-! The exact profile Hessian at each center, with a uniform vanishing error bound. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff
namespace MinkowskiBilliard

namespace V4.Many4n3
open Real Size
variable [sz : Size]

open Smoothing

theorem tilt_value (j : Idx) : deriv (tilt j) 0 * M j 0 (Jv j) = 4*b^2*K R j := by
  have hm (y : V 2) := ((M_smooth j).clm_apply (contDiff_const (c := y))).differentiable
    (by simp) 0 |>.hasDerivAt
  have hd := ((hm (v j)).fun_div (hm (Jv j)) (M_Jv_ne j)).neg
  rw [show deriv (tilt j) 0 = _ from hd.deriv,M_v_zero,zero_mul,sub_zero]
  have he := M_Jv_ne j
  rw [curvature]
  field_simp

theorem rate_sq (j : Idx) : (M j 0 (Jv j)) ^ 2 = 4*b^2*(1+R) := by
  rw [M_zero,smul_apply,innerSL_apply_apply,JvJv,smul_eq_mul,mul_one,mul_pow,eps_sq]
  linear_combination 4*b^2*(1+R)*scale

theorem local_radius (j : Idx) {h : ℝ → ℝ} (hh : Germ h) (hm : Matches j h) :
    deriv (deriv h) 0 = (1+R) / K R j := by
  have hd := ((smooth_deriv hh.1.self_of_nhds).differentiableAt (by simp)).hasDerivAt
  have hd' : HasDerivAt (deriv h) (deriv (deriv h) 0) (tilt j 0) := by simpa using hd
  have d₁ := hd'.comp 0 ((tilt_smooth j).self_of_nhds.differentiableAt (by simp)).hasDerivAt
  have d₂ : HasDerivAt (arc j) (M j 0) 0 :=
    ((arc_smooth j).differentiable (by simp) _).hasDerivAt
  have heq := d₁.unique ((d₂.clm_apply (hasDerivAt_const 0 (Jv j))).congr_of_eventuallyEq
    (hm.mono fun _ hx => hx.2))
  rw [map_zero,add_zero] at heq
  apply mul_right_cancel₀ (show 4*b^2*K R j ≠ 0 from (tilt_value j) ▸ (tilt_pos j).ne')
  calc
    _ = (M j 0 (Jv j))^2 := by rw [← tilt_value,← mul_assoc,heq,sq]
    _ = _ := by
      rw [rate_sq]
      have := (K_pos j).ne'
      field_simp

def allowance := 5*R + 3*(2/(2*(n:ℝ)))

theorem bound_K (j : Idx) :
    1/2 ≤ K R j ∧ |K R j - 1| ≤ R + 2/(2*(n:ℝ)) := by
  have hr : 0 ≤ R := sq_nonneg _
  have ho : (0:ℝ) < 2/(2*(n:ℝ)) := div_pos (by norm_num) den_pos
  unfold K coeff
  split
  · unfold firstK
    have hz : 0 ≤ R/n := div_nonneg hr n_pos.le
    have hle : R/n ≤ R := div_le_self hr (by linarith [n_real])
    rcases neg_one_pow_eq_or ℝ j.val with h|h <;> rw [h,abs_le] <;>
      constructor <;> first | linarith [ratio_small] | constructor <;> linarith
  · have hl : -(2/(2*(n:ℝ))) ≤ offset R := by
      unfold offset
      rw [neg_div]
      exact neg_le_neg (div_le_div_of_nonneg_right (by linarith [ratio_small]) den_pos.le)
    have hu : offset R ≤ 0 := by
      unfold offset
      exact div_nonpos_of_nonpos_of_nonneg (by linarith) den_pos.le
    have hlow : -(1/2:ℝ) ≤ offset R := by
      unfold offset
      rw [le_div_iff₀ den_pos]
      linarith [n_real, ratio_small]
    unfold extra
    split <;> rw [abs_le] <;> constructor <;> first | linarith | constructor <;> linarith

theorem allowance_pos : 0 < allowance := by
  unfold allowance
  linarith [show 0 ≤ R from sq_nonneg _, div_pos (by norm_num : (0:ℝ) < 2) den_pos]

theorem radius_error (j : Idx) {h : ℝ → ℝ} (hh : Germ h) (hm : Matches j h) :
    |deriv (deriv h) 0 - 1| < allowance := by
  obtain ⟨hk,he⟩ := bound_K j
  rw [local_radius j hh hm,div_sub_one (K_pos j).ne',abs_div,abs_of_pos (K_pos j),
    div_lt_iff₀ (K_pos j)]
  have ha := mul_le_mul_of_nonneg_left hk allowance_pos.le
  have hz : (0:ℝ) < 2/(2*(n:ℝ)) := div_pos (by norm_num) den_pos
  have hr : 0 ≤ R := sq_nonneg _
  obtain ⟨hl,hu⟩ := abs_le.mp he
  unfold allowance at *
  rw [abs_lt]
  constructor <;> linarith

end V4.Many4n3
end MinkowskiBilliard
