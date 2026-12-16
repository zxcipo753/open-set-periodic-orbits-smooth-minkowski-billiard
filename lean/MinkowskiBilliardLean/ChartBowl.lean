module

public import MinkowskiBilliardLean.ChartJoin

/-! Positive chart Hessian and linear bounds for a smooth radial comparison function. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff
namespace MinkowskiBilliard

namespace Caps
open Real Smoothing

variable {d : ℕ} {x v : V d} {f g : V d → ℝ}


def bowl (r : ℝ) (x : V d) := √(r^2 + ‖x‖^2)

variable {r : ℝ}

theorem bowl_sq (r : ℝ) (x : V d) : bowl r x ^ 2 = r^2 + ‖x‖^2 := sq_sqrt (by positivity)
theorem bowl_pos (hr : 0 < r) (x : V d) : 0 < bowl r x := by unfold bowl; positivity

theorem bowl_zero (hr : 0 < r) : bowl r (0 : V d) = r := by
  simp [bowl,Real.sqrt_sq hr.le]

theorem bowl_bounds (hr : 0 < r) (x : V d) : ‖x‖ ≤ bowl r x ∧ bowl r x ≤ r + ‖x‖ := by
  constructor
  · rw [← sq_le_sq₀ (norm_nonneg _) (bowl_pos hr x).le,bowl_sq]
    nlinarith
  · rw [← sq_le_sq₀ (bowl_pos hr x).le (by positivity),bowl_sq]
    nlinarith [mul_nonneg hr.le (norm_nonneg x)]

theorem bowl_smooth (hr : 0 < r) : ContDiff ℝ ∞ (bowl r : V d → ℝ) :=
  (contDiff_const.add (contDiff_norm_sq ℝ)).sqrt
    (by intro x; change r^2 + ‖x‖^2 ≠ 0; positivity)

theorem bowl_line (hr : 0 < r) (x v : V d) (t : ℝ) :
    HasDerivAt (fun s : ℝ => bowl r (x+s • v))
      (inner ℝ (x+t • v) v / bowl r (x+t • v)) t := by
  have hh := (((line_hasDerivAt x v t).norm_sq).const_add (r^2)).sqrt (by positivity)
  unfold bowl
  convert hh using 1
  field_simp

theorem bowl_strong (hr : 0 < r) (x : V d) : StrongAt (bowl r) x := by
  refine ⟨(bowl_smooth hr).contDiffAt,fun v hv => ?_⟩
  rw [← line_second (bowl_smooth hr).contDiffAt,
    show deriv (fun t : ℝ => bowl r (x+t • v)) = (fun t => inner ℝ (x+t • v) v / bowl r (x+t • v))
      from funext fun t => (bowl_line hr x v t).deriv]
  have hd : HasDerivAt (fun t : ℝ => inner ℝ (x+t • v) v) (‖v‖^2) 0 := by
    simp only [inner_add_left,real_inner_smul_left,real_inner_self_eq_norm_sq]
    exact ((hasDerivAt_id' 0).mul_const (‖v‖^2)).const_add _ |>.congr_deriv (one_mul _)
  have he := hd.fun_div (bowl_line hr x v 0) (bowl_pos hr _).ne'
  rw [he.deriv]
  simp only [zero_smul,add_zero]
  have hp := bowl_pos hr x
  apply div_pos _ (sq_pos_of_pos hp)
  have hc := sq_le_sq.mpr ((abs_real_inner_le_norm x v).trans (le_abs_self _))
  rw [mul_pow] at hc
  have h₀ : 0 < ‖v‖^2 * r^2 := mul_pos (sq_pos_of_pos (norm_pos_iff.mpr hv)) (sq_pos_of_pos hr)
  field_simp
  nlinarith [congrArg (fun z => ‖v‖^2*z) (bowl_sq r x)]

theorem StrongAt.affine (hf : StrongAt f x) (a : ℝ) {b : ℝ} (hb : 0 < b) :
    StrongAt (fun y => a+b*f y) x := by
  have hs : ContDiffAt ℝ ∞ (fun y => a+b*f y) x :=
    contDiffAt_const.add (contDiffAt_const.mul hf.1)
  refine ⟨hs,fun v hv => ?_⟩
  rw [← line_second hs]
  let F := fun t : ℝ => f (x+t • v)
  have hc : ContDiffAt ℝ ∞ F 0 :=
    (show ContDiffAt ℝ ∞ f (x+(0:ℝ) • v) by simpa using hf.1).comp
      (f := fun t : ℝ => x+t • v) 0 (by fun_prop)
  have he : deriv (fun t : ℝ => a+b*F t) =ᶠ[𝓝 0] fun t => b*deriv F t := by
    filter_upwards [(hc.of_le (by simp : (1:ℕ∞ω) ≤ ∞)).eventually (by simp)] with t ht
    exact (((ht.differentiableAt one_ne_zero).hasDerivAt.const_mul b).const_add a).deriv
  change 0 < deriv (deriv (fun t : ℝ => a+b*F t)) 0
  rw [he.deriv_eq,(((smooth_deriv hc).differentiableAt (by simp)).hasDerivAt.const_mul b).deriv]
  exact mul_pos hb ((hf.2 v hv).trans_eq (line_second hf.1 v).symm)

end Caps
end MinkowskiBilliard
