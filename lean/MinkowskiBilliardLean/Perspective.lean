module

public import MinkowskiBilliardLean.LineConvexity

/-! First and second variation of a perspective in linear coordinates. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff
namespace MinkowskiBilliard

namespace Smoothing
open Real

variable {d : ℕ} (L T : V d →L[ℝ] ℝ) (H : ℝ → ℝ)

def ratio (y : V d) := T y / L y
def liftProfile (y : V d) := L y * H (ratio L T y)
def variation (v y : V d) := L v * H (ratio L T y) +
  deriv H (ratio L T y) * (T v - ratio L T y * L v)

variable {L T H} {x : V d} {t : ℝ}

theorem lift_smooth (hH : StrongProfile H) (hL : L x ≠ 0) :
    ContDiffAt ℝ ∞ (liftProfile L T H) x :=
  L.contDiff.contDiffAt.mul (hH.1.contDiffAt.comp x
    (T.contDiff.contDiffAt.div L.contDiff.contDiffAt hL))

theorem ratio_line {v : V d} (hL : L (x + t • v) ≠ 0) :
    HasDerivAt (fun r : ℝ => ratio L T (x + r • v))
      ((T v - ratio L T (x + t • v) * L v) / L (x + t • v)) t := by
  have h := line_hasDerivAt x v t
  have de := (T.hasFDerivAt.comp_hasDerivAt t h).fun_div (L.hasFDerivAt.comp_hasDerivAt t h) hL
  convert de using 1 <;> try rfl
  simp only [comp_apply,ratio]
  field_simp

theorem lift_line {v : V d} (hH : StrongProfile H) (hL : L (x + t • v) ≠ 0) :
    HasDerivAt (fun r : ℝ => liftProfile L T H (x + r • v))
      (variation L T H v (x+t • v)) t := by
  have hd := ((hH.1.differentiable (by simp) _).hasDerivAt.comp t (ratio_line (T := T) hL))
  have he := (L.hasFDerivAt.comp_hasDerivAt t (line_hasDerivAt x v t)).fun_mul hd
  convert he using 1 <;> try rfl
  simp only [variation,comp_apply]
  field_simp

theorem variation_line {v : V d} (hH : StrongProfile H) (hL : L (x+t • v) ≠ 0) :
    HasDerivAt (fun r : ℝ => variation L T H v (x+r • v))
      (deriv (deriv H) (ratio L T (x+t • v)) *
        (T v - ratio L T (x+t • v) * L v)^2 / L (x+t • v)) t := by
  have hr := ratio_line (T := T) hL
  have hd := (hH.1.differentiable (by simp) _).hasDerivAt.comp t hr
  have hd' := ((contDiff_infty_iff_deriv.mp hH.1).2.differentiable (by simp) _).hasDerivAt.comp t hr
  have he := (hd.const_mul (L v)).add (hd'.mul ((hr.mul_const (L v)).const_sub (T v)))
  convert he using 1 <;> try rfl
  simp only [comp_apply]
  ring

theorem lift_fderiv (hH : StrongProfile H) (hL : L x ≠ 0) (v : V d) :
    fderiv ℝ (liftProfile L T H) x v = variation L T H v x := by
  have hx : L (x + (0:ℝ) • v) ≠ 0 := by simpa
  have hd := ((lift_smooth (T := T) hH hx).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt
    0 (line_hasDerivAt x v 0)
  simpa only [zero_smul,add_zero] using hd.unique (lift_line hH hx)

theorem lift_hessian (hH : StrongProfile H) (hL : L x ≠ 0) (v : V d) :
    hessianDiag (liftProfile L T H) x v =
      deriv (deriv H) (ratio L T x) * (T v - ratio L T x * L v)^2 / L x := by
  have hx : L (x + (0:ℝ) • v) ≠ 0 := by simpa
  have hd := dd_line (lift_smooth (T := T) hH hx)
  have he : deriv (fun r : ℝ => liftProfile L T H (x + r • v)) =ᶠ[𝓝 0]
      (fun r : ℝ => variation L T H v (x + r • v)) := by
    filter_upwards [(L.continuous.continuousAt.comp (line_hasDerivAt x v 0).continuousAt).eventually
      (isOpen_ne.mem_nhds hx)] with t ht
    exact (lift_line (T := T) (x := x) (v := v) (t := t) hH ht).deriv
  simpa only [zero_smul,add_zero] using
    hd.unique ((variation_line hH hx).congr_of_eventuallyEq he)

theorem lift_positive (hH : StrongProfile H) (hL : 0 < L x)
    (sep : ∀ v, L v = 0 → T v = 0 → v = 0) (v : V d) (hv : v ≠ 0) :
    0 < hessianDiag (fun y => liftProfile L T H y ^ 2 / 2) x v := by
  rw [energy_hessian (lift_smooth hH hL.ne'),lift_hessian hH hL.ne',lift_fderiv hH hL.ne']
  have hh := hH.2 (ratio L T x)
  by_cases h : T v - ratio L T x * L v = 0
  · have hne : L v ≠ 0 := by
      intro he
      exact hv (sep v he (by simpa [he] using h))
    simp [variation,h]
    exact sq_pos_of_ne_zero (mul_ne_zero hne hh.1.ne')
  · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos (mul_pos hL hh.1)
      (div_pos (mul_pos hh.2 (sq_pos_of_ne_zero h)) hL))

end Smoothing
end MinkowskiBilliard
