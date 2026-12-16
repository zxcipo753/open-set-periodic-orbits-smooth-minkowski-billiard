module

public import MinkowskiBilliardLean.Perspective
public import MinkowskiBilliardLean.CloseProfiles

/-! Mixed derivatives of a perspective in arbitrary directions, for operator-norm estimates. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff
namespace MinkowskiBilliard

namespace Smoothing
open Real

variable {d : ℕ} {L T : V d →L[ℝ] ℝ} {x v : V d} {t : ℝ} {H : ℝ → ℝ}

theorem mixed_line (hH : StrongProfile H) (hL : L (x+t • v) ≠ 0) (w : V d) :
    HasDerivAt (fun r : ℝ => variation L T H w (x+r • v))
      (deriv (deriv H) (ratio L T (x+t • v)) *
        (T v - ratio L T (x+t • v) * L v) *
        (T w - ratio L T (x+t • v) * L w) / L (x+t • v)) t := by
  have hr := ratio_line (T := T) hL
  have hd := (hH.1.differentiable (by simp) _).hasDerivAt.comp t hr
  have hd' := ((contDiff_infty_iff_deriv.mp hH.1).2.differentiable (by simp) _).hasDerivAt.comp t hr
  have he := (hd.const_mul (L w)).add (hd'.mul ((hr.mul_const (L w)).const_sub (T w)))
  convert he using 1 <;> try rfl
  simp only [comp_apply]
  ring

set_option maxHeartbeats 800000 in
theorem mixed_derivative (hH : StrongProfile H) (hL : L x ≠ 0) (v w : V d) :
    fderiv ℝ (fderiv ℝ (liftProfile L T H)) x v w =
      deriv (deriv H) (ratio L T x) * (T v - ratio L T x * L v) *
        (T w - ratio L T x * L w) / L x := by
  have hx : L (x + (0:ℝ) • v) ≠ 0 := by simpa
  have hd : ContDiffAt ℝ 1 (fderiv ℝ (liftProfile L T H)) (x + (0:ℝ) • v) :=
    (lift_smooth hH hx).fderiv_right (by simp)
  have h := ((hd.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt 0
    (line_hasDerivAt x v 0)).clm_apply (hasDerivAt_const 0 w)
  rw [map_zero,add_zero] at h
  have he : (fun r : ℝ => fderiv ℝ (liftProfile L T H) (x+r • v) w) =ᶠ[𝓝 0]
      (fun r : ℝ => variation L T H w (x+r • v)) := by
    filter_upwards [(L.continuous.continuousAt.comp (line_hasDerivAt x v 0).continuousAt).eventually
      (isOpen_ne.mem_nhds hx)] with r hr
    exact lift_fderiv (x := x+r • v) hH hr w
  simpa only [zero_smul,add_zero] using
    h.unique ((mixed_line hH hx w).congr_of_eventuallyEq he)

theorem first_error (hH : StrongProfile H) (hL : L x ≠ 0) (v : V d) :
    fderiv ℝ (liftProfile L T H - liftProfile L T circ) x v =
      L v * (H (ratio L T x) - circ (ratio L T x)) +
      (deriv H (ratio L T x) - deriv circ (ratio L T x)) * (T v - ratio L T x * L v) := by
  rw [fderiv_sub ((lift_smooth hH hL).differentiableAt (by simp))
    ((lift_smooth circ_strong hL).differentiableAt (by simp)), sub_apply,
    lift_fderiv hH hL,lift_fderiv circ_strong hL,variation,variation]
  ring

theorem second_error (hH : StrongProfile H) (hL : L x ≠ 0) (v w : V d) :
    fderiv ℝ (fderiv ℝ (liftProfile L T H - liftProfile L T circ)) x v w =
      (deriv (deriv H) (ratio L T x) - deriv (deriv circ) (ratio L T x)) *
      (T v - ratio L T x * L v) * (T w - ratio L T x * L w) / L x := by
  have he : fderiv ℝ (liftProfile L T H - liftProfile L T circ) =ᶠ[𝓝 x]
      fderiv ℝ (liftProfile L T H) - fderiv ℝ (liftProfile L T circ) := by
    filter_upwards [L.continuous.continuousAt.eventually (isOpen_ne.mem_nhds hL)] with y hy
    exact fderiv_sub ((lift_smooth (T := T) hH hy).differentiableAt (by simp))
      ((lift_smooth circ_strong hy).differentiableAt (by simp))
  have hd {f : ℝ → ℝ} (hf : StrongProfile f) :
      DifferentiableAt ℝ (fderiv ℝ (liftProfile L T f)) x :=
    ((lift_smooth hf hL).fderiv_right (by simp : (1:ℕ∞ω) + 1 ≤ ∞)).differentiableAt one_ne_zero
  rw [he.fderiv_eq (𝕜 := ℝ),fderiv_sub (hd hH) (hd circ_strong),sub_apply,sub_apply,
    mixed_derivative hH hL,mixed_derivative circ_strong hL]
  ring

end Smoothing
end MinkowskiBilliard
