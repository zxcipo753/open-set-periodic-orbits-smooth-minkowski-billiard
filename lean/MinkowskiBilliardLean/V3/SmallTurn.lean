module

public import MinkowskiBilliardLean.V3.RoundComparison

/-! Quadratic support error at grazing by differentiating momentum on a chord and using its radial kernel. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff
namespace MinkowskiBilliard.V3.Triangle


open scoped RealInnerProductSpace
variable {d k : ℕ} {F G : Gauge d} {x z : V d} {ε : ℝ}

def errorP (F G : Gauge d) (x : V d) := momentum F x - momentum G x

theorem error_derivative (hF : SmoothNorm F) (hG : SmoothNorm G) (hx : x ≠ 0) :
    HasFDerivAt (errorP F G) (H F x - H G x) x :=
  (hF.momentum_diff hx).hasFDerivAt.sub (hG.momentum_diff hx).hasFDerivAt

theorem small_turn (hF : SmoothNorm F) (hG : SmoothNorm G)
    (he : (G : V d → ℝ) = norm) (hk : 2 ≤ k) (hc : Circular.Close k ε F)
    (hε : 0 ≤ ε) (hz : ‖z‖ = 1) (hd : ‖z-x‖ ≤ 1/2) :
    ‖errorP F G z - errorP F G x‖ ≤ 2*ε*‖z-x‖ ∧
    |(errorP F G z - errorP F G x) z| ≤ 2*ε*‖z-x‖^2 := by
  let S := Metric.closedBall z ‖z-x‖
  have hs : Convex ℝ S := convex_closedBall _ _
  have hx' : x ∈ S := by rw [Metric.mem_closedBall,dist_comm,dist_eq_norm]
  have hz' : z ∈ S := Metric.mem_closedBall_self (norm_nonneg _)
  have hu (y) (hy : y ∈ S) : ‖z-y‖ ≤ ‖z-x‖ := by
    rw [Metric.mem_closedBall,dist_comm,dist_eq_norm] at hy; exact hy
  have hn (y) (hy : y ∈ S) : 1/2 ≤ ‖y‖ := by linarith [norm_sub_norm_le z y,hu y hy]
  have hm (y) (hy : y ∈ S) : y ≠ 0 := norm_ne_zero_iff.mp (by linarith [hn y hy])
  have ha (y) (hy : y ∈ S) := error_derivative hF hG (hm y hy)
  have hb (y) (hy : y ∈ S) := annulus_error hF hG he hk hc (hn y hy)
  constructor
  · apply hs.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
      (fun y hy => (ha y hy).differentiableAt) _ hx' hz'
    intro y hy
    rw [(ha y hy).fderiv]
    exact hb y hy
  let f := fun y => errorP F G y z
  have hf (y) (hy : y ∈ S) := (ha y hy).clm_apply (hasFDerivAt_const z y)
  have hbound (y) (hy : y ∈ S) : ‖fderiv ℝ f y‖ ≤ 2*ε*‖z-x‖ := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro u
    have hv : (H F y - H G y) u y = 0 := by
      rw [sub_apply,sub_apply,show H F y u y = 0 from Assembly.momentum_radial hF (hm y hy) u,
        show H G y u y = 0 from Assembly.momentum_radial hG (hm y hy) u,sub_self]
    rw [show fderiv ℝ f y = _ from (hf y hy).fderiv]
    change ‖errorP F G y 0 + (H F y - H G y) u z‖ ≤ _
    rw [map_zero,zero_add,← sub_zero ((H F y - H G y) u z),← hv,← map_sub]
    calc
      _ ≤ ‖(H F y - H G y) u‖ * ‖z-y‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ (2*ε*‖u‖)*‖z-x‖ := mul_le_mul
        ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right (hb y hy) (norm_nonneg u)))
        (hu y hy) (norm_nonneg _) (by positivity)
      _ = _ := by ring
  have hh := hs.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := f)
    (fun y hy => (hf y hy).differentiableAt) hbound hx' hz'
  rw [sub_apply,← Real.norm_eq_abs,sq,← mul_assoc]
  exact hh

end MinkowskiBilliard.V3.Triangle
