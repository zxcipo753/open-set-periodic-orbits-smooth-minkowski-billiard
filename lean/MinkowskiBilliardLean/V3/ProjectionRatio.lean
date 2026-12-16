module

public import MinkowskiBilliardLean.V3.MovingSlope

/-! Two-sided comparison of the momentum projections and angular Hessians down to zero turn. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff RealInnerProductSpace
namespace MinkowskiBilliard.V3.Triangle.Regular



open Tilt
variable {F : Gauge 2} {ε : ℝ} {k : ℕ}
def factor (ε : ℝ) := (1+4*ε)*(1+64*ε)

theorem projection_error (hF : SmoothNorm F) (hk : 2 ≤ k) (hc : Circular.Close k ε F)
    (hε : 0 ≤ ε) {x y : Plane} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    |(momentum F x - momentum F y) x - ‖x-y‖^2/2| ≤ 8*ε*‖x-y‖^2 := by
  obtain ⟨G,hG,he⟩ := Equilateral.round_exists 2
  have hh := (turn_error hF hG he hk hc hε hy hx).2
  have heq : (momentum G x - momentum G y) x = ‖x-y‖^2/2 := by
    rw [sub_apply,round_unit he hx,round_unit he hy,real_inner_self_eq_norm_sq,
      norm_sub_sq_real,hx,hy,real_inner_comm x y]
    ring
  have hu : errorP F G x - errorP F G y =
      (momentum F x - momentum F y) - (momentum G x - momentum G y) := by unfold errorP;abel
  rw [hu,sub_apply,heq] at hh
  exact hh

theorem projection_pair (hF : SmoothNorm F) (hk : 2 ≤ k) (hc : Circular.Close k ε F)
    (hε : 0 ≤ ε) (he : ε ≤ 1/32) (x y : Side 2) (hn : jump F x y 0 ≠ 0) :
    0 < jump F x y 0 (x.dir 0) ∧ 0 < -jump F x y 0 (y.dir 0) ∧
    jump F x y 0 (x.dir 0) ≤ (1+64*ε)*(-jump F x y 0 (y.dir 0)) ∧
    -jump F x y 0 (y.dir 0) ≤ (1+64*ε)*jump F x y 0 (x.dir 0) := by
  rw [jump_base hF] at hn ⊢
  have hne : x.dir 0 ≠ y.dir 0 := by intro e;rw [e,sub_self] at hn;exact hn rfl
  have hd := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne))
  have hx := abs_le.mp (projection_error hF hk hc hε x.unit y.unit)
  have hy := abs_le.mp (projection_error hF hk hc hε y.unit x.unit)
  rw [norm_sub_rev (y.dir 0),← neg_sub (momentum F (x.dir 0)) (momentum F (y.dir 0)),neg_apply] at hy
  have ha := (jump_bounds hF hk hc hε he y.unit x.unit).2
  have hb := (jump_bounds hF hk hc hε he x.unit y.unit).2
  rw [norm_sub_rev (y.dir 0),← neg_sub (momentum F (x.dir 0)) (momentum F (y.dir 0)),neg_apply] at hb
  refine ⟨by linarith,by linarith,?_,?_⟩
  · linarith [mul_le_mul_of_nonneg_left hb hε]
  linarith [mul_le_mul_of_nonneg_left ha hε]

theorem rad_error (hk : 2 ≤ k) (hc : Circular.Close k ε F) (x : Side 2) :
    |rad F x 0 - 1| ≤ ε := by
  have h := tangent_error hk hc x.unit (ortho _)
  let ht := H F (x.dir 0) (R (x.dir 0)) - innerSL ℝ (R (x.dir 0))
  have he := (ht.le_opNorm (R (x.dir 0))).trans (mul_le_mul_of_nonneg_right h (norm_nonneg _))
  unfold ht at he
  rw [sub_apply,innerSL_apply_apply,real_inner_self_eq_norm_sq,unitR x.unit,one_pow,mul_one,mul_one,
    Real.norm_eq_abs] at he
  exact he

theorem compare {x y u v : ℝ} (hε : 0 ≤ ε) (he : ε ≤ 1/32)
    (hx : |x-1| ≤ ε) (hy : |y-1| ≤ ε) (hu : 0 < u)
    (h : u ≤ (1+64*ε)*v) : x*u ≤ factor ε*(y*v) := by
  have hy' : 1/2 ≤ y := by linarith [abs_le.mp hy]
  have hz : x ≤ (1+4*ε)*y := by
    linarith [abs_le.mp hx,abs_le.mp hy,mul_le_mul_of_nonneg_left hy' hε]
  have hp : 0 < y := by linarith
  exact (mul_le_mul hz h hu.le (by positivity)).trans_eq (by unfold factor;ring)

end MinkowskiBilliard.V3.Triangle.Regular
