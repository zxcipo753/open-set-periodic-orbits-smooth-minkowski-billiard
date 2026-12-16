module

public import MinkowskiBilliardLean.V3.MovingSupport

/-! Two scalar inequalities for the closing angular speed from convexity at both moving walls. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff RealInnerProductSpace
namespace MinkowskiBilliard.V3.Triangle.Regular



open Tilt
def angular (x : Side 2) := ⟪R (x.dir 0),x.spin⟫

theorem cross_speed (x : Side 2) : ⟪R (x.dir 0),deriv x.edge 0⟫ = x.len 0 * angular x := by
  rw [x.edgeD.deriv,real_inner_smul_right,inner_add_right,real_inner_smul_right,
    real_inner_comm (x.dir 0) (R (x.dir 0)),ortho,mul_zero,add_zero]
  rfl

variable (p : Track 2)

theorem first_sign : 0 ≤ deriv (B p) 0 (deriv p.x.edge 0) := by
  have h := support_rate p.norm p.dom p.ab p.B p.diff p.base
    (jumpD p.norm p.x p.y).differentiableAt (by
      rw [jump,p.baseX,p.baseY,chord_momentum p.norm p.ab,chord_momentum p.norm p.bc]) p.flatB
  have hd := ((p.wallB.comp 0 p.diff).differentiableAt (by simp)).hasDerivAt.sub_const p.a.1
  rw [show deriv p.x.edge 0 = _ from hd.deriv]
  exact h

theorem last_sign : deriv (C p) 0 (deriv p.z.edge 0) ≤ 0 := by
  have h := support_rate p.norm p.dom p.bc p.C p.diffδ p.zero
    (jumpD p.norm p.y p.z).differentiableAt (by
      rw [jump,p.baseY,p.baseZ,chord_momentum p.norm p.bc,chord_momentum p.norm p.ca]) p.flatC
  have hd := ((p.wallC.comp 0 p.diffδ).differentiableAt (by simp)).hasDerivAt.const_sub p.a.1
  rw [show deriv p.z.edge 0 = _ from hd.deriv,map_neg,neg_nonpos]
  exact h

theorem first_slope (hx : p.x.spin = R (p.x.dir 0)) (hp : 0 < B p 0 (p.x.dir 0)) :
    0 ≤ rad p.F p.x 0 * B p 0 (p.x.dir 0) -
      rad p.F p.y 0 * angular p.y * B p 0 (p.y.dir 0) := by
  have h := mul_nonneg (first_sign p) hp.le
  have he := det (B p 0) (p.y.dir 0) (p.x.dir 0) (deriv p.x.edge 0)
  have hh : B p 0 (deriv p.x.edge 0) = 0 := p.hitB
  have hw : angular p.x = 1 := by rw [angular,hx,real_inner_self_eq_norm_sq,unitR p.x.unit,one_pow]
  rw [hh,mul_zero,sub_eq_zero,cross_speed,hw,mul_one] at he
  rw [show deriv (B p) 0 = _ from (jumpD p.norm p.x p.y).deriv,sub_apply,
    matrix p.norm p.x.unit,matrix p.norm p.y.unit,cross_speed] at h
  change 0 ≤ (rad p.F p.x 0 * angular p.x * (p.x.len 0 * angular p.x) -
    rad p.F p.y 0 * angular p.y * _) * _ at h
  rw [hw,sub_mul,mul_assoc (rad p.F p.y 0 * angular p.y),he] at h
  apply nonneg_of_mul_nonneg_right _ p.x.pos
  linarith

theorem last_slope (hp : 0 < -C p 0 (p.z.dir 0)) (hw : angular p.z < 0) :
    rad p.F p.y 0 * angular p.y * C p 0 (p.y.dir 0) ≤
      rad p.F p.z 0 * angular p.z * C p 0 (p.z.dir 0) := by
  have h := mul_nonneg_of_nonpos_of_nonpos (last_sign p) (neg_pos.mp hp).le
  have he := det (C p 0) (p.y.dir 0) (p.z.dir 0) (deriv p.z.edge 0)
  have hh : C p 0 (deriv p.z.edge 0) = 0 := p.hitC
  rw [hh,mul_zero,sub_eq_zero,cross_speed] at he
  rw [show deriv (C p) 0 = _ from (jumpD p.norm p.y p.z).deriv,sub_apply,
    matrix p.norm p.y.unit,matrix p.norm p.z.unit,cross_speed] at h
  change 0 ≤ (rad p.F p.y 0 * angular p.y * _ -
    rad p.F p.z 0 * angular p.z * (p.z.len 0 * angular p.z)) * _ at h
  rw [sub_mul,mul_assoc (rad p.F p.y 0 * angular p.y),he] at h
  apply le_of_mul_le_mul_right _ (mul_pos p.z.pos (neg_pos.mpr hw))
  linarith

end MinkowskiBilliard.V3.Triangle.Regular
