module

public import MinkowskiBilliardLean.V3.PlanarExamples

/-! Planar rotation, covector tangents and the scalar transverse Hessian. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff RealInnerProductSpace
namespace MinkowskiBilliard.V3.Triangle.Regular



open Tilt
abbrev Plane := V 2
abbrev Co := Cov 2

open Isosceles (X Y pt coords norm_sq)

def R : Plane →L[ℝ] Plane := X.smulRight (pt 0 1) - Y.smulRight (pt 1 0)

@[simp] theorem rx (x : Plane) : X (R x) = -Y x := by
  simp [R,ContinuousLinearMap.smulRight_apply]

@[simp] theorem ry (x : Plane) : Y (R x) = X x := by
  simp [R,ContinuousLinearMap.smulRight_apply]

theorem dot (u v : Plane) : ⟪u,v⟫ = X u * X v + Y u * Y v := by
  have h := norm_add_sq_real u v
  simp only [norm_sq,map_add] at h
  linarith

theorem ortho (x : Plane) : ⟪x,R x⟫ = 0 := by rw [dot,rx,ry];ring
theorem preserve (u v : Plane) : ⟪R u,R v⟫ = ⟪u,v⟫ := by rw [dot,dot,rx,ry,rx,ry];ring
theorem skew (u v : Plane) : ⟪u,R v⟫ = -⟪R u,v⟫ := by rw [dot,dot,rx,ry,rx,ry];ring

theorem unitR {x : Plane} (hx : ‖x‖ = 1) : ‖R x‖ = 1 := by
  have h := preserve x x
  rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,hx] at h
  nlinarith [norm_nonneg (R x)]

theorem split_unit {x : Plane} (hx : ‖x‖ = 1) (w : Plane) :
    w = ⟪x,w⟫ • x + ⟪R x,w⟫ • R x := by
  have h := norm_sq x
  rw [hx,one_pow] at h
  apply coords
  · rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,dot,dot,rx,ry]
    linear_combination X w * h
  rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,dot,dot,rx,ry]
  linear_combination Y w * h

def rot : Co →L[ℝ] Plane :=
  (ContinuousLinearMap.apply ℝ ℝ (pt 1 0)).smulRight (pt 0 1) -
  (ContinuousLinearMap.apply ℝ ℝ (pt 0 1)).smulRight (pt 1 0)

theorem rot_dot (p : Co) (x : Plane) : ⟪R x,rot p⟫ = p x := by
  have he : X x • pt 1 0 + Y x • pt 0 1 = x := by apply coords <;> simp
  rw [dot,rx,ry]
  simp [rot,ContinuousLinearMap.smulRight_apply]
  have h := congrArg p he
  rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul] at h
  linarith

theorem rot_zero (p : Co) : p (rot p) = 0 := by
  rw [← rot_dot,real_inner_comm,ortho]

def r (F : Gauge 2) (x : Plane) := H F x (R x) (R x)

theorem matrix {F : Gauge 2} (hf : SmoothNorm F) {x : Plane} (hx : ‖x‖ = 1) (u v : Plane) :
    H F x u v = r F x * ⟪R x,u⟫ * ⟪R x,v⟫ := by
  have hn := norm_ne_zero_iff.mp (show ‖x‖ ≠ 0 by rw [hx];norm_num)
  have h₁ : H F x u x = 0 := Assembly.momentum_radial hf hn u
  have h₂ : H F x x (R x) = 0 := by
    exact ((hf.2.2 _ hn).1.isSymmSndFDerivAt (by simp) x (R x)).trans
      (Assembly.momentum_radial hf hn _)
  conv_lhs => rhs; rw [split_unit hx v]
  rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,h₁,mul_zero,zero_add]
  have he := congrArg (fun z => H F x z (R x)) (split_unit hx u)
  simp only [map_add,map_smul,add_apply,smul_apply,smul_eq_mul,h₂,mul_zero,zero_add] at he
  rw [he,r];ring

end MinkowskiBilliard.V3.Triangle.Regular
