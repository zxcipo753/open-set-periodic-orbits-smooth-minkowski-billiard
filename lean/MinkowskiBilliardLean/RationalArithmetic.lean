module

public import MinkowskiBilliardLean.SpecGate
public import Mathlib.Tactic.FieldSimp

/-! Small rational expressions for the finite block certificate. The denominator field stores the positive denominator minus one. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff
namespace MinkowskiBilliard

namespace Blocks


structure Frac where
  z : ℤ
  d : ℕ

namespace Frac

def den (x : Frac) := x.d + 1
def coe (x : Frac) : ℝ := (x.z : ℝ) / (x.den : ℝ)

instance : Zero Frac := ⟨⟨0,0⟩⟩
instance : One Frac := ⟨⟨1,0⟩⟩
instance : Neg Frac := ⟨fun x => ⟨-x.z,x.d⟩⟩
instance : Add Frac := ⟨fun x y => ⟨x.z * y.den + y.z * x.den,x.den * y.den - 1⟩⟩
instance : Sub Frac := ⟨fun x y => x + -y⟩
instance : Mul Frac := ⟨fun x y => ⟨x.z*y.z,x.den * y.den - 1⟩⟩

def eqb (x y : Frac) := decide (x.z * (y.den : ℤ) = y.z * (x.den : ℤ))
def ltb (x y : Frac) := decide (x.z * (y.den : ℤ) < y.z * (x.den : ℤ))

theorem pos (x : Frac) : 0 < x.den := Nat.succ_pos _
theorem pos' (x : Frac) : (0:ℝ) < x.den := by exact_mod_cast pos x

@[simp] theorem zero : coe 0 = 0 := by change (0:ℤ) / ((1:ℕ):ℝ) = 0; norm_num
@[simp] theorem one : coe 1 = 1 := by change (1:ℤ) / ((1:ℕ):ℝ) = 1; norm_num

@[simp] theorem neg (x : Frac) : coe (-x) = -coe x := by
  change ((-x.z : ℤ) : ℝ) / x.den = -((x.z : ℝ) / x.den)
  rw [Int.cast_neg,neg_div]

theorem den_mul (x y : Frac) : x.den * y.den - 1 + 1 = x.den * y.den :=
  Nat.sub_add_cancel (Nat.mul_pos x.pos y.pos)

@[simp] theorem add (x y : Frac) : coe (x+y) = coe x + coe y := by
  change ((x.z * (y.den : ℤ) + y.z * (x.den : ℤ) : ℤ) : ℝ) /
    ((x.den * y.den - 1 + 1 : ℕ) : ℝ) = coe x + coe y
  rw [den_mul]
  unfold coe
  push_cast
  have hx := x.pos'
  have hy := y.pos'
  field_simp

@[simp] theorem sub (x y : Frac) : coe (x-y) = coe x - coe y := by
  change coe (x + -y) = _
  rw [add,neg,sub_eq_add_neg]

@[simp] theorem mul (x y : Frac) : coe (x*y) = coe x * coe y := by
  change ((x.z*y.z : ℤ):ℝ) / ((x.den * y.den - 1 + 1 : ℕ) : ℝ) = coe x * coe y
  rw [den_mul,Int.cast_mul,Nat.cast_mul,mul_div_mul_comm]
  rfl

@[simp] theorem eqb_true (x y : Frac) : eqb x y = true ↔ coe x = coe y := by
  rw [eqb,decide_eq_true_eq,coe,coe,div_eq_div_iff x.pos'.ne' y.pos'.ne']
  norm_cast

@[simp] theorem ltb_true (x y : Frac) : ltb x y = true ↔ coe x < coe y := by
  rw [ltb,decide_eq_true_eq,coe,coe,div_lt_div_iff₀ x.pos' y.pos']
  norm_cast

@[simp] theorem eqb_false (x y : Frac) : eqb x y = false ↔ coe x ≠ coe y := by
  rw [← Bool.not_eq_true,eqb_true]

end Frac

end Blocks
end MinkowskiBilliard
