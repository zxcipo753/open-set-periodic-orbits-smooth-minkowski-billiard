module

public import MinkowskiBilliardLean.SmoothAssembly

/-! Coordinate planes and their common orthogonal complements in all dimensions, including a zero-dimensional complement in the plane. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff
namespace MinkowskiBilliard

namespace Circular

open Real

variable {m : ℕ}


abbrev Pair := ℝ × ℝ
def UnitPair (a : Pair) : Prop := a.1^2+a.2^2 = 1
def rot (a : Pair) : Pair := (-a.2,a.1)
def dot (a b : Pair) := a.1*b.1+a.2*b.2
def det (a b : Pair) := a.1*b.2-a.2*b.1
def sgn (b : Bool) : ℝ := if b then -1 else 1

def axis : E m := EuclideanSpace.single 0 1
def e (i : K m) : E m := EuclideanSpace.single i.succ 1
def plane (i : K m) (a : Pair) : E m := a.1 • axis + a.2 • e i

@[simp] theorem axis_axis : inner ℝ (axis (m := m)) axis = 1 := by simp [axis]
@[simp] theorem axis_e (i : K m) : inner ℝ axis (e i) = 0 := by
  simp [axis,e,EuclideanSpace.inner_single_left]
@[simp] theorem e_axis (i : K m) : inner ℝ (e i) axis = 0 := by rw [real_inner_comm,axis_e]

theorem e_e (i j : K m) : inner ℝ (e i) (e j) = if i = j then 1 else 0 := by
  simp [e,EuclideanSpace.inner_single_left]
@[simp] theorem e_same (i : K m) : inner ℝ (e i) (e i) = 1 := by rw [e_e,ite_eq_left rfl]

@[simp] theorem axis_plane (i : K m) (a : Pair) : inner ℝ axis (plane i a) = a.1 := by
  rw [plane,inner_add_right,inner_smul_right,inner_smul_right,axis_axis,axis_e,mul_one,mul_zero,add_zero]
@[simp] theorem e_plane (i : K m) (a : Pair) : inner ℝ (e i) (plane i a) = a.2 := by
  rw [plane,inner_add_right,inner_smul_right,inner_smul_right,e_axis,e_same,mul_zero,mul_one,zero_add]

theorem e_disjoint {i j : K m} (h : j ≠ i) (a : Pair) : inner ℝ (e j) (plane i a) = 0 := by
  simp [plane,inner_add_right,inner_smul_right,e_e,h]

@[simp] theorem plane_plane (i : K m) (a b : Pair) : inner ℝ (plane i a) (plane i b) = dot a b := by
  conv_lhs => lhs; rw [plane]
  simp only [inner_add_left,real_inner_smul_left,axis_plane,e_plane,dot]

theorem plane_add (i : K m) (a b : Pair) : plane i (a+b) = plane i a + plane i b := by
  simp only [plane,Prod.fst_add,Prod.snd_add]; module
theorem plane_sub (i : K m) (a b : Pair) : plane i (a-b) = plane i a - plane i b := by
  simp only [plane,Prod.fst_sub,Prod.snd_sub]; module
theorem plane_smul (i : K m) (a : Pair) (t : ℝ) : plane i (t • a) = t • plane i a := by
  simp only [plane,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,smul_add,smul_smul]

theorem plane_inj (i : K m) : Injective (plane i) := by
  intro a b he
  exact Prod.ext (by rw [← axis_plane i a,he,axis_plane]) (by rw [← e_plane i a,he,e_plane])

theorem UnitPair.self {a : Pair} (h : UnitPair a) : dot a a = 1 := by
  simpa [dot,sq,UnitPair] using h
theorem UnitPair.norm {a : Pair} (h : UnitPair a) (i : K m) : ‖plane i a‖ = 1 := by
  have hh := (plane_plane i a a).trans h.self
  rw [real_inner_self_eq_norm_sq] at hh
  nlinarith [norm_nonneg (plane i a)]
theorem UnitPair.rotated {a : Pair} (h : UnitPair a) : UnitPair (rot a) := by
  simpa [UnitPair,rot,add_comm] using h
@[simp] theorem dot_rot (a : Pair) : dot a (rot a) = 0 := by unfold dot rot; simp; ring
@[simp] theorem rot_dot (a : Pair) : dot (rot a) a = 0 := by unfold dot rot; simp; ring
@[simp] theorem sign_sq (b : Bool) : sgn b ^ 2 = 1 := by cases b <;> norm_num [sgn]
@[simp] theorem sgn_flip (b : Bool) : sgn (!b) = -sgn b := by cases b <;> simp [sgn]

def off (i : K m) : U m →L[ℝ] E m :=
  ∑ j ∈ Finset.univ.erase i, (ContinuousLinearMap.proj j).smulRight (e j)

theorem off_apply (i : K m) (u : U m) : off i u = ∑ j ∈ Finset.univ.erase i, u j • e j := by
  simp only [off,sum_apply,ContinuousLinearMap.smulRight_apply,ContinuousLinearMap.proj_apply]

theorem off_same (i : K m) {u w : U m} (h : ∀ j, j ≠ i → u j = w j) : off i u = off i w := by
  rw [off_apply,off_apply]
  exact Finset.sum_congr rfl fun j hj => by rw [h j (Finset.mem_erase.mp hj).1]

@[simp] theorem plane_off (i : K m) (a : Pair) (u : U m) : inner ℝ (plane i a) (off i u) = 0 := by
  rw [real_inner_comm,off_apply,sum_inner]
  exact Finset.sum_eq_zero fun j hj => by
    rw [real_inner_smul_left,e_disjoint (Finset.mem_erase.mp hj).1,mul_zero]

@[simp] theorem off_plane (i : K m) (a : Pair) (u : U m) : inner ℝ (off i u) (plane i a) = 0 := by
  rw [real_inner_comm,plane_off]

theorem e_off {i j : K m} (h : j ≠ i) (u : U m) : inner ℝ (e j) (off i u) = u j := by
  rw [off_apply,inner_sum,Finset.sum_eq_single_of_mem j (Finset.mem_erase.mpr
    ⟨h,Finset.mem_univ _⟩)]
  · rw [inner_smul_right,e_same,mul_one]
  intro k _ hk
  rw [inner_smul_right,e_e,ite_eq_right (Ne.symm hk),mul_zero]

theorem off_self (i : K m) (u : U m) : inner ℝ (off i u) (off i u) = passive i u := by
  conv_lhs => lhs; rw [off_apply]
  rw [sum_inner]
  exact Finset.sum_congr rfl fun j hj => by
    rw [real_inner_smul_left,e_off (Finset.mem_erase.mp hj).1,sq]

end Circular
end MinkowskiBilliard
