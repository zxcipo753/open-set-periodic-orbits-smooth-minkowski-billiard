module

public import MinkowskiBilliardLean.BlockOrder

/-! Embedding the ordered rational triples into a common axis and two consecutive switch axes. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff
namespace MinkowskiBilliard

namespace Blocks

open Rank
variable [rk : Rank]


abbrev E := V (m+1)
def axis : E := EuclideanSpace.single 0 1
def e (i : K) : E := EuclideanSpace.single i.succ 1

@[simp] theorem axis_axis : inner ℝ axis axis = 1 := by
  simp [axis]

@[simp] theorem axis_e (i : K) : inner ℝ axis (e i) = 0 := by
  simp [axis,e,EuclideanSpace.inner_single_left]

@[simp] theorem e_axis (i : K) : inner ℝ (e i) axis = 0 := by rw [real_inner_comm,axis_e]

theorem e_e (i j : K) : inner ℝ (e i) (e j) = if i = j then 1 else 0 := by
  simp [e,EuclideanSpace.inner_single_left]

@[simp] theorem e_same (i : K) : inner ℝ (e i) (e i) = 1 := by rw [e_e,ite_eq_left rfl]

def embed (b : Node) (x : Triple ℝ) : E :=
  x.x • axis + x.y • e b.2 + x.z • e (next b).2

theorem embed_plus (b : Node) (x y : Triple ℝ) :
    embed b (x.plus y) = embed b x + embed b y := by
  simp only [embed,Triple.plus]
  module

theorem embed_diff (b : Node) (x y : Triple ℝ) :
    embed b (x.diff y) = embed b x - embed b y := by
  simp only [embed,Triple.diff]
  module

theorem embed_scale (b : Node) (x : Triple ℝ) (t : ℝ) :
    embed b (x.scale t) = t • embed b x := by
  simp only [embed,Triple.scale]
  module

@[simp] theorem axis_embed (b : Node) (x : Triple ℝ) : inner ℝ axis (embed b x) = x.x := by
  simp only [embed,inner_add_right,inner_smul_right,axis_e,axis_axis,mul_zero,mul_one,add_zero]

theorem e_embed (b : Node) (x : Triple ℝ) (i : K) :
    inner ℝ (e i) (embed b x) = (if i = b.2 then x.y else 0) +
      (if i = (next b).2 then x.z else 0) := by
  simp [embed,inner_add_right,inner_smul_right,e_e,mul_ite]

@[simp] theorem source_embed (b : Node) (x : Triple ℝ) : inner ℝ (e b.2) (embed b x) = x.y := by
  rw [e_embed,ite_eq_left rfl,ite_eq_right (different b),add_zero]

@[simp] theorem target_embed (b : Node) (x : Triple ℝ) : inner ℝ (e (next b).2) (embed b x) = x.z := by
  rw [e_embed,ite_eq_right (different b).symm,ite_eq_left rfl,zero_add]

theorem passive (b : Node) (x : Triple ℝ) {i : K} (h : i ≠ b.2) (h' : i ≠ (next b).2) :
    inner ℝ (e i) (embed b x) = 0 := by rw [e_embed,ite_eq_right h,ite_eq_right h',add_zero]

@[simp] theorem embed_inner (b : Node) (x y : Triple ℝ) :
    inner ℝ (embed b x) (embed b y) = x.dot y := by
  conv_lhs => lhs; rw [embed]
  simp only [inner_add_left,real_inner_smul_left,axis_embed,source_embed,target_embed,Triple.dot]

def collapse : E →L[ℝ] ℝ := ∑ i : K, innerSL ℝ (e i)

@[simp] theorem collapse_embed (b : Node) (x : Triple ℝ) : collapse (embed b x) = x.y + x.z := by
  simp only [collapse,sum_apply,innerSL_apply_apply,e_embed,Finset.sum_add_distrib,Fintype.sum_ite_eq']

def velocity (a : Edge) := embed a.1 (entry a).v
def point (a : Edge) := embed a.1 (entry a).q
def acc (a : Edge) := embed a.1 (entry a).D
def corr (a : Edge) := embed a.1 (entry a).E

theorem v_unit (a : Edge) : ‖velocity a‖ = 1 := by
  have h : inner ℝ (velocity a) (velocity a) = 1 := (embed_inner _ _ _).trans (data (key a)).frame.1
  rw [real_inner_self_eq_norm_sq] at h
  nlinarith [norm_nonneg (velocity a)]

theorem radial (a : Edge) : inner ℝ (acc a) (velocity a) < 0 := by
  rw [acc,velocity,embed_inner]; exact (data (key a)).curved

end Blocks
end MinkowskiBilliard
