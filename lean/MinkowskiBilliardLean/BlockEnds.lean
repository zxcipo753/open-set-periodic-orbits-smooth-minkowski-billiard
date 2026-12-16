module

public import MinkowskiBilliardLean.BlockFlat

/-! Endpoint frames in the switching plane and passive columns across the switch. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff
namespace MinkowskiBilliard

namespace Blocks

open Rank
variable [rk : Rank]



def vin (b : Node) := C b.1 • axis + (-S b.1) • e b.2
def vout (b : Node) := S b.1 • axis + C b.1 • e b.2
def N (b : Node) := vin b - vout b
def T (b : Node) := (-sign b.1) • (vin b + vout b)

theorem orthogonal (b : Node) :
    inner ℝ (vin b) (vin b) = 1 ∧ inner ℝ (vout b) (vout b) = 1 ∧
    inner ℝ (vin b) (vout b) = 0 ∧ inner ℝ (vout b) (vin b) = 0 := by
  simp only [vin,vout,inner_add_left,inner_add_right,real_inner_smul_left,inner_smul_right,
    axis_e,axis_axis,e_axis,e_same]
  constructor
  · linear_combination CS b.1
  constructor
  · linear_combination CS b.1
  constructor <;> ring

theorem planes (b : Node) : inner ℝ (N b) (N b) = 2 ∧ inner ℝ (T b) (T b) = 2 ∧
    inner ℝ (N b) (T b) = 0 ∧ inner ℝ (T b) (N b) = 0 := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := orthogonal b
  simp only [N,T,inner_sub_left,inner_sub_right,inner_add_left,inner_add_right,
    real_inner_smul_left,inner_smul_right,h₁,h₂,h₃,h₄]
  cases hs : b.1 <;> norm_num [sign]

theorem at_start (b : Node) :
    velocity (start b) = vout b ∧ acc (start b) = (-2:ℝ) • (vin b + vout b) ∧
    corr (start b) = 0 ∧ col (start b) b.2 = sign b.1 • vin b ∧
    ∀ i : K, i ≠ b.2 → col (start b) i = e i := by
  obtain ⟨-,hv,hx,hy,hd,he⟩ := initial_frame b.1 (next b).1
  have h : entry (start b) = row b.1 (next b).1 0 := rfl
  have hc := col_one (start b)
  have hc' := col_two (start b)
  rw [h,hx,embed_scale] at hc
  rw [h,hy] at hc'
  have hs : (start b).1 = b := rfl
  rw [hs] at hc hc'
  rw [velocity,acc,corr,h,hv,hd,he,hs,embed_scale,embed_plus,hc]
  simp only [embed,vin,vout,zero_smul,one_smul,zero_add,add_zero] at hc' ⊢
  refine ⟨trivial,trivial,trivial,trivial,?_⟩
  intro i hi
  by_cases hj : i = (next b).2
  · rwa [hj]
  exact col_rest _ hi hj

theorem at_finish (b : Node) :
    velocity (finish b) = vin (next b) ∧
    acc (finish b) = (-2:ℝ) • (vin (next b) + vout (next b)) ∧
    corr (finish b) = 0 ∧ col (finish b) (next b).2 = -vout (next b) ∧
    ∀ i : K, i ≠ (next b).2 → col (finish b) i = e i := by
  have hl : (finish b).2.val+1 = len b.1 := Nat.sub_add_cancel (len_pos _)
  obtain ⟨-,hv,hx,hy,hd,he⟩ := final_frame b.1 (next b).1 _ hl
  have h : entry (finish b) = row b.1 (next b).1 (finish b).2.val := rfl
  have hc := col_two (finish b)
  have hc' := col_one (finish b)
  rw [h,hy,embed_scale,neg_one_smul] at hc
  rw [h,hx] at hc'
  have hs : (finish b).1 = b := rfl
  rw [hs] at hc hc'
  rw [velocity,acc,corr,h,hv,hd,he,hs,embed_scale,embed_plus,hc]
  simp only [embed,vin,vout,zero_smul,one_smul,zero_add,add_zero] at hc' ⊢
  refine ⟨trivial,trivial,trivial,trivial,?_⟩
  intro i hi
  by_cases hj : i = b.2
  · rwa [hj]
  exact col_rest _ hj hi

end Blocks
end MinkowskiBilliard
