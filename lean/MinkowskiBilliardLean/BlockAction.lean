module

public import MinkowskiBilliardLean.BlockBase

/-! Switch displacements cancel the entire nonconstant part of the action. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff
namespace MinkowskiBilliard

namespace Blocks

open Rank
variable [rk : Rank]



def arg (r : ℝ) := (1+r)^2-1
def height (r : ℝ) := r^2+2*r^3/3
def shift (b : Node) (r : ℝ) := ((m:ℝ)/4) • (arg r • T b - height r • N b)
def place (a : Edge) (x : Param) :=
  point a + if a.2.val = 0 then shift a.1 (rate a.1 x) else 0

theorem shift_projections (b : Node) (r : ℝ) :
    inner ℝ (N b) (shift b r) = -(m:ℝ)/2*height r ∧
    inner ℝ (T b) (shift b r) = (m:ℝ)/2*arg r := by
  obtain ⟨hn,ht,hnt,htn⟩ := planes b
  simp only [shift,inner_sub_right,inner_smul_right,hn,ht,hnt,htn]
  constructor <;> ring

theorem rate_smooth (b : Node) : ContDiff ℝ ∞ (rate b) := by unfold rate; fun_prop

theorem place_smooth (a : Edge) : ContDiff ℝ ∞ (place a) := by
  have hr := rate_smooth a.1
  unfold place
  by_cases h : a.2.val = 0 <;> simp only [h,↓reduceIte,shift,arg,height] <;> fun_prop

@[simp] theorem place_zero (a : Edge) : place a 0 = point a := by
  simp [place,rate,shift,arg,height]

theorem place_start (b : Node) (x : Param) : place (start b) x = point (start b) + shift b (rate b x) :=
  congrArg (point (start b) + ·) (ite_eq_left (show (start b).2.val = 0 from rfl))

theorem place_flat (a : Edge) (h : a.2.val ≠ 0) (x : Param) : place a x = point a := by
  rw [place,ite_eq_right h,add_zero]

def gain (x : Param) (a : Edge) :=
  (Assembly.pull label patch (step.symm a) x - Assembly.pull label patch a x) (place a x - point a)

theorem gain_first (x : Param) (b : Node) :
    gain x (start b) = amp b x * ((m:ℝ)/6) * (3*rate b x^2+rate b x^3) := by
  rw [gain,jump_apply,innerSL_apply_apply,place_start,add_sub_cancel_left,jump_start,
    real_inner_smul_left,inner_add_left,real_inner_smul_left,(shift_projections _ _).1,
    (shift_projections _ _).2,arg,height]
  ring

theorem gain_block (x : Param) (b : Node) :
    ∑ k : Fin (len b.1), gain x ⟨b,k⟩ = gain x (start b) := by
  rw [Fintype.sum_eq_single (⟨0,len_pos _⟩ : Fin (len b.1))]
  · rfl
  intro k hk
  have hn : (⟨b,k⟩ : Edge).2.val ≠ 0 := fun he => hk (Fin.ext he)
  rw [gain,place_flat _ hn,sub_self,map_zero]

theorem gain_pair (x : Param) (i : K) :
    gain x (start ⟨true,i⟩) + gain x (start ⟨false,i⟩) = (m:ℝ) * pairCost x i := by
  simp only [gain_first,amp,rate,pairCost,cost,sign,Bool.false_eq_true,↓reduceIte]
  ring

theorem gain_total (x : Param) : (∑ a, gain x a) = (m:ℝ)*(∑ i, pairCost x i) := by
  rw [Fintype.sum_sigma]
  simp only [gain_block]
  rw [Fintype.sum_sigma,Fintype.sum_bool,← Finset.sum_add_distrib,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => gain_pair x i

theorem constant (x : Param) :
    action step (fun a => Assembly.pull label patch a x) (fun a => place a x) = 2*(m:ℝ) := by
  rw [action_shift _ _ point,base_total]
  change 2*(m:ℝ) - _ + (∑ a, gain x a) = _
  rw [gain_total,sub_add_cancel]

end Blocks
end MinkowskiBilliard
