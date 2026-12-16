module

public import MinkowskiBilliardLean.BlockJump

/-! Summing the reference action across one block and then around both sweeps of the coordinates. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff
namespace MinkowskiBilliard

namespace Blocks

open Rank
variable [rk : Rank]



def cost (s : Bool) (t : ℝ) := t^2 - (if s then (-4/3:ℝ) else 0)*t^3 - sign s / 3*t^4
def pairCost (x : Param) (i : K) := cost false (x (i,false)) + cost true (x (i,true))
def blockCost (x : Param) (b : Node) := ∑ i, cost (active b i) (tuple b x i)

theorem sum_cost (b : Node) (x : Param) :
    blockCost x b = norm2 (tuple b x) - weight b (tuple b x) := by
  simp only [blockCost,cost,norm2,weight,cubic,fourth,Finset.sum_sub_distrib]
  ring

theorem complementary (i : K) (x : Param) :
    blockCost x ⟨true,i⟩ + blockCost x ⟨false,i⟩ = ∑ j, pairCost x j := by
  rw [blockCost,blockCost,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : j.val ≤ i.val <;> simp [tuple,active,h,pairCost,add_comm]

def baseAction (x : Param) (a : Edge) :=
  Assembly.pull label patch a x (point (step a) - point a)

theorem base_flight (x : Param) (a : Edge) :
    baseAction x a = (entry a).L +
      ((entry a).L*(entry a).D.dot (entry a).v)*(norm2 (tuple a.1 x)/2) +
      ((entry a).L*(entry a).E.dot (entry a).v)*weight a.1 (tuple a.1 x) := by
  rw [baseAction,chord,pull_apply,innerSL_apply_apply,mom,vector,inner_smul_right]
  simp only [inner_add_left,real_inner_smul_left,real_inner_self_eq_norm_sq,v_unit]
  rw [real_inner_comm (velocity a) (transverse a (tuple a.1 x)),v_transverse,acc,corr,velocity,embed_inner,embed_inner]
  ring

theorem base_block (x : Param) (b : Node) :
    ∑ k : Fin (len b.1), baseAction x ⟨b,k⟩ = 1 - blockCost x b := by
  obtain ⟨hl,hd,he⟩ := totals b.1 (next b).1
  simp only [base_flight,entry,rowK,key,Finset.sum_add_distrib,← Finset.sum_mul]
  rw [hl,hd,he,sum_cost]
  ring

theorem base_total (x : Param) :
    action step (fun i => Assembly.pull label patch i x) point =
      2*(m:ℝ) - (m:ℝ)*(∑ j, pairCost x j) := by
  change (∑ a : Edge, baseAction x a) = _
  rw [Fintype.sum_sigma]
  simp only [base_block]
  rw [Fintype.sum_sigma,Fintype.sum_bool,← Finset.sum_add_distrib]
  have hp (i : K) : (1 - blockCost x ⟨true,i⟩) + (1 - blockCost x ⟨false,i⟩) =
      2 - ∑ j, pairCost x j := by rw [← complementary i x]; ring
  simp only [hp,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  ring

end Blocks
end MinkowskiBilliard
