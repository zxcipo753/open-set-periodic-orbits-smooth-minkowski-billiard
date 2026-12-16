module

public import MinkowskiBilliardLean.BlockAction

/-! The free planes have codimension two at a switch and codimension one at every other contact. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff
namespace MinkowskiBilliard

namespace Blocks

open Rank
variable [rk : Rank]



def two (b : Node) : E →ₗ[ℝ] ℝ × ℝ :=
  (innerSL ℝ (N b)).toLinearMap.prod (innerSL ℝ (T b)).toLinearMap
def one (a : Edge) : E →ₗ[ℝ] ℝ := (innerSL ℝ (wallNormal a)).toLinearMap
def free (a : Edge) := if a.2.val = 0 then LinearMap.ker (two a.1) else LinearMap.ker (one a)

theorem two_surj (b : Node) : Surjective (two b) := by
  rintro ⟨r,s⟩
  obtain ⟨hn,ht,hnt,htn⟩ := planes b
  refine ⟨(r/2) • N b + (s/2) • T b,Prod.ext ?_ ?_⟩ <;>
    simp only [two,LinearMap.prod_apply,Function.prod,ContinuousLinearMap.coe_coe,innerSL_apply_apply,
      inner_add_right,inner_smul_right,hn,ht,hnt,htn] <;> ring

theorem one_surj (a : Edge) : Surjective (one a) := by
  intro t
  have hh : one a (velocity a) ≠ 0 := (crossing a).1.ne
  refine ⟨(t / one a (velocity a)) • velocity a,?_⟩
  rw [map_smul,smul_eq_mul,div_mul_cancel₀ _ hh]

theorem free_start (b : Node) {z : E} (hz : z ∈ free (start b)) :
    inner ℝ (N b) z = 0 ∧ inner ℝ (T b) z = 0 := by
  rw [free,ite_eq_left (show (start b).2.val = 0 from rfl),LinearMap.mem_ker] at hz
  exact ⟨congrArg Prod.fst hz,congrArg Prod.snd hz⟩

theorem free_flat (a : Edge) (h : a.2.val ≠ 0) {z : E} (hz : z ∈ free a) :
    inner ℝ (wallNormal a) z = 0 := by
  rw [free,ite_eq_right h] at hz
  exact LinearMap.mem_ker.mp hz

def defect (a : Edge) : ℕ := if a.2.val = 0 then 1 else 0

theorem free_rank (a : Edge) : Module.finrank ℝ (free a) + defect a = m := by
  by_cases h : a.2.val = 0
  · have hh := (two a.1).finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr (two_surj _),finrank_top,Module.finrank_prod,
      Module.finrank_self,show Module.finrank ℝ E = m+1 from finrank_euclideanSpace_fin] at hh
    rw [free,defect,ite_eq_left h,ite_eq_left h]
    omega
  have hh := (one a).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (one_surj _),finrank_top,Module.finrank_self,
    show Module.finrank ℝ E = m+1 from finrank_euclideanSpace_fin] at hh
  rw [free,defect,ite_eq_right h,ite_eq_right h]
  omega

theorem sum_defect : ∑ a, defect a = Fintype.card J := by
  have hh (b : Node) : ∑ k : Fin (len b.1), defect ⟨b,k⟩ = 1 := by
    rw [Fintype.sum_eq_single (⟨0,len_pos _⟩ : Fin (len b.1))]
    · exact ite_eq_left rfl
    intro k hk
    exact ite_eq_right (fun he => hk (Fin.ext he))
  rw [Fintype.sum_sigma]
  simp [hh,Node,Pieces,J,K,Fintype.card_sigma,mul_comm]

theorem dimension : (∑ a, Module.finrank ℝ (free a)) + Fintype.card J =
    Fintype.card Edge * Fintype.card K := by
  rw [← sum_defect,← Finset.sum_add_distrib]
  simp [free_rank,K]

end Blocks
end MinkowskiBilliard
