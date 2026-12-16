module

public import MinkowskiBilliardLean.BlockPatch

/-! Transport of the polynomial momentum vector at a flat turn, including every passive slot. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff
namespace MinkowskiBilliard

namespace Blocks

open Rank
variable [rk : Rank]


def tuple (b : Node) (x : Param) : Tuple := fun i => x (i,active b i)
def mom (a : Edge) (x : Param) := vector a (tuple a.1 x)
def jump (a : Edge) (x : Param) := mom (step.symm a) x - mom a x
def wallNormal (a : Edge) := velocity (step.symm a) - velocity a

theorem pull_apply (a : Edge) (x : Param) : Assembly.pull label patch a x = innerSL ℝ (mom a x) := rfl

theorem jump_apply (a : Edge) (x : Param) :
    Assembly.pull label patch (step.symm a) x - Assembly.pull label patch a x =
    innerSL ℝ (jump a x) := by rw [pull_apply,pull_apply,jump,map_sub]

theorem mom_zero (a : Edge) : mom a 0 = velocity a := by
  have ht : tuple a.1 0 = 0 := rfl
  simp [mom,ht,vector,norm2,weight,cubic,fourth]

theorem zero_jump (a : Edge) : jump a 0 = wallNormal a := by
  rw [jump,mom_zero,mom_zero]; rfl

theorem next_ne (a : Edge) : step a ≠ a := by
  intro e
  have hh : point (step a) - point a ≠ 0 := by
    rw [chord]
    exact smul_ne_zero (data (key a)).pos.ne' (norm_ne_zero_iff.mp ((v_unit a).trans_ne one_ne_zero))
  apply hh
  rw [e,sub_self]

theorem crossing (a : Edge) :
    inner ℝ (wallNormal a) (velocity a) < 0 ∧
    0 < inner ℝ (wallNormal (step a)) (velocity a) := by
  have hc (i j : Edge) (h : i ≠ j) : inner ℝ (velocity i) (velocity j) < 1 := by
    have hn : velocity i ≠ velocity j := fun he => axes.2 i j h
      (Submodule.mem_span_singleton.mpr ⟨1,by rw [one_smul,he]⟩)
    have ht := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hn))
    rw [norm_sub_sq_real,v_unit,v_unit] at ht
    linarith
  have hp : step.symm a ≠ a := by
    intro he
    exact next_ne a ((congrArg step he.symm).trans (step.apply_symm_apply a))
  rw [wallNormal,wallNormal,Equiv.symm_apply_apply,inner_sub_left,inner_sub_left,
    real_inner_self_eq_norm_sq,v_unit,one_pow]
  exact ⟨sub_neg.mpr (hc _ _ hp),sub_pos.mpr (hc _ _ (next_ne a))⟩

variable {a b : Edge}

theorem col_difference (he : b.1 = a.1) (ht : Turn (entry a) (entry b)) (i : K) :
    ∃ t : ℝ, col b i - col a i = t • (velocity b - velocity a) := by
  by_cases hi : i = a.1.2
  · have hi' : i = b.1.2 := by rw [he]; exact hi
    obtain ⟨t,h⟩ := ht.colX
    refine ⟨t,?_⟩
    rw [show col b i = _ from hi'.symm ▸ col_one b,hi,col_one,velocity,velocity,he,
      ← embed_diff,← embed_diff,h,embed_scale]
  by_cases hj : i = (next a.1).2
  · have hj' : i = (next b.1).2 := by rw [he]; exact hj
    obtain ⟨t,h⟩ := ht.colY
    refine ⟨t,?_⟩
    rw [show col b i = _ from hj'.symm ▸ col_two b,hj,col_two,velocity,velocity,he,
      ← embed_diff,← embed_diff,h,embed_scale]
  exact ⟨0,by rw [col_rest b (by rwa [he]) (by rwa [he]),col_rest a hi hj,sub_self,zero_smul]⟩

theorem flat_difference (he : b.1 = a.1) (ht : Turn (entry a) (entry b)) (x : Param) :
    ∃ t : ℝ, mom a x - mom b x = t • (velocity a - velocity b) := by
  obtain ⟨d,hd⟩ := ht.colD
  obtain ⟨c,hc⟩ := ht.colE
  have hD : acc b - acc a = d • (velocity b - velocity a) := by
    rw [acc,acc,velocity,velocity,he,← embed_diff,← embed_diff,hd,embed_scale]
  have hE : corr b - corr a = c • (velocity b - velocity a) := by
    rw [corr,corr,velocity,velocity,he,← embed_diff,← embed_diff,hc,embed_scale]
  choose t ht' using col_difference he ht
  let u := tuple a.1 x
  let z := ∑ i, u i*t i
  have hT : transverse b u - transverse a u = z • (velocity b - velocity a) := by
    rw [transverse_apply,transverse_apply,← Finset.sum_sub_distrib,show z = ∑ i, u i*t i from rfl,Finset.sum_smul]
    apply Finset.sum_congr rfl
    intro i _
    rw [← smul_sub,ht',smul_smul]
  refine ⟨1+2*z+(norm2 u/2)*d+weight a.1 u*c,?_⟩
  rw [mom,mom,he,vector,vector,he,← show u = tuple a.1 x from rfl,eq_add_of_sub_eq hT,eq_add_of_sub_eq hD,eq_add_of_sub_eq hE]
  module

theorem flat_jump (a : Edge) (ha : a.2.val ≠ 0) (x : Param) :
    ∃ t : ℝ, jump a x = t • wallNormal a := by
  let b := step.symm a
  have he : step b = a := step.apply_symm_apply a
  have hi : b.2.val+1 < len b.1.1 := by
    by_contra h
    have hb : b.2.val < len b.1.1 := b.2.isLt
    have e : step b = start (next b.1) := step_end edge_pos next b (le_antisymm hb (le_of_not_gt h))
    exact ha (congrArg (fun a : Edge => a.2.val) (he.symm.trans e))
  obtain ⟨hb,ht⟩ := row_step b hi
  rw [he] at hb ht
  exact flat_difference hb ht x

end Blocks
end MinkowskiBilliard
