module

public import MinkowskiBilliardLean.BlockEnds

/-! Cancellation of all passive slots and factorization of the conormal jump at a curved contact. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff
namespace MinkowskiBilliard

namespace Blocks

open Rank
variable [rk : Rank]



def rate (b : Node) (x : Param) := x (b.2,true) + sign b.1*x (b.2,false)
def amp (b : Node) (x : Param) := 1 + x (b.2,true) - sign b.1*x (b.2,false)

theorem scalar_change (b : Node) (x : Param) :
    norm2 (tuple b x) - norm2 (tuple (next b) x) =
      x ((next b).2,!(next b).1)^2 - x ((next b).2,(next b).1)^2 := by
  rw [norm2,norm2,← Finset.sum_sub_distrib,Fintype.sum_eq_single (next b).2]
  · simp only [tuple,active_self,active_next]
  intro i hi
  simp only [tuple,active_other b i hi,sub_self]

theorem column_change (b : Node) (x : Param) :
    transverse (finish b) (tuple b x) - transverse (start (next b)) (tuple (next b) x) =
      x ((next b).2,!(next b).1) • (-vout (next b)) -
      x ((next b).2,(next b).1) • (sign (next b).1 • vin (next b)) := by
  obtain ⟨-,-,-,ho,hp⟩ := at_start (next b)
  obtain ⟨-,-,-,hi,hq⟩ := at_finish b
  rw [transverse_apply,transverse_apply,← Finset.sum_sub_distrib,Fintype.sum_eq_single (next b).2]
  · simp only [tuple,active_self,active_next,ho,hi]
  intro i hj
  simp only [tuple,active_other b i hj,hp i hj,hq i hj,sub_self]

theorem jump_algebra (s : Bool) (x : Bool → ℝ) (A B U W : E) (p q : ℝ)
    (hp : p - q = x (!s)^2 - x s^2)
    (hu : U - W = x (!s) • (-B) - x s • (sign s • A)) :
    (A + (2:ℝ) • U + (p/2) • ((-2:ℝ) • (A+B))) -
    (B + (2:ℝ) • W + (q/2) • ((-2:ℝ) • (A+B))) =
    (1+x true-sign s*x false) • (A-B+(x true+sign s*x false) • ((-sign s) • (A+B))) := by
  rw [eq_add_of_sub_eq hp,eq_add_of_sub_eq hu]
  cases s <;> simp only [Bool.not_true,Bool.not_false,sign,Bool.false_eq_true,↓reduceIte] <;> module

theorem jump_start (b : Node) (x : Param) :
    jump (start b) x = amp b x • (N b + rate b x • T b) := by
  obtain ⟨a,rfl⟩ := next.surjective b
  obtain ⟨ho,hd,he,-⟩ := at_start (next a)
  obtain ⟨hi,hd',he',-⟩ := at_finish a
  have hh : step.symm (start (next a)) = finish a := by rw [←step_finish,Equiv.symm_apply_apply]
  rw [jump,hh,mom,mom,vector,vector,ho,hd,he,hi,hd',he',smul_zero,smul_zero,add_zero,add_zero]
  exact jump_algebra (next a).1 (fun s => x ((next a).2,s)) _ _ _ _ _ _
    (scalar_change a x) (column_change a x)

theorem wall_start (b : Node) : wallNormal (start b) = N b := by
  rw [← zero_jump,jump_start]
  simp [amp,rate]

end Blocks
end MinkowskiBilliard
