module

public import MinkowskiBilliardLean.GroupIntervals

/-! A signed coordinate frame gives positive barycentric weights with zero drift and full augmented span. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff
namespace MinkowskiBilliard

namespace Circular

open Real

variable {m : ℕ}


open Finset Lengths

abbrev Directions (m : ℕ) := Fin (m+1) × Bool
def frame (k : Directions m) : E m :=
  let v : E m := EuclideanSpace.single k.1 1
  if k.2 then -v else v

theorem frame_span (P : Submodule ℝ (E m × ℝ)) (h : ∀ k, (frame k,(1:ℝ)) ∈ P) :
    P = ⊤ := by
  let B := EuclideanSpace.basisFun (Fin (m+1)) ℝ
  have h₁ (i : Fin (m+1)) : (B i,(1:ℝ)) ∈ P := by
    rw [show B i = _ from EuclideanSpace.basisFun_apply _ _ _]
    exact h (i,false)
  have h₂ (i : Fin (m+1)) : (-B i,(1:ℝ)) ∈ P := by
    rw [show B i = _ from EuclideanSpace.basisFun_apply _ _ _]
    exact h (i,true)
  have hz : ((0:E m),(1:ℝ)) ∈ P := by
    have he := P.smul_mem (1/2:ℝ) (P.add_mem (h₁ 0) (h₂ 0))
    norm_num [Prod.mk_add_mk,Prod.smul_mk] at he
    exact he
  have hx (i : Fin (m+1)) : (B i,(0:ℝ)) ∈ P := by
    simpa [Prod.mk_sub_mk] using P.sub_mem (h₁ i) hz
  apply Submodule.eq_top_iff'.mpr
  rintro ⟨x,r⟩
  have he : ∑ i, (B.repr x i) • (B i,(0:ℝ)) = (x,0) := by
    apply Prod.ext
    · rw [Prod.fst_sum]; exact B.sum_repr x
    rw [Prod.snd_sum]; simp
  have hw : (x,(0:ℝ)) ∈ P := he ▸ P.sum_mem (fun i _ => P.smul_mem (B.repr x i) (hx i))
  simpa [Prod.mk_add_mk,Prod.smul_mk] using P.add_mem hw (P.smul_mem r hz)

variable {I : Type} {v : I → E m} {S : Finset I}

theorem frame_center (h : ∀ k, ∃ i ∈ S, v i = frame k) :
    ∃ T c, Centered v S T c := by
  classical
  choose f hf hv using h
  let T := Finset.univ.image f
  have ht (k) : f k ∈ T := Finset.mem_image_of_mem f (Finset.mem_univ k)
  let r : ℝ := 1/(Fintype.card (Directions m) : ℝ)
  have hr : 0 < r := by unfold r; positivity
  let c := fun i => ∑ k : Directions m with f k = i, r
  refine ⟨T,c,?_,?_,?_,?_,?_,?_⟩
  · intro i hi
    obtain ⟨k,-,rfl⟩ := Finset.mem_image.mp hi
    exact hf k
  · apply frame_span
    intro k
    apply Submodule.subset_span
    exact ⟨⟨f k,ht k⟩,Prod.ext (hv k) rfl⟩
  · intro i hi
    apply sum_eq_zero
    intro k hk
    exact False.elim (hi ((mem_filter.mp hk).2 ▸ ht k))
  · intro i hi
    obtain ⟨k,hk,he⟩ := Finset.mem_image.mp hi
    exact sum_pos (fun _ _ => hr) ⟨k,mem_filter.mpr ⟨hk,he⟩⟩
  · change ∑ i ∈ T, c i = 1
    unfold c
    rw [sum_fiberwise_of_maps_to (fun k _ => ht k) (fun _ => r)]
    rw [sum_const,card_univ,nsmul_eq_mul]
    unfold r
    field_simp
  change ∑ i ∈ T, c i • v i = 0
  have he (i : I) : c i • v i = ∑ k with f k = i, r • frame k := by
    unfold c
    rw [sum_smul]
    exact sum_congr rfl fun k hk => by rw [← hv k,(mem_filter.mp hk).2]
  simp only [he]
  rw [sum_fiberwise_of_maps_to (fun k _ => ht k) (fun k => r • frame k),Fintype.sum_prod_type]
  simp [frame]

end Circular
end MinkowskiBilliard
