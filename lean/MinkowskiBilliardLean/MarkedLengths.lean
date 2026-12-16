module

public import MinkowskiBilliardLean.SimplexLengths

/-! Combining the marked lists and restoring closure after adding arbitrarily small positive auxiliary lengths. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff
namespace MinkowskiBilliard

namespace Lengths
open Finset

variable {d : ℕ} {I : Type} [Fintype I] [DecidableEq I] {σ : Equiv.Perm I}

variable {B : Type} {A : B → Finset I} {i j : I} {S T : Finset I} {v : I → V d}
  {x y : I → ℝ}

variable [Fintype B] {D : B → Finset I} {c : B → I → ℝ} {L : B → ℝ}

def auxSet (A : B → Finset I) : Finset I := by
  classical
  exact Finset.univ.filter (Auxiliary A)

omit [DecidableEq I] [Fintype B] in
theorem mem_aux : i ∈ auxSet A ↔ Auxiliary A i := by
  classical
  simp only [auxSet,Finset.mem_filter,Finset.mem_univ,true_and]

structure Marked (σ : Equiv.Perm I) (v : I → V d) (A D : B → Finset I)
    (c : B → I → ℝ) (L : B → ℝ) : Prop where
  cycle : Cyclic σ
  turns : ∀ j, LinearIndependent ℝ ![v j,v (σ j)]
  disjoint : DisjointLists A
  chain : ∀ b, ∃ j n, A b = arc σ j n
  center : ∀ b, Centered v (A b) (D b) (c b)
  lengths : ∀ b, 0 < L b
  copies : 3 ≤ Fintype.card B ∨ (Fintype.card B = 2 ∧ d = 2 ∧ Buffer σ A)

theorem Marked.start (h : Marked σ v A D c L) :
    ∃ x, drift v Finset.univ x = 0 ∧ (∀ i, Auxiliary A i → x i = 0) ∧
      (∀ b, total (A b) x = L b) ∧
      ∀ b, ∀ i ∈ A b, L b*c b i/2 < x i ∧ 0 < x i := by
  classical
  choose y hy ht hz hp using fun b => (h.center b).positive (h.lengths b)
  let x := ∑ b, y b
  have hx (b : B) (i : I) (hi : i ∈ A b) : x i = y b i := by
    rw [show x = ∑ b, y b from rfl,Finset.sum_apply]
    apply Finset.sum_eq_single b
    · exact fun a _ ha => hy a i (fun he => ha (h.disjoint he hi))
    · simp
  refine ⟨x,?_,?_,?_,fun b i hi => by rw [hx b i hi]; exact hp b i hi⟩
  · unfold x
    rw [map_sum]
    exact sum_eq_zero fun b _ => ((hy b).drift (Finset.Subset.refl _)).symm.trans (hz b)
  · intro i hi
    unfold x
    rw [Finset.sum_apply]
    exact sum_eq_zero fun b _ => hy b i (hi b)
  · intro b
    exact (Finset.sum_congr rfl (hx b)).trans (ht b)

theorem Marked.lists (h : Marked σ v A D c L) : Lists σ v A :=
  ⟨h.cycle,h.turns,h.disjoint,h.chain,fun b => (h.center b).flexible,h.copies⟩

theorem Lists.append (h : Lists σ v A) :
    ∃ y ∈ changes A v, ∀ i, Auxiliary A i → y i = 1 := by
  classical
  have hpos : 0 < Fintype.card B := by
    rcases h.copies with e|⟨e,-⟩ <;> omega
  obtain ⟨b⟩ := Fintype.card_pos_iff.mp hpos
  let u : I → ℝ := fun i => if Auxiliary A i then 1 else 0
  have hu : u ∈ allowed A := fun a =>
    sum_eq_zero fun i hi => ite_eq_right (fun he : Auxiliary A i => he a hi)
  obtain ⟨z,hz,ht,he⟩ := h.flex b (drift v Finset.univ u)
  refine ⟨u-z,⟨(allowed A).sub_mem hu (Within.allowed h.disjoint hz ht),?_⟩,?_⟩
  · change drift v Finset.univ (u-z) = 0
    rw [map_sub,← hz.drift (Finset.Subset.refl _),he,sub_self]
  · intro i hi
    simp [u,hi,hz i (hi b)]

theorem Lists.positive (h : Lists σ v A) (hz : drift v Finset.univ x = 0)
    (ha : ∀ i, Auxiliary A i → x i = 0) (hp : ∀ b, ∀ i ∈ A b, 0 < x i)
    {U : Set (I → ℝ)} (ho : IsOpen U) (hu : x ∈ U) :
    ∃ y ∈ U, (∀ i, 0 < y i) ∧ drift v Finset.univ y = 0 ∧
      ∀ b, total (A b) y = total (A b) x := by
  obtain ⟨z,hz',he⟩ := h.append
  let Y := fun t : ℝ => x + t • z
  have ht : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ i, 0 < Y t i := by
    apply eventually_all.mpr
    intro i
    by_cases hi : Auxiliary A i
    · filter_upwards [self_mem_nhdsWithin] with t ht
      simpa [Y,ha i hi,he i hi] using (show 0 < t from ht)
    unfold Auxiliary at hi
    push Not at hi
    obtain ⟨b,hb⟩ := hi
    have hc : ContinuousAt (fun t => Y t i) 0 := by unfold Y; fun_prop
    exact (hc.eventually (lt_mem_nhds (show 0 < Y 0 i by simpa [Y] using hp b i hb))).filter_mono
      nhdsWithin_le_nhds
  have hc : ContinuousAt Y 0 := by unfold Y; fun_prop
  have hy : ∀ᶠ t in 𝓝[>] (0:ℝ), Y t ∈ U :=
    (hc.eventually (ho.mem_nhds (show Y 0 ∈ U by simpa [Y] using hu))).filter_mono nhdsWithin_le_nhds
  obtain ⟨t,ht',hu'⟩ := (ht.and hy).exists
  have hz₀ : drift v Finset.univ z = 0 := hz'.2
  refine ⟨Y t,hu',ht',?_,?_⟩
  · simp only [Y,map_add,map_smul,hz,hz₀,smul_zero,add_zero]
  · intro b
    simp only [Y,map_add,map_smul,hz'.1 b,smul_zero,add_zero]

end Lengths
end MinkowskiBilliard
