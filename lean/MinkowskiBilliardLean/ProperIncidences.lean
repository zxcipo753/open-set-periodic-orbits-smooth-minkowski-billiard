module

public import MinkowskiBilliardLean.LengthVariations

/-! A nonincident vertex on an edge line imposes a proper linear condition even with fixed totals and global closure. -/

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


def changes (A : B → Finset I) (v : I → V d) : Submodule ℝ (I → ℝ) :=
  allowed A ⊓ LinearMap.ker (drift v Finset.univ)

def bad (v : I → V d) (j : I) (S : Finset I) : Submodule ℝ (I → ℝ) :=
  (Submodule.span ℝ {v j}).comap (drift v S)

theorem bad_flip (hz : drift v Finset.univ x = 0) : x ∈ bad v j Sᶜ ↔ x ∈ bad v j S := by
  have he : drift v Sᶜ x + drift v S x = 0 := (sum_compl_add_sum S (fun k => x k • v k)).trans hz
  change drift v Sᶜ x ∈ Submodule.span ℝ {v j} ↔ drift v S x ∈ Submodule.span ℝ {v j}
  rw [eq_neg_of_add_eq_zero_left he,Submodule.neg_mem_iff]

theorem perturb (hd : DisjointLists A) (hf : ∀ b, Flexible v (A b)) (hr : Reserve v A Sᶜ)
    (hi : i ∈ S) (hn : v i ∉ Submodule.span ℝ {v j}) :
    ∃ x ∈ changes A v, x ∉ bad v j S := by
  obtain ⟨x,hx,he⟩ := move_one hd hf hi
  obtain ⟨y,hy,hs,hy'⟩ := hr (drift v Finset.univ x)
  have h₀ : drift v S y = 0 := by
    exact sum_eq_zero fun k hk => by rw [hs k (notMem_compl.mpr hk),zero_smul]
  refine ⟨x-y,⟨(allowed A).sub_mem hx hy,?_⟩,?_⟩
  · change drift v Finset.univ (x-y) = 0
    rw [map_sub,hy',sub_self]
  · change drift v S (x-y) ∉ Submodule.span ℝ {v j}
    rwa [map_sub,h₀,sub_zero,he]

theorem perturb_flip (hd : DisjointLists A) (hf : ∀ b, Flexible v (A b)) (hr : Reserve v A S)
    (hi : i ∉ S) (hn : v i ∉ Submodule.span ℝ {v j}) :
    ∃ x ∈ changes A v, x ∉ bad v j S := by
  obtain ⟨x,hx,he⟩ := perturb hd hf (S := Sᶜ) (by rwa [compl_compl]) (mem_compl.mpr hi) hn
  exact ⟨x,hx,mt (bad_flip hx.2).mpr he⟩

structure Lists {B : Type} [Fintype B] (σ : Equiv.Perm I) (v : I → V d) (A : B → Finset I) : Prop where
  cycle : Cyclic σ
  turns : ∀ j, LinearIndependent ℝ ![v j,v (σ j)]
  disjoint : DisjointLists A
  chain : ∀ b, ∃ j n, A b = arc σ j n
  flex : ∀ b, Flexible v (A b)
  copies : 3 ≤ Fintype.card B ∨ (Fintype.card B = 2 ∧ d = 2 ∧ Buffer σ A)

variable [Fintype B]

theorem Lists.proper (h : Lists σ v A) (hc : Cut σ j i S) (hi : i ≠ σ j) :
    ∃ x ∈ changes A v, x ∉ bad v j S := by
  have hn : v (σ j) ∉ Submodule.span ℝ {v j} := by
    rintro he
    obtain ⟨a,ha⟩ := Submodule.mem_span_singleton.mp he
    have ht := (LinearIndependent.pair_iff.mp (h.turns j) a (-1)
      (by rw [ha,neg_one_smul,add_neg_cancel])).2
    norm_num at ht
  have hp : v (σ.symm j) ∉ Submodule.span ℝ {v j} := by
    intro he
    obtain ⟨a,ha⟩ := Submodule.mem_span_singleton.mp he
    exact (linearIndependent_fin2.mp (h.turns (σ.symm j))).2 a (by simpa using ha)
  by_cases hs : ∃ b, A b ⊆ Sᶜ
  · obtain ⟨b,hb⟩ := hs
    exact perturb h.disjoint h.flex ((h.flex b).reserve h.disjoint hb) (hc.next hi) hn
  apply perturb_flip h.disjoint h.flex _ (hc.prev h.cycle) hp
  by_cases ht : ∃ b, A b ⊆ S
  · obtain ⟨b,hb⟩ := ht
    exact (h.flex b).reserve h.disjoint hb
  have hb : SplitAll A S := fun b => ⟨fun e => ht ⟨b,e⟩,fun e => hs ⟨b,e⟩⟩
  rcases h.copies with h₁|⟨h₂,hd,hbuf⟩
  · have := hc.two h.disjoint h.chain hb
    omega
  let : Nontrivial B := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨k,hk,hk',ha,ha'⟩ := hc.aux_pair h.cycle h.disjoint h.chain hb hbuf
  exact reserve_aux hd hk hk' ha ha' (h.turns k)

end Lengths
end MinkowskiBilliard
