module

public import MinkowskiBilliardLean.CycleLengths

/-! A cut can split at most two marked lists. When both are split the separating buffer supplies two auxiliary edges. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff
namespace MinkowskiBilliard

namespace Lengths
open Finset

variable {d : ℕ} {I : Type} [Fintype I] [DecidableEq I] {σ : Equiv.Perm I}

variable {B : Type} {A : B → Finset I} {i j : I} {S : Finset I}

def DisjointLists (A : B → Finset I) : Prop :=
  ∀ ⦃b c k⦄, k ∈ A b → k ∈ A c → b = c

def Auxiliary (A : B → Finset I) (k : I) : Prop := ∀ b, k ∉ A b

def Buffer (σ : Equiv.Perm I) (A : B → Finset I) : Prop :=
  ∀ b, ∀ k ∈ A b, σ k ∉ A b → Auxiliary A (σ k) ∧ Auxiliary A (σ (σ k))

def SplitAll (A : B → Finset I) (S : Finset I) : Prop :=
  ∀ b, ¬ A b ⊆ S ∧ ¬ A b ⊆ Sᶜ

theorem Cut.split_list (h : Cut σ j i S) {T : Finset I}
    (hc : ∃ k n, T = arc σ k n) (hs : ¬ T ⊆ S ∧ ¬ T ⊆ Sᶜ) : j ∈ T ∨ i ∈ T := by
  obtain ⟨k,n,rfl⟩ := hc
  by_contra! hn
  have hh (m : ℕ) (hm : m < n) : (σ^m) k ∈ S ↔ k ∈ S := by
    induction m with
    | zero => rfl
    | succ m ih =>
      have hm' : (σ^(m+1)) k ∈ arc σ k n := mem_image.mpr ⟨_,mem_range.mpr hm,rfl⟩
      rw [pow_succ',Equiv.Perm.mul_apply] at hm' ⊢
      rw [← ih (Nat.lt_of_succ_lt hm)]
      constructor
      · intro ha
        by_contra hb
        exact hn.1 (h.entry _ hb ha ▸ hm')
      · intro ha
        by_contra hb
        exact hn.2 (h.exit _ ha hb ▸ hm')
  by_cases e : k ∈ S
  · apply hs.1
    intro a ha
    obtain ⟨m,hm,rfl⟩ := mem_image.mp ha
    exact (hh m (mem_range.mp hm)).mpr e
  · apply hs.2
    intro a ha
    obtain ⟨m,hm,rfl⟩ := mem_image.mp ha
    exact mem_compl.mpr (mt (hh m (mem_range.mp hm)).mp e)

theorem Cut.two [Fintype B] (h : Cut σ j i S) (hd : DisjointLists A)
    (hl : ∀ b, ∃ k n, A b = arc σ k n) (hs : SplitAll A S) :
    Fintype.card B ≤ 2 := by
  let f : B → Bool := fun b => decide (j ∈ A b)
  have hf : Injective f := by
    intro b c he
    have heq : j ∈ A b ↔ j ∈ A c := by simpa [f] using he
    by_cases hb : j ∈ A b
    · exact hd hb (heq.mp hb)
    exact hd ((h.split_list (hl b) (hs b)).resolve_left hb)
      ((h.split_list (hl c) (hs c)).resolve_left (mt heq.mpr hb))
  simpa using Fintype.card_le_of_injective f hf

theorem Cyclic.reaches (hc : Cyclic σ) {T : Finset I} (hj : j ∈ T) (hi : i ∉ T) :
    ∃ k ∈ T, σ k ∉ T := by
  by_contra! hn
  obtain ⟨n,-,he⟩ := hc.exists_pow_eq (mem_univ j) (mem_univ i)
  have h (m : ℕ) : (σ^m) j ∈ T := by
    induction m with
    | zero => exact hj
    | succ m ih => rw [pow_succ',Equiv.Perm.mul_apply]; exact hn _ ih
  exact hi (he ▸ h n)

theorem Cut.aux_pair [Nontrivial B] (h : Cut σ j i S) (hc : Cyclic σ)
    (hd : DisjointLists A) (hl : ∀ b, ∃ k n, A b = arc σ k n)
    (hs : SplitAll A S) (hb : Buffer σ A) :
    ∃ k ∈ S, σ k ∈ S ∧ Auxiliary A k ∧ Auxiliary A (σ k) := by
  have hex : ∃ b c, j ∈ A b ∧ i ∈ A c ∧ b ≠ c := by
    obtain ⟨b,c,hne⟩ := exists_pair_ne B
    rcases h.split_list (hl b) (hs b) with h₁|h₁ <;>
      rcases h.split_list (hl c) (hs c) with h₂|h₂
    · exact False.elim (hne (hd h₁ h₂))
    · exact ⟨b,c,h₁,h₂,hne⟩
    · exact ⟨c,b,h₂,h₁,hne.symm⟩
    · exact False.elim (hne (hd h₁ h₂))
  obtain ⟨b,c,hj,hi,hne⟩ := hex
  obtain ⟨k,hk,he⟩ := hc.reaches (Finset.mem_inter.mpr ⟨h.left,hj⟩)
    (show i ∉ S ∩ A b from fun e => h.right (Finset.mem_inter.mp e).1)
  obtain ⟨hk₁,hk₂⟩ := Finset.mem_inter.mp hk
  have h₁ : σ k ∉ A b := by
    intro e
    have hn : σ k ∉ S := fun h' => he (Finset.mem_inter.mpr ⟨h',e⟩)
    exact hne (hd (h.exit k hk₁ hn ▸ e) hi)
  obtain ⟨ha,ha'⟩ := hb b k hk₂ h₁
  have h₂ : σ k ∈ S := by
    by_contra e
    exact ha c ((h.exit k hk₁ e).symm ▸ hi)
  refine ⟨σ k,h₂,?_,ha,ha'⟩
  by_contra e
  exact ha' c ((h.exit _ h₂ e).symm ▸ hi)

end Lengths
end MinkowskiBilliard
