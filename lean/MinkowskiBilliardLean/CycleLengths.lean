module

public import MinkowskiBilliardLean.PositionSystem

/-! Integrating a zero-sum list of displacements around a cycle and cutting it between two vertices. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff
namespace MinkowskiBilliard

namespace Lengths
open Finset

variable {d : ℕ} {I : Type} [Fintype I] [DecidableEq I] {σ : Equiv.Perm I}


abbrev Cyclic (σ : Equiv.Perm I) := σ.IsCycleOn (↑(Finset.univ : Finset I))

def arc (σ : Equiv.Perm I) (b : I) (n : ℕ) : Finset I :=
  (Finset.range n).image (fun k => (σ^k) b)

omit [DecidableEq I] in
theorem Cyclic.unique (hc : Cyclic σ) {b : I} {m n : ℕ} (hm : m < Fintype.card I)
    (hn : n < Fintype.card I) (he : (σ^m) b = (σ^n) b) : m = n := by
  have h := (hc.pow_apply_eq_pow_apply (mem_univ b)).mp he
  simpa only [Nat.ModEq,card_univ,Nat.mod_eq_of_lt hm,Nat.mod_eq_of_lt hn] using h

theorem Cyclic.sum_arc (hc : Cyclic σ) (b : I) {n : ℕ} (hn : n ≤ Fintype.card I)
    (x : I → V d) : ∑ i ∈ arc σ b n, x i = ∑ k ∈ Finset.range n, x ((σ^k) b) := by
  apply sum_image
  intro k hk l hl he
  exact hc.unique (lt_of_lt_of_le (mem_range.mp hk) hn) (lt_of_lt_of_le (mem_range.mp hl) hn) he

theorem Cyclic.full (hc : Cyclic σ) (b : I) : arc σ b (Fintype.card I) = Finset.univ := by
  apply Finset.eq_univ_of_forall
  intro i
  obtain ⟨n,hn,he⟩ := hc.exists_pow_eq (mem_univ b) (mem_univ i)
  rw [card_univ] at hn
  exact mem_image.mpr ⟨n,mem_range.mpr hn,he⟩

theorem Cyclic.primitive (hc : Cyclic σ) (b : I) (x : I → V d) (hz : ∑ i, x i = 0) :
    ∃ Q : I → V d, ∀ i, Q (σ i) - Q i = x i := by
  choose t ht he using fun i => hc.exists_pow_eq (mem_univ b) (mem_univ i)
  simp only [card_univ] at ht
  let Y := fun n => ∑ k ∈ Finset.range n, x ((σ^k) b)
  let Q := fun i => Y (t i)
  have hy (n : ℕ) (hn : n ≤ Fintype.card I) : Q ((σ^n) b) = Y n := by
    rcases hn.eq_or_lt with e|hlt
    · subst n
      have heq := hc.pow_card_apply (mem_univ b)
      rw [card_univ] at heq
      have hb : t b = 0 := hc.unique (ht b) (Fintype.card_pos_iff.mpr ⟨b⟩) (he b)
      rw [heq]
      simp only [Q,Y,hb,range_zero,sum_empty,← hc.sum_arc b le_rfl,hc.full,hz]
    · exact congrArg Y (hc.unique (ht _) hlt (he _))
  refine ⟨Q,fun i => ?_⟩
  have hi : σ i = (σ^(t i+1)) b := by rw [pow_succ',Equiv.Perm.mul_apply,he]
  rw [hi,hy _ (ht i)]
  simp only [Q,Y,sum_range_succ,he,add_sub_cancel_left]

structure Cut (σ : Equiv.Perm I) (j i : I) (S : Finset I) : Prop where
  left : j ∈ S
  right : i ∉ S
  exit : ∀ k ∈ S, σ k ∉ S → σ k = i
  entry : ∀ k ∉ S, σ k ∈ S → σ k = j

variable {i j : I} {S : Finset I}

theorem Cut.flip (h : Cut σ j i S) : Cut σ i j Sᶜ := by
  refine ⟨mem_compl.mpr h.right,notMem_compl.mpr h.left,?_,?_⟩
  · intro k hk hn
    exact h.entry k (mem_compl.mp hk) (notMem_compl.mp hn)
  · intro k hk hn
    exact h.exit k (notMem_compl.mp hk) (mem_compl.mp hn)

omit [Fintype I] [DecidableEq I] in
theorem Cut.next (h : Cut σ j i S) (hi : i ≠ σ j) : σ j ∈ S :=
  Classical.byContradiction fun hn => hi (h.exit j h.left hn).symm

theorem Cut.prev (h : Cut σ j i S) (hc : Cyclic σ) : σ.symm j ∉ S := by
  intro hk
  have h₀ : ∀ k, k ∈ S → σ.symm k ∈ S := by
    intro k hl
    by_contra hn
    have hh := h.entry (σ.symm k) hn (by simpa using hl)
    rw [Equiv.apply_symm_apply] at hh
    exact hn (hh.symm ▸ hk)
  have he (k : ℕ) (a : I) (ha : (σ^k) a ∈ S) : a ∈ S := by
    induction k with
    | zero => exact ha
    | succ k ih =>
      rw [pow_succ',Equiv.Perm.mul_apply] at ha
      exact ih (by simpa using h₀ _ ha)
  obtain ⟨k,-,hk'⟩ := hc.exists_pow_eq (mem_univ i) (mem_univ j)
  exact h.right (he k i (by rw [hk']; exact h.left))

theorem Cyclic.cut (hc : Cyclic σ) (hij : i ≠ j) :
    ∃ S, Cut σ j i S ∧ ∀ Q : I → V d, ∑ k ∈ S, (Q (σ k) - Q k) = Q i - Q j := by
  obtain ⟨n,hn,he⟩ := hc.exists_pow_eq (mem_univ j) (mem_univ i)
  rw [card_univ] at hn
  have hp : 0 < n := Nat.pos_of_ne_zero (fun h => hij (by rw [← he,h]; rfl))
  refine ⟨arc σ j n,⟨mem_image.mpr ⟨0,mem_range.mpr hp,rfl⟩,?_,?_,?_⟩,?_⟩
  · intro hi
    obtain ⟨l,hl,hl'⟩ := mem_image.mp hi
    exact (mem_range.mp hl).ne (hc.unique (lt_trans (mem_range.mp hl) hn) hn (hl'.trans he.symm))
  · intro k hk hout
    obtain ⟨l,hl,rfl⟩ := mem_image.mp hk
    have hl' := mem_range.mp hl
    by_cases e : l+1 = n
    · rw [← Equiv.Perm.mul_apply,← pow_succ',e,he]
    exact False.elim (hout (mem_image.mpr ⟨l+1,mem_range.mpr (by omega),
      by rw [pow_succ',Equiv.Perm.mul_apply]⟩))
  · intro k hk hin
    obtain ⟨l,hl,heq⟩ := mem_image.mp hin
    cases l with
    | zero => exact heq.symm
    | succ l =>
      rw [pow_succ',Equiv.Perm.mul_apply] at heq
      exact False.elim (hk (mem_image.mpr ⟨l,mem_range.mpr (Nat.lt_of_succ_lt (mem_range.mp hl)),
        σ.injective heq⟩))
  · intro Q
    rw [hc.sum_arc _ hn.le]
    have h := sum_range_sub (fun k => Q ((σ^k) j)) n
    simpa only [pow_succ',Equiv.Perm.mul_apply,he,pow_zero,Equiv.Perm.one_apply] using h

end Lengths
end MinkowskiBilliard
