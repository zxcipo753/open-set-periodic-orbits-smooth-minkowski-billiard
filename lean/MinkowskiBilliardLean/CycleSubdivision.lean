module

public import MinkowskiBilliardLean.CycleLengths

/-! Subdividing the edges of one permutation cycle into arbitrary positive numbers of flights. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff
namespace MinkowskiBilliard

namespace Blocks


open Lengths

variable {B : Type} {n : B → ℕ} (h : ∀ b, 0 < n b) (σ : Equiv.Perm B)

abbrev Pieces (n : B → ℕ) := (b : B) × Fin (n b)

def first (b : B) : Pieces n := ⟨b,⟨0,h b⟩⟩
def last (b : B) : Pieces n := ⟨b,⟨n b - 1,by have := h b; omega⟩⟩

def advance (a : Pieces n) : Pieces n :=
  if e : a.2.val+1 < n a.1 then ⟨a.1,⟨a.2.val+1,e⟩⟩ else first h (σ a.1)

theorem advance_inside (a : Pieces n) (ha : a.2.val+1 < n a.1) :
    advance h σ a = ⟨a.1,⟨a.2.val+1,ha⟩⟩ := by rw [advance,dite_eq_left ha]

theorem advance_last (b : B) : advance h σ (last h b) = first h (σ b) := by
  have he : ¬(n b - 1) + 1 < n b := by omega
  exact dite_eq_right he

theorem advance_surj : Surjective (advance h σ) := by
  rintro ⟨b,⟨_|k,hk⟩⟩
  · refine ⟨last h (σ.symm b),?_⟩
    rw [advance_last,Equiv.apply_symm_apply]
    rfl
  · refine ⟨⟨b,⟨k,Nat.lt_of_succ_lt hk⟩⟩,advance_inside h σ _ hk⟩

variable [Fintype B]

def subdivide : Equiv.Perm (Pieces n) :=
  Equiv.ofBijective (advance h σ) ⟨Finite.injective_iff_surjective.mpr (advance_surj h σ),advance_surj h σ⟩

theorem step_inside (a : Pieces n) (ha : a.2.val+1 < n a.1) :
    subdivide h σ a = ⟨a.1,⟨a.2.val+1,ha⟩⟩ := advance_inside h σ a ha

theorem step_last (b : B) : subdivide h σ (last h b) = first h (σ b) := advance_last h σ b

theorem step_end (a : Pieces n) (ha : a.2.val+1 = n a.1) :
    subdivide h σ a = first h (σ a.1) := dite_eq_right (not_lt_of_ge ha.ge)

theorem same_piece (b : B) (k : Fin (n b)) :
    (subdivide h σ).SameCycle (first h b) ⟨b,k⟩ := by
  obtain ⟨m,hm⟩ := k
  induction m with
  | zero => exact Equiv.Perm.SameCycle.refl _ _
  | succ m ih =>
    have he := (ih (Nat.lt_of_succ_lt hm)).apply_right
    rwa [step_inside h σ _ hm] at he

theorem subdivide_cycle (hc : Cyclic σ) : Cyclic (subdivide h σ) := by
  refine ⟨by rw [Finset.coe_univ]; exact (subdivide h σ).bijective.bijOn_univ,?_⟩
  rintro ⟨a,k⟩ _ ⟨b,l⟩ _
  have hs (c : B) : (subdivide h σ).SameCycle (first h c) (first h (σ c)) := by
    rw [← step_last]
    exact (same_piece h σ c (last h c).2).apply_right
  have ht (m : ℕ) : (subdivide h σ).SameCycle (first h a) (first h ((σ^m) a)) := by
    induction m with
    | zero => exact Equiv.Perm.SameCycle.refl _ _
    | succ m ih => rw [pow_succ',Equiv.Perm.mul_apply]; exact ih.trans (hs _)
  obtain ⟨m,-,he⟩ := hc.exists_pow_eq (Finset.mem_univ a) (Finset.mem_univ b)
  have hab := ht m
  rw [he] at hab
  exact (same_piece h σ a k).symm.trans (hab.trans (same_piece h σ b l))

omit [Fintype B] in
theorem last_eq (a : Pieces n) (he : a.2.val+1 = n a.1) : a = last h a.1 := by
  rcases a with ⟨b,k⟩
  change k.val+1 = n b at he
  exact congrArg (Sigma.mk b) (Fin.ext (show k.val = n b-1 by omega))

omit [Fintype B] in
theorem pieces_eq {a b : Pieces n} (he : a.1 = b.1) (hk : a.2.val = b.2.val) : a = b := by
  rcases a with ⟨i,k⟩
  rcases b with ⟨j,l⟩
  change i = j at he
  subst j
  exact congrArg (Sigma.mk i) (Fin.ext hk)

end Blocks
end MinkowskiBilliard
