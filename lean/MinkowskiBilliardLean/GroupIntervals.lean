module

public import MinkowskiBilliardLean.FlightGroups

/-! Verifying the interval and the two separating auxiliary flights needed in the two-list case. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff
namespace MinkowskiBilliard

namespace Circular

open Real

variable {m : ℕ} {F : Gauge (m+1)} {p : Control} {H : Repair m}
  {i : K m} {b : Bool} {a c : Pair} {g : U m → U m}

namespace Paths

variable (D : Paths m) {n : ℕ}


theorem group_disjoint : Lengths.DisjointLists D.group := fun _ _ _ h g =>
  (mem_group.mp h).1.symm.trans (mem_group.mp g).1

theorem along {j : J m} {i k : ℕ} (hi : i < D.count j) (hk : i+k < D.count j) :
    (D.step^k) ⟨j,⟨i,hi⟩⟩ = ⟨j,⟨i+k,hk⟩⟩ := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ',Equiv.Perm.mul_apply,ih (by omega)]
    exact D.following _ hk

theorem group_arc (j : J m) : ∃ a k, D.group j = Lengths.arc D.step a k := by
  have hl : D.low j < D.count j := by
    rw [count_split,high,marked_length]
    omega
  refine ⟨⟨j,⟨D.low j,hl⟩⟩,(marked j.1 j.2).length,?_⟩
  ext a
  simp only [mem_group,Lengths.arc,Finset.mem_image,Finset.mem_range]
  constructor
  · rintro ⟨rfl,ha⟩
    obtain ⟨h₁,h₂⟩ := ha
    unfold high at h₂
    refine ⟨a.2.val-D.low a.1,by omega,?_⟩
    rw [along _ hl (by have := a.2.isLt; omega)]
    exact Blocks.pieces_eq rfl (Nat.add_sub_of_le h₁)
  rintro ⟨k,hk,rfl⟩
  have hu : D.low j + k < D.count j := by rw [count_split,high]; omega
  rw [along _ hl hu]
  exact ⟨rfl,Nat.le_add_right _ _,Nat.add_lt_add_left hk _⟩

theorem tail_length (j : J m) : D.high j + 2 ≤ D.count j := by
  rw [count_split]
  simp [post]

theorem buffer : Lengths.Buffer D.step D.group := by
  intro j a h he
  obtain ⟨rfl,h₁,h₂⟩ := mem_group.mp h
  have hu := D.tail_length a.1
  have hk : a.2.val + 1 < D.count a.1 := by omega
  have hk' : a.2.val + 1 + 1 < D.count a.1 := by omega
  rw [D.following a hk] at he ⊢
  have ht : D.high a.1 ≤ a.2.val + 1 :=
    le_of_not_gt fun h' => he (mem_group.mpr ⟨rfl,le_trans h₁ (Nat.le_succ _),h'⟩)
  rw [D.following _ hk',outside,outside]
  exact ⟨fun hn => (not_lt.mpr ht) hn.2,fun hn => (not_lt.mpr (Nat.le_succ_of_le ht)) hn.2⟩

theorem copies [NeZero m] :
    3 ≤ Fintype.card (J m) ∨ (Fintype.card (J m) = 2 ∧ m+1 = 2 ∧ Lengths.Buffer D.step D.group) := by
  rw [Fintype.card_prod,Fintype.card_bool,Fintype.card_fin]
  have := NeZero.ne m
  by_cases h : m = 1
  · exact .inr ⟨by omega,by omega,D.buffer⟩
  exact .inl (by omega)

end Paths

end Circular
end MinkowskiBilliard
