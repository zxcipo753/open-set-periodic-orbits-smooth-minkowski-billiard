module

public import MinkowskiBilliardLean.EdgeTurns

/-! The marked middle is a consecutive interval of flights. All other flights are independent of the scalar repair. -/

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


def low (j : J m) := (D.pre j).length
def high (j : J m) := D.low j + (marked j.1 j.2).length

theorem count_split (j : J m) : D.count j = D.high j + (D.post j).length := by
  simp only [count,high,low,all,List.length_append]

def inside (a : D.Edge) := D.low a.1 ≤ a.2.val ∧ a.2.val < D.high a.1
def group (j : J m) : Finset D.Edge := by
  classical
  exact Finset.univ.filter fun a : D.Edge => a.1 = j ∧ D.inside a

variable {D : Paths m} {j : J m} {a : D.Edge}

theorem mem_group : a ∈ D.group j ↔ a.1 = j ∧ D.inside a := by
  classical
  simp only [group,Finset.mem_filter,Finset.mem_univ,true_and]

theorem outside : Lengths.Auxiliary D.group a ↔ ¬D.inside a := by
  simp [Lengths.Auxiliary,mem_group]

theorem central_mem (h : D.inside a) : D.shot a ∈ marked a.1.1 a.1.2 := by
  have hi : a.2.val < (D.pre a.1 ++ marked a.1.1 a.1.2).length := by
    rw [List.length_append]; exact h.2
  unfold shot all
  erw [List.getElem_append_left hi,List.getElem_append_right (show (D.pre a.1).length ≤ _ from h.1)]
  exact List.getElem_mem _

theorem from_marked {x : Shot m} (D : Paths m) (j : J m) (hx : x ∈ marked j.1 j.2) :
    ∃ a ∈ D.group j, D.shot a = x := by
  obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp hx
  have hu : D.low j + i < D.high j := Nat.add_lt_add_left hi _
  have hk : D.low j + i < D.count j := by rw [count_split]; omega
  refine ⟨⟨j,⟨D.low j+i,hk⟩⟩,mem_group.mpr ⟨rfl,Nat.le_add_right _ _,hu⟩,?_⟩
  have hl : D.low j + i < (D.pre j ++ marked j.1 j.2).length := by rw [List.length_append]; exact hu
  have he' : (D.all j)[D.low j+i]'(show D.low j + i < (D.all j).length from hk) = x := by
    unfold all
    erw [List.getElem_append_left hl,List.getElem_append_right (show (D.pre j).length ≤ D.low j+i from
      Nat.le_add_right _ _)]
    simp only [low,Nat.add_sub_cancel_left]; exact he
  exact he'

theorem center_flight (p : Control) (ha : a ∈ D.group j) : Central p j.1 j.2 (D.shot a) := by
  obtain ⟨rfl,h⟩ := mem_group.mp ha
  exact middle_central p _ _ _ _ (central_mem h)

theorem Sound.aux (h : D.Sound p n) (ha : ¬ D.inside a) : Aux p (D.shot a) := by
  unfold shot all
  by_cases hl : a.2.val < D.low a.1
  · have hi : a.2.val < (D.pre a.1 ++ marked a.1.1 a.1.2).length := by
      rw [List.length_append]; exact lt_of_lt_of_le hl (Nat.le_add_right _ _)
    erw [List.getElem_append_left hi,List.getElem_append_left (show _ < (D.pre a.1).length from hl)]
    exact h.preAux _ _ (List.getElem_mem _)
  have hi : (D.pre a.1 ++ marked a.1.1 a.1.2).length ≤ a.2.val := by
    rw [List.length_append]
    exact le_of_not_gt fun he => ha ⟨le_of_not_gt hl,he⟩
  erw [List.getElem_append_right hi]
  exact h.postAux _ _ (List.getElem_mem _)

theorem Sound.valid (h : D.Sound p n) (a : D.Edge) : Valid p (D.shot a) := by
  by_cases ha : D.inside a
  · exact (center_flight p (mem_group.mpr ⟨rfl,ha⟩)).valid
  exact (h.aux ha).1

theorem Sound.independent (h : D.Sound p n) (hm : Model F p H) (a : D.Edge) :
    LinearIndependent ℝ ![D.speed a,D.speed (D.step a)] :=
  actual_turn hm.norm ((h.valid a).nonzero hm) ((h.valid _).nonzero hm)
    ((h.valid a).realizes hm) ((h.valid (D.step a)).realizes hm)
    (by rw [(h.valid _).center _ hm.critical,(h.valid _).center _ hm.critical]; exact h.across a)

end Paths

end Circular
end MinkowskiBilliard
