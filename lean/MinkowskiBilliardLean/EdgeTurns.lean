module

public import MinkowskiBilliardLean.Itinerary

/-! Endpoints and all consecutive turns on the subdivided cycle. -/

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


def shot (a : D.Edge) := (D.all a.1)[a.2.val]'a.2.isLt
def speed (a : D.Edge) := (D.shot a).speed
def patch (H : Repair m) (a : D.Edge) := (D.shot a).body H

@[simp] theorem first_shot (j : J m) : D.shot (D.start j) = initial j.1 j.2 := rfl

@[simp] theorem last_shot (j : J m) : D.shot (D.finish j) = terminal (next j).1 := by
  have he : D.all j ≠ [] := List.ne_nil_of_length_pos (D.pos j)
  refine (List.getLast_eq_getElem he).symm.trans ?_
  simp [all,post]

@[simp] theorem step_finish (j : J m) : D.step (D.finish j) = D.start (next j) :=
  Blocks.step_last _ _ _

def prev (a : D.Edge) := D.step.symm a

@[simp] theorem prev_start (j : J m) : D.prev (D.start j) = D.finish (next.symm j) := by
  apply D.step.injective
  rw [prev,Equiv.apply_symm_apply,step_finish,Equiv.apply_symm_apply]

theorem start_of_zero (a : D.Edge) (h : a.2.val = 0) : a = D.start a.1 :=
  Blocks.pieces_eq rfl h

theorem following (a : D.Edge) (h : a.2.val+1 < D.count a.1) :
    D.step a = ⟨a.1,⟨a.2.val+1,h⟩⟩ := Blocks.step_inside _ _ _ h

theorem prev_inside (a : D.Edge) (h : a.2.val ≠ 0) :
    (D.prev a).1 = a.1 ∧ (D.prev a).2.val+1 = a.2.val := by
  have hk := a.2.isLt
  let b : D.Edge := ⟨a.1,⟨a.2.val-1,by omega⟩⟩
  have hb : b.2.val + 1 = a.2.val := Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr h)
  have he : D.prev a = b := by
    apply D.step.injective
    rw [prev,Equiv.apply_symm_apply,D.following b (hb ▸ hk : b.2.val+1 < D.count b.1)]
    exact Blocks.pieces_eq rfl hb.symm
  rw [he]
  exact ⟨rfl,hb⟩

variable {D : Paths m}

theorem Sound.turn (h : D.Sound p n) (a : D.Edge) (ha : a.2.val ≠ 0) :
    Turn (D.shot (D.prev a)) (D.shot a) := by
  have e := D.prev_inside a ha
  have hk : (D.prev a).2.val + 1 < D.count (D.prev a).1 := by rw [e.2,congrArg D.count e.1]; exact a.2.isLt
  have ht := List.isChain_iff_getElem.mp (h.ordered _) _ hk
  have hs : D.shot (D.step (D.prev a)) = D.shot a := by rw [prev,Equiv.apply_symm_apply]
  rw [← hs,D.following _ hk]
  exact ht

theorem Sound.apart (h : D.Sound p n) (a : D.Edge) :
    Apart (D.shot (D.prev a)).center (D.shot a).center := by
  by_cases ha : a.2.val = 0
  · generalize hj : a.1 = j
    have he := D.start_of_zero a ha
    rw [hj] at he
    rw [he,prev_start,last_shot,Equiv.apply_symm_apply,first_shot]
    exact plane_apart j.1 (a := north) (c := east) (by norm_num [det,north,east])
  exact (h.turn a ha).apart

theorem Sound.across (h : D.Sound p n) (a : D.Edge) :
    Apart (D.shot a).center (D.shot (D.step a)).center := by
  simpa only [prev,Equiv.symm_apply_apply] using h.apart (D.step a)

end Paths

end Circular
end MinkowskiBilliard
