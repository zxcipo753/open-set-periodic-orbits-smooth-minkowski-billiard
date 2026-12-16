module

public import MinkowskiBilliardLean.CycleSubdivision
public import MinkowskiBilliardLean.BlockData
public import MinkowskiBilliardLean.CycleData

/-! Cyclic order, flight indexing and parameter switches for the dimension-independent construction. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff
namespace MinkowskiBilliard

namespace Blocks


class Rank where
  m : ℕ
  large : 2 ≤ m

open Rank
variable [rk : Rank]


abbrev K := Fin m
abbrev J := K × Bool
abbrev Node := Pieces (fun _ : Bool => m)
abbrev Edge := Pieces (fun b : Node => len b.1)

theorem m_ge : 2 ≤ m := rk.large
theorem mpos : 0 < m := by have := m_ge; omega
instance : NeZero m := ⟨mpos.ne'⟩

def flip : Equiv.Perm Bool := Equiv.swap false true
omit rk in
theorem flip_apply (s : Bool) : flip s = !s := by cases s <;> simp [flip]

omit rk in
theorem flip_cyclic : Lengths.Cyclic flip := by
  have h := (Equiv.Perm.isCycle_swap (by decide : false ≠ true)).isCycleOn
  rw [show {x : Bool | Equiv.swap false true x ≠ x} = ↑(Finset.univ : Finset Bool) by
    ext x; cases x <;> simp] at h
  exact h

def countSlot : Bool → ℕ := fun _ => m
def countEdge (b : Node) := len b.1

theorem slot_pos (s : Bool) : 0 < countSlot s := mpos
theorem edge_pos (b : Node) : 0 < countEdge b := len_pos b.1

def next : Equiv.Perm Node := subdivide slot_pos flip
def step : Equiv.Perm Edge := subdivide edge_pos next

theorem cycle : Lengths.Cyclic step :=
  subdivide_cycle edge_pos next (subdivide_cycle slot_pos flip flip_cyclic)

def start (b : Node) : Edge := first edge_pos b
def finish (b : Node) : Edge := last edge_pos b

@[simp] theorem step_finish (b : Node) : step (finish b) = start (next b) :=
  step_last edge_pos next b

theorem node_inside (b : Node) (h : b.2.val+1 < m) :
    next b = ⟨b.1,⟨b.2.val+1,h⟩⟩ := step_inside slot_pos flip b h

theorem node_end (b : Node) (h : b.2.val+1 = m) : next b = ⟨!b.1,0⟩ := by
  change subdivide slot_pos flip b = _
  rw [step_end slot_pos flip b h,flip_apply]
  rfl

theorem different (b : Node) : b.2 ≠ (next b).2 := by
  have h₁ : b.2.val < m := b.2.isLt
  by_cases h : b.2.val+1 < m
  · rw [node_inside b h]
    exact fun e => (Nat.ne_of_lt (Nat.lt_succ_self b.2.val)) (congrArg Fin.val e)
  rw [node_end b (by omega)]
  intro e
  have hh : b.2.val = 0 := congrArg Fin.val e
  have := m_ge
  omega

theorem card_edge : Fintype.card Edge = 25*m := by
  rw [Fintype.card_sigma,Fintype.sum_sigma,Fintype.sum_bool]
  simp [len]
  omega

theorem card_param : Fintype.card J = 2*(m+1-1) := by simp [J,K,mul_comm]

def key (e : Edge) : Key := ⟨e.1.1,(next e.1).1,e.2.val,e.2.isLt⟩
def entry (e : Edge) : Row ℝ := rowK (key e)

def active (b : Node) (i : K) : Bool := if i.val ≤ b.2.val then b.1 else !b.1
def label (a : Edge × K) : J := (a.2,active a.1.1 a.2)

theorem active_self (b : Node) : active b b.2 = b.1 := by simp [active]

theorem active_next (b : Node) : active b (next b).2 = !(next b).1 := by
  have h₁ : b.2.val < m := b.2.isLt
  by_cases h : b.2.val+1 < m
  · rw [node_inside b h]; simp [active]
  rw [node_end b (by omega)]; simp [active]

theorem active_other (b : Node) (i : K) (hi : i ≠ (next b).2) :
    active b i = active (next b) i := by
  have h₁ : b.2.val < m := b.2.isLt
  by_cases h : b.2.val+1 < m
  · rw [node_inside b h] at hi ⊢
    have hh : i.val ≠ b.2.val+1 := fun e => hi (Fin.ext e)
    unfold active
    simp only
    simp only [show i.val ≤ b.2.val+1 ↔ i.val ≤ b.2.val by omega]
  rw [node_end b (by omega)] at hi ⊢
  have hh : i.val ≠ 0 := fun e => hi (Fin.ext e)
  simp [active,show i.val ≤ b.2.val by omega,show ¬ i.val ≤ 0 by omega]

theorem labels : Assembly.Labels step label := by
  refine ⟨?_,fun _ _ _ _ e => congrArg Prod.fst e,?_⟩
  · rintro ⟨i,s⟩
    exact ⟨(start ⟨s,i⟩,i),Prod.ext rfl (active_self ⟨s,i⟩)⟩
  · intro i
    let b := next.symm ⟨false,i⟩
    have he : next b = ⟨false,i⟩ := next.apply_symm_apply _
    refine ⟨step (finish b),?_⟩
    rw [Equiv.symm_apply_apply,step_finish]
    have e := active_next b
    rw [he] at e ⊢
    change (i,active b i) ≠ (i,active ⟨false,i⟩ i)
    rw [show active b i = true from e,show active ⟨false,i⟩ i = false from active_self _]
    simp

end Blocks
end MinkowskiBilliard
