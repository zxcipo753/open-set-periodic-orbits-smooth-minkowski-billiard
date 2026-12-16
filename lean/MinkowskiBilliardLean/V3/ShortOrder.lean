module

public import MinkowskiBilliardLean.V3.ShortData
public import MinkowskiBilliardLean.BlockEmbedding
public import MinkowskiBilliardLean.CycleData

/-! Subdivide the two coordinate sweeps. All interior blocks have eleven or ten
flights. The last block of the second sweep has two additional flights. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff
namespace MinkowskiBilliard.V3.Poly

open Blocks (Rank K J Node E next m_ge mpos active active_self active_next active_other
  different axis e embed Triple Row Pieces subdivide first last step_last subdivide_cycle slot_pos flip flip_cyclic card_param)
open Blocks.Rank
variable [rk : Rank]

def countEdge (b : Node) := len b.1 (next b).1
abbrev Edge := Pieces countEdge
theorem edge_pos (b : Node) : 0 < countEdge b := len_pos _ _

def step : Equiv.Perm Edge := subdivide edge_pos next

theorem cycle : Lengths.Cyclic step :=
  subdivide_cycle edge_pos next (subdivide_cycle slot_pos flip flip_cyclic)

def start (b : Node) : Edge := first edge_pos b
def finish (b : Node) : Edge := last edge_pos b

@[simp] theorem step_finish (b : Node) : step (finish b) = start (next b) :=
  step_last edge_pos next b

theorem card_edge : Fintype.card Edge = 21*m+2 := by
  have hn (i : K) : countEdge ⟨true,i⟩ = 10 + if i = ⟨m-1,by have := mpos; omega⟩ then 2 else 0 := by
    have hi := i.isLt
    by_cases h : i.val+1 < m
    · rw [countEdge,Blocks.node_inside _ h]
      rw [ite_eq_right (by intro he; have hh := congrArg Fin.val he
                           change i.val = m-1 at hh
                           omega)]
      rfl
    rw [countEdge,Blocks.node_end _ (show i.val+1=m by omega),ite_eq_left (Fin.ext (by
      change i.val = m-1; omega))]
    rfl
  have h₀ (i : K) : countEdge ⟨false,i⟩ = 11 := rfl
  rw [Fintype.card_sigma,Fintype.sum_sigma,Fintype.sum_bool]
  simp only [Fintype.card_fin,hn,h₀,Finset.sum_add_distrib,Finset.sum_const,
    Finset.card_univ,smul_eq_mul,Fintype.sum_ite_eq']
  omega

def key (e : Edge) : Key := ⟨e.1.1,(next e.1).1,e.2.val,e.2.isLt⟩
def entry (e : Edge) : Row ℝ := rowK (key e)

def label (a : Edge × K) : J := (a.2,active a.1.1 a.2)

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

end MinkowskiBilliard.V3.Poly
