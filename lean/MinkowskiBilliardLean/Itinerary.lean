module

public import MinkowskiBilliardLean.SwitchPairs

/-! Indexing all flights between consecutive switches. The list lengths count both ends of each flat subroute. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff
namespace MinkowskiBilliard

namespace Circular

open Real

variable {m : ℕ} {F : Gauge (m+1)} {p : Control} {H : Repair m}
  {i : K m} {b : Bool} {a c : Pair} {g : U m → U m}

structure Paths (m : ℕ) where
  left : J m → List (Shot m)
  right : J m → List (Shot m)

namespace Paths

variable (D : Paths m) {n : ℕ}

def pre (j : J m) := initial j.1 j.2 :: (D.left j ++ [mainVisit j.1 j.2])
def post (j : J m) := mainVisit j.1 j.2 :: (D.right j ++ [terminal (next j).1])
def all (j : J m) := D.pre j ++ marked j.1 j.2 ++ D.post j

structure Sound (p : Control) (n : ℕ) : Prop where
  preLen : ∀ j, (D.pre j).length = 4*n+3
  postLen : ∀ j, (D.post j).length = 4*n+exits m j.2 + 1
  ordered : ∀ j, List.IsChain Turn (D.all j)
  preAux : ∀ j, ∀ x ∈ D.pre j, Aux p x
  postAux : ∀ j, ∀ x ∈ D.post j, Aux p x

theorem make (hn : 3 ≤ n) (hr : ∀ (i : K m) b w, Regular (changeSlot i b w (control n))) :
    ∃ D : Paths m, D.Sound (control n) n := by
  have f (j : J m) := (lead_route (control n) j.1 j.2).join
    (central_route j.1 j.2 hn (hr _ _))
  have g (j : J m) := (central_route j.1 j.2 hn (hr _ _)).reverse.join (exit_route (control n) j)
  choose L hl hL ha using fun j => (f j).path
  choose R hr' hR hb using fun j => (g j).path
  refine ⟨⟨L,R⟩,?_,?_,?_,?_,?_⟩
  · intro j
    simp only [pre,List.length_cons,List.length_append,List.length_nil]
    have := hl j
    omega
  · intro j
    simp only [post,List.length_cons,List.length_append,List.length_nil]
    have := hr' j
    omega
  · intro j
    simpa [Chain,all,pre,post,marked,List.append_assoc] using
      ((hL j).join (middle_chain j.1 j.2 (other j.1))).join (hR j)
  · intro j x hx
    simp only [pre,List.mem_cons,List.mem_append,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|h|rfl
    · exact (f j).first
    · exact ha j _ h
    exact (f j).last
  · intro j x hx
    simp only [post,List.mem_cons,List.mem_append,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|h|rfl
    · exact (g j).first
    · exact hb j _ h
    exact (g j).last

def count (j : J m) := (D.all j).length

theorem pos (j : J m) : 0 < D.count j := by simp [count,all,pre]

abbrev Edge := Blocks.Pieces D.count

def start := Blocks.first D.pos
def finish := Blocks.last D.pos
def step := Blocks.subdivide D.pos next

instance [NeZero m] : Nonempty D.Edge := ⟨D.start (0,false)⟩

theorem cyclic [NeZero m] : Lengths.Cyclic D.step := Blocks.subdivide_cycle _ _ next_cycle

theorem Sound.count_eq {D : Paths m} (h : D.Sound p n) (j : J m) :
    D.count j = 8*n+11+4*(m-1)+exits m j.2 := by
  rw [count,all,List.length_append,List.length_append,h.preLen,h.postLen,marked_length]
  omega

theorem Sound.planar {D : Paths 1} (h : D.Sound p n) : Fintype.card D.Edge = 16*n+25 := by
  unfold Edge Blocks.Pieces J K
  rw [Fintype.card_sigma,Fintype.sum_prod_type,Fin.sum_univ_one,Fintype.sum_bool]
  simp only [Fintype.card_fin,h.count_eq]
  norm_num [exits]
  omega

end Paths

end Circular
end MinkowskiBilliard
