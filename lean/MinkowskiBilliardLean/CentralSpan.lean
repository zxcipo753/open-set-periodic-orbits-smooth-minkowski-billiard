module

public import MinkowskiBilliardLean.CentralFlights

/-! A central list containing both signs of every coordinate direction. Each extra plane costs four turns and preserves the spherical deficit. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff
namespace MinkowskiBilliard

namespace Circular

open Real

variable {m : ℕ} {F : Gauge (m+1)} {p : Control} {H : Repair m}
  {i : K m} {b : Bool} {a c : Pair} {g : U m → U m}

def crossLoop (i : K m) (b : Bool) (j : K m) :=
  let f := orient i b ∘ target i b
  [ordinary j true north f,ordinary j false west f,ordinary j true south f]

theorem loop_chain (i : K m) (b : Bool) (j : K m) :
    Chain (mainVisit i b) (crossLoop i b j) (mainVisit i b) := by
  have hg := (orient_regular i b).comp (target_regular i b)
  rw [mainVisit,switch_plane i j]
  simp only [Chain,crossLoop,List.cons_append,List.nil_append,List.isChain_cons_cons]
  exact ⟨ordinary_turn j false east_unit north_unit (by norm_num [det,east,north]) hg,
    ordinary_turn j true north_unit west_unit (by norm_num [det,north,west]) hg,
    ordinary_turn j false west_unit south_unit (by norm_num [det,west,south]) hg,
    ordinary_turn j true south_unit east_unit (by norm_num [det,south,east]) hg,List.isChain_singleton _⟩

theorem loop_central (p : Control) (i : K m) (b : Bool) (j : K m) :
    ∀ x ∈ crossLoop i b j, Central p i b x := by
  have hg := (orient_regular i b).comp (target_regular i b)
  have he (u) : radial ((orient i b ∘ target i b) u) = radial (target i b u) := orient_radial _ _ _
  intro x hx
  simp only [crossLoop,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl
  · exact ordinary_central _ _ _ _ _ plain_north hg he
  · exact ordinary_central _ _ _ _ _ plain_west hg he
  exact ordinary_central _ _ _ _ _ plain_south hg he

def middle (i : K m) (b : Bool) : List (K m) → List (Shot m)
  | [] => core i b
  | j :: l => middle i b l ++ mainVisit i b :: crossLoop i b j

theorem middle_length (i : K m) (b : Bool) (l : List (K m)) :
    (middle i b l).length = 7 + 4*l.length := by
  induction l with
  | nil => rfl
  | cons j l ih => simp [middle,ih,crossLoop]; omega

theorem middle_chain (i : K m) (b : Bool) (l : List (K m)) :
    Chain (mainVisit i b) (middle i b l) (mainVisit i b) := by
  induction l with
  | nil => exact core_chain _ _
  | cons j l ih => exact ih.join (loop_chain _ _ _)

theorem middle_central (p : Control) (i : K m) (b : Bool) (l : List (K m)) :
    ∀ x ∈ middle i b l, Central p i b x := by
  induction l with
  | nil => exact core_central _ _ _
  | cons j l ih =>
    intro x hx
    rcases List.mem_append.mp hx with h|h
    · exact ih x h
    rcases List.mem_cons.mp h with rfl|h
    · exact main_central _ _ _ _ plain_east
    exact loop_central p i b j x h

theorem core_in (i : K m) (b : Bool) (l : List (K m)) :
    core i b ⊆ middle i b l := by
  induction l with
  | nil => exact List.Subset.refl _
  | cons j l ih => exact fun _ h => List.mem_append_left _ (ih h)

theorem loop_in (i : K m) (b : Bool) {l : List (K m)} {j : K m} (h : j ∈ l) :
    crossLoop i b j ⊆ middle i b l := by
  induction l with
  | nil => simp at h
  | cons k l ih =>
    rcases List.mem_cons.mp h with rfl|h
    · exact fun _ he => List.mem_append_right _ (List.mem_cons_of_mem _ he)
    exact fun _ he => List.mem_append_left _ (ih h he)

def other (i : K m) := (Finset.univ.erase i).toList
def marked (i : K m) (b : Bool) := middle i b (other i)

theorem marked_length (i : K m) (b : Bool) :
    (marked i b).length = 7+4*(m-1) := by
  rw [marked,middle_length,other,Finset.length_toList,Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ,Fintype.card_fin]

theorem marked_price (i : K m) (b : Bool) : ∃ x ∈ marked i b, 0 < price x :=
  ⟨fixedArc i b false,core_in i b _ (by simp [core]),
    (repaired_price _ _ _).symm ▸ sub_pos.mpr (peak_pos b).2.1⟩

def Both (L : List (Shot m)) (v : E m) := (∃ x ∈ L, x.speed = v) ∧ ∃ x ∈ L, x.speed = -v

theorem marked_axis (i : K m) (b : Bool) : Both (marked i b) axis :=
  ⟨⟨ordinary i (!b) east (target i b),core_in i b _ (by simp [core]),plane_east i⟩,
    ⟨ordinary i (!b) west (target i b),core_in i b _ (by simp [core]),plane_west i⟩⟩

theorem marked_axes (i : K m) (b : Bool) (j : K m) : Both (marked i b) (e j) := by
  by_cases h : j = i
  · subst j
    exact ⟨⟨ordinary i b north (target i b),core_in i b _ (by simp [core]),plane_north i⟩,
      ⟨ordinary i b south (target i b),core_in i b _ (by simp [core]),plane_south i⟩⟩
  have hh := loop_in i b (j := j) (l := other i) (by simp [other,h])
  exact ⟨⟨ordinary j true north (orient i b ∘ target i b),hh (by simp [crossLoop]),plane_north j⟩,
    ⟨ordinary j true south (orient i b ∘ target i b),hh (by simp [crossLoop]),plane_south j⟩⟩

end Circular
end MinkowskiBilliard
