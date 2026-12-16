module

public import MinkowskiBilliardLean.FlightData

/-! Concatenation and reversal of flat itineraries with shared endpoints counted exactly once. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff
namespace MinkowskiBilliard

namespace Circular

open Real

variable {m : ℕ} {F : Gauge (m+1)} {p : Control} {H : Repair m}
  {i : K m} {b : Bool} {a c : Pair} {g : U m → U m}

variable {x y z : Shot m} {L M : List (Shot m)} {n k : ℕ}

def Chain (x : Shot m) (L : List (Shot m)) (y : Shot m) :=
  List.IsChain Turn (x :: (L ++ [y]))

theorem Chain.join (h : Chain x L y) (g : Chain y M z) : Chain x (L ++ y :: M) z := by
  have hh (A B : List (Shot m)) (y : Shot m) (h₁ : List.IsChain Turn (A ++ [y]))
      (h₂ : List.IsChain Turn (y :: B)) : List.IsChain Turn (A ++ y :: B) := by
    rw [List.isChain_append] at h₁ ⊢
    exact ⟨h₁.1,h₂,by simpa using h₁.2.2⟩
  simpa only [Chain,List.cons_append,List.append_assoc] using hh (x::L) (M++[z]) y h g

theorem Chain.reverse (h : Chain x L y) : Chain y L.reverse x := by
  have he : List.IsChain Turn (x :: (L ++ [y])).reverse :=
    List.isChain_reverse.mpr (h.imp fun _ _ ht => ht.symm)
  simpa [Chain] using he

structure Route (p : Control) (x y : Shot m) (n : ℕ) : Prop where
  first : Aux p x
  last : Aux p y
  path : ∃ L : List (Shot m), L.length + 1 = n ∧ Chain x L y ∧ ∀ l ∈ L, Aux p l

theorem Route.join (h : Route p x y n) (g : Route p y z k) : Route p x z (n+k) := by
  obtain ⟨L,rfl,hl,hL⟩ := h.path
  obtain ⟨M,rfl,hm,hM⟩ := g.path
  refine ⟨h.first,g.last,L ++ y :: M,by simp; omega,hl.join hm,?_⟩
  intro u hu
  rcases List.mem_append.mp hu with e|e
  · exact hL u e
  rcases List.mem_cons.mp e with rfl|e
  · exact h.last
  exact hM u e

theorem Route.reverse (h : Route p x y n) : Route p y x n := by
  obtain ⟨L,rfl,hl,hL⟩ := h.path
  exact ⟨h.last,h.first,L.reverse,by simp,hl.reverse,fun l h => hL l (List.mem_reverse.mp h)⟩

theorem one_turn (h : Aux p x) (g : Aux p y) (e : Turn x y) : Route p x y 1 :=
  ⟨h,g,[],rfl,by simpa [Chain,List.isChain_cons_cons] using e,by simp⟩

theorem plain_turn (p : Control) (i : K m) (b : Bool) (ha : Plain a) (hc : Plain c)
    (h : det a c ≠ 0) (hg : Regular g) : Route p (ordinary i b a g) (ordinary i (!b) c g) 1 :=
  one_turn (ordinary_aux _ _ _ ha hg) (ordinary_aux _ _ _ hc hg)
    (ordinary_turn i b ha.unit hc.unit h hg)

theorem plain_back (p : Control) (i : K m) (b : Bool) (ha : Plain a) (hc : Plain c)
    (h : det a c ≠ 0) (hg : Regular g) : Route p (ordinary i (!b) a g) (ordinary i b c g) 1 := by
  simpa only [Bool.not_not] using plain_turn p i (!b) ha hc h hg

theorem plain_east : Plain east := .inl rfl
theorem plain_west : Plain west := .inr (.inl rfl)
theorem plain_north : Plain north := .inr (.inr (.inl rfl))
theorem plain_south : Plain south := .inr (.inr (.inr (.inl rfl)))
theorem plain_via : Plain via := .inr (.inr (.inr (.inr rfl)))

end Circular
end MinkowskiBilliard
