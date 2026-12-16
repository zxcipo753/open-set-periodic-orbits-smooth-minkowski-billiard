module

public import MinkowskiBilliardLean.V3.AlgebraicTarget

/-! A rational periodic family must contain a single normal chord which
fails quadratic continuation. The test is independent of the period. -/

@[expose] public section
noncomputable section
open Set Function
namespace MinkowskiBilliard.V3.Chord

variable {d q : ℕ} {U : Set (State d)} {Ω D A B : Set (V d)} {F H : Gauge d}
    {X Y W : State d → V d} {Q P : Quadric d}

def Surface (Ω : Set (V d)) (U : Set (State d)) (X : State d → V d) :=
  algebraicPatch (X '' U) ∨ ∃ Q, On Q Ω U X

/-- Both directions of the change of coordinates are rational. -/
structure Incidence (F : Gauge d) (U : Set (State d)) (Ω D : Set (V d))
    (X W Y : State d → V d) : Prop where
  base : Domain Ω
  curved : Positive Ω
  other : Domain D
  otherCurved : Positive D
  hit : Hit Ω D U X W Y
  covers : Covers Ω D U X W
  parameter : Surface D U W
  forward : Pair U (phase F) (pair X W)
  backward : Pair U (pair X W) (phase F)
  endpoint : Vector U (pair X W) Y

/-- Failure on a first visit, or failure to stay on a previously
identified quadric. -/
def Escape (Ω : Set (V d)) (U : Set (State d)) (X Y : State d → V d) :=
  (algebraicPatch (X '' U) ∧ ¬ ∃ Q, On Q Ω U X ∧ On Q Ω U Y) ∨
  ∃ Q, On Q Ω U X ∧ ¬ On Q Ω U Y

def Exception (F : Gauge d) (U : Set (State d)) :=
  ∃ Ω D X W Y, Incidence F U Ω D X W Y ∧ Escape Ω U X Y

theorem images (hbox : phase F '' U = A ×ˢ B) (hne : U.Nonempty) :
    pos F Ω 0 '' U = A ∧ mom F Ω 0 '' U = B := by
  obtain ⟨s,hs⟩ := hne
  have mem (z) (hz : z ∈ U) : phase F z ∈ A ×ˢ B := hbox ▸ mem_image_of_mem _ hz
  constructor
  · refine Subset.antisymm (image_subset_iff.mpr fun u hu => (mem u hu).1) ?_
    intro x hx
    have h : (x,(phase F s).2) ∈ phase F '' U := hbox.symm ▸
      (show (x,(phase F s).2) ∈ A ×ˢ B from ⟨hx,(mem s hs).2⟩)
    obtain ⟨u,hu,e⟩ := h
    exact ⟨u,hu,congrArg Prod.fst e⟩
  refine Subset.antisymm (image_subset_iff.mpr fun u hu => (mem u hu).2) ?_
  intro y hy
  have h : ((phase F s).1,y) ∈ phase F '' U := hbox.symm ▸
    (show ((phase F s).1,y) ∈ A ×ˢ B from ⟨(mem s hs).1,hy⟩)
  obtain ⟨u,hu,e⟩ := h
  exact ⟨u,hu,congrArg Prod.snd e⟩

theorem alternating (hd : 2 ≤ d) (hF : SmoothNorm F) (hΩ : Domain Ω) (hc : Positive Ω)
    (hH : SmoothNorm H) (he : Dual F H) (hu : Family F Ω q U)
    (hp : Propagates F Ω q U) (hn : ¬ Exception F U) {i : ℕ} (hi : i < q)
    (hx : On Q Ω U (pos F Ω i)) (hw : On P (Polar.ball H) U (mom F Ω i))
    (hr : Pair U (pair (pos F Ω i) (mom F Ω i)) (phase F)) :
    On Q Ω U (pos F Ω (i+1)) ∧ On P (Polar.ball H) U (mom F Ω (i+1)) ∧
      Pair U (pair (pos F Ω (i+1)) (mom F Ω (i+1))) (phase F) := by
  have hb := Polar.ball_domain hd hH
  have ht := Polar.ball_positive hH
  have f := flight hH he hu hi
  have g := reflection hF hH he hu hi
  have e := propagated hp hu (i := i+1) hi
  have k := propagated hp hu hi.le
  have y : Vector U (phase F) (pos F Ω (i+1)) := (pair_iff.mp e).1
  have z : Vector U (phase F) (mom F Ω (i+1)) := (pair_iff.mp e).2
  have hy : On Q Ω U (pos F Ω (i+1)) := by
    by_contra hh
    exact hn ⟨_,_,_,_,_,⟨hΩ,hc,hb,ht,f,flight_covers hd hF hH he hΩ hu hi.le,
      Or.inr ⟨P,hw⟩,k,hr,y.transfer hr⟩,
      Or.inr ⟨Q,hx,hh⟩⟩
  have hr' := (f.inverse hd hΩ hc hb hx hy hw).trans hr
  have j : Pair U (phase F) (pair (mom F Ω i) (pos F Ω (i+1))) :=
    pair_iff.mpr ⟨(pair_iff.mp k).2,y⟩
  have hz : On P (Polar.ball H) U (mom F Ω (i+1)) := by
    by_contra hh
    exact hn ⟨_,_,_,_,_,⟨hb,ht,hΩ,hc,g,reflection_covers hd hF hH he hΩ hc hu hi,
      Or.inr ⟨Q,hy⟩,j,hr',z.transfer hr'⟩,
      Or.inr ⟨P,hw,hh⟩⟩
  exact ⟨hy,hz,(g.inverse hd hb ht hΩ hw hz hy).trans hr'⟩

theorem escaping_chord (hd : 2 ≤ d) (hF : SmoothNorm F) (hΩ : Domain Ω) (hc : Positive Ω)
    (hu : Family F Ω q U) (ha : algebraicPatch A) (hb : algebraicPatch B)
    (hbox : phase F '' U = A ×ˢ B) (hp : Propagates F Ω q U) : Exception F U := by
  by_contra hn
  obtain ⟨H,hH,hfr,he'⟩ := Polar.dual_frontier hd hF
  have he : Dual F H := by
    intro v hv
    have hm := (he' v hv).1
    rw [hfr,Polar.ball_frontier hH] at hm
    exact ⟨hm,(he' v hv).2⟩
  have hb' := Polar.ball_domain hd hH
  have ht := Polar.ball_positive hH
  have hq : 0 < q := (hu.2.2 _ hu.1.choose_spec).1
  obtain ⟨e₁,e₂⟩ := images (Ω := Ω) hbox hu.1
  rw [← e₁] at ha
  rw [← e₂] at hb
  have e := propagated hp hu (i := 1) hq
  have y : Vector U (phase F) (pos F Ω 1) := (pair_iff.mp e).1
  have z : Vector U (phase F) (mom F Ω 1) := (pair_iff.mp e).2
  have hg := reflection hF hH he hu hq
  obtain ⟨Q,hx,hy⟩ : ∃ Q, On Q Ω U (pos F Ω 0) ∧ On Q Ω U (pos F Ω 1) := by
    by_contra hh
    exact hn ⟨_,_,_,_,_,⟨hΩ,hc,hb',ht,flight hH he hu hq,
      flight_covers hd hF hH he hΩ hu hq.le,Or.inl hb,Pair.refl,Pair.refl,y⟩,
      Or.inl ⟨ha,hh⟩⟩
  have hr := first_inverse hd hΩ hc hu he hbox hp hF hx hy
  have j : Pair U (phase F) (pair (mom F Ω 0) (pos F Ω 1)) := pair_iff.mpr ⟨Vector.last,y⟩
  obtain ⟨P,hw,hz⟩ : ∃ P, On P (Polar.ball H) U (mom F Ω 0) ∧
      On P (Polar.ball H) U (mom F Ω 1) := by
    by_contra hh
    exact hn ⟨_,_,_,_,_,⟨hb',ht,hΩ,hc,hg,reflection_covers hd hF hH he hΩ hc hu hq,
      Or.inr ⟨Q,hy⟩,j,hr,z.transfer hr⟩,Or.inl ⟨hb,hh⟩⟩
  have all (i) (hi : i ≤ q) :
      On Q Ω U (pos F Ω i) ∧ On P (Polar.ball H) U (mom F Ω i) ∧
      Pair U (pair (pos F Ω i) (mom F Ω i)) (phase F) := by
    induction i with
    | zero => exact ⟨hx,hw,Pair.refl⟩
    | succ i ih =>
      obtain ⟨u,v,w⟩ := ih (Nat.le_of_succ_le hi)
      exact alternating hd hF hΩ hc hH he hu hp hn hi u v w
  apply Quadric.no_common_quadrics (Q := Q) (P := P) hd hF hΩ hc hu
  intro s hs i hi
  obtain ⟨u,v,-⟩ := all i hi.le
  refine ⟨u s hs,?_⟩
  unfold Quadric.Patch
  rw [hfr]
  exact v s hs

end MinkowskiBilliard.V3.Chord
