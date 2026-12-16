module

public import MinkowskiBilliardLean.V3.AlternatingChords

/-! Freeze the initial position to recover a rational velocity from momentum
alone. This handles the first inverse before any momentum quadric is known. -/

@[expose] public section
noncomputable section
open Set Function
namespace MinkowskiBilliard.V3.Chord

variable {d q : ℕ} {U : Set (State d)} {Ω A B : Set (V d)} {F H : Gauge d}
    {Q : Quadric d} {S : State d → State d}

theorem freeze (hu : Family F Ω q U) (he : Dual F H)
    (hbox : phase F '' U = A ×ˢ B) (hp : Propagates F Ω q U)
    (hF : SmoothNorm F) (hm : Vector U S (mom F Ω 0)) : Vector U S Prod.snd := by
  obtain ⟨z,hz⟩ := hu.1
  have hq := (hu.2.2 z hz).1
  let T := fun s : State d => (z.1,mom F Ω 0 s)
  have ht : Pair U S T := pair_iff.mpr ⟨Vector.const _,hm⟩
  have hex (s) (hs : s ∈ U) : ∃ u ∈ U, phase F u = T s ∧ u.2 = s.2 := by
    have mem (u) (h : u ∈ U) : phase F u ∈ A ×ˢ B := hbox ▸ mem_image_of_mem _ h
    have h : T s ∈ A ×ˢ B := ⟨(mem z hz).1,(mem s hs).2⟩
    rw [← hbox] at h
    obtain ⟨u,hu',e⟩ := h
    refine ⟨u,hu',e,Quadric.inner_injective ?_⟩
    have heq : momVector F u.2 = momVector F s.2 := congrArg Prod.snd e
    rw [← (he _ (RegularOrbit.mem_outgoing (hu.2.2 _ hu')).2.1).2,heq,
      (he _ (RegularOrbit.mem_outgoing (hu.2.2 _ hs)).2.1).2]
  intro i
  obtain ⟨p,r,hpr⟩ := hp.velocity hu hF hq i
  apply Scalar.transfer (T := T) _ ht
  refine ⟨p,r,?_⟩
  intro s hs
  obtain ⟨u,hu',e,e'⟩ := hex s hs
  dsimp only
  rw [← e,← e']
  exact hpr u hu'

theorem first_inverse (hd : 2 ≤ d) (hΩ : Domain Ω) (hc : Positive Ω)
    (hu : Family F Ω q U) (he : Dual F H) (hbox : phase F '' U = A ×ˢ B)
    (hp : Propagates F Ω q U) (hF : SmoothNorm F)
    (hx : On Q Ω U (pos F Ω 0)) (hy : On Q Ω U (pos F Ω 1)) :
    Pair U (pair (mom F Ω 0) (pos F Ω 1)) (phase F) := by
  have hv := freeze hu he hbox hp hF
    (show Vector U (pair (mom F Ω 0) (pos F Ω 1)) (mom F Ω 0) from Vector.first)
  refine pair_iff.mpr ⟨recover (Q := Q) hd hΩ hc (X := pos F Ω 1)
    (Y := pos F Ω 0) Vector.last hv ?_,Vector.first⟩
  intro s hs
  have h := regular_step (hu.2.2 s hs) (i := 0) (hu.2.2 s hs).1
  obtain ⟨r,hr,er,-⟩ := h.2.1.2
  refine ⟨hy s hs,hx s hs,fun e => Triangle.chord_ne h (sub_eq_zero.mpr e.symm),
    -r,neg_ne_zero.mpr hr.ne',?_⟩
  unfold pos
  rw [er,neg_smul]
  change s.1 - (s.1 + r • s.2) = -(r • s.2)
  abel

end MinkowskiBilliard.V3.Chord
