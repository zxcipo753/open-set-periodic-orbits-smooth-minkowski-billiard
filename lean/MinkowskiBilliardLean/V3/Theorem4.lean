module

public import MinkowskiBilliardLean.V3.EndpointCandidates

/-! Rational propagation is impossible at every period in the prescribed phase coordinates. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff
namespace MinkowskiBilliard.V3.Chord
open MvPolynomial

variable {d : ℕ} {Ω D : Set (V d)} {F : Gauge d} {U : Set (State d)}
  {X W Y : State d → V d} {p r g : MvPolynomial (Fin d) ℂ}

theorem Equation.degree_pos (h : Equation (X '' U) p) (hu : U.Nonempty) :
    0 < p.totalDegree := by
  obtain ⟨s,hs⟩ := hu
  obtain ⟨j,hj⟩ := nonzero_partial h.1.ne_zero (h.vanish (mem_image_of_mem X hs))
  exact Nat.zero_lt_of_lt (partial_degree hj)

theorem Equation.regular_away (hg : Equation (Y '' U) g) (hu : U.Nonempty)
    (h : (∃ y ∈ Y '' U, eval (complexPoint y) p ≠ 0) ∨ (p = g ∧ 2 < p.totalDegree)) :
    ∃ s ∈ U, RealRegular g (Y s) ∧
      (eval (complexPoint (Y s)) p ≠ 0 ∨ (p = g ∧ 2 < p.totalDegree)) := by
  obtain ⟨j,s,hs,hj⟩ := hg.regular hu
  rcases h with ⟨y,hy,he⟩|he
  · by_contra! hn
    have hd : g ∣ p * pderiv j g := by
      apply (hg.2 _).mp
      rintro _ ⟨t,ht,rfl⟩
      rw [map_mul]
      by_cases h : eval (complexPoint (Y t)) (pderiv j g) = 0
      · rw [h,mul_zero]
      exact mul_eq_zero_of_left (hn t ht ⟨j,h⟩).1 _
    rcases hg.1.prime.dvd_or_dvd hd with h|h
    · exact he ((hg.2 _).mpr h _ hy)
    exact hj ((hg.2 _).mpr h _ (mem_image_of_mem Y hs))
  exact ⟨s,hs,⟨j,hj⟩,Or.inr he⟩

theorem Incidence.impossible (h : Incidence F U Ω D X W Y) (hd : 2 ≤ d)
    (hu : U.Nonempty) (hp : Equation (X '' U) p)
    (hw : Equation (W '' U) r) (hg : Equation (Y '' U) g)
    (he : (∃ y ∈ Y '' U, eval (complexPoint y) p ≠ 0) ∨ (p = g ∧ 2 < p.totalDegree)) :
    False := by
  obtain ⟨s,hs,hr,hs'⟩ := hg.regular_away hu he
  obtain ⟨w,hc⟩ := curved_real_contact hd h.base h.curved (h.hit.target s hs) hr (by
    filter_upwards [h.hit.open_slice h.base h.curved hs (h.covers s hs).1] with y hy hf
    obtain ⟨t,ht,rfl⟩ := hy hf
    exact hg.vanish (mem_image_of_mem Y ht.1))
  obtain ⟨e,hne,hb⟩ := h.branches hd hu hp hw hg
  obtain ⟨x,v,a,hv,ha,hx,ht,hc'⟩ := tangent_intersection hp.1 (hp.degree_pos hu) hc hs'
    (mul_ne_zero hne (top_nonzero hg.1.ne_zero))
  rw [map_mul] at hv
  exact no_branches hp.1 hx ht ha hc' (right_ne_zero_of_mul hv) (hb v (left_ne_zero_of_mul hv))

end MinkowskiBilliard.V3.Chord

namespace MinkowskiBilliard.V3
open Chord

theorem theorem_4 : Theorem4 := by
  intro d hd F hF Ω hΩ hc q U hu A B ha hb _ _ hbox hp
  obtain ⟨T,D,X,W,Y,p,r,g,h,hx,hw,hy,he⟩ := degree_escape hd hF hΩ hc hu ha hb hbox hp
  rcases he with he|⟨hpg,hdeg⟩
  · exact h.impossible hd hu.1 hx hw hy (Or.inl he)
  have hx' : Equation (X '' U) g := by
    refine ⟨hy.1,fun f => (hx.2 f).trans ⟨fun h => dvd_trans (hx.1.dvd_symm hy.1 hpg) h,
      fun h => dvd_trans hpg h⟩⟩
  exact h.impossible hd hu.1 hx' hw hy (Or.inr ⟨rfl,hdeg⟩)

end MinkowskiBilliard.V3

