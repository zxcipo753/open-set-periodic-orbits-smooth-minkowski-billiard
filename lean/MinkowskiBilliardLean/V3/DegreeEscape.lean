module

public import MinkowskiBilliardLean.V3.QuadricContinuation

/-! In the algebraic chord obstruction, either the two hypersurfaces
are distinct or their common equation has degree strictly above two. -/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace MinkowskiBilliard.V3.Chord
open MvPolynomial

variable {d q : ℕ} {Ω D A B : Set (V d)} {F : Gauge d} {U : Set (State d)}
    {X W Y : State d → V d} {Q : Quadric d}

def Equation (A : Set (V d)) (p : MvPolynomial (Fin d) ℂ) :=
  Irreducible p ∧ ∀ r : MvPolynomial (Fin d) ℂ,
    (∀ x ∈ A, eval (complexPoint x) r = 0) ↔ p ∣ r

theorem Incidence.transfer_quadric (h : Incidence F U Ω D X W Y) (hd : 2 ≤ d)
    (hx : On Q Ω U X)
    (ht : ∀ r : MvPolynomial (Fin d) ℂ, (∀ x ∈ X '' U, eval (complexPoint x) r = 0) →
      ∀ y ∈ Y '' U, eval (complexPoint y) r = 0) :
    On Q Ω U Y := by
  obtain ⟨g,hg⟩ := quadric_equation Q
  have he : ∀ y ∈ Y '' U, Q.value y = Q.level := by
    intro y hy
    apply (hg y).mp
    refine ht g ?_ y hy
    rintro _ ⟨s,hs,rfl⟩
    exact (hg _).mpr (hx s hs).eq
  intro s hs
  refine ⟨h.hit.target s hs,regular_quadric hd h.base h.curved (hx s hs) (h.hit.target s hs)
    (he _ (mem_image_of_mem Y hs)),?_⟩
  filter_upwards [h.hit.open_slice h.base h.curved hs (h.covers s hs).1] with y hy hf
  obtain ⟨u,hu,e⟩ := hy hf
  exact he y ⟨u,hu.1,e⟩

theorem Incidence.degree_gap (h : Incidence F U Ω D X W Y) (hd : 2 ≤ d)
    (hne : U.Nonempty) (he : Escape Ω U X Y) {p g : MvPolynomial (Fin d) ℂ}
    (hx : Equation (X '' U) p) (hy : Equation (Y '' U) g) (hs : p ∣ g) :
    2 < g.totalDegree := by
  rcases he with ⟨_,hn⟩|⟨Q,hQ,hn⟩
  · by_contra! hdeg
    obtain ⟨Q,h₁,h₂⟩ := quadratic_model hdeg hy.1.ne_zero
    refine hn ⟨Q,h.continue_quadric hd hne h₁ ?_⟩
    rintro z (hz|hz)
    · exact h₂ z ((hx.2 g).mpr hs z hz)
    exact h₂ z ((hy.2 g).mpr (dvd_refl g) z hz)
  apply (hn (h.transfer_quadric hd hQ ?_)).elim
  intro r hr
  exact (hy.2 r).mpr (dvd_trans (hx.1.dvd_symm hy.1 hs) ((hx.2 r).mp hr))

theorem degree_escape (hd : 2 ≤ d) (hF : SmoothNorm F) (hΩ : Domain Ω) (hc : Positive Ω)
    (hu : Family F Ω q U) (ha : algebraicPatch A) (hb : algebraicPatch B)
    (hbox : phase F '' U = A ×ˢ B) (hp : Propagates F Ω q U) :
    ∃ Ω D X W Y p r g, Incidence F U Ω D X W Y ∧
      Equation (X '' U) p ∧ Equation (W '' U) r ∧ Equation (Y '' U) g ∧
      ((∃ y ∈ Y '' U, eval (complexPoint y) p ≠ 0) ∨ (p ∣ g ∧ 2 < g.totalDegree)) := by
  obtain ⟨T,M,R,P,S,h,e,⟨p,hx⟩,⟨r,hw⟩,g,hy⟩ := algebraic_escape hd hF hΩ hc hu ha hb hbox hp
  refine ⟨T,M,R,P,S,p,r,g,h,hx,hw,hy,?_⟩
  by_cases hs : p ∣ g
  · exact Or.inr ⟨hs,h.degree_gap hd hu.1 e hx hy hs⟩
  left
  by_contra! ha'
  exact hs (hy.1.dvd_symm hx.1 ((hy.2 p).mp ha'))

end MinkowskiBilliard.V3.Chord
