module

public import MinkowskiBilliardLean.V3.PatchDependence
public import MinkowskiBilliardLean.V3.WallProjection
public import MinkowskiBilliardLean.V3.AlternatingChords

/-! Specializing a rational chord at a fixed value of the second
coordinate produces a polynomial relation for the opposite endpoint. -/

@[expose] public section
noncomputable section
open Set
namespace MinkowskiBilliard.V3.Chord
open MvPolynomial
variable {d : ℕ} {X W Y : State d → V d} {U : Set (State d)} {w : V d}

def RelationOn (A : Set (V d)) :=
  ∃ p : MvPolynomial (Fin d) ℂ, p ≠ 0 ∧ ∀ x ∈ A, eval (complexPoint x) p = 0

theorem RelationOn.mono {A B : Set (V d)} (h : RelationOn A) (hb : B ⊆ A) :
    RelationOn B := by
  obtain ⟨p,hp,he⟩ := h
  exact ⟨p,hp,fun x hx => he x (hb hx)⟩

theorem patch_relation {A : Set (V d)} (ha : algebraicPatch A) : RelationOn A := by
  obtain ⟨p,hp,he⟩ := algebraic_patch_ideal ha
  exact ⟨p,hp.ne_zero,(he p).mpr (dvd_refl _)⟩

def fiber (U : Set (State d)) (W : State d → V d) (w : V d) :=
  {s ∈ U | W s = w}

theorem slice_rational (hy : Vector U (pair X W) Y) (w : V d) (i : Fin d) :
    QuotientOn (fiber U W w) (fun s => complexPoint (X s)) (fun s => complexPoint (Y s) i) := by
  obtain ⟨p,q,h⟩ := (hy i).complexify
  obtain ⟨a,ha⟩ := specialize_left p w
  obtain ⟨b,hb⟩ := specialize_left q w
  refine ⟨a,b,fun s hs => ?_⟩
  rw [ha,hb,← hs.2]
  exact h s hs.1

theorem slice_equation (hy : Vector U (pair X W) Y)
    (hne : (fiber U W w).Nonempty)
    (hz : PrimeImage (X '' fiber U W w) complexPoint)
    (ha : RelationOn (X '' U)) : RelationOn (Y '' fiber U W w) := by
  let T := fiber U W w
  let z := fun s : T => complexPoint (X s)
  let u := fun s : T => complexPoint (Y s)
  have : Nonempty T := hne.to_subtype
  have hp : PrimeImage univ z := by
    rintro p q ⟨s,_,hs⟩ ⟨t,_,ht⟩
    obtain ⟨_,⟨a,ha,rfl⟩,h₁,h₂⟩ := hz p q ⟨_,mem_image_of_mem _ s.property,hs⟩
      ⟨_,mem_image_of_mem _ t.property,ht⟩
    exact ⟨⟨a,ha⟩,trivial,h₁,h₂⟩
  have hr (i) : QuotientOn univ z (fun s => u s i) := by
    obtain ⟨p,q,h⟩ := slice_rational hy w i
    exact ⟨p,q,fun s _ => h _ s.property⟩
  obtain ⟨p,hp',he⟩ := ha
  obtain ⟨q,hq,he'⟩ := dependent_image hp hp'
    (fun s => he _ (mem_image_of_mem X s.property.1)) hr
  refine ⟨q,hq,?_⟩
  rintro _ ⟨s,hs,rfl⟩
  exact he' ⟨s,hs⟩

theorem projected_prime {A : Set (V d)} {i : Fin d} (hr : RichProjection A i)
    {p : MvPolynomial (Fin d) ℂ} (hp : Irreducible p)
    (he : ∀ x ∈ A, eval (complexPoint x) p = 0) : PrimeImage A complexPoint := by
  rintro a b ⟨x,hx,h₁⟩ ⟨y,hy,h₂⟩
  by_contra! hn
  have hd : p ∣ a*b := by
    apply (hr.ideal hp he _).mp
    intro t ht
    rw [map_mul]
    by_cases e : eval (complexPoint t) a = 0
    · exact mul_eq_zero_of_left e _
    exact mul_eq_zero_of_right _ (hn t ht e)
  rcases (Irreducible.prime hp).dvd_or_dvd hd with h|h
  · exact h₁ ((hr.ideal hp he _).mpr h _ hx)
  exact h₂ ((hr.ideal hp he _).mpr h _ hy)

end MinkowskiBilliard.V3.Chord
