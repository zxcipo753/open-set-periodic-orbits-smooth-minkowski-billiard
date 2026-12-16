module

public import MinkowskiBilliardLean.V3.EscapingChord
public import MinkowskiBilliardLean.V3.PolynomialTangency

/-! Reduction to a single rational chord with three irreducible
hypersurfaces and genuine open slices on both sides. -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped RealInnerProductSpace
namespace MinkowskiBilliard.V3.Chord

variable {d q : ℕ} {Ω D A B : Set (V d)} {F : Gauge d} {U : Set (State d)}
    {X W Y : State d → V d} {Q : Quadric d}

theorem quadric_equation (Q : Quadric d) : ∃ g : MvPolynomial (Fin d) ℂ,
    ∀ x, MvPolynomial.eval (complexPoint x) g = 0 ↔ Q.value x = Q.level := by
  have hx : Vector univ (id : State d → State d) Prod.fst := Vector.first
  have hv : Scalar univ (id : State d → State d) (fun s => Q.value s.1 - Q.level) :=
    (((hx.linear Q.A).inner hx).add
      ((Scalar.const 2).mul ((Vector.const Q.w).inner hx))).sub (Scalar.const _)
  obtain ⟨p,r,he⟩ := hv.complexify
  obtain ⟨g,hg⟩ := specialize_left p 0
  have eq (x : V d) : MvPolynomial.eval (complexPoint x) g = 0 ↔ Q.value x = Q.level := by
    obtain ⟨hr,hv'⟩ := he (x,0) trivial
    rw [hg,← sub_eq_zero (a := Q.value x) (b := Q.level)]
    have e : ((Q.value x - Q.level : ℝ) : ℂ) =
        MvPolynomial.eval (twoPoints x 0) p / MvPolynomial.eval (twoPoints x 0) r := hv'
    rw [← Complex.ofReal_eq_zero,e,div_eq_zero_iff]
    exact (or_iff_left hr).symm
  exact ⟨g,eq⟩

theorem On.relation (hn : U.Nonempty) (h : On Q Ω U X) : RelationOn (X '' U) := by
  obtain ⟨g,eq⟩ := quadric_equation Q
  refine ⟨g,?_,?_⟩
  · intro e
    obtain ⟨s,hs⟩ := hn
    have he' : Q.value = fun _ => Q.level :=
      funext fun x => (eq x).mp (by rw [e,map_zero])
    have hd := (Q.value_deriv (X s)).unique
      ((hasFDerivAt_const (𝕜 := ℝ) Q.level (X s)).congr_of_eventuallyEq
        (EventuallyEq.of_eq he'))
    have hz := (smul_eq_zero.mp hd).resolve_left (by norm_num)
    exact (h s hs).2.1 (Quadric.inner_injective (by rw [hz,map_zero]))
  rintro _ ⟨s,hs,rfl⟩
  exact (eq _).mpr (h s hs).eq

theorem Surface.relation (hn : U.Nonempty) (h : Surface Ω U X) : RelationOn (X '' U) := by
  rcases h with ha|⟨Q,hQ⟩
  · exact patch_relation ha
  exact hQ.relation hn

theorem surface_ideal (ha : algebraicPatch A) (hb : algebraicPatch B)
    (hbox : phase F '' U = A ×ˢ B) (hne : U.Nonempty) (hx : Vector U (phase F) X)
    (hΩ : Table Ω) (h : Surface Ω U X) (hm : ∀ s ∈ U, X s ∈ frontier Ω)
    (ho : ∀ s ∈ U, ∀ᶠ x in 𝓝 (X s), x ∈ frontier Ω → x ∈ X '' fiber U W (W s)) :
    PrincipalWall (X '' U) := by
  obtain ⟨p,hp,he⟩ := vector_factor ha hb hbox hne hx (h.relation hne)
  obtain ⟨s,hs⟩ := hne
  have hop : ∀ᶠ x in 𝓝 (X s), x ∈ frontier Ω → x ∈ X '' U :=
    (ho s hs).mono fun _ e ht => image_mono (show fiber U W (W s) ⊆ U from fun _ z => z.1) (e ht)
  obtain ⟨j,hj⟩ := rich_projection hΩ (hm s hs) hop
  exact ⟨p,hp,hj.ideal hp he⟩

theorem algebraic_escape (hd : 2 ≤ d) (hF : SmoothNorm F) (hΩ : Domain Ω) (hc : Positive Ω)
    (hu : Family F Ω q U) (ha : algebraicPatch A) (hb : algebraicPatch B)
    (hbox : phase F '' U = A ×ˢ B) (hp : Propagates F Ω q U) :
    ∃ Ω D X W Y, Incidence F U Ω D X W Y ∧ Escape Ω U X Y ∧
      PrincipalWall (X '' U) ∧ PrincipalWall (W '' U) ∧ PrincipalWall (Y '' U) := by
  obtain ⟨T,M,R,P,S,h,e⟩ := escaping_chord hd hF hΩ hc hu ha hb hbox hp
  have hr : Surface T U R := by
    rcases e with ⟨a,_⟩|⟨Q,a,_⟩
    · exact Or.inl a
    exact Or.inr ⟨Q,a⟩
  obtain ⟨hx,hw⟩ := pair_iff.mp h.forward
  refine ⟨T,M,R,P,S,h,e,
    surface_ideal (W := P) ha hb hbox hu.1 hx h.base.1 hr h.hit.source
      (fun s hs => (h.covers s hs).1),
    surface_ideal (W := R) ha hb hbox hu.1 hw h.other.1 h.parameter h.hit.parameter
      (fun s hs => (h.covers s hs).2),?_⟩
  obtain ⟨s,hs⟩ := hu.1
  exact h.hit.algebraic_target h.base h.curved ha hb hbox hs (h.covers s hs).1 hx
    (h.endpoint.transfer h.forward) h.endpoint (hr.relation hu.1)

end MinkowskiBilliard.V3.Chord
