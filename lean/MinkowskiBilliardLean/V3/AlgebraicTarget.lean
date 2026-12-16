module

public import MinkowskiBilliardLean.V3.PhaseContinuation

/-! Recover the irreducible equation of a target wall. Only the initial
product has to be algebraic in advance. -/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace MinkowskiBilliard.V3.Chord
open MvPolynomial

variable {d q i : ℕ} {Ω D A B : Set (V d)} {F H : Gauge d} {U : Set (State d)}
    {X W Y : State d → V d} {s : State d}

def PrincipalWall (A : Set (V d)) :=
  ∃ p : MvPolynomial (Fin d) ℂ, Irreducible p ∧
    ∀ r : MvPolynomial (Fin d) ℂ, (∀ x ∈ A, eval (complexPoint x) r = 0) ↔ p ∣ r

theorem PrincipalWall.relation (h : PrincipalWall A) : RelationOn A := by
  obtain ⟨p,hp,he⟩ := h
  exact ⟨p,hp.ne_zero,(he p).mpr (dvd_refl _)⟩

theorem vector_factor (ha : algebraicPatch A) (hb : algebraicPatch B)
    (hbox : phase F '' U = A ×ˢ B) (hne : U.Nonempty) (hx : Vector U (phase F) X)
    (hr : RelationOn (X '' U)) :
    ∃ p : MvPolynomial (Fin d) ℂ, Irreducible p ∧ ∀ x ∈ X '' U, eval (complexPoint x) p = 0 := by
  obtain ⟨p,hp,he⟩ := hr
  obtain ⟨g,hg,_,he'⟩ := (vector_prime ha hb hbox hx).irreducible_factor hne hp
    (fun s hs => he _ (mem_image_of_mem _ hs))
  refine ⟨g,hg,?_⟩
  rintro _ ⟨s,hs,rfl⟩
  exact he' s hs

theorem Hit.algebraic_target (h : Hit Ω D U X W Y) (hΩ : Domain Ω) (hc : Positive Ω)
    (ha : algebraicPatch A) (hb : algebraicPatch B) (hbox : phase F '' U = A ×ˢ B)
    (hs : s ∈ U) (hop : ∀ᶠ x in 𝓝 (X s), x ∈ frontier Ω → x ∈ X '' fiber U W (W s))
    (hx : Vector U (phase F) X) (hy : Vector U (phase F) Y) (hv : Vector U (pair X W) Y)
    (hr : RelationOn (X '' U)) : PrincipalWall (Y '' U) := by
  obtain ⟨p,hp,he⟩ := vector_factor ha hb hbox ⟨s,hs⟩ hx hr
  obtain ⟨j,hj⟩ := rich_projection hΩ.1 (h.source s hs) hop
  have hm : X '' fiber U W (W s) ⊆ X '' U := image_mono (fun _ h => h.1)
  have hprime := projected_prime hj hp (fun x hx' => he x (hm hx'))
  obtain ⟨r,hr',hvan⟩ := slice_equation hv ⟨s,hs,rfl⟩ hprime hr
  have ho := h.open_slice hΩ hc hs hop
  have hrel : RelationOn (Y '' U) := by
    refine ⟨r,hr',phase_continue ha hb hbox hs hy ?_⟩
    filter_upwards [ho] with y hy' hmem
    obtain ⟨t,ht,rfl⟩ := hmem
    exact hvan _ (hy' (h.target _ ht))
  obtain ⟨g,hg,he'⟩ := vector_factor ha hb hbox ⟨s,hs⟩ hy hrel
  have hopen : ∀ᶠ y in 𝓝 (Y s), y ∈ frontier Ω → y ∈ Y '' U :=
    ho.mono fun _ h' m => image_mono (show fiber U W (W s) ⊆ U from fun _ z => z.1) (h' m)
  obtain ⟨k,hk⟩ := rich_projection hΩ.1 (h.target s hs) hopen
  exact ⟨g,hg,hk.ideal hg he'⟩

theorem Hit.reverse (h : Hit Ω D U X W Y) : Hit Ω D U Y W X := by
  refine ⟨h.target,h.parameter,h.source,fun s hs => Ne.symm (h.distinct s hs),fun s hs => ?_⟩
  obtain ⟨g,hg,t,ht,he⟩ := h.direction s hs
  exact ⟨g,hg,-t,neg_ne_zero.mpr ht,by rw [← neg_sub,map_neg,he,neg_smul]⟩

theorem position_slice (hd : 2 ≤ d) (hF : SmoothNorm F) (hH : SmoothNorm H)
    (he : Dual F H) (hΩ : Domain Ω) (hu : Family F Ω q U) (hs : s ∈ U) (hi : i ≤ q) :
    ∀ᶠ x in 𝓝 (pos F Ω i s), x ∈ frontier Ω →
      x ∈ pos F Ω i '' fiber U (mom F Ω i) (mom F Ω i s) := by
  have hm : mom F Ω i s ∈ frontier (Polar.ball H) :=
    (Polar.ball_frontier hH).mpr (he _ (RegularOrbit.mem_outgoing
      (shifted_regular (hu.2.2 _ hs) i)).2.1).1
  have ht : Tendsto (fun x => (x,mom F Ω i s)) (𝓝 (pos F Ω i s))
      (𝓝 (pair (pos F Ω i) (mom F Ω i) s)) := tendsto_id.prodMk_nhds tendsto_const_nhds
  filter_upwards [ht.eventually (phase_open hd hF hH he hΩ hu hs hi)] with x hx hx'
  obtain ⟨z,hz,e⟩ := hx hx' hm
  exact ⟨z,⟨hz,congrArg Prod.snd e⟩,congrArg Prod.fst e⟩

theorem momentum_slice (hd : 2 ≤ d) (hF : SmoothNorm F) (hH : SmoothNorm H)
    (he : Dual F H) (hΩ : Domain Ω) (hu : Family F Ω q U) (hs : s ∈ U) (hi : i < q) :
    ∀ᶠ w in 𝓝 (mom F Ω i s), w ∈ frontier (Polar.ball H) →
      w ∈ mom F Ω i '' fiber U (pos F Ω (i+1)) (pos F Ω (i+1) s) := by
  have h := reflection hF hH he hu hi
  apply h.reverse.open_slice (Polar.ball_domain hd hH) (Polar.ball_positive hH) hs
  have ht : Tendsto (fun w => (pos F Ω (i+1) s,w)) (𝓝 (mom F Ω (i+1) s))
      (𝓝 (pair (pos F Ω (i+1)) (mom F Ω (i+1)) s)) := tendsto_const_nhds.prodMk_nhds tendsto_id
  filter_upwards [ht.eventually (phase_open hd hF hH he hΩ hu hs (i := i+1) hi)] with w hw hw'
  obtain ⟨z,hz,e⟩ := hw (h.parameter _ hs) hw'
  have e₁ := congrArg Prod.fst e
  have e₂ := congrArg Prod.snd e
  exact ⟨z,⟨hz,e₁⟩,e₂⟩


def Covers (Ω D : Set (V d)) (U : Set (State d)) (X W : State d → V d) :=
  ∀ s ∈ U, (∀ᶠ x in 𝓝 (X s), x ∈ frontier Ω → x ∈ X '' fiber U W (W s)) ∧
    (∀ᶠ w in 𝓝 (W s), w ∈ frontier D → w ∈ W '' fiber U X (X s))

theorem flight_covers (hd : 2 ≤ d) (hF : SmoothNorm F) (hH : SmoothNorm H)
    (he : Dual F H) (hΩ : Domain Ω) (hu : Family F Ω q U) (hi : i ≤ q) :
    Covers Ω (Polar.ball H) U (pos F Ω i) (mom F Ω i) := by
  intro s hs
  refine ⟨position_slice hd hF hH he hΩ hu hs hi,?_⟩
  have ht : Tendsto (fun w => (pos F Ω i s,w)) (𝓝 (mom F Ω i s))
      (𝓝 (pair (pos F Ω i) (mom F Ω i) s)) := tendsto_const_nhds.prodMk_nhds tendsto_id
  filter_upwards [ht.eventually (phase_open hd hF hH he hΩ hu hs hi)] with w hw hw'
  have hx : pos F Ω i s ∈ frontier Ω :=
    (RegularOrbit.mem_outgoing (shifted_regular (hu.2.2 _ hs) i)).1
  obtain ⟨z,hz,e⟩ := hw hx hw'
  have e₁ := congrArg Prod.fst e
  have e₂ := congrArg Prod.snd e
  exact ⟨z,⟨hz,e₁⟩,e₂⟩

theorem reflection_covers (hd : 2 ≤ d) (hF : SmoothNorm F) (hH : SmoothNorm H)
    (he : Dual F H) (hΩ : Domain Ω) (hc : Positive Ω) (hu : Family F Ω q U) (hi : i < q) :
    Covers (Polar.ball H) Ω U (mom F Ω i) (pos F Ω (i+1)) :=
  fun _ hs => ⟨momentum_slice hd hF hH he hΩ hu hs hi,
    (flight hH he hu hi).open_slice hΩ hc hs (position_slice hd hF hH he hΩ hu hs hi.le)⟩

end MinkowskiBilliard.V3.Chord
