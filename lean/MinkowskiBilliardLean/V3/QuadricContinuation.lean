module

public import MinkowskiBilliardLean.V3.QuadraticEquation

/-! Nonconstant quadratic equations on relatively open pieces of
positively curved walls are regular everywhere on these pieces. -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped RealInnerProductSpace
namespace MinkowskiBilliard.V3.Chord
variable {d : ℕ} {Ω D A : Set (V d)} {F : Gauge d} {U : Set (State d)}
    {X W Y : State d → V d} {Q : Quadric d} {x y : V d}

theorem secant_transverse (hd : 2 ≤ d) (hΩ : Domain Ω) (hc : Positive Ω)
    (hx : Q.Patch Ω x) (hy : y ∈ frontier Ω) (hne : y ≠ x) :
    ⟪Q.normal x,y-x⟫ ≠ 0 := by
  obtain ⟨g,hg⟩ := hΩ.1.2.2.2 _ hx.1
  obtain ⟨t,ht,he⟩ := hx.conormal hd hΩ hg
  rw [← innerSL_apply_apply ℝ,he,smul_apply,smul_eq_mul]
  exact mul_ne_zero ht (Quadric.strict_normal hΩ hc hx.1 hy hne hg).ne

theorem regular_quadric (hd : 2 ≤ d) (hΩ : Domain Ω) (hc : Positive Ω)
    (hx : Q.Patch Ω x) (hy : y ∈ frontier Ω) (he : Q.value y = Q.level) :
    Q.normal y ≠ 0 := by
  by_cases e : y = x
  · exact e.symm ▸ hx.2.1
  intro hn
  have h₁ := Q.secant (he.trans hx.eq.symm)
  have h₂ := Q.secant (hx.eq.trans he.symm)
  rw [hn,inner_zero_left,← neg_sub y x,map_neg,inner_neg_left,inner_neg_right] at h₂
  exact secant_transverse hd hΩ hc hx hy e (by linarith)

theorem quadratic_patches (hd : 2 ≤ d) (hΩ : Domain Ω) (hc : Positive Ω)
    (ha : ∀ x ∈ A, x ∈ frontier Ω) (ho : ∀ x ∈ A, ∀ᶠ y in 𝓝 x, y ∈ frontier Ω → y ∈ A)
    (hx : x ∈ A) (hy : y ∈ A) (hne : y ≠ x)
    (hn : ∃ z, Q.value z ≠ Q.level) (he : ∀ z ∈ A, Q.value z = Q.level) :
    ∀ z ∈ A, Q.Patch Ω z := by
  have patch (u) (hu : u ∈ A) (h : Q.normal u ≠ 0) : Q.Patch Ω u :=
    ⟨ha _ hu,h,(ho _ hu).mono fun _ hz hf => he _ (hz hf)⟩
  obtain ⟨a,ha',hr⟩ : ∃ a ∈ A, Q.normal a ≠ 0 := by
    by_contra! h
    have hn' : ∃ v, Q.A v ≠ 0 := by
      by_contra! hz
      have hw := h x hx
      rw [Quadric.normal,hz,zero_add] at hw
      obtain ⟨z,hz'⟩ := hn
      apply hz'
      rw [← he _ hx]
      simp [Quadric.value,hz,hw]
    obtain ⟨v,hv⟩ := hn'
    let P : Quadric d := ⟨0,Q.A v,2 * ⟪Q.A v,x⟫,by simp⟩
    have hu (u) (hu : u ∈ A) : ⟪Q.A v,u-x⟫ = 0 := by
      rw [Q.symm,← Q.normal_sub,h u hu,h x hx,sub_self,inner_zero_left]
    have hp : P.Patch Ω x := by
      refine ⟨ha _ hx,by simpa [P,Quadric.normal],?_⟩
      filter_upwards [ho x hx] with u h' hfr
      have e := hu u (h' hfr)
      rw [inner_sub_right,sub_eq_zero] at e
      simp [P,Quadric.value,e]
    exact secant_transverse hd hΩ hc hp (ha _ hy) hne (by simpa [P,Quadric.normal] using hu y hy)
  intro z hz
  exact patch z hz (regular_quadric hd hΩ hc (patch a ha' hr) (ha z hz) (he z hz))

theorem Incidence.wall_open (h : Incidence F U Ω D X W Y) :
    ∀ x ∈ X '' U ∪ Y '' U, ∀ᶠ y in 𝓝 x, y ∈ frontier Ω → y ∈ X '' U ∪ Y '' U := by
  rintro _ (⟨s,hs,rfl⟩|⟨s,hs,rfl⟩)
  · filter_upwards [(h.covers s hs).1] with z hz hm
    obtain ⟨r,hr,e⟩ := hz hm
    exact Or.inl ⟨r,hr.1,e⟩
  filter_upwards [h.hit.open_slice h.base h.curved hs (h.covers s hs).1] with z hz hm
  obtain ⟨r,hr,e⟩ := hz hm
  exact Or.inr ⟨r,hr.1,e⟩

theorem Incidence.continue_quadric (h : Incidence F U Ω D X W Y) (hd : 2 ≤ d)
    (hne : U.Nonempty) (hn : ∃ z, Q.value z ≠ Q.level)
    (he : ∀ z ∈ X '' U ∪ Y '' U, Q.value z = Q.level) :
    On Q Ω U X ∧ On Q Ω U Y := by
  obtain ⟨s,hs⟩ := hne
  have ha : ∀ z ∈ X '' U ∪ Y '' U, z ∈ frontier Ω := by
    rintro _ (⟨t,ht,rfl⟩|⟨t,ht,rfl⟩)
    · exact h.hit.source t ht
    exact h.hit.target t ht
  have hq := quadratic_patches hd h.base h.curved ha h.wall_open
    (Or.inl (mem_image_of_mem X hs)) (Or.inr (mem_image_of_mem Y hs))
    (Ne.symm (h.hit.distinct _ hs)) hn he
  exact ⟨fun _ ht => hq _ (Or.inl (mem_image_of_mem X ht)),
    fun _ ht => hq _ (Or.inr (mem_image_of_mem Y ht))⟩

end MinkowskiBilliard.V3.Chord
