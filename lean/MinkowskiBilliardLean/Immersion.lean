module

public import MinkowskiBilliardLean.Orbits
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Calculus.FDeriv.Prod

/-! Openness on a regular level set by two applications of the inverse function theorem. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff
namespace MinkowskiBilliard

section Level
variable {P E R : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup R] [NormedSpace ℝ R] [FiniteDimensional ℝ R]

/-- If f immerses the expected number of parameters into a level of g,
then any property of all nearby images holds relatively locally in that level. -/
theorem immersion_level {a : P} {f : P → E} {g : E → R} {p : E → Prop}
    (dim : Module.finrank ℝ E = Module.finrank ℝ P + Module.finrank ℝ R)
    (hf : ContDiffAt ℝ 1 f a) (hg : ContDiffAt ℝ 1 g (f a))
    (hi : Injective (fderiv ℝ f a)) (hs : Surjective (fderiv ℝ g (f a)))
    (hc : ∀ᶠ x in 𝓝 a, g (f x) = g (f a)) (hp : ∀ᶠ x in 𝓝 a, p (f x)) :
    ∀ᶠ y in 𝓝 (f a), g y = g (f a) → p y := by
  let A := fderiv ℝ f a
  let B := fderiv ℝ g (f a)
  have ha : HasFDerivAt f A a := (hf.differentiableAt one_ne_zero).hasFDerivAt
  have hb : HasFDerivAt g B (f a) := (hg.differentiableAt one_ne_zero).hasFDerivAt
  have hzero : B.comp A = 0 := (hb.comp a ha).unique
    ((hasFDerivAt_const (g (f a)) a).congr_of_eventuallyEq hc)
  obtain ⟨l, hl⟩ := A.toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr hi)
  let L : E →L[ℝ] P := LinearMap.toContinuousLinearMap l
  have hL (x : P) : L (A x) = x := DFunLike.congr_fun hl x
  have hB (x : P) : B (A x) = 0 := DFunLike.congr_fun hzero x
  let H : E → P × R := fun y => (L y, g y)
  let D := L.prod B
  have surj : Surjective D := by
    rintro ⟨x, z⟩
    obtain ⟨y, hy⟩ := hs z
    change B y = z at hy
    refine ⟨y + A (x - L y), Prod.ext ?_ ?_⟩
    · change L _ = x
      rw [map_add, hL, add_sub_cancel]
    · change B _ = z
      rw [map_add, hB, add_zero, hy]
  have inj : Injective D :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := D.toLinearMap)
      (by rw [Module.finrank_prod, dim])).mpr surj
  let e := ContinuousLinearEquiv.ofBijective D (LinearMap.ker_eq_bot.mpr inj)
    (LinearMap.range_eq_top.mpr surj)
  have he : HasStrictFDerivAt H (e : E →L[ℝ] P × R) (f a) :=
    (L.contDiff.contDiffAt.prodMk hg).hasStrictFDerivAt' (L.hasFDerivAt.prodMk hb) one_ne_zero
  let chart := he.toOpenPartialHomeomorph H
  have hn : chart.source ∈ 𝓝 (f a) :=
    chart.open_source.mem_nhds he.mem_toOpenPartialHomeomorph_source
  have hu : map (L ∘ f) (𝓝 a) = 𝓝 (L (f a)) := by
    apply ((L.contDiff.contDiffAt.comp a hf).hasStrictFDerivAt'
      (L.hasFDerivAt.comp a ha) one_ne_zero).map_nhds_eq_of_surj
    exact LinearMap.range_eq_top.mpr (fun x => ⟨x, hL x⟩)
  have hv : ∀ᶠ z in 𝓝 (L (f a)), ∃ x, L (f x) = z ∧ f x ∈ chart.source ∧
      g (f x) = g (f a) ∧ p (f x) := by
    rw [← hu, eventually_map]
    filter_upwards [ha.continuousAt.preimage_mem_nhds hn, hc, hp] with x hx heq hpx
    exact ⟨x, rfl, hx, heq, hpx⟩
  filter_upwards [hn, L.continuous.continuousAt.eventually hv] with y hy hy'
  intro hgy
  obtain ⟨x, hx, hfx, hgc, hpx⟩ := hy'
  have eq : f x = y := chart.injOn hfx hy (Prod.ext hx (hgc.trans hgy.symm))
  exact eq ▸ hpx

end Level

variable {d q : ℕ} {F : Gauge d} {Ω : Set (V d)} {x : V d} {g : V d → ℝ}

theorem Defining.frontier_zero (hg : Defining Ω x g) (ho : IsOpen Ω) :
    ∀ᶠ y in 𝓝 x, y ∈ frontier Ω → g y = 0 := by
  filter_upwards [eventually_eventually_nhds.mpr hg.2.2] with y hy
  intro hb
  have h := hy.self_of_nhds
  apply le_antisymm
  · by_contra! hp
    obtain ⟨z, hz, he, hz'⟩ := ((mem_closure_iff_frequently.mp hb.1).and_eventually
      (hy.and (h.1.continuousAt.eventually (lt_mem_nhds hp)))).exists
    exact (he.2.mp hz).not_ge (le_of_lt hz')
  · exact le_of_not_gt (fun hn => hb.2 (by rw [ho.interior_eq]; exact h.2.mpr hn))

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]

/-- The level equations for the complete section are the wall equation
and the unit-speed equation. Surjectivity follows from strict departure
and Euler's identity, without assuming a coordinate chart for the section. -/
theorem section_lift (hd : 1 ≤ d) (hF : SmoothNorm F) (ho : IsOpen Ω)
    (dim : Module.finrank ℝ P = 2*(d-1))
    {a : P} {f : P → State d} (hf : ContDiffAt ℝ 1 f a)
    (hi : Injective (fderiv ℝ f a)) (hout : ∀ᶠ z in 𝓝 a, f z ∈ outgoing F Ω)
    {p : State d → Prop} (hp : ∀ᶠ z in 𝓝 a, p (f z)) :
    ∃ W : Set (State d), IsOpen W ∧ f a ∈ W ∧ ∀ y ∈ W ∩ outgoing F Ω, p y := by
  obtain ⟨-, hunit, g, hg, hneg⟩ := hout.self_of_nhds
  let G : State d → ℝ × ℝ := fun s => (g s.1, F s.2)
  have hg' := hg.2.2.self_of_nhds.1
  have hF' := (hF.2.2 _ (unit_ne_zero hunit)).1
  have hG : ContDiffAt ℝ 1 G (f a) :=
    ((hg'.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).comp (f a) contDiffAt_fst).prodMk
      ((hF'.of_le (by simp)).comp (f a) contDiffAt_snd)
  have hs : Surjective (fderiv ℝ G (f a)) := by
    have hg₁ := (hg'.differentiableAt (by simp)).hasFDerivAt.comp (f a)
      (hasFDerivAt_fst (𝕜 := ℝ))
    have hf₁ := (hF'.differentiableAt (by simp)).hasFDerivAt.comp (f a)
      (hasFDerivAt_snd (𝕜 := ℝ))
    have h := (hg₁.prodMk hf₁).fderiv
    simp only [Function.comp_apply] at h
    unfold G
    rw [h]
    rintro ⟨r,s⟩
    refine ⟨((r / fderiv ℝ g (f a).1 (f a).2) • (f a).2, s • (f a).2), Prod.ext ?_ ?_⟩
    · change fderiv ℝ g (f a).1 ((r / fderiv ℝ g (f a).1 (f a).2) • (f a).2) = r
      rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hneg.ne]
    · change momentum F (f a).2 (s • (f a).2) = s
      rw [map_smul, hF.euler (unit_ne_zero hunit), hunit, smul_eq_mul, mul_one]
  have hd' : Module.finrank ℝ (State d) = Module.finrank ℝ P + Module.finrank ℝ (ℝ × ℝ) := by
    simp only [State, V, Module.finrank_prod, Module.finrank_self, finrank_euclideanSpace_fin, dim]
    omega
  have lev : ∀ᶠ y in 𝓝 (f a), y ∈ outgoing F Ω → G y = G (f a) := by
    filter_upwards [continuousAt_fst.eventually (hg.frontier_zero ho)] with y hy
    intro h
    exact Prod.ext ((hy h.1).trans hg.1.symm) (h.2.1.trans hunit.symm)
  have hc : ∀ᶠ z in 𝓝 a, G (f z) = G (f a) := by
    filter_upwards [hf.continuousAt.eventually lev, hout] with z hz hz'
    exact hz hz'
  have h := (immersion_level hd' hf hG hi hs hc hp).and lev
  obtain ⟨W, hW, hop, hw⟩ := mem_nhds_iff.mp h
  exact ⟨W, hop, hw, fun _ hy => (hW hy.1).1 ((hW hy.1).2 hy.2)⟩

/-- Transfer a parametrized polygon to a nonempty relatively open family.
Any additional conclusion, such as the perimeter, transfers as well. -/
theorem family_of_polygons (hd : 1 ≤ d) (hF : SmoothNorm F) (ho : IsOpen Ω)
    (dim : Module.finrank ℝ P = 2*(d-1))
    {a : P} {S : P → ℕ → State d} (hf : ContDiffAt ℝ 1 (fun z => S z 0) a)
    (hi : Injective (fderiv ℝ (fun z => S z 0) a))
    (hpoly : ∀ᶠ z in 𝓝 a, Polygon F Ω q (S z))
    {p : State d → Prop} (hp : ∀ᶠ z in 𝓝 a, p (S z 0)) :
    ∃ U, Family F Ω q U ∧ ∀ y ∈ U, p y := by
  have h₀ := hpoly.mono fun _ h => (h.steps 0 h.pos).1
  obtain ⟨W, hw, hw', h⟩ := section_lift hd hF ho dim hf hi h₀
    (p := fun s => RegularOrbit F Ω q s ∧ p s)
    ((hpoly.and hp).mono fun _ h => ⟨h.1.regular hF ho, h.2⟩)
  exact ⟨W ∩ outgoing F Ω, ⟨⟨S a 0, hw', h₀.self_of_nhds⟩, ⟨W, hw, rfl⟩,
    fun y hy => (h y hy).1⟩, fun y hy => (h y hy).2⟩

end MinkowskiBilliard
