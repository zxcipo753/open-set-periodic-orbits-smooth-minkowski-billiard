module

public import MinkowskiBilliardLean.V3.StationaryReturn

/-! Equivalence of the intrinsic return condition and stationarity of a graph
in any three regular wall coordinates. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff
namespace MinkowskiBilliard.V3.Triangle

variable {d r : ℕ} {Ω : Set (V d)} {F : Gauge d} {a b c : State d}
  {A : Wall Ω a.1} {B : Wall Ω b.1} {C : Wall Ω c.1}

theorem Stationary.chart {Z : Two d → U d} (h : Stationary F A B C (graph Z) 0 r)
    (hd : 2 ≤ d) (hF : SmoothNorm F) (hΩ : Domain Ω) (hsₐ : a ∈ triangles F Ω)
    (ha : Step F Ω a b) (hb : Step F Ω b c) (hc : Step F Ω c a)
    {D : Set (Parameters d)} {φ : Parameters d → State d} (hφ : Chart F Ω D φ)
    {x : Parameters d} (hx : x ∈ D) (he : φ x = a) :
    VanishThrough (defect F Ω φ) x r := by
  obtain ⟨G,hs,hg,ho⟩ := step_smooth_near hF hΩ ha
  have hf := (hφ.2.2 _ hx).1
  have ht : Tendsto φ (𝓝 x) (𝓝 a) := hf.continuousAt.tendsto.mono_right (by rw [he])
  have hu : ContDiffAt ℝ ∞ (G ∘ φ) x :=
    (show ContDiffAt ℝ ∞ G (φ x) by rw [he]; exact hs.self_of_nhds).comp x hf
  have ht' : Tendsto (G ∘ φ) (𝓝 x) (𝓝 b) :=
    hu.continuousAt.tendsto.mono_right (by rw [comp_apply,he,hg])
  let t := fun y => (A.coord (φ y).1,B.coord (G (φ y)).1)
  have h0 : t x = 0 := by simp [t,he,hg,A.zero,B.zero]
  have hs' : ContDiffAt ℝ ∞ t x :=
    (A.proj.contDiffAt.comp x hf.fst).prodMk (B.proj.contDiffAt.comp x hu.fst)
  have hz : shot F A B ∘ t =ᶠ[𝓝 x] φ := by
    filter_upwards [hφ.1.eventually_mem hx,ht.eventually ho,
      (continuousAt_fst.tendsto.comp ht).eventually A.right,
      (continuousAt_fst.tendsto.comp ht').eventually B.right] with y hy hh ha' hb'
    have hstep := (hh (hφ.2.1 hy)).1
    exact shot_flight hstep A B (ha' hstep.1.1) (hb' hstep.2.1.1)
  have hv : VanishThrough (fun y => (billiard F Ω)^[3] (shot F A B y) - shot F A B y) (t x) r :=
    by rw [h0]; exact h.returns hF ha hb hc hd hΩ
  have hsm : ContDiffAt ℝ ∞ (fun y => (billiard F Ω)^[3] (shot F A B y) - shot F A B y) (t x) := by
    rw [h0]
    obtain ⟨hs₀,he₀⟩ := shot_near hF hΩ ha A B
    obtain ⟨g,hs₁,_,he₁⟩ := iterate_billiard_smooth_near hF hΩ hsₐ 3 le_rfl
    have h₁ : ContDiffAt ℝ ∞ g (shot F A B 0) := by rw [shot_at ha]; exact hs₁.self_of_nhds
    apply ((h₁.comp 0 hs₀).sub hs₀).congr_of_eventuallyEq
    rw [← shot_at ha A B] at he₁
    filter_upwards [he₀,hs₀.continuousAt.eventually he₁] with y hy h₀
    exact congrArg (· - shot F A B y) (h₀ hy.1).1
  apply (hv.comp hsm hs').congr
  filter_upwards [hz] with y hy
  exact congrArg (fun w => (billiard F Ω)^[3] w - w) hy

theorem stationary_iff (hd : 2 ≤ d) (hF : SmoothNorm F) (hΩ : Domain Ω)
    (hs : a ∈ triangles F Ω) (ha : Step F Ω a b) (hb : Step F Ω b c) (hc : Step F Ω c a)
    (A : Wall Ω a.1) (B : Wall Ω b.1) (C : Wall Ω c.1) :
    (¬ OrderLE F Ω a r) ↔ ∃ Z, Stationary F A B C (graph Z) 0 r := by
  constructor
  · intro hn
    obtain ⟨Z,hz,hs',hv⟩ := stationary_graph hd hF hΩ hs hn ha hb hc A B C
    exact ⟨Z,graph_base hz,graph_smooth hs',hv⟩
  rintro ⟨Z,h⟩ hn
  obtain ⟨D,φ,hφ,x,hx,he⟩ := hasCharts_of_table hd hF hΩ.1 a ha.1
  obtain ⟨j,_,hj,hj'⟩ := (hn D φ hφ x hx he).2
  exact hj' (h.chart hd hF hΩ hs ha hb hc hφ hx he j hj)

end MinkowskiBilliard.V3.Triangle
