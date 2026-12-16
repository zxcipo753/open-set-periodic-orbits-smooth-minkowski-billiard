module

public import MinkowskiBilliardLean.V3.OpenSheets

/-! Analyticity on open families, fourth-jet determination and simultaneous genericity. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff
namespace MinkowskiBilliard.V3
namespace Planar

variable {F : Gauge 2} {Ω : Set P} {s : State 2} {b : Axis} {f : Arcs} {S : P → State 2}
    {U : Set (State 2)}

namespace OpenSheet
variable (h : OpenSheet F Ω s b f S)
include h

theorem moving (v : P) :
    ∀ᶠ t in 𝓝 (0 : ℝ), ∃ a : Sheet b, Sheet.Moving (atContact F Ω s) f
      (fun i t => parameters F Ω s b S i (t • v)) v t a := by
  let u := parameters F Ω s b S
  have ht : Tendsto (fun t : ℝ => t • v) (𝓝 0) (𝓝 0) :=
    (continuous_id.smul continuous_const |>.tendsto 0).mono_right (by simp)
  have hall : ∀ᶠ x in 𝓝 0, ∀ i, arc (atContact F Ω s i) (b i) (f i) (u i x) =
      atContact F Ω (S x) i ∧ ContDiffAt ℝ ∞ (f i) (u i x) := by
    apply eventually_all.mpr
    intro i
    filter_upwards [h.param_near i,h.local_arc h.graphs i] with x hx ha
    unfold u
    rw [hx]
    exact ⟨ha.atPoint,ha.smooth⟩
  filter_upwards [ht.eventually h.nearby,ht.eventually hall] with t hn ha
  let x := t • v
  let a : Sheet b := ⟨atContact F Ω (S x),fun i => recenter (f i) (u i x),
    parameters F Ω (S x) b (translated S x),fun i => (hn.1.graphs i).2.1,
    hn.1.sheet hn.1.graphs hn.1.sep⟩
  refine ⟨a,fun i => (ha i).1.symm,fun _ => rfl,fun i => (ha i).2,fun i => ?_⟩
  change HasDerivAt (fun t : ℝ => u i (t • v))
    (rate (parameters F Ω (S x) b (translated S x)) i v) t
  rw [shifted_rate _ _ s _ _ _ i (hn.2 i)]
  exact (hn.2 i).hasFDerivAt.comp_hasDerivAt (f := fun t : ℝ => t • v) t
    (by simpa using (hasDerivAt_id' t).smul_const v)

theorem analytic : AnalyticPoint F Ω s := by
  refine ⟨b,f,h.graphs,fun i => ?_⟩
  have hn : i ≠ (i.1,!i.2) := by intro e; simpa using congrArg Prod.snd e
  obtain ⟨v,-,hv⟩ := h.sep hn
  let u := parameters F Ω s b S
  have hu := h.regular h.graphs
  apply Sheet.analytic_graph (h.moving v) i
  · simpa using hu.base i
  have hd : DifferentiableAt ℝ (u i) ((0 : ℝ) • v) := by
    rw [zero_smul]
    exact (hu.smooth i).differentiableAt (by simp)
  have he := hd.hasFDerivAt.comp_hasDerivAt (f := fun t : ℝ => t • v) 0
    (show HasDerivAt (fun t : ℝ => t • v) v 0 by
      simpa using (hasDerivAt_id' (0:ℝ)).smul_const v)
  change deriv (u i ∘ fun t : ℝ => t • v) 0 ≠ 0
  rw [he.deriv,zero_smul]
  exact hv

theorem interior_independent (hu : Family F Ω 3 U) :
    s ∈ interior {t | t ∈ U → Independent F Ω t} := by
  have ht : Tendsto (readPair (atContact F Ω s) b F) (𝓝 s) (𝓝 0) :=
    (read_smooth _ _ h.norm (RegularOrbit.mem_outgoing h.tri)).continuousAt.tendsto.mono_right
      (by simp [readPair,atContact,param])
  apply mem_interior_iff_mem_nhds.mpr
  show ∀ᶠ t in 𝓝 s, t ∈ U → Independent F Ω t
  filter_upwards [h.inverse h.graphs,ht.eventually h.nearby] with t he hh hm
  have hi := hh.1.independent
  rw [he (RegularOrbit.mem_outgoing (hu.2.2 t hm))] at hi
  exact hi (family_flat_return hu hm)

end OpenSheet

theorem open_sheet (hF : SmoothNorm F) (hΩ : Domain Ω) (hu : Family F Ω 3 U)
    (hs : s ∈ U) (hi : Independent F Ω s) : ∃ b f S, OpenSheet F Ω s b f S := by
  obtain ⟨b,f,hg⟩ := localGraphs_of_triangle hF hΩ (hu.2.2 s hs)
  obtain ⟨S,h,hsep⟩ := hi b f hg
  refine ⟨b,f,S,h,hg,hsep,?_⟩
  obtain ⟨W,hw,he⟩ := hu.2.1
  have hm : S 0 ∈ W := by rw [h.base]; rw [he] at hs; exact hs.1
  filter_upwards [h.read,h.smooth.continuousAt.eventually (hw.eventually_mem hm)] with x hx hx'
  exact hu.2.2 _ (he.symm ▸ (show S x ∈ W ∩ outgoing F Ω from ⟨hx',hx.1⟩))

theorem germ_rigidity : GermRigidity := by
  refine ⟨stationaryGraphs,determines_stationaryGraphs,fun F hF Ω hΩ hp =>
    ⟨bad_point_null hF hΩ hp,fun U hu => ?_⟩⟩
  refine ⟨interior {t | t ∈ U → Independent F Ω t},isOpen_interior,?_,?_⟩
  · apply (dependent_null hF hΩ hp).mono
    rintro s ⟨hs,hn⟩
    refine ⟨hu.2.2 s hs,fun hi => ?_⟩
    obtain ⟨b,f,S,h⟩ := open_sheet hF hΩ hu hs hi
    exact hn (h.interior_independent hu)
  rintro s ⟨hs,hh⟩
  have hi := (show s ∈ U → Independent F Ω s from interior_subset hh) hs
  obtain ⟨b,f,S,h⟩ := open_sheet hF hΩ hu hs hi
  exact ⟨good_of_independent hF hΩ (hu.2.2 s hs) hi,h.analytic⟩

theorem no_arc : NoArc := germ_rigidity.noArc

end Planar

theorem theorem_5 : Theorem5 :=
  ⟨Planar.germ_rigidity,Planar.no_arc,Planar.generic_norms,Planar.finite_obstruction,
    Planar.generic_tables⟩

end MinkowskiBilliard.V3
