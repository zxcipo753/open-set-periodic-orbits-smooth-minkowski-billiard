module

public import MinkowskiBilliardLean.V3.DualChart

/-! Transfer of the triangular return under position-momentum duality. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff
namespace MinkowskiBilliard.V3.Polar

variable {d : ℕ} {Ω : Set (V d)} {F G H : Gauge d}
  {A : V d ≃L[ℝ] V d} {o : V d} {a b c : State d}

theorem three_steps (hs : a ∈ triangles F Ω) :
    Step F Ω a (billiard F Ω a) ∧ Step F Ω (billiard F Ω a) ((billiard F Ω)^[2] a) ∧
    Step F Ω ((billiard F Ω)^[2] a) a := by
  have h : Step F Ω ((billiard F Ω)^[2] a) ((billiard F Ω)^[3] a) :=
    regular_step hs (by decide)
  rw [show (billiard F Ω)^[3] a = a from hs.2.1] at h
  exact ⟨regular_step hs (show 0 < 3 by decide),regular_step hs (show 1 < 3 by decide),h⟩

namespace Pair
variable (p : Pair Ω o A F G H)
include p

theorem triangle (ha : Step F Ω a b) (hb : Step F Ω b c) (hc : Step F Ω c a) :
    exchange A F G a b ∈ triangles G (ball H) := by
  let S : ℕ → State d := fun i =>
    if i = 1 then exchange A F G b c else if i = 2 then exchange A F G c a
      else exchange A F G a b
  have hp : Polygon G (ball H) 3 S := by
    refine ⟨by decide,rfl,?_,?_⟩
    · intro i hi hi'
      interval_cases i
      · exact (p.distinct ha).symm
      · exact p.distinct hc
    intro i hi
    interval_cases i
    · exact p.step ha hb
    · exact p.step hb hc
    · exact p.step hc ha
  exact hp.regular p.dual p.table.1.2.2.1

theorem return_eq {u w : State d} (ha : Step F Ω a b) (hb : Step F Ω b c)
    (hc : Step F Ω c u) (hu : Step F Ω u w) :
    (billiard G (ball H))^[3] (exchange A F G a b) = exchange A F G u w := by
  have ho := p.table.1.2.2.1
  exact (congrArg ((billiard G (ball H))^[2]) ((p.step ha hb).map_eq p.dual ho)).trans
    ((congrArg (billiard G (ball H)) ((p.step hb hc).map_eq p.dual ho)).trans
      ((p.step hc hu).map_eq p.dual ho))

theorem local_return (ha : Step F Ω a b) (hb : Step F Ω b c) (hc : Step F Ω c a) :
    ∃ B : State d → State d, (∀ᶠ y in 𝓝 a, ContDiffAt ℝ ∞ B y) ∧ B a = b ∧
      ∀ᶠ y in 𝓝 a, y ∈ outgoing F Ω →
        Step F Ω y (B y) ∧ (billiard G (ball H))^[3] (exchange A F G y (B y)) =
          exchange A F G ((billiard F Ω)^[3] y) (B ((billiard F Ω)^[3] y)) := by
  obtain ⟨B,hs,he,h⟩ := step_smooth_near p.orig p.domain ha
  obtain ⟨C,ht,hf,k⟩ := step_smooth_near p.orig p.domain hb
  obtain ⟨D,hr,hg,l⟩ := step_smooth_near p.orig p.domain hc
  have hB : Tendsto B (𝓝 a) (𝓝 b) := hs.self_of_nhds.continuousAt.tendsto.mono_right (by rw [he])
  have hC : Tendsto C (𝓝 b) (𝓝 c) := ht.self_of_nhds.continuousAt.tendsto.mono_right (by rw [hf])
  have hD : Tendsto D (𝓝 c) (𝓝 a) := hr.self_of_nhds.continuousAt.tendsto.mono_right (by rw [hg])
  refine ⟨B,hs,he,?_⟩
  filter_upwards [h,hB.eventually k,hB.eventually (hC.eventually l),
    hB.eventually (hC.eventually (hD.eventually h))] with y h1 h2 h3 h4 hy
  obtain ⟨s1,e1⟩ := h1 hy
  obtain ⟨s2,e2⟩ := h2 s1.out
  obtain ⟨s3,e3⟩ := h3 s2.out
  refine ⟨s1,?_⟩
  rw [show (billiard F Ω)^[3] y = billiard F Ω (billiard F Ω (billiard F Ω y)) from rfl,
    e1,e2,e3]
  exact p.return_eq s1 s2 s3 (h4 s3.out).1


theorem transport (hs : a ∈ triangles F Ω) :
    ∃ D D' φ ψ x, Chart F Ω D φ ∧ x ∈ D ∧ φ x = a ∧
      Chart G (ball H) D' ψ ∧ x ∈ D' ∧ ψ x ∈ triangles G (ball H) ∧
        ∃ T : State d → State d, ContDiffAt ℝ ∞ T a ∧ ψ =ᶠ[𝓝 x] T ∘ φ ∧
          ∀ᶠ y in 𝓝 x, (billiard G (ball H))^[3] (ψ y) = T ((billiard F Ω)^[3] (φ y)) := by
  obtain ⟨ha,hb,hc⟩ := three_steps hs
  obtain ⟨B,hsm,he,hr⟩ := p.local_return ha hb hc
  obtain ⟨D,φ,hchart,x,hx,eq⟩ := hasCharts_of_table p.dim p.orig p.domain.1 a ha.1
  let T := fun y => exchange A F G y (B y)
  let ψ := T ∘ φ
  have ht : ContDiffAt ℝ ∞ T a :=
    exchange_smooth A p.orig p.dual (he.symm ▸ ha) hsm.self_of_nhds
  have hxφ : Tendsto φ (𝓝 x) (𝓝 a) :=
    (hchart.2.2 x hx).1.continuousAt.tendsto.mono_right (by rw [eq])
  have hn : ∀ᶠ y in 𝓝 x, y ∈ D ∧ ContDiffAt ℝ ∞ B (φ y) ∧
      Step F Ω (φ y) (B (φ y)) ∧
      (billiard G (ball H))^[3] (ψ y) = T ((billiard F Ω)^[3] (φ y)) := by
    filter_upwards [hchart.1.mem_nhds hx,hxφ.eventually hsm,hxφ.eventually hr] with y hy h1 h2
    exact ⟨hy,h1,h2 (hchart.2.1 hy)⟩
  obtain ⟨D',hd,hop,hx'⟩ := mem_nhds_iff.mp hn
  refine ⟨D,D',φ,ψ,x,hchart,hx,eq,⟨hop,fun y hy => p.out (hd hy).2.2.1,?_⟩,hx',?_,
    T,ht,EventuallyEq.rfl,hn.mono fun _ h => h.2.2.2⟩
  · intro y hy
    obtain ⟨hyD,hsB,hstep,-⟩ := hd hy
    have hφ := (hchart.2.2 y hyD).1
    have hψ : ContDiffAt ℝ ∞ ψ y :=
      (exchange_smooth A p.orig p.dual hstep hsB).comp y hφ
    refine ⟨hψ,p.chart_rank hchart hyD (hψ.differentiableAt (by simp))
      ((hsB.comp y hφ).differentiableAt (by simp)) ?_⟩
    filter_upwards [hop.mem_nhds hy] with z hz
    exact ⟨(hd hz).2.2.1,rfl⟩
  · simp only [ψ,T,comp_apply,eq,he]
    exact p.triangle ha hb hc

end Pair
end MinkowskiBilliard.V3.Polar

namespace MinkowskiBilliard.V3
open Polar

theorem dualUniform_of_uniform {d : ℕ} (hd : 2 ≤ d) {ε : ℝ} (hu : Uniform d ε) :
    DualUniform d ε := by
  apply dualUniform_of_transport hd hu
  intro Ω hΩ hp o ho A F hF s hs
  obtain ⟨G,eg,hG⟩ := smooth_support hΩ hp ho A
  obtain ⟨H,eh,hH⟩ := dual_norm hd hF A
  have p : Pair Ω o A F G H := ⟨hd,hΩ,hF,hG,hH,eg,eh⟩
  exact ⟨G,eg,hG,ball H,p.table,p.transport hs⟩

theorem corollary_1_of_theorem_3 (h : Theorem3) : Corollary1 := by
  intro d hd
  obtain ⟨ε,he,hu⟩ := (h d hd).1
  exact ⟨ε,he,hu,dualUniform_of_uniform hd hu⟩

end MinkowskiBilliard.V3
