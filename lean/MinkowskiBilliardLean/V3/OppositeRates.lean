module

public import MinkowskiBilliardLean.V3.OrbitRanks

/-! Transport of opposite contact rates from a collision chart to the free graph chart. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function MeasureTheory
open scoped ContDiff
namespace MinkowskiBilliard.V3.Planar
open Projective

variable {Ω : Set P} {F : Gauge 2} {D : Set Coord} {φ : Coord → State 2} {x : Coord}
    {S : P → State 2} {b : Axis} {f : Arcs} {s : State 2}

theorem FlatChart.inverse (h : FlatChart F Ω s b S) (hg : LocalGraphs F Ω s b f) :
    ∀ᶠ t in 𝓝 s, t ∈ outgoing F Ω → S (readPair (atContact F Ω s) b F t) = t := by
  let T := readPair (atContact F Ω s) b F
  have ho := RegularOrbit.mem_outgoing h.tri
  obtain ⟨W,-,he⟩ := read_inverse h.norm ho hg
  have ht : Tendsto T (𝓝 s) (𝓝 0) :=
    (read_smooth _ _ h.norm ho).continuousAt.tendsto.mono_right
      (by simp [readPair,atContact,param])
  have hs : Tendsto S (𝓝 0) (𝓝 s) := h.smooth.continuousAt.tendsto.mono_right (by rw [h.base])
  filter_upwards [he,ht.eventually h.read,ht.eventually (hs.eventually he)] with t h₁ h₂ h₃ hm
  have hh := h₃ h₂.1
  rw [h₂.2,h₁ hm] at hh
  exact hh.symm

theorem FlatChart.rate_zero (h : FlatChart F Ω s b S) (hg : LocalGraphs F Ω s b f)
    (i : Idx) (v : P) :
    rate (parameters F Ω s b S) i v = 0 ↔
      fderiv ℝ (fun y => atContact F Ω (S y) i) 0 v = 0 := by
  let A := fun y => atContact F Ω (S y) i
  let T := param (atContact F Ω s i) (b i)
  have ha : ContDiffAt ℝ ∞ A 0 := h.smooth_contact i
  have he : parameters F Ω s b S i =ᶠ[𝓝 0] T ∘ A := h.param_near i
  rw [rate,he.fderiv_eq]
  constructor
  · intro hv
    let G := arc (atContact F Ω s i) (b i) (f i)
    have he' : A =ᶠ[𝓝 0] G ∘ (T ∘ A) := (h.local_arc hg i).mono fun _ hh => hh.atPoint.symm
    have hs : ContDiffAt ℝ ∞ G ((T ∘ A) 0) := by
      rw [show (T ∘ A) 0 = 0 by simp [A,T,h.base,param]]
      exact arc_smooth (hg i)
    change fderiv ℝ A 0 v = 0
    rw [he'.fderiv_eq,fderiv_comp _ (hs.differentiableAt (by simp))
      (((param_smooth _ _).contDiffAt.comp 0 ha).differentiableAt (by simp)),
      ContinuousLinearMap.comp_apply,hv,map_zero]
  intro hv
  change fderiv ℝ A 0 v = 0 at hv
  rw [fderiv_comp _ ((param_smooth _ _).differentiable (by simp) _) (ha.differentiableAt (by simp)),
    ContinuousLinearMap.comp_apply,hv,map_zero]

theorem FlatChart.transfer {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : E → State 2} {x : E} (hd : ContDiffAt ℝ ∞ φ x)
    (ho : ∀ᶠ y in 𝓝 x, φ y ∈ outgoing F Ω)
    (hg : LocalGraphs F Ω (φ x) b f) (h : FlatChart F Ω (φ x) b S) :
    ∃ L : E →L[ℝ] P, ∀ i : Idx, ∀ v : E,
      rate (parameters F Ω (φ x) b S) i (L v) = 0 ↔
        fderiv ℝ (fun y => atContact F Ω (φ y) i) x v = 0 := by
  let T := readPair (atContact F Ω (φ x)) b F ∘ φ
  have ht : ContDiffAt ℝ ∞ T x :=
    (read_smooth _ _ h.norm ho.self_of_nhds).comp x hd
  have ht0 : T x = 0 := by simp [T,readPair,atContact,param]
  have he : φ =ᶠ[𝓝 x] S ∘ T := by
    filter_upwards [ho,hd.continuousAt.eventually
      (h.inverse hg)] with y hy he
    exact (he hy).symm
  refine ⟨fderiv ℝ T x,fun i v => ?_⟩
  let A := fun y => atContact F Ω (S y) i
  have ha : ContDiffAt ℝ ∞ A (T x) := by rw [ht0]; exact h.smooth_contact i
  have he' : (fun y => atContact F Ω (φ y) i) =ᶠ[𝓝 x] A ∘ T :=
    he.mono fun _ hh => congrArg (fun t => atContact F Ω t i) hh
  rw [h.rate_zero hg,he'.fderiv_eq,fderiv_comp _ (ha.differentiableAt (by simp))
    (ht.differentiableAt (by simp)),ContinuousLinearMap.comp_apply,ht0]

theorem Projective.Lift.transfer (hl : Lift F Ω D φ x)
    (hg : LocalGraphs F Ω (φ x) b f) (h : FlatChart F Ω (φ x) b S) :
    ∃ L : Coord →L[ℝ] P, ∀ i : Idx, ∀ v : Coord,
      rate (parameters F Ω (φ x) b S) i (L v) = 0 ↔
        fderiv ℝ (fun y => atContact F Ω (φ y) i) x v = 0 :=
  FlatChart.transfer (hl.chart.2.2 _ hl.mem).1
    ((hl.chart.1.eventually_mem hl.mem).mono fun _ hy => hl.chart.2.1 hy) hg h

end MinkowskiBilliard.V3.Planar
