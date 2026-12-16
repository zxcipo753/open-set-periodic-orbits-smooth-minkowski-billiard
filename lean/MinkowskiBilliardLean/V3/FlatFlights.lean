module

public import MinkowskiBilliardLean.V3.ContactLaws

/-! At a flat return, the last flight closes to every order in the free chart. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff
namespace MinkowskiBilliard.V3.Planar

variable {F : Gauge 2} {Ω : Set P} {s : State 2} {b : Axis} {f : Arcs} {S : P → State 2}

structure FlatChart (F : Gauge 2) (Ω : Set P) (s : State 2) (b : Axis) (S : P → State 2) : Prop where
  norm : SmoothNorm F
  domain : Domain Ω
  tri : s ∈ triangles F Ω
  base : S 0 = s
  smooth : ContDiffAt ℝ ∞ S 0
  read : ∀ᶠ y in 𝓝 0, S y ∈ outgoing F Ω ∧ readPair (atContact F Ω s) b F (S y) = y
  flat : ∀ n, VanishThrough (fun y => (billiard F Ω)^[3] (S y) - S y) 0 n

namespace FlatChart

variable (h : FlatChart F Ω s b S)
include h

theorem path (j : ℕ) (hj : j ≤ 3) :
    ContDiffAt ℝ ∞ ((billiard F Ω)^[j] ∘ S) 0 ∧
      ∀ᶠ y in 𝓝 0, (billiard F Ω)^[j] (S y) ∈ outgoing F Ω := by
  obtain ⟨B,hs,-,he⟩ := iterate_billiard_smooth_near h.norm h.domain h.tri j hj
  have ht : Tendsto S (𝓝 0) (𝓝 s) := h.smooth.continuousAt.tendsto.mono_right (by rw [h.base])
  have hh := (ht.eventually he).and h.read
  exact ⟨((show ContDiffAt ℝ ∞ B (S 0) by rw [h.base]; exact hs.self_of_nhds).comp _ h.smooth
    ).congr_of_eventuallyEq (hh.mono fun _ hy => (hy.1 hy.2.1).1),
    hh.mono fun _ hy => (hy.1 hy.2.1).2⟩

theorem smooth_cycle (j : Fin 3) :
    ContDiffAt ℝ ∞ (fun y => cycle F Ω (S y) j) 0 := (h.path j.val j.isLt.le).1

theorem smooth_contact (i : Idx) :
    ContDiffAt ℝ ∞ (fun y => atContact F Ω (S y) i) 0 := by
  have hs := (h.path i.1.val i.1.isLt.le).2.self_of_nhds
  exact (phasePoint_smooth h.norm hs i.2).comp 0 (h.smooth_cycle i.1)

theorem local_arc (hg : LocalGraphs F Ω s b f) (i : Idx) :
    ∀ᶠ y in 𝓝 0, LocalArc (oval F Ω i.2) (atContact F Ω s i) (b i) (f i)
      (atContact F Ω (S y) i) := by
  have ht : Tendsto (fun y => atContact F Ω (S y) i) (𝓝 0) (𝓝 (atContact F Ω s i)) :=
    (h.smooth_contact i).continuousAt.tendsto.mono_right (by rw [h.base])
  filter_upwards [ht.eventually (hg i).localArc,(h.path _ i.1.isLt.le).2] with y hy ho
  exact hy (phasePoint_mem h.norm ho _)

theorem flight (j : Fin 3) : ∀ᶠ y in 𝓝 0,
    Step F Ω (cycle F Ω (S y) j) ((billiard F Ω)^[j.val+1] (S y)) := by
  obtain ⟨B,-,-,he⟩ := step_smooth_near h.norm h.domain (cycle_step h.tri j)
  have ht : Tendsto (fun y => cycle F Ω (S y) j) (𝓝 0) (𝓝 (cycle F Ω s j)) :=
    (h.smooth_cycle j).continuousAt.tendsto.mono_right (by rw [h.base])
  filter_upwards [ht.eventually he,(h.path _ j.isLt.le).2] with y hy ho
  rw [iterate_succ_apply']
  exact (hy ho).2.symm ▸ (hy ho).1

theorem wraps (j : Fin 3) (n : ℕ) : VanishThrough
    (fun y => (billiard F Ω)^[j.val+1] (S y) - cycle F Ω (S y) (j+1)) 0 n := by
  fin_cases j
  · change VanishThrough (fun y => billiard F Ω (S y) - billiard F Ω (S y)) 0 n
    simp [VanishThrough]
  · change VanishThrough (fun y => (billiard F Ω)^[2] (S y) - (billiard F Ω)^[2] (S y)) 0 n
    simp [VanishThrough]
  exact h.flat n

theorem flat_law (hg : LocalGraphs F Ω s b f) (i : Idx) (n : ℕ) :
    VanishThrough (fun y => law F (atContact F Ω s) b f i
      (cycle F Ω (S y) (stepIndex i)) (cycle F Ω (S y) (stepIndex i + 1))) 0 n := by
  let j := stepIndex i
  let A := fun y => cycle F Ω (S y) j
  let B := fun y => cycle F Ω (S y) (j+1)
  let T := (billiard F Ω)^[j.val+1] ∘ S
  have ha : ContDiffAt ℝ ∞ A 0 := h.smooth_cycle j
  have hb : ContDiffAt ℝ ∞ B 0 := h.smooth_cycle _
  have ht : ContDiffAt ℝ ∞ T 0 := (h.path _ j.isLt).1
  have hv : VanishThrough (fun y => (A y,T y) - (A y,B y)) 0 n := by
    apply ((h.wraps j n).clm_comp (ContinuousLinearMap.inr ℝ (State 2) (State 2)) (ht.sub hb)).congr
    exact Eventually.of_forall fun y => Prod.ext (sub_self _).symm rfl
  have hbase : start F (A 0) (B 0) i.2 = atContact F Ω s i := by
    dsimp only [A,B]
    rw [h.base]
    exact start_cycle F Ω s i
  have hs := law_smooth (b := b) h.norm (show A 0 ∈ outgoing F Ω from
    (h.path _ j.isLt.le).2.self_of_nhds) (show B 0 ∈ outgoing F Ω from
    (h.path _ (j+1).isLt.le).2.self_of_nhds) i hbase (f := f) (hg i).2.2.1.self_of_nhds
  have hz := VanishThrough.postcomp (ha.prodMk ht) (ha.prodMk hb) hs hv
  have h0 : start F (A 0) (T 0) i.2 = atContact F Ω s i := by
    have he : T 0 = B 0 := sub_eq_zero.mp (h.wraps j n).zero_apply
    rwa [he]
  have hc : ContDiffAt ℝ ∞ (fun y => start F (A y) (T y) i.2) 0 := by
    unfold start
    split
    · exact (phasePoint_smooth h.norm (h.flight j).self_of_nhds.1 _).comp 0 ha
    exact (phasePoint_smooth h.norm (h.flight j).self_of_nhds.out _).comp 0 ht
  have hl := hc.continuousAt.tendsto.mono_right (show 𝓝 _ ≤ 𝓝 (atContact F Ω s i) by rw [h0])
  apply hz.neg.congr
  filter_upwards [hl.eventually (hg i).localArc,h.flight j] with y hy hstep
  have hm : start F (A y) (T y) i.2 ∈ oval F Ω i.2 := by
    unfold start
    split
    · exact phasePoint_mem h.norm hstep.1 _
    exact phasePoint_mem h.norm hstep.out _
  have he := law_zero (b := b) (f := f) (X := atContact F Ω s) h.norm hstep i (hy hm)
  exact (show -(law F (atContact F Ω s) b f i (A y) (T y) -
    law F (atContact F Ω s) b f i (A y) (B y)) = _ by
      rw [show law F (atContact F Ω s) b f i (A y) (T y) = 0 from he,zero_sub,neg_neg])

end FlatChart
end MinkowskiBilliard.V3.Planar
