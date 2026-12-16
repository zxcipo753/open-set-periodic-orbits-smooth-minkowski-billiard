module

public import MinkowskiBilliardLean.RepairArcs

/-! Jointly small scalar corrections with zero first jet preserve the reference directions of both central arcs. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff
namespace MinkowskiBilliard

namespace Circular

open Real

variable {m : ℕ} {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {v : E m} {q : P → U m → E m}

open Shear

structure Critical (H : U m → ℝ) : Prop where
  zero : H 0 = 0
  smooth : ∀ᶠ u in 𝓝 0, ContDiffAt ℝ ∞ H u
  deriv : fderiv ℝ H 0 = 0

structure Corrections (H : P → U m → ℝ) : Prop where
  zero : H 0 = 0
  critical : ∀ p, Critical (H p)
  smooth : ∀ᶠ z in 𝓝 0, ContDiffAt ℝ ∞ (uncurry H) z

theorem repair_family {a : Pair} {H : P → U m → ℝ} (i : K m) (b t : Bool)
    (ha : UnitPair a) (hh : Corrections H) :
    Deform (plane i (centerPair a t)) (fun p => repaired i b a t (H p)) := by
  apply chart_deform i (sideBit b t) (ha.center _)
  · have ht : Tendsto (Prod.snd : P × U m → U m) (𝓝 0) (𝓝 0) := continuous_snd.tendsto _
    filter_upwards [hh.smooth,ht.eventually (chart_smooth i (sideBit b t) (centerPair a t))]
      with z hz hs
    exact (hs.comp _ contDiffAt_snd).add (hz.smul contDiffAt_const)
  exact Eventually.of_forall fun u => by simp [repaired,hh.zero]

theorem repair_normal {a : Pair} {H : U m → ℝ} (i : K m) (b t : Bool)
    (ha : UnitPair a) (hh : Critical H) :
    normal (plane i (centerPair a t)) (repaired i b a t H) 0 = plane i (centerPair a t) := by
  let c := centerPair a t
  let q := chart i (sideBit b t) c
  have hq : Deform (plane i c) (fun _ : ℝ => q) :=
    chart_deform i _ (ha.center t)
      ((continuousAt_snd.eventually (chart_smooth _ _ _)).mono fun _ hu =>
        hu.comp _ contDiffAt_snd) EventuallyEq.rfl
  have he : fderiv ℝ (repaired i b a t H) 0 = fderiv ℝ q 0 := by
    have h₁ := ((chart_smooth i (sideBit b t) c).self_of_nhds.differentiableAt (by simp)).hasFDerivAt
    have h₂ := (hh.smooth.self_of_nhds.differentiableAt (by simp)).hasFDerivAt.smul_const (arm i a t)
    exact (h₁.add h₂).fderiv.trans (by rw [hh.deriv]; ext y; simp [q])
  have hd : DifferentiableAt ℝ (repaired i b a t H) 0 :=
    ((chart_smooth i (sideBit b t) c).self_of_nhds.differentiableAt (by simp)).add
      ((hh.smooth.self_of_nhds.differentiableAt (by simp)).smul_const _)
  have hd' : DifferentiableAt ℝ q 0 :=
    (chart_smooth i (sideBit b t) c).self_of_nhds.differentiableAt (by simp)
  have hf : fderiv ℝ (form (repaired i b a t H)) 0 = fderiv ℝ (form q) 0 := by
    ext x : 1
    rw [form_deriv hd,form_deriv hd',he]
  unfold normal polar Caps.system
  rw [hf]
  exact hq.normal_zero

theorem critical_combo {I : Type} [Fintype I] {G : I → U m → ℝ} (hg : ∀ i, Critical (G i)) :
    Corrections (fun (p : I → ℝ) u => ∑ i, p i * G i u) := by
  constructor
  · ext u; simp
  · intro p
    refine ⟨by simp [(hg _).zero],?_,?_⟩
    · filter_upwards [eventually_all.mpr (fun i => (hg i).smooth)] with u hu
      exact ContDiffAt.sum fun i _ => contDiffAt_const.mul (hu i)
    have hd (i : I) : HasFDerivAt (fun u => p i * G i u) (0 : U m →L[ℝ] ℝ) 0 := by
      have he := ((hg i).smooth.self_of_nhds.differentiableAt (by simp)).hasFDerivAt.const_smul (p i)
      rw [(hg i).deriv,smul_zero] at he
      exact he
    simpa only [Finset.sum_const_zero] using (HasFDerivAt.fun_sum (u := Finset.univ)
      (fun i _ => hd i)).fderiv
  have ht : Tendsto (Prod.snd : (I → ℝ) × U m → U m) (𝓝 0) (𝓝 0) := continuous_snd.tendsto _
  filter_upwards [ht.eventually (eventually_all.mpr (fun i => (hg i).smooth))] with z hz
  exact ContDiffAt.sum fun i _ => (show ContDiffAt ℝ ∞ (fun y : (I → ℝ) × U m => y.1 i) z
    by fun_prop).mul ((hz i).comp _ contDiffAt_snd)

end Circular
end MinkowskiBilliard
