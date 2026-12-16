module

public import MinkowskiBilliardLean.SingleCap

/-! Preparation of a single deforming patch for simultaneous realization, at its actual normal direction. -/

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

open Caps

structure Immersed (w n : U m → E m) : Prop where
  smooth : ∀ᶠ u in 𝓝 0, ContDiffAt ℝ ∞ (form w) u
  rank : ∀ a, fderiv ℝ (form w) 0 a = 0 → a = 0
  near : ∀ᶠ u in 𝓝 0, ContDiffAt ℝ ∞ n u ∧ ∀ y, (∀ a, fderiv ℝ (form w) u a y = 0) ↔
    ∃ t : ℝ, y = t • n u

def Ready (r : ℝ) (k : ℕ) (ε : ℝ) (v : E m) (w : U m → E m) : Prop :=
  let n := normal v w
  Immersed w n ∧ Cone r v (n 0) ∧ 0 < height v (n 0) ∧
    ∃ H, Cap r k ε v H ∧ ∀ F : Gauge (m+1),
      (F : E m → ℝ) =ᶠ[𝓝 (n 0)] lift v H → momentum F ∘ n =ᶠ[𝓝 0] form w

theorem Deform.immersed (h : Deform v q) :
    ∀ᶠ p in 𝓝 0, Immersed (q p) (normal v (q p)) := by
  filter_upwards [slices (p := (0:P)) (x := (0:U m)) h.near] with p hp
  refine ⟨?_,polar_rank hp.self_of_nhds.2.1,?_⟩
  · filter_upwards [hp] with u hu
    exact (innerSL ℝ (E := E m)).contDiff.contDiffAt.comp u (slice_diff hu.1)
  filter_upwards [hp] with u hu
  exact ⟨slice_diff (h := fun p => normal v (q p)) hu.2.2,normal_unique hu.2.1⟩

theorem center_cone {r : ℝ} (hr : 0 < r) (hv : ‖v‖ = 1) :
    ∀ᶠ x in 𝓝 v, Cone r v x ∧ 0 < height v x := by
  have hp : 0 < height v v := (unit_height hv).symm ▸ one_pos
  have he : ‖base v v‖ < r * |height v v| := by simpa only [base_w hv,norm_zero,unit_height hv,abs_one,mul_one] using hr
  have ht := (base v).continuous.norm.continuousAt.eventually_lt
    (continuous_const.mul (height v).continuous.abs).continuousAt he
  exact (ht.and ((height v).continuous.continuousAt.eventually (lt_mem_nhds hp))).mono
    fun _ h => ⟨h.1.le,h.2⟩

theorem Deform.ready [FiniteDimensional ℝ P] (h : Deform v q) {r ε : ℝ} (hr : 0 < r)
    (k : ℕ) (hε : 0 < ε) : ∀ᶠ p in 𝓝 0, Ready r k ε v (q p) := by
  obtain ⟨A,ha⟩ := h.coordinates
  obtain ⟨G,hc,hg⟩ := local_caps v hr (h.profile_smooth ha) (h.profile_round ha) k hε
  have hs : Tendsto (side v) (𝓝 v) (𝓝 0) := by
    have hl := (unit_height h.unit).trans_ne one_ne_zero
    simpa only [side_center h.unit] using
      (show ContinuousAt (side v) v from (coord_smooth _ hl).continuousAt).tendsto
  filter_upwards [hg,h.immersed,h.retain ha,h.center_limit.eventually (center_cone hr h.unit),
    h.center_limit.eventually (eventually_eventually_nhds.mpr (hs.eventually hc))]
    with p hp hi ht hu he
  refine ⟨hi,hu.1,hu.2,G p,hp,?_⟩
  intro F hF
  apply ht F
  refine hF.trans ?_
  filter_upwards [he] with x hx
  rw [lift,lift,hx]

end Circular
end MinkowskiBilliard
