module

public import MinkowskiBilliardLean.V4.Odd4n3.OddGauge
public import MinkowskiBilliardLean.V4.Odd4n3.OddTable

/-! Existence of the planar convex family at every required order. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff
namespace MinkowskiBilliard

namespace V4.Many4n3
open Real Size
variable [sz : Size]

open Smoothing

theorem gauge_dual {r c : ℝ} {H : Idx → ℝ → ℝ} (hr : 0 < r) (hs : Separated r)
    (hc : 0 < c) (hH : ∀ j, StrongProfile (H j) ∧ Matches j (H j) ∧
      ∀ t, r ≤ |t| → H j t = c * circ t) :
    ∃ F : Gauge 2, SmoothNorm F ∧ (F : V 2 → ℝ) = gaugeFn c H ∧ DualExtension F := by
  have hout : Exterior c r H := fun j => (hH j).2.2
  obtain ⟨F,hF,hf⟩ := gaugeFn_norm hc hs (fun i => (hH i).1) hout
  refine ⟨F,hF,hf,fun j => ?_⟩
  filter_upwards [(hH j).2.1,(tilt_limit j).eventually
    (Metric.ball_mem_nhds (0:ℝ) hr)] with s hm ht
  rw [dist_zero_right,Real.norm_eq_abs] at ht
  have hcap : Cap r j (ray j s) := by
    simpa [Cap,across_ray,along_ray] using ht.le
  have hp : 0 < along j (ray j s) := by rw [along_ray]; norm_num
  have he : (F : V 2 → ℝ) =ᶠ[𝓝 (ray j s)] liftProfile (along j) (across j) (H j) := by
    rw [hf]
    filter_upwards [gaugeFn_cap hout hs (ray_ne j s) hcap,
      (along j).continuous.continuousAt.eventually (lt_mem_nhds hp)] with y hy hy'
    rw [hy,abs_of_pos hy']
    rfl
  apply ContinuousLinearMap.ext
  intro y
  rw [momentum,he.fderiv_eq (𝕜 := ℝ),lift_fderiv (hH j).1 hp.ne',variation,
    Smoothing.ratio,along_ray,across_ray,div_one,hm.1,hm.2,ray_tilt,map_add,map_smul,smul_eq_mul]
  have hy := congrArg (arc j s) (coordinates j y)
  rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul] at hy
  rw [← hy]
  ring

theorem dual_extension : ∃ F : Gauge 2, SmoothNorm F ∧ DualExtension F := by
  obtain ⟨r,hr,hs⟩ := caps_exist
  obtain ⟨c,hc,H,hH⟩ := profiles hr
  obtain ⟨F,hF,-,he⟩ := gauge_dual hr hs hc hH
  exact ⟨F,hF,he⟩

end V4.Many4n3

theorem V4.convex_odd_period_4n3 (n : ℕ) (hn : 2 ≤ n) :
    ∃ F : Gauge 2, SmoothNorm F ∧ ∃ Ω, Table Ω ∧ Convex ℝ Ω ∧ OpenFamily F Ω (4*n+3) := by
  let _ : V4.Many4n3.Size := ⟨n,hn⟩
  obtain ⟨F,hF,he⟩ := V4.Many4n3.dual_extension
  exact ⟨F,hF,V4.Many4n3.convex_family_of_dual hF he⟩

end MinkowskiBilliard
