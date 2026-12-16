module

public import MinkowskiBilliardLean.NonagonGauge
public import MinkowskiBilliardLean.NonagonTable

/-! Theorem 1a. The same reversible norm realizes all nine prescribed momenta. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff
namespace MinkowskiBilliard

namespace Nine
open Real

open Smoothing

theorem dual_extension : ∃ F : Gauge 2, SmoothNorm F ∧ DualExtension F := by
  obtain ⟨r,hr,hs⟩ := caps_exist
  obtain ⟨c,hc,H,hH⟩ := profiles hr
  have hout : Exterior c r H := fun j => (hH j).2.2
  obtain ⟨F,hF,hf⟩ := gaugeFn_norm hc hs (fun i => (hH i).1) hout
  refine ⟨F,hF,fun j => ?_⟩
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

end Nine

/-- A smooth convex planar table with an open set of regular nonagons
of least period nine, perimeter nine and exactly two curved impact patches. -/
theorem theorem_1a : Thm1a := by
  obtain ⟨F,hF,he⟩ := Nine.dual_extension
  exact Nine.oneA_of_dual hF he

end MinkowskiBilliard
