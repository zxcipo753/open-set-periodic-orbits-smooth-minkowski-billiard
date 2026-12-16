module

public import MinkowskiBilliardLean.V3.NineFlight
public import MinkowskiBilliardLean.V3.NineExtension
public import MinkowskiBilliardLean.NonagonGauge

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff
namespace MinkowskiBilliard.Nine.Wide

open Smoothing

def Controlled (F : Gauge 2) : Prop := ∀ z, F z ≤ 1.01 * ‖z‖

theorem gauge_bound {H : Idx → ℝ → ℝ} (hh : ∀ i, StrongProfile (H i))
    (hout : Exterior 0.998 0.15 H) {F : Gauge 2} (hf : (F : V 2 → ℝ) = gaugeFn 0.998 H) :
    Controlled F := by
  intro z
  by_cases hz : z = 0
  · subst z; simp
  rw [hf]
  by_cases h : ∃ j, Cap 0.15 j z
  · obtain ⟨j,hj⟩ := h
    rw [(gaugeFn_cap hout separated hz hj).eq_of_nhds]
    have hm := on_cap (hh j) (hout j) (cap_ratio hz hj)
    have hb : |along j z| ≤ ‖z‖ := proj_bound (vn j) _
    rw [mul_comm (1.01:ℝ)]
    exact (mul_le_mul_of_nonneg_left hm (abs_nonneg _)).trans
      (mul_le_mul_of_nonneg_right hb (by norm_num))
  have he (i : Idx) : adjustment 0.998 H z i = 0 :=
    adjustment_zero hout (lt_of_not_ge fun h' => h ⟨i,h'⟩)
  simp only [gaugeFn,he,Finset.sum_const_zero,add_zero]
  gcongr
  norm_num

theorem realization : ∃ F : Gauge 2, SmoothNorm F ∧ Controlled F ∧ MatchesSquare F := by
  choose H hH hm' hout using extend
  have hext : Exterior 0.998 0.15 H := hout
  obtain ⟨F,hF,hf⟩ := gaugeFn_norm (by norm_num : (0:ℝ) < 0.998) separated hH hext
  refine ⟨F,hF,gauge_bound hH hext hf,?_⟩
  intro a ha j
  rw [vel,mom_slot,comp_apply]
  let s := slot j a
  have hs : s ∈ small := abs_lt.mp (sq_slot ha j)
  have hm := hm' j s hs
  have ht : |tilt j s| < 0.15 := (tilt_box j (bigB (small_sub hs))).trans (by norm_num)
  change momentum F (ray j s) = arc j s
  have hcap : Cap 0.15 j (ray j s) := by
    simpa [Cap,across_ray,along_ray] using ht.le
  have hp : 0 < along j (ray j s) := by rw [along_ray]; norm_num
  have he : (F : V 2 → ℝ) =ᶠ[𝓝 (ray j s)] liftProfile (along j) (across j) (H j) := by
    rw [hf]
    filter_upwards [gaugeFn_cap hext separated (ray_ne j s) hcap,
      (along j).continuous.continuousAt.eventually (lt_mem_nhds hp)] with y hy hy'
    rw [hy,abs_of_pos hy']
    rfl
  apply ContinuousLinearMap.ext
  intro y
  rw [momentum,he.fderiv_eq (𝕜 := ℝ),lift_fderiv (hH j) hp.ne',variation,
    Smoothing.ratio,along_ray,across_ray,div_one,hm.1,hm.2,ray_tilt,map_add,map_smul,smul_eq_mul]
  have hy := congrArg (arc j s) (coordinates j y)
  rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul] at hy
  rw [← hy]
  ring

end MinkowskiBilliard.Nine.Wide
