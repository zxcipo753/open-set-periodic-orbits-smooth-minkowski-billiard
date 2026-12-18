module

public import MinkowskiBilliardLean.SupportProfile
public import MinkowskiBilliardLean.V4.Odd4n3.OddNormals
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv

/-! A projective normal coordinate on the dual curve and its smooth local inverse. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff
namespace MinkowskiBilliard

namespace V4.Many4n3
open Real Size
variable [sz : Size]

open Smoothing

omit sz in
theorem inverse_germ {f : ℝ → ℝ} (hf : ∀ᶠ t in 𝓝 (0:ℝ), ContDiffAt ℝ ∞ f t)
    (hz : f 0 = 0) (hd : deriv f 0 ≠ 0) :
    ∃ g : ℝ → ℝ, (∀ᶠ t in 𝓝 (0:ℝ), g (f t) = t) ∧
      (∀ᶠ s in 𝓝 (0:ℝ), ContDiffAt ℝ ∞ g s) := by
  have hs := hf.self_of_nhds.hasStrictDerivAt (by simp)
  let g := hs.localInverse f (deriv f 0) 0 hd
  have he : ∀ᶠ t in 𝓝 (0:ℝ), g (f t) = t := hs.eventually_left_inverse hd
  refine ⟨g,he,?_⟩
  rw [← hz,← hs.map_nhds_eq hd,eventually_map]
  have hn := (smooth_deriv hf.self_of_nhds).continuousAt.eventually (isOpen_ne.mem_nhds hd)
  filter_upwards [hf,hn,eventually_eventually_nhds.mpr he] with t ht hne het
  have de := (ht.differentiableAt (by simp)).hasDerivAt.hasFDerivAt_equiv hne
  have hc := ht.to_localInverse de (by simp)
  exact hc.congr_of_eventuallyEq (((ht.hasStrictDerivAt (by simp)).hasStrictFDerivAt_equiv hne).localInverse_unique het)

def tilt (j : Idx) (s : ℝ) := -(M j s (v j) / M j s (Jv j))

@[simp] theorem tilt_zero (j : Idx) : tilt j 0 = 0 := by simp [tilt,M_v_zero]

theorem ray_tilt (j : Idx) (s : ℝ) : ray j s = v j + tilt j s • Jv j := by
  simp [ray,tilt,sub_eq_add_neg]

theorem M_near (j : Idx) : ∀ᶠ s in 𝓝 (0:ℝ), M j s (Jv j) ≠ 0 :=
  ((M_smooth j).continuous.clm_apply continuous_const).continuousAt.eventually
    (isOpen_ne.mem_nhds (M_Jv_ne j))

theorem tilt_smooth (j : Idx) : ∀ᶠ s in 𝓝 (0:ℝ), ContDiffAt ℝ ∞ (tilt j) s := by
  filter_upwards [M_near j] with s hs
  have hm := (M_smooth j).contDiffAt (x := s)
  exact ((hm.clm_apply contDiffAt_const).div (hm.clm_apply contDiffAt_const) hs).neg

theorem tilt_pos (j : Idx) : 0 < deriv (tilt j) 0 * M j 0 (Jv j) := by
  have hm (y : V 2) := ((M_smooth j).clm_apply (contDiff_const (c := y))).differentiable
    (by simp) 0 |>.hasDerivAt
  have hd := ((hm (v j)).fun_div (hm (Jv j)) (M_Jv_ne j)).neg
  rw [show deriv (tilt j) 0 = _ from hd.deriv,M_v_zero,zero_mul,sub_zero]
  have he := M_Jv_ne j
  convert neg_pos.mpr (curvature_neg j) using 1
  field_simp

theorem tilt_regular (j : Idx) : deriv (tilt j) 0 ≠ 0 :=
  left_ne_zero_of_mul (tilt_pos j).ne'

theorem tilt_limit (j : Idx) : Tendsto (tilt j) (𝓝 0) (𝓝 0) := by
  simpa only [tilt_zero] using (tilt_smooth j).self_of_nhds.continuousAt.tendsto

end V4.Many4n3
end MinkowskiBilliard
