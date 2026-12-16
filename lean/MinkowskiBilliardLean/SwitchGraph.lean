module

public import MinkowskiBilliardLean.ConvexGluing
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Calculus.Deriv.Pow

/-! A globally convex graph with a prescribed square-root slope near zero. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff
namespace MinkowskiBilliard

namespace Smoothing
open Real

def clipped (δ t : ℝ) := δ * clip (t/δ)
def rise (δ t : ℝ) := √(1 + clipped δ t) - 1
def graph (δ : ℝ) := primitive (rise δ)

variable {δ : ℝ}
theorem clipped_bound (hδ : 0 < δ) (t : ℝ) : |clipped δ t| ≤ 2*δ := by
  rw [clipped,abs_mul,abs_of_pos hδ,mul_comm]
  exact mul_le_mul_of_nonneg_right (clip_bound _) hδ.le

theorem clipped_pos (hδ : δ ∈ Ioo (0:ℝ) (1/2)) (t : ℝ) : 0 < 1 + clipped δ t := by
  linarith [(abs_le.mp (clipped_bound hδ.1 t)).1,hδ.2]

theorem rise_smooth (hδ : δ ∈ Ioo (0:ℝ) (1/2)) : ContDiff ℝ ∞ (rise δ) := by
  have h : ContDiff ℝ ∞ (clipped δ) :=
    contDiff_const.mul (clip_smooth.comp (contDiff_id.div_const δ))
  exact ((contDiff_const.add h).sqrt (fun t => (clipped_pos hδ t).ne')).sub contDiff_const

theorem rise_mono (hδ : 0 < δ) : Monotone (rise δ) := by
  intro s t h
  unfold rise clipped
  have hclip := clip_mono (div_le_div_of_nonneg_right h hδ.le)
  gcongr

theorem rise_local (hδ : 0 < δ) : ∀ᶠ t in 𝓝 (0:ℝ), rise δ t = √(1+t) - 1 := by
  filter_upwards [Metric.ball_mem_nhds (0:ℝ) hδ] with t ht
  rw [Metric.mem_ball,dist_zero_right,Real.norm_eq_abs] at ht
  have h : |t/δ| ≤ 1 := by rw [abs_div,abs_of_pos hδ]; exact (div_le_one hδ).mpr ht.le
  rw [rise,clipped,clip_id h,mul_div_cancel₀ _ hδ.ne']

theorem rise_bound (hδ : δ ∈ Ioo (0:ℝ) (1/2)) (t : ℝ) : |rise δ t| ≤ 2*δ := by
  have he : rise δ t * (√(1+clipped δ t)+1) = clipped δ t := by
    rw [rise,sub_mul,one_mul,mul_add,← sq,sq_sqrt (clipped_pos hδ t).le]
    ring
  have hu := clipped_bound hδ.1 t
  rw [← he,abs_mul,abs_of_pos (by positivity : 0 < √(1+clipped δ t)+1)] at hu
  exact le_trans (le_mul_of_one_le_right (abs_nonneg _) (by linarith [sqrt_nonneg (1+clipped δ t)] :
    1 ≤ √(1+clipped δ t)+1)) hu

theorem graph_deriv (hδ : δ ∈ Ioo (0:ℝ) (1/2)) (t : ℝ) :
    HasDerivAt (graph δ) (rise δ t) t := primitive_deriv (rise_smooth hδ).continuous t

theorem graph_smooth (hδ : δ ∈ Ioo (0:ℝ) (1/2)) : ContDiff ℝ ∞ (graph δ) :=
  smooth_primitive (rise_smooth hδ)

theorem graph_convex (hδ : δ ∈ Ioo (0:ℝ) (1/2)) : ConvexOn ℝ univ (graph δ) :=
  convex_primitive (rise_smooth hδ).continuous (rise_mono hδ.1)

@[simp] theorem graph_zero (δ : ℝ) : graph δ 0 = 0 := by simp [graph,primitive]

theorem graph_bound (hδ : δ ∈ Ioo (0:ℝ) (1/2)) (t : ℝ) : |graph δ t| ≤ 2*δ*|t| := by
  have hb (x : ℝ) (_ : x ∈ (univ : Set ℝ)) : ‖deriv (graph δ) x‖ ≤ 2*δ := by
    rw [(graph_deriv hδ x).deriv, Real.norm_eq_abs]; exact rise_bound hδ x
  simpa [Real.norm_eq_abs] using convex_univ.norm_image_sub_le_of_norm_deriv_le
    (fun x _ => (graph_deriv hδ x).differentiableAt) hb (mem_univ 0) (mem_univ t)

theorem graph_limit (t : ℝ) : Tendsto (fun δ => graph δ t) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  refine squeeze_zero_norm' ?_ (a := fun δ => 2*δ*|t|) ?_
  · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0:ℝ) < 1/2)] with δ hd
    rw [Real.norm_eq_abs]; exact graph_bound hd t
  · simpa using! ((continuousAt_const (y := (2:ℝ))).mul
      (continuousAt_id (x := (0:ℝ)))).mul (continuousAt_const (y := |t|)) |>.continuousWithinAt
        (s := Ioi 0) |>.tendsto

theorem rise_deriv (hδ : 0 < δ) :
    ∀ᶠ t in 𝓝 (0:ℝ), HasDerivAt (rise δ) (1/(2*√(1+t))) t ∧ 0 < 1+t := by
  filter_upwards [eventually_eventually_nhds.mpr (rise_local hδ),
    lt_mem_nhds (by norm_num : (-1:ℝ) < 0)] with t ht h
  have hp : 0 < 1+t := by linarith
  refine ⟨?_,hp⟩
  have hd := ((((hasDerivAt_id' t).const_add 1).sqrt hp.ne').sub_const 1)
  exact hd.congr_of_eventuallyEq ht

theorem graph_local (hδ : δ ∈ Ioo (0:ℝ) (1/2)) :
    ∀ᶠ r in 𝓝 (0:ℝ), rise δ ((1+r)^2-1) = r ∧
      graph δ ((1+r)^2-1) = r^2 + 2*r^3/3 := by
  let f := fun r : ℝ => graph δ ((1+r)^2-1)
  let g := fun r : ℝ => r^2 + 2*r^3/3
  have hn : Tendsto (fun r : ℝ => (1+r)^2-1) (𝓝 0) (𝓝 0) := by
    simpa using (show Continuous (fun r : ℝ => (1+r)^2-1) by fun_prop).continuousAt
      (x := 0) |>.tendsto
  have he : ∀ᶠ r in 𝓝 (0:ℝ), rise δ ((1+r)^2-1) = r := by
    filter_upwards [hn.eventually (rise_local hδ.1), lt_mem_nhds (by norm_num : (-1:ℝ)<0)]
      with r hr hr'
    rw [hr,add_sub_cancel,sqrt_sq (by linarith)]
    ring
  obtain ⟨ε,hε,hsub⟩ := Metric.mem_nhds_iff.mp he
  have hf : ContDiff ℝ ∞ f := (graph_smooth hδ).comp
    (show ContDiff ℝ ∞ (fun r : ℝ => (1+r)^2-1) by fun_prop)
  have hg : ContDiff ℝ ∞ g := by unfold g; fun_prop
  have hd : EqOn (deriv f) (deriv g) (Metric.ball 0 ε) := by
    intro r hr
    have h := hasDerivAt_id' r
    have h₁ := (graph_deriv hδ ((1+r)^2-1)).comp r (((h.const_add 1).fun_pow 2).sub_const 1)
    have h₂ := (h.fun_pow 2).add (((h.fun_pow 3).const_mul 2).div_const 3)
    refine h₁.deriv.trans (Eq.trans ?_ h₂.deriv.symm)
    have hr' : rise δ ((1+r)^2-1) = r := hsub hr
    simp only [hr']
    norm_num
    ring
  have heq := Metric.isOpen_ball.eqOn_of_deriv_eq (convex_ball (0:ℝ) ε).isPreconnected
    (hf.differentiable (by simp)).differentiableOn (hg.differentiable (by simp)).differentiableOn
    hd (Metric.mem_ball_self hε) (by simp [f,g])
  filter_upwards [Metric.ball_mem_nhds (0:ℝ) hε] with r hr
  exact ⟨hsub hr, heq hr⟩

end Smoothing
end MinkowskiBilliard
