module

public import MinkowskiBilliardLean.SwitchGraph
public import Mathlib.Analysis.Calculus.Deriv.Inv

/-! Strongly convex support profiles in a projective coordinate. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff
namespace MinkowskiBilliard

namespace Smoothing
open Real

def StrongProfile (h : ℝ → ℝ) : Prop :=
  ContDiff ℝ ∞ h ∧ ∀ t, 0 < h t ∧ 0 < deriv (deriv h) t

def Germ (h : ℝ → ℝ) : Prop :=
  (∀ᶠ t in 𝓝 (0:ℝ), ContDiffAt ℝ ∞ h t) ∧ h 0 = 1 ∧
  deriv h 0 = 0 ∧ 0 < deriv (deriv h) 0

theorem smooth_deriv {h : ℝ → ℝ} {x : ℝ} (hh : ContDiffAt ℝ ∞ h x) :
    ContDiffAt ℝ ∞ (deriv h) x := by
  have hd : ContDiffAt ℝ ∞ (fderiv ℝ h) x := hh.fderiv_right (by simp)
  exact hd.clm_apply (contDiffAt_const (c := (1:ℝ)))

def circ (t : ℝ) := √(1+t^2)

theorem circ_sq (t : ℝ) : circ t ^ 2 = 1 + t^2 := sq_sqrt (by positivity)
theorem circ_ge (t : ℝ) : 1 ≤ circ t := one_le_sqrt.mpr (by nlinarith)
theorem circ_pos (t : ℝ) : 0 < circ t := zero_lt_one.trans_le (circ_ge t)

theorem circ_smooth : ContDiff ℝ ∞ circ :=
  (contDiff_const.add (contDiff_id.pow 2)).sqrt (by intro x; change 1+x^2 ≠ 0; positivity)

theorem circ_deriv (t : ℝ) : HasDerivAt circ (t/circ t) t := by
  have hd := ((((hasDerivAt_id' t).fun_pow 2).const_add 1).sqrt (by positivity))
  unfold circ
  convert hd using 1
  norm_num
  ring

theorem circ_second (t : ℝ) : HasDerivAt (deriv circ) (1/circ t^3) t := by
  rw [show deriv circ = fun s => s/circ s from funext fun s => (circ_deriv s).deriv]
  have hp := (circ_pos t).ne'
  convert (hasDerivAt_id' t).fun_div (circ_deriv t) hp using 1
  field_simp
  nlinarith [circ_sq t]

theorem scaled_circ (c : ℝ) (hc : 0 < c) : StrongProfile (fun t => c * circ t) := by
  refine ⟨contDiff_const.mul circ_smooth,fun t => ⟨mul_pos hc (circ_pos _),?_⟩⟩
  have he : deriv (fun t => c * circ t) = fun t => c * deriv circ t := by
    ext s
    exact (((circ_smooth.differentiable (by simp) s).hasDerivAt).const_mul c).deriv
  rw [he, ((circ_second t).const_mul c).deriv]
  exact mul_pos hc (by have := circ_pos t; positivity)

theorem circ_strong : StrongProfile circ := by simpa using scaled_circ 1 zero_lt_one

theorem circ_at_zero : circ 0 = 1 := by simp [circ]
theorem circ_slope : deriv circ 0 = 0 := by simp [(circ_deriv _).deriv]
theorem circ_curv : deriv (deriv circ) 0 = 1 := by simp [(circ_second _).deriv, circ_at_zero]

variable {h : ℝ → ℝ}

theorem extend_slope (hc : ∀ᶠ t in 𝓝 (0:ℝ), ContDiffAt ℝ ∞ h t)
    (hz : deriv h 0 = 0) (hk : 0 < deriv (deriv h) 0) {η : ℝ} (hη : 0 < η) :
    ∃ P : ℝ → ℝ, ContDiff ℝ ∞ P ∧ P =ᶠ[𝓝 0] h ∧
      ∀ t, 0 ≤ deriv (deriv P) t ∧ |P t - h 0| ≤ η * |t| := by
  have d := smooth_deriv hc.self_of_nhds
  have hb : ∀ᶠ t in 𝓝 (0:ℝ), ContDiffAt ℝ ∞ h t ∧ |deriv h t| < η ∧
      0 < deriv (deriv h) t :=
    hc.and ((d.continuousAt.abs.eventually (gt_mem_nhds (by simpa [hz]))).and
      ((smooth_deriv d).continuousAt.eventually (lt_mem_nhds hk)))
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp hb
  let δ := r/3
  have hδ : 0 < δ := by unfold δ; positivity
  have hclip (t : ℝ) : clipped δ t ∈ Metric.ball (0:ℝ) r := by
    rw [Metric.mem_ball,dist_zero_right,Real.norm_eq_abs]
    exact (clipped_bound hδ t).trans_lt (by unfold δ; linarith)
  let q := fun t => deriv h (clipped δ t)
  have hq : ContDiff ℝ ∞ q := by
    have hg : ContDiff ℝ ∞ (clipped δ) :=
      contDiff_const.mul (clip_smooth.comp (contDiff_id.div_const δ))
    exact contDiff_iff_contDiffAt.mpr fun t =>
      (smooth_deriv (hs (hclip t)).1).comp t hg.contDiffAt
  have hm : MonotoneOn (deriv h) (Metric.ball (0:ℝ) r) := by
    apply monotoneOn_of_deriv_nonneg (convex_ball _ _)
    · exact fun t ht => (smooth_deriv (hs ht).1).continuousAt.continuousWithinAt
    · exact fun t ht => ((smooth_deriv (hs (interior_subset ht)).1).differentiableAt
        (by simp)).differentiableWithinAt
    · exact fun t ht => (hs (interior_subset ht)).2.2.le
  have hqm : Monotone q := fun s t hst => hm (hclip s) (hclip t)
    (mul_le_mul_of_nonneg_left (clip_mono (div_le_div_of_nonneg_right hst hδ.le)) hδ.le)
  let P := fun t => h 0 + primitive q t
  have hp : ContDiff ℝ ∞ P := contDiff_const.add (smooth_primitive hq)
  have hp0 : P 0 = h 0 := by simp [P,primitive]
  have dp : deriv P = q := funext fun t =>
    ((primitive_deriv hq.continuous t).const_add (h 0)).deriv
  refine ⟨P,hp,?_,fun t => ⟨by rw [dp]; exact hqm.deriv_nonneg,?_⟩⟩
  · have hsub : Metric.ball 0 δ ⊆ Metric.ball (0:ℝ) r :=
      Metric.ball_subset_ball (by unfold δ; linarith)
    have he : EqOn (deriv P) (deriv h) (Metric.ball (0:ℝ) δ) := by
      intro t ht
      rw [Metric.mem_ball,dist_zero_right,Real.norm_eq_abs] at ht
      have ha : |t/δ| ≤ 1 := by rw [abs_div,abs_of_pos hδ]; exact (div_le_one hδ).mpr ht.le
      rw [dp]
      simp [q,clipped,clip_id ha,mul_div_cancel₀ _ hδ.ne']
    have heq := Metric.isOpen_ball.eqOn_of_deriv_eq (convex_ball (0:ℝ) δ).isPreconnected
      (hp.differentiable (by simp)).differentiableOn
      (fun t ht => ((hs (hsub ht)).1.differentiableAt (by simp)).differentiableWithinAt)
      he (Metric.mem_ball_self hδ) hp0
    exact Filter.mem_of_superset (Metric.ball_mem_nhds _ hδ) fun _ ht => heq ht
  · have bd (s : ℝ) (_ : s ∈ (univ : Set ℝ)) : ‖deriv P s‖ ≤ η := by
      rw [dp,Real.norm_eq_abs]
      exact (hs (hclip s)).2.1.le
    simpa [Real.norm_eq_abs,hp0] using convex_univ.norm_image_sub_le_of_norm_deriv_le
      (fun s _ => hp.differentiable (by simp) s) bd (mem_univ 0) (mem_univ t)

end Smoothing
end MinkowskiBilliard
