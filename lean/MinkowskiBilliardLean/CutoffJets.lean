module

public import MinkowskiBilliardLean.Cutoff

/-! The two powers of the radius in the contact error cancel the two cutoff derivatives. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff
namespace MinkowskiBilliard

namespace Smoothing
open Real

variable {g q : ℝ → ℝ} {t δ μ B : ℝ}

theorem product_second (hg : ContDiffAt ℝ ∞ g t) (hq : ContDiffAt ℝ ∞ q t) :
    deriv (deriv (g*q)) t = deriv (deriv g) t * q t +
      2*deriv g t * deriv q t + g t * deriv (deriv q) t := by
  have he : deriv (g*q) =ᶠ[𝓝 t] (fun x => deriv g x * q x + g x * deriv q x) := by
    filter_upwards [(hg.of_le (by simp : (1:ℕ∞ω) ≤ ∞)).eventually (by simp),
      (hq.of_le (by simp : (1:ℕ∞ω) ≤ ∞)).eventually (by simp)] with s hs hr
    exact deriv_mul (hs.differentiableAt one_ne_zero) (hr.differentiableAt one_ne_zero)
  have hd := (((smooth_deriv hg).differentiableAt (by simp)).hasDerivAt.fun_mul
    (hq.differentiableAt (by simp)).hasDerivAt).add
    ((hg.differentiableAt (by simp)).hasDerivAt.fun_mul
      ((smooth_deriv hq).differentiableAt (by simp)).hasDerivAt)
  exact he.deriv_eq.trans (hd.deriv.trans (by ring))

theorem product_bounds (hB : CutoffBound B) (hμ : 0 < μ) (hδ : 0 < δ) (hd : δ ≤ 1)
    (hg : ContDiffAt ℝ ∞ g t) (ht : |t| ≤ δ)
    (h₀ : |g t| ≤ μ * δ^2) (h₁ : |deriv g t| ≤ μ*δ) (h₂ : |deriv (deriv g) t| ≤ μ) :
    |(g * cutoff δ) t| ≤ 4*B*μ ∧ |deriv (g * cutoff δ) t| ≤ 4*B*μ ∧
      |deriv (deriv (g * cutoff δ)) t| ≤ 4*B*μ := by
  obtain ⟨b₀,b₁,b₂⟩ := hB.2 δ t hδ ht
  have hc := (cutoff_smooth δ).contDiffAt (x := t)
  have hb := zero_lt_one.trans_le hB.1
  have he : μ * δ^2 * (B/δ^2) = B*μ := by field_simp
  have he' : μ * δ * (B/δ) = B*μ := by field_simp
  have h₀' : |g t| ≤ μ*δ := h₀.trans (mul_le_mul_of_nonneg_left (by nlinarith) hμ.le)
  have h₁' : μ*δ ≤ μ := mul_le_of_le_one_right hμ.le hd
  rw [product_second hg hc,deriv_mul (hg.differentiableAt (by simp)) (hc.differentiableAt (by simp)),
    Pi.mul_apply]
  refine ⟨?_,(abs_add_le _ _).trans ?_,(abs_add_le _ _).trans ?_⟩
  · rw [abs_mul]
    exact (mul_le_mul (h₀'.trans h₁') b₀ (abs_nonneg _) hμ.le).trans
      (by nlinarith)
  · rw [abs_mul,abs_mul]
    have x := mul_le_mul (h₁.trans h₁') b₀ (abs_nonneg _) hμ.le
    have y := mul_le_mul h₀' b₁ (abs_nonneg _) (by positivity)
    linarith [mul_pos hb hμ]
  · have hle := add_le_add_left (abs_add_le (deriv (deriv g) t * cutoff δ t)
      (2*deriv g t * deriv (cutoff δ) t)) |g t * deriv (deriv (cutoff δ)) t|
    apply le_trans hle
    rw [abs_mul,abs_mul,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    have x := mul_le_mul h₂ b₀ (abs_nonneg _) hμ.le
    have y := mul_le_mul (mul_le_mul_of_nonneg_left h₁ (by norm_num : (0:ℝ) ≤ 2)) b₁
      (abs_nonneg _) (by positivity)
    have z := mul_le_mul h₀ b₂ (abs_nonneg _) (by positivity)
    linarith

theorem small_cutoff (hB : CutoffBound B) (hμ : 0 < μ)
    (hg : ∀ᶠ t in 𝓝 (0:ℝ), ContDiffAt ℝ ∞ g t) (hz : g 0 = 0)
    (hs : deriv g 0 = 0) (hk : |deriv (deriv g) 0| < μ) {r : ℝ} (hr : 0 < r) :
    ∃ P : ℝ → ℝ, ContDiff ℝ ∞ P ∧ P =ᶠ[𝓝 0] g ∧ (∀ t, r ≤ |t| → P t = 0) ∧
      ∀ t, |P t| ≤ 4*B*μ ∧ |deriv P t| ≤ 4*B*μ ∧ |deriv (deriv P) t| ≤ 4*B*μ := by
  have h₂ := (smooth_deriv (smooth_deriv hg.self_of_nhds)).continuousAt.abs.eventually
    (gt_mem_nhds hk)
  obtain ⟨ρ,hρ,hsub⟩ := Metric.mem_nhds_iff.mp (hg.and h₂)
  let δ := min r (min 1 (ρ/2))
  have hd : 0 < δ := by unfold δ; positivity
  have hd₁ : δ ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hd₂ : δ < ρ := lt_of_le_of_lt ((min_le_right _ _).trans (min_le_right _ _))
    (by linarith : ρ/2 < ρ)
  have hloc (t : ℝ) (ht : |t| ≤ δ) :
      ContDiffAt ℝ ∞ g t ∧ |deriv (deriv g) t| < μ :=
    hsub (by rw [Metric.mem_ball,dist_zero_right,Real.norm_eq_abs]; exact ht.trans_lt hd₂)
  let P := g * cutoff δ
  have far (t : ℝ) (ht : δ < |t|) : P =ᶠ[𝓝 t] (fun _ => 0) := by
    filter_upwards [continuous_abs.continuousAt.eventually (lt_mem_nhds ht)] with u hu
    exact mul_eq_zero_of_right _ (cutoff_zero hd (le_of_lt hu))
  refine ⟨P,contDiff_iff_contDiffAt.mpr fun t => ?_,?_,fun t ht => ?_,fun t => ?_⟩
  · rcases le_or_gt |t| δ with h|h
    · exact (hloc t h).1.mul (cutoff_smooth δ).contDiffAt
    · exact contDiffAt_const.congr_of_eventuallyEq (far t h)
  · filter_upwards [cutoff_one δ] with t ht
    simp [P,ht]
  · exact mul_eq_zero_of_right _ (cutoff_zero hd ((min_le_left _ _).trans ht))
  · rcases le_or_gt |t| δ with h|h
    · have h₁ (u : ℝ) (hu : |u| ≤ δ) : |deriv g u| ≤ μ*δ :=
        derivative_control hd hμ.le hs (fun v hv =>
          ⟨(smooth_deriv (hloc v hv).1).differentiableAt (by simp),(hloc v hv).2.le⟩) hu
      have h₀ := derivative_control hd (mul_nonneg hμ.le hd.le) hz (fun v hv =>
        ⟨(hloc v hv).1.differentiableAt (by simp),h₁ v hv⟩) h
      rw [mul_assoc,← sq] at h₀
      exact product_bounds hB hμ hd hd₁ (hloc t h).1 h h₀ (h₁ t h) (hloc t h).2.le
    · have he := far t h
      have hb := zero_lt_one.trans_le hB.1
      rw [he.deriv.deriv_eq,he.deriv_eq,he.eq_of_nhds]
      simp [show 0 ≤ 4*B*μ by positivity]

end Smoothing
end MinkowskiBilliard
