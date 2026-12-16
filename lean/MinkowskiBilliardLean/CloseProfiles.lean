module

public import MinkowskiBilliardLean.CutoffJets

/-! Small prescribed changes in curvature give profiles uniformly close in two derivatives. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff
namespace MinkowskiBilliard

namespace Smoothing
open Real

def WithinTwo (η : ℝ) (H : ℝ → ℝ) : Prop :=
  ∀ t, |H t - circ t| ≤ η ∧ |deriv H t - deriv circ t| ≤ η ∧
    |deriv (deriv H) t - deriv (deriv circ) t| ≤ η

theorem close_extension {h : ℝ → ℝ} {r μ B : ℝ} (hB : CutoffBound B)
    (hr : 0 < r) (hr₁ : r ≤ 1) (hμ : 0 < μ) (hsmall : 4*B*μ < 1/8)
    (hh : Germ h) (hk : |deriv (deriv h) 0 - 1| < μ) :
    ∃ H : ℝ → ℝ, StrongProfile H ∧ H =ᶠ[𝓝 0] h ∧
      (∀ t, r ≤ |t| → H t = circ t) ∧ WithinTwo (4*B*μ) H := by
  let g := h - circ
  have hg : ∀ᶠ t in 𝓝 (0:ℝ), ContDiffAt ℝ ∞ g t :=
    hh.1.mono fun t ht => ht.sub circ_smooth.contDiffAt
  have hg₀ : g 0 = 0 := by simp [g,hh.2.1,circ_at_zero]
  have hd : deriv g =ᶠ[𝓝 0] deriv h - deriv circ :=
    hh.1.mono fun t ht => deriv_sub (ht.differentiableAt (by simp))
      (circ_smooth.differentiable (by simp) t)
  have hd₀ : deriv g 0 = 0 := by simp [hd.eq_of_nhds,hh.2.2.1,circ_slope]
  have hd₂ : |deriv (deriv g) 0| < μ := by
    rw [hd.deriv_eq,deriv_sub ((smooth_deriv hh.1.self_of_nhds).differentiableAt (by simp))
      (circ_second 0).differentiableAt,circ_curv]
    exact hk
  obtain ⟨P,hp,he,hz,hb⟩ := small_cutoff hB hμ hg hg₀ hd₀ hd₂ hr
  let H := circ + P
  have hc : ContDiff ℝ ∞ H := circ_smooth.add hp
  have hdH : deriv H = deriv circ + deriv P := funext fun t =>
    deriv_add (circ_deriv t).differentiableAt (hp.differentiable (by simp) t)
  have hdH₂ : deriv (deriv H) = deriv (deriv circ) + deriv (deriv P) := by
    rw [hdH]
    exact funext fun t => deriv_add (circ_second t).differentiableAt
      ((contDiff_infty_iff_deriv.mp hp).2.differentiable (by simp) t)
  have hdist : WithinTwo (4*B*μ) H := by
    intro t
    rw [hdH₂,hdH]
    simpa only [H,Pi.add_apply,add_sub_cancel_left] using hb t
  have hout (t : ℝ) (ht : r ≤ |t|) : H t = circ t := by simp [H,hz t ht]
  refine ⟨H,⟨hc,fun t => ⟨?_,?_⟩⟩,?_,hout,hdist⟩
  · linarith [(abs_le.mp (hdist t).1).1,circ_ge t]
  · rcases le_or_gt |t| r with h|h
    · have ht := h.trans hr₁
      have hle : circ t ≤ 2 := by nlinarith [circ_sq t,sq_abs t,abs_nonneg t]
      have hlow : 1/8 ≤ deriv (deriv circ) t := by
        rw [(circ_second t).deriv]
        have hx : circ t ^ 3 ≤ 8 := by
          have hx' := pow_le_pow_left₀ (circ_pos t).le hle 3
          norm_num at hx'
          exact hx'
        exact one_div_le_one_div_of_le (pow_pos (circ_pos t) _) hx
      linarith [(abs_le.mp (hdist t).2.2).1]
    · have heq : H =ᶠ[𝓝 t] circ :=
        (continuous_abs.continuousAt.eventually (lt_mem_nhds h)).mono fun x hx => hout x (le_of_lt hx)
      rw [heq.deriv.deriv_eq]
      exact (circ_strong.2 t).2
  · filter_upwards [he] with t ht
    simp [H,ht,g]

end Smoothing
end MinkowskiBilliard
