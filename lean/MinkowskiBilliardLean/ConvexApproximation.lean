module

public import MinkowskiBilliardLean.OddApproximant

/-! The convex part of Theorem 1c. Uniform convergence of the degree-one extensions through order two. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff
namespace MinkowskiBilliard

open Smoothing Real

def radiusBound (m : ℕ) : ℝ :=
  5 * (sin (π / ((4*m+1:ℕ) : ℝ)) / cos (π / ((4*m+1:ℕ) : ℝ)))^2 +
    3 * (1 / (2*(m:ℝ)-2))

theorem radiusBound_limit : Tendsto radiusBound atTop (𝓝 0) := by
  have ht : Tendsto (fun m : ℕ => (m:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hq : Tendsto (fun m : ℕ => ((4*m+1:ℕ) : ℝ)) atTop atTop := by
    apply tendsto_atTop_mono (f := fun m : ℕ => (m:ℝ)) _ ht
    intro m
    exact_mod_cast (by omega : m ≤ 4*m+1)
  have hd : Tendsto (fun m : ℕ => 2*(m:ℝ)-2) atTop atTop := by
    refine tendsto_atTop.2 fun a => ?_
    filter_upwards [ht.eventually (eventually_ge_atTop (a+2)),eventually_ge_atTop 2] with m hm hg
    change a+2 ≤ (m:ℝ) at hm
    linarith [show (2:ℝ) ≤ m by exact_mod_cast hg]
  have hα := (tendsto_const_nhds (x := π)).div_atTop hq
  have hs := continuous_sin.continuousAt.tendsto.comp hα
  have hc := continuous_cos.continuousAt.tendsto.comp hα
  have hR := (hs.div hc (by simp)).pow 2
  have hz := (tendsto_const_nhds (x := (1:ℝ))).div_atTop hd
  simpa only [sin_zero,cos_zero,zero_div,zero_pow (by decide : 2 ≠ 0),mul_zero,add_zero]
    using! (hR.const_mul 5).add (hz.const_mul 3)

theorem convex_approximation :
    ∃ F : ℕ → Gauge 2, (∀ n, SmoothNorm (F n)) ∧ (∀ k ≤ 2, JetLimit F k) ∧
      ∀ n ≥ 2, ∃ Ω, Table Ω ∧ Convex ℝ Ω ∧ OpenFamily (F n) Ω (4*n+1) := by
  obtain ⟨B,hB⟩ := cutoff_bound
  let small := fun n => 2 ≤ n ∧ 4*B*radiusBound n < 1/8
  have hall (n : ℕ) : ∃ F : Gauge 2, SmoothNorm F ∧
      (2 ≤ n → ∃ Ω, Table Ω ∧ Convex ℝ Ω ∧ OpenFamily F Ω (4*n+1)) ∧
      (small n → ∀ x, ‖x‖ = 1 → JetsNear (8*(4*B*radiusBound n)) F (fun y => ‖y‖) x) := by
    by_cases h : small n
    · let _ : Many.Size := ⟨n,h.1⟩
      obtain ⟨F,hF,ht,hj⟩ := Many.approximant hB h.2
      exact ⟨F,hF,fun _ => ht, fun _ => hj⟩
    by_cases hn : 2 ≤ n
    · obtain ⟨F,hF,ht⟩ := convex_odd_period n hn
      exact ⟨F,hF,fun _ => ht,fun hs => False.elim (h hs)⟩
    · obtain ⟨F,hF,-⟩ := convex_odd_period 2 le_rfl
      exact ⟨F,hF,fun h' => False.elim (hn h'),fun hs => False.elim (h hs)⟩
  choose F hF ht hj using hall
  refine ⟨F,hF,fun k hk => ?_,ht⟩
  have hl : Tendsto (fun n => 4*B*radiusBound n) atTop (𝓝 0) := by
    simpa using radiusBound_limit.const_mul (4*B)
  have hs : ∀ᶠ n in atTop, small n :=
    (eventually_ge_atTop 2).and (hl.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/8)))
  have hl' : Tendsto (fun n => 8*(4*B*radiusBound n)) atTop (𝓝 0) := by
    simpa using hl.const_mul 8
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  filter_upwards [hs,hl'.eventually (gt_mem_nhds hε)] with n hn hne
  intro x hx
  rw [Metric.mem_sphere,dist_zero_right] at hx
  rw [dist_comm]
  exact lt_of_le_of_lt (hj n hn x hx k hk) hne

end MinkowskiBilliard
