module

public import MinkowskiBilliardLean.ConvexApproximation
public import MinkowskiBilliardLean.V4.Odd4n3.OddApproximant
public import MinkowskiBilliardLean.V4.SpecGate

/-! Proof of Theorem 2(ii) (`v4.0.0`): every odd period `q ≥ 9` (both `4n+1` and `4n+3`,
`n ≥ 2`) is realized on a smooth bounded convex planar table with norms converging in
`C^2(S^1)` to the Euclidean norm. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function Real
open scoped ContDiff
namespace MinkowskiBilliard.V4

open Smoothing

def radiusBound4n3 (m : ℕ) : ℝ :=
  5 * (sin (π / ((4 * m + 3 : ℕ) : ℝ)) / cos (π / ((4 * m + 3 : ℕ) : ℝ))) ^ 2 +
    3 * (2 / (2 * (m : ℝ)))

theorem radiusBound4n3_limit : Tendsto radiusBound4n3 atTop (𝓝 0) := by
  have ht : Tendsto (fun m : ℕ => (m : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hq : Tendsto (fun m : ℕ => ((4 * m + 3 : ℕ) : ℝ)) atTop atTop := by
    apply tendsto_atTop_mono (f := fun m : ℕ => (m : ℝ)) _ ht
    intro m
    exact_mod_cast (by omega : m ≤ 4 * m + 3)
  have hd : Tendsto (fun m : ℕ => 2 * (m : ℝ)) atTop atTop := by
    refine tendsto_atTop.2 fun a => ?_
    filter_upwards [ht.eventually (eventually_ge_atTop a), eventually_ge_atTop 1] with m hm hg
    change a ≤ (m : ℝ) at hm
    linarith [show (1 : ℝ) ≤ m by exact_mod_cast hg]
  have hα := (tendsto_const_nhds (x := π)).div_atTop hq
  have hs := continuous_sin.continuousAt.tendsto.comp hα
  have hc := continuous_cos.continuousAt.tendsto.comp hα
  have hR := (hs.div hc (by simp)).pow 2
  have hz := (tendsto_const_nhds (x := (2 : ℝ))).div_atTop hd
  simpa only [sin_zero, cos_zero, zero_div, zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero]
    using! (hR.const_mul 5).add (hz.const_mul 3)

theorem convex_approximation_4n3 :
    ∃ F : ℕ → Gauge 2, (∀ n, SmoothNorm (F n)) ∧ (∀ k ≤ 2, JetLimit F k) ∧
      ∀ n ≥ 2, ∃ Ω, Table Ω ∧ Convex ℝ Ω ∧ OpenFamily (F n) Ω (4 * n + 3) := by
  obtain ⟨B, hB⟩ := cutoff_bound
  let small := fun n => 2 ≤ n ∧ 4 * B * radiusBound4n3 n < 1 / 8
  have hall (n : ℕ) : ∃ F : Gauge 2, SmoothNorm F ∧
      (2 ≤ n → ∃ Ω, Table Ω ∧ Convex ℝ Ω ∧ OpenFamily F Ω (4 * n + 3)) ∧
      (small n → ∀ x, ‖x‖ = 1 → JetsNear (8 * (4 * B * radiusBound4n3 n)) F (fun y => ‖y‖) x) := by
    by_cases h : small n
    · let _ : Many4n3.Size := ⟨n, h.1⟩
      obtain ⟨F, hF, ht, hj⟩ := Many4n3.approximant hB h.2
      exact ⟨F, hF, fun _ => ht, fun _ => hj⟩
    by_cases hn : 2 ≤ n
    · obtain ⟨F, hF, ht⟩ := convex_odd_period_4n3 n hn
      exact ⟨F, hF, fun _ => ht, fun hs => False.elim (h hs)⟩
    · obtain ⟨F, hF, -⟩ := convex_odd_period_4n3 2 le_rfl
      exact ⟨F, hF, fun h' => False.elim (hn h'), fun hs => False.elim (h hs)⟩
  choose F hF ht hj using hall
  refine ⟨F, hF, fun k hk => ?_, ht⟩
  have hl : Tendsto (fun n => 4 * B * radiusBound4n3 n) atTop (𝓝 0) := by
    simpa using radiusBound4n3_limit.const_mul (4 * B)
  have hs : ∀ᶠ n in atTop, small n :=
    (eventually_ge_atTop 2).and (hl.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 8)))
  have hl' : Tendsto (fun n => 8 * (4 * B * radiusBound4n3 n)) atTop (𝓝 0) := by
    simpa using hl.const_mul 8
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  filter_upwards [hs, hl'.eventually (gt_mem_nhds hε)] with n hn hne
  intro x hx
  rw [Metric.mem_sphere, dist_zero_right] at hx
  rw [dist_comm]
  exact lt_of_le_of_lt (hj n hn x hx k hk) hne

theorem theorem_2ii : Theorem2ii := by
  obtain ⟨F1, hF1, hlim1, hdom1⟩ := convex_approximation
  obtain ⟨F3, hF3, hlim3, hdom3⟩ := convex_approximation_4n3
  let F : ℕ → Gauge 2 := fun n => if n % 2 = 0 then F1 (n / 2) else F3 (n / 2)
  refine ⟨F, ?_, ?_, ?_⟩
  · intro n
    dsimp only [F]
    split_ifs
    · exact hF1 _
    · exact hF3 _
  · intro k hk
    unfold JetLimit
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have h1 := Metric.tendstoUniformlyOn_iff.mp (hlim1 k hk) ε hε
    have h3 := Metric.tendstoUniformlyOn_iff.mp (hlim3 k hk) ε hε
    obtain ⟨N1, hN1⟩ := eventually_atTop.mp h1
    obtain ⟨N3, hN3⟩ := eventually_atTop.mp h3
    refine eventually_atTop.mpr ⟨2 * max N1 N3, fun n hn x hx => ?_⟩
    dsimp only [F]
    split_ifs
    · exact hN1 (n / 2) (by omega) x hx
    · exact hN3 (n / 2) (by omega) x hx
  · intro n hn
    dsimp only [F]
    split_ifs with hpar
    · obtain ⟨Ω, hT, hC, hO⟩ := hdom1 (n / 2) (by omega)
      refine ⟨Ω, ⟨hT, hC⟩, ?_⟩
      rwa [show 4 * (n / 2) + 1 = 2 * n + 1 by omega] at hO
    · obtain ⟨Ω, hT, hC, hO⟩ := hdom3 (n / 2) (by omega)
      refine ⟨Ω, ⟨hT, hC⟩, ?_⟩
      rwa [show 4 * (n / 2) + 3 = 2 * n + 1 by omega] at hO

end MinkowskiBilliard.V4
