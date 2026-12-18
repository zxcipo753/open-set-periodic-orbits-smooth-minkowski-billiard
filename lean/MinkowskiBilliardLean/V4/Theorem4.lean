module

public import MinkowskiBilliardLean.V4.Theorem4Aux

/-! Proof of `V4.Theorem4` (Positive-measure rational propagation exclusion, Section 15):
In every dimension `d ≥ 2`, for every smooth reversible strongly convex norm `F` and every
positively curved domain `Ω`, no positive-collision-measure set `S` of regular fixed points
of `B^q` (`q ≥ 1`) inside a product of algebraic patches `A ×ˢ B` can propagate rationally.

Modularized into 3 crisp lemmas (`analytic_flight_of_jets`, `analytic_refl_of_jets`,
`theorem_4_glued`) plus the top-level `theorem_4` calling `V3.theorem_4`. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function Metric MeasureTheory
open scoped ContDiff
namespace MinkowskiBilliard.V4

open V3

section StepEquations

variable {d : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma vanishThrough_prod {G₁ G₂ : Type}
    [NormedAddCommGroup G₁] [NormedSpace ℝ G₁]
    [NormedAddCommGroup G₂] [NormedSpace ℝ G₂]
    {f₁ g₁ : E → G₁} {f₂ g₂ : E → G₂} {k : ℕ}
    (hf₁ : ContDiffAt ℝ ∞ f₁ 0) (hg₁ : ContDiffAt ℝ ∞ g₁ 0)
    (hf₂ : ContDiffAt ℝ ∞ f₂ 0) (hg₂ : ContDiffAt ℝ ∞ g₂ 0)
    (h₁ : V3.VanishThrough (fun z => f₁ z - g₁ z) 0 k)
    (h₂ : V3.VanishThrough (fun z => f₂ z - g₂ z) 0 k) :
    V3.VanishThrough (fun z => (f₁ z, f₂ z) - (g₁ z, g₂ z)) 0 k := by
  have heq : (fun z => (f₁ z, f₂ z) - (g₁ z, g₂ z)) =
      fun z => ContinuousLinearMap.inl ℝ G₁ G₂ (f₁ z - g₁ z) +
        ContinuousLinearMap.inr ℝ G₁ G₂ (f₂ z - g₂ z) := by
    ext z <;> simp
  rw [heq]
  have hv1 := h₁.clm_comp (ContinuousLinearMap.inl ℝ G₁ G₂) (hf₁.sub hg₁)
  have hv2 := h₂.clm_comp (ContinuousLinearMap.inr ℝ G₁ G₂) (hf₂.sub hg₂)
  exact hv1.add ((ContinuousLinearMap.inl ℝ G₁ G₂).contDiff.contDiffAt.comp 0 (hf₁.sub hg₁))
    ((ContinuousLinearMap.inr ℝ G₁ G₂).contDiff.contDiffAt.comp 0 (hf₂.sub hg₂)) hv2

private lemma vanishThrough_of_jets {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f g : E → G} {k : ℕ} (hf : ContDiffAt ℝ ∞ f 0) (hg : ContDiffAt ℝ ∞ g 0)
    (hj : ∀ m, iteratedFDeriv ℝ m f 0 = iteratedFDeriv ℝ m g 0) :
    V3.VanishThrough (fun z => f z - g z) 0 k := fun m _ => by
  change iteratedFDeriv ℝ m (f - g) 0 = 0
  rw [iteratedFDeriv_sub_at m (hf.of_le (by simp : (m : ℕ∞ω) ≤ ∞))
    (hg.of_le (by simp : (m : ℕ∞ω) ≤ ∞)), hj m, sub_self]

/-- If real-analytic `(X_r, X_r', P_r, V_r)` match smooth `(X_a, X_a', P_a, V_a)` to all orders at `0`,
and the smooth orbit satisfies exact positive-time flight `X_a' - X_a = t • V_a` with `⟨V_a, P_a⟩ = 1`,
then the real-analytic maps satisfy exact positive-time flight near `0`. -/
lemma analytic_flight_of_jets {X_r X_r' P_r V_r X_a X_a' P_a V_a : E → V d}
    (hXr : ContDiffAt ℝ ω X_r 0) (hXr' : ContDiffAt ℝ ω X_r' 0)
    (hPr : ContDiffAt ℝ ω P_r 0) (hVr : ContDiffAt ℝ ω V_r 0)
    (hXa : ContDiffAt ℝ ∞ X_a 0) (hXa' : ContDiffAt ℝ ∞ X_a' 0)
    (hPa : ContDiffAt ℝ ∞ P_a 0) (hVa : ContDiffAt ℝ ∞ V_a 0)
    (hX_jet : ∀ k, iteratedFDeriv ℝ k X_r 0 = iteratedFDeriv ℝ k X_a 0)
    (hX'_jet : ∀ k, iteratedFDeriv ℝ k X_r' 0 = iteratedFDeriv ℝ k X_a' 0)
    (hP_jet : ∀ k, iteratedFDeriv ℝ k P_r 0 = iteratedFDeriv ℝ k P_a 0)
    (hV_jet : ∀ k, iteratedFDeriv ℝ k V_r 0 = iteratedFDeriv ℝ k V_a 0)
    (hact : ∀ᶠ z in 𝓝 (0 : E), ∃ t : ℝ, 0 < t ∧ X_a' z - X_a z = t • V_a z ∧ inner ℝ (V_a z) (P_a z) = 1) :
    ∀ᶠ z in 𝓝 (0 : E), 0 < inner ℝ (X_r' z - X_r z) (P_r z) ∧
      X_r' z = X_r z + inner ℝ (X_r' z - X_r z) (P_r z) • V_r z := by
  let Φ : (V d × V d) × V d → V d := fun q => q.1.1 - inner ℝ q.1.1 q.1.2 • q.2
  let Q_r : E → (V d × V d) × V d := fun z => ((X_r' z - X_r z, P_r z), V_r z)
  let Q_a : E → (V d × V d) × V d := fun z => ((X_a' z - X_a z, P_a z), V_a z)
  have hΔr_om : ContDiffAt ℝ ω (fun z => Φ (Q_r z)) 0 :=
    (hXr'.sub hXr).sub (((hXr'.sub hXr).inner ℝ hPr).smul hVr)
  have hΔa_zero : (fun z => Φ (Q_a z)) =ᶠ[𝓝 (0 : E)] fun _ => (0 : V d) := by
    filter_upwards [hact] with z ⟨t, _, hdiff, h1⟩
    dsimp only [Φ, Q_a]
    rw [hdiff, real_inner_smul_left, h1, mul_one, sub_self]
  have hΦ_sm : ContDiffAt ℝ ∞ Φ (Q_a 0) :=
    (contDiffAt_fst.comp _ contDiffAt_fst).sub
      ((((contDiffAt_fst.comp _ contDiffAt_fst).inner ℝ
        (contDiffAt_snd.comp _ contDiffAt_fst))).smul contDiffAt_snd)
  have hQr_sm : ContDiffAt ℝ ∞ Q_r 0 :=
    (((hXr'.sub hXr).of_le (by simp)).prodMk (hPr.of_le (by simp))).prodMk (hVr.of_le (by simp))
  have hQa_sm : ContDiffAt ℝ ∞ Q_a 0 := ((hXa'.sub hXa).prodMk hPa).prodMk hVa
  have hΔ_vanish : ∀ k, iteratedFDeriv ℝ k (fun z => Φ (Q_r z)) 0 = 0 := by
    intro k
    have hv_dX : V3.VanishThrough (fun z => (X_r' z - X_r z) - (X_a' z - X_a z)) 0 k := by
      have h1 := vanishThrough_of_jets (k := k) (hXr'.of_le (by simp)) hXa' hX'_jet
      have h2 := vanishThrough_of_jets (k := k) (hXr.of_le (by simp)) hXa hX_jet
      have heq : (fun z => (X_r' z - X_r z) - (X_a' z - X_a z)) =
          fun z => (X_r' z - X_a' z) - (X_r z - X_a z) := by ext z; abel_nf
      rw [heq]
      exact h1.sub ((hXr'.of_le (by simp)).sub hXa') ((hXr.of_le (by simp)).sub hXa) h2
    have hv_P := vanishThrough_of_jets (k := k) (hPr.of_le (by simp)) hPa hP_jet
    have hv_V := vanishThrough_of_jets (k := k) (hVr.of_le (by simp)) hVa hV_jet
    have hv_Q1 := vanishThrough_prod ((hXr'.sub hXr).of_le (by simp)) (hXa'.sub hXa)
      (hPr.of_le (by simp)) hPa hv_dX hv_P
    have hv_Q : V3.VanishThrough (fun z => Q_r z - Q_a z) 0 k :=
      vanishThrough_prod (((hXr'.sub hXr).of_le (by simp)).prodMk (hPr.of_le (by simp)))
        ((hXa'.sub hXa).prodMk hPa) (hVr.of_le (by simp)) hVa hv_Q1 hv_V
    have hΔ_diff : V3.VanishThrough (fun z => Φ (Q_r z) - Φ (Q_a z)) 0 k :=
      hv_Q.postcomp hQr_sm hQa_sm hΦ_sm
    exact (hΔ_diff.congr (hΔa_zero.mono fun z hz => by dsimp only at hz ⊢; rw [hz, sub_zero])) k le_rfl
  have hΔ_ev : (fun z => Φ (Q_r z)) =ᶠ[𝓝 (0 : E)] 0 :=
    AnalyticAt.eventuallyEq_zero_of_iteratedFDeriv hΔr_om.analyticAt hΔ_vanish
  have ht0_pos : 0 < inner ℝ (X_r' 0 - X_r 0) (P_r 0) := by
    have heq0 : ∀ {f g : E → V d}, (∀ m, iteratedFDeriv ℝ m f 0 = iteratedFDeriv ℝ m g 0) → f 0 = g 0 :=
      fun hj => by simpa [iteratedFDeriv_zero_apply] using congrArg (fun M => M Fin.elim0) (hj 0)
    rw [heq0 hX'_jet, heq0 hX_jet, heq0 hP_jet]
    obtain ⟨t, ht, hdiff, h1⟩ := hact.self_of_nhds
    rw [hdiff, real_inner_smul_left, h1, mul_one]; exact ht
  have ht_cont : ContinuousAt (fun z => inner ℝ (X_r' z - X_r z) (P_r z)) 0 :=
    ((hXr'.continuousAt.sub hXr.continuousAt).inner hPr.continuousAt)
  filter_upwards [ht_cont.eventually (lt_mem_nhds ht0_pos), hΔ_ev] with z ht hΔ
  exact ⟨ht, eq_add_of_sub_eq' (sub_eq_zero.mp hΔ)⟩

/-- If real-analytic `(P_r, P_r', N_r)` match smooth `(P_a, P_a', N_a)` to all orders at `0`,
`N_r 0 ≠ 0`, and `P_a' - P_a ⊥ (N_a)^⊥` near `0`, then `P_r' - P_r` is parallel to `N_r` near `0`. -/
lemma analytic_refl_of_jets {P_r P_r' N_r P_a P_a' N_a : E → V d}
    (hPr : ContDiffAt ℝ ω P_r 0) (hPr' : ContDiffAt ℝ ω P_r' 0) (hNr : ContDiffAt ℝ ω N_r 0)
    (hPa : ContDiffAt ℝ ∞ P_a 0) (hPa' : ContDiffAt ℝ ∞ P_a' 0) (hNa : ContDiffAt ℝ ∞ N_a 0)
    (hN0_ne : N_r 0 ≠ 0)
    (hP_jet : ∀ k, iteratedFDeriv ℝ k P_r 0 = iteratedFDeriv ℝ k P_a 0)
    (hP'_jet : ∀ k, iteratedFDeriv ℝ k P_r' 0 = iteratedFDeriv ℝ k P_a' 0)
    (hN_jet : ∀ k, iteratedFDeriv ℝ k N_r 0 = iteratedFDeriv ℝ k N_a 0)
    (hact : ∀ᶠ z in 𝓝 (0 : E), N_a z ≠ 0 ∧ ∀ T : V d, inner ℝ (N_a z) T = 0 → inner ℝ (P_a' z - P_a z) T = 0) :
    ∀ᶠ z in 𝓝 (0 : E), ∃ c : ℝ, P_r' z - P_r z = c • N_r z := by
  have hN0_sq : ‖N_r 0‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hN0_ne)
  have hN0_eq : N_r 0 = N_a 0 := by
    simpa [iteratedFDeriv_zero_apply] using congrArg (fun M => M Fin.elim0) (hN_jet 0)
  let Φ : V d × V d → V d := fun q => q.1 - (inner ℝ q.1 q.2 / ‖q.2‖ ^ 2) • q.2
  let Q_r : E → V d × V d := fun z => (P_r' z - P_r z, N_r z)
  let Q_a : E → V d × V d := fun z => (P_a' z - P_a z, N_a z)
  have hNsq_om : ContDiffAt ℝ ω (fun z => ‖N_r z‖ ^ 2) 0 := (contDiff_id.norm_sq ℝ).contDiffAt.comp 0 hNr
  have hRr_om : ContDiffAt ℝ ω (fun z => Φ (Q_r z)) 0 :=
    (hPr'.sub hPr).sub ((((hPr'.sub hPr).inner ℝ hNr).div hNsq_om hN0_sq).smul hNr)
  have hRa_zero : (fun z => Φ (Q_a z)) =ᶠ[𝓝 (0 : E)] fun _ => (0 : V d) := by
    filter_upwards [hact] with z ⟨hN_nz, horth⟩
    let Nv := N_a z
    let Uv := P_a' z - P_a z
    let T : V d := Uv - (inner ℝ Uv Nv / ‖Nv‖ ^ 2) • Nv
    have hT_orth : inner ℝ Nv T = 0 := by
      dsimp only [T]
      rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
        div_mul_cancel₀ _ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hN_nz)), real_inner_comm, sub_self]
    have hUT : inner ℝ Uv T = 0 := horth T hT_orth
    have hTT : inner ℝ T T = 0 := by
      have h1 : inner ℝ T T = inner ℝ Uv T - (inner ℝ Uv Nv / ‖Nv‖ ^ 2) * inner ℝ Nv T := by
        dsimp only [T]; rw [inner_sub_left, real_inner_smul_left]
      rw [h1, hUT, hT_orth, mul_zero, sub_zero]
    exact inner_self_eq_zero.mp hTT
  have hΦ_sm : ContDiffAt ℝ ∞ Φ (Q_a 0) :=
    contDiffAt_fst.sub (((contDiffAt_fst.inner ℝ contDiffAt_snd).div
      ((contDiff_id.norm_sq ℝ).contDiffAt.comp _ contDiffAt_snd)
      (by change ‖N_a 0‖ ^ 2 ≠ 0; rw [← hN0_eq]; exact hN0_sq)).smul contDiffAt_snd)
  have hQr_sm : ContDiffAt ℝ ∞ Q_r 0 := ((hPr'.sub hPr).of_le (by simp)).prodMk (hNr.of_le (by simp))
  have hQa_sm : ContDiffAt ℝ ∞ Q_a 0 := (hPa'.sub hPa).prodMk hNa
  have hR_vanish : ∀ k, iteratedFDeriv ℝ k (fun z => Φ (Q_r z)) 0 = 0 := by
    intro k
    have hv_dP : V3.VanishThrough (fun z => (P_r' z - P_r z) - (P_a' z - P_a z)) 0 k := by
      have h1 := vanishThrough_of_jets (k := k) (hPr'.of_le (by simp)) hPa' hP'_jet
      have h2 := vanishThrough_of_jets (k := k) (hPr.of_le (by simp)) hPa hP_jet
      have heq : (fun z => (P_r' z - P_r z) - (P_a' z - P_a z)) =
          fun z => (P_r' z - P_a' z) - (P_r z - P_a z) := by ext z; abel_nf
      rw [heq]
      exact h1.sub ((hPr'.of_le (by simp)).sub hPa') ((hPr.of_le (by simp)).sub hPa) h2
    have hv_N := vanishThrough_of_jets (k := k) (hNr.of_le (by simp)) hNa hN_jet
    have hv_Q : V3.VanishThrough (fun z => Q_r z - Q_a z) 0 k :=
      vanishThrough_prod ((hPr'.sub hPr).of_le (by simp)) (hPa'.sub hPa) (hNr.of_le (by simp)) hNa hv_dP hv_N
    have hR_diff : V3.VanishThrough (fun z => Φ (Q_r z) - Φ (Q_a z)) 0 k :=
      hv_Q.postcomp hQr_sm hQa_sm hΦ_sm
    exact (hR_diff.congr (hRa_zero.mono fun z hz => by dsimp only at hz ⊢; rw [hz, sub_zero])) k le_rfl
  have hR_ev : (fun z => Φ (Q_r z)) =ᶠ[𝓝 (0 : E)] 0 :=
    AnalyticAt.eventuallyEq_zero_of_iteratedFDeriv hRr_om.analyticAt hR_vanish
  filter_upwards [hR_ev] with z hR
  exact ⟨inner ℝ (P_r' z - P_r z) (N_r z) / ‖N_r z‖ ^ 2, sub_eq_zero.mp hR⟩

end StepEquations

section GluedContradiction

variable {d : ℕ}

/-- Given glued `(F', H', Ω' = body μ' o)` and an open neighborhood of `0` in `Parameters d`
where the rational orbit `(X_rat, V_rat)` satisfies exact `r`-periodic billiard dynamics with
`X_rat 0 = γ ∘ fst`, `P_rat 0 = β ∘ snd`, construct `A', B', U'` and invoke `V3.theorem_4` for `False`. -/
lemma theorem_4_glued (hd : 2 ≤ d) {r : ℕ} (hr0 : 0 < r)
    {F' H' : Gauge d} (hF' : SmoothNorm F') (hH' : SmoothNorm H')
    (hdualF' : dualBody F' = closure (Polar.ball H'))
    (hF'H' : Chord.Dual F' H')
    {o : V d} {μ' : V d → ℝ} (hμ' : StrongGauge μ')
    {A B : Set (V d)} (hA : algebraicPatch A) (hB : algebraicPatch B)
    {γ β : (Fin (d - 1) → ℝ) → V d} {prA prB : V d →L[ℝ] (Fin (d - 1) → ℝ)}
    (hγ_sm : ContDiffAt ℝ ∞ γ 0) (hβ_sm : ContDiffAt ℝ ∞ β 0)
    (hγ_inj : Injective (fderiv ℝ γ 0)) (hβ_inj : Injective (fderiv ℝ β 0))
    (hγ_in : ∀ᶠ u in 𝓝 (0 : Fin (d - 1) → ℝ), γ u ∈ A ∧ prA (γ u - γ 0) = u)
    (hγ_inv : ∀ᶠ y in 𝓝 (γ 0), y ∈ A → γ (prA (y - γ 0)) = y)
    (hβ_in : ∀ᶠ w in 𝓝 (0 : Fin (d - 1) → ℝ), β w ∈ B ∧ prB (β w - β 0) = w)
    (hβ_inv : ∀ᶠ p in 𝓝 (β 0), p ∈ B → β (prB (p - β 0)) = p)
    (p_pol q_pol : Fin r → Vars d → MvPolynomial (Vars d) ℝ)
    (X_rat P_rat V_rat : Fin r → Parameters d → V d)
    (hX_formula : ∀ j z i, (X_rat j z) i =
      MvPolynomial.eval (fun c : Vars d => if c.1 then β (paramEquiv d z).2 c.2 else γ (paramEquiv d z).1 c.2) (p_pol j (false, i)) /
      MvPolynomial.eval (fun c : Vars d => if c.1 then β (paramEquiv d z).2 c.2 else γ (paramEquiv d z).1 c.2) (q_pol j (false, i)))
    (hP_formula : ∀ j z i, (P_rat j z) i =
      MvPolynomial.eval (fun c : Vars d => if c.1 then β (paramEquiv d z).2 c.2 else γ (paramEquiv d z).1 c.2) (p_pol j (true, i)) /
      MvPolynomial.eval (fun c : Vars d => if c.1 then β (paramEquiv d z).2 c.2 else γ (paramEquiv d z).1 c.2) (q_pol j (true, i)))
    (hq_nz : ∀ᶠ z in 𝓝 (0 : Parameters d), ∀ j : Fin r, ∀ c : Vars d,
      MvPolynomial.eval (fun c : Vars d => if c.1 then β (paramEquiv d z).2 c.2 else γ (paramEquiv d z).1 c.2) (q_pol j c) ≠ 0)
    (hX0_γ : X_rat ⟨0, hr0⟩ =ᶠ[𝓝 (0 : Parameters d)] fun z => γ (paramEquiv d z).1)
    (hP0_β : P_rat ⟨0, hr0⟩ =ᶠ[𝓝 (0 : Parameters d)] fun z => β (paramEquiv d z).2)
    (hγ_on : ∀ᶠ u in 𝓝 (0 : Fin (d - 1) → ℝ), μ' (γ u - o) = 1)
    (hβ_on : ∀ᶠ w in 𝓝 (0 : Fin (d - 1) → ℝ), H' (β w) = 1)
    (hpoly_ev : ∀ᶠ z in 𝓝 (0 : Parameters d),
      (∀ j : Fin r,
        Step F' (StrongGauge.body μ' o) (X_rat j z, V_rat j z)
          (X_rat (if h : j.1 + 1 < r then ⟨j.1 + 1, h⟩ else ⟨0, hr0⟩) z,
           V_rat (if h : j.1 + 1 < r then ⟨j.1 + 1, h⟩ else ⟨0, hr0⟩) z) ∧
        momVector F' (V_rat j z) = P_rat j z ∧
        (X_rat j z, V_rat j z) ∈ outgoing F' (StrongGauge.body μ' o)) ∧
      (∀ j : Fin r, 0 < j.1 → (X_rat j z, V_rat j z) ≠ (X_rat ⟨0, hr0⟩ z, V_rat ⟨0, hr0⟩ z))) :
    False := by
  let Ω' : Set (V d) := StrongGauge.body μ' o
  have hΩ'_dom : Domain Ω' := hμ'.body_domain hd o
  have hΩ'_pos : Positive Ω' := hμ'.body_positive o
  have hH'_sg : StrongGauge (H' : V d → ℝ) := strongGauge_of_smoothNorm hH'
  have hfr_dual' : frontier (dualBody F') = {p | H' p = 1} := by
    rw [hdualF']; exact frontier_closure_ball_eq hH'
  obtain ⟨r_box, hr_box, hball_box⟩ := Metric.mem_nhds_iff.mp
    ((hpoly_ev.and hq_nz).and (hX0_γ.and hP0_β))
  let Ceq := ‖((paramEquiv d).symm : ((Fin (d - 1) → ℝ) × (Fin (d - 1) → ℝ)) →L[ℝ] Parameters d)‖ + 1
  have hCeq_pos : 0 < Ceq := by positivity
  let δ_lim : ℝ := r_box / Ceq
  have hδ_lim : 0 < δ_lim := div_pos hr_box hCeq_pos
  obtain ⟨δA, W_A, _, hδA_le, hWA_open, hxA_WA, hpatchA', hfrA', himgA', _, hinv_A'⟩ :=
    patch_eq_frontier_near hd hμ' hA hγ_in.self_of_nhds.1 rfl hγ_sm hγ_inj hγ_in hγ_inv hγ_on hδ_lim
  obtain ⟨δB, W_B, _, hδB_le, hWB_open, hxB_WB, hpatchB', hfrB', himgB', _, hinv_B'⟩ :=
    patch_eq_frontier_near hd hH'_sg (o := 0) hB hβ_in.self_of_nhds.1 rfl hβ_sm hβ_inj
      hβ_in hβ_inv (by simpa using hβ_on) hδ_lim
  let A' := W_A ∩ A
  let B' := W_B ∩ B
  have hA'_sub : A' ⊆ frontier Ω' := fun x hx => by
    have hx' : x ∈ W_A ∩ A := hx; rw [← hfrA'] at hx'; exact hx'.2
  have hB'_sub : B' ⊆ frontier (dualBody F') := by
    rw [hfr_dual']
    intro p hp
    have hp' : p ∈ W_B ∩ B := hp; rw [← hfrB'] at hp'
    simpa using hH'_sg.frontier_val hp'.2
  let W' : Set (State d) := {s : State d | s.1 ∈ W_A ∧ s.2 ≠ 0 ∧ momVector F' s.2 ∈ W_B}
  have hW'_open : IsOpen W' := by
    rw [isOpen_iff_mem_nhds]
    rintro ⟨x, v⟩ ⟨hx, hv_nz, hp⟩
    have hc_mom : ContinuousAt (momVector F') v := (Chord.mom_smooth hF' hv_nz).continuousAt
    exact Filter.inter_mem (continuousAt_fst.eventually (hWA_open.mem_nhds hx))
      (Filter.inter_mem (continuousAt_snd.eventually (eventually_ne_nhds hv_nz))
        ((hc_mom.comp (f := Prod.snd) (x := (x, v)) continuousAt_snd).eventually (hWB_open.mem_nhds hp)))
  let U' : Set (State d) := W' ∩ outgoing F' Ω'
  have hpair_in_box : ∀ u ∈ Metric.ball (0 : Fin (d - 1) → ℝ) δA,
      ∀ w ∈ Metric.ball (0 : Fin (d - 1) → ℝ) δB,
      (paramEquiv d).symm (u, w) ∈ Metric.ball (0 : Parameters d) r_box := by
    intro u hu w hw
    rw [mem_ball_zero_iff] at hu hw ⊢
    have hprod_lt : ‖(u, w)‖ < δ_lim := by
      rw [Prod.norm_def]; exact max_lt (hu.trans_le hδA_le) (hw.trans_le hδB_le)
    have hle_op : ‖(paramEquiv d).symm (u, w)‖ ≤
        ‖((paramEquiv d).symm : ((Fin (d - 1) → ℝ) × (Fin (d - 1) → ℝ)) →L[ℝ] Parameters d)‖ * ‖(u, w)‖ :=
      ((paramEquiv d).symm : ((Fin (d - 1) → ℝ) × (Fin (d - 1) → ℝ)) →L[ℝ] Parameters d).le_opNorm (u, w)
    calc ‖(paramEquiv d).symm (u, w)‖
        ≤ ‖((paramEquiv d).symm : ((Fin (d - 1) → ℝ) × (Fin (d - 1) → ℝ)) →L[ℝ] Parameters d)‖ * ‖(u, w)‖ := hle_op
      _ ≤ Ceq * ‖(u, w)‖ := mul_le_mul_of_nonneg_right (by dsimp [Ceq]; linarith) (norm_nonneg _)
      _ < Ceq * δ_lim := mul_lt_mul_of_pos_left hprod_lt hCeq_pos
      _ = r_box := mul_div_cancel₀ _ hCeq_pos.ne'
  have hU'_param : ∀ s ∈ U',
      let z := (paramEquiv d).symm (prA (s.1 - γ 0), prB (momVector F' s.2 - β 0))
      z ∈ Metric.ball (0 : Parameters d) r_box ∧
      s = (X_rat ⟨0, hr0⟩ z, V_rat ⟨0, hr0⟩ z) ∧
      phase F' s ∈ A' ×ˢ B' ∧
      (fun c : Vars d => if c.1 then β (paramEquiv d z).2 c.2 else γ (paramEquiv d z).1 c.2) = coord (phase F' s) := by
    rintro ⟨x, v⟩ ⟨⟨hxWA, _, hpWB⟩, hout⟩
    have hxA' : x ∈ A' := by change x ∈ W_A ∩ A; rw [← hfrA']; exact ⟨hxWA, hout.1⟩
    have hp_frB : momVector F' v ∈ frontier (StrongGauge.body (H' : V d → ℝ) 0) :=
      hH'_sg.frontier_of_val (by simpa using (hF'H' v hout.2.1).1)
    have hpB' : momVector F' v ∈ B' := by change momVector F' v ∈ W_B ∩ B; rw [← hfrB']; exact ⟨hpWB, hp_frB⟩
    obtain ⟨hu_δA, hγu⟩ := hinv_A' x hxA'
    obtain ⟨hw_δB, hβw⟩ := hinv_B' (momVector F' v) hpB'
    set u := prA (x - γ 0)
    set w := prB (momVector F' v - β 0)
    set z := (paramEquiv d).symm (u, w)
    have hz_box : z ∈ Metric.ball (0 : Parameters d) r_box := hpair_in_box u hu_δA w hw_δB
    have hbox_z := hball_box hz_box
    have hX0z : X_rat ⟨0, hr0⟩ z = x := by rw [hbox_z.2.1]; simpa [z] using hγu
    have hP0z : P_rat ⟨0, hr0⟩ z = momVector F' v := by rw [hbox_z.2.2]; simpa [z] using hβw
    have hV0z : V_rat ⟨0, hr0⟩ z = v := by
      have hmom_V := (hbox_z.1.1.1 ⟨0, hr0⟩).2.1
      have hF'V : F' (V_rat ⟨0, hr0⟩ z) = 1 := (hbox_z.1.1.1 ⟨0, hr0⟩).2.2.2.1
      have h1 := (Chord.momentum_inverse hF' hH' hF'H' hF'V).1
      have h2 := (Chord.momentum_inverse hF' hH' hF'H' hout.2.1).1
      rw [← h1, hmom_V, hP0z, h2]
    refine ⟨hz_box, Prod.ext hX0z.symm hV0z.symm, ⟨hxA', hpB'⟩, ?_⟩
    ext ⟨b, i⟩
    cases b <;> simp [coord, phase, z, hγu, hβw]
  have hbox_eq : phase F' '' U' = A' ×ˢ B' := by
    refine subset_antisymm ?_ ?_
    · rintro _ ⟨s, hs, rfl⟩; exact (hU'_param s hs).2.2.1
    · rintro ⟨x, p⟩ ⟨hxA', hpB'⟩
      obtain ⟨u, hu, rfl⟩ := himgA'.symm.subset hxA'
      obtain ⟨w, hw, rfl⟩ := himgB'.symm.subset hpB'
      let z := (paramEquiv d).symm (u, w)
      have hz_box : z ∈ Metric.ball (0 : Parameters d) r_box := hpair_in_box u hu w hw
      have hbox_z := hball_box hz_box
      let s := (X_rat ⟨0, hr0⟩ z, V_rat ⟨0, hr0⟩ z)
      have hs_out : s ∈ outgoing F' Ω' := (hbox_z.1.1.1 ⟨0, hr0⟩).2.2
      have hs_x : s.1 = γ u := by dsimp [s]; rw [hbox_z.2.1]; simp [z]
      have hs_p : momVector F' s.2 = β w := by
        dsimp [s]; rw [(hbox_z.1.1.1 ⟨0, hr0⟩).2.1, hbox_z.2.2]; simp [z]
      have hs_W' : s ∈ W' := ⟨hs_x ▸ hxA'.1, unit_ne_zero hs_out.2.1, hs_p ▸ hpB'.1⟩
      exact ⟨s, ⟨hs_W', hs_out⟩, Prod.ext hs_x hs_p⟩
  have hU'_ne : U'.Nonempty := by
    have hmem : (γ 0, β 0) ∈ phase F' '' U' := by
      rw [hbox_eq]; exact ⟨⟨hxA_WA, hγ_in.self_of_nhds.1⟩, ⟨hxB_WB, hβ_in.self_of_nhds.1⟩⟩
    obtain ⟨s, hs, _⟩ := hmem
    exact ⟨s, hs⟩
  have hU'_orb : ∀ s ∈ U',
      let z := (paramEquiv d).symm (prA (s.1 - γ 0), prB (momVector F' s.2 - β 0))
      RegularOrbit F' Ω' r s ∧
      ∀ j : Fin r, (billiard F' Ω')^[j.1] s = (X_rat j z, V_rat j z) := by
    intro s hs
    obtain ⟨hz_box, hs_eq, _, _⟩ := hU'_param s hs
    set z := (paramEquiv d).symm (prA (s.1 - γ 0), prB (momVector F' s.2 - β 0))
    have hbox_z := hball_box hz_box
    let orb : ℕ → State d := fun i =>
      if h : i < r then (X_rat ⟨i, h⟩ z, V_rat ⟨i, h⟩ z) else (X_rat ⟨0, hr0⟩ z, V_rat ⟨0, hr0⟩ z)
    have horb0 : orb 0 = s := by simp [orb, hr0, hs_eq]
    have horb_step : ∀ i < r, Step F' Ω' (orb i) (orb (i + 1)) := by
      intro i hi
      have hstep := (hbox_z.1.1.1 ⟨i, hi⟩).1
      simp only [orb, dite_eq_left hi]
      by_cases h1 : i + 1 < r
      · simp only [dite_eq_left h1] at hstep ⊢; exact hstep
      · simp only [dite_eq_right h1] at hstep ⊢; exact hstep
    have hit_all : ∀ i ≤ r, (billiard F' Ω')^[i] s = orb i := by
      intro i hi
      induction i with
      | zero => exact horb0.symm
      | succ m ih =>
        rw [iterate_succ_apply', ih (by omega)]
        exact (horb_step m (by omega)).map_eq hF' hΩ'_dom.1.2.2.1
    have hper : IsPeriodicPt (billiard F' Ω') r s := by
      change (billiard F' Ω')^[r] s = s
      rw [hit_all r le_rfl]; simp [orb, hs_eq]
    have hmin : minimalPeriod (billiard F' Ω') s = r := by
      refine (hper.minimalPeriod_le hr0).eq_of_not_lt fun hlt => ?_
      have hne := hbox_z.1.1.2 ⟨minimalPeriod (billiard F' Ω') s, hlt⟩ (hper.minimalPeriod_pos hr0)
      have hEq : (X_rat ⟨minimalPeriod (billiard F' Ω') s, hlt⟩ z, V_rat ⟨minimalPeriod (billiard F' Ω') s, hlt⟩ z) =
          (X_rat ⟨0, hr0⟩ z, V_rat ⟨0, hr0⟩ z) := by
        have h1 := hit_all _ hlt.le
        simp only [orb, dite_eq_left hlt] at h1
        rw [← h1, iterate_minimalPeriod, hs_eq]
      exact hne hEq
    refine ⟨⟨hr0, hper, hmin, fun i hi => ?_⟩, fun j => by rw [hit_all j.1 j.2.le]; simp [orb, dite_eq_left j.2]⟩
    rw [hit_all i hi.le]
    exact ⟨orb (i + 1), horb_step i hi, fun u hu => hu.unique hF' hΩ'_dom.1.2.2.1 (horb_step i hi)⟩
  have hfam' : Family F' Ω' r U' := ⟨hU'_ne, ⟨W', hW'_open, rfl⟩, fun s hs => (hU'_orb s hs).1⟩
  have hprop' : Propagates F' Ω' r U' := by
    intro j hj c
    refine ⟨p_pol ⟨j, hj⟩ c, q_pol ⟨j, hj⟩ c, fun s hs => ?_⟩
    obtain ⟨hz_box, _, _, hinp_s⟩ := hU'_param s hs
    set z := (paramEquiv d).symm (prA (s.1 - γ 0), prB (momVector F' s.2 - β 0))
    have hbox_z := hball_box hz_box
    have hq_ne : MvPolynomial.eval (coord (phase F' s)) (q_pol ⟨j, hj⟩ c) ≠ 0 := by
      rw [← hinp_s]; exact hbox_z.1.2 ⟨j, hj⟩ c
    have hit := (hU'_orb s hs).2 ⟨j, hj⟩
    have hph_j : phase F' ((billiard F' Ω')^[j] s) = (X_rat ⟨j, hj⟩ z, P_rat ⟨j, hj⟩ z) := by
      rw [hit]; exact Prod.ext rfl (hbox_z.1.1.1 ⟨j, hj⟩).2.1
    refine ⟨hq_ne, ?_⟩
    dsimp only; rw [hph_j, ← hinp_s]
    rcases c with ⟨b, i⟩
    cases b
    · exact hX_formula ⟨j, hj⟩ z i
    · exact hP_formula ⟨j, hj⟩ z i
  exact V3.theorem_4 d hd F' hF' Ω' hΩ'_dom hΩ'_pos r U' hfam' A' B' hpatchA' hpatchB'
    hA'_sub hB'_sub hbox_eq hprop'

end GluedContradiction

/-! ### Main Theorem: `V4.theorem_4` -/

/-- **Theorem 4 (`v4.0.0`)**: Positive-measure rational propagation exclusion in every dimension `d ≥ 2`. -/
theorem theorem_4 : Theorem4 := by
  classical
  intro d hd F hF Ω hΩ hpos q hq S hreg hS_pos A B hA hB hA_sub hB_sub hSB hprop
  have : Nonempty (Fin (2 * (d - 1))) := ⟨⟨0, by omega⟩⟩
  -- Step 1: Decompose S by minimal period r ∈ [1, q] and pick a positive-measure slice S_r.
  have hS_out : ∀ s ∈ S, s ∈ outgoing F Ω := fun s hs => by
    obtain ⟨u, hstep, _⟩ := (hreg s hs).2.2 0 (by omega)
    simpa using hstep.1
  have hS_cov : S ⊆ ⋃ r ∈ Finset.Icc 1 q, {s ∈ S | minimalPeriod (billiard F Ω) s = r} := by
    intro s hs
    obtain ⟨hq0, hper, _⟩ := hreg s hs
    have hpt : IsPeriodicPt (billiard F Ω) q s := hper
    exact mem_biUnion (Finset.mem_Icc.mpr ⟨hpt.minimalPeriod_pos hq0, hpt.minimalPeriod_le hq0⟩) ⟨hs, rfl⟩
  obtain ⟨r, hr_mem, hSr_pos⟩ : ∃ r ∈ Finset.Icc 1 q,
      ¬ CollisionNull F Ω {s ∈ S | minimalPeriod (billiard F Ω) s = r} := by
    by_contra hall
    push Not at hall
    apply hS_pos
    intro D φ hC
    have hsub : D ∩ φ ⁻¹' S ⊆ ⋃ r ∈ Finset.Icc 1 q, D ∩ φ ⁻¹' {s ∈ S | minimalPeriod (billiard F Ω) s = r} := by
      intro x ⟨hxD, hxS⟩
      obtain ⟨r, hr, hxs⟩ := mem_iUnion₂.mp (hS_cov hxS)
      exact mem_biUnion hr ⟨hxD, hxs⟩
    exact measure_mono_null hsub ((measure_biUnion_null_iff (Finset.countable_toSet _)).mpr fun r hr => hall r hr D φ hC)
  have hrq : r ≤ q := (Finset.mem_Icc.mp hr_mem).2
  have hr0 : 0 < r := (Finset.mem_Icc.mp hr_mem).1
  let S_r : Set (State d) := {s ∈ S | minimalPeriod (billiard F Ω) s = r}
  have hSr_reg : ∀ s ∈ S_r, RegularOrbit F Ω r s := by
    rintro s ⟨hs, hr_eq⟩
    refine ⟨hr0, ?_, hr_eq, fun i hi => (hreg s hs).2.2 i (hi.trans_le hrq)⟩
    rw [← hr_eq]; exact iterate_minimalPeriod
  -- Step 2: Dual norm H, StrongGauge μ for Ω, and analytic product chart ψ centered at a density point 0.
  obtain ⟨H, hH, hdualF, hFH, _⟩ := dual_pair_of_norm hd hF
  have hH_sg : StrongGauge (H : V d → ℝ) := strongGauge_of_smoothNorm hH
  obtain ⟨o, ho⟩ := hΩ.1.2.1.nonempty
  obtain ⟨μ, hμ, hΩ_eq_sym⟩ := strongGauge_of_domain hd hΩ hpos ho
  have hΩ_eq : Ω = StrongGauge.body μ o := hΩ_eq_sym.symm
  have hfrΩ : frontier Ω = {x | μ (x - o) = 1} := by
    ext x; rw [hΩ_eq]; exact ⟨fun h => hμ.frontier_val h, fun h => hμ.frontier_of_val h⟩
  obtain ⟨γ, β, prA, prB, E_S, hγ_om, hβ_om, hγ_inj, hβ_inj,
      hγ_in, hγ_inv, hβ_in, hβ_inv, hs₁_Sr, h0_ES, hES_sub, hdens, hψ_sm, hψ_inj, hψ_ev⟩ :=
    analytic_product_chart_density hd hF hH hdualF hFH hΩ
      (fun s hs => hS_out s hs.1) hSr_pos hA hB hA_sub hB_sub
      (fun p ⟨s, hs, hp⟩ => hSB ⟨s, hs.1, hp⟩)
  let ψ : Parameters d → State d := fun z => (γ (paramEquiv d z).1, momVector H (β (paramEquiv d z).2))
  set s₁ := ψ 0
  have hs₁_reg : RegularOrbit F Ω r s₁ := hSr_reg s₁ hs₁_Sr
  -- Step 3: Smooth actual iterates B_fn and real-analytic rational maps (X_rat, P_rat).
  choose B_fn hB_sm hB_at0 hB_ev using iterate_billiard_smooth_near hF hΩ hs₁_reg
  let X_act : (j : ℕ) → (j ≤ r) → Parameters d → V d := fun j hj z => (B_fn j hj (ψ z)).1
  let P_act : (j : ℕ) → (j ≤ r) → Parameters d → V d := fun j hj z => momVector F (B_fn j hj (ψ z)).2
  let V_act : (j : ℕ) → (j ≤ r) → Parameters d → V d := fun j hj z => (B_fn j hj (ψ z)).2
  have hXact_sm : ∀ j (hj : j ≤ r), ContDiffAt ℝ ∞ (X_act j hj) 0 := fun j hj =>
    contDiffAt_fst.comp 0 ((hB_sm j hj).self_of_nhds.comp 0 hψ_sm)
  have hVact_sm : ∀ j (hj : j ≤ r), ContDiffAt ℝ ∞ (V_act j hj) 0 := fun j hj =>
    contDiffAt_snd.comp 0 ((hB_sm j hj).self_of_nhds.comp 0 hψ_sm)
  have hPact_sm : ∀ j (hj : j ≤ r), ContDiffAt ℝ ∞ (P_act j hj) 0 := fun j hj => by
    have hout_j : (billiard F Ω)^[j] s₁ ∈ outgoing F Ω :=
      RegularOrbit.mem_outgoing (Chord.shifted_regular hs₁_reg j)
    have hv_ne : (B_fn j hj (ψ 0)).2 ≠ 0 := by rw [hB_at0 j hj]; exact unit_ne_zero hout_j.2.1
    exact ContDiffAt.comp (g := momVector F) 0 (Chord.mom_smooth hF hv_ne) (hVact_sm j hj)
  choose p_pol q_pol hpq_spec using fun (j : Fin r) (c : Vars d) => hprop j.1 (j.2.trans_le hrq) c
  let inp : Parameters d → Vars d → ℝ := fun z c =>
    if c.1 then β (paramEquiv d z).2 c.2 else γ (paramEquiv d z).1 c.2
  have hinp_om : ∀ c : Vars d, ContDiffAt ℝ ω (fun z => inp z c) 0 := by
    intro ⟨b, i⟩
    cases b
    · have hγc : ContDiffAt ℝ ω (fun z : Parameters d => γ (paramEquiv d z).1) 0 :=
        ContDiffAt.comp (g := γ) (0 : Parameters d) (by simpa using hγ_om)
          (contDiffAt_fst.comp (0 : Parameters d) ((paramEquiv d).contDiff (n := ω)).contDiffAt)
      exact ((EuclideanSpace.proj i : V d →L[ℝ] ℝ).contDiff (n := ω)).contDiffAt.comp 0 hγc
    · have hβc : ContDiffAt ℝ ω (fun z : Parameters d => β (paramEquiv d z).2) 0 :=
        ContDiffAt.comp (g := β) (0 : Parameters d) (by simpa using hβ_om)
          (contDiffAt_snd.comp (0 : Parameters d) ((paramEquiv d).contDiff (n := ω)).contDiffAt)
      exact ((EuclideanSpace.proj i : V d →L[ℝ] ℝ).contDiff (n := ω)).contDiffAt.comp 0 hβc
  have hinp_eq : ∀ᶠ z in 𝓝 (0 : Parameters d), inp z = coord (phase F (ψ z)) := by
    filter_upwards [hψ_ev] with z ⟨_, hph⟩
    ext ⟨b, i⟩; cases b <;> simp only [inp, coord, ψ, hph]
  have hEval_om : ∀ (P : MvPolynomial (Vars d) ℝ), ContDiffAt ℝ ω (fun z => MvPolynomial.eval (inp z) P) 0 := by
    intro P
    induction P using MvPolynomial.induction_on with
    | C c => simpa using (contDiffAt_const : ContDiffAt ℝ ω (fun _ : Parameters d => c) 0)
    | add p₁ p₂ hp₁ hp₂ => simpa [map_add] using hp₁.add hp₂
    | mul_X p c hp => simpa [map_mul, MvPolynomial.eval_X] using hp.mul (hinp_om c)
  have hq_nz0 : ∀ j : Fin r, ∀ c : Vars d, MvPolynomial.eval (inp 0) (q_pol j c) ≠ 0 := fun j c => by
    rw [hinp_eq.self_of_nhds]; exact (hpq_spec j c s₁ hs₁_Sr.1).1
  let X_rat : Fin r → Parameters d → V d := fun j z =>
    (WithLp.equiv 2 (Fin d → ℝ)).symm fun i =>
      MvPolynomial.eval (inp z) (p_pol j (false, i)) / MvPolynomial.eval (inp z) (q_pol j (false, i))
  let P_rat : Fin r → Parameters d → V d := fun j z =>
    (WithLp.equiv 2 (Fin d → ℝ)).symm fun i =>
      MvPolynomial.eval (inp z) (p_pol j (true, i)) / MvPolynomial.eval (inp z) (q_pol j (true, i))
  have hXrat_om : ∀ j : Fin r, ContDiffAt ℝ ω (X_rat j) 0 := fun j =>
    ((EuclideanSpace.equiv (Fin d) ℝ).symm.toContinuousLinearEquiv.contDiff (n := ω)).contDiffAt.comp 0
      (contDiffAt_pi.mpr fun i => (hEval_om _).div (hEval_om _) (hq_nz0 j (false, i)))
  have hPrat_om : ∀ j : Fin r, ContDiffAt ℝ ω (P_rat j) 0 := fun j =>
    ((EuclideanSpace.equiv (Fin d) ℝ).symm.toContinuousLinearEquiv.contDiff (n := ω)).contDiffAt.comp 0
      (contDiffAt_pi.mpr fun i => (hEval_om _).div (hEval_om _) (hq_nz0 j (true, i)))
  -- Infinite-order jet matches on E_S at density point 0:
  have hrat_eq_act_ES : ∀ j : Fin r, ∀ᶠ z in 𝓝 (0 : Parameters d),
      z ∈ E_S → X_rat j z = X_act j j.2.le z ∧ P_rat j z = P_act j j.2.le z := by
    intro j
    filter_upwards [hψ_ev, hinp_eq, hψ_sm.continuousAt.eventually (hB_ev j j.2.le)] with z ⟨hout, _⟩ hinp hBj hzE
    have hBj_eq : (billiard F Ω)^[j.1] (ψ z) = B_fn j j.2.le (ψ z) := (hBj hout).1
    constructor
    · ext i
      have hc := (hpq_spec j (false, i) (ψ z) (hES_sub z hzE).1).2
      change MvPolynomial.eval (inp z) (p_pol j (false, i)) / MvPolynomial.eval (inp z) (q_pol j (false, i)) = _
      rw [hinp, ← hc]; dsimp only; rw [hBj_eq]; rfl
    · ext i
      have hc := (hpq_spec j (true, i) (ψ z) (hES_sub z hzE).1).2
      change MvPolynomial.eval (inp z) (p_pol j (true, i)) / MvPolynomial.eval (inp z) (q_pol j (true, i)) = _
      rw [hinp, ← hc]; dsimp only; rw [hBj_eq]; rfl
  have hrat0_eq_actr_ES : ∀ᶠ z in 𝓝 (0 : Parameters d),
      z ∈ E_S → X_rat ⟨0, hr0⟩ z = X_act r le_rfl z ∧ P_rat ⟨0, hr0⟩ z = P_act r le_rfl z := by
    filter_upwards [hψ_ev, hinp_eq, hψ_sm.continuousAt.eventually (hB_ev r le_rfl)] with z ⟨hout, _⟩ hinp hBr hzE
    have hBr_eq : B_fn r le_rfl (ψ z) = ψ z := ((hBr hout).1.symm).trans (hSr_reg (ψ z) (hES_sub z hzE)).2.1
    constructor
    · ext i
      have hc := (hpq_spec ⟨0, hr0⟩ (false, i) (ψ z) (hES_sub z hzE).1).2
      change MvPolynomial.eval (inp z) (p_pol ⟨0, hr0⟩ (false, i)) / MvPolynomial.eval (inp z) (q_pol ⟨0, hr0⟩ (false, i)) = _
      rw [hinp, ← hc]; dsimp only [X_act, P_act]; rw [hBr_eq]; rfl
    · ext i
      have hc := (hpq_spec ⟨0, hr0⟩ (true, i) (ψ z) (hES_sub z hzE).1).2
      change MvPolynomial.eval (inp z) (p_pol ⟨0, hr0⟩ (true, i)) / MvPolynomial.eval (inp z) (q_pol ⟨0, hr0⟩ (true, i)) = _
      rw [hinp, ← hc]; dsimp only [X_act, P_act]; rw [hBr_eq]; rfl
  have hX_jet : ∀ j : Fin r, ∀ k, iteratedFDeriv ℝ k (X_rat j) 0 = iteratedFDeriv ℝ k (X_act j j.2.le) 0 :=
    fun j k => hdens.iteratedFDeriv_eq ((hXrat_om j).of_le (by simp)) (hXact_sm j j.2.le)
      ((hrat_eq_act_ES j).mono fun _ h hz => (h hz).1) k
  have hP_jet : ∀ j : Fin r, ∀ k, iteratedFDeriv ℝ k (P_rat j) 0 = iteratedFDeriv ℝ k (P_act j j.2.le) 0 :=
    fun j k => hdens.iteratedFDeriv_eq ((hPrat_om j).of_le (by simp)) (hPact_sm j j.2.le)
      ((hrat_eq_act_ES j).mono fun _ h hz => (h hz).2) k
  have hXr_jet : ∀ k, iteratedFDeriv ℝ k (X_rat ⟨0, hr0⟩) 0 = iteratedFDeriv ℝ k (X_act r le_rfl) 0 :=
    fun k => hdens.iteratedFDeriv_eq ((hXrat_om ⟨0, hr0⟩).of_le (by simp)) (hXact_sm r le_rfl)
      (hrat0_eq_actr_ES.mono fun _ h hz => (h hz).1) k
  have hPr_jet : ∀ k, iteratedFDeriv ℝ k (P_rat ⟨0, hr0⟩) 0 = iteratedFDeriv ℝ k (P_act r le_rfl) 0 :=
    fun k => hdens.iteratedFDeriv_eq ((hPrat_om ⟨0, hr0⟩).of_le (by simp)) (hPact_sm r le_rfl)
      (hrat0_eq_actr_ES.mono fun _ h hz => (h hz).2) k
  have hXrat0_eq_γ : X_rat ⟨0, hr0⟩ =ᶠ[𝓝 (0 : Parameters d)] fun z => γ (paramEquiv d z).1 := by
    have hγ_om_z : ContDiffAt ℝ ω (fun z : Parameters d => γ (paramEquiv d z).1) 0 :=
      ContDiffAt.comp (g := γ) (0 : Parameters d) (by simpa using hγ_om)
        (contDiffAt_fst.comp (0 : Parameters d) ((paramEquiv d).contDiff (n := ω)).contDiffAt)
    exact AnalyticAt.eventuallyEq_of_iteratedFDeriv (hXrat_om ⟨0, hr0⟩).analyticAt hγ_om_z.analyticAt
      (hdens.iteratedFDeriv_eq ((hXrat_om ⟨0, hr0⟩).of_le (by simp)) (hγ_om_z.of_le (by simp)) (by
        filter_upwards [hψ_ev, hinp_eq] with z ⟨_, hph⟩ hinp hzE
        ext i
        have hc := (hpq_spec ⟨0, hr0⟩ (false, i) (ψ z) (hES_sub z hzE).1).2
        change MvPolynomial.eval (inp z) (p_pol ⟨0, hr0⟩ (false, i)) / MvPolynomial.eval (inp z) (q_pol ⟨0, hr0⟩ (false, i)) = _
        rw [hinp, ← hc]; simp [coord, ψ, hph]))
  have hPrat0_eq_β : P_rat ⟨0, hr0⟩ =ᶠ[𝓝 (0 : Parameters d)] fun z => β (paramEquiv d z).2 := by
    have hβ_om_z : ContDiffAt ℝ ω (fun z : Parameters d => β (paramEquiv d z).2) 0 :=
      ContDiffAt.comp (g := β) (0 : Parameters d) (by simpa using hβ_om)
        (contDiffAt_snd.comp (0 : Parameters d) ((paramEquiv d).contDiff (n := ω)).contDiffAt)
    exact AnalyticAt.eventuallyEq_of_iteratedFDeriv (hPrat_om ⟨0, hr0⟩).analyticAt hβ_om_z.analyticAt
      (hdens.iteratedFDeriv_eq ((hPrat_om ⟨0, hr0⟩).of_le (by simp)) (hβ_om_z.of_le (by simp)) (by
        filter_upwards [hψ_ev, hinp_eq] with z ⟨_, hph⟩ hinp hzE
        ext i
        have hc := (hpq_spec ⟨0, hr0⟩ (true, i) (ψ z) (hES_sub z hzE).1).2
        change MvPolynomial.eval (inp z) (p_pol ⟨0, hr0⟩ (true, i)) / MvPolynomial.eval (inp z) (q_pol ⟨0, hr0⟩ (true, i)) = _
        rw [hinp, ← hc]; simp [coord, ψ, hph]))
  have hX0_eq : ∀ j : Fin r, X_rat j 0 = X_act j j.2.le 0 := fun j => ((hrat_eq_act_ES j).self_of_nhds h0_ES).1
  have hP0_eq : ∀ j : Fin r, P_rat j 0 = P_act j j.2.le 0 := fun j => ((hrat_eq_act_ES j).self_of_nhds h0_ES).2
  have hXact_on : ∀ j (hj : j ≤ r), ∀ᶠ z in 𝓝 (0 : Parameters d), μ (X_act j hj z - o) = 1 := by
    intro j hj
    filter_upwards [hψ_ev, hψ_sm.continuousAt.eventually (hB_ev j hj)] with z ⟨hout, _⟩ hBj
    have hmem : (B_fn j hj (ψ z)).1 ∈ frontier Ω := by rw [← (hBj hout).1]; exact (hBj hout).2.1
    rwa [hfrΩ] at hmem
  have hPact_on : ∀ j (hj : j ≤ r), ∀ᶠ z in 𝓝 (0 : Parameters d), H (P_act j hj z) = 1 := by
    intro j hj
    filter_upwards [hψ_ev, hψ_sm.continuousAt.eventually (hB_ev j hj)] with z ⟨hout, _⟩ hBj
    have hv1 : F (B_fn j hj (ψ z)).2 = 1 := by rw [← (hBj hout).1]; exact (hBj hout).2.2.1
    exact (hFH _ hv1).1
  -- Step 4: Submersion condition at 0 by dimension count on Parameters d.
  have hsubm : ∀ j : Fin r,
      (fderiv ℝ μ (X_rat j 0 - o)).ker ≤ (fderiv ℝ (fun z => X_rat j z - o) 0).range ∧
      (fderiv ℝ (H : V d → ℝ) (P_rat j 0)).ker ≤ (fderiv ℝ (P_rat j) 0).range := by
    intro j
    have hX0_μ1 : μ (X_act j j.2.le 0 - o) = 1 := (hXact_on j j.2.le).self_of_nhds
    have hP0_H1 : H (P_act j j.2.le 0) = 1 := (hPact_on j j.2.le).self_of_nhds
    have hX0_ne : X_act j j.2.le 0 - o ≠ 0 := fun h0 => by rw [h0, hμ.zero] at hX0_μ1; norm_num at hX0_μ1
    have hP0_ne : P_act j j.2.le 0 ≠ 0 := unit_ne_zero hP0_H1
    have hX_ker : ∀ v, fderiv ℝ μ (X_act j j.2.le 0 - o) (fderiv ℝ (X_act j j.2.le) 0 v) = 0 := by
      intro v
      have hchain : HasFDerivAt (fun z => μ (X_act j j.2.le z - o))
          ((fderiv ℝ μ (X_act j j.2.le 0 - o)).comp (fderiv ℝ (X_act j j.2.le) 0 - 0)) 0 :=
        ((hμ.smooth _ hX0_ne).differentiableAt (by simp)).hasFDerivAt.comp 0
          (((hXact_sm j j.2.le).differentiableAt (by simp)).hasFDerivAt.fun_sub (hasFDerivAt_const o 0))
      have hce : (fun z => μ (X_act j j.2.le z - o)) =ᶠ[𝓝 (0 : Parameters d)] fun _ => (1 : ℝ) := hXact_on j j.2.le
      have h0 : fderiv ℝ (fun z => μ (X_act j j.2.le z - o)) 0 = 0 := by rw [hce.fderiv_eq, fderiv_const_apply]
      have := congrArg (fun T => T v) (hchain.fderiv.symm.trans h0)
      simpa [ContinuousLinearMap.comp_apply] using this
    have hP_ker : ∀ v, fderiv ℝ (H : V d → ℝ) (P_act j j.2.le 0) (fderiv ℝ (P_act j j.2.le) 0 v) = 0 := by
      intro v
      have hchain : HasFDerivAt (fun z => H (P_act j j.2.le z))
          ((fderiv ℝ (H : V d → ℝ) (P_act j j.2.le 0)).comp (fderiv ℝ (P_act j j.2.le) 0)) 0 :=
        ((hH.2.2 _ hP0_ne).1.differentiableAt (by simp)).hasFDerivAt.comp 0
          ((hPact_sm j j.2.le).differentiableAt (by simp)).hasFDerivAt
      have hce : (fun z => H (P_act j j.2.le z)) =ᶠ[𝓝 (0 : Parameters d)] fun _ => (1 : ℝ) := hPact_on j j.2.le
      have h0 : fderiv ℝ (fun z => H (P_act j j.2.le z)) 0 = 0 := by rw [hce.fderiv_eq, fderiv_const_apply]
      have := congrArg (fun T => T v) (hchain.fderiv.symm.trans h0)
      simpa [ContinuousLinearMap.comp_apply] using this
    have hpair_inj : Injective (fun v : Parameters d =>
        (fderiv ℝ (X_act j j.2.le) 0 v, fderiv ℝ (P_act j j.2.le) 0 v)) := by
      let t_j := (billiard F Ω)^[j.1] s₁
      obtain ⟨C_fn, hC_sm, _, hC_ev⟩ := iterate_billiard_smooth_near hF hΩ (Chord.shifted_regular hs₁_reg j.1) (r - j.1) (Nat.sub_le r j.1)
      have hB_t : B_fn j j.2.le (ψ 0) = t_j := hB_at0 j j.2.le
      have hret_ES : ∀ᶠ z in 𝓝 (0 : Parameters d), z ∈ E_S → C_fn (B_fn j j.2.le (ψ z)) = ψ z := by
        have hcontB : Tendsto (fun z => B_fn j j.2.le (ψ z)) (𝓝 0) (𝓝 t_j) :=
          ((hB_sm j j.2.le).self_of_nhds.continuousAt.comp (f := ψ) hψ_sm.continuousAt).tendsto.mono_right
            (by dsimp only [Function.comp_def]; rw [hB_t])
        filter_upwards [hψ_ev, hψ_sm.continuousAt.eventually (hB_ev j j.2.le), hcontB.eventually hC_ev]
          with z ⟨hout, _⟩ hBj hCj hzE
        have ⟨hBj_eq, hBj_out⟩ := hBj hout
        have hC_eq : (billiard F Ω)^[r - j.1] (B_fn j j.2.le (ψ z)) = C_fn (B_fn j j.2.le (ψ z)) :=
          (hCj (hBj_eq ▸ hBj_out)).1
        rw [← hC_eq, ← hBj_eq, ← iterate_add_apply, Nat.sub_add_cancel j.2.le]
        exact (hSr_reg (ψ z) (hES_sub z hzE)).2.1
      have hC_at : ContDiffAt ℝ ∞ C_fn (B_fn j j.2.le (ψ 0)) := by rw [hB_t]; exact hC_sm.self_of_nhds
      have hCB_sm : ContDiffAt ℝ ∞ (fun z => C_fn (B_fn j j.2.le (ψ z))) 0 :=
        hC_at.comp 0 ((hB_sm j j.2.le).self_of_nhds.comp 0 hψ_sm)
      have hfd_CB : fderiv ℝ (fun z => C_fn (B_fn j j.2.le (ψ z))) 0 = fderiv ℝ ψ 0 := by
        have h1 := hdens.fderiv_eq_zero ((hCB_sm.sub hψ_sm).differentiableAt (by simp))
          (hret_ES.mono fun _ h hz => sub_eq_zero.mpr (h hz))
        rw [fderiv_fun_sub (hCB_sm.differentiableAt (by simp)) (hψ_sm.differentiableAt (by simp))] at h1
        exact sub_eq_zero.mp h1
      have hB_recon : (fun z => B_fn j j.2.le (ψ z)) =ᶠ[𝓝 (0 : Parameters d)]
          fun z => (X_act j j.2.le z, momVector H (P_act j j.2.le z)) := by
        filter_upwards [hψ_ev, hψ_sm.continuousAt.eventually (hB_ev j j.2.le)] with z ⟨hout, _⟩ hBj
        have hv1 : F (B_fn j j.2.le (ψ z)).2 = 1 := by rw [← (hBj hout).1]; exact (hBj hout).2.2.1
        exact Prod.ext rfl (Chord.momentum_inverse hF hH hFH hv1).1.symm
      intro v₁ v₂ heq
      have hX_eq := congrArg Prod.fst heq
      have hP_eq := congrArg Prod.snd heq
      have hB_fd_eq : fderiv ℝ (fun z => B_fn j j.2.le (ψ z)) 0 v₁ = fderiv ℝ (fun z => B_fn j j.2.le (ψ z)) 0 v₂ := by
        rw [hB_recon.fderiv_eq]
        have hfd1 := ((hXact_sm j j.2.le).differentiableAt (by simp)).hasFDerivAt
        have hfd2 : HasFDerivAt (fun z => momVector H (P_act j j.2.le z)) _ 0 :=
          ((Chord.mom_smooth hH hP0_ne).differentiableAt (by simp)).hasFDerivAt.comp
            (0 : Parameters d) ((hPact_sm j j.2.le).differentiableAt (by simp)).hasFDerivAt
        have hfdp : HasFDerivAt (fun z => (X_act j j.2.le z, momVector H (P_act j j.2.le z))) _ 0 := hfd1.prodMk hfd2
        rw [hfdp.fderiv]
        exact Prod.ext hX_eq (by dsimp only at hP_eq; change (fderiv ℝ (momVector H) (P_act j j.2.le 0)) (fderiv ℝ (P_act j j.2.le) 0 v₁) =
          (fderiv ℝ (momVector H) (P_act j j.2.le 0)) (fderiv ℝ (P_act j j.2.le) 0 v₂); rw [hP_eq])
      have hCB_fd_eq : fderiv ℝ (fun z => C_fn (B_fn j j.2.le (ψ z))) 0 v₁ =
          fderiv ℝ (fun z => C_fn (B_fn j j.2.le (ψ z))) 0 v₂ := by
        have hchain : HasFDerivAt (fun z => C_fn (B_fn j j.2.le (ψ z))) _ 0 :=
          (hC_at.differentiableAt (by simp)).hasFDerivAt.comp
            (0 : Parameters d) (((hB_sm j j.2.le).self_of_nhds.comp 0 hψ_sm).differentiableAt (by simp)).hasFDerivAt
        rw [hchain.fderiv]
        change fderiv ℝ C_fn (B_fn j j.2.le (ψ 0)) (fderiv ℝ (fun z => B_fn j j.2.le (ψ z)) 0 v₁) =
          fderiv ℝ C_fn (B_fn j j.2.le (ψ 0)) (fderiv ℝ (fun z => B_fn j j.2.le (ψ z)) 0 v₂)
        rw [hB_fd_eq]
      rw [hfd_CB] at hCB_fd_eq
      exact hψ_inj hCB_fd_eq
    let Kμ := (fderiv ℝ μ (X_act j j.2.le 0 - o)).ker
    let KH := (fderiv ℝ (H : V d → ℝ) (P_act j j.2.le 0)).ker
    let L : Parameters d →ₗ[ℝ] (Kμ × KH) :=
      { toFun := fun v => (⟨fderiv ℝ (X_act j j.2.le) 0 v, hX_ker v⟩, ⟨fderiv ℝ (P_act j j.2.le) 0 v, hP_ker v⟩)
        map_add' := fun _ _ => by ext <;> simp
        map_smul' := fun _ _ => by ext <;> simp }
    have hL_inj : Injective L := fun _ _ heq =>
      hpair_inj (Prod.ext (congrArg (fun p : Kμ × KH => p.1.1) heq) (congrArg (fun p : Kμ × KH => p.2.1) heq))
    have hrank_ker : ∀ (T : V d →L[ℝ] ℝ), T ≠ 0 → Module.finrank ℝ T.ker = d - 1 := by
      intro T hT
      obtain ⟨w, hw⟩ : ∃ w, T w ≠ 0 := by by_contra h; push Not at h; exact hT (ContinuousLinearMap.ext h)
      have hsurj : Surjective T := fun c => ⟨(c / T w) • w, by simp [div_mul_cancel₀ _ hw]⟩
      have hrn := LinearMap.finrank_range_add_finrank_ker T.toLinearMap
      have hrg : Module.finrank ℝ (LinearMap.range T.toLinearMap) = 1 := by
        rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self]
      have hVd : Module.finrank ℝ (V d) = d := by simp
      change Module.finrank ℝ (LinearMap.ker T.toLinearMap) = d - 1; omega
    have hrank_Kμ : Module.finrank ℝ Kμ = d - 1 := hrank_ker _ fun h0 => by
      have he := PosHom.euler hμ.hom hμ.smooth hX0_ne; rw [h0, zero_apply] at he; linarith
    have hrank_KH : Module.finrank ℝ KH = d - 1 := hrank_ker _ fun h0 => by
      have he := PosHom.euler hH_sg.hom hH_sg.smooth hP0_ne; rw [h0, zero_apply] at he; linarith
    have hdim_eq : Module.finrank ℝ (Parameters d) = Module.finrank ℝ (Kμ × KH) := by
      rw [Module.finrank_prod, hrank_Kμ, hrank_KH, Module.finrank_fin_fun]; omega
    have hL_surj : Surjective L := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim_eq).mp hL_inj
    have hfd_Xrat : fderiv ℝ (fun z => X_rat j z - o) 0 = fderiv ℝ (X_act j j.2.le) 0 := by
      have h1 : fderiv ℝ (fun z => X_rat j z - o) 0 = fderiv ℝ (X_rat j) 0 := by
        simpa using (((hXrat_om j).differentiableAt (by simp)).hasFDerivAt.fun_sub (hasFDerivAt_const o 0)).fderiv
      rw [h1]; apply ContinuousLinearMap.ext; intro v
      simpa [iteratedFDeriv_one_apply] using congrArg (fun M => M (fun _ : Fin 1 => v)) (hX_jet j 1)
    have hfd_Prat : fderiv ℝ (P_rat j) 0 = fderiv ℝ (P_act j j.2.le) 0 := by
      apply ContinuousLinearMap.ext; intro v
      simpa [iteratedFDeriv_one_apply] using congrArg (fun M => M (fun _ : Fin 1 => v)) (hP_jet j 1)
    exact ⟨fun w hw => by
        rw [hX0_eq j] at hw; obtain ⟨v, hv⟩ := hL_surj (⟨w, hw⟩, 0)
        exact ⟨v, by change fderiv ℝ (fun z => X_rat j z - o) 0 v = w; rw [hfd_Xrat]; exact congrArg (fun p : Kμ × KH => p.1.1) hv⟩,
      fun w hw => by
        rw [hP0_eq j] at hw; obtain ⟨v, hv⟩ := hL_surj (0, ⟨w, hw⟩)
        exact ⟨v, by change fderiv ℝ (P_rat j) 0 v = w; rw [hfd_Prat]; exact congrArg (fun p : Kμ × KH => p.2.1) hv⟩⟩
  -- Step 5: Extract real-analytic radial gauge germs and glue into `(Ω', F', H')`.
  have hg_ex : ∀ j : Fin r, ∃ (g : V d → ℝ) (ρ : ℝ), 0 < ρ ∧
      ContDiffAt ℝ ω g (‖X_rat j 0 - o‖⁻¹ • (X_rat j 0 - o)) ∧
      (∀ y ∈ Metric.ball (‖X_rat j 0 - o‖⁻¹ • (X_rat j 0 - o)) ρ, ContDiffAt ℝ ∞ g y) ∧
      (∀ᶠ x in 𝓝 (‖X_rat j 0 - o‖⁻¹ • (X_rat j 0 - o)), ∀ a : ℝ, 0 < a → g (a • x) = a * g x) ∧
      (∀ k, iteratedFDeriv ℝ k g (‖X_rat j 0 - o‖⁻¹ • (X_rat j 0 - o)) =
        iteratedFDeriv ℝ k μ (‖X_rat j 0 - o‖⁻¹ • (X_rat j 0 - o))) ∧
      (∀ᶠ z in 𝓝 (0 : Parameters d), g (X_rat j z - o) = 1) := by
    intro j
    have hjet_sub : ∀ k, iteratedFDeriv ℝ k (fun z => X_rat j z - o) 0 =
        iteratedFDeriv ℝ k (fun z => X_act j j.2.le z - o) 0 := fun k => by
      change iteratedFDeriv ℝ k (X_rat j - fun _ => o) 0 = iteratedFDeriv ℝ k (X_act j j.2.le - fun _ => o) 0
      rw [iteratedFDeriv_sub_at k ((hXrat_om j).of_le (by simp : (k : ℕ∞ω) ≤ ω)) contDiffAt_const,
        iteratedFDeriv_sub_at k ((hXact_sm j j.2.le).of_le (by simp : (k : ℕ∞ω) ≤ ∞)) contDiffAt_const, hX_jet j k]
    exact extract_radial_gauge (Z := fun z => X_rat j z - o) (Z_act := fun z => X_act j j.2.le z - o)
      hd hμ ((hXrat_om j).sub contDiffAt_const) ((hXact_sm j j.2.le).sub contDiffAt_const)
      (by rw [hX0_eq j]; exact (hXact_on j j.2.le).self_of_nhds) (hXact_on j j.2.le) hjet_sub (hsubm j).1
  choose g_germ ρ_g hρg_pos hg_om hg_sm hg_hom hg_jet hg_on using hg_ex
  have hh_ex : ∀ j : Fin r, ∃ (h : V d → ℝ) (σ : ℝ), 0 < σ ∧
      ContDiffAt ℝ ω h (‖P_rat j 0‖⁻¹ • P_rat j 0) ∧
      (∀ y ∈ Metric.ball (‖P_rat j 0‖⁻¹ • P_rat j 0) σ, ContDiffAt ℝ ∞ h y) ∧
      (∀ᶠ x in 𝓝 (‖P_rat j 0‖⁻¹ • P_rat j 0), ∀ a : ℝ, 0 < a → h (a • x) = a * h x) ∧
      (∀ k, iteratedFDeriv ℝ k h (‖P_rat j 0‖⁻¹ • P_rat j 0) =
        iteratedFDeriv ℝ k (H : V d → ℝ) (‖P_rat j 0‖⁻¹ • P_rat j 0)) ∧
      (∀ᶠ z in 𝓝 (0 : Parameters d), h (P_rat j z) = 1) := fun j =>
    extract_radial_gauge (Z := P_rat j) (Z_act := P_act j j.2.le) hd hH_sg (hPrat_om j) (hPact_sm j j.2.le)
      (by rw [hP0_eq j]; exact (hPact_on j j.2.le).self_of_nhds) (hPact_on j j.2.le) (hP_jet j) (hsubm j).2
  choose h_germ σ_h hσh_pos hh_om hh_sm hh_hom hh_jet hh_on using hh_ex
  have hX0_nz : ∀ j : Fin r, X_rat j 0 - o ≠ 0 := fun j h0 => by
    have h1 : μ (X_rat j 0 - o) = 1 := by rw [hX0_eq j]; exact (hXact_on j j.2.le).self_of_nhds
    rw [h0, hμ.zero] at h1; norm_num at h1
  have hP0_nz : ∀ j : Fin r, P_rat j 0 ≠ 0 := fun j h0 => by
    have h1 : H (P_rat j 0) = 1 := by rw [hP0_eq j]; exact (hPact_on j j.2.le).self_of_nhds
    rw [h0, map_zero] at h1; norm_num at h1
  let u_dir : Fin r → V d := fun j => ‖X_rat j 0 - o‖⁻¹ • (X_rat j 0 - o)
  let v_dir : Fin r → V d := fun j => ‖P_rat j 0‖⁻¹ • P_rat j 0
  have hu_norm : ∀ j : Fin r, ‖u_dir j‖ = 1 := fun j => by
    simp [u_dir, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hX0_nz j))]
  have hv_norm : ∀ j : Fin r, ‖v_dir j‖ = 1 := fun j => by
    simp [v_dir, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hP0_nz j))]
  obtain ⟨μ', hμ', hμ'_near, _⟩ :=
    dedup_cone_glue_strong hd r hμ u_dir hu_norm g_germ ρ_g hρg_pos hg_om hg_sm hg_hom hg_jet 0 one_pos
  obtain ⟨H', hH', hH'_near, _⟩ :=
    dedup_cone_glue_symmetric hd r hH v_dir hv_norm h_germ σ_h hσh_pos hh_om hh_sm hh_hom hh_jet 0 one_pos
  obtain ⟨F', hF', hdualF', hF'H', hH'F'⟩ := dual_of_dual hd hH'
  have hH'_sg : StrongGauge (H' : V d → ℝ) := strongGauge_of_smoothNorm hH'
  have hμ'_eq_g : ∀ j : Fin r, μ' =ᶠ[𝓝 (X_rat j 0 - o)] g_germ j := fun j =>
    eventuallyEq_of_hom_unit (hX0_nz j) hμ'.hom (hg_hom j) (hμ'_near j)
  have hH'_eq_h : ∀ j : Fin r, (H' : V d → ℝ) =ᶠ[𝓝 (P_rat j 0)] h_germ j := fun j =>
    eventuallyEq_of_hom_unit (hP0_nz j) hH'_sg.hom (hh_hom j) (hH'_near j)
  have hg_om_X0 : ∀ j : Fin r, ContDiffAt ℝ ω (g_germ j) (X_rat j 0 - o) := fun j =>
    contDiffAt_omega_of_hom_unit (hX0_nz j) (hg_om j) (hg_hom j)
  have hh_om_P0 : ∀ j : Fin r, ContDiffAt ℝ ω (h_germ j) (P_rat j 0) := fun j =>
    contDiffAt_omega_of_hom_unit (hP0_nz j) (hh_om j) (hh_hom j)
  have hg_jet_X0 : ∀ j : Fin r, ∀ k, iteratedFDeriv ℝ k (g_germ j) (X_rat j 0 - o) = iteratedFDeriv ℝ k μ (X_rat j 0 - o) :=
    fun j => iteratedFDeriv_eq_of_hom_unit (hX0_nz j)
      (hμ.smooth (u_dir j) (by intro h0; have := hu_norm j; simp [h0] at this))
      ((hg_om j).of_le (by simp)) hμ.hom (hg_hom j) (hg_jet j)
  have hh_jet_P0 : ∀ j : Fin r, ∀ k, iteratedFDeriv ℝ k (h_germ j) (P_rat j 0) = iteratedFDeriv ℝ k (H : V d → ℝ) (P_rat j 0) :=
    fun j => iteratedFDeriv_eq_of_hom_unit (hP0_nz j)
      (hH_sg.smooth (v_dir j) (by intro h0; have := hv_norm j; simp [h0] at this))
      ((hh_om j).of_le (by simp)) hH_sg.hom (hh_hom j) (hh_jet j)
  -- Step 6: Verify exact billiard Step F' Ω' near 0 using `analytic_flight_of_jets` & `analytic_refl_of_jets`.
  let toVec := (InnerProductSpace.toDual ℝ (V d)).symm
  let V_rat : Fin r → Parameters d → V d := fun j z => toVec (fderiv ℝ (h_germ j) (P_rat j z))
  let N_rat : Fin r → Parameters d → V d := fun j z => toVec (fderiv ℝ (g_germ j) (X_rat j z - o))
  let N_act : (j : ℕ) → (j ≤ r) → Parameters d → V d := fun j hj z => toVec (fderiv ℝ μ (X_act j hj z - o))
  have hVrat_om : ∀ j : Fin r, ContDiffAt ℝ ω (V_rat j) 0 := fun j =>
    (toVec.contDiff (n := ω)).contDiffAt.comp 0 (((hh_om_P0 j).fderiv_right (by simp)).comp 0 (hPrat_om j))
  have hNrat_om : ∀ j : Fin r, ContDiffAt ℝ ω (N_rat j) 0 := fun j =>
    (toVec.contDiff (n := ω)).contDiffAt.comp 0 (((hg_om_X0 j).fderiv_right (by simp)).comp 0 ((hXrat_om j).sub contDiffAt_const))
  let nxt : Fin r → Fin r := fun j => if h : j.1 + 1 < r then ⟨j.1 + 1, h⟩ else ⟨0, hr0⟩
  have hXnext_jet : ∀ j : Fin r, ∀ k, iteratedFDeriv ℝ k (X_rat (nxt j)) 0 = iteratedFDeriv ℝ k (X_act (j.1 + 1) j.2) 0 := by
    intro j k; by_cases h : j.1 + 1 < r
    · simp only [nxt, dite_eq_left h]; exact hX_jet ⟨j.1 + 1, h⟩ k
    · have heq : j.1 + 1 = r := by omega
      simp only [nxt, dite_eq_right h]
      have hXeq : X_act (j.1 + 1) j.2 = X_act r le_rfl := by rcases j with ⟨m, hm⟩; dsimp only at heq ⊢; subst heq; rfl
      rw [hXeq]; exact hXr_jet k
  have hPnext_jet : ∀ j : Fin r, ∀ k, iteratedFDeriv ℝ k (P_rat (nxt j)) 0 = iteratedFDeriv ℝ k (P_act (j.1 + 1) j.2) 0 := by
    intro j k; by_cases h : j.1 + 1 < r
    · simp only [nxt, dite_eq_left h]; exact hP_jet ⟨j.1 + 1, h⟩ k
    · have heq : j.1 + 1 = r := by omega
      simp only [nxt, dite_eq_right h]
      have hPeq : P_act (j.1 + 1) j.2 = P_act r le_rfl := by rcases j with ⟨m, hm⟩; dsimp only at heq ⊢; subst heq; rfl
      rw [hPeq]; exact hPr_jet k
  have hX0_nxt : ∀ j : Fin r, X_rat (nxt j) 0 = X_act (j.1 + 1) j.2 0 := fun j => by
    simpa [iteratedFDeriv_zero_apply] using congrArg (fun M => M Fin.elim0) (hXnext_jet j 0)
  have hV_jet : ∀ j : Fin r, ∀ k, iteratedFDeriv ℝ k (V_rat j) 0 = iteratedFDeriv ℝ k (V_act j j.2.le) 0 := by
    intro j k
    have hVact_eq : V_act j j.2.le =ᶠ[𝓝 (0 : Parameters d)] fun z => toVec (fderiv ℝ (H : V d → ℝ) (P_act j j.2.le z)) := by
      filter_upwards [hψ_ev, hψ_sm.continuousAt.eventually (hB_ev j j.2.le)] with z ⟨hout, _⟩ hBj
      have hv1 : F (B_fn j j.2.le (ψ z)).2 = 1 := by rw [← (hBj hout).1]; exact (hBj hout).2.2.1
      exact (Chord.momentum_inverse hF hH hFH hv1).1.symm
    rw [(hVact_eq.iteratedFDeriv ℝ k).eq_of_nhds]
    exact jet_grad_match (hP0_eq j) ((hh_om_P0 j).of_le (by simp)) (hH_sg.smooth _ (hP0_nz j))
      ((hPrat_om j).of_le (by simp)) (hPact_sm j j.2.le) (hh_jet_P0 j) (hP_jet j) k
  have hNnext_jet : ∀ j : Fin r, ∀ k, iteratedFDeriv ℝ k (N_rat (nxt j)) 0 = iteratedFDeriv ℝ k (N_act (j.1 + 1) j.2) 0 := by
    intro j k
    have hXsub_jet : ∀ m, iteratedFDeriv ℝ m (fun z => X_rat (nxt j) z - o) 0 =
        iteratedFDeriv ℝ m (fun z => X_act (j.1 + 1) j.2 z - o) 0 := fun m => by
      change iteratedFDeriv ℝ m (X_rat (nxt j) - fun _ => o) 0 = iteratedFDeriv ℝ m (X_act (j.1 + 1) j.2 - fun _ => o) 0
      rw [iteratedFDeriv_sub_at m ((hXrat_om (nxt j)).of_le (by simp : (m : ℕ∞ω) ≤ ω)) contDiffAt_const,
        iteratedFDeriv_sub_at m ((hXact_sm (j.1 + 1) j.2).of_le (by simp : (m : ℕ∞ω) ≤ ∞)) contDiffAt_const,
        hXnext_jet j m]
    exact jet_grad_match (by rw [hX0_nxt j]) ((hg_om_X0 (nxt j)).of_le (by simp)) (hμ.smooth _ (hX0_nz (nxt j)))
      (((hXrat_om (nxt j)).of_le (by simp)).sub contDiffAt_const) ((hXact_sm (j.1 + 1) j.2).sub contDiffAt_const)
      (hg_jet_X0 (nxt j)) hXsub_jet k
  have hstep_act : ∀ j : Fin r, ∀ᶠ z in 𝓝 (0 : Parameters d),
      Step F Ω (B_fn j j.2.le (ψ z)) (B_fn (j.1 + 1) j.2 (ψ z)) := by
    intro j
    have hstep0 : Step F Ω ((billiard F Ω)^[j.1] s₁) ((billiard F Ω)^[j.1 + 1] s₁) := by
      obtain ⟨u, hu, _⟩ := hs₁_reg.2.2.2 j.1 j.2
      rwa [show (billiard F Ω)^[j.1 + 1] s₁ = u by rw [iterate_succ_apply']; exact hu.map_eq hF hΩ.1.2.2.1]
    obtain ⟨Bstep, _, _, hBstep_ev⟩ := V3.step_smooth_near hF hΩ hstep0
    have hcontB : Tendsto (fun z => B_fn j j.2.le (ψ z)) (𝓝 0) (𝓝 ((billiard F Ω)^[j.1] s₁)) :=
      ((hB_sm j j.2.le).self_of_nhds.continuousAt.comp (f := ψ) hψ_sm.continuousAt).tendsto.mono_right
        (by dsimp only [Function.comp_def]; rw [hB_at0 j j.2.le])
    filter_upwards [hψ_ev, hψ_sm.continuousAt.eventually (hB_ev j j.2.le),
      hψ_sm.continuousAt.eventually (hB_ev (j.1 + 1) j.2), hcontB.eventually hBstep_ev]
      with z ⟨hout, _⟩ hBj hBj1 hBs
    have hst : Step F Ω (B_fn j j.2.le (ψ z)) (Bstep (B_fn j j.2.le (ψ z))) :=
      (hBs ((hBj hout).1 ▸ (hBj hout).2)).1
    have hmap : B_fn (j.1 + 1) j.2 (ψ z) = Bstep (B_fn j j.2.le (ψ z)) := by
      rw [← (hBj1 hout).1, iterate_succ_apply', (hBj hout).1]; exact hst.map_eq hF hΩ.1.2.2.1
    rwa [hmap]
  have hflight_rat : ∀ j : Fin r, ∀ᶠ z in 𝓝 (0 : Parameters d),
      0 < inner ℝ (X_rat (nxt j) z - X_rat j z) (P_rat j z) ∧
      X_rat (nxt j) z = X_rat j z + inner ℝ (X_rat (nxt j) z - X_rat j z) (P_rat j z) • V_rat j z := by
    intro j
    apply analytic_flight_of_jets (hXrat_om j) (hXrat_om (nxt j)) (hPrat_om j) (hVrat_om j)
      (hXact_sm j j.2.le) (hXact_sm (j.1 + 1) j.2) (hPact_sm j j.2.le) (hVact_sm j j.2.le)
      (hX_jet j) (hXnext_jet j) (hP_jet j) (hV_jet j)
    filter_upwards [hstep_act j] with z hst
    obtain ⟨t, ht, hxt, _⟩ := hst.2.1.2
    refine ⟨t, ht, ?_, ?_⟩
    · change (B_fn (j.1 + 1) j.2 (ψ z)).1 - (B_fn j j.2.le (ψ z)).1 = t • (B_fn j j.2.le (ψ z)).2
      rw [hxt, add_sub_cancel_left]
    · rw [real_inner_comm]
      have hpv : inner ℝ (P_act j j.2.le z) (V_act j j.2.le z) = momentum F (B_fn j j.2.le (ψ z)).2 (B_fn j j.2.le (ψ z)).2 := by
        simp [P_act, V_act, momVector]
      rw [hpv, hF.euler (unit_ne_zero hst.1.2.1), hst.1.2.1]
  have hrefl_rat : ∀ j : Fin r, ∀ᶠ z in 𝓝 (0 : Parameters d),
      ∃ c : ℝ, P_rat (nxt j) z - P_rat j z = c • N_rat (nxt j) z := by
    intro j
    have hN0_ne : N_rat (nxt j) 0 ≠ 0 := by
      have h1 : fderiv ℝ (g_germ (nxt j)) (X_rat (nxt j) 0 - o) = fderiv ℝ μ (X_rat (nxt j) 0 - o) := by
        apply ContinuousLinearMap.ext; intro v
        simpa [iteratedFDeriv_one_apply] using congrArg (fun M => M (fun _ : Fin 1 => v)) (hg_jet_X0 (nxt j) 1)
      intro h0
      have hfd0 : fderiv ℝ μ (X_rat (nxt j) 0 - o) = 0 := by
        rw [← h1]; exact toVec.injective (by simpa [N_rat] using h0)
      have he := PosHom.euler hμ.hom hμ.smooth (hX0_nz (nxt j))
      have hμ1 : μ (X_rat (nxt j) 0 - o) = 1 := by rw [hX0_eq (nxt j)]; exact (hXact_on (nxt j) (nxt j).2.le).self_of_nhds
      rw [hfd0, zero_apply] at he; linarith
    have hNact_sm : ContDiffAt ℝ ∞ (N_act (j.1 + 1) j.2) 0 :=
      toVec.contDiff.contDiffAt.comp 0
        (((hX0_nxt j ▸ hμ.smooth _ (hX0_nz (nxt j))).fderiv_right (by simp)).comp 0 ((hXact_sm (j.1 + 1) j.2).sub contDiffAt_const))
    apply analytic_refl_of_jets (hPrat_om j) (hPrat_om (nxt j)) (hNrat_om (nxt j))
      (hPact_sm j j.2.le) (hPact_sm (j.1 + 1) j.2) hNact_sm hN0_ne (hP_jet j) (hPnext_jet j) (hNnext_jet j)
    filter_upwards [hstep_act j, hXact_on (j.1 + 1) j.2] with z hst hμ1
    have hx_ne : X_act (j.1 + 1) j.2 z - o ≠ 0 := fun h0 => by rw [h0, hμ.zero] at hμ1; norm_num at hμ1
    have hN_nz : N_act (j.1 + 1) j.2 z ≠ 0 := fun h0 => by
      have he := PosHom.euler hμ.hom hμ.smooth hx_ne
      have hfd0 : fderiv ℝ μ (X_act (j.1 + 1) j.2 z - o) = 0 := toVec.injective (by simpa [N_act] using h0)
      rw [hfd0, zero_apply] at he; linarith
    refine ⟨hN_nz, fun T hT => ?_⟩
    obtain ⟨gd, hgd, _, _, htan⟩ := hst.2.2.2
    have hdef_μ : Defining Ω (X_act (j.1 + 1) j.2 z) (fun y => μ (y - o) - 1) := by
      rw [hΩ_eq]; exact (hμ.defining hμ1).1
    have hfd_μ_eq : fderiv ℝ (fun y => μ (y - o) - 1) (X_act (j.1 + 1) j.2 z) T = 0 := by
      have hchain := (((hμ.smooth _ hx_ne).differentiableAt (by simp)).hasFDerivAt.comp
        (X_act (j.1 + 1) j.2 z) ((hasFDerivAt_id _).fun_sub (hasFDerivAt_const o _))).fun_sub (hasFDerivAt_const (1 : ℝ) _)
      rw [show fderiv ℝ (fun y => μ (y - o) - 1) (X_act (j.1 + 1) j.2 z) = fderiv ℝ μ (X_act (j.1 + 1) j.2 z - o) by
        simpa using hchain.fderiv]
      simpa [N_act, toVec] using hT
    have hgdT : fderiv ℝ gd (X_act (j.1 + 1) j.2 z) T = 0 := defining_ker_eq hdef_μ hgd hfd_μ_eq
    have hmom_eq := htan T hgdT
    rw [inner_sub_left]
    have h1 : inner ℝ (P_act (j.1 + 1) j.2 z) T = momentum F (B_fn (j.1 + 1) j.2 (ψ z)).2 T := by simp [P_act, momVector]
    have h2 : inner ℝ (P_act j j.2.le z) T = momentum F (B_fn j j.2.le (ψ z)).2 T := by simp [P_act, momVector]
    rw [h1, h2, hmom_eq, sub_self]
  -- Strict departure & incoming signs at 0 via `strongGauge_fderiv_neg_of_chord`:
  have hV0_eq : ∀ j : Fin r, V_rat j 0 = V_act j j.2.le 0 := fun j => by
    simpa [iteratedFDeriv_zero_apply] using congrArg (fun M => M Fin.elim0) (hV_jet j 0)
  have hdep0_all : ∀ j : Fin r, fderiv ℝ (g_germ j) (X_rat j 0 - o) (V_rat j 0) < 0 := by
    intro j
    have hfd_eq : fderiv ℝ (g_germ j) (X_rat j 0 - o) = fderiv ℝ μ (X_act j j.2.le 0 - o) := by
      rw [← hX0_eq j]; apply ContinuousLinearMap.ext; intro v
      simpa [iteratedFDeriv_one_apply] using congrArg (fun M => M (fun _ : Fin 1 => v)) (hg_jet_X0 j 1)
    rw [hfd_eq, hV0_eq j]
    have hst0 := (hstep_act j).self_of_nhds
    obtain ⟨t, ht, _, hin⟩ := hst0.2.1.2
    exact strongGauge_fderiv_neg_of_chord hμ (hXact_on j j.2.le).self_of_nhds (unit_ne_zero hst0.1.2.1) ht
      (fun s hs => by have := hin s hs; rwa [hΩ_eq] at this)
  have hinc0_all : ∀ j : Fin r, 0 < fderiv ℝ (g_germ (nxt j)) (X_rat (nxt j) 0 - o) (V_rat j 0) := by
    intro j
    have hfd_eq : fderiv ℝ (g_germ (nxt j)) (X_rat (nxt j) 0 - o) = fderiv ℝ μ (X_act (j.1 + 1) j.2 0 - o) := by
      rw [← hX0_nxt j]; apply ContinuousLinearMap.ext; intro v
      simpa [iteratedFDeriv_one_apply] using congrArg (fun M => M (fun _ : Fin 1 => v)) (hg_jet_X0 (nxt j) 1)
    rw [hfd_eq, hV0_eq j]
    have hst0 := (hstep_act j).self_of_nhds
    obtain ⟨t, ht, hxt, hin⟩ := hst0.2.1.2
    have hneg := strongGauge_fderiv_neg_of_chord hμ (hXact_on (j.1 + 1) j.2).self_of_nhds
      (neg_ne_zero.mpr (unit_ne_zero hst0.1.2.1)) ht fun s hs => by
        have hpt : X_act (j.1 + 1) j.2 0 + s • (-V_act j j.2.le 0) =
            X_act j j.2.le 0 + (t - s) • V_act j j.2.le 0 := by
          change (B_fn (j.1 + 1) j.2 (ψ 0)).1 + s • -(B_fn j j.2.le (ψ 0)).2 =
            (B_fn j j.2.le (ψ 0)).1 + (t - s) • (B_fn j j.2.le (ψ 0)).2
          rw [hxt]; module
        rw [hpt]
        have := hin (t - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩
        rwa [hΩ_eq] at this
    rw [map_neg] at hneg; linarith
  -- Assemble `hpoly_ev`, `hq_nz`, `hγ_on_μ'`, `hβ_on_H'` and close via `theorem_4_glued`!
  let Ω' := StrongGauge.body μ' o
  have hΩ'_dom : Domain Ω' := hμ'.body_domain hd o
  have hpoly_ev : ∀ᶠ z in 𝓝 (0 : Parameters d),
      (∀ j : Fin r,
        Step F' Ω' (X_rat j z, V_rat j z) (X_rat (nxt j) z, V_rat (nxt j) z) ∧
        momVector F' (V_rat j z) = P_rat j z ∧
        (X_rat j z, V_rat j z) ∈ outgoing F' Ω') ∧
      (∀ j : Fin r, 0 < j.1 → (X_rat j z, V_rat j z) ≠ (X_rat ⟨0, hr0⟩ z, V_rat ⟨0, hr0⟩ z)) := by
    refine Filter.Eventually.and ?_ ?_
    · rw [eventually_all]; intro j
      have hcontXj : Tendsto (fun z => X_rat j z - o) (𝓝 0) (𝓝 (X_rat j 0 - o)) :=
        ((hXrat_om j).continuousAt.sub continuousAt_const).tendsto
      have hcontXnj : Tendsto (fun z => X_rat (nxt j) z - o) (𝓝 0) (𝓝 (X_rat (nxt j) 0 - o)) :=
        ((hXrat_om (nxt j)).continuousAt.sub continuousAt_const).tendsto
      have hcontPj : Tendsto (P_rat j) (𝓝 0) (𝓝 (P_rat j 0)) := (hPrat_om j).continuousAt.tendsto
      have hcontPnj : Tendsto (P_rat (nxt j)) (𝓝 0) (𝓝 (P_rat (nxt j) 0)) := (hPrat_om (nxt j)).continuousAt.tendsto
      have hdep_c : ContinuousAt (fun z => fderiv ℝ (g_germ j) (X_rat j z - o) (V_rat j z)) 0 :=
        ((((hg_om_X0 j).fderiv_right (by simp)).comp 0 ((hXrat_om j).sub contDiffAt_const)).continuousAt).clm_apply (hVrat_om j).continuousAt
      have hinc_c : ContinuousAt (fun z => fderiv ℝ (g_germ (nxt j)) (X_rat (nxt j) z - o) (V_rat j z)) 0 :=
        ((((hg_om_X0 (nxt j)).fderiv_right (by simp)).comp 0 ((hXrat_om (nxt j)).sub contDiffAt_const)).continuousAt).clm_apply (hVrat_om j).continuousAt
      have hdepn_c : ContinuousAt (fun z => fderiv ℝ (g_germ (nxt j)) (X_rat (nxt j) z - o) (V_rat (nxt j) z)) 0 :=
        ((((hg_om_X0 (nxt j)).fderiv_right (by simp)).comp 0 ((hXrat_om (nxt j)).sub contDiffAt_const)).continuousAt).clm_apply (hVrat_om (nxt j)).continuousAt
      filter_upwards [hg_on j, hg_on (nxt j), hh_on j, hh_on (nxt j),
        hcontXj.eventually (eventually_eventually_nhds.mpr (hμ'_eq_g j)),
        hcontXnj.eventually (eventually_eventually_nhds.mpr (hμ'_eq_g (nxt j))),
        hcontPj.eventually (eventually_eventually_nhds.mpr (hH'_eq_h j)),
        hcontPnj.eventually (eventually_eventually_nhds.mpr (hH'_eq_h (nxt j))),
        hflight_rat j, hrefl_rat j,
        hdep_c.eventually (gt_mem_nhds (hdep0_all j)),
        hinc_c.eventually (lt_mem_nhds (hinc0_all j)),
        hdepn_c.eventually (gt_mem_nhds (hdep0_all (nxt j)))]
        with z hgj hgnj hhj hhnj hμg hμgn hHh hHhn ⟨ht_pos, hfl_eq⟩ ⟨c_refl, hrefl_eq⟩ hdep hinc hdep_n
      have hμ'1 : μ' (X_rat j z - o) = 1 := by rw [hμg.self_of_nhds]; exact hgj
      have hμ'n1 : μ' (X_rat (nxt j) z - o) = 1 := by rw [hμgn.self_of_nhds]; exact hgnj
      have hH'1 : H' (P_rat j z) = 1 := by rw [hHh.self_of_nhds]; exact hhj
      have hH'n1 : H' (P_rat (nxt j) z) = 1 := by rw [hHhn.self_of_nhds]; exact hhnj
      have hVj_eq : V_rat j z = momVector H' (P_rat j z) := by
        dsimp only [V_rat, momVector, momentum]; rw [Filter.EventuallyEq.fderiv_eq hHh]
      have hVnj_eq : V_rat (nxt j) z = momVector H' (P_rat (nxt j) z) := by
        dsimp only [V_rat, momVector, momentum]; rw [Filter.EventuallyEq.fderiv_eq hHhn]
      have hF'V : F' (V_rat j z) = 1 := by rw [hVj_eq]; exact (hH'F' _ hH'1).1
      have hF'Vn : F' (V_rat (nxt j) z) = 1 := by rw [hVnj_eq]; exact (hH'F' _ hH'n1).1
      have hmom_Vj : momVector F' (V_rat j z) = P_rat j z := by
        rw [hVj_eq]; change toVec (momentum F' (momVector H' (P_rat j z))) = P_rat j z
        rw [(hH'F' _ hH'1).2]; exact (InnerProductSpace.toDual ℝ (V d)).symm_apply_apply _
      have hmom_Vnj : momVector F' (V_rat (nxt j) z) = P_rat (nxt j) z := by
        rw [hVnj_eq]; change toVec (momentum F' (momVector H' (P_rat (nxt j) z))) = P_rat (nxt j) z
        rw [(hH'F' _ hH'n1).2]; exact (InnerProductSpace.toDual ℝ (V d)).symm_apply_apply _
      have hdef_j : Defining Ω' (X_rat j z) (fun y => μ' (y - o) - 1) := (hμ'.defining hμ'1).1
      have hdef_nj : Defining Ω' (X_rat (nxt j) z) (fun y => μ' (y - o) - 1) := (hμ'.defining hμ'n1).1
      have hfd_j_eq : fderiv ℝ (fun y => μ' (y - o) - 1) (X_rat j z) = fderiv ℝ (g_germ j) (X_rat j z - o) := by
        have hnz : X_rat j z - o ≠ 0 := fun h0 => by rw [h0, hμ'.zero] at hμ'1; norm_num at hμ'1
        have hchain := (((hμ'.smooth _ hnz).differentiableAt (by simp)).hasFDerivAt.comp
          (X_rat j z) ((hasFDerivAt_id _).fun_sub (hasFDerivAt_const o _))).fun_sub (hasFDerivAt_const (1 : ℝ) _)
        rw [show fderiv ℝ (fun y => μ' (y - o) - 1) (X_rat j z) = fderiv ℝ μ' (X_rat j z - o) by simpa using hchain.fderiv]
        exact Filter.EventuallyEq.fderiv_eq hμg
      have hfd_nj_eq : fderiv ℝ (fun y => μ' (y - o) - 1) (X_rat (nxt j) z) = fderiv ℝ (g_germ (nxt j)) (X_rat (nxt j) z - o) := by
        have hnz : X_rat (nxt j) z - o ≠ 0 := fun h0 => by rw [h0, hμ'.zero] at hμ'n1; norm_num at hμ'n1
        have hchain := (((hμ'.smooth _ hnz).differentiableAt (by simp)).hasFDerivAt.comp
          (X_rat (nxt j) z) ((hasFDerivAt_id _).fun_sub (hasFDerivAt_const o _))).fun_sub (hasFDerivAt_const (1 : ℝ) _)
        rw [show fderiv ℝ (fun y => μ' (y - o) - 1) (X_rat (nxt j) z) = fderiv ℝ μ' (X_rat (nxt j) z - o) by simpa using hchain.fderiv]
        exact Filter.EventuallyEq.fderiv_eq hμgn
      have hout_j : (X_rat j z, V_rat j z) ∈ outgoing F' Ω' :=
        ⟨hμ'.frontier_of_val hμ'1, hF'V, fun y => μ' (y - o) - 1, hdef_j, by rwa [hfd_j_eq]⟩
      have hff : FirstFlight Ω' (X_rat j z) (V_rat j z) (X_rat (nxt j) z) := by
        rw [hfl_eq]
        exact convex_firstFlight hΩ'_dom.1.2.2.1 hΩ'_dom.2 hdef_j (by rwa [hfd_j_eq]) ht_pos
          (by rw [← hfl_eq]; exact hμ'.frontier_of_val hμ'n1)
      have href : Reflects F' Ω' (X_rat (nxt j) z) (V_rat j z) (V_rat (nxt j) z) := by
        refine ⟨fun y => μ' (y - o) - 1, hdef_nj, by rwa [hfd_nj_eq], by rwa [hfd_nj_eq], fun T hT => ?_⟩
        rw [hfd_nj_eq] at hT
        have hNT : inner ℝ (N_rat (nxt j) z) T = 0 := by simpa [N_rat, toVec] using hT
        have hmom1 : momentum F' (V_rat j z) T = inner ℝ (P_rat j z) T := by rw [← hmom_Vj]; simp [momVector]
        have hmom2 : momentum F' (V_rat (nxt j) z) T = inner ℝ (P_rat (nxt j) z) T := by rw [← hmom_Vnj]; simp [momVector]
        rw [hmom1, hmom2]
        have hsub : inner ℝ (P_rat (nxt j) z - P_rat j z) T = 0 := by rw [hrefl_eq, real_inner_smul_left, hNT, mul_zero]
        rw [inner_sub_left] at hsub; linarith
      exact ⟨⟨hout_j, hff, hF'Vn, href⟩, hmom_Vj, hout_j⟩
    · rw [eventually_all]; intro j
      by_cases hj0 : 0 < j.1
      · have hne0 : (X_rat j 0, V_rat j 0) ≠ (X_rat ⟨0, hr0⟩ 0, V_rat ⟨0, hr0⟩ 0) := by
          rw [hX0_eq j, hX0_eq ⟨0, hr0⟩, hV0_eq j, hV0_eq ⟨0, hr0⟩]
          have heq1 : (X_act j j.2.le 0, V_act j j.2.le 0) = (billiard F Ω)^[j.1] s₁ := by simpa [X_act, V_act] using hB_at0 j j.2.le
          have heq0 : (X_act 0 (Nat.zero_le r) 0, V_act 0 (Nat.zero_le r) 0) = s₁ := by simpa [X_act, V_act] using hB_at0 0 (Nat.zero_le r)
          rw [heq1, heq0]
          intro hper_j
          have hle := IsPeriodicPt.minimalPeriod_le hj0 hper_j
          rw [hs₁_reg.2.2.1] at hle; exact not_lt_of_ge hle j.2
        have hc : ContinuousAt (fun z => (X_rat j z, V_rat j z) - (X_rat ⟨0, hr0⟩ z, V_rat ⟨0, hr0⟩ z)) 0 :=
          ((hXrat_om j).continuousAt.prodMk (hVrat_om j).continuousAt).sub
            ((hXrat_om ⟨0, hr0⟩).continuousAt.prodMk (hVrat_om ⟨0, hr0⟩).continuousAt)
        filter_upwards [hc.eventually_ne (sub_ne_zero.mpr hne0)] with z hz _
        exact sub_ne_zero.mp hz
      · exact Eventually.of_forall fun _ h => (hj0 h).elim
  have hq_nz_ev : ∀ᶠ z in 𝓝 (0 : Parameters d), ∀ j : Fin r, ∀ c : Vars d, MvPolynomial.eval (inp z) (q_pol j c) ≠ 0 := by
    rw [eventually_all]; intro j; rw [eventually_all]; intro c
    exact (hEval_om (q_pol j c)).continuousAt.eventually_ne (hq_nz0 j c)
  have hγ_on_μ' : ∀ᶠ u in 𝓝 (0 : Fin (d - 1) → ℝ), μ' (γ u - o) = 1 := by
    have h1 : Tendsto (fun u : Fin (d - 1) → ℝ => (paramEquiv d).symm (u, 0)) (𝓝 0) (𝓝 0) :=
      (((paramEquiv d).symm.continuous.comp (continuous_id.prodMk continuous_const)).tendsto 0).mono_right (by simp)
    have hcontX0 : Tendsto (fun z => X_rat ⟨0, hr0⟩ z - o) (𝓝 0) (𝓝 (X_rat ⟨0, hr0⟩ 0 - o)) :=
      ((hXrat_om ⟨0, hr0⟩).continuousAt.sub continuousAt_const).tendsto
    filter_upwards [h1.eventually ((hXrat0_eq_γ.and (hg_on ⟨0, hr0⟩)).and (hcontX0.eventually (hμ'_eq_g ⟨0, hr0⟩)))]
      with u ⟨⟨hXγ, hg1⟩, hμg⟩
    have hu_eq : (paramEquiv d ((paramEquiv d).symm (u, 0))).1 = u := by simp
    rw [← hu_eq, ← hXγ, hμg]; exact hg1
  have hβ_on_H' : ∀ᶠ w in 𝓝 (0 : Fin (d - 1) → ℝ), H' (β w) = 1 := by
    have h1 : Tendsto (fun w : Fin (d - 1) → ℝ => (paramEquiv d).symm (0, w)) (𝓝 0) (𝓝 0) :=
      (((paramEquiv d).symm.continuous.comp (continuous_const.prodMk continuous_id)).tendsto 0).mono_right (by simp)
    have hcontP0 : Tendsto (P_rat ⟨0, hr0⟩) (𝓝 0) (𝓝 (P_rat ⟨0, hr0⟩ 0)) := (hPrat_om ⟨0, hr0⟩).continuousAt.tendsto
    filter_upwards [h1.eventually ((hPrat0_eq_β.and (hh_on ⟨0, hr0⟩)).and (hcontP0.eventually (hH'_eq_h ⟨0, hr0⟩)))]
      with w ⟨⟨hPβ, hh1⟩, hHh⟩
    have hw_eq : (paramEquiv d ((paramEquiv d).symm (0, w))).2 = w := by simp
    rw [← hw_eq, ← hPβ, hHh]; exact hh1
  exact theorem_4_glued hd hr0 hF' hH' hdualF' hF'H' hμ' hA hB
    (hγ_om.of_le (by simp)) (hβ_om.of_le (by simp)) hγ_inj hβ_inj
    hγ_in hγ_inv hβ_in hβ_inv p_pol q_pol X_rat P_rat V_rat
    (fun _ _ _ => rfl) (fun _ _ _ => rfl) hq_nz_ev hXrat0_eq_γ hPrat0_eq_β hγ_on_μ' hβ_on_H' hpoly_ev

end MinkowskiBilliard.V4
