module

public import MinkowskiBilliardLean.V4.Prop2Poly
public import MinkowskiBilliardLean.V4.AnalyticODEExist

/-! Real-analytic parametric ODE flows, Frobenius commuting 2D jet surface, and extraction
of six real-analytic 1D contact graph arcs realizing any feasible 4-jet `z₀` of `eqsProp2`
and `ineqsProp2`. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function Classical
open scoped ContDiff Matrix unitInterval

namespace MinkowskiBilliard.V4

open V3 V3.Planar V3.AnalyticODE

/-! ### Part 1: Parametric real-analytic ODE flow `exists_analytic_flow` -/

private def constPathCLM (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    E →L[ℝ] Path E :=
  LinearMap.mkContinuous
    { toFun := fun z => ContinuousMap.const unitInterval z
      map_add' := fun _ _ => by ext s; rfl
      map_smul' := fun _ _ => by ext s; rfl }
    1 (fun z => by
      rw [one_mul]
      exact (ContinuousMap.norm_le _ (norm_nonneg z)).2 fun _ => le_rfl)

private lemma const_of_hasDerivAt_zero_on_ball {f : ℝ → ℝ} {r : ℝ} (hr : 0 < r)
    (hd : ∀ x ∈ Metric.ball (0 : ℝ) r, HasDerivAt f 0 x) :
    ∀ x ∈ Metric.ball (0 : ℝ) r, f x = f 0 := by
  intro x hx
  exact Convex.is_const_of_fderivWithin_eq_zero (𝕜 := ℝ) (f := f) (convex_ball (0 : ℝ) r)
    (fun y hy => (hd y hy).differentiableAt.differentiableWithinAt)
    (fun y hy => by
      rw [(hd y hy).hasFDerivAt.hasFDerivWithinAt.fderivWithin (Metric.isOpen_ball.uniqueDiffOn y hy)]
      ext; simp)
    hx (Metric.mem_ball_self hr)

/-- Parametric real-analytic ODE existence: if `F : E → E` is real analytic at `y₀`, then there is
a real-analytic flow `Φ : ℝ × E → E` near `(0, y₀)` with `Φ (0, z) = z` and
`∂_t Φ (t, z) = F (Φ (t, z))` near `(0, y₀)`. -/
theorem exists_analytic_flow {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {F : E → E} {y₀ : E} (hF : AnalyticAt ℝ F y₀) :
    ∃ Φ : ℝ × E → E,
      AnalyticAt ℝ Φ (0, y₀) ∧
      (∀ᶠ z in 𝓝 y₀, Φ (0, z) = z) ∧
      (∀ᶠ p in 𝓝 ((0 : ℝ), y₀), HasDerivAt (fun s => Φ (s, p.2)) (F (Φ p)) p.1) := by
  obtain ⟨G, hG, hGe⟩ := superposition (x := y₀) hF
  let cP : E →L[ℝ] Path E := constPathCLM E
  let K : E × Path E → Path E := fun q => primitive (G (cP q.1 + q.2))
  have hK : AnalyticAt ℝ K (0, 0) := by
    have hcP : AnalyticAt ℝ (fun q : E × Path E => cP q.1) (0, 0) :=
      (cP.analyticAt (0 : E)).comp (f := Prod.fst) analyticAt_fst
    have hadd : AnalyticAt ℝ (fun q : E × Path E => cP q.1 + q.2) (0, 0) :=
      hcP.add analyticAt_snd
    have hG0 : AnalyticAt ℝ G (cP (0 : E) + (0 : Path E)) := by simpa [map_zero] using hG
    exact (primitive.analyticAt _).comp (hG0.comp (f := fun q : E × Path E => cP q.1 + q.2) hadd)
  let H : (ℝ × E) × Path E → Path E := fun p => K (p.1.2, p.2) - K (0, 0)
  let T : (ℝ × E) × Path E → (ℝ × E) × Path E := fun p => (p.1, p.2 - p.1.1 • H p)
  let IdE := ContinuousLinearEquiv.refl ℝ ((ℝ × E) × Path E)
  have hh : AnalyticAt ℝ H 0 := by
    have hpair : AnalyticAt ℝ (fun p : (ℝ × E) × Path E => (p.1.2, p.2)) 0 :=
      (analyticAt_snd.comp (f := Prod.fst) analyticAt_fst).prod analyticAt_snd
    exact (hK.comp (f := fun p : (ℝ × E) × Path E => (p.1.2, p.2)) hpair).sub analyticAt_const
  have ha : AnalyticAt ℝ T 0 :=
    analyticAt_fst.prod (analyticAt_snd.sub ((analyticAt_fst.comp (f := Prod.fst) analyticAt_fst).smul hh))
  have hd : HasFDerivAt T IdE.toContinuousLinearMap 0 := by
    have hf1 : HasFDerivAt (fun p : (ℝ × E) × Path E => p.1.1)
        ((ContinuousLinearMap.fst ℝ ℝ E).comp (ContinuousLinearMap.fst ℝ (ℝ × E) (Path E))) 0 :=
      (hasFDerivAt_fst (𝕜 := ℝ)).comp 0 (hasFDerivAt_fst (𝕜 := ℝ))
    have ht := (hasFDerivAt_fst (𝕜 := ℝ)).prodMk
      (hasFDerivAt_snd.sub (hf1.smul hh.differentiableAt.hasFDerivAt))
    convert ht using 1
    ext v <;> simp [IdE, H]
  have ht : HasStrictFDerivAt T IdE.toContinuousLinearMap 0 := hd.fderiv ▸ ha.hasStrictFDerivAt
  let R := ht.toOpenPartialHomeomorph T
  have h0 : (0 : (ℝ × E) × Path E) ∈ R.source := ht.mem_toOpenPartialHomeomorph_source
  obtain ⟨pS, hpS⟩ := ha
  have hi0 : AnalyticAt ℝ R.symm (R 0) := by
    apply (R.hasFPowerSeriesAt_symm h0 hpS (i := IdE) _).analyticAt
    exact (continuousMultilinearCurryFin1 ℝ ((ℝ × E) × Path E) ((ℝ × E) × Path E)).eq_symm_apply.mpr
      (hpS.hasFDerivAt.unique hd)
  have hz : R 0 = (((0 : ℝ), (0 : E)), (0 : ℝ) • K (0, 0)) := by
    change T 0 = _; ext <;> simp [T]
  have hi : AnalyticAt ℝ R.symm (((0 : ℝ), (0 : E)), (0 : ℝ) • K (0, 0)) := hz ▸ hi0
  let w : ℝ × E → Path E := fun q => (R.symm (q, q.1 • K (0, 0))).2
  have hw_an : AnalyticAt ℝ w (0, 0) :=
    analyticAt_snd.comp (hi.comp (f := fun q : ℝ × E => (q, q.1 • K (0, 0)))
      (analyticAt_id.prod (analyticAt_fst.smul analyticAt_const)))
  have hw0 : w (0, 0) = 0 := by
    have hL : R.symm (R 0) = 0 := R.left_inv h0
    simpa [w, hz] using congrArg Prod.snd hL
  have hw_cont : Tendsto w (𝓝 ((0 : ℝ), (0 : E))) (𝓝 0) := by
    simpa [hw0] using hw_an.continuousAt.tendsto
  have hfixed : ∀ᶠ q in 𝓝 ((0 : ℝ), (0 : E)), w q = q.1 • K (q.2, w q) := by
    have hpair : Tendsto (fun q : ℝ × E => (q, q.1 • K (0, 0))) (𝓝 ((0 : ℝ), (0 : E))) (𝓝 (R 0)) := by
      rw [hz]; exact tendsto_id.prodMk_nhds (continuous_fst.continuousAt.tendsto.smul tendsto_const_nhds)
    filter_upwards [hpair.eventually (R.open_target.mem_nhds (R.map_source h0))] with q hq_mem
    have hright : T (R.symm (q, q.1 • K (0, 0))) = (q, q.1 • K (0, 0)) := R.right_inv hq_mem
    have hfst : (R.symm (q, q.1 • K (0, 0))).1 = q := congrArg Prod.fst hright
    have hsnd : w q - (R.symm (q, q.1 • K (0, 0))).1.1 • (K ((R.symm (q, q.1 • K (0, 0))).1.2, w q) - K (0, 0)) =
        q.1 • K (0, 0) := congrArg Prod.snd hright
    rw [hfst, smul_sub] at hsnd
    have h1 : w q - q.1 • K (q.2, w q) + q.1 • K (0, 0) = 0 + q.1 • K (0, 0) := by
      rw [zero_add]; rwa [sub_sub_eq_add_sub, add_sub_right_comm] at hsnd
    exact sub_eq_zero.mp (add_right_cancel h1)
  let ev1 : Path E →L[ℝ] E := ContinuousMap.evalCLM ℝ (1 : unitInterval)
  let Φ : ℝ × E → E := fun p => p.2 + ev1 (w (p.1, p.2 - y₀))
  have hΦ_an : AnalyticAt ℝ Φ (0, y₀) := by
    have hsub : AnalyticAt ℝ (fun p : ℝ × E => (p.1, p.2 - y₀)) (0, y₀) :=
      analyticAt_fst.prod (analyticAt_snd.sub analyticAt_const)
    have hw_y0 : AnalyticAt ℝ w ((0 : ℝ), y₀ - y₀) := by simpa [sub_self] using hw_an
    have hw_comp : AnalyticAt ℝ (fun p : ℝ × E => w (p.1, p.2 - y₀)) (0, y₀) :=
      show AnalyticAt ℝ (w ∘ fun p : ℝ × E => (p.1, p.2 - y₀)) (0, y₀) from
        AnalyticAt.comp (g := w) (f := fun p : ℝ × E => (p.1, p.2 - y₀)) hw_y0 hsub
    exact analyticAt_snd.add
      (show AnalyticAt ℝ (ev1 ∘ fun p : ℝ × E => w (p.1, p.2 - y₀)) (0, y₀) from
        AnalyticAt.comp (g := ev1) (f := fun p : ℝ × E => w (p.1, p.2 - y₀)) (ev1.analyticAt _) hw_comp)
  obtain ⟨r_src, hr_src, hball_src⟩ := Metric.mem_nhds_iff.mp (R.open_source.mem_nhds h0)
  obtain ⟨r_G, hr_G, hball_G⟩ := Metric.mem_nhds_iff.mp hGe
  let r_w : ℝ := min r_src (r_G / 2)
  have hr_w : 0 < r_w := lt_min hr_src (half_pos hr_G)
  obtain ⟨δ₀, hδ₀, hball_q⟩ := Metric.mem_nhds_iff.mp
    ((hfixed.and (hw_cont.eventually (Metric.ball_mem_nhds 0 hr_w))).and
      (Metric.ball_mem_nhds ((0 : ℝ), (0 : E)) hr_w))
  have hΦ0 : ∀ᶠ z in 𝓝 y₀, Φ (0, z) = z := by
    filter_upwards [Metric.ball_mem_nhds y₀ hδ₀] with z hz
    have hq_mem : ((0 : ℝ), z - y₀) ∈ Metric.ball ((0 : ℝ), (0 : E)) δ₀ := by
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
      refine ⟨by simpa using hδ₀, ?_⟩
      simpa [dist_eq_norm] using Metric.mem_ball.mp hz
    have hfix := (hball_q hq_mem).1.1
    simp only [zero_smul] at hfix
    simp [Φ, ev1, hfix]
  have hscale : ∀ t d, (t, d) ∈ Metric.ball ((0 : ℝ), (0 : E)) δ₀ → ∀ a : unitInterval,
      w (t, d) a = w (t * a.1, d) 1 := by
    intro t d htd a
    have ⟨⟨hfix_t, hwt_rw⟩, htd_rw⟩ := hball_q htd
    have hta_mem : (t * a.1, d) ∈ Metric.ball ((0 : ℝ), (0 : E)) δ₀ := by
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff] at htd ⊢
      refine ⟨?_, htd.2⟩
      rw [Real.dist_eq, sub_zero, abs_mul, abs_of_nonneg a.2.1]
      exact (mul_le_of_le_one_right (abs_nonneg t) a.2.2).trans_lt (by simpa [Real.dist_eq] using htd.1)
    have ⟨⟨hfix_ta, hwta_rw⟩, hta_rw⟩ := hball_q hta_mem
    let mul_a : unitInterval → unitInterval := fun s =>
      ⟨a.1 * s.1, mul_nonneg a.2.1 s.2.1, (mul_le_of_le_one_right a.2.1 s.2.2).trans a.2.2⟩
    have hmul_cont : Continuous mul_a :=
      (continuous_const.mul continuous_subtype_val).subtype_mk _
    let p_a : Path E := (w (t, d)).comp ⟨mul_a, hmul_cont⟩
    have hpa_norm : ‖p_a‖ < r_w := by
      have hwt_lt : ‖w (t, d)‖ < r_w := mem_ball_zero_iff.mp hwt_rw
      have hle : ‖p_a‖ ≤ ‖w (t, d)‖ :=
        (ContinuousMap.norm_le _ (norm_nonneg _)).2 fun s => ContinuousMap.norm_coe_le_norm (w (t, d)) (mul_a s)
      exact hle.trans_lt hwt_lt
    have hd_norm : ‖d‖ < r_w := by
      have := mem_ball_zero_iff.mp htd_rw
      rw [Prod.norm_def, max_lt_iff] at this
      exact this.2
    have hcP_add (q : Path E) (hq : ‖q‖ < r_w) : cP d + q ∈ Metric.ball (0 : Path E) r_G := by
      rw [mem_ball_zero_iff]
      calc ‖cP d + q‖ ≤ ‖cP d‖ + ‖q‖ := norm_add_le _ _
        _ ≤ ‖d‖ + ‖q‖ := by
          gcongr; exact (ContinuousMap.norm_le _ (norm_nonneg d)).2 fun _ => le_rfl
        _ < r_w + r_w := add_lt_add hd_norm hq
        _ ≤ r_G / 2 + r_G / 2 := add_le_add (min_le_right _ _) (min_le_right _ _)
        _ = r_G := add_halves r_G
    have hwt_G : ∀ s : unitInterval, G (cP d + w (t, d)) s = F (y₀ + d + w (t, d) s) := fun s => by
      have h := hball_G (hcP_add (w (t, d)) (mem_ball_zero_iff.mp hwt_rw)) s
      simpa [cP, constPathCLM, add_assoc] using h
    have hpa_G : ∀ s : unitInterval, G (cP d + p_a) s = F (y₀ + d + p_a s) := fun s => by
      have h := hball_G (hcP_add p_a hpa_norm) s
      simpa [cP, constPathCLM, add_assoc] using h
    have hpa_fix : p_a = (t * a.1) • K (d, p_a) := by
      ext s
      change w (t, d) (mul_a s) = (t * a.1) • ∫ u in (0 : ℝ)..s.1, V3.AnalyticODE.extend (G (cP d + p_a)) u
      have h1 : w (t, d) (mul_a s) = t • ∫ r in (0 : ℝ)..(a.1 * s.1), V3.AnalyticODE.extend (G (cP d + w (t, d))) r :=
        congrArg (fun g : Path E => g (mul_a s)) hfix_t
      rw [h1]
      by_cases ha0 : a.1 = 0
      · simp [ha0]
      · have hch : ∫ r in (0 : ℝ)..(a.1 * s.1), V3.AnalyticODE.extend (G (cP d + w (t, d))) r =
            a.1 • ∫ u in (0 : ℝ)..s.1, V3.AnalyticODE.extend (G (cP d + w (t, d))) (a.1 * u) := by
          have hsub := intervalIntegral.integral_comp_mul_left
            (f := V3.AnalyticODE.extend (G (cP d + w (t, d)))) (a := (0 : ℝ)) (b := s.1) (c := a.1) ha0
          simp only [mul_zero] at hsub
          calc ∫ r in (0 : ℝ)..(a.1 * s.1), V3.AnalyticODE.extend (G (cP d + w (t, d))) r
              = a.1 • (a.1⁻¹ • ∫ r in (0 : ℝ)..(a.1 * s.1), V3.AnalyticODE.extend (G (cP d + w (t, d))) r) :=
                (smul_inv_smul₀ ha0 _).symm
            _ = a.1 • ∫ u in (0 : ℝ)..s.1, V3.AnalyticODE.extend (G (cP d + w (t, d))) (a.1 * u) := by rw [← hsub]
        rw [hch, smul_smul]
        congr 1
        apply intervalIntegral.integral_congr
        intro u hu
        rw [Set.uIcc_of_le s.2.1] at hu
        have hu_mem : u ∈ Set.Icc (0 : ℝ) 1 := ⟨hu.1, hu.2.trans s.2.2⟩
        have hau_mem : a.1 * u ∈ Set.Icc (0 : ℝ) 1 :=
          ⟨mul_nonneg a.2.1 hu_mem.1, (mul_le_of_le_one_right a.2.1 hu_mem.2).trans a.2.2⟩
        have h_eq1 : V3.AnalyticODE.extend (G (cP d + w (t, d))) (a.1 * u) = G (cP d + w (t, d)) ⟨a.1 * u, hau_mem⟩ := by
          simp [V3.AnalyticODE.extend, Set.projIcc_of_mem zero_le_one hau_mem]
        have h_eq2 : V3.AnalyticODE.extend (G (cP d + p_a)) u = G (cP d + p_a) ⟨u, hu_mem⟩ := by
          simp [V3.AnalyticODE.extend, Set.projIcc_of_mem zero_le_one hu_mem]
        change V3.AnalyticODE.extend (G (cP d + w (t, d))) (a.1 * u) = V3.AnalyticODE.extend (G (cP d + p_a)) u
        rw [h_eq1, h_eq2, hwt_G, hpa_G]
        rfl
    have hmem1 : ((t * a.1, d), p_a) ∈ R.source := by
      apply hball_src
      rw [mem_ball_zero_iff, Prod.norm_def, max_lt_iff]
      exact ⟨(mem_ball_zero_iff.mp hta_rw).trans_le (min_le_left _ _), hpa_norm.trans_le (min_le_left _ _)⟩
    have hmem2 : ((t * a.1, d), w (t * a.1, d)) ∈ R.source := by
      apply hball_src
      rw [mem_ball_zero_iff, Prod.norm_def, max_lt_iff]
      exact ⟨(mem_ball_zero_iff.mp hta_rw).trans_le (min_le_left _ _),
        (mem_ball_zero_iff.mp hwta_rw).trans_le (min_le_left _ _)⟩
    have hT_eq : R ((t * a.1, d), p_a) = R ((t * a.1, d), w (t * a.1, d)) := by
      change T ((t * a.1, d), p_a) = T ((t * a.1, d), w (t * a.1, d))
      refine Prod.ext rfl ?_
      dsimp only [T, H]
      rw [smul_sub, smul_sub, ← hpa_fix, ← hfix_ta, sub_sub_cancel, sub_sub_cancel]
    have hpeq : p_a = w (t * a.1, d) := congrArg Prod.snd (R.injOn hmem1 hmem2 hT_eq)
    simpa [p_a, mul_a] using congrArg (fun g : Path E => g 1) hpeq
  have hΦ_ode : ∀ᶠ p in 𝓝 ((0 : ℝ), y₀), HasDerivAt (fun s => Φ (s, p.2)) (F (Φ p)) p.1 := by
    have hF_cont : ∀ᶠ x in 𝓝 y₀, ContinuousAt F x :=
      hF.eventually_analyticAt.mono fun _ hx => hx.continuousAt
    have hΦ_cont_all : ∀ᶠ p in 𝓝 ((0 : ℝ), y₀), ContinuousAt (fun s => F (Φ (s, p.2))) p.1 := by
      have h1 : Tendsto Φ (𝓝 ((0 : ℝ), y₀)) (𝓝 y₀) := by
        have h0' : Φ (0, y₀) = y₀ := hΦ0.self_of_nhds
        simpa [h0'] using hΦ_an.continuousAt.tendsto
      filter_upwards [h1.eventually hF_cont, hΦ_an.eventually_analyticAt] with p hFp hΦp
      have hline : ContinuousAt (fun s : ℝ => (s, p.2)) p.1 := continuousAt_id.prodMk continuousAt_const
      have hΦs : ContinuousAt (fun s : ℝ => Φ (s, p.2)) p.1 :=
        show ContinuousAt (Φ ∘ fun s : ℝ => (s, p.2)) p.1 from hΦp.continuousAt.comp hline
      have hFp' : ContinuousAt F ((fun s : ℝ => Φ (s, p.2)) p.1) := hFp
      exact show ContinuousAt (F ∘ fun s : ℝ => Φ (s, p.2)) p.1 from
        ContinuousAt.comp (g := F) (f := fun s : ℝ => Φ (s, p.2)) hFp' hΦs
    obtain ⟨δ₁, hδ₁, hball1⟩ := Metric.mem_nhds_iff.mp hΦ_cont_all
    let δ : ℝ := min δ₀ δ₁
    have hδ : 0 < δ := lt_min hδ₀ hδ₁
    filter_upwards [Metric.ball_mem_nhds ((0 : ℝ), y₀) hδ] with p hp
    have hdist_p : |p.1| < δ ∧ ‖p.2 - y₀‖ < δ := by
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff] at hp
      exact ⟨by simpa [Real.dist_eq] using hp.1, by simpa [dist_eq_norm] using hp.2⟩
    have hint : ∀ τ ∈ Metric.ball (0 : ℝ) δ, Φ (τ, p.2) = p.2 + ∫ u in (0 : ℝ)..τ, F (Φ (u, p.2)) := by
      intro τ hτ
      have hq_mem : (τ, p.2 - y₀) ∈ Metric.ball ((0 : ℝ), (0 : E)) δ₀ := by
        rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
        exact ⟨(Metric.mem_ball.mp hτ).trans_le (min_le_left _ _),
          by simpa [dist_eq_norm] using hdist_p.2.trans_le (min_le_left _ _)⟩
      have ⟨⟨hfix_τ, hwτ_rw⟩, htd_rw⟩ := hball_q hq_mem
      have hd_norm : ‖p.2 - y₀‖ < r_w := by
        have := mem_ball_zero_iff.mp htd_rw
        rw [Prod.norm_def, max_lt_iff] at this; exact this.2
      have hG_mem : cP (p.2 - y₀) + w (τ, p.2 - y₀) ∈ Metric.ball (0 : Path E) r_G := by
        rw [mem_ball_zero_iff]
        calc ‖cP (p.2 - y₀) + w (τ, p.2 - y₀)‖ ≤ ‖cP (p.2 - y₀)‖ + ‖w (τ, p.2 - y₀)‖ := norm_add_le _ _
          _ ≤ ‖p.2 - y₀‖ + ‖w (τ, p.2 - y₀)‖ := by
            gcongr; exact (ContinuousMap.norm_le _ (norm_nonneg _)).2 fun _ => le_rfl
          _ < r_w + r_w := add_lt_add hd_norm (mem_ball_zero_iff.mp hwτ_rw)
          _ ≤ r_G / 2 + r_G / 2 := add_le_add (min_le_right _ _) (min_le_right _ _)
          _ = r_G := add_halves r_G
      have hwτ_G : ∀ s : unitInterval, G (cP (p.2 - y₀) + w (τ, p.2 - y₀)) s = F (p.2 + w (τ, p.2 - y₀) s) := by
        intro s
        have h := hball_G hG_mem s
        simpa [cP, constPathCLM, ← add_assoc, add_sub_cancel] using h
      change p.2 + w (τ, p.2 - y₀) 1 = p.2 + ∫ u in (0 : ℝ)..τ, F (Φ (u, p.2))
      congr 1
      have h1 : w (τ, p.2 - y₀) 1 = τ • ∫ s in (0 : ℝ)..(1 : ℝ), V3.AnalyticODE.extend (G (cP (p.2 - y₀) + w (τ, p.2 - y₀))) s :=
        congrArg (fun g : Path E => g 1) hfix_τ
      rw [h1]
      by_cases hτ0 : τ = 0
      · simp [hτ0]
      · have hsub := intervalIntegral.integral_comp_mul_left
          (f := fun u => F (Φ (u, p.2))) (a := (0 : ℝ)) (b := (1 : ℝ)) (c := τ)
        simp only [mul_zero, mul_one] at hsub
        have h2 : ∫ s in (0 : ℝ)..(1 : ℝ), V3.AnalyticODE.extend (G (cP (p.2 - y₀) + w (τ, p.2 - y₀))) s =
            ∫ s in (0 : ℝ)..(1 : ℝ), F (Φ (τ * s, p.2)) := by
          apply intervalIntegral.integral_congr
          intro s hs
          rw [Set.uIcc_of_le zero_le_one] at hs
          have h_eq : V3.AnalyticODE.extend (G (cP (p.2 - y₀) + w (τ, p.2 - y₀))) s =
              G (cP (p.2 - y₀) + w (τ, p.2 - y₀)) ⟨s, hs⟩ := by
            simp [V3.AnalyticODE.extend, Set.projIcc_of_mem zero_le_one hs]
          change V3.AnalyticODE.extend (G (cP (p.2 - y₀) + w (τ, p.2 - y₀))) s = F (Φ (τ * s, p.2))
          rw [h_eq, hwτ_G, hscale τ (p.2 - y₀) hq_mem ⟨s, hs⟩]; rfl
        rw [h2, hsub hτ0, smul_inv_smul₀ hτ0]
    have hcont_on : ∀ u ∈ Metric.ball (0 : ℝ) δ, ContinuousAt (fun s => F (Φ (s, p.2))) u := by
      intro u hu
      have hu_mem : (u, p.2) ∈ Metric.ball ((0 : ℝ), y₀) δ₁ := by
        rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
        exact ⟨(Metric.mem_ball.mp hu).trans_le (min_le_right _ _),
          by simpa [dist_eq_norm] using hdist_p.2.trans_le (min_le_right _ _)⟩
      exact hball1 hu_mem
    have hp1_ball : p.1 ∈ Metric.ball (0 : ℝ) δ := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero]; exact hdist_p.1
    have hmeas : StronglyMeasurableAtFilter (fun u => F (Φ (u, p.2))) (𝓝 p.1) MeasureTheory.volume :=
      ContinuousOn.stronglyMeasurableAtFilter Metric.isOpen_ball
        (fun u hu => (hcont_on u hu).continuousWithinAt) p.1 hp1_ball
    have hint_f : IntervalIntegrable (fun u => F (Φ (u, p.2))) MeasureTheory.volume 0 p.1 := by
      apply ContinuousOn.intervalIntegrable
      intro u hu
      have hu_ball : u ∈ Metric.ball (0 : ℝ) δ := by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero]
        rw [Set.uIcc_comm] at hu
        have h1 : |u| ≤ |p.1| := by
          rcases le_total 0 p.1 with h0p | hp0
          · rw [Set.uIcc_of_ge h0p] at hu
            rw [abs_of_nonneg hu.1, abs_of_nonneg h0p]; exact hu.2
          · rw [Set.uIcc_of_le hp0] at hu
            rw [abs_of_nonpos hu.2, abs_of_nonpos hp0]; linarith [hu.1]
        exact h1.trans_lt hdist_p.1
      exact (hcont_on u hu_ball).continuousWithinAt
    have hftc : HasDerivAt (fun τ => p.2 + ∫ u in (0 : ℝ)..τ, F (Φ (u, p.2))) (F (Φ p)) p.1 :=
      (intervalIntegral.integral_hasDerivAt_right hint_f hmeas (hcont_on p.1 hp1_ball)).const_add p.2
    exact hftc.congr_of_eventuallyEq
      (Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hp1_ball) fun τ hτ => hint τ hτ)
  exact ⟨Φ, hΦ_an, hΦ0, hΦ_ode⟩

/-! ### Part 2: Analytic zero-Taylor uniqueness for linear ODEs `g' = M g` -/

/-- If `g : ℝ → Fin k → ℝ` is real analytic at `0`, satisfies `g 0 = 0`, and solves a smooth
homogeneous linear ODE `g'(t) = M(t) *ᵥ g(t)` near `0`, then `g` vanishes identically near `0`. -/
theorem analytic_zero_of_linear_ode {k : ℕ} {g : ℝ → Fin k → ℝ}
    {M : ℝ → Matrix (Fin k) (Fin k) ℝ}
    (hg : AnalyticAt ℝ g 0) (hM : ∀ i j, ContDiffAt ℝ ∞ (fun t => M t i j) 0)
    (hg0 : g 0 = 0)
    (hode : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt g (M t *ᵥ g t) t) :
    g =ᶠ[𝓝 (0 : ℝ)] 0 := by
  have hg_sm : ContDiffAt ℝ ∞ g 0 := hg.contDiffAt
  have hcoord_sm (j : Fin k) : ContDiffAt ℝ ∞ (fun t => g t j) 0 :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin k => ℝ) j).contDiff.contDiffAt.comp 0 hg_sm
  have hderiv_eq (i : Fin k) : deriv (fun t => g t i) =ᶠ[𝓝 (0 : ℝ)]
      fun t => ∑ j : Fin k, M t i j * g t j := by
    filter_upwards [hode] with t ht
    have h1 : deriv (fun s => g s i) t = (M t *ᵥ g t) i :=
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin k => ℝ) i).hasFDerivAt.comp_hasDerivAt t ht).deriv
    simpa [Matrix.mulVec, dotProduct] using h1
  have hall_zero : ∀ n : ℕ, ∀ i : Fin k, iteratedDeriv n (fun t => g t i) 0 = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      cases n with
      | zero => intro i; simp [hg0]
      | succ m =>
        intro i
        rw [iteratedDeriv_succ', (hderiv_eq i).iteratedDeriv_eq (n := m)]
        rw [iteratedDeriv_fun_sum (fun j _ => ((hM i j).mul (hcoord_sm j)).of_le (by simp))]
        apply Finset.sum_eq_zero; intro j _
        rw [iteratedDeriv_fun_mul ((hM i j).of_le (by simp)) ((hcoord_sm j).of_le (by simp))]
        apply Finset.sum_eq_zero; intro r hr
        have hlt : m - r < m + 1 := by omega
        rw [ih (m - r) hlt j, mul_zero]
  have hfderiv_zero : ∀ n : ℕ, iteratedFDeriv ℝ n g 0 = 0 := by
    intro n
    ext i
    have hcomp := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin k => ℝ) i).iteratedFDeriv_comp_left
      hg_sm (i := n) (by simp)
    have h1 : iteratedFDeriv ℝ n g 0 (fun _ => 1) i = iteratedFDeriv ℝ n (fun t => g t i) 0 (fun _ => 1) := by
      have h2 := ContinuousMultilinearMap.ext_iff.mp hcomp (fun _ => 1)
      exact h2.symm
    rw [h1, iteratedFDeriv_eq_equiv_comp]
    simp [hall_zero n i]
  exact AnalyticAt.eventuallyEq_zero_of_iteratedFDeriv hg hfderiv_zero

/-! ### Part 3: Commuting Frobenius flow `Z(s, t)` on the zero locus of `Gstep b (stabIdx b)` -/

/-- Along any analytic integral curve `z'(t) = Vreal b r (z t)` starting in the zero locus of
`Gstep b (stabIdx b)` with `pDenom b ≠ 0`, every polynomial in `Gstep b (stabIdx b)` remains
identically zero near `0`. -/
private lemma ideal_invariant_along_flow (b : Axis) (r : Fin 2) {z : ℝ → Inputs}
    (hz_an : AnalyticAt ℝ z 0)
    (hD0 : MvPolynomial.aeval (z 0) (pDenom b) ≠ 0)
    (hvan0 : ∀ g ∈ Gstep b (stabIdx b), MvPolynomial.aeval (snocInv (pDenom b) (z 0)) g = 0)
    (hode : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt z (Vreal b r (z t)) t) :
    ∀ g ∈ Gstep b (stabIdx b),
      (fun t => MvPolynomial.aeval (snocInv (pDenom b) (z t)) g) =ᶠ[𝓝 (0 : ℝ)] 0 := by
  let G : Finset S37 := Gstep b (stabIdx b)
  let N : ℕ := Fintype.card G
  let eG : Fin N ≃ G := (Fintype.equivFin G).symm
  -- Express `derS b r (eG α)` as an `S37`-linear combination of `eG β` via `derS_mem_Istep_stab`!
  have hcoeff : ∀ α : Fin N, ∃ c : Fin N → S37,
      derS b r (eG α).1 = ∑ β : Fin N, c β * (eG β).1 := by
    intro α
    have hmem : derS b r (eG α).1 ∈ Submodule.span S37 (G : Set S37) := derS_mem_Istep_stab b r (eG α).2
    rw [Submodule.mem_span_finset] at hmem
    obtain ⟨f, hf_supp, hf_eq⟩ := hmem
    refine ⟨fun β => f (eG β).1, ?_⟩
    rw [← hf_eq]
    have hsum : ∑ β : Fin N, f (eG β).1 * (eG β).1 =
        ∑ p ∈ G.attach, f p.1 * p.1 := by
      rw [← Finset.sum_coe_sort_eq_attach]
      exact Equiv.sum_comp eG (fun p : G => f p.1 * p.1)
    rw [hsum, Finset.sum_attach (s := G) (f := fun p => f p * p)]
    rfl
  choose C hC using hcoeff
  let gvec : ℝ → Fin N → ℝ := fun t α => MvPolynomial.aeval (snocInv (pDenom b) (z t)) (eG α).1
  let M : ℝ → Matrix (Fin N) (Fin N) ℝ := fun t α β =>
    MvPolynomial.aeval (snocInv (pDenom b) (z t)) (C α β)
  have hgvec_an : AnalyticAt ℝ gvec 0 := by
    have heq : gvec = fun t => ∑ α : Fin N,
        (MvPolynomial.aeval (snocInv (pDenom b) (z t)) (eG α).1) • (Pi.single α (1 : ℝ)) := by
      funext t α
      simp only [gvec, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    rw [heq]
    exact Finset.analyticAt_fun_sum Finset.univ fun α _ =>
      ((analyticAt_aeval_snocInv (pDenom b) (eG α).1 hD0).comp hz_an).smul analyticAt_const
  have hM_sm (α β : Fin N) : ContDiffAt ℝ ∞ (fun t => M t α β) 0 :=
    ((analyticAt_aeval_snocInv (pDenom b) (C α β) hD0).comp hz_an).contDiffAt
  have hg0 : gvec 0 = 0 := funext fun α => hvan0 (eG α).1 (eG α).2
  have hD_ev : ∀ᶠ t in 𝓝 (0 : ℝ), MvPolynomial.aeval (z t) (pDenom b) ≠ 0 :=
    ((analyticAt_aeval_R36 (pDenom b) (z 0)).comp hz_an).continuousAt.eventually_ne hD0
  have hg_ode : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt gvec (M t *ᵥ gvec t) t := by
    filter_upwards [hD_ev, hode] with t hDt ht_ode
    rw [hasDerivAt_pi]
    intro α
    have hd := hasDerivAt_aeval_derS b r (eG α).1 hDt ht_ode
    convert hd using 1
    simp only [M, gvec, Matrix.mulVec, dotProduct, hC α, map_sum, map_mul]
  have hzero := analytic_zero_of_linear_ode hgvec_an hM_sm hg0 hg_ode
  intro g hg
  filter_upwards [hzero] with t ht
  have h := congrFun ht (eG.symm ⟨g, hg⟩)
  simpa [gvec] using h

/-- Helper: `fderiv ℝ (Vreal b r) z (Vreal b r' z) a = aeval (snocInv (pDenom b) z) (derS b r' (VS b r a))`. -/
private lemma fderiv_Vreal_apply_Vreal (b : Axis) (r r' : Fin 2) {z : Inputs}
    (hD : MvPolynomial.aeval z (pDenom b) ≠ 0) (a : Fin 36) :
    fderiv ℝ (Vreal b r) z (Vreal b r' z) a =
      MvPolynomial.aeval (snocInv (pDenom b) z) (derS b r' (VS b r a)) := by
  obtain ⟨γ, hγ0, _, hγ_ode⟩ := exists_analytic_ode (analyticAt_Vreal b r' hD)
  have hγ_d : HasDerivAt γ (Vreal b r' (γ 0)) 0 := hγ_ode.self_of_nhds
  have h1 : HasDerivAt (fun t => MvPolynomial.aeval (snocInv (pDenom b) (γ t)) (VS b r a))
      (MvPolynomial.aeval (snocInv (pDenom b) (γ 0)) (derS b r' (VS b r a))) 0 :=
    hasDerivAt_aeval_derS b r' (VS b r a) (by rwa [hγ0]) hγ_d
  have h2 : HasDerivAt (fun t => Vreal b r (γ t) a) (fderiv ℝ (Vreal b r) (γ 0) (Vreal b r' (γ 0)) a) 0 := by
    have hfd : HasFDerivAt (Vreal b r) (fderiv ℝ (Vreal b r) (γ 0)) (γ 0) :=
      ((analyticAt_Vreal b r (by rwa [hγ0])).differentiableAt).hasFDerivAt
    exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 36 => ℝ) a).hasFDerivAt.comp_hasDerivAt 0
      (hfd.comp_hasDerivAt 0 hγ_d)
  have heq := h2.unique h1
  rwa [hγ0] at heq

/-- **Frobenius commuting 2D analytic surface** `Z(s, t) = Φ₀(s, Φ₁(t, z₀))`:
for any feasible `(b, z₀)` of `eqsProp2 b` and `ineqsProp2 b`, produces a real-analytic surface
`Z : ℝ × ℝ → Inputs` satisfying BOTH PDEs `∂_s Z = Vreal b 0 Z` and `∂_t Z = Vreal b 1 Z`
and `pRow b i = 0`, `pDenom b ≠ 0` on an open square `(-δ, δ) × (-δ, δ)`. -/
theorem prop2_frobenius_surface (b : Axis) (z₀ : Inputs)
    (heq : ∀ p ∈ eqsProp2 b, MvPolynomial.aeval z₀ p = 0)
    (hineq : ∀ q ∈ ineqsProp2 b, 0 < MvPolynomial.aeval z₀ q) :
    ∃ (Z : ℝ × ℝ → Inputs) (δ : ℝ), 0 < δ ∧
      Z (0, 0) = z₀ ∧
      AnalyticAt ℝ Z (0, 0) ∧
      ∀ s ∈ Metric.ball (0 : ℝ) δ, ∀ t ∈ Metric.ball (0 : ℝ) δ,
        MvPolynomial.aeval (Z (s, t)) (pDenom b) ≠ 0 ∧
        (∀ i : Idx, MvPolynomial.aeval (Z (s, t)) (pRow b i) = 0) ∧
        HasDerivAt (fun τ => Z (τ, t)) (Vreal b 0 (Z (s, t))) s ∧
        HasDerivAt (fun τ => Z (s, τ)) (Vreal b 1 (Z (s, t))) t := by
  have hD0 : MvPolynomial.aeval z₀ (pDenom b) ≠ 0 := pDenom_ne_of_ineqs b hineq
  have hG0 : ∀ g ∈ Gstep b (stabIdx b), MvPolynomial.aeval (snocInv (pDenom b) z₀) g = 0 :=
    (eval_eqsProp2_iff b hD0).mp heq
  obtain ⟨Φ₀, hΦ₀_an, hΦ₀_0, hΦ₀_ode⟩ := exists_analytic_flow (analyticAt_Vreal b 0 hD0)
  obtain ⟨Φ₁, hΦ₁_an, hΦ₁_0, hΦ₁_ode⟩ := exists_analytic_flow (analyticAt_Vreal b 1 hD0)
  let γ₁ : ℝ → Inputs := fun t => Φ₁ (t, z₀)
  have hγ₁_0 : γ₁ 0 = z₀ := hΦ₁_0.self_of_nhds
  have hγ₁_an : AnalyticAt ℝ γ₁ 0 :=
    hΦ₁_an.comp (f := fun t : ℝ => (t, z₀)) (analyticAt_id.prod analyticAt_const)
  have hγ₁_ode : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt γ₁ (Vreal b 1 (γ₁ t)) t := by
    have ht : Tendsto (fun t : ℝ => (t, z₀)) (𝓝 0) (𝓝 ((0 : ℝ), z₀)) :=
      tendsto_id.prodMk_nhds tendsto_const_nhds
    exact ht.eventually hΦ₁_ode
  have hG_γ₁ : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ g ∈ Gstep b (stabIdx b),
      MvPolynomial.aeval (snocInv (pDenom b) (γ₁ t)) g = 0 := by
    rw [Finset.eventually_all]
    intro g hg
    exact ideal_invariant_along_flow b 1 hγ₁_an (by rwa [hγ₁_0]) (by rwa [hγ₁_0]) hγ₁_ode g hg
  let Z : ℝ × ℝ → Inputs := fun p => Φ₀ (p.1, γ₁ p.2)
  have hZ0 : Z (0, 0) = z₀ := by
    change Φ₀ (0, γ₁ 0) = z₀; rw [hγ₁_0]; exact hΦ₀_0.self_of_nhds
  have hZ_an : AnalyticAt ℝ Z (0, 0) := by
    have hγsnd : AnalyticAt ℝ (fun p : ℝ × ℝ => γ₁ p.2) (0, 0) :=
      show AnalyticAt ℝ (γ₁ ∘ Prod.snd) (0, 0) from
        AnalyticAt.comp (g := γ₁) (f := Prod.snd) hγ₁_an analyticAt_snd
    have hpair : AnalyticAt ℝ (fun p : ℝ × ℝ => (p.1, γ₁ p.2)) (0, 0) :=
      analyticAt_fst.prod hγsnd
    have hΦ₀' : AnalyticAt ℝ Φ₀ ((0 : ℝ), γ₁ 0) := by rwa [hγ₁_0]
    exact show AnalyticAt ℝ (Φ₀ ∘ fun p : ℝ × ℝ => (p.1, γ₁ p.2)) (0, 0) from
      AnalyticAt.comp (g := Φ₀) (f := fun p : ℝ × ℝ => (p.1, γ₁ p.2)) hΦ₀' hpair
  have hpair_tend : Tendsto (fun p : ℝ × ℝ => (p.1, γ₁ p.2)) (𝓝 ((0 : ℝ), (0 : ℝ))) (𝓝 ((0 : ℝ), z₀)) := by
    have h1 : Tendsto (fun p : ℝ × ℝ => γ₁ p.2) (𝓝 ((0 : ℝ), (0 : ℝ))) (𝓝 z₀) := by
      have hc : Tendsto γ₁ (𝓝 0) (𝓝 z₀) := by simpa [hγ₁_0] using hγ₁_an.continuousAt.tendsto
      exact hc.comp continuous_snd.continuousAt.tendsto
    exact continuous_fst.continuousAt.tendsto.prodMk_nhds h1
  have hZ_ode0 : ∀ᶠ p in 𝓝 ((0 : ℝ), (0 : ℝ)), HasDerivAt (fun τ => Z (τ, p.2)) (Vreal b 0 (Z p)) p.1 :=
    hpair_tend.eventually hΦ₀_ode
  have hD_Z : ∀ᶠ p in 𝓝 ((0 : ℝ), (0 : ℝ)), MvPolynomial.aeval (Z p) (pDenom b) ≠ 0 := by
    have hcomp : AnalyticAt ℝ (fun p : ℝ × ℝ => MvPolynomial.aeval (Z p) (pDenom b)) (0, 0) :=
      (by rw [hZ0]; exact analyticAt_aeval_R36 (pDenom b) z₀ :
        AnalyticAt ℝ (fun y : Inputs => MvPolynomial.aeval y (pDenom b)) (Z (0, 0))).comp hZ_an
    exact hcomp.continuousAt.eventually_ne (by rwa [hZ0])
  have hZ0_t : ∀ᶠ t in 𝓝 (0 : ℝ), Z (0, t) = γ₁ t := by
    have hc : Tendsto γ₁ (𝓝 0) (𝓝 z₀) := by simpa [hγ₁_0] using hγ₁_an.continuousAt.tendsto
    exact hc.eventually hΦ₀_0
  -- Choose uniform `δ > 0` where `Z` is analytic, `pDenom b ≠ 0`, `∂_s Z = Vreal 0 Z`, and `Gstep` holds on `s = 0`!
  have hall_ev : ∀ᶠ p in 𝓝 ((0 : ℝ), (0 : ℝ)),
      AnalyticAt ℝ Z p ∧
      MvPolynomial.aeval (Z p) (pDenom b) ≠ 0 ∧
      HasDerivAt (fun τ => Z (τ, p.2)) (Vreal b 0 (Z p)) p.1 ∧
      Z (0, p.2) = γ₁ p.2 ∧
      HasDerivAt γ₁ (Vreal b 1 (γ₁ p.2)) p.2 ∧
      (∀ g ∈ Gstep b (stabIdx b), MvPolynomial.aeval (snocInv (pDenom b) (γ₁ p.2)) g = 0) := by
    have hsnd_t : Tendsto (fun p : ℝ × ℝ => p.2) (𝓝 ((0 : ℝ), (0 : ℝ))) (𝓝 (0 : ℝ)) :=
      (continuous_snd.continuousAt (x := ((0 : ℝ), (0 : ℝ)))).tendsto
    have h1 := hsnd_t.eventually hZ0_t
    have h2 := hsnd_t.eventually hγ₁_ode
    have h3 := hsnd_t.eventually hG_γ₁
    filter_upwards [hZ_an.eventually_analyticAt, hD_Z, hZ_ode0, h1, h2, h3] with p ha hD h0 h0t h1t hGt
    exact ⟨ha, hD, h0, h0t, h1t, hGt⟩
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hall_ev
  have hmem_sq {s t : ℝ} (hs : s ∈ Metric.ball (0 : ℝ) δ) (ht : t ∈ Metric.ball (0 : ℝ) δ) :
      (s, t) ∈ Metric.ball ((0 : ℝ), (0 : ℝ)) δ := by
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    exact ⟨Metric.mem_ball.mp hs, Metric.mem_ball.mp ht⟩
  -- For EVERY fixed `t ∈ ball 0 δ`, every `g ∈ Gstep b (stabIdx b)` vanishes for ALL `s ∈ ball 0 δ`!
  have hG_sq : ∀ t ∈ Metric.ball (0 : ℝ) δ, ∀ g ∈ Gstep b (stabIdx b), ∀ s ∈ Metric.ball (0 : ℝ) δ,
      MvPolynomial.aeval (snocInv (pDenom b) (Z (s, t))) g = 0 := by
    intro t ht g hg
    let zt : ℝ → Inputs := fun s => Z (s, t)
    have hzt_an_on : AnalyticOnNhd ℝ zt (Metric.ball (0 : ℝ) δ) := fun s hs =>
      (hball (hmem_sq hs ht)).1.comp (f := fun τ : ℝ => (τ, t)) (analyticAt_id.prod analyticAt_const)
    have hzt0 : zt 0 = γ₁ t := (hball (hmem_sq (Metric.mem_ball_self hδ) ht)).2.2.2.1
    have hzt_D : ∀ s ∈ Metric.ball (0 : ℝ) δ, MvPolynomial.aeval (zt s) (pDenom b) ≠ 0 :=
      fun s hs => (hball (hmem_sq hs ht)).2.1
    have hzt_ode : ∀ᶠ s in 𝓝 (0 : ℝ), HasDerivAt zt (Vreal b 0 (zt s)) s :=
      Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ))
        fun s hs => (hball (hmem_sq hs ht)).2.2.1
    have hgt_ev : (fun s => MvPolynomial.aeval (snocInv (pDenom b) (zt s)) g) =ᶠ[𝓝 (0 : ℝ)] 0 :=
      ideal_invariant_along_flow b 0 (hzt_an_on 0 (Metric.mem_ball_self hδ))
        (hzt_D 0 (Metric.mem_ball_self hδ))
        (by rw [hzt0]; exact (hball (hmem_sq (Metric.mem_ball_self hδ) ht)).2.2.2.2.2)
        hzt_ode g hg
    have hgt_an_on : AnalyticOnNhd ℝ (fun s => MvPolynomial.aeval (snocInv (pDenom b) (zt s)) g)
        (Metric.ball (0 : ℝ) δ) := fun s hs =>
      (analyticAt_aeval_snocInv (pDenom b) g (hzt_D s hs)).comp (hzt_an_on s hs)
    exact hgt_an_on.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (convex_ball (0 : ℝ) δ).isPreconnected (Metric.mem_ball_self hδ) hgt_ev
  -- Now prove `∂_t Z (s, t) = Vreal b 1 (Z (s, t))` on `ball 0 δ × ball 0 δ` via analytic linear ODE in `s`!
  have hZ_ode1 : ∀ t ∈ Metric.ball (0 : ℝ) δ, ∀ s ∈ Metric.ball (0 : ℝ) δ,
      HasDerivAt (fun τ => Z (s, τ)) (Vreal b 1 (Z (s, t))) t := by
    intro t ht
    let W : ℝ → Inputs := fun s => fderiv ℝ Z (s, t) (0, 1) - Vreal b 1 (Z (s, t))
    let M : ℝ → Matrix (Fin 36) (Fin 36) ℝ := fun s a c =>
      fderiv ℝ (Vreal b 0) (Z (s, t)) (Pi.single c 1) a
    have hZt_an_on : AnalyticOnNhd ℝ (fun s => Z (s, t)) (Metric.ball (0 : ℝ) δ) := fun s hs =>
      (hball (hmem_sq hs ht)).1.comp (f := fun τ : ℝ => (τ, t)) (analyticAt_id.prod analyticAt_const)
    have hW_an_on : AnalyticOnNhd ℝ W (Metric.ball (0 : ℝ) δ) := by
      intro s hs
      have hfd_an : AnalyticAt ℝ (fderiv ℝ Z) (s, t) := (hball (hmem_sq hs ht)).1.fderiv
      have h1 : AnalyticAt ℝ (fun τ => fderiv ℝ Z (τ, t) (0, 1)) s :=
        ((ContinuousLinearMap.apply ℝ Inputs ((0 : ℝ), (1 : ℝ))).analyticAt _).comp
          (hfd_an.comp (f := fun τ : ℝ => (τ, t)) (analyticAt_id.prod analyticAt_const))
      have h2 : AnalyticAt ℝ (fun τ => Vreal b 1 (Z (τ, t))) s :=
        (analyticAt_Vreal b 1 (hball (hmem_sq hs ht)).2.1).comp (f := fun τ : ℝ => Z (τ, t)) (hZt_an_on s hs)
      exact h1.sub h2
    have hM_sm (a c : Fin 36) : ContDiffAt ℝ ∞ (fun s => M s a c) 0 := by
      have hV0_fd : AnalyticAt ℝ (fderiv ℝ (Vreal b 0)) (Z (0, t)) :=
        (analyticAt_Vreal b 0 (hball (hmem_sq (Metric.mem_ball_self hδ) ht)).2.1).fderiv
      have h1 : AnalyticAt ℝ (fun s => fderiv ℝ (Vreal b 0) (Z (s, t)) (Pi.single c 1)) 0 :=
        show AnalyticAt ℝ ((ContinuousLinearMap.apply ℝ Inputs (Pi.single c 1)) ∘
            (fderiv ℝ (Vreal b 0) ∘ fun s : ℝ => Z (s, t))) 0 from
          ((ContinuousLinearMap.apply ℝ Inputs (Pi.single c 1)).analyticAt _).comp
            (AnalyticAt.comp (g := fderiv ℝ (Vreal b 0)) (f := fun s : ℝ => Z (s, t))
              hV0_fd (hZt_an_on 0 (Metric.mem_ball_self hδ)))
      exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 36 => ℝ) a).analyticAt _).comp h1 |>.contDiffAt
    have hW0 : W 0 = 0 := by
      have hfd0 : HasDerivAt (fun τ => Z (0, τ)) (fderiv ℝ Z (0, t) (0, 1)) t := by
        have hline : HasDerivAt (fun τ : ℝ => ((0 : ℝ), τ)) (0, 1) t :=
          (hasDerivAt_const t (0 : ℝ)).prodMk (hasDerivAt_id t)
        exact ((hball (hmem_sq (Metric.mem_ball_self hδ) ht)).1.differentiableAt.hasFDerivAt).comp_hasDerivAt t hline
      have hγ_ev : (fun τ => Z (0, τ)) =ᶠ[𝓝 t] γ₁ :=
        Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds ht) fun τ hτ =>
          (hball (hmem_sq (Metric.mem_ball_self hδ) hτ)).2.2.2.1
      have hγ_d : HasDerivAt (fun τ => Z (0, τ)) (Vreal b 1 (γ₁ t)) t :=
        (hball (hmem_sq (Metric.mem_ball_self hδ) ht)).2.2.2.2.1.congr_of_eventuallyEq hγ_ev
      have heq := hfd0.unique hγ_d
      have h0t : Z (0, t) = γ₁ t := (hball (hmem_sq (Metric.mem_ball_self hδ) ht)).2.2.2.1
      change fderiv ℝ Z (0, t) (0, 1) - Vreal b 1 (Z (0, t)) = 0
      rw [heq, h0t, sub_self]
    have hW_ode : ∀ᶠ s in 𝓝 (0 : ℝ), HasDerivAt W (M s *ᵥ W s) s := by
      filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ)] with s hs
      have hZ_sm : ContDiffAt ℝ 2 Z (s, t) := (hball (hmem_sq hs ht)).1.contDiffAt.of_le le_top
      have hDs : MvPolynomial.aeval (Z (s, t)) (pDenom b) ≠ 0 := (hball (hmem_sq hs ht)).2.1
      -- First term: `∂_s (fderiv Z (s, t) (0, 1)) = fderiv (Vreal b 0) (Z (s, t)) (fderiv Z (s, t) (0, 1))` by Schwarz!
      have hterm1 : HasDerivAt (fun τ => fderiv ℝ Z (τ, t) (0, 1))
          (fderiv ℝ (Vreal b 0) (Z (s, t)) (fderiv ℝ Z (s, t) (0, 1))) s := by
        have hline_s : HasDerivAt (fun τ : ℝ => (τ, t)) (1, 0) s :=
          (hasDerivAt_id s).prodMk (hasDerivAt_const s t)
        have hfd2 : HasFDerivAt (fderiv ℝ Z) (fderiv ℝ (fderiv ℝ Z) (s, t)) (s, t) :=
          ((hZ_sm.fderiv_right (m := 1) (by norm_num)).differentiableAt (by decide)).hasFDerivAt
        have h1 : HasDerivAt (fun τ => fderiv ℝ Z (τ, t) (0, 1)) (fderiv ℝ (fderiv ℝ Z) (s, t) (1, 0) (0, 1)) s :=
          (ContinuousLinearMap.apply ℝ Inputs ((0 : ℝ), (1 : ℝ))).hasFDerivAt.comp_hasDerivAt s
            (hfd2.comp_hasDerivAt s hline_s)
        -- Show `fderiv (fderiv Z) (s, t) (0, 1) (1, 0) = fderiv (Vreal b 0) (Z (s, t)) (fderiv Z (s, t) (0, 1))`!
        have hsym := hZ_sm.isSymmSndFDerivAt (by norm_num) ((1 : ℝ), (0 : ℝ)) ((0 : ℝ), (1 : ℝ))
        have hline_t : HasDerivAt (fun τ : ℝ => (s, τ)) (0, 1) t :=
          (hasDerivAt_const t s).prodMk (hasDerivAt_id t)
        have h2a : HasDerivAt (fun τ => fderiv ℝ Z (s, τ) (1, 0)) (fderiv ℝ (fderiv ℝ Z) (s, t) (0, 1) (1, 0)) t :=
          (ContinuousLinearMap.apply ℝ Inputs ((1 : ℝ), (0 : ℝ))).hasFDerivAt.comp_hasDerivAt t
            (hfd2.comp_hasDerivAt t hline_t)
        have hV0_eq : (fun τ => fderiv ℝ Z (s, τ) (1, 0)) =ᶠ[𝓝 t] fun τ => Vreal b 0 (Z (s, τ)) := by
          filter_upwards [Metric.isOpen_ball.mem_nhds ht] with τ hτ
          have ha1 : HasDerivAt (fun u => Z (u, τ)) (fderiv ℝ Z (s, τ) (1, 0)) s :=
            show HasDerivAt (Z ∘ fun u => (u, τ)) _ s from
              ((hball (hmem_sq hs hτ)).1.differentiableAt.hasFDerivAt).comp_hasDerivAt s
                ((hasDerivAt_id s).prodMk (hasDerivAt_const s τ))
          exact ha1.unique (hball (hmem_sq hs hτ)).2.2.1
        have h2b : HasDerivAt (fun τ => Vreal b 0 (Z (s, τ)))
            (fderiv ℝ (Vreal b 0) (Z (s, t)) (fderiv ℝ Z (s, t) (0, 1))) t := by
          have hZt_d : HasDerivAt (fun τ => Z (s, τ)) (fderiv ℝ Z (s, t) (0, 1)) t :=
            ((hball (hmem_sq hs ht)).1.differentiableAt.hasFDerivAt).comp_hasDerivAt t hline_t
          exact ((analyticAt_Vreal b 0 hDs).differentiableAt.hasFDerivAt).comp_hasDerivAt t hZt_d
        have heq_snd : fderiv ℝ (fderiv ℝ Z) (s, t) (1, 0) (0, 1) =
            fderiv ℝ (Vreal b 0) (Z (s, t)) (fderiv ℝ Z (s, t) (0, 1)) := by
          rw [hsym]
          exact (h2a.congr_of_eventuallyEq hV0_eq.symm).unique h2b
        rwa [heq_snd] at h1
      -- Second term: `∂_s (Vreal b 1 (Z (s, t))) = fderiv (Vreal b 1) (Z (s, t)) (Vreal b 0 (Z (s, t)))`
      have hterm2 : HasDerivAt (fun τ => Vreal b 1 (Z (τ, t)))
          (fderiv ℝ (Vreal b 1) (Z (s, t)) (Vreal b 0 (Z (s, t)))) s :=
        show HasDerivAt (Vreal b 1 ∘ fun τ => Z (τ, t)) _ s from
          ((analyticAt_Vreal b 1 hDs).differentiableAt.hasFDerivAt).comp_hasDerivAt s
            (hball (hmem_sq hs ht)).2.2.1
      -- Commutator vanishes on `Z (s, t)` because `derS 0 (VS 1 a) - derS 1 (VS 0 a) ∈ G0 ⊆ Gstep b (stabIdx b)`!
      have hcomm : fderiv ℝ (Vreal b 1) (Z (s, t)) (Vreal b 0 (Z (s, t))) =
          fderiv ℝ (Vreal b 0) (Z (s, t)) (Vreal b 1 (Z (s, t))) := by
        funext a
        rw [fderiv_Vreal_apply_Vreal b 1 0 hDs a, fderiv_Vreal_apply_Vreal b 0 1 hDs a]
        have hmemG0 : derS b 0 (VS b 1 a) - derS b 1 (VS b 0 a) ∈ Gstep b (stabIdx b) :=
          Gstep_mono b (Nat.zero_le _) (by simp [Gstep, G0])
        have h0 := hG_sq t ht _ hmemG0 s hs
        rw [map_sub] at h0
        exact sub_eq_zero.mp h0
      have hsub := hterm1.sub hterm2
      convert hsub using 1
      rw [hcomm, ← map_sub]
      funext a
      have hlin : fderiv ℝ (Vreal b 0) (Z (s, t)) (W s) =
          ∑ c : Fin 36, (W s c) • fderiv ℝ (Vreal b 0) (Z (s, t)) (Pi.single c 1) := by
        have hdecomp : W s = ∑ c : Fin 36, (W s c) • (Pi.single c (1 : ℝ) : Inputs) := by
          funext c
          simp [Finset.sum_apply, Pi.single_apply, Finset.sum_ite_eq]
        conv_lhs => rw [hdecomp]
        rw [map_sum]
        exact Finset.sum_congr rfl fun c _ => map_smul _ _ _
      rw [hlin]
      simp [M, Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]
    have hW_ev : W =ᶠ[𝓝 (0 : ℝ)] 0 :=
      analytic_zero_of_linear_ode (hW_an_on 0 (Metric.mem_ball_self hδ)) hM_sm hW0 hW_ode
    have hW_all : EqOn W 0 (Metric.ball (0 : ℝ) δ) :=
      hW_an_on.eqOn_zero_of_preconnected_of_eventuallyEq_zero
        (convex_ball (0 : ℝ) δ).isPreconnected (Metric.mem_ball_self hδ) hW_ev
    intro s hs
    have hWs : fderiv ℝ Z (s, t) (0, 1) = Vreal b 1 (Z (s, t)) := sub_eq_zero.mp (hW_all hs)
    rw [← hWs]
    exact ((hball (hmem_sq hs ht)).1.differentiableAt.hasFDerivAt).comp_hasDerivAt t
      ((hasDerivAt_const t s).prodMk (hasDerivAt_id t))
  refine ⟨Z, δ, hδ, hZ0, hZ_an, fun s hs t ht => ?_⟩
  refine ⟨(hball (hmem_sq hs ht)).2.1, fun i => ?_, (hball (hmem_sq hs ht)).2.2.1, hZ_ode1 t ht s hs⟩
  have hmemG0 : liftR (pRow b i) ∈ Gstep b (stabIdx b) :=
    Gstep_mono b (Nat.zero_le _) (by simp [Gstep, G0])
  have h0 := hG_sq t ht _ hmemG0 s hs
  rwa [aeval_liftR] at h0

/-! ### Part 4: Extraction of six real-analytic 1D graph arcs `f : Arcs` with exact 4-jet `z₀` -/

/-- From the commuting Frobenius surface `Z(s, t)`, extract six smooth (in fact real-analytic)
1D graph germs `f : Arcs` and smooth parameter maps `ξ : Idx → ℝ × ℝ → ℝ` with:
- `f i 0 = 0`, `ContDiffAt ℝ ∞ (f i) 0`, `jetCoords (zX z₀) f = z₀`,
- `ξ (0, false) (s, t) = s` and `ξ (0, true) (s, t) = t` near `(0, 0)`,
- all six moving contact points `zX (Z (s, t)) i` lie on `arc (zX z₀ i) (b i) (f i) (ξ i (s, t))`
  with slope `deriv (f i) (ξ i (s, t)) = zD (Z (s, t)) i 0`,
- all six billiard/polar contact orthogonality equations `pRow b i = 0` hold near `(0, 0)`. -/
theorem prop2_analytic_arcs (b : Axis) (z₀ : Inputs)
    (heq : ∀ p ∈ eqsProp2 b, MvPolynomial.aeval z₀ p = 0)
    (hineq : ∀ q ∈ ineqsProp2 b, 0 < MvPolynomial.aeval z₀ q) :
    ∃ (f : Arcs) (ξ : Idx → ℝ × ℝ → ℝ) (Z : ℝ × ℝ → Inputs),
      Z (0, 0) = z₀ ∧
      AnalyticAt ℝ Z (0, 0) ∧
      (∀ i : Idx, f i 0 = 0 ∧ ∀ᶠ s in 𝓝 (0 : ℝ), ContDiffAt ℝ ∞ (f i) s) ∧
      jetCoords (zX z₀) f = z₀ ∧
      (∀ i : Idx, ξ i (0, 0) = 0 ∧ ContDiffAt ℝ ∞ (ξ i) (0, 0)) ∧
      (∀ᶠ p in 𝓝 ((0 : ℝ), (0 : ℝ)), ξ (0, false) p = p.1 ∧ ξ (0, true) p = p.2) ∧
      (∀ᶠ p in 𝓝 ((0 : ℝ), (0 : ℝ)),
        ∀ i : Idx,
          zX (Z p) i = arc (zX z₀ i) (b i) (f i) (ξ i p) ∧
          deriv (f i) (ξ i p) = zD (Z p) i 0 ∧
          MvPolynomial.aeval (Z p) (pRow b i) = 0) := by
  obtain ⟨Z, δ, hδ, hZ0, hZ_an, hZ_sq⟩ := prop2_frobenius_surface b z₀ heq hineq
  have hD0 : MvPolynomial.aeval z₀ (pDenom b) ≠ 0 := pDenom_ne_of_ineqs b hineq
  have hDet4_0 : MvPolynomial.aeval z₀ (pDet4 b) ≠ 0 := by
    rw [pDenom, map_mul] at hD0; exact left_ne_zero_of_mul hD0
  have hDet5_0 : MvPolynomial.aeval z₀ (pDet5 b) ≠ 0 := by
    rw [pDenom, map_mul] at hD0; exact right_ne_zero_of_mul hD0
  -- Define `ξ i p := along (b i) (zX (Z p) i - zX z₀ i)` and `η i p := along (!(b i)) (zX (Z p) i - zX z₀ i)`!
  let ξ : Idx → ℝ × ℝ → ℝ := fun i p => along (b i) (zX (Z p) i - zX z₀ i)
  let η : Idx → ℝ × ℝ → ℝ := fun i p => along (!(b i)) (zX (Z p) i - zX z₀ i)
  let U : Idx → Fin 2 → ℝ × ℝ → ℝ := fun i r p =>
    MvPolynomial.aeval (snocInv (pDenom b) (Z p)) (uS b i r)
  let Dk : Idx → Fin 4 → ℝ × ℝ → ℝ := fun i k p => Z p (Sheet.slot (i, Sum.inr k))
  -- Shrink `δ` to `δ₁ > 0` so `Z` is analytic (hence `C^∞`) on the entire square `ball 0 δ₁ × ball 0 δ₁`!
  obtain ⟨δ_an, hδ_an, hball_an⟩ := Metric.mem_nhds_iff.mp hZ_an.eventually_analyticAt
  let δ₁ : ℝ := min δ δ_an
  have hδ₁ : 0 < δ₁ := lt_min hδ hδ_an
  have hmem_sq1 {s t : ℝ} (hs : s ∈ Metric.ball (0 : ℝ) δ₁) (ht : t ∈ Metric.ball (0 : ℝ) δ₁) :
      (s, t) ∈ Metric.ball ((0 : ℝ), (0 : ℝ)) δ_an := by
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    exact ⟨(Metric.mem_ball.mp hs).trans_le (min_le_right _ _),
      (Metric.mem_ball.mp ht).trans_le (min_le_right _ _)⟩
  have hsq1 {s t : ℝ} (hs : s ∈ Metric.ball (0 : ℝ) δ₁) (ht : t ∈ Metric.ball (0 : ℝ) δ₁) :=
    hZ_sq s (Metric.ball_subset_ball (min_le_left _ _) hs) t (Metric.ball_subset_ball (min_le_left _ _) ht)
  -- Coordinatewise partial derivatives of `ξ`, `η`, `Dk` on `ball 0 δ₁ × ball 0 δ₁`!
  have hξ_d (i : Idx) {s t : ℝ} (hs : s ∈ Metric.ball (0 : ℝ) δ₁) (ht : t ∈ Metric.ball (0 : ℝ) δ₁) :
      HasDerivAt (fun τ => ξ i (τ, t)) (U i 0 (s, t)) s ∧
      HasDerivAt (fun τ => ξ i (s, τ)) (U i 1 (s, t)) t := by
    have ⟨_, _, hd0, hd1⟩ := hsq1 hs ht
    have hcoord (r : Fin 2) {γ : ℝ → Inputs} {τ₀ : ℝ} (hγ : HasDerivAt γ (Vreal b r (γ τ₀)) τ₀) :
        HasDerivAt (fun τ => along (b i) (zX (γ τ) i - zX z₀ i))
          (MvPolynomial.aeval (snocInv (pDenom b) (γ τ₀)) (uS b i r)) τ₀ := by
      let c : Fin 2 := if b i then 1 else 0
      have hproj : HasDerivAt (fun τ => γ τ (Sheet.slot (i, Sum.inl c)))
          (Vreal b r (γ τ₀) (Sheet.slot (i, Sum.inl c))) τ₀ :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 36 => ℝ) (Sheet.slot (i, Sum.inl c))).hasFDerivAt.comp_hasDerivAt τ₀ hγ
      have hsub := hproj.sub_const (zX z₀ i c)
      convert hsub using 1
      · funext τ; cases hbi : b i <;> simp [along, c, hbi, zX]
      · simp only [Vreal, VS, Equiv.symm_apply_apply, map_mul, pTvecS, aeval_liftR, aeval_pT,
          Tvec, velocity, c]
        cases hbi : b i <;> simp [basisVec]
    exact ⟨hcoord 0 hd0, hcoord 1 hd1⟩
  have hη_d (i : Idx) {s t : ℝ} (hs : s ∈ Metric.ball (0 : ℝ) δ₁) (ht : t ∈ Metric.ball (0 : ℝ) δ₁) :
      HasDerivAt (fun τ => η i (τ, t)) (Dk i 0 (s, t) * U i 0 (s, t)) s ∧
      HasDerivAt (fun τ => η i (s, τ)) (Dk i 0 (s, t) * U i 1 (s, t)) t := by
    have ⟨_, _, hd0, hd1⟩ := hsq1 hs ht
    have hcoord (r : Fin 2) {γ : ℝ → Inputs} {τ₀ : ℝ} (hγ : HasDerivAt γ (Vreal b r (γ τ₀)) τ₀) :
        HasDerivAt (fun τ => along (!(b i)) (zX (γ τ) i - zX z₀ i))
          (γ τ₀ (Sheet.slot (i, Sum.inr 0)) * MvPolynomial.aeval (snocInv (pDenom b) (γ τ₀)) (uS b i r)) τ₀ := by
      let c : Fin 2 := if !(b i) then 1 else 0
      have hproj : HasDerivAt (fun τ => γ τ (Sheet.slot (i, Sum.inl c)))
          (Vreal b r (γ τ₀) (Sheet.slot (i, Sum.inl c))) τ₀ :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 36 => ℝ) (Sheet.slot (i, Sum.inl c))).hasFDerivAt.comp_hasDerivAt τ₀ hγ
      have hsub := hproj.sub_const (zX z₀ i c)
      convert hsub using 1
      · funext τ; cases hbi : b i <;> simp [along, c, hbi, zX]
      · simp only [Vreal, VS, Equiv.symm_apply_apply, map_mul, pTvecS, aeval_liftR, aeval_pT,
          Tvec, velocity, c, zD]
        cases hbi : b i <;> simp [basisVec, mul_comm]
    exact ⟨hcoord 0 hd0, hcoord 1 hd1⟩
  have hDk_d (i : Idx) (k : Fin 3) {s t : ℝ} (hs : s ∈ Metric.ball (0 : ℝ) δ₁) (ht : t ∈ Metric.ball (0 : ℝ) δ₁) :
      HasDerivAt (fun τ => Dk i ⟨k.val, by omega⟩ (τ, t)) (Dk i ⟨k.val + 1, by omega⟩ (s, t) * U i 0 (s, t)) s ∧
      HasDerivAt (fun τ => Dk i ⟨k.val, by omega⟩ (s, τ)) (Dk i ⟨k.val + 1, by omega⟩ (s, t) * U i 1 (s, t)) t := by
    have ⟨_, _, hd0, hd1⟩ := hsq1 hs ht
    have hcoord (r : Fin 2) {γ : ℝ → Inputs} {τ₀ : ℝ} (hγ : HasDerivAt γ (Vreal b r (γ τ₀)) τ₀) :
        HasDerivAt (fun τ => γ τ (Sheet.slot (i, Sum.inr ⟨k.val, by omega⟩)))
          (γ τ₀ (Sheet.slot (i, Sum.inr ⟨k.val + 1, by omega⟩)) *
            MvPolynomial.aeval (snocInv (pDenom b) (γ τ₀)) (uS b i r)) τ₀ := by
      have hproj : HasDerivAt (fun τ => γ τ (Sheet.slot (i, Sum.inr ⟨k.val, by omega⟩)))
          (Vreal b r (γ τ₀) (Sheet.slot (i, Sum.inr ⟨k.val, by omega⟩))) τ₀ :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 36 => ℝ)
          (Sheet.slot (i, Sum.inr ⟨k.val, by omega⟩))).hasFDerivAt.comp_hasDerivAt τ₀ hγ
      refine hproj.congr_deriv ?_
      fin_cases k <;> simp [Vreal, VS, pDS, aeval_liftR, aeval_pD, zD]
    exact ⟨hcoord 0 hd0, hcoord 1 hd1⟩
  -- Free coordinates: `ξ (0, false) (s, t) = s` and `ξ (0, true) (s, t) = t` on `ball 0 δ₁ × ball 0 δ₁`!
  have hfree_U (k : Bool) (r : Fin 2) {s t : ℝ} (hs : s ∈ Metric.ball (0 : ℝ) δ₁) (ht : t ∈ Metric.ball (0 : ℝ) δ₁) :
      U (0, k) r (s, t) = if (k = true ↔ r = 1) then 1 else 0 := by
    have hD := (hsq1 hs ht).1
    have hD4 : MvPolynomial.aeval (Z (s, t)) (pDet4 b) ≠ 0 := by
      rw [pDenom, map_mul] at hD; exact left_ne_zero_of_mul hD
    simp only [U, uS, map_mul, aeval_liftR, aeval_invDet4S b (Z (s, t)) hD]
    cases k <;> fin_cases r <;> simp [pU, mul_inv_cancel₀ hD4]
  have hfree_ξ : ∀ s ∈ Metric.ball (0 : ℝ) δ₁, ∀ t ∈ Metric.ball (0 : ℝ) δ₁,
      ξ (0, false) (s, t) = s ∧ ξ (0, true) (s, t) = t := by
    intro s hs t ht
    constructor
    · have hconst_t : ξ (0, false) (s, t) = ξ (0, false) (s, 0) :=
        const_of_hasDerivAt_zero_on_ball (f := fun τ => ξ (0, false) (s, τ)) hδ₁ (fun τ hτ => by
          have hd := (hξ_d (0, false) hs hτ).2
          rw [hfree_U false 1 hs hτ] at hd; simpa using hd) t ht
      have hdiff_s : ξ (0, false) (s, 0) - s = ξ (0, false) (0, 0) - 0 :=
        const_of_hasDerivAt_zero_on_ball (f := fun u => ξ (0, false) (u, 0) - u) hδ₁ (fun u hu => by
          have hd := (hξ_d (0, false) hu (Metric.mem_ball_self hδ₁)).1.fun_sub (hasDerivAt_id u)
          rw [hfree_U false 0 hu (Metric.mem_ball_self hδ₁)] at hd; simpa using hd) s hs
      have h00 : ξ (0, false) (0, 0) = 0 := by simp [ξ, hZ0, along]
      linarith
    · have hconst_s : ξ (0, true) (s, t) = ξ (0, true) (0, t) :=
        const_of_hasDerivAt_zero_on_ball (f := fun u => ξ (0, true) (u, t)) hδ₁ (fun u hu => by
          have hd := (hξ_d (0, true) hu ht).1
          rw [hfree_U true 0 hu ht] at hd; simpa using hd) s hs
      have hdiff_t : ξ (0, true) (0, t) - t = ξ (0, true) (0, 0) - 0 :=
        const_of_hasDerivAt_zero_on_ball (f := fun τ => ξ (0, true) (0, τ) - τ) hδ₁ (fun τ hτ => by
          have hd := (hξ_d (0, true) (Metric.mem_ball_self hδ₁) hτ).2.fun_sub (hasDerivAt_id τ)
          rw [hfree_U true 1 (Metric.mem_ball_self hδ₁) hτ] at hd; simpa using hd) t ht
      have h00 : ξ (0, true) (0, 0) = 0 := by simp [ξ, hZ0, along]
      linarith
  -- For every `i : Idx`, at least one of `U i 0 (0, 0)` or `U i 1 (0, 0)` is nonzero (from `pDet5 b ≠ 0`!)
  have hU_ne : ∀ i : Idx, U i 0 (0, 0) ≠ 0 ∨ U i 1 (0, 0) ≠ 0 := by
    intro i
    by_contra hboth
    push Not at hboth
    have hpU0 (r : Fin 2) : MvPolynomial.aeval z₀ (pU b i r) = 0 := by
      have h := if hr : r = 0 then hr ▸ hboth.1 else (Fin.eq_one_of_ne_zero r hr) ▸ hboth.2
      simp only [U, hZ0, uS, map_mul, aeval_liftR, aeval_invDet4S b z₀ hD0] at h
      exact (mul_eq_zero.mp h).resolve_right (inv_ne_zero hDet4_0)
    let ev : R36 →+* ℝ := (MvPolynomial.aeval z₀).toRingHom
    have hdet0 : ((pM5 b).map ev).det = 0 := by
      apply Matrix.det_eq_zero_of_column_eq_zero (idxEquiv.symm i)
      intro m
      simp only [Matrix.map_apply, pM5, Matrix.of_apply, Equiv.apply_symm_apply, ev,
        AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_mul, map_pow, map_add, hpU0 0, hpU0 1,
        mul_zero, add_zero, zero_pow (by decide : 5 ≠ 0)]
    have hdet_eq : ((pM5 b).map ev).det = ev (pM5 b).det := (RingHom.map_det ev (pM5 b)).symm
    rw [hdet_eq] at hdet0
    exact hDet5_0 hdet0
  -- Construct `f i : ℝ → ℝ` for EACH `i : Idx` via 2D IFT on `(ξ i ∘ swap, snd)`!
  have hbuild_one (i : Idx) :
      ∃ fi : ℝ → ℝ,
        fi 0 = 0 ∧ (∀ᶠ s in 𝓝 (0 : ℝ), ContDiffAt ℝ ∞ fi s) ∧
        (∀ k : Fin 4, iteratedDeriv (k.val + 1) fi 0 = z₀ (Sheet.slot (i, Sum.inr k))) ∧
        (∀ᶠ p in 𝓝 ((0 : ℝ), (0 : ℝ)),
          η i p = fi (ξ i p) ∧ deriv fi (ξ i p) = Dk i 0 p) := by
    let sw : Bool := decide (U i 0 (0, 0) = 0)
    let swMap : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
      if sw then ContinuousLinearMap.prod (ContinuousLinearMap.snd ℝ ℝ ℝ) (ContinuousLinearMap.fst ℝ ℝ ℝ)
      else ContinuousLinearMap.id ℝ (ℝ × ℝ)
    have hsw_inv (p : ℝ × ℝ) : swMap (swMap p) = p := by
      cases hsw : sw <;> simp [swMap, hsw]
    have hsw_ball {s t : ℝ} (hs : s ∈ Metric.ball (0 : ℝ) δ₁) (ht : t ∈ Metric.ball (0 : ℝ) δ₁) :
        (swMap (s, t)).1 ∈ Metric.ball (0 : ℝ) δ₁ ∧ (swMap (s, t)).2 ∈ Metric.ball (0 : ℝ) δ₁ := by
      cases hsw : sw <;> simp [swMap, hsw, hs, ht]
    let u0 : ℝ := if sw then U i 1 (0, 0) else U i 0 (0, 0)
    let u1 : ℝ := if sw then U i 0 (0, 0) else U i 1 (0, 0)
    have hu0_ne : u0 ≠ 0 := by
      by_cases h0 : U i 0 (0, 0) = 0
      · simp only [u0, sw, h0, decide_true, ↓reduceIte]
        exact (hU_ne i).resolve_left (not_not.mpr h0)
      · simp only [u0, sw, h0, decide_false, Bool.false_eq_true, ↓reduceIte]; exact h0
    have hsw0 : swMap (0, 0) = (0, 0) := map_zero swMap
    let ξs : ℝ × ℝ → ℝ := fun q => ξ i (swMap q)
    let ηs : ℝ × ℝ → ℝ := fun q => η i (swMap q)
    let Dks : Fin 4 → ℝ × ℝ → ℝ := fun k q => Dk i k (swMap q)
    let Us : Fin 2 → ℝ × ℝ → ℝ := fun r q =>
      if sw then (if r = 0 then U i 1 (swMap q) else U i 0 (swMap q)) else U i r (swMap q)
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    have hξs_d {x y : ℝ} (hx : x ∈ Metric.ball (0 : ℝ) δ₁) (hy : y ∈ Metric.ball (0 : ℝ) δ₁) :
        HasDerivAt (fun τ => ξs (τ, y)) (Us 0 (x, y)) x ∧
        HasDerivAt (fun τ => ξs (x, τ)) (Us 1 (x, y)) y := by
      cases hsw : sw
      · simp only [ξs, Us, swMap, hsw, Bool.false_eq_true, ↓reduceIte, ContinuousLinearMap.id_apply]
        exact hξ_d i hx hy
      · simp only [ξs, Us, swMap, hsw, ↓reduceIte, ContinuousLinearMap.prod_apply,
          ContinuousLinearMap.coe_snd', ContinuousLinearMap.coe_fst', h10]
        exact ⟨(hξ_d i hy hx).2, (hξ_d i hy hx).1⟩
    have hηs_d {x y : ℝ} (hx : x ∈ Metric.ball (0 : ℝ) δ₁) (hy : y ∈ Metric.ball (0 : ℝ) δ₁) :
        HasDerivAt (fun τ => ηs (τ, y)) (Dks 0 (x, y) * Us 0 (x, y)) x ∧
        HasDerivAt (fun τ => ηs (x, τ)) (Dks 0 (x, y) * Us 1 (x, y)) y := by
      cases hsw : sw
      · simp only [ηs, Dks, Us, swMap, hsw, Bool.false_eq_true, ↓reduceIte, ContinuousLinearMap.id_apply]
        exact hη_d i hx hy
      · simp only [ηs, Dks, Us, swMap, hsw, ↓reduceIte, ContinuousLinearMap.prod_apply,
          ContinuousLinearMap.coe_snd', ContinuousLinearMap.coe_fst', h10]
        exact ⟨(hη_d i hy hx).2, (hη_d i hy hx).1⟩
    have hDks_d (k : Fin 3) {x y : ℝ} (hx : x ∈ Metric.ball (0 : ℝ) δ₁) (hy : y ∈ Metric.ball (0 : ℝ) δ₁) :
        HasDerivAt (fun τ => Dks ⟨k.val, by omega⟩ (τ, y)) (Dks ⟨k.val + 1, by omega⟩ (x, y) * Us 0 (x, y)) x ∧
        HasDerivAt (fun τ => Dks ⟨k.val, by omega⟩ (x, τ)) (Dks ⟨k.val + 1, by omega⟩ (x, y) * Us 1 (x, y)) y := by
      cases hsw : sw
      · simp only [Dks, Us, swMap, hsw, Bool.false_eq_true, ↓reduceIte, ContinuousLinearMap.id_apply]
        exact hDk_d i k hx hy
      · simp only [Dks, Us, swMap, hsw, ↓reduceIte, ContinuousLinearMap.prod_apply,
          ContinuousLinearMap.coe_snd', ContinuousLinearMap.coe_fst', h10]
        exact ⟨(hDk_d i k hy hx).2, (hDk_d i k hy hx).1⟩
    have hZ_sm_at {x y : ℝ} (hx : x ∈ Metric.ball (0 : ℝ) δ₁) (hy : y ∈ Metric.ball (0 : ℝ) δ₁) :
        ContDiffAt ℝ ∞ (Z ∘ swMap) (x, y) := by
      have hsw' := hsw_ball hx hy
      exact (hball_an (hmem_sq1 hsw'.1 hsw'.2)).contDiffAt.comp (x, y) swMap.contDiff.contDiffAt
    have hξs_sm {x y : ℝ} (hx : x ∈ Metric.ball (0 : ℝ) δ₁) (hy : y ∈ Metric.ball (0 : ℝ) δ₁) :
        ContDiffAt ℝ ∞ ξs (x, y) := by
      let c : Fin 2 := if b i then 1 else 0
      have heq : ξs = fun q => (Z ∘ swMap) q (Sheet.slot (i, Sum.inl c)) - zX z₀ i c := by
        funext q; cases hbi : b i <;> simp [ξs, ξ, along, c, hbi, zX]
      rw [heq]
      exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 36 => ℝ) (Sheet.slot (i, Sum.inl c))).contDiff.contDiffAt.comp
        (x, y) (hZ_sm_at hx hy)).sub contDiffAt_const
    have hηs_sm {x y : ℝ} (hx : x ∈ Metric.ball (0 : ℝ) δ₁) (hy : y ∈ Metric.ball (0 : ℝ) δ₁) :
        ContDiffAt ℝ ∞ ηs (x, y) := by
      let c : Fin 2 := if !(b i) then 1 else 0
      have heq : ηs = fun q => (Z ∘ swMap) q (Sheet.slot (i, Sum.inl c)) - zX z₀ i c := by
        funext q; cases hbi : b i <;> simp [ηs, η, along, c, hbi, zX]
      rw [heq]
      exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 36 => ℝ) (Sheet.slot (i, Sum.inl c))).contDiff.contDiffAt.comp
        (x, y) (hZ_sm_at hx hy)).sub contDiffAt_const
    have hDks_sm (k : Fin 4) {x y : ℝ} (hx : x ∈ Metric.ball (0 : ℝ) δ₁) (hy : y ∈ Metric.ball (0 : ℝ) δ₁) :
        ContDiffAt ℝ ∞ (Dks k) (x, y) :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 36 => ℝ) (Sheet.slot (i, Sum.inr k))).contDiff.contDiffAt.comp
        (x, y) (hZ_sm_at hx hy)
    -- Smooth 2D map `H (x, y) := (ξs (x, y), y)` has invertible derivative `L` at `(0, 0)`!
    let H : ℝ × ℝ → ℝ × ℝ := fun q => (ξs q, q.2)
    have hH_sm : ContDiffAt ℝ ∞ H (0, 0) :=
      (hξs_sm (Metric.mem_ball_self hδ₁) (Metric.mem_ball_self hδ₁)).prodMk contDiffAt_snd
    have hH0 : H (0, 0) = (0, 0) := by
      simp [H, ξs, ξ, hsw0, hZ0, along]
    let L : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) :=
      ContinuousLinearEquiv.equivOfInverse
        ((u0 • ContinuousLinearMap.fst ℝ ℝ ℝ + u1 • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
          (ContinuousLinearMap.snd ℝ ℝ ℝ))
        (((u0⁻¹ • ContinuousLinearMap.fst ℝ ℝ ℝ - (u1 / u0) • ContinuousLinearMap.snd ℝ ℝ ℝ)).prod
          (ContinuousLinearMap.snd ℝ ℝ ℝ))
        (fun p => by ext <;> simp [sub_eq_add_neg]; field_simp [hu0_ne]; ring)
        (fun p => by ext <;> simp [sub_eq_add_neg]; field_simp [hu0_ne]; ring)
    have hH_fd : HasFDerivAt H L.toContinuousLinearMap (0, 0) := by
      have hξ_fd : HasFDerivAt ξs (u0 • ContinuousLinearMap.fst ℝ ℝ ℝ + u1 • ContinuousLinearMap.snd ℝ ℝ ℝ) (0, 0) := by
        have hdiff := (hξs_sm (Metric.mem_ball_self hδ₁) (Metric.mem_ball_self hδ₁)).differentiableAt (by simp)
        have hline0 : HasDerivAt (fun τ : ℝ => (τ, (0 : ℝ))) (1, 0) 0 :=
          (hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) (0 : ℝ))
        have hline1 : HasDerivAt (fun τ : ℝ => ((0 : ℝ), τ)) (0, 1) 0 :=
          (hasDerivAt_const (0 : ℝ) (0 : ℝ)).prodMk (hasDerivAt_id (0 : ℝ))
        have hfd0 : HasFDerivAt ξs (fderiv ℝ ξs (0, 0)) ((fun τ : ℝ => (τ, (0 : ℝ))) 0) := hdiff.hasFDerivAt
        have hfd1 : HasFDerivAt ξs (fderiv ℝ ξs (0, 0)) ((fun τ : ℝ => ((0 : ℝ), τ)) 0) := hdiff.hasFDerivAt
        have hd0 : HasDerivAt (fun τ : ℝ => ξs (τ, 0)) (fderiv ℝ ξs (0, 0) (1, 0)) 0 :=
          show HasDerivAt (ξs ∘ fun τ : ℝ => (τ, (0 : ℝ))) _ 0 from
            HasFDerivAt.comp_hasDerivAt (𝕜 := ℝ) (l := ξs) (f := fun τ : ℝ => (τ, (0 : ℝ))) (0 : ℝ) hfd0 hline0
        have hd1 : HasDerivAt (fun τ : ℝ => ξs (0, τ)) (fderiv ℝ ξs (0, 0) (0, 1)) 0 :=
          hfd1.comp_hasDerivAt (0 : ℝ) hline1
        have heq0 : fderiv ℝ ξs (0, 0) (1, 0) = u0 := by
          have := hd0.unique (hξs_d (Metric.mem_ball_self hδ₁) (Metric.mem_ball_self hδ₁)).1
          rw [this]; cases hsw : sw <;> simp [Us, u0, hsw0, hsw]
        have heq1 : fderiv ℝ ξs (0, 0) (0, 1) = u1 := by
          have := hd1.unique (hξs_d (Metric.mem_ball_self hδ₁) (Metric.mem_ball_self hδ₁)).2
          rw [this]; cases hsw : sw <;> simp [Us, u1, hsw0, hsw]
        convert hdiff.hasFDerivAt using 1
        ext <;> simp [heq0, heq1]
      exact hξ_fd.prodMk hasFDerivAt_snd
    have hH_strict : HasStrictFDerivAt H L.toContinuousLinearMap (0, 0) :=
      hH_fd.fderiv ▸ (hH_sm.hasStrictFDerivAt (by simp))
    let R := hH_strict.toOpenPartialHomeomorph H
    have h0_src : ((0 : ℝ), (0 : ℝ)) ∈ R.source := hH_strict.mem_toOpenPartialHomeomorph_source
    have h0_tgt : ((0 : ℝ), (0 : ℝ)) ∈ R.target := by
      have := R.map_source h0_src; simpa [R, hH0] using this
    have hRinv_0 : R.symm (0, 0) = (0, 0) := by
      have := R.left_inv h0_src; simpa [R, hH0] using this
    have hRinv_sm : ContDiffAt ℝ ∞ R.symm (0, 0) := by
      have hli : ContDiffAt ℝ ∞ (hH_strict.localInverse H L (0, 0)) (H (0, 0)) :=
        hH_sm.to_localInverse hH_fd (by simp)
      have heq_symm : (R.symm : ℝ × ℝ → ℝ × ℝ) = hH_strict.localInverse H L (0, 0) := rfl
      rw [heq_symm]; rwa [hH0] at hli
    -- Extract a uniform small box `ball 0 ε × ball 0 ε ⊆ R.target` mapping into `ball 0 δ₁ × ball 0 δ₁`!
    have hRinv_tend : Tendsto R.symm (𝓝 ((0 : ℝ), (0 : ℝ))) (𝓝 ((0 : ℝ), (0 : ℝ))) := by
      simpa [hRinv_0] using hRinv_sm.continuousAt.tendsto
    have htgt_ev : ∀ᶠ q in 𝓝 ((0 : ℝ), (0 : ℝ)), q ∈ R.target := R.open_target.mem_nhds h0_tgt
    have hbox_ev : ∀ᶠ q in 𝓝 ((0 : ℝ), (0 : ℝ)),
        q ∈ R.target ∧ R.symm q ∈ Metric.ball ((0 : ℝ), (0 : ℝ)) δ₁ ∧ ContDiffAt ℝ 1 R.symm q :=
      htgt_ev.and
        ((hRinv_tend.eventually (Metric.ball_mem_nhds ((0 : ℝ), (0 : ℝ)) hδ₁)).and
          ((hRinv_sm.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).eventually (by decide)))
    obtain ⟨ε, hε, hbox⟩ := Metric.mem_nhds_iff.mp hbox_ev
    have hmem_box {x y : ℝ} (hx : x ∈ Metric.ball (0 : ℝ) ε) (hy : y ∈ Metric.ball (0 : ℝ) ε) :
        (x, y) ∈ Metric.ball ((0 : ℝ), (0 : ℝ)) ε := by
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
      exact ⟨Metric.mem_ball.mp hx, Metric.mem_ball.mp hy⟩
    have hRinv_prop {x y : ℝ} (hx : x ∈ Metric.ball (0 : ℝ) ε) (hy : y ∈ Metric.ball (0 : ℝ) ε) :
        ξs (R.symm (x, y)) = x ∧ (R.symm (x, y)).2 = y ∧
        (R.symm (x, y)).1 ∈ Metric.ball (0 : ℝ) δ₁ ∧ (R.symm (x, y)).2 ∈ Metric.ball (0 : ℝ) δ₁ ∧
        DifferentiableAt ℝ R.symm (x, y) := by
      have ⟨htgt, hball_δ, hc1⟩ := hbox (hmem_box hx hy)
      have hright : H (R.symm (x, y)) = (x, y) := R.right_inv htgt
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff] at hball_δ
      exact ⟨congrArg Prod.fst hright, congrArg Prod.snd hright,
        Metric.mem_ball.mpr hball_δ.1, Metric.mem_ball.mpr hball_δ.2, hc1.differentiableAt (by decide)⟩
    -- Define `fi x := ηs (R.symm (x, 0))`!
    let fi : ℝ → ℝ := fun x => ηs (R.symm (x, 0))
    have hfi0 : fi 0 = 0 := by simp [fi, hRinv_0, ηs, η, hsw0, hZ0, along]
    have hfi_sm : ∀ᶠ x in 𝓝 (0 : ℝ), ContDiffAt ℝ ∞ fi x := by
      have hH_an : AnalyticAt ℝ H (0, 0) := by
        have hξ_an : AnalyticAt ℝ ξs (0, 0) := by
          let c : Fin 2 := if b i then 1 else 0
          have heq : ξs = fun p => Z (swMap p) (Sheet.slot (i, Sum.inl c)) - zX z₀ i c := by
            funext p; cases hbi : b i <;> simp [ξs, ξ, along, c, hbi, zX]
          rw [heq]
          have hsw_an : AnalyticAt ℝ swMap (0, 0) := swMap.toContinuousLinearMap.analyticAt (0, 0)
          have hZ_sw : AnalyticAt ℝ (fun p => Z (swMap p)) (0, 0) :=
            show AnalyticAt ℝ (Z ∘ swMap) (0, 0) from
              AnalyticAt.comp (g := Z) (f := swMap) (by simpa [hsw0] using hZ_an) hsw_an
          exact (show AnalyticAt ℝ ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 36 => ℝ)
              (Sheet.slot (i, Sum.inl c))) ∘ fun p => Z (swMap p)) (0, 0) from
            ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 36 => ℝ)
              (Sheet.slot (i, Sum.inl c))).analyticAt _).comp hZ_sw).sub analyticAt_const
        exact hξ_an.prod analyticAt_snd
      have hRinv_an : AnalyticAt ℝ R.symm (0, 0) := by
        have hli : ContDiffAt ℝ ω (hH_strict.localInverse H L (0, 0)) (H (0, 0)) :=
          (hH_an.contDiffAt (n := ω)).to_localInverse hH_fd (by simp)
        have heq_symm : (R.symm : ℝ × ℝ → ℝ × ℝ) = hH_strict.localInverse H L (0, 0) := rfl
        rw [heq_symm]; rw [hH0] at hli; exact hli.analyticAt
      have hηs_an : AnalyticAt ℝ ηs (0, 0) := by
        let c : Fin 2 := if !(b i) then 1 else 0
        have heq : ηs = fun p => Z (swMap p) (Sheet.slot (i, Sum.inl c)) - zX z₀ i c := by
          funext p; cases hbi : b i <;> simp [ηs, η, along, c, hbi, zX]
        rw [heq]
        have hsw_an : AnalyticAt ℝ swMap (0, 0) := swMap.toContinuousLinearMap.analyticAt (0, 0)
        have hZ_sw : AnalyticAt ℝ (fun p => Z (swMap p)) (0, 0) :=
          show AnalyticAt ℝ (Z ∘ swMap) (0, 0) from
            AnalyticAt.comp (g := Z) (f := swMap) (by simpa [hsw0] using hZ_an) hsw_an
        exact (show AnalyticAt ℝ ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 36 => ℝ)
            (Sheet.slot (i, Sum.inl c))) ∘ fun p => Z (swMap p)) (0, 0) from
          ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 36 => ℝ)
            (Sheet.slot (i, Sum.inl c))).analyticAt _).comp hZ_sw).sub analyticAt_const
      have hline_an : AnalyticAt ℝ (fun x : ℝ => (x, (0 : ℝ))) 0 := analyticAt_id.prod analyticAt_const
      have h1 : AnalyticAt ℝ (fun x : ℝ => R.symm (x, 0)) 0 :=
        show AnalyticAt ℝ (R.symm ∘ fun x : ℝ => (x, (0 : ℝ))) 0 from
          AnalyticAt.comp (g := R.symm) (f := fun x : ℝ => (x, (0 : ℝ))) hRinv_an hline_an
      have h2 : AnalyticAt ℝ ηs (R.symm (0, 0)) := by rwa [hRinv_0]
      have hfi_an : AnalyticAt ℝ fi 0 :=
        show AnalyticAt ℝ (ηs ∘ fun x : ℝ => R.symm (x, 0)) 0 from
          AnalyticAt.comp (g := ηs) (f := fun x : ℝ => R.symm (x, 0)) h2 h1
      exact hfi_an.eventually_analyticAt.mono fun x hx => hx.contDiffAt
    -- Generic 2D chain-rule helper along any smooth `g : ℝ × ℝ → ℝ` satisfying `∂_r g = G * Us r`!
    have hchain_box {g G : ℝ × ℝ → ℝ}
        (hg_sm : ∀ {a c}, a ∈ Metric.ball (0 : ℝ) δ₁ → c ∈ Metric.ball (0 : ℝ) δ₁ → ContDiffAt ℝ ∞ g (a, c))
        (hg_d : ∀ {a c}, a ∈ Metric.ball (0 : ℝ) δ₁ → c ∈ Metric.ball (0 : ℝ) δ₁ →
          HasDerivAt (fun τ => g (τ, c)) (G (a, c) * Us 0 (a, c)) a ∧
          HasDerivAt (fun τ => g (a, τ)) (G (a, c) * Us 1 (a, c)) c)
        {x y : ℝ} (hx : x ∈ Metric.ball (0 : ℝ) ε) (hy : y ∈ Metric.ball (0 : ℝ) ε) :
        HasDerivAt (fun τ => g (R.symm (τ, y))) (G (R.symm (x, y))) x ∧
        HasDerivAt (fun τ => g (R.symm (x, τ))) 0 y := by
      have ⟨hξ_eq, hy_eq, h1δ, h2δ, hdiffR⟩ := hRinv_prop hx hy
      set q := R.symm (x, y)
      have hq_eq : (q.1, q.2) = q := Prod.eta q
      have hfg_fd (f_in : ℝ × ℝ → ℝ) {d0 d1 : ℝ}
          (hfsm : ContDiffAt ℝ ∞ f_in q)
          (hfd0 : HasDerivAt (fun τ => f_in (τ, q.2)) d0 q.1)
          (hfd1 : HasDerivAt (fun τ => f_in (q.1, τ)) d1 q.2) :
          HasFDerivAt f_in (d0 • ContinuousLinearMap.fst ℝ ℝ ℝ + d1 • ContinuousLinearMap.snd ℝ ℝ ℝ) q := by
        have hdiff := hfsm.differentiableAt (by simp)
        have h0 := hdiff.hasFDerivAt.comp_hasDerivAt q.1
          (by simpa [hq_eq] using (hasDerivAt_id q.1).prodMk (hasDerivAt_const q.1 q.2))
        have h1 := hdiff.hasFDerivAt.comp_hasDerivAt q.2
          (by simpa [hq_eq] using (hasDerivAt_const q.2 q.1).prodMk (hasDerivAt_id q.2))
        have he0 : fderiv ℝ f_in q (1, 0) = d0 := h0.unique hfd0
        have he1 : fderiv ℝ f_in q (0, 1) = d1 := h1.unique hfd1
        convert hdiff.hasFDerivAt using 1
        ext <;> simp [he0, he1]
      have hg_fd := hfg_fd g (by simpa [hq_eq] using hg_sm h1δ h2δ)
        (by simpa [hq_eq] using (hg_d h1δ h2δ).1) (by simpa [hq_eq] using (hg_d h1δ h2δ).2)
      have hξ_fd := hfg_fd ξs (by simpa [hq_eq] using hξs_sm h1δ h2δ)
        (by simpa [hq_eq] using (hξs_d h1δ h2δ).1) (by simpa [hq_eq] using (hξs_d h1δ h2δ).2)
      have hRx : HasDerivAt (fun τ => R.symm (τ, y)) (fderiv ℝ R.symm (x, y) (1, 0)) x :=
        hdiffR.hasFDerivAt.comp_hasDerivAt x ((hasDerivAt_id x).prodMk (hasDerivAt_const x y))
      have hRy : HasDerivAt (fun τ => R.symm (x, τ)) (fderiv ℝ R.symm (x, y) (0, 1)) y :=
        hdiffR.hasFDerivAt.comp_hasDerivAt y ((hasDerivAt_const y x).prodMk (hasDerivAt_id y))
      have hξ_dx : HasDerivAt (fun τ => ξs (R.symm (τ, y))) 1 x :=
        (hasDerivAt_id x).congr_of_eventuallyEq
          (Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hx) fun τ hτ => (hRinv_prop hτ hy).1)
      have hξ_dy : HasDerivAt (fun τ => ξs (R.symm (x, τ))) 0 y :=
        (hasDerivAt_const y x).congr_of_eventuallyEq
          (Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hy) fun τ hτ => (hRinv_prop hx hτ).1)
      have hξ_dx' : HasDerivAt (fun τ => ξs (R.symm (τ, y)))
          ((Us 0 q • ContinuousLinearMap.fst ℝ ℝ ℝ + Us 1 q • ContinuousLinearMap.snd ℝ ℝ ℝ)
            (fderiv ℝ R.symm (x, y) (1, 0))) x :=
        show HasDerivAt (ξs ∘ fun τ => R.symm (τ, y)) _ x from hξ_fd.comp_hasDerivAt x hRx
      have hξ_dy' : HasDerivAt (fun τ => ξs (R.symm (x, τ)))
          ((Us 0 q • ContinuousLinearMap.fst ℝ ℝ ℝ + Us 1 q • ContinuousLinearMap.snd ℝ ℝ ℝ)
            (fderiv ℝ R.symm (x, y) (0, 1))) y :=
        show HasDerivAt (ξs ∘ fun τ => R.symm (x, τ)) _ y from hξ_fd.comp_hasDerivAt y hRy
      have hpair_x := hξ_dx'.unique hξ_dx
      have hpair_y := hξ_dy'.unique hξ_dy
      simp only [add_apply, smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
        smul_eq_mul] at hpair_x hpair_y
      constructor
      · have hcomp : HasDerivAt (fun τ => g (R.symm (τ, y)))
            (((G q * Us 0 q) • ContinuousLinearMap.fst ℝ ℝ ℝ + (G q * Us 1 q) • ContinuousLinearMap.snd ℝ ℝ ℝ)
              (fderiv ℝ R.symm (x, y) (1, 0))) x := hg_fd.comp_hasDerivAt x hRx
        refine hcomp.congr_deriv ?_
        simp only [add_apply, smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul]
        linear_combination G q * hpair_x
      · have hcomp : HasDerivAt (fun τ => g (R.symm (x, τ)))
            (((G q * Us 0 q) • ContinuousLinearMap.fst ℝ ℝ ℝ + (G q * Us 1 q) • ContinuousLinearMap.snd ℝ ℝ ℝ)
              (fderiv ℝ R.symm (x, y) (0, 1))) y := hg_fd.comp_hasDerivAt y hRy
        refine hcomp.congr_deriv ?_
        simp only [add_apply, smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul]
        linear_combination G q * hpair_y
    -- From `hchain_box`: `y ↦ ηs (R.symm (x, y))` and `y ↦ Dks 0 (R.symm (x, y))` are constant on `ball 0 ε`!
    have hη_const {x y : ℝ} (hx : x ∈ Metric.ball (0 : ℝ) ε) (hy : y ∈ Metric.ball (0 : ℝ) ε) :
        ηs (R.symm (x, y)) = fi x :=
      const_of_hasDerivAt_zero_on_ball (f := fun τ => ηs (R.symm (x, τ))) hε (fun τ hτ =>
        (hchain_box (g := ηs) (G := Dks 0) (fun ha hc => hηs_sm ha hc) (fun ha hc => hηs_d ha hc) hx hτ).2) y hy
    have hD0_const {x y : ℝ} (hx : x ∈ Metric.ball (0 : ℝ) ε) (hy : y ∈ Metric.ball (0 : ℝ) ε) :
        Dks 0 (R.symm (x, y)) = Dks 0 (R.symm (x, 0)) :=
      const_of_hasDerivAt_zero_on_ball (f := fun τ => Dks 0 (R.symm (x, τ))) hε (fun τ hτ =>
        (hchain_box (g := Dks 0) (G := Dks 1) (fun ha hc => hDks_sm 0 ha hc) (fun ha hc => hDks_d 0 ha hc) hx hτ).2) y hy
    -- Derivatives of `fi` along `ball 0 ε`: `iteratedDeriv (k + 1) fi x = Dks k (R.symm (x, 0))`!
    have hfi_d1 {x : ℝ} (hx : x ∈ Metric.ball (0 : ℝ) ε) : deriv fi x = Dks 0 (R.symm (x, 0)) :=
      (hchain_box (g := ηs) (G := Dks 0) (fun ha hc => hηs_sm ha hc)
        (fun ha hc => hηs_d ha hc) hx (Metric.mem_ball_self hε)).1.deriv
    have hfi_dk : ∀ k : Fin 4, ∀ x ∈ Metric.ball (0 : ℝ) ε,
        iteratedDeriv (k.val + 1) fi x = Dks k (R.symm (x, 0)) := by
      intro ⟨kv, hkv⟩
      induction kv with
      | zero => intro x hx; simpa [iteratedDeriv_one] using hfi_d1 hx
      | succ m ih =>
        intro x hx
        have hprev : iteratedDeriv (m + 1) fi =ᶠ[𝓝 x] fun τ => Dks ⟨m, by omega⟩ (R.symm (τ, 0)) :=
          Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hx) fun τ hτ => ih (by omega) τ hτ
        rw [iteratedDeriv_succ, hprev.deriv_eq]
        exact (hchain_box (g := Dks ⟨m, by omega⟩) (G := Dks ⟨m + 1, hkv⟩)
          (fun ha hc => hDks_sm ⟨m, by omega⟩ ha hc)
          (fun ha hc => hDks_d ⟨m, by omega⟩ ha hc) hx (Metric.mem_ball_self hε)).1.deriv
    have hfi_jets : ∀ k : Fin 4, iteratedDeriv (k.val + 1) fi 0 = z₀ (Sheet.slot (i, Sum.inr k)) := by
      intro k
      rw [hfi_dk k 0 (Metric.mem_ball_self hε), hRinv_0]
      simp [Dks, Dk, hsw0, hZ0]
    -- On a neighborhood of `(0, 0)`, `η i p = fi (ξ i p)` and `deriv fi (ξ i p) = Dk i 0 p`!
    have hnear_p : ∀ᶠ p in 𝓝 ((0 : ℝ), (0 : ℝ)), η i p = fi (ξ i p) ∧ deriv fi (ξ i p) = Dk i 0 p := by
      have hsw_tend : Tendsto swMap (𝓝 ((0 : ℝ), (0 : ℝ))) (𝓝 ((0 : ℝ), (0 : ℝ))) := by
        have hc : ContinuousAt swMap (0, 0) := swMap.continuous.continuousAt
        simpa [hsw0] using hc.tendsto
      have hHsw_cont : Tendsto (fun p : ℝ × ℝ => H (swMap p)) (𝓝 ((0 : ℝ), (0 : ℝ))) (𝓝 ((0 : ℝ), (0 : ℝ))) := by
        have hHt : Tendsto H (𝓝 ((0 : ℝ), (0 : ℝ))) (𝓝 ((0 : ℝ), (0 : ℝ))) := by
          simpa [hH0] using hH_sm.continuousAt.tendsto
        exact hHt.comp hsw_tend
      have hsw_src : ∀ᶠ p in 𝓝 ((0 : ℝ), (0 : ℝ)), swMap p ∈ R.source :=
        hsw_tend.eventually (R.open_source.mem_nhds h0_src)
      filter_upwards [hsw_src, hHsw_cont.eventually (Metric.ball_mem_nhds ((0 : ℝ), (0 : ℝ)) hε)] with p hp_src hp_box
      rw [Prod.dist_eq, max_lt_iff] at hp_box
      have hx : (H (swMap p)).1 ∈ Metric.ball (0 : ℝ) ε := Metric.mem_ball.mpr hp_box.1
      have hy : (H (swMap p)).2 ∈ Metric.ball (0 : ℝ) ε := Metric.mem_ball.mpr hp_box.2
      have hinv : R.symm (H (swMap p)) = swMap p := R.left_inv hp_src
      have hξ_id : (H (swMap p)).1 = ξ i p := by simp [H, ξs, hsw_inv]
      have h1 := hη_const hx hy
      rw [hinv, hξ_id] at h1
      have h2 := hD0_const hx hy
      rw [hinv, hξ_id] at h2
      rw [← hfi_d1 (by rwa [← hξ_id])] at h2
      exact ⟨by simpa [ηs, hsw_inv] using h1, by simpa [Dks, hsw_inv] using h2.symm⟩
    exact ⟨fi, hfi0, hfi_sm, hfi_jets, hnear_p⟩
  choose f hf0 hf_sm hf_jets hf_near using hbuild_one
  refine ⟨f, ξ, Z, hZ0, hZ_an, fun i => ⟨hf0 i, hf_sm i⟩, ?_, fun i => ⟨by simp [ξ, hZ0, along], ?_⟩, ?_, ?_⟩
  · funext slotIdx
    rcases hslot : Sheet.slot.symm slotIdx with ⟨i, c | k⟩
    · simp only [jetCoords, hslot, Sum.elim_inl, zX]
      have : Sheet.slot (i, Sum.inl c) = slotIdx := by rw [← hslot, Equiv.apply_symm_apply]
      rw [this]
    · simp only [jetCoords, hslot, Sum.elim_inr, hf_jets i k]
      have : Sheet.slot (i, Sum.inr k) = slotIdx := by rw [← hslot, Equiv.apply_symm_apply]
      rw [this]
  · let c : Fin 2 := if b i then 1 else 0
    have heq : ξ i = fun p => Z p (Sheet.slot (i, Sum.inl c)) - zX z₀ i c := by
      funext p; cases hbi : b i <;> simp [ξ, along, c, hbi, zX]
    rw [heq]
    exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 36 => ℝ) (Sheet.slot (i, Sum.inl c))).contDiff.contDiffAt.comp
      ((0 : ℝ), (0 : ℝ)) hZ_an.contDiffAt).sub contDiffAt_const
  · filter_upwards [Metric.ball_mem_nhds ((0 : ℝ), (0 : ℝ)) hδ₁] with p hp
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff] at hp
    exact hfree_ξ p.1 (Metric.mem_ball.mpr hp.1) p.2 (Metric.mem_ball.mpr hp.2)
  · have hall_near : ∀ᶠ p in 𝓝 ((0 : ℝ), (0 : ℝ)), ∀ i : Idx, η i p = f i (ξ i p) ∧ deriv (f i) (ξ i p) = Dk i 0 p :=
      eventually_all.mpr hf_near
    filter_upwards [Metric.ball_mem_nhds ((0 : ℝ), (0 : ℝ)) hδ₁, hall_near] with p hp hnear i
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff] at hp
    have hrow := (hsq1 (Metric.mem_ball.mpr hp.1) (Metric.mem_ball.mpr hp.2)).2.1 i
    refine ⟨?_, (hnear i).2, hrow⟩
    ext c
    have hη_eq := (hnear i).1
    cases hbi : b i <;> simp only [ξ, η, along, hbi, Bool.not_false, Bool.not_true, ↓reduceIte,
      Bool.false_eq_true, PiLp.sub_apply] at hη_eq <;> fin_cases c <;>
      simp [arc, basisVec, ξ, along, hbi] <;> linarith

end MinkowskiBilliard.V4
