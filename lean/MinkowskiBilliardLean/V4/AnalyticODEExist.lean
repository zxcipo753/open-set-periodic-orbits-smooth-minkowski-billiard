module

public import MinkowskiBilliardLean.V3.AnalyticODE
public import MinkowskiBilliardLean.V4.DensityJets
public import MinkowskiBilliardLean.V3.ReturnTransport
public import Mathlib.MeasureTheory.Function.Jacobian

/-! Real-analytic ODE existence (extending `V3.AnalyticODE.fixed` to construct local analytic
solutions `y'(t) = F (y t)` with `y 0 = y₀`, plus infinite-order jet uniqueness against any
smooth curve satisfying `y' = F ∘ y` to all orders at `0`), and preservation of Lebesgue
density points under `C^1` local diffeomorphisms (for arbitrary, possibly non-measurable sets). -/

@[expose] public section
noncomputable section
open Set Filter Topology Function Metric MeasureTheory
open scoped ContDiff
namespace MinkowskiBilliard.V4

open V3.AnalyticODE

section AnalyticODEExist

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Local real-analytic existence for an autonomous analytic ODE `y'(t) = F (y t)`, `y 0 = y₀`. -/
theorem exists_analytic_ode {F : E → E} {y₀ : E} (hF : AnalyticAt ℝ F y₀) :
    ∃ y : ℝ → E, y 0 = y₀ ∧ AnalyticAt ℝ y 0 ∧ ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt y (F (y t)) t := by
  obtain ⟨G, hG, hGe⟩ := superposition (x := y₀) hF
  let K : Path E → Path E := primitive ∘ G
  have hK : AnalyticAt ℝ K 0 := (primitive.analyticAt _).comp hG
  let H : ℝ × Path E → Path E := fun p => K p.2 - K 0
  let T : ℝ × Path E → ℝ × Path E := fun p => (p.1, p.2 - p.1 • H p)
  let I := ContinuousLinearEquiv.refl ℝ (ℝ × Path E)
  have hK' : AnalyticAt ℝ K ((0 : ℝ × Path E).2) := hK
  have hh : AnalyticAt ℝ H 0 := (hK'.comp analyticAt_snd).sub analyticAt_const
  have ha : AnalyticAt ℝ T 0 := analyticAt_fst.prod (analyticAt_snd.sub (analyticAt_fst.smul hh))
  have hd : HasFDerivAt T I.toContinuousLinearMap 0 := by
    have ht := (hasFDerivAt_fst (𝕜 := ℝ)).prodMk
      (hasFDerivAt_snd.sub (hasFDerivAt_fst.smul hh.differentiableAt.hasFDerivAt))
    convert ht using 1
    ext v <;> simp [I, H]
  have ht : HasStrictFDerivAt T I.toContinuousLinearMap 0 := hd.fderiv ▸ ha.hasStrictFDerivAt
  let R := ht.toOpenPartialHomeomorph T
  have h0 : (0 : ℝ × Path E) ∈ R.source := ht.mem_toOpenPartialHomeomorph_source
  obtain ⟨p, hp⟩ := ha
  have hi0 : AnalyticAt ℝ R.symm (R 0) := by
    apply (R.hasFPowerSeriesAt_symm h0 hp (i := I) _).analyticAt
    exact (continuousMultilinearCurryFin1 ℝ (ℝ × Path E) (ℝ × Path E)).eq_symm_apply.mpr
      (hp.hasFDerivAt.unique hd)
  have hz : R 0 = ((0 : ℝ), (0 : ℝ) • K 0) := by
    change T 0 = _
    simp [T]
  have hi : AnalyticAt ℝ R.symm ((0 : ℝ), (0 : ℝ) • K 0) := hz ▸ hi0
  let w : ℝ → Path E := fun t => (R.symm (t, t • K 0)).2
  have hw_an : AnalyticAt ℝ w 0 :=
    analyticAt_snd.comp (hi.comp (f := fun t : ℝ => (t, t • K 0))
      (analyticAt_id.prod (analyticAt_id.smul analyticAt_const)))
  have hw0 : w 0 = 0 := by
    have hL : R.symm (R 0) = 0 := R.left_inv h0
    simpa [w, hz] using congrArg Prod.snd hL
  have hw_cont : Tendsto w (𝓝 0) (𝓝 0) := by
    simpa [hw0] using hw_an.continuousAt.tendsto
  have hfixed : ∀ᶠ t in 𝓝 (0 : ℝ), w t = t • K (w t) := by
    have hpair : Tendsto (fun t : ℝ => (t, t • K 0)) (𝓝 0) (𝓝 (R 0)) := by
      rw [hz]; exact tendsto_id.prodMk_nhds (tendsto_id.smul tendsto_const_nhds)
    filter_upwards [hpair.eventually (R.open_target.mem_nhds (R.map_source h0))] with t ht_mem
    have hright : T (R.symm (t, t • K 0)) = (t, t • K 0) := R.right_inv ht_mem
    have hfst : (R.symm (t, t • K 0)).1 = t := congrArg Prod.fst hright
    have hsnd : w t - (R.symm (t, t • K 0)).1 • (K (w t) - K 0) = t • K 0 := congrArg Prod.snd hright
    rw [hfst, smul_sub] at hsnd
    have h1 : w t - t • K (w t) + t • K 0 = 0 + t • K 0 := by
      rw [zero_add]; rwa [sub_sub_eq_add_sub, add_sub_right_comm] at hsnd
    exact sub_eq_zero.mp (add_right_cancel h1)
  let ev1 : Path E →L[ℝ] E := ContinuousMap.evalCLM ℝ (1 : unitInterval)
  let y : ℝ → E := fun t => y₀ + ev1 (w t)
  have hy0 : y 0 = y₀ := by simp [y, ev1, hw0]
  have hy_an : AnalyticAt ℝ y 0 := analyticAt_const.add ((ev1.analyticAt _).comp hw_an)
  obtain ⟨r_src, hr_src, hball_src⟩ := Metric.mem_nhds_iff.mp (R.open_source.mem_nhds h0)
  obtain ⟨r_G, hr_G, hball_G⟩ := Metric.mem_nhds_iff.mp hGe
  let r_w : ℝ := min r_src r_G
  have hr_w : 0 < r_w := lt_min hr_src hr_G
  obtain ⟨δ₀, hδ₀, hball_t⟩ := Metric.mem_nhds_iff.mp
    ((hfixed.and (hw_cont.eventually (Metric.ball_mem_nhds 0 hr_w))).and
      (Metric.ball_mem_nhds (0 : ℝ) hr_src))
  have hscale : ∀ t ∈ Metric.ball (0 : ℝ) δ₀, ∀ a : unitInterval, w t a = w (t * a.1) 1 := by
    intro t ht a
    have ⟨⟨hfix_t, hwt_rw⟩, ht_rsrc⟩ := hball_t ht
    have hta_mem : t * a.1 ∈ Metric.ball (0 : ℝ) δ₀ := by
      rw [mem_ball_zero_iff, Real.norm_eq_abs] at ht ⊢
      rw [abs_mul, abs_of_nonneg a.2.1]
      exact (mul_le_of_le_one_right (abs_nonneg t) a.2.2).trans_lt ht
    have ⟨⟨hfix_ta, hwta_rw⟩, hta_rsrc⟩ := hball_t hta_mem
    let mul_a : unitInterval → unitInterval := fun s =>
      ⟨a.1 * s.1, mul_nonneg a.2.1 s.2.1, mul_le_of_le_one_right a.2.1 s.2.2 |>.trans a.2.2⟩
    have hmul_cont : Continuous mul_a :=
      Continuous.subtype_mk (continuous_const.mul continuous_subtype_val) _
    let p_a : Path E := (w t).comp ⟨mul_a, hmul_cont⟩
    have hpa_norm : ‖p_a‖ < r_w := by
      have hle : ‖p_a‖ ≤ ‖w t‖ := (ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun s =>
        ContinuousMap.norm_coe_le_norm (w t) (mul_a s)
      exact hle.trans_lt (mem_ball_zero_iff.mp hwt_rw)
    have hpa_G : ∀ s : unitInterval, G p_a s = F (y₀ + p_a s) :=
      hball_G (mem_ball_zero_iff.mpr (hpa_norm.trans_le (min_le_right _ _)))
    have hwt_G : ∀ s : unitInterval, G (w t) s = F (y₀ + w t s) :=
      hball_G (Metric.ball_subset_ball (min_le_right _ _) hwt_rw)
    have hpa_fix : p_a = (t * a.1) • K p_a := by
      ext s
      change w t (mul_a s) = (t * a.1) • ∫ u in (0 : ℝ)..s.1, V3.AnalyticODE.extend (G p_a) u
      have h1 : w t (mul_a s) = t • ∫ r in (0 : ℝ)..(a.1 * s.1), V3.AnalyticODE.extend (G (w t)) r := by
        have hv := congrArg (fun g : Path E => g (mul_a s)) hfix_t
        exact hv
      rw [h1]
      by_cases ha0 : a.1 = 0
      · simp [ha0]
      · have hch : ∫ r in (0 : ℝ)..(a.1 * s.1), V3.AnalyticODE.extend (G (w t)) r =
            a.1 • ∫ u in (0 : ℝ)..s.1, V3.AnalyticODE.extend (G (w t)) (a.1 * u) := by
          have hsub := intervalIntegral.integral_comp_mul_left
            (f := V3.AnalyticODE.extend (G (w t))) (a := (0 : ℝ)) (b := s.1) (c := a.1) ha0
          simp only [mul_zero] at hsub
          calc ∫ r in (0 : ℝ)..(a.1 * s.1), V3.AnalyticODE.extend (G (w t)) r
              = a.1 • (a.1⁻¹ • ∫ r in (0 : ℝ)..(a.1 * s.1), V3.AnalyticODE.extend (G (w t)) r) :=
                (smul_inv_smul₀ ha0 _).symm
            _ = a.1 • ∫ u in (0 : ℝ)..s.1, V3.AnalyticODE.extend (G (w t)) (a.1 * u) := by rw [← hsub]
        rw [hch, smul_smul]
        congr 1
        apply intervalIntegral.integral_congr
        intro u hu
        rw [Set.uIcc_of_le s.2.1] at hu
        have hu_mem : u ∈ Set.Icc (0 : ℝ) 1 := ⟨hu.1, hu.2.trans s.2.2⟩
        have hau_mem : a.1 * u ∈ Set.Icc (0 : ℝ) 1 :=
          ⟨mul_nonneg a.2.1 hu_mem.1, (mul_le_of_le_one_right a.2.1 hu_mem.2).trans a.2.2⟩
        have h_eq1 : V3.AnalyticODE.extend (G (w t)) (a.1 * u) = G (w t) ⟨a.1 * u, hau_mem⟩ := by
          simp [V3.AnalyticODE.extend, Set.projIcc_of_mem zero_le_one hau_mem]
        have h_eq2 : V3.AnalyticODE.extend (G p_a) u = G p_a ⟨u, hu_mem⟩ := by
          simp [V3.AnalyticODE.extend, Set.projIcc_of_mem zero_le_one hu_mem]
        change V3.AnalyticODE.extend (G (w t)) (a.1 * u) = V3.AnalyticODE.extend (G p_a) u
        rw [h_eq1, h_eq2, hwt_G, hpa_G]
        rfl
    have hmem1 : (t * a.1, p_a) ∈ R.source := by
      apply hball_src
      rw [mem_ball_zero_iff, Prod.norm_def, max_lt_iff]
      exact ⟨mem_ball_zero_iff.mp hta_rsrc, hpa_norm.trans_le (min_le_left _ _)⟩
    have hmem2 : (t * a.1, w (t * a.1)) ∈ R.source := by
      apply hball_src
      rw [mem_ball_zero_iff, Prod.norm_def, max_lt_iff]
      exact ⟨mem_ball_zero_iff.mp hta_rsrc, (mem_ball_zero_iff.mp hwta_rw).trans_le (min_le_left _ _)⟩
    have hT_eq : R (t * a.1, p_a) = R (t * a.1, w (t * a.1)) := by
      change T (t * a.1, p_a) = T (t * a.1, w (t * a.1))
      refine Prod.ext rfl ?_
      dsimp only [T, H]
      rw [smul_sub, smul_sub, ← hpa_fix, ← hfix_ta, sub_sub_cancel, sub_sub_cancel]
    have hpeq : p_a = w (t * a.1) := congrArg Prod.snd (R.injOn hmem1 hmem2 hT_eq)
    have h1 := congrArg (fun g : Path E => g 1) hpeq
    simpa [p_a, mul_a] using h1
  have hint_eq : ∀ τ ∈ Metric.ball (0 : ℝ) δ₀, y τ = y₀ + ∫ u in (0 : ℝ)..τ, F (y u) := by
    intro τ hτ
    have ⟨⟨hfix_τ, hwτ_rw⟩, _⟩ := hball_t hτ
    have hwτ_G : ∀ s : unitInterval, G (w τ) s = F (y₀ + w τ s) :=
      hball_G (Metric.ball_subset_ball (min_le_right _ _) hwτ_rw)
    change y₀ + w τ 1 = y₀ + ∫ u in (0 : ℝ)..τ, F (y u)
    congr 1
    have h1 : w τ 1 = τ • ∫ s in (0 : ℝ)..(1 : ℝ), V3.AnalyticODE.extend (G (w τ)) s :=
      congrArg (fun g : Path E => g 1) hfix_τ
    rw [h1]
    by_cases hτ0 : τ = 0
    · simp [hτ0]
    · have hsub := intervalIntegral.integral_comp_mul_left
        (f := fun u => F (y u)) (a := (0 : ℝ)) (b := (1 : ℝ)) (c := τ)
      simp only [mul_zero, mul_one] at hsub
      have h2 : ∫ s in (0 : ℝ)..(1 : ℝ), V3.AnalyticODE.extend (G (w τ)) s =
          ∫ s in (0 : ℝ)..(1 : ℝ), F (y (τ * s)) := by
        apply intervalIntegral.integral_congr
        intro s hs
        rw [Set.uIcc_of_le zero_le_one] at hs
        have h_eq : V3.AnalyticODE.extend (G (w τ)) s = G (w τ) ⟨s, hs⟩ := by
          simp [V3.AnalyticODE.extend, Set.projIcc_of_mem zero_le_one hs]
        change V3.AnalyticODE.extend (G (w τ)) s = F (y (τ * s))
        rw [h_eq, hwτ_G, hscale τ hτ ⟨s, hs⟩]; rfl
      rw [h2, hsub hτ0, smul_inv_smul₀ hτ0]
  have hFy_cont : ∀ᶠ τ in 𝓝 (0 : ℝ), ContinuousAt (fun u => F (y u)) τ := by
    have hFy_an : AnalyticAt ℝ (F ∘ y) 0 := (hy0.symm ▸ hF).comp hy_an
    obtain ⟨pF, rF, hpF⟩ := hFy_an
    filter_upwards [Metric.eball_mem_nhds 0 hpF.r_pos] with τ hτ
    exact (hpF.analyticAt_of_mem hτ).continuousAt
  obtain ⟨δ₁, hδ₁, hball_Fy⟩ := Metric.mem_nhds_iff.mp (hFy_cont.and (Metric.ball_mem_nhds (0 : ℝ) hδ₀))
  refine ⟨y, hy0, hy_an, ?_⟩
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ₁] with τ hτ
  have hint_near : y =ᶠ[𝓝 τ] fun r => y₀ + ∫ u in (0 : ℝ)..r, F (y u) := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hτ] with r hr
    exact hint_eq r (hball_Fy hr).2
  have hci : IntervalIntegrable (fun u => F (y u)) volume 0 τ := by
    apply ContinuousOn.intervalIntegrable
    intro u hu
    have hu_mem : u ∈ Metric.ball (0 : ℝ) δ₁ := by
      rw [mem_ball_zero_iff, Real.norm_eq_abs] at hτ ⊢
      have ⟨hτ1, hτ2⟩ := abs_lt.mp hτ
      rcases le_or_gt 0 τ with hge | hlt
      · rw [Set.uIcc_of_le hge] at hu
        rw [abs_of_nonneg hu.1]; linarith [hu.2]
      · rw [Set.uIcc_of_ge hlt.le] at hu
        rw [abs_of_nonpos hu.2]; linarith [hu.1]
    exact (hball_Fy hu_mem).1.continuousWithinAt
  have hstr : StronglyMeasurableAtFilter (fun u => F (y u)) (𝓝 τ) volume :=
    ContinuousOn.stronglyMeasurableAtFilter Metric.isOpen_ball
      (fun u hu => (hball_Fy hu).1.continuousWithinAt) τ hτ
  have hftc := intervalIntegral.integral_hasDerivAt_right hci hstr (hball_Fy hτ).1
  have hadd := (hasDerivAt_const τ y₀).fun_add hftc
  rw [zero_add] at hadd
  exact hadd.congr_of_eventuallyEq hint_near

omit [CompleteSpace E] in
/-- Infinite-order jet uniqueness: if `y` solves `y' = K ∘ y` near `0` and `z` solves
`iteratedDeriv m (deriv z) 0 = iteratedDeriv m (K ∘ z) 0` for all `m` with `y 0 = z 0`,
then `∀ m, iteratedDeriv m y 0 = iteratedDeriv m z 0`. -/
theorem ode_jet_unique {K : E → E} {y z : ℝ → E}
    (hK : ContDiffAt ℝ ∞ K (y 0))
    (hy_sm : ContDiffAt ℝ ∞ y 0) (hz_sm : ContDiffAt ℝ ∞ z 0)
    (h0 : y 0 = z 0)
    (hy_ode : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt y (K (y t)) t)
    (hz_ode : ∀ m : ℕ, iteratedDeriv m (deriv z) 0 = iteratedDeriv m (K ∘ z) 0) :
    ∀ m : ℕ, iteratedDeriv m y 0 = iteratedDeriv m z 0 := by
  have hdy : deriv y =ᶠ[𝓝 (0 : ℝ)] K ∘ y := hy_ode.mono fun _ h => h.deriv
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    cases m with
    | zero => simpa using h0
    | succ n =>
      rw [iteratedDeriv_succ', iteratedDeriv_succ', (hdy.iteratedDeriv n).eq_of_nhds, hz_ode n]
      have hyz : V3.VanishThrough (fun t => y t - z t) 0 n := by
        intro j hj
        have heq_j : iteratedDeriv j y 0 = iteratedDeriv j z 0 := ih j (Nat.lt_succ_of_le hj)
        have hsub := iteratedFDeriv_sub_at j (hy_sm.of_le (by simp : (j : ℕ∞ω) ≤ ∞))
          (hz_sm.of_le (by simp : (j : ℕ∞ω) ≤ ∞))
        change iteratedFDeriv ℝ j (y - z) 0 = 0
        rw [hsub, sub_eq_zero]
        refine ContinuousMultilinearMap.ext fun v => ?_
        have h1 : iteratedFDeriv ℝ j y 0 v = (∏ i : Fin j, v i) • iteratedDeriv j y 0 :=
          iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod
        have h2 : iteratedFDeriv ℝ j z 0 v = (∏ i : Fin j, v i) • iteratedDeriv j z 0 :=
          iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod
        rw [h1, h2, heq_j]
      have hpost := hyz.postcomp hy_sm hz_sm (h0 ▸ hK)
      have h0_fderiv : iteratedFDeriv ℝ n (K ∘ y - K ∘ z) 0 = 0 := hpost n le_rfl
      have hKy_sm : ContDiffAt ℝ ∞ (K ∘ y) 0 := hK.comp 0 hy_sm
      have hKz_sm : ContDiffAt ℝ ∞ (K ∘ z) 0 := (h0 ▸ hK).comp 0 hz_sm
      have hsub_K := iteratedFDeriv_sub_at n (hKy_sm.of_le (by simp : (n : ℕ∞ω) ≤ ∞))
        (hKz_sm.of_le (by simp : (n : ℕ∞ω) ≤ ∞))
      have hfeq : iteratedFDeriv ℝ n (K ∘ y) 0 = iteratedFDeriv ℝ n (K ∘ z) 0 :=
        sub_eq_zero.mp (hsub_K.symm.trans h0_fderiv)
      simp only [iteratedDeriv_eq_iteratedFDeriv, hfeq]

end AnalyticODEExist

section DensityTransport

open scoped NNReal

/-- A `C^1` local diffeomorphism preserves Lebesgue density points (for any set `S : Set E`,
without requiring `MeasurableSet S`). -/
theorem IsDensityPoint.comp_local_diffeo {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
    {μ : Measure E} [μ.IsAddHaarMeasure]
    {S : Set E} {τ : E → E} {x₀ y₀ : E} {e : E ≃L[ℝ] E}
    (hτ0 : τ x₀ = y₀) (hτ_sm : ∀ᶠ x in 𝓝 x₀, ContDiffAt ℝ (1 : ℕ∞ω) τ x)
    (hτ_fd : HasFDerivAt τ (e : E →L[ℝ] E) x₀)
    (hdens : IsDensityPoint μ S y₀) :
    IsDensityPoint μ (τ ⁻¹' S) x₀ := by
  have hstrict := hτ_sm.self_of_nhds.hasStrictFDerivAt' hτ_fd one_ne_zero
  let R := hstrict.toOpenPartialHomeomorph τ
  have hx₀_src : x₀ ∈ R.source := hstrict.mem_toOpenPartialHomeomorph_source
  have hσ_strict : HasStrictFDerivAt R.symm (e.symm : E →L[ℝ] E) y₀ := by
    rw [← hτ0]; exact hstrict.to_localInverse
  let L : ℝ := ‖(e : E →L[ℝ] E)‖ + 1
  have hL_pos : 0 < L := by positivity
  have hτ_lip : ∀ᶠ x in 𝓝 x₀, ‖τ x - y₀‖ ≤ L * ‖x - x₀‖ := by
    have hlo := hτ_fd.isLittleO.bound (show (0 : ℝ) < 1 from one_pos)
    filter_upwards [hlo] with x hx
    rw [hτ0] at hx
    calc ‖τ x - y₀‖ = ‖(τ x - y₀ - e (x - x₀)) + e (x - x₀)‖ := by abel_nf
      _ ≤ ‖τ x - y₀ - e (x - x₀)‖ + ‖e (x - x₀)‖ := norm_add_le _ _
      _ ≤ 1 * ‖x - x₀‖ + ‖(e : E →L[ℝ] E)‖ * ‖x - x₀‖ :=
          add_le_add hx (e.toContinuousLinearMap.le_opNorm _)
      _ = L * ‖x - x₀‖ := by dsimp [L]; ring
  let M : ℝ≥0 := ⟨|(e.symm : E →L[ℝ] E).det| + 1, by positivity⟩
  have hdet_lt : ENNReal.ofReal |(e.symm : E →L[ℝ] E).det| < (M : ENNReal) := by
    have hM_val : (M : ℝ) = |(e.symm : E →L[ℝ] E).det| + 1 := rfl
    rw [← ENNReal.ofReal_coe_nnreal, hM_val]
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith)
  have hvol_ev := MeasureTheory.addHaar_image_le_mul_of_det_lt μ (e.symm : E →L[ℝ] E) hdet_lt
  have hpos_ev : ∀ᶠ δ : ℝ≥0 in 𝓝[>] 0, (0 : ℝ≥0) < δ := self_mem_nhdsWithin
  obtain ⟨δ, hδ_pos, hvol_δ⟩ := (hpos_ev.and hvol_ev).exists
  have hδ_pos' : (0 : ℝ) < (δ : ℝ) := hδ_pos
  obtain ⟨r_σ2, hr_σ2, hball_σ2⟩ := Metric.mem_nhds_iff.mp (hσ_strict.isLittleO.bound hδ_pos')
  have happrox : ApproximatesLinearOn R.symm (e.symm : E →L[ℝ] E) (Metric.ball y₀ r_σ2) δ := by
    intro u hu v hv
    have hmem : (u, v) ∈ Metric.ball (y₀, y₀) r_σ2 := by
      rw [Metric.mem_ball] at hu hv ⊢
      rw [Prod.dist_eq]; exact max_lt hu hv
    simpa [dist_eq_norm, NNReal.coe_mk] using hball_σ2 hmem
  have hvol_sub : ∀ A ⊆ Metric.ball y₀ r_σ2, μ (R.symm '' A) ≤ (M : ENNReal) * μ A := fun A hA =>
    hvol_δ A R.symm (happrox.mono_set hA)
  obtain ⟨r_x, hr_x, hball_x⟩ := Metric.mem_nhds_iff.mp
    ((R.open_source.eventually_mem hx₀_src).and hτ_lip)
  let r₀ : ℝ := min r_x (r_σ2 / (2 * L))
  have hr₀ : 0 < r₀ := lt_min hr_x (div_pos hr_σ2 (by positivity))
  -- From `hdens`, `(1 : ENNReal) - μ (S ∩ closedBall y₀ (L * r)) / μ (closedBall y₀ (L * r)) → 0`!
  have hscale_lim : Tendsto (fun r : ℝ => L * r) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · simpa [mul_zero] using ((continuous_const_mul L).continuousAt (x := (0 : ℝ))).tendsto.mono_left
        nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with r hr; exact mul_pos hL_pos hr
  have hdens_Lr : Tendsto (fun r : ℝ => μ (S ∩ Metric.closedBall y₀ (L * r)) /
      μ (Metric.closedBall y₀ (L * r))) (𝓝[>] 0) (𝓝 1) := hdens.comp hscale_lim
  have hgap_Lr : Tendsto (fun r : ℝ => (1 : ENNReal) -
      μ (S ∩ Metric.closedBall y₀ (L * r)) / μ (Metric.closedBall y₀ (L * r))) (𝓝[>] 0) (𝓝 0) := by
    simpa using ENNReal.Tendsto.sub tendsto_const_nhds hdens_Lr (Or.inl ENNReal.one_ne_top)
  let C_fac : ENNReal := (M : ENNReal) * ENNReal.ofReal (L ^ Module.finrank ℝ E)
  have hC_ne_top : C_fac ≠ ⊤ := ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top
  have hzero_ub : Tendsto (fun r : ℝ => C_fac * ((1 : ENNReal) -
      μ (S ∩ Metric.closedBall y₀ (L * r)) / μ (Metric.closedBall y₀ (L * r)))) (𝓝[>] 0) (𝓝 0) := by
    simpa [mul_zero] using ENNReal.Tendsto.const_mul hgap_Lr (Or.inr hC_ne_top)
  have h1_lb : Tendsto (fun r : ℝ => (1 : ENNReal) - C_fac * ((1 : ENNReal) -
      μ (S ∩ Metric.closedBall y₀ (L * r)) / μ (Metric.closedBall y₀ (L * r)))) (𝓝[>] 0) (𝓝 1) := by
    simpa using ENNReal.Tendsto.sub tendsto_const_nhds hzero_ub (Or.inl ENNReal.one_ne_top)
  change Tendsto (fun r : ℝ => μ (τ ⁻¹' S ∩ Metric.closedBall x₀ r) / μ (Metric.closedBall x₀ r))
    (𝓝[>] 0) (𝓝 1)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h1_lb tendsto_const_nhds ?_ ?_
  · filter_upwards [Ioo_mem_nhdsGT hr₀] with r ⟨hr_pos, hr_lt⟩
    have hr_rx : r < r_x := hr_lt.trans_le (min_le_left _ _)
    have hLr_rσ : L * r < r_σ2 := by
      have h1 : r < r_σ2 / (2 * L) := hr_lt.trans_le (min_le_right _ _)
      have h2 := (lt_div_iff₀ (by positivity : 0 < 2 * L)).mp h1
      linarith
    let B_x := Metric.closedBall x₀ r
    let B_y := Metric.closedBall y₀ (L * r)
    have hBx_src : B_x ⊆ R.source := fun x hx => (hball_x (Metric.closedBall_subset_ball hr_rx hx)).1
    have hBx_By : τ '' B_x ⊆ B_y := by
      rintro _ ⟨x, hx, rfl⟩
      have hlip := (hball_x (Metric.closedBall_subset_ball hr_rx hx)).2
      rw [Metric.mem_closedBall, dist_eq_norm] at hx ⊢
      exact hlip.trans (mul_le_mul_of_nonneg_left hx hL_pos.le)
    let A := toMeasurable μ (τ ⁻¹' S ∩ B_x) ∩ B_x
    have hA_meas : MeasurableSet A := (measurableSet_toMeasurable μ _).inter measurableSet_closedBall
    have hA_sub : A ⊆ B_x := inter_subset_right
    have hSA_sub : τ ⁻¹' S ∩ B_x ⊆ A := subset_inter (subset_toMeasurable μ _) inter_subset_right
    have hμA : μ A = μ (τ ⁻¹' S ∩ B_x) := by
      apply le_antisymm _ (measure_mono hSA_sub)
      exact (measure_mono inter_subset_left).trans_eq (measure_toMeasurable _)
    -- `τ '' (B_x \ A) = R '' (B_x \ A)` is measurable, `⊆ B_y`, and disjoint from `S ∩ B_y`!
    have hD_meas : MeasurableSet (B_x \ A) := measurableSet_closedBall.diff hA_meas
    have hD_src : B_x \ A ⊆ R.source := Set.sdiff_subset.trans hBx_src
    have hImg_eq : τ '' (B_x \ A) = R '' (B_x \ A) := rfl
    have hImg_meas : MeasurableSet (τ '' (B_x \ A)) := by
      -- `R '' (B_x \ A) = (Subtype.val : R.target → E) '' ((R.toHomeomorphSourceTarget.symm) ⁻¹' (Subtype.val ⁻¹' (B_x \ A)))`
      have heq : τ '' (B_x \ A) = (Subtype.val : R.target → E) ''
          (R.toHomeomorphSourceTarget.symm ⁻¹' ((Subtype.val : R.source → E) ⁻¹' (B_x \ A))) := by
        ext y; constructor
        · rintro ⟨x, hx, rfl⟩
          have hx_src : x ∈ R.source := hD_src hx
          refine ⟨⟨R x, R.map_source hx_src⟩, ?_, rfl⟩
          change (R.toHomeomorphSourceTarget.symm ⟨R x, R.map_source hx_src⟩).1 ∈ B_x \ A
          have hli : R.symm (R x) = x := R.left_inv hx_src
          simpa [OpenPartialHomeomorph.toHomeomorphSourceTarget, hli] using hx
        · rintro ⟨⟨y, hy⟩, hmem, rfl⟩
          refine ⟨R.symm y, hmem, R.right_inv hy⟩
      rw [heq]
      exact R.open_target.measurableSet.subtype_image
        ((R.toHomeomorphSourceTarget.symm.continuous.measurable) (hD_meas.preimage measurable_subtype_coe))
    have hImg_sub_By : τ '' (B_x \ A) ⊆ B_y := (image_mono Set.sdiff_subset).trans hBx_By
    have hImg_sub_ball : τ '' (B_x \ A) ⊆ Metric.ball y₀ r_σ2 :=
      hImg_sub_By.trans (Metric.closedBall_subset_ball hLr_rσ)
    have hSBy_sub : S ∩ B_y ⊆ B_y \ (τ '' (B_x \ A)) := by
      rintro y ⟨hyS, hyBy⟩
      refine ⟨hyBy, ?_⟩
      rintro ⟨x, ⟨hxBx, hxNotA⟩, rfl⟩
      exact hxNotA (hSA_sub ⟨hyS, hxBx⟩)
    -- `μ (S ∩ B_y) + μ (τ '' (B_x \ A)) ≤ μ B_y`!
    have hsum_By : μ (S ∩ B_y) + μ (τ '' (B_x \ A)) ≤ μ B_y := by
      calc μ (S ∩ B_y) + μ (τ '' (B_x \ A))
          ≤ μ (B_y \ (τ '' (B_x \ A))) + μ (τ '' (B_x \ A)) := add_le_add_left (measure_mono hSBy_sub) _
        _ = μ ((B_y \ (τ '' (B_x \ A))) ∪ (τ '' (B_x \ A))) := by
            rw [measure_union disjoint_sdiff_self_left hImg_meas]
        _ = μ B_y := by rw [Set.sdiff_union_of_subset hImg_sub_By]
    have hImg_le_gap : μ (τ '' (B_x \ A)) ≤ μ B_y - μ (S ∩ B_y) :=
      ENNReal.le_sub_of_add_le_left (lt_of_le_of_lt (measure_mono inter_subset_right) measure_closedBall_lt_top).ne hsum_By
    -- Pull back `B_x \ A = R.symm '' (τ '' (B_x \ A))`!
    have hpull : B_x \ A ⊆ R.symm '' (τ '' (B_x \ A)) := by
      intro x hx
      exact ⟨τ x, ⟨x, hx, rfl⟩, R.left_inv (hD_src hx)⟩
    have hD_le : μ (B_x \ A) ≤ (M : ENNReal) * (μ B_y - μ (S ∩ B_y)) :=
      (measure_mono hpull).trans ((hvol_sub _ hImg_sub_ball).trans (by gcongr))
    -- Relate `μ B_y` and `μ B_x`:
    have hball_rel : μ B_y = ENNReal.ofReal (L ^ Module.finrank ℝ E) * μ B_x := by
      rw [μ.addHaar_closedBall y₀ (mul_pos hL_pos hr_pos).le, μ.addHaar_closedBall x₀ hr_pos.le,
        mul_pow, ENNReal.ofReal_mul (pow_nonneg hL_pos.le _), mul_assoc]
    have hBx_pos : μ B_x ≠ 0 :=
      ((measure_ball_pos μ x₀ hr_pos).trans_le (measure_mono Metric.ball_subset_closedBall)).ne'
    have hBx_fin : μ B_x ≠ ⊤ := measure_closedBall_lt_top.ne
    have hBy_pos : μ B_y ≠ 0 :=
      ((measure_ball_pos μ y₀ (mul_pos hL_pos hr_pos)).trans_le (measure_mono Metric.ball_subset_closedBall)).ne'
    have hBy_fin : μ B_y ≠ ⊤ := measure_closedBall_lt_top.ne
    have hL_pos_e : ENNReal.ofReal (L ^ Module.finrank ℝ E) ≠ 0 :=
      (ENNReal.ofReal_pos.mpr (pow_pos hL_pos _)).ne'
    have hdiv_D : μ (B_x \ A) / μ B_x ≤ C_fac * ((1 : ENNReal) - μ (S ∩ B_y) / μ B_y) := by
      have hsub_div : (μ B_y - μ (S ∩ B_y)) / μ B_y = 1 - μ (S ∩ B_y) / μ B_y := by
        rw [ENNReal.sub_div (fun _ _ => hBy_pos), ENNReal.div_self hBy_pos hBy_fin]
      rw [← hsub_div]
      set d_gap : ENNReal := μ B_y - μ (S ∩ B_y)
      calc μ (B_x \ A) / μ B_x
          ≤ ((M : ENNReal) * d_gap) / μ B_x := ENNReal.div_le_div_right hD_le _
        _ = C_fac * (d_gap / μ B_y) := by
            rw [hball_rel]
            simp only [C_fac, div_eq_mul_inv, ENNReal.mul_inv (Or.inl hL_pos_e) (Or.inl ENNReal.ofReal_ne_top)]
            have hc : ENNReal.ofReal (L ^ Module.finrank ℝ E) *
                (ENNReal.ofReal (L ^ Module.finrank ℝ E))⁻¹ = 1 :=
              ENNReal.mul_inv_cancel hL_pos_e ENNReal.ofReal_ne_top
            calc (M : ENNReal) * d_gap * (μ B_x)⁻¹
                = (M : ENNReal) * 1 * d_gap * (μ B_x)⁻¹ := by rw [mul_one]
              _ = (M : ENNReal) * (ENNReal.ofReal (L ^ Module.finrank ℝ E) *
                  (ENNReal.ofReal (L ^ Module.finrank ℝ E))⁻¹) * d_gap * (μ B_x)⁻¹ := by
                  rw [hc]
              _ = (M : ENNReal) * ENNReal.ofReal (L ^ Module.finrank ℝ E) *
                  (d_gap * ((ENNReal.ofReal (L ^ Module.finrank ℝ E))⁻¹ * (μ B_x)⁻¹)) := by
                  ring
    -- Finally `μ A / μ B_x + μ (B_x \ A) / μ B_x = 1`, hence `1 - C_fac * (...) ≤ μ A / μ B_x`!
    have hsplit_Bx : μ A + μ (B_x \ A) = μ B_x := by
      rw [← measure_union disjoint_sdiff_self_right hD_meas, Set.union_sdiff_cancel hA_sub]
    have hadd_one : μ (τ ⁻¹' S ∩ B_x) / μ B_x + μ (B_x \ A) / μ B_x = 1 := by
      rw [← hμA, ← ENNReal.add_div, hsplit_Bx, ENNReal.div_self hBx_pos hBx_fin]
    have hle1 : (1 : ENNReal) ≤ μ (τ ⁻¹' S ∩ B_x) / μ B_x + C_fac * ((1 : ENNReal) - μ (S ∩ B_y) / μ B_y) :=
      hadd_one.symm.le.trans (add_le_add_right hdiv_D _)
    exact tsub_le_iff_right.mpr hle1
  · filter_upwards [self_mem_nhdsWithin] with r hr
    have hpos : μ (Metric.closedBall x₀ r) ≠ 0 :=
      ((measure_ball_pos μ x₀ hr).trans_le (measure_mono Metric.ball_subset_closedBall)).ne'
    have hfin : μ (Metric.closedBall x₀ r) ≠ ⊤ := measure_closedBall_lt_top.ne
    calc μ (τ ⁻¹' S ∩ Metric.closedBall x₀ r) / μ (Metric.closedBall x₀ r)
        ≤ μ (Metric.closedBall x₀ r) / μ (Metric.closedBall x₀ r) :=
          ENNReal.div_le_div_right (measure_mono inter_subset_right) _
      _ = 1 := ENNReal.div_self hpos hfin

end DensityTransport

end MinkowskiBilliard.V4
