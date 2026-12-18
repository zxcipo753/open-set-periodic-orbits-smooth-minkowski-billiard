module

public import Mathlib.Analysis.Complex.Schwarz
public import Mathlib.Analysis.Calculus.UniformLimitsDeriv
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.ContDiff.RestrictScalars
public import Mathlib.Analysis.Normed.Group.FunctionSeries
public import Mathlib.Analysis.Calculus.MeanValue

/-! Complex Banach-space Schwarz / Cauchy derivative bounds, Weierstrass `C^∞` uniform-limit
    theorem on balls, real restriction jet inequalities, and quantitative holomorphic
    perturbation inversion (`w ↦ w + e(w)` with `‖e‖ ≤ M`). -/

@[expose] public section
noncomputable section
open Set Filter Topology Function Metric
open scoped ContDiff
namespace MinkowskiBilliard.V4

universe u

/-! ### 1. Weierstrass `C^∞` Theorem on Complex Banach Balls -/

theorem contDiffOn_of_tendstoUniformlyOn_ball_nat {E F : Type u}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    (k : ℕ) (c : E) :
    ∀ {R : ℝ} {f : ℕ → E → F} {g : E → F},
      (∀ n, ContDiffOn ℂ ∞ (f n) (ball c R)) →
      TendstoUniformlyOn f g atTop (ball c R) →
      ∀ {r : ℝ}, 0 < r → r < R → ContDiffOn ℂ k g (ball c r) := by
  induction k generalizing F with
  | zero =>
    intro R f g hf hlim r _ hrR
    simp only [Nat.cast_zero, contDiffOn_zero]
    exact (hlim.continuousOn (Eventually.of_forall fun n => (hf n).continuousOn).frequently).mono
      (ball_subset_ball hrR.le)
  | succ k ih =>
    intro R f g hf hlim r hr0 hrR
    let r₁ : ℝ := (r + R) / 2
    let ρ : ℝ := (R - r) / 2
    have hr1_gt : r < r₁ := by dsimp only [r₁]; linarith
    have hr1_lt : r₁ < R := by dsimp only [r₁]; linarith
    have hr1_pos : 0 < r₁ := hr0.trans hr1_gt
    have hρ_pos : 0 < ρ := by dsimp only [ρ]; linarith
    have hsub_ball : ∀ z ∈ ball c r₁, ball z ρ ⊆ ball c R := by
      intro z hz w hw
      rw [mem_ball] at hz hw ⊢
      have htri := dist_triangle w z c
      dsimp only [r₁, ρ] at hz hw
      linarith
    have hdiff_n : ∀ n, DifferentiableOn ℂ (f n) (ball c R) := fun n =>
      (hf n).differentiableOn (by simp)
    have huc_f : UniformCauchySeqOn f atTop (ball c R) := hlim.uniformCauchySeqOn
    have huc_df : UniformCauchySeqOn (fun n z => fderiv ℂ (f n) z) atTop (ball c r₁) := by
      rw [Metric.uniformCauchySeqOn_iff] at huc_f ⊢
      intro ε hε
      obtain ⟨N, hN⟩ := huc_f (ρ * ε / 4) (by positivity)
      refine ⟨N, fun a ha b hb z hz => ?_⟩
      have hsub := hsub_ball z hz
      have hd_ab : DifferentiableOn ℂ (fun w => f a w - f b w) (ball z ρ) :=
        ((hdiff_n a).sub (hdiff_n b)).mono hsub
      have hmaps : MapsTo (fun w => f a w - f b w) (ball z ρ)
          (closedBall (f a z - f b z) (ρ * ε / 2)) := by
        intro w hw
        rw [mem_closedBall, dist_eq_norm]
        have h1 : ‖f a w - f b w‖ < ρ * ε / 4 := by
          simpa [dist_eq_norm] using hN a ha b hb w (hsub hw)
        have h2 : ‖f a z - f b z‖ < ρ * ε / 4 := by
          simpa [dist_eq_norm] using hN a ha b hb z (hsub (mem_ball_self hρ_pos))
        have htri := norm_sub_le (f a w - f b w) (f a z - f b z)
        linarith
      have hsch := Complex.norm_fderiv_le_div_of_mapsTo_ball hd_ab hmaps hρ_pos
      have hda : DifferentiableAt ℂ (f a) z :=
        (hdiff_n a).differentiableAt (isOpen_ball.mem_nhds (ball_subset_ball hr1_lt.le hz))
      have hdb : DifferentiableAt ℂ (f b) z :=
        (hdiff_n b).differentiableAt (isOpen_ball.mem_nhds (ball_subset_ball hr1_lt.le hz))
      rw [fderiv_fun_sub hda hdb] at hsch
      rw [dist_eq_norm]
      have hdiv : ρ * ε / 2 / ρ = ε / 2 := by field_simp [hρ_pos.ne']
      rw [hdiv] at hsch
      linarith
    have hpw_ex : ∀ z ∈ ball c r₁, ∃ L : E →L[ℂ] F, Tendsto (fun n => fderiv ℂ (f n) z) atTop (𝓝 L) := by
      intro z hz
      exact cauchySeq_tendsto_of_complete (huc_df.cauchySeq hz)
    classical
    let L : E → (E →L[ℂ] F) := fun z =>
      if hz : z ∈ ball c r₁ then (hpw_ex z hz).choose else 0
    have hL_lim : TendstoUniformlyOn (fun n z => fderiv ℂ (f n) z) L atTop (ball c r₁) := by
      rw [Metric.tendstoUniformlyOn_iff]
      rw [Metric.uniformCauchySeqOn_iff] at huc_df
      intro ε hε
      obtain ⟨N, hN⟩ := huc_df (ε / 2) (half_pos hε)
      filter_upwards [eventually_ge_atTop N] with n hn z hz
      have hLz : Tendsto (fun m => fderiv ℂ (f m) z) atTop (𝓝 (L z)) := by
        dsimp only [L]; rw [dite_eq_left hz]; exact (hpw_ex z hz).choose_spec
      have hdist_le : dist (L z) (fderiv ℂ (f n) z) ≤ ε / 2 := by
        have hle : ∀ᶠ m in atTop, dist (fderiv ℂ (f m) z) (fderiv ℂ (f n) z) ≤ ε / 2 := by
          filter_upwards [eventually_ge_atTop N] with m hm
          exact (hN m hm n hn z hz).le
        exact le_of_tendsto (hLz.dist tendsto_const_nhds) hle
      linarith
    have hg_hfd : ∀ z ∈ ball c r₁, HasFDerivAt g (L z) z := by
      intro z hz
      refine hasFDerivAt_of_tendstoUniformlyOn (f := f) isOpen_ball hL_lim ?_ ?_ hz
      · intro n w hw
        exact ((hdiff_n n).differentiableAt (isOpen_ball.mem_nhds (ball_subset_ball hr1_lt.le hw))).hasFDerivAt
      · intro w hw
        exact hlim.tendsto_at (ball_subset_ball hr1_lt.le hw)
    have hfd_eq : EqOn (fderiv ℂ g) L (ball c r₁) := fun z hz => (hg_hfd z hz).fderiv
    have hfd_n_sm : ∀ n, ContDiffOn ℂ ∞ (fun z => fderiv ℂ (f n) z) (ball c r₁) := fun n =>
      ((hf n).mono (ball_subset_ball hr1_lt.le)).fderiv_of_isOpen isOpen_ball (by simp)
    have hL_cd : ContDiffOn ℂ k L (ball c r) := ih hfd_n_sm hL_lim hr0 hr1_gt
    have hg_diff : DifferentiableOn ℂ g (ball c r) := fun z hz =>
      (hg_hfd z (ball_subset_ball hr1_gt.le hz)).differentiableAt.differentiableWithinAt
    have hfd_cd : ContDiffOn ℂ k (fderiv ℂ g) (ball c r) :=
      hL_cd.congr (fun z hz => hfd_eq (ball_subset_ball hr1_gt.le hz))
    rw [Nat.cast_add, Nat.cast_one, contDiffOn_succ_iff_fderiv_of_isOpen isOpen_ball]
    exact ⟨hg_diff, fun h => absurd h (by simp), hfd_cd⟩

theorem contDiffOn_infty_of_tendstoUniformlyOn_ball {E F : Type u}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    {c : E} {R : ℝ} {f : ℕ → E → F} {g : E → F}
    (hf : ∀ n, ContDiffOn ℂ ∞ (f n) (ball c R))
    (hlim : TendstoUniformlyOn f g atTop (ball c R))
    {r : ℝ} (hr0 : 0 < r) (hrR : r < R) :
    ContDiffOn ℂ ∞ g (ball c r) :=
  contDiffOn_infty.mpr fun k => contDiffOn_of_tendstoUniformlyOn_ball_nat k c hf hlim hr0 hrR

/-! ### 2. Quantitative Schwarz / Cauchy Higher-Derivative Bound on Complex Balls -/

theorem exists_iteratedFDeriv_bound_of_holomorphic {E F : Type u}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    (c : E) (k : ℕ) :
    ∀ {r R : ℝ}, 0 < r → r < R →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : E → F) (M : ℝ), 0 ≤ M →
        ContDiffOn ℂ ∞ f (ball c R) →
        (∀ z ∈ ball c R, ‖f z‖ ≤ M) →
        ∀ z ∈ ball c r, ‖iteratedFDeriv ℂ k f z‖ ≤ C * M := by
  induction k generalizing F with
  | zero =>
    intro r R _ hrR
    refine ⟨1, zero_le_one, fun f M _ _ hbd z hz => ?_⟩
    rw [one_mul, norm_iteratedFDeriv_zero]
    exact hbd z (ball_subset_ball hrR.le hz)
  | succ k ih =>
    intro r R hr0 hrR
    let r₁ : ℝ := (r + R) / 2
    let ρ : ℝ := (R - r) / 2
    have hr1_gt : r < r₁ := by dsimp only [r₁]; linarith
    have hr1_lt : r₁ < R := by dsimp only [r₁]; linarith
    have hρ_pos : 0 < ρ := by dsimp only [ρ]; linarith
    obtain ⟨C', hC'_nn, hC'⟩ := ih (F := E →L[ℂ] F) hr0 hr1_gt
    refine ⟨C' * (2 / ρ), by positivity, fun f M hM hcd hbd z hz => ?_⟩
    have hfd_cd : ContDiffOn ℂ ∞ (fderiv ℂ f) (ball c r₁) :=
      (hcd.mono (ball_subset_ball hr1_lt.le)).fderiv_of_isOpen isOpen_ball (by simp)
    have hfd_bd : ∀ w ∈ ball c r₁, ‖fderiv ℂ f w‖ ≤ (2 / ρ) * M := by
      intro w hw
      have hsub : ball w ρ ⊆ ball c R := by
        intro y hy
        rw [mem_ball] at hw hy ⊢
        have htri := dist_triangle y w c
        dsimp only [r₁, ρ] at hw hy
        linarith
      have hd : DifferentiableOn ℂ f (ball w ρ) :=
        (hcd.differentiableOn (by simp)).mono hsub
      have hmaps : MapsTo f (ball w ρ) (closedBall (f w) (2 * M)) := by
        intro y hy
        rw [mem_closedBall, dist_eq_norm]
        have h1 := hbd y (hsub hy)
        have h2 := hbd w (hsub (mem_ball_self hρ_pos))
        linarith [norm_sub_le (f y) (f w)]
      have hsch := Complex.norm_fderiv_le_div_of_mapsTo_ball hd hmaps hρ_pos
      simpa only [div_mul_eq_mul_div, mul_comm (2 : ℝ) M] using hsch
    have hstep := hC' (fderiv ℂ f) ((2 / ρ) * M) (by positivity) hfd_cd hfd_bd z hz
    rw [norm_iteratedFDeriv_fderiv] at hstep
    simpa only [mul_assoc] using hstep

/-! ### 3. Real-Restriction Jet Bound for Holomorphic Maps -/

theorem norm_iteratedFDeriv_real_comp_clm_le {E₀ E F F₀ : Type*}
    [NormedAddCommGroup E₀] [NormedSpace ℝ E₀]
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    [NormedAddCommGroup F₀] [NormedSpace ℝ F₀]
    (L_in : E₀ →L[ℝ] E) (L_out : F →L[ℝ] F₀)
    (hLin : ‖L_in‖ ≤ 1) (hLout : ‖L_out‖ ≤ 1)
    {U : Set E} (hU : IsOpen U) {f : E → F} {x : E₀} {k : ℕ}
    (hfU : ContDiffOn ℂ ∞ f U) (hxU : L_in x ∈ U) :
    ‖iteratedFDeriv ℝ k (fun u => L_out (f (L_in u))) x‖ ≤ ‖iteratedFDeriv ℂ k f (L_in x)‖ := by
  have hf : ContDiffAt ℂ ∞ f (L_in x) := hfU.contDiffAt (hU.mem_nhds hxU)
  have hfR : ContDiffAt ℝ ∞ f (L_in x) := hf.restrict_scalars ℝ
  have hU_cd : ContDiffOn ℝ ∞ f U := hfU.restrict_scalars ℝ
  have h1 : iteratedFDeriv ℝ k (fun u => L_out (f (L_in u))) x =
      L_out.compContinuousMultilinearMap
        ((iteratedFDeriv ℝ k f (L_in x)).compContinuousLinearMap (fun _ => L_in)) := by
    have ha : (fun u => L_out (f (L_in u))) = L_out ∘ (f ∘ L_in) := rfl
    rw [ha, L_out.iteratedFDeriv_comp_left (hfR.comp x L_in.contDiff.contDiffAt) (by simp)]
    congr 1
    have hpre_open : IsOpen (L_in ⁻¹' U) := hU.preimage L_in.continuous
    rw [← iteratedFDerivWithin_of_isOpen k hpre_open hxU,
        ← iteratedFDerivWithin_of_isOpen k hU hxU]
    exact L_in.iteratedFDerivWithin_comp_right hU_cd
      hU.uniqueDiffOn hpre_open.uniqueDiffOn hxU (by simp)
  rw [h1]
  have h2 : ‖L_out.compContinuousMultilinearMap
      ((iteratedFDeriv ℝ k f (L_in x)).compContinuousLinearMap (fun _ => L_in))‖ ≤
      ‖L_out‖ * ‖(iteratedFDeriv ℝ k f (L_in x)).compContinuousLinearMap (fun _ => L_in)‖ :=
    L_out.norm_compContinuousMultilinearMap_le _
  have h3 : ‖(iteratedFDeriv ℝ k f (L_in x)).compContinuousLinearMap (fun _ => L_in)‖ ≤
      ‖iteratedFDeriv ℝ k f (L_in x)‖ * ∏ _i : Fin k, ‖L_in‖ :=
    ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
  have hprod : (∏ _i : Fin k, ‖L_in‖) ≤ 1 := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact pow_le_one₀ (norm_nonneg L_in) hLin
  have h4 : ‖iteratedFDeriv ℝ k f (L_in x)‖ = ‖iteratedFDeriv ℂ k f (L_in x)‖ := by
    have hres := (hf.of_le (by simp : (k : WithTop ℕ∞) ≤ ∞)).restrictScalars_iteratedFDeriv (𝕜 := ℝ)
    change (iteratedFDeriv ℂ k f (L_in x)).restrictScalars ℝ = iteratedFDeriv ℝ k f (L_in x) at hres
    rw [← hres, ContinuousMultilinearMap.norm_restrictScalars]
  calc ‖L_out.compContinuousMultilinearMap
          ((iteratedFDeriv ℝ k f (L_in x)).compContinuousLinearMap (fun _ => L_in))‖
      ≤ ‖L_out‖ * (‖iteratedFDeriv ℝ k f (L_in x)‖ * ∏ _i : Fin k, ‖L_in‖) :=
        h2.trans (mul_le_mul_of_nonneg_left h3 (norm_nonneg L_out))
    _ ≤ 1 * (‖iteratedFDeriv ℝ k f (L_in x)‖ * 1) := by
        apply mul_le_mul hLout (mul_le_mul_of_nonneg_left hprod (norm_nonneg _)) (by positivity) zero_le_one
    _ = ‖iteratedFDeriv ℂ k f (L_in x)‖ := by rw [one_mul, mul_one, h4]

/-! ### 4. Quantitative Holomorphic Perturbation Inverse (`w ↦ w + e(w)`) -/

/-- If `e : E → E` is holomorphic on `ball 0 R` with `‖e z‖ ≤ M ≤ R / 8` on `ball 0 R`,
    then `w ↦ w + e w` has a holomorphic inverse `B : E → E` on `ball 0 (R / 8)` with
    `‖B w - w‖ ≤ M`, preserving any closed real-affine-subtractive subset invariant under `e`. -/
theorem holomorphic_perturbation_inverse {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {R M : ℝ} (hR : 0 < R) (hM0 : 0 ≤ M) (hM : M ≤ R / 16)
    {e : E → E} (he : ContDiffOn ℂ ∞ e (ball 0 R))
    (hbd : ∀ z ∈ ball 0 R, ‖e z‖ ≤ M) :
    ∃ B : E → E,
      ContDiffOn ℂ ∞ B (ball 0 (R / 8)) ∧
      (∀ w ∈ ball 0 (R / 8), B w ∈ ball 0 (R / 4)) ∧
      (∀ w ∈ ball 0 (R / 8), B w + e (B w) = w) ∧
      (∀ w ∈ ball 0 (R / 8), ‖B w - w‖ ≤ M) ∧
      (∀ (P : E → Prop), IsClosed {z | P z} →
        (∀ z ∈ ball 0 R, P z → P (e z)) →
        (∀ x y, P x → P y → P (x - y)) →
        ∀ w ∈ ball 0 (R / 8), P w → P (B w)) := by
  have hlip : ∀ z₁ ∈ ball (0 : E) (R / 2), ∀ z₂ ∈ ball (0 : E) (R / 2),
      ‖e z₁ - e z₂‖ ≤ (1 / 2 : ℝ) * ‖z₁ - z₂‖ := by
    have hfd_bd : ∀ z ∈ ball (0 : E) (R / 2), ‖fderiv ℂ e z‖ ≤ 1 / 2 := by
      intro z hz
      have hsub : ball z (R / 2) ⊆ ball 0 R := by
        intro y hy
        rw [mem_ball, dist_zero_right] at hz ⊢
        rw [mem_ball, dist_eq_norm] at hy
        calc ‖y‖ = ‖(y - z) + z‖ := by abel_nf
          _ ≤ ‖y - z‖ + ‖z‖ := norm_add_le _ _
          _ < R / 2 + R / 2 := add_lt_add hy hz
          _ = R := by ring
      have hd : DifferentiableOn ℂ e (ball z (R / 2)) :=
        (he.differentiableOn (by simp)).mono hsub
      have hmaps : MapsTo e (ball z (R / 2)) (closedBall (e z) (2 * M)) := by
        intro y hy
        rw [mem_closedBall, dist_eq_norm]
        linarith [norm_sub_le (e y) (e z), hbd y (hsub hy), hbd z (hsub (mem_ball_self (half_pos hR)))]
      have hsch := Complex.norm_fderiv_le_div_of_mapsTo_ball hd hmaps (half_pos hR)
      have hle : 2 * M / (R / 2) ≤ 1 / 2 := by
        rw [div_le_iff₀ (half_pos hR)]; linarith
      exact hsch.trans hle
    intro z₁ hz₁ z₂ hz₂
    have hconv : Convex ℝ (ball (0 : E) (R / 2)) := convex_ball 0 (R / 2)
    have hdiff : ∀ z ∈ ball (0 : E) (R / 2), DifferentiableAt ℝ e z := fun z hz =>
      ((he.differentiableOn (by simp)).differentiableAt
        (isOpen_ball.mem_nhds (ball_subset_ball (by linarith) hz))).restrictScalars ℝ
    have hfdR : ∀ z ∈ ball (0 : E) (R / 2), ‖fderiv ℝ e z‖ ≤ 1 / 2 := by
      intro z hz
      have hda : DifferentiableAt ℂ e z :=
        (he.differentiableOn (by simp)).differentiableAt
          (isOpen_ball.mem_nhds (ball_subset_ball (by linarith) hz))
      have heq : fderiv ℝ e z = (fderiv ℂ e z).restrictScalars ℝ :=
        (hda.hasFDerivAt.restrictScalars ℝ).fderiv
      rw [heq, ContinuousLinearMap.norm_restrictScalars]
      exact hfd_bd z hz
    exact hconv.norm_image_sub_le_of_norm_fderiv_le hdiff hfdR hz₂ hz₁
  -- Picard iteration `iter n w`: `iter 0 w = w`, `iter (n+1) w = w - e (iter n w)`
  let iter : ℕ → E → E := fun n w => Nat.rec w (fun _ prev => w - e prev) n
  have hiter_ball : ∀ n, ∀ w ∈ ball (0 : E) (R / 4), iter n w ∈ ball (0 : E) (R / 2) := by
    intro n
    induction n with
    | zero =>
      intro w hw
      exact ball_subset_ball (by linarith) hw
    | succ n ih =>
      intro w hw
      have hprev := ih w hw
      have he_bd := hbd (iter n w) (ball_subset_ball (by linarith) hprev)
      rw [mem_ball, dist_zero_right] at hw ⊢
      change ‖w - e (iter n w)‖ < R / 2
      calc ‖w - e (iter n w)‖ ≤ ‖w‖ + ‖e (iter n w)‖ := norm_sub_le _ _
        _ < R / 4 + M := add_lt_add_of_lt_of_le hw he_bd
        _ < R / 2 := by linarith
  have hiter_cd : ∀ n, ContDiffOn ℂ ∞ (iter n) (ball 0 (R / 4)) := by
    intro n
    induction n with
    | zero => exact contDiffOn_id
    | succ n ih =>
      have hcomp : ContDiffOn ℂ ∞ (fun w => e (iter n w)) (ball 0 (R / 4)) :=
        he.comp ih fun w hw => ball_subset_ball (by linarith) (hiter_ball n w hw)
      exact contDiffOn_id.sub hcomp
  have hiter_step : ∀ n, ∀ w ∈ ball (0 : E) (R / 4),
      ‖iter (n + 1) w - iter n w‖ ≤ (1 / 2 : ℝ) ^ n * M := by
    intro n
    induction n with
    | zero =>
      intro w hw
      simp only [pow_zero, one_mul]
      change ‖(w - e w) - w‖ ≤ M
      rw [sub_sub_cancel_left, norm_neg]
      exact hbd w (ball_subset_ball (by linarith) hw)
    | succ n ih =>
      intro w hw
      change ‖(w - e (iter (n + 1) w)) - (w - e (iter n w))‖ ≤ (1 / 2 : ℝ) ^ (n + 1) * M
      have hsub : (w - e (iter (n + 1) w)) - (w - e (iter n w)) = -(e (iter (n + 1) w) - e (iter n w)) := by abel
      rw [hsub, norm_neg]
      calc ‖e (iter (n + 1) w) - e (iter n w)‖
          ≤ (1 / 2 : ℝ) * ‖iter (n + 1) w - iter n w‖ :=
            hlip _ (hiter_ball (n + 1) w hw) _ (hiter_ball n w hw)
        _ ≤ (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ n * M) :=
            mul_le_mul_of_nonneg_left (ih w hw) (by norm_num)
        _ = (1 / 2 : ℝ) ^ (n + 1) * M := by ring
  -- Telescoping series `w + ∑' n, (iter (n+1) w - iter n w)` converges uniformly on `ball 0 (R / 4)`
  have hsum_u : Summable (fun n : ℕ => (1 / 2 : ℝ) ^ n * M) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_right M
  let diff : ℕ → E → E := fun n w => iter (n + 1) w - iter n w
  let B : E → E := fun w => w + ∑' n : ℕ, diff n w
  have htele : ∀ n w, iter n w = w + ∑ j ∈ Finset.range n, diff j w := by
    intro n w
    induction n with
    | zero => simp [iter]
    | succ n ih =>
      rw [Finset.sum_range_succ, ← add_assoc, ← ih]
      dsimp only [diff]; abel
  have hlim_sum : TendstoUniformlyOn (fun n w => ∑ j ∈ Finset.range n, diff j w)
      (fun w => ∑' n, diff n w) atTop (ball 0 (R / 4)) :=
    tendstoUniformlyOn_tsum_nat hsum_u (fun n w hw => hiter_step n w hw)
  have hlim_B : TendstoUniformlyOn iter B atTop (ball 0 (R / 4)) := by
    rw [Metric.tendstoUniformlyOn_iff] at hlim_sum ⊢
    intro ε hε
    filter_upwards [hlim_sum ε hε] with n hn w hw
    have h1 := hn w hw
    rw [htele n w]
    simpa only [B, dist_eq_norm, add_sub_add_left_eq_sub] using h1
  have hB_cd : ContDiffOn ℂ ∞ B (ball 0 (R / 8)) :=
    contDiffOn_infty_of_tendstoUniformlyOn_ball hiter_cd hlim_B (by positivity) (by linarith)
  have hB_in : ∀ w ∈ ball (0 : E) (R / 8), B w ∈ ball (0 : E) (R / 4) := by
    intro w hw
    have hpw : Tendsto (fun n => iter n w) atTop (𝓝 (B w)) :=
      hlim_B.tendsto_at (ball_subset_ball (by linarith) hw)
    have hnorm_le : ∀ n, ‖iter n w - w‖ ≤ M := by
      intro n
      cases n with
      | zero => simp [iter, hM0]
      | succ n =>
        change ‖(w - e (iter n w)) - w‖ ≤ M
        rw [sub_sub_cancel_left, norm_neg]
        exact hbd _ (ball_subset_ball (by linarith) (hiter_ball n w (ball_subset_ball (by linarith) hw)))
    have hBw_sub : ‖B w - w‖ ≤ M :=
      le_of_tendsto ((hpw.sub_const w).norm) (Eventually.of_forall hnorm_le)
    rw [mem_ball, dist_zero_right] at hw ⊢
    calc ‖B w‖ = ‖(B w - w) + w‖ := by abel_nf
      _ ≤ ‖B w - w‖ + ‖w‖ := norm_add_le _ _
      _ < M + R / 8 := add_lt_add_of_le_of_lt hBw_sub hw
      _ < R / 4 := by linarith
  have hB_fix : ∀ w ∈ ball (0 : E) (R / 8), B w + e (B w) = w := by
    intro w hw
    have hpw : Tendsto (fun n => iter n w) atTop (𝓝 (B w)) :=
      hlim_B.tendsto_at (ball_subset_ball (by linarith) hw)
    have he_cont : ContinuousAt e (B w) :=
      he.continuousOn.continuousAt (isOpen_ball.mem_nhds (ball_subset_ball (by linarith) (hB_in w hw)))
    have h1 : Tendsto (fun n => iter (n + 1) w) atTop (𝓝 (B w)) :=
      hpw.comp (tendsto_add_atTop_nat 1)
    have h2 : Tendsto (fun n => w - e (iter n w)) atTop (𝓝 (w - e (B w))) :=
      tendsto_const_nhds.sub (he_cont.tendsto.comp hpw)
    have heq : B w = w - e (B w) := tendsto_nhds_unique h1 h2
    calc B w + e (B w) = (w - e (B w)) + e (B w) := congrArg (· + e (B w)) heq
      _ = w := sub_add_cancel _ _
  have hB_dist : ∀ w ∈ ball (0 : E) (R / 8), ‖B w - w‖ ≤ M := by
    intro w hw
    have hfix := hB_fix w hw
    have heq : B w - w = -e (B w) := by
      have : (B w - w) + e (B w) = 0 := by rw [sub_add_eq_add_sub, hfix, sub_self]
      exact eq_neg_of_add_eq_zero_left this
    rw [heq, norm_neg]
    exact hbd (B w) (ball_subset_ball (by linarith) (hB_in w hw))
  have hB_pres : ∀ (P : E → Prop), IsClosed {z | P z} →
      (∀ z ∈ ball 0 R, P z → P (e z)) →
      (∀ x y, P x → P y → P (x - y)) →
      ∀ w ∈ ball 0 (R / 8), P w → P (B w) := by
    intro P hPcl hPe hPsub w hw hPw
    have hiterP : ∀ n, P (iter n w) := by
      intro n
      induction n with
      | zero => exact hPw
      | succ n ih =>
        exact hPsub w (e (iter n w)) hPw (hPe _ (ball_subset_ball (by linarith)
          (hiter_ball n w (ball_subset_ball (by linarith) hw))) ih)
    exact hPcl.mem_of_tendsto (hlim_B.tendsto_at (ball_subset_ball (by linarith) hw))
      (Eventually.of_forall hiterP)
  exact ⟨B, hB_cd, hB_in, hB_fix, hB_dist, hB_pres⟩

end MinkowskiBilliard.V4
