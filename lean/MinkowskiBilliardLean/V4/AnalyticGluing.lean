module

public import MinkowskiBilliardLean.V3.TableSupports
public import MinkowskiBilliardLean.V4.DensityJets
public import MinkowskiBilliardLean.Cutoff
public import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-! Smooth infinite-jet cone gluing for `StrongGauge` (asymmetric positively curved tables)
and `SmoothNorm` (symmetric strongly convex norms) in every dimension `d ≥ 2`.
Replaces a gauge on arbitrarily small neighborhoods of finitely many unit directions by
local smooth positively 1-homogeneous germs matching the infinite Taylor jet, while
preserving `StrongGauge` / `SmoothNorm` and arbitrary `C^k(S^{d-1})` proximity. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function Metric Real
open scoped ContDiff
namespace MinkowskiBilliard.V4

open V3 Smoothing

section VanishingBound

/-- If `h : E → F` is `C^m` on `closedBall u R`, vanishes with all derivatives of order `< m`
at `u`, and `‖iteratedFDeriv ℝ m h‖ ≤ M` on `closedBall u R`, then `‖h x‖ ≤ M * δ^m` on
`closedBall u δ` for `0 ≤ δ ≤ R`. -/
theorem norm_le_of_iteratedFDeriv_zero {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    ∀ (m : ℕ) {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
      {h : E → F} {u : E} {R δ M : ℝ},
      0 ≤ δ → δ ≤ R → 0 ≤ M →
      (∀ x ∈ closedBall u R, ContDiffAt ℝ (m : ℕ∞ω) h x) →
      (∀ j < m, iteratedFDeriv ℝ j h u = 0) →
      (∀ x ∈ closedBall u R, ‖iteratedFDeriv ℝ m h x‖ ≤ M) →
      ∀ x ∈ closedBall u δ, ‖h x‖ ≤ M * δ ^ m
  | 0, F, _, _, h, u, R, δ, M, _, hδR, _, _, _, hM, x, hx => by
    have hxR : x ∈ closedBall u R := closedBall_subset_closedBall hδR hx
    have h0 := hM x hxR
    rw [norm_iteratedFDeriv_zero] at h0
    simpa using h0
  | m + 1, F, _, _, h, u, R, δ, M, hδ, hδR, hM0, hcd, hzero, hM, x, hx => by
    have hfd_cd : ∀ y ∈ closedBall u R, ContDiffAt ℝ (m : ℕ∞ω) (fderiv ℝ h) y :=
      fun y hy => (hcd y hy).fderiv_right (by norm_cast)
    have hfd_zero : ∀ j < m, iteratedFDeriv ℝ j (fderiv ℝ h) u = 0 := by
      intro j hj
      have hj1 := hzero (j + 1) (Nat.succ_lt_succ hj)
      have h2 := congrArg (fun T => continuousMultilinearCurryRightEquiv' ℝ j E F T) hj1
      rw [iteratedFDeriv_succ_eq_comp_right] at h2
      rw [comp_apply, LinearIsometryEquiv.apply_symm_apply, LinearIsometryEquiv.map_zero] at h2; exact h2
    have hfd_M : ∀ y ∈ closedBall u R, ‖iteratedFDeriv ℝ m (fderiv ℝ h) y‖ ≤ M := by
      intro y hy
      have heq : ‖iteratedFDeriv ℝ (m + 1) h y‖ = ‖iteratedFDeriv ℝ m (fderiv ℝ h) y‖ := by
        rw [iteratedFDeriv_succ_eq_comp_right, comp_apply, LinearIsometryEquiv.norm_map]
      rw [← heq]; exact hM y hy
    have hfd_bound : ∀ y ∈ closedBall u δ, ‖fderiv ℝ h y‖ ≤ M * δ ^ m :=
      norm_le_of_iteratedFDeriv_zero m hδ hδR hM0 hfd_cd hfd_zero hfd_M
    have hdiff : ∀ y ∈ closedBall u δ, DifferentiableAt ℝ h y := fun y hy =>
      (hcd y (closedBall_subset_closedBall hδR hy)).differentiableAt (by positivity)
    have hu0 : h u = 0 := by
      have h0 := hzero 0 (Nat.zero_lt_succ m)
      have := congrArg (fun T => T Fin.elim0) h0
      simpa [iteratedFDeriv_zero_apply] using this
    have hmvt := (convex_closedBall u δ).norm_image_sub_le_of_norm_fderiv_le
      hdiff hfd_bound (mem_closedBall_self hδ) hx
    rw [hu0, sub_zero] at hmvt
    have hxu : ‖x - u‖ ≤ δ := by simpa [dist_eq_norm] using mem_closedBall.mp hx
    calc ‖h x‖ ≤ (M * δ ^ m) * ‖x - u‖ := hmvt
      _ ≤ (M * δ ^ m) * δ := by gcongr
      _ = M * δ ^ (m + 1) := by rw [pow_succ]; ring

/-- Bound on the `j`-th iterated derivative of a function vanishing through order `m` at `u`. -/
theorem norm_iteratedFDeriv_le_of_zero {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    ∀ (j m : ℕ) {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
      {h : E → F} {u : E} {R δ M : ℝ},
      j ≤ m → 0 ≤ δ → δ ≤ R → 0 ≤ M →
      (∀ x ∈ closedBall u R, ContDiffAt ℝ (m : ℕ∞ω) h x) →
      (∀ r < m, iteratedFDeriv ℝ r h u = 0) →
      (∀ x ∈ closedBall u R, ‖iteratedFDeriv ℝ m h x‖ ≤ M) →
      ∀ x ∈ closedBall u δ, ‖iteratedFDeriv ℝ j h x‖ ≤ M * δ ^ (m - j)
  | 0, m, F, _, _, h, u, R, δ, M, _, hδ, hδR, hM0, hcd, hzero, hM, x, hx => by
    rw [norm_iteratedFDeriv_zero, Nat.sub_zero]
    exact norm_le_of_iteratedFDeriv_zero m hδ hδR hM0 hcd hzero hM x hx
  | j + 1, 0, _, _, _, _, _, _, _, _, hjm, _, _, _, _, _, _, _, _ => by omega
  | j + 1, m + 1, F, _, _, h, u, R, δ, M, hjm, hδ, hδR, hM0, hcd, hzero, hM, x, hx => by
    have hfd_cd : ∀ y ∈ closedBall u R, ContDiffAt ℝ (m : ℕ∞ω) (fderiv ℝ h) y :=
      fun y hy => (hcd y hy).fderiv_right (by norm_cast)
    have hfd_zero : ∀ r < m, iteratedFDeriv ℝ r (fderiv ℝ h) u = 0 := by
      intro r hr
      have h2 := congrArg (fun T => continuousMultilinearCurryRightEquiv' ℝ r E F T)
        (hzero (r + 1) (Nat.succ_lt_succ hr))
      rw [iteratedFDeriv_succ_eq_comp_right] at h2
      rw [comp_apply, LinearIsometryEquiv.apply_symm_apply, LinearIsometryEquiv.map_zero] at h2; exact h2
    have hfd_M : ∀ y ∈ closedBall u R, ‖iteratedFDeriv ℝ m (fderiv ℝ h) y‖ ≤ M := by
      intro y hy
      have heq : ‖iteratedFDeriv ℝ (m + 1) h y‖ = ‖iteratedFDeriv ℝ m (fderiv ℝ h) y‖ := by
        rw [iteratedFDeriv_succ_eq_comp_right, comp_apply, LinearIsometryEquiv.norm_map]
      rw [← heq]; exact hM y hy
    have heq : ‖iteratedFDeriv ℝ (j + 1) h x‖ = ‖iteratedFDeriv ℝ j (fderiv ℝ h) x‖ := by
      rw [iteratedFDeriv_succ_eq_comp_right, comp_apply, LinearIsometryEquiv.norm_map]
    rw [heq, Nat.succ_sub_succ]
    exact norm_iteratedFDeriv_le_of_zero j m (Nat.le_of_succ_le_succ hjm) hδ hδR hM0
      hfd_cd hfd_zero hfd_M x hx

/-- `‖iteratedFDeriv ℝ j (fun y => h (-y)) x‖ = ‖iteratedFDeriv ℝ j h (-x)‖` for `C^j` functions. -/
theorem norm_iteratedFDeriv_comp_neg {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    ∀ (j : ℕ) {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {h : E → F} {x : E},
      ContDiffAt ℝ (j : ℕ∞ω) h (-x) →
      ‖iteratedFDeriv ℝ j (fun y => h (-y)) x‖ = ‖iteratedFDeriv ℝ j h (-x)‖
  | 0, F, _, _, h, x, _ => by
    rw [norm_iteratedFDeriv_zero, norm_iteratedFDeriv_zero]
  | j + 1, F, _, _, h, x, hh => by
    have hne : ((j + 1 : ℕ) : ℕ∞ω) ≠ (∞ : ℕ∞ω) := by simp
    have hfe : fderiv ℝ (fun y => h (-y)) =ᶠ[𝓝 x] fun y => -(fderiv ℝ h (-y)) := by
      have hneg : Tendsto (fun y : E => -y) (𝓝 x) (𝓝 (-x)) := continuous_neg.tendsto x
      filter_upwards [hneg.eventually (hh.eventually hne)] with y hy
      have hd : DifferentiableAt ℝ h (-y) := hy.differentiableAt (by positivity)
      have hcomp : fderiv ℝ (fun z => h (-z)) y = (fderiv ℝ h (-y)).comp (-(ContinuousLinearMap.id ℝ E)) :=
        (hd.hasFDerivAt.comp y (hasFDerivAt_id y).neg).fderiv
      ext v
      rw [hcomp]
      simp
    rw [iteratedFDeriv_succ_eq_comp_right, comp_apply, LinearIsometryEquiv.norm_map,
      iteratedFDeriv_succ_eq_comp_right, comp_apply, LinearIsometryEquiv.norm_map,
      (hfe.iteratedFDeriv ℝ j).eq_of_nhds]
    have hneg_eq : iteratedFDeriv ℝ j (fun y => -fderiv ℝ h (-y)) x =
        -iteratedFDeriv ℝ j (fun y => fderiv ℝ h (-y)) x := by
      change iteratedFDeriv ℝ j (-(fun y => fderiv ℝ h (-y))) x = _
      rw [iteratedFDeriv_neg, Pi.neg_apply]
    rw [hneg_eq]
    exact (norm_neg (iteratedFDeriv ℝ j (fun y => fderiv ℝ h (-y)) x)).trans
      (norm_iteratedFDeriv_comp_neg j (hh.fderiv_right (by norm_cast)))

theorem iteratedFDeriv_zero_const_eq_zero {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (n : ℕ) (x : E) :
    iteratedFDeriv ℝ n (fun _ : E => (0 : F)) x = 0 := by
  cases n with
  | zero => ext m; simp
  | succ n => exact congrFun (iteratedFDeriv_const_of_ne (𝕜 := ℝ) (Nat.succ_ne_zero n) (0 : F)) x

end VanishingBound

section ConeCutoff

variable {d : ℕ}

/-- Smooth radially invariant cutoff centered at unit vector `u` of angular radius `δ`. -/
def coneCutoff (u : V d) (δ : ℝ) (x : V d) : ℝ :=
  smoothTransition (2 - 2 * ‖‖x‖⁻¹ • x - u‖ ^ 2 / δ ^ 2)

/-- Ambient smooth profile `ψ(w) = smoothTransition (2 - 2 ‖w‖²)`. -/
def radialBump (w : V d) : ℝ :=
  smoothTransition (2 - 2 * ‖w‖ ^ 2)

theorem radialBump_smooth : ContDiff ℝ ∞ (radialBump (d := d)) :=
  (smoothTransition.contDiff (n := ⊤)).comp
    (contDiff_const.sub (contDiff_const.mul (contDiff_id.norm_sq ℝ)))

theorem radialBump_zero_of_norm_ge {w : V d} (hw : 1 ≤ ‖w‖) : radialBump w = 0 :=
  smoothTransition.zero_of_nonpos (by nlinarith [sq_nonneg ‖w‖])

theorem coneCutoff_eq_comp (u : V d) {δ : ℝ} (hδ : 0 < δ) (x : V d) :
    coneCutoff u δ x = radialBump (δ⁻¹ • (‖x‖⁻¹ • x - u)) := by
  unfold coneCutoff radialBump
  congr 1
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hδ.le), mul_pow, inv_pow]
  ring

theorem coneCutoff_posHom (u : V d) (δ : ℝ) {a : ℝ} (ha : 0 < a) (x : V d) :
    coneCutoff u δ (a • x) = coneCutoff u δ x := by
  unfold coneCutoff
  congr 4
  rw [norm_smul, Real.norm_of_nonneg ha.le, mul_inv, smul_smul, mul_comm (a⁻¹), mul_assoc,
    inv_mul_cancel₀ ha.ne', mul_one]

theorem coneCutoff_smooth (u : V d) {δ : ℝ} (hδ : 0 < δ) {x : V d} (hx : x ≠ 0) :
    ContDiffAt ℝ ∞ (coneCutoff u δ) x := by
  have heq : coneCutoff u δ = fun y => radialBump (δ⁻¹ • (‖y‖⁻¹ • y - u)) :=
    funext (coneCutoff_eq_comp u hδ)
  rw [heq]
  have hnorm : ContDiffAt ℝ ∞ (fun y : V d => ‖y‖) x := contDiffAt_id.norm ℝ hx
  have hunit : ContDiffAt ℝ ∞ (fun y : V d => ‖y‖⁻¹ • y) x :=
    (hnorm.inv (norm_ne_zero_iff.mpr hx)).smul contDiffAt_id
  have hinner : ContDiffAt ℝ ∞ (fun y : V d => δ⁻¹ • (‖y‖⁻¹ • y - u)) x :=
    (hunit.sub contDiffAt_const).const_smul δ⁻¹
  exact (radialBump_smooth.contDiffAt).comp x hinner

theorem coneCutoff_one_near {u : V d} (hu : ‖u‖ = 1) {δ : ℝ} (_hδ : 0 < δ) :
    ∀ᶠ x in 𝓝 u, coneCutoff u δ x = 1 := by
  have hu0 : u ≠ 0 := by intro h; simp [h] at hu
  have hc : ContinuousAt (fun x : V d => 2 - 2 * ‖‖x‖⁻¹ • x - u‖ ^ 2 / δ ^ 2) u := by
    have h1 : ContinuousAt (fun x : V d => ‖x‖⁻¹ • x) u :=
      (continuousAt_id.norm.inv₀ (norm_ne_zero_iff.mpr hu0)).smul continuousAt_id
    fun_prop
  have hval : (1 : ℝ) < 2 - 2 * ‖‖u‖⁻¹ • u - u‖ ^ 2 / δ ^ 2 := by
    rw [hu, inv_one, one_smul, sub_self, norm_zero]; norm_num
  filter_upwards [hc.eventually (lt_mem_nhds hval)] with x hx
  exact smoothTransition.one_of_one_le hx.le

theorem coneCutoff_zero_of_ge (u : V d) {δ : ℝ} (hδ : 0 < δ) {x : V d}
    (hx : δ ≤ ‖‖x‖⁻¹ • x - u‖) : coneCutoff u δ x = 0 := by
  rw [coneCutoff_eq_comp u hδ]
  apply radialBump_zero_of_norm_ge
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hδ.le)]
  exact (one_le_inv_mul₀ hδ).mpr hx

theorem coneCutoff_zero_near (u : V d) {δ : ℝ} (hδ : 0 < δ) {x : V d} (hx0 : x ≠ 0)
    (hx : δ < ‖‖x‖⁻¹ • x - u‖) : coneCutoff u δ =ᶠ[𝓝 x] 0 := by
  have hc : ContinuousAt (fun y : V d => ‖‖y‖⁻¹ • y - u‖) x :=
    ((continuousAt_id.norm.inv₀ (norm_ne_zero_iff.mpr hx0)).smul continuousAt_id |>.sub
      continuousAt_const).norm
  filter_upwards [hc.eventually (lt_mem_nhds hx)] with y hy
  exact coneCutoff_zero_of_ge u hδ hy.le

/-- Uniform `O(δ^{-i})` bound on the `i`-th iterated derivative of `coneCutoff u δ` on
`closedBall u (1/2)` for `0 < δ ≤ 1`. -/
theorem coneCutoff_deriv_bound {u : V d} (hu : ‖u‖ = 1) (n : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ x ∈ closedBall u (1 / 2), ∀ i ≤ n,
      ‖iteratedFDeriv ℝ i (coneCutoff u δ) x‖ ≤ K * δ⁻¹ ^ i := by
  have hB_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ i ≤ n, ∀ w : V d,
      ‖iteratedFDeriv ℝ i (radialBump (d := d)) w‖ ≤ C := by
    have h1 (i : Fin (n + 1)) : ∃ C : ℝ, ∀ w : V d,
        ‖iteratedFDeriv ℝ i.val (radialBump (d := d)) w‖ ≤ C := by
      have hcont : Continuous (fun w : V d => ‖iteratedFDeriv ℝ i.val (radialBump (d := d)) w‖) :=
        (radialBump_smooth.continuous_iteratedFDeriv (m := i.val) (by simp)).norm
      obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : V d) 2).exists_bound_of_continuousOn hcont.continuousOn
      refine ⟨max C 0, fun w => ?_⟩
      by_cases hw : ‖w‖ ≤ 2
      · have hmem : w ∈ closedBall (0 : V d) 2 := by simpa [mem_closedBall, dist_zero_right] using hw
        have := hC w hmem
        rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] at this
        exact this.trans (le_max_left _ _)
      · have hgt : 1 < ‖w‖ := by linarith
        have hzero : radialBump =ᶠ[𝓝 w] (fun _ : V d => (0 : ℝ)) := by
          filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds hgt)] with z hz
          exact radialBump_zero_of_norm_ge hz.le
        rw [(hzero.iteratedFDeriv ℝ i.val).eq_of_nhds, iteratedFDeriv_zero_const_eq_zero, norm_zero]
        exact le_max_right _ _
    choose C hC using h1
    refine ⟨max 0 (Finset.univ.sup' Finset.univ_nonempty C), le_max_left _ _, fun i hi w => ?_⟩
    exact (hC ⟨i, Nat.lt_succ_of_le hi⟩ w).trans
      ((Finset.le_sup' C (Finset.mem_univ ⟨i, Nat.lt_succ_of_le hi⟩)).trans (le_max_right _ _))
  obtain ⟨C, hC0, hC⟩ := hB_bound
  let φ : V d → V d := fun x => ‖x‖⁻¹ • x - u
  have hφ_cd : ContDiffOn ℝ ∞ φ (ball u (3 / 4)) := by
    intro x hx
    have hx0 : x ≠ 0 := by
      intro h; subst h
      have h1 : ‖u‖ < 3 / 4 := by simpa [mem_ball, dist_zero_left] using hx
      linarith
    exact ((((contDiffAt_id.norm ℝ hx0).inv (norm_ne_zero_iff.mpr hx0)).smul contDiffAt_id).sub
      contDiffAt_const).contDiffWithinAt
  have hφ_bound : ∃ D : ℝ, 1 ≤ D ∧ ∀ i ≤ n, ∀ x ∈ closedBall u (1 / 2),
      ‖iteratedFDeriv ℝ i φ x‖ ≤ D := by
    have h1 (i : Fin (n + 1)) : ∃ D : ℝ, ∀ x ∈ closedBall u (1 / 2),
        ‖iteratedFDeriv ℝ i.val φ x‖ ≤ D := by
      have hcont : ContinuousOn (fun x => ‖iteratedFDeriv ℝ i.val φ x‖) (closedBall u (1 / 2)) := by
        have hsub : closedBall u (1 / 2) ⊆ ball u (3 / 4) := closedBall_subset_ball (by norm_num)
        have hcdi : ContDiffOn ℝ i.val φ (ball u (3 / 4)) := hφ_cd.of_le (by simp)
        have hcontW := (hcdi.continuousOn_iteratedFDerivWithin le_rfl isOpen_ball.uniqueDiffOn).mono hsub
        refine hcontW.norm.congr fun x hx => ?_
        dsimp only; rw [iteratedFDerivWithin_of_isOpen i.val isOpen_ball (hsub hx)]
      obtain ⟨D, hD⟩ := (isCompact_closedBall u (1 / 2)).exists_bound_of_continuousOn hcont
      refine ⟨D, fun x hx => ?_⟩
      have := hD x hx
      rwa [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] at this
    choose D hD using h1
    refine ⟨max 1 (Finset.univ.sup' Finset.univ_nonempty D), le_max_left _ _, fun i hi x hx => ?_⟩
    exact (hD ⟨i, Nat.lt_succ_of_le hi⟩ x hx).trans
      ((Finset.le_sup' D (Finset.mem_univ ⟨i, Nat.lt_succ_of_le hi⟩)).trans (le_max_right _ _))
  obtain ⟨D, hD1, hD⟩ := hφ_bound
  refine ⟨(n.factorial : ℝ) * C * D ^ n, by positivity, fun δ hδ hδ1 x hx i hi => ?_⟩
  have hsub : closedBall u (1 / 2) ⊆ ball u (3 / 4) := closedBall_subset_ball (by norm_num)
  have hxball : x ∈ ball u (3 / 4) := hsub hx
  have heq : coneCutoff u δ = radialBump ∘ (fun y => δ⁻¹ • φ y) :=
    funext (coneCutoff_eq_comp u hδ)
  rw [heq, ← iteratedFDerivWithin_of_isOpen i isOpen_ball hxball]
  have hcomp := norm_iteratedFDerivWithin_comp_le (𝕜 := ℝ) (N := ∞)
    (g := radialBump (d := d)) (f := fun y => δ⁻¹ • φ y) (s := ball u (3 / 4)) (t := univ)
    radialBump_smooth.contDiffOn (hφ_cd.const_smul δ⁻¹) (by simp)
    uniqueDiffOn_univ isOpen_ball.uniqueDiffOn (mapsTo_univ _ _) hxball
    (C := C) (D := D * δ⁻¹)
    (fun j hj => by rw [iteratedFDerivWithin_univ]; exact hC j (hj.trans hi) _)
    (fun j hj1 hji => by
      rw [iteratedFDerivWithin_of_isOpen j isOpen_ball hxball]
      have hsm : iteratedFDeriv ℝ j (fun y => δ⁻¹ • φ y) x = δ⁻¹ • iteratedFDeriv ℝ j φ x :=
        iteratedFDeriv_const_smul_apply' (𝕜 := ℝ) (f := φ) (x := x) (i := j)
          ((hφ_cd.contDiffAt (isOpen_ball.mem_nhds hxball)).of_le (by simp))
      rw [hsm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hδ.le)]
      have h1 : δ⁻¹ ≤ δ⁻¹ ^ j := by
        have hinv1 : 1 ≤ δ⁻¹ := (one_le_inv₀ hδ).mpr hδ1
        simpa using pow_le_pow_right₀ hinv1 hj1
      have h2 : D ≤ D ^ j := by simpa using pow_le_pow_right₀ hD1 hj1
      have h3 : ‖iteratedFDeriv ℝ j φ x‖ ≤ D := hD j (hji.trans hi) x hx
      rw [mul_pow]
      calc δ⁻¹ * ‖iteratedFDeriv ℝ j φ x‖ ≤ δ⁻¹ * D := by gcongr
        _ = D * δ⁻¹ := mul_comm _ _
        _ ≤ D ^ j * δ⁻¹ ^ j := by gcongr)
  calc ‖iteratedFDerivWithin ℝ i (radialBump ∘ fun y => δ⁻¹ • φ y) (ball u (3 / 4)) x‖
      ≤ (i.factorial : ℝ) * C * (D * δ⁻¹) ^ i := hcomp
    _ = ((i.factorial : ℝ) * C * D ^ i) * δ⁻¹ ^ i := by rw [mul_pow]; ring
    _ ≤ ((n.factorial : ℝ) * C * D ^ n) * δ⁻¹ ^ i := by
        gcongr

end ConeCutoff

section GluingTheorems

variable {d : ℕ}

/-- Conical 1-homogeneous extension of a local germ `g` near unit vector `u`. -/
def coneExt (g : V d → ℝ) (x : V d) : ℝ :=
  if x = 0 then 0 else ‖x‖ * g (‖x‖⁻¹ • x)

theorem coneExt_posHom (g : V d → ℝ) : PosHom (coneExt g) := by
  intro a ha x
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · simp [coneExt]
  · by_cases hx : x = 0
    · simp [coneExt, hx]
    · have hax : a • x ≠ 0 := smul_ne_zero ha_pos.ne' hx
      simp only [coneExt, hax, hx, ↓reduceIte, norm_smul, Real.norm_of_nonneg ha]
      rw [mul_inv, smul_smul, mul_assoc]
      congr 3
      field_simp [ha_pos.ne']

theorem coneExt_smooth {g : V d → ℝ} {u : V d} {ρ : ℝ}
    (hg : ∀ y ∈ ball u ρ, ContDiffAt ℝ ∞ g y)
    {x : V d} (hx : x ≠ 0) (hxu : ‖‖x‖⁻¹ • x - u‖ < ρ) :
    ContDiffAt ℝ ∞ (coneExt g) x := by
  have heq : coneExt g =ᶠ[𝓝 x] fun y => ‖y‖ * g (‖y‖⁻¹ • y) :=
    (eventually_ne_nhds hx).mono fun y hy => by simp [coneExt, hy]
  refine ContDiffAt.congr_of_eventuallyEq ?_ heq
  have hnorm : ContDiffAt ℝ ∞ (fun y : V d => ‖y‖) x := contDiffAt_id.norm ℝ hx
  have hunit : ContDiffAt ℝ ∞ (fun y : V d => ‖y‖⁻¹ • y) x :=
    (hnorm.inv (norm_ne_zero_iff.mpr hx)).smul contDiffAt_id
  have hmem : ‖x‖⁻¹ • x ∈ ball u ρ := by simpa [mem_ball, dist_eq_norm] using hxu
  exact hnorm.mul ((hg _ hmem).comp (f := fun y : V d => ‖y‖⁻¹ • y) x hunit)

theorem coneExt_eq_near {g : V d → ℝ} {u : V d} (hu : ‖u‖ = 1)
    (hg_hom : ∀ᶠ x in 𝓝 u, ∀ a : ℝ, 0 < a → g (a • x) = a * g x) :
    coneExt g =ᶠ[𝓝 u] g := by
  have hu0 : u ≠ 0 := by intro h; simp [h] at hu
  have hunit_cont : ContinuousAt (fun x : V d => ‖x‖⁻¹ • x) u :=
    (continuousAt_id.norm.inv₀ (norm_ne_zero_iff.mpr hu0)).smul continuousAt_id
  have hunit_u : ‖u‖⁻¹ • u = u := by rw [hu, inv_one, one_smul]
  filter_upwards [eventually_ne_nhds hu0,
    hunit_cont.tendsto.eventually (hunit_u ▸ hg_hom)] with x hx hx_hom
  simp only [coneExt, hx, ↓reduceIte]
  have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have h1 := hx_hom ‖x‖ hpos
  rw [smul_smul, mul_inv_cancel₀ hpos.ne', one_smul] at h1
  exact h1.symm

/-- Single-site smooth cone gluing with uniform `C^k` error `< ε` on the unit sphere. -/
theorem cone_glue_one
    {f g : V d → ℝ} {u : V d} (hu : ‖u‖ = 1)
    (hf_hom : PosHom f) (hf_sm : ∀ x, x ≠ 0 → ContDiffAt ℝ ∞ f x)
    {ρ : ℝ} (hρ : 0 < ρ) (hg_sm : ∀ y ∈ ball u ρ, ContDiffAt ℝ ∞ g y)
    (hg_hom : ∀ᶠ x in 𝓝 u, ∀ a : ℝ, 0 < a → g (a • x) = a * g x)
    (k : ℕ) (hjet : ∀ j ≤ k, iteratedFDeriv ℝ j g u = iteratedFDeriv ℝ j f u)
    {r₀ ε : ℝ} (hr₀ : 0 < r₀) (hε : 0 < ε) :
    ∃ (δ : ℝ) (f' : V d → ℝ), 0 < δ ∧ δ < r₀ ∧ δ < ρ ∧
      PosHom f' ∧ (∀ x, x ≠ 0 → ContDiffAt ℝ ∞ f' x) ∧
      f' =ᶠ[𝓝 u] g ∧
      (∀ x, x ≠ 0 → δ ≤ ‖‖x‖⁻¹ • x - u‖ → f' x = f x) ∧
      (∀ x ∈ Metric.sphere (0 : V d) 1, ∀ j ≤ k,
        dist (iteratedFDeriv ℝ j f' x) (iteratedFDeriv ℝ j f x) < ε) := by
  have hu0 : u ≠ 0 := by intro h; simp [h] at hu
  let gc := coneExt g
  have hgc_eq : gc =ᶠ[𝓝 u] g := coneExt_eq_near hu hg_hom
  let h : V d → ℝ := fun x => gc x - f x
  have hunit_cont : ContinuousAt (fun x : V d => ‖‖x‖⁻¹ • x - u‖) u :=
    (((continuousAt_id.norm.inv₀ (norm_ne_zero_iff.mpr hu0)).smul continuousAt_id).sub
      continuousAt_const).norm
  have hunit_u : ‖‖u‖⁻¹ • u - u‖ = 0 := by rw [hu, inv_one, one_smul, sub_self, norm_zero]
  obtain ⟨R₁, hR₁_pos, hR₁_ball⟩ := Metric.mem_nhds_iff.mp
    (hunit_cont.eventually (gt_mem_nhds (show ‖‖u‖⁻¹ • u - u‖ < ρ by rw [hunit_u]; exact hρ)))
  let R₂ : ℝ := min (R₁ / 2) (min (ρ / 2) (1 / 4))
  have hR₂_pos : 0 < R₂ := lt_min (half_pos hR₁_pos) (lt_min (half_pos hρ) (by norm_num))
  have hR₂_lt_R₁ : R₂ < R₁ := (min_le_left _ _).trans_lt (half_lt_self hR₁_pos)
  have hR₂_le_quarter : R₂ ≤ 1 / 4 := (min_le_right _ _).trans (min_le_right _ _)
  have hR₂_lt_ρ : R₂ < ρ := ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hρ)
  have hh_cd_ball : ContDiffOn ℝ ∞ h (ball u (min R₁ (1 / 2))) := by
    intro x hx
    have hx0 : x ≠ 0 := by
      intro h0; subst h0
      have : ‖u‖ < min R₁ (1 / 2) := by simpa [mem_ball, dist_zero_left] using hx
      linarith [min_le_right R₁ (1 / 2)]
    have hxR₁ : x ∈ ball u R₁ := ball_subset_ball (min_le_left _ _) hx
    exact ((coneExt_smooth hg_sm hx0 (hR₁_ball hxR₁)).sub (hf_sm x hx0)).contDiffWithinAt
  have hR₂_sub : closedBall u R₂ ⊆ ball u (min R₁ (1 / 2)) :=
    closedBall_subset_ball (lt_min hR₂_lt_R₁ (by linarith))
  have hh_zero : ∀ j < k + 1, iteratedFDeriv ℝ j h u = 0 := by
    intro j hj
    have hjle : j ≤ k := Nat.lt_succ_iff.mp hj
    have hsub : iteratedFDeriv ℝ j h u = iteratedFDeriv ℝ j gc u - iteratedFDeriv ℝ j f u :=
      iteratedFDeriv_sub_at j ((coneExt_smooth hg_sm hu0 (by rw [hunit_u]; exact hρ)).of_le (by simp))
        ((hf_sm u hu0).of_le (by simp))
    rw [hsub, (hgc_eq.iteratedFDeriv ℝ j).eq_of_nhds, hjet j hjle, sub_self]
  have hM_exists : ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ closedBall u R₂, ‖iteratedFDeriv ℝ (k + 1) h x‖ ≤ M := by
    have hcdi : ContDiffOn ℝ (k + 1 : ℕ) h (ball u (min R₁ (1 / 2))) := hh_cd_ball.of_le (by simp)
    have hcont : ContinuousOn (fun x => ‖iteratedFDeriv ℝ (k + 1) h x‖) (closedBall u R₂) := by
      refine ((hcdi.continuousOn_iteratedFDerivWithin le_rfl isOpen_ball.uniqueDiffOn).mono hR₂_sub).norm.congr
        fun x hx => ?_
      dsimp only; rw [iteratedFDerivWithin_of_isOpen (k + 1) isOpen_ball (hR₂_sub hx)]
    obtain ⟨M, hM⟩ := (isCompact_closedBall u R₂).exists_bound_of_continuousOn hcont
    refine ⟨max M 0, le_max_right _ _, fun x hx => ?_⟩
    have := hM x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] at this
    exact this.trans (le_max_left _ _)
  obtain ⟨M, hM0, hM⟩ := hM_exists
  obtain ⟨K, hK0, hK⟩ := coneCutoff_deriv_bound (d := d) hu k
  let Call : ℝ := (2 : ℝ) ^ k * K * M + 1
  have hCall_pos : 0 < Call := by positivity
  let δ : ℝ := min (r₀ / 2) (min R₂ (min (ε / (2 * Call)) (1 / 4)))
  have hδ_pos : 0 < δ := by dsimp [δ]; positivity
  have hδ_lt_r₀ : δ < r₀ := (min_le_left _ _).trans_lt (half_lt_self hr₀)
  have hδ_le_R₂ : δ ≤ R₂ := (min_le_right _ _).trans (min_le_left _ _)
  have hδ_lt_ρ : δ < ρ := hδ_le_R₂.trans_lt hR₂_lt_ρ
  have hδ_le_eps : δ ≤ ε / (2 * Call) :=
    ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _)
  have hδ_le_quarter : δ ≤ 1 / 4 :=
    ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)
  let bumpTerm : V d → ℝ := fun x => if x = 0 then 0 else coneCutoff u δ x * h x
  let f' : V d → ℝ := fun x => f x + bumpTerm x
  refine ⟨δ, f', hδ_pos, hδ_lt_r₀, hδ_lt_ρ, ?_, ?_, ?_, ?_, ?_⟩
  · intro a ha x
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · have hf0 : f 0 = 0 := by simpa using hf_hom 0 le_rfl 0
      simp [f', bumpTerm, hf0]
    · by_cases hx : x = 0
      · have hf0 : f 0 = 0 := by simpa using hf_hom 0 le_rfl 0
        simp [f', bumpTerm, hx, hf0]
      · have hax : a • x ≠ 0 := smul_ne_zero ha_pos.ne' hx
        simp only [f', bumpTerm, hax, hx, ↓reduceIte, hf_hom a ha x, coneCutoff_posHom u δ ha_pos x]
        have hh_hom : h (a • x) = a * h x := by
          simp only [h, gc, coneExt_posHom g a ha x, hf_hom a ha x]; ring
        rw [hh_hom]; ring
  · intro x hx
    have hbt : ContDiffAt ℝ ∞ bumpTerm x := by
      have heq : bumpTerm =ᶠ[𝓝 x] fun y => coneCutoff u δ y * h y :=
        (eventually_ne_nhds hx).mono fun y hy => by simp [bumpTerm, hy]
      refine ContDiffAt.congr_of_eventuallyEq ?_ heq
      by_cases hdist : ‖‖x‖⁻¹ • x - u‖ < ρ
      · exact (coneCutoff_smooth u hδ_pos hx).mul ((coneExt_smooth hg_sm hx hdist).sub (hf_sm x hx))
      · have hgt : δ < ‖‖x‖⁻¹ • x - u‖ := hδ_lt_ρ.trans_le (not_lt.mp hdist)
        have hcz := coneCutoff_zero_near u hδ_pos hx hgt
        exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq (hcz.mono fun y hy => by simp [hy])
    exact (hf_sm x hx).add hbt
  · filter_upwards [eventually_ne_nhds hu0, coneCutoff_one_near hu hδ_pos, hgc_eq] with x hx h1 h2
    simp [f', bumpTerm, hx, h1, h, h2]
  · intro x hx hge
    simp [f', bumpTerm, hx, coneCutoff_zero_of_ge u hδ_pos hge]
  · intro x hx j hj
    have hx_norm : ‖x‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hx
    have hx0 : x ≠ 0 := by intro h0; simp [h0] at hx_norm
    have hunit_x : ‖x‖⁻¹ • x = x := by rw [hx_norm, inv_one, one_smul]
    have hdist_eq : dist (iteratedFDeriv ℝ j f' x) (iteratedFDeriv ℝ j f x) =
        ‖iteratedFDeriv ℝ j bumpTerm x‖ := by
      rw [dist_eq_norm]
      have hsub : iteratedFDeriv ℝ j f' x - iteratedFDeriv ℝ j f x =
          iteratedFDeriv ℝ j bumpTerm x := by
        have hbt_cd : ContDiffAt ℝ (j : ℕ∞ω) bumpTerm x := by
          have heq : bumpTerm =ᶠ[𝓝 x] fun y => coneCutoff u δ y * h y :=
            (eventually_ne_nhds hx0).mono fun y hy => by simp [bumpTerm, hy]
          refine ContDiffAt.congr_of_eventuallyEq ?_ heq
          by_cases hd' : ‖‖x‖⁻¹ • x - u‖ < ρ
          · exact ((coneCutoff_smooth u hδ_pos hx0).mul
              ((coneExt_smooth hg_sm hx0 hd').sub (hf_sm x hx0))).of_le (by simp)
          · have hgt : δ < ‖‖x‖⁻¹ • x - u‖ := hδ_lt_ρ.trans_le (not_lt.mp hd')
            exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
              ((coneCutoff_zero_near u hδ_pos hx0 hgt).mono fun y hy => by simp [hy])
        have hf_cd : ContDiffAt ℝ (j : ℕ∞ω) f x := (hf_sm x hx0).of_le (by simp)
        have h1 := iteratedFDeriv_sub_at j (hf_cd.add hbt_cd) hf_cd
        have hfun : (fun y => f y + bumpTerm y) - f = bumpTerm := by ext y; simp
        rw [hfun] at h1
        exact h1.symm
      rw [hsub]
    rw [hdist_eq]
    by_cases hnear : ‖x - u‖ ≤ δ
    · have hxδ : x ∈ closedBall u δ := by simpa [mem_closedBall, dist_eq_norm] using hnear
      have hxR₂ : x ∈ closedBall u R₂ := closedBall_subset_closedBall hδ_le_R₂ hxδ
      have hxhalf : x ∈ closedBall u (1 / 2) :=
        closedBall_subset_closedBall (by linarith) hxR₂
      have hxopen : x ∈ ball u (min R₁ (1 / 2)) := hR₂_sub hxR₂
      have hbt_eq : bumpTerm =ᶠ[𝓝 x] fun y => coneCutoff u δ y * h y :=
        (eventually_ne_nhds hx0).mono fun y hy => by simp [bumpTerm, hy]
      rw [(hbt_eq.iteratedFDeriv ℝ j).eq_of_nhds]
      have hcc_cd : ContDiffOn ℝ ∞ (coneCutoff u δ) (ball u (min R₁ (1 / 2))) := fun y hy =>
        (coneCutoff_smooth u hδ_pos (by
          intro h0; subst h0
          have : ‖u‖ < min R₁ (1 / 2) := by simpa [mem_ball, dist_zero_left] using hy
          linarith [min_le_right R₁ (1 / 2)])).contDiffWithinAt
      rw [← iteratedFDerivWithin_of_isOpen j isOpen_ball hxopen]
      have hmul := norm_iteratedFDerivWithin_mul_le (𝕜 := ℝ) (N := ∞)
        hcc_cd hh_cd_ball isOpen_ball.uniqueDiffOn hxopen (n := j) (by simp)
      have hsum_le :
          ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) *
              ‖iteratedFDerivWithin ℝ i (coneCutoff u δ) (ball u (min R₁ (1 / 2))) x‖ *
              ‖iteratedFDerivWithin ℝ (j - i) h (ball u (min R₁ (1 / 2))) x‖ ≤
            (2 : ℝ) ^ k * K * M * δ := by
        have hterm : ∀ i ∈ Finset.range (j + 1),
            (j.choose i : ℝ) *
              ‖iteratedFDerivWithin ℝ i (coneCutoff u δ) (ball u (min R₁ (1 / 2))) x‖ *
              ‖iteratedFDerivWithin ℝ (j - i) h (ball u (min R₁ (1 / 2))) x‖ ≤
            (j.choose i : ℝ) * (K * M * δ) := by
          intro i hi
          have hij : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          rw [iteratedFDerivWithin_of_isOpen i isOpen_ball hxopen,
            iteratedFDerivWithin_of_isOpen (j - i) isOpen_ball hxopen]
          have h1 : ‖iteratedFDeriv ℝ i (coneCutoff u δ) x‖ ≤ K * δ⁻¹ ^ i :=
            hK δ hδ_pos (by linarith) x hxhalf i (hij.trans hj)
          have h2 : ‖iteratedFDeriv ℝ (j - i) h x‖ ≤ M * δ ^ (k + 1 - (j - i)) :=
            norm_iteratedFDeriv_le_of_zero (j - i) (k + 1) (by omega) hδ_pos.le hδ_le_R₂ hM0
              (fun y hy => (hh_cd_ball.contDiffAt (isOpen_ball.mem_nhds (hR₂_sub hy))).of_le (by simp))
              hh_zero hM x hxδ
          have hpow : δ⁻¹ ^ i * δ ^ (k + 1 - (j - i)) ≤ δ := by
            have hexp : k + 1 - (j - i) = i + (k - j + 1) := by omega
            rw [hexp, pow_add, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hδ_pos.ne', one_pow, one_mul]
            have hle1 : δ ≤ 1 := by linarith
            calc δ ^ (k - j + 1) ≤ δ ^ 1 := pow_le_pow_of_le_one hδ_pos.le hle1 (by omega)
              _ = δ := pow_one δ
          calc (j.choose i : ℝ) * ‖iteratedFDeriv ℝ i (coneCutoff u δ) x‖ *
                  ‖iteratedFDeriv ℝ (j - i) h x‖
              ≤ (j.choose i : ℝ) * (K * δ⁻¹ ^ i) * (M * δ ^ (k + 1 - (j - i))) := by gcongr
            _ = (j.choose i : ℝ) * (K * M * (δ⁻¹ ^ i * δ ^ (k + 1 - (j - i)))) := by ring
            _ ≤ (j.choose i : ℝ) * (K * M * δ) := by gcongr
        calc ∑ i ∈ Finset.range (j + 1), _ ≤ ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * (K * M * δ) :=
              Finset.sum_le_sum hterm
          _ = (∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ)) * (K * M * δ) := (Finset.sum_mul ..).symm
          _ = (2 : ℝ) ^ j * (K * M * δ) := by
              congr 1; exact_mod_cast Nat.sum_range_choose j
          _ ≤ (2 : ℝ) ^ k * (K * M * δ) := by
              gcongr; norm_num
          _ = (2 : ℝ) ^ k * K * M * δ := by ring
      calc ‖iteratedFDerivWithin ℝ j (fun y => coneCutoff u δ y * h y) (ball u (min R₁ (1 / 2))) x‖
          ≤ (2 : ℝ) ^ k * K * M * δ := hmul.trans hsum_le
        _ < Call * δ := by
            have : (2 : ℝ) ^ k * K * M < Call := by dsimp [Call]; linarith
            exact mul_lt_mul_of_pos_right this hδ_pos
        _ ≤ Call * (ε / (2 * Call)) := by gcongr
        _ = ε / 2 := by field_simp [hCall_pos.ne']
        _ < ε := half_lt_self hε
    · have hgt : δ < ‖‖x‖⁻¹ • x - u‖ := by rw [hunit_x]; exact not_le.mp hnear
      have hzero : bumpTerm =ᶠ[𝓝 x] (fun _ : V d => (0 : ℝ)) := by
        filter_upwards [eventually_ne_nhds hx0, coneCutoff_zero_near u hδ_pos hx0 hgt] with y hy hcy
        simp [bumpTerm, hy, hcy]
      rw [(hzero.iteratedFDeriv ℝ j).eq_of_nhds, iteratedFDeriv_zero_const_eq_zero, norm_zero]
      exact hε

/-- Openness of `StrongGauge` in the `C^2(S^{d-1})` topology: if `f` is a `StrongGauge`,
there exists `ε > 0` such that any `PosHom` smooth `f'` within `ε` of `f` in `C^2(S^{d-1})`
is also a `StrongGauge`. -/
theorem strongGauge_of_close2 (hd : 2 ≤ d) {f : V d → ℝ} (hf : StrongGauge f) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ f' : V d → ℝ, PosHom f' → (∀ x, x ≠ 0 → ContDiffAt ℝ ∞ f' x) →
      (∀ x ∈ Metric.sphere (0 : V d) 1, ∀ j ≤ 2,
        dist (iteratedFDeriv ℝ j f' x) (iteratedFDeriv ℝ j f x) < ε) →
      StrongGauge f' := by
  let S := Metric.sphere (0 : V d) 1
  have hS_ne : S.Nonempty := ⟨sectionAxis hd, by simp [S, sectionAxis_norm]⟩
  have hS_cp : IsCompact S := isCompact_sphere 0 1
  have hx_ne : ∀ x ∈ S, x ≠ 0 := fun x hx h0 => by simp [S, h0] at hx
  obtain ⟨x₀, hx₀, hm₀⟩ := hS_cp.exists_isMinOn hS_ne hf.continuous.continuousOn
  have hm₀_pos : 0 < f x₀ := hf.pos x₀ (hx_ne x₀ hx₀)
  have hcont0 : ContinuousOn f S := hf.continuous.continuousOn
  have hcont1 : ContinuousOn (fun x => ‖fderiv ℝ f x‖) S := fun x hx =>
    (((hf.smooth x (hx_ne x hx)).continuousAt_fderiv (by simp)).norm).continuousWithinAt
  have hcont2 : ContinuousOn (fun x => ‖fderiv ℝ (fderiv ℝ f) x‖) S := fun x hx =>
    ((((hf.smooth x (hx_ne x hx)).fderiv_right (by simp : (∞ : ℕ∞ω) + 1 ≤ ∞)).continuousAt_fderiv
      (by simp)).norm).continuousWithinAt
  obtain ⟨B₀, hB₀⟩ := hS_cp.exists_bound_of_continuousOn hcont0
  obtain ⟨B₁, hB₁⟩ := hS_cp.exists_bound_of_continuousOn hcont1
  obtain ⟨B₂, hB₂⟩ := hS_cp.exists_bound_of_continuousOn hcont2
  let B : ℝ := max 1 (max B₀ (max B₁ B₂))
  have hB1 : 1 ≤ B := le_max_left _ _
  have hf_le : ∀ x ∈ S, |f x| ≤ B := fun x hx =>
    (by simpa [Real.norm_eq_abs] using hB₀ x hx : |f x| ≤ B₀).trans
      ((le_max_left _ _).trans (le_max_right _ _))
  have hfd1_le : ∀ x ∈ S, ‖fderiv ℝ f x‖ ≤ B := fun x hx =>
    (by simpa [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] using hB₁ x hx :
      ‖fderiv ℝ f x‖ ≤ B₁).trans (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _))
  have hfd2_le : ∀ x ∈ S, ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ B := fun x hx =>
    ((le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using hB₂ x hx) :
      ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ B₂).trans
      (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _))
  have hcontE : ContinuousOn (fun p : V d × V d => hessianDiag (energy f) p.1 p.2) (S ×ˢ S) := by
    intro p hp
    have hE : ContDiffAt ℝ ∞ (energy f) p.1 := ((hf.smooth p.1 (hx_ne p.1 hp.1)).pow 2).div_const 2
    have hD : ContinuousAt (fderiv ℝ (fderiv ℝ (energy f))) p.1 :=
      (hE.fderiv_right (by simp : (∞ : ℕ∞ω) + 1 ≤ ∞)).continuousAt_fderiv (by simp)
    exact (((hD.comp continuousAt_fst).clm_apply continuousAt_snd).clm_apply
      continuousAt_snd).continuousWithinAt
  obtain ⟨p₀, hp₀, hm₂⟩ := (hS_cp.prod hS_cp).exists_isMinOn (hS_ne.prod hS_ne) hcontE
  have hm₂_pos : 0 < hessianDiag (energy f) p₀.1 p₀.2 :=
    hf.curved p₀.1 (hx_ne p₀.1 hp₀.1) p₀.2 (hx_ne p₀.2 hp₀.2)
  let m₂ : ℝ := hessianDiag (energy f) p₀.1 p₀.2
  have hm₂_pos' : 0 < m₂ := hm₂_pos
  let ε : ℝ := min (f x₀ / 2) (min 1 (m₂ / (12 * B)))
  have hε_pos : 0 < ε := lt_min (half_pos hm₀_pos) (lt_min one_pos (div_pos hm₂_pos' (by positivity)))
  refine ⟨ε, hε_pos, fun f' hf'_hom hf'_sm hclose => ?_⟩
  have hε_le1 : ε ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hε_lt_m0 : ε < f x₀ := (min_le_left _ _).trans_lt (half_lt_self hm₀_pos)
  have hε_le_m2 : 12 * B * ε ≤ m₂ := by
    have h1 : ε ≤ m₂ / (12 * B) := (min_le_right _ _).trans (min_le_right _ _)
    exact (le_div_iff₀' (by positivity : (0 : ℝ) < 12 * B)).mp h1
  apply strong_of_sphere hf'_hom hf'_sm
  intro x hx
  have hx0 : x ≠ 0 := hx_ne x hx
  have h0 : |f' x - f x| < ε := by
    have h := hclose x hx 0 (by omega)
    rw [dist_eq_norm, ← iteratedFDeriv_sub_at 0 ((hf'_sm x hx0).of_le (by simp))
      ((hf.smooth x hx0).of_le (by simp)), norm_iteratedFDeriv_zero] at h
    simpa [Real.norm_eq_abs] using h
  have h1 : ‖fderiv ℝ f' x - fderiv ℝ f x‖ < ε := by
    have h := hclose x hx 1 (by omega)
    rw [dist_eq_norm, ← iteratedFDeriv_sub_at 1 ((hf'_sm x hx0).of_le (by simp))
      ((hf.smooth x hx0).of_le (by simp)), norm_iteratedFDeriv_one] at h
    have hfd : fderiv ℝ (f' - f) x = fderiv ℝ f' x - fderiv ℝ f x :=
      fderiv_sub ((hf'_sm x hx0).differentiableAt (by simp)) ((hf.smooth x hx0).differentiableAt (by simp))
    rwa [hfd] at h
  have h2 : ‖fderiv ℝ (fderiv ℝ f') x - fderiv ℝ (fderiv ℝ f) x‖ < ε := by
    have h := hclose x hx 2 (by omega)
    rw [dist_eq_norm, ← iteratedFDeriv_sub_at 2 ((hf'_sm x hx0).of_le (by simp))
      ((hf.smooth x hx0).of_le (by simp))] at h
    have h2eq : ‖iteratedFDeriv ℝ 2 (f' - f) x‖ = ‖fderiv ℝ (fderiv ℝ f') x - fderiv ℝ (fderiv ℝ f) x‖ := by
      rw [iteratedFDeriv_succ_eq_comp_right, comp_apply, LinearIsometryEquiv.norm_map,
        norm_iteratedFDeriv_one]
      have hfe : fderiv ℝ (f' - f) =ᶠ[𝓝 x] fderiv ℝ f' - fderiv ℝ f := by
        filter_upwards [((hf'_sm x hx0).of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).eventually (by simp),
          ((hf.smooth x hx0).of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).eventually (by simp)] with y hy1 hy2
        exact fderiv_sub (hy1.differentiableAt one_ne_zero) (hy2.differentiableAt one_ne_zero)
      rw [hfe.fderiv_eq, fderiv_sub
        (((hf'_sm x hx0).fderiv_right (by simp : (1 : ℕ∞ω) + 1 ≤ ∞)).differentiableAt one_ne_zero)
        (((hf.smooth x hx0).fderiv_right (by simp : (1 : ℕ∞ω) + 1 ≤ ∞)).differentiableAt one_ne_zero)]
    rwa [h2eq] at h
  refine ⟨?_, fun v hv => ?_⟩
  · have hmin : f x₀ ≤ f x := hm₀ hx
    linarith [(abs_lt.mp h0).1]
  · have hv1 : ‖v‖ = 1 := by simpa [S, Metric.mem_sphere, dist_zero_right] using hv
    have he1 : hessianDiag (energy f') x v = (fderiv ℝ f' x v) ^ 2 + f' x * hessianDiag f' x v :=
      energy_hessian (hf'_sm x hx0) v
    have he2 : hessianDiag (energy f) x v = (fderiv ℝ f x v) ^ 2 + f x * hessianDiag f x v :=
      energy_hessian (hf.smooth x hx0) v
    have ha1 : |fderiv ℝ f' x v - fderiv ℝ f x v| < ε := by
      have := (fderiv ℝ f' x - fderiv ℝ f x).le_opNorm v
      rw [hv1, mul_one, sub_apply, Real.norm_eq_abs] at this
      exact this.trans_lt h1
    have ha2 : |hessianDiag f' x v - hessianDiag f x v| < ε := by
      unfold hessianDiag
      have hsub1 : (fderiv ℝ (fderiv ℝ f') x v v) - (fderiv ℝ (fderiv ℝ f) x v v) =
          (fderiv ℝ (fderiv ℝ f') x - fderiv ℝ (fderiv ℝ f) x) v v := by simp
      rw [hsub1, ← Real.norm_eq_abs]
      calc ‖(fderiv ℝ (fderiv ℝ f') x - fderiv ℝ (fderiv ℝ f) x) v v‖
          ≤ ‖(fderiv ℝ (fderiv ℝ f') x - fderiv ℝ (fderiv ℝ f) x) v‖ * ‖v‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ ‖fderiv ℝ (fderiv ℝ f') x - fderiv ℝ (fderiv ℝ f) x‖ * ‖v‖ * ‖v‖ := by
            gcongr; exact ContinuousLinearMap.le_opNorm _ _
        _ = ‖fderiv ℝ (fderiv ℝ f') x - fderiv ℝ (fderiv ℝ f) x‖ := by rw [hv1]; ring
        _ < ε := h2
    have hb0 : |f x| ≤ B := hf_le x hx
    have hb1 : |fderiv ℝ f x v| ≤ B := by
      have := (fderiv ℝ f x).le_opNorm v
      rw [hv1, mul_one, Real.norm_eq_abs] at this
      exact this.trans (hfd1_le x hx)
    have hb2 : |hessianDiag f x v| ≤ B := by
      unfold hessianDiag
      rw [← Real.norm_eq_abs]
      calc ‖fderiv ℝ (fderiv ℝ f) x v v‖ ≤ ‖fderiv ℝ (fderiv ℝ f) x v‖ * ‖v‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ ‖fderiv ℝ (fderiv ℝ f) x‖ * ‖v‖ * ‖v‖ := by
            gcongr; exact ContinuousLinearMap.le_opNorm _ _
        _ = ‖fderiv ℝ (fderiv ℝ f) x‖ := by rw [hv1]; ring
        _ ≤ B := hfd2_le x hx
    have hdiff_E : |hessianDiag (energy f') x v - hessianDiag (energy f) x v| < 12 * B * ε := by
      rw [he1, he2]
      have hterm1 : |(fderiv ℝ f' x v) ^ 2 - (fderiv ℝ f x v) ^ 2| ≤ (2 * B + 1) * ε := by
        have hfac : (fderiv ℝ f' x v) ^ 2 - (fderiv ℝ f x v) ^ 2 =
            (fderiv ℝ f' x v - fderiv ℝ f x v) * (fderiv ℝ f' x v + fderiv ℝ f x v) := by ring
        rw [hfac, abs_mul]
        have hsum : |fderiv ℝ f' x v + fderiv ℝ f x v| ≤ 2 * B + 1 := by
          have : fderiv ℝ f' x v + fderiv ℝ f x v =
              (fderiv ℝ f' x v - fderiv ℝ f x v) + 2 * fderiv ℝ f x v := by ring
          rw [this]
          calc |(fderiv ℝ f' x v - fderiv ℝ f x v) + 2 * fderiv ℝ f x v|
              ≤ |fderiv ℝ f' x v - fderiv ℝ f x v| + |2 * fderiv ℝ f x v| := abs_add_le _ _
            _ ≤ ε + 2 * B := by
                rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
                linarith [ha1.le, hb1]
            _ ≤ 2 * B + 1 := by linarith
        calc |fderiv ℝ f' x v - fderiv ℝ f x v| * |fderiv ℝ f' x v + fderiv ℝ f x v|
            ≤ ε * (2 * B + 1) := by gcongr
          _ = (2 * B + 1) * ε := mul_comm _ _
      have hterm2 : |f' x * hessianDiag f' x v - f x * hessianDiag f x v| ≤ (2 * B + 1) * ε := by
        have hfac : f' x * hessianDiag f' x v - f x * hessianDiag f x v =
            (f' x - f x) * hessianDiag f' x v + f x * (hessianDiag f' x v - hessianDiag f x v) := by ring
        rw [hfac]
        have hf'2 : |hessianDiag f' x v| ≤ B + 1 := by
          have : hessianDiag f' x v = (hessianDiag f' x v - hessianDiag f x v) + hessianDiag f x v := by ring
          rw [this]
          exact (abs_add_le _ _).trans (by linarith [ha2.le, hb2])
        calc |(f' x - f x) * hessianDiag f' x v + f x * (hessianDiag f' x v - hessianDiag f x v)|
            ≤ |f' x - f x| * |hessianDiag f' x v| + |f x| * |hessianDiag f' x v - hessianDiag f x v| := by
              calc _ ≤ |(f' x - f x) * hessianDiag f' x v| + |f x * (hessianDiag f' x v - hessianDiag f x v)| := abs_add_le _ _
                _ = _ := by rw [abs_mul, abs_mul]
          _ ≤ ε * (B + 1) + B * ε := by gcongr
          _ = (2 * B + 1) * ε := by ring
      have hsum : ((fderiv ℝ f' x v) ^ 2 + f' x * hessianDiag f' x v) -
          ((fderiv ℝ f x v) ^ 2 + f x * hessianDiag f x v) =
          ((fderiv ℝ f' x v) ^ 2 - (fderiv ℝ f x v) ^ 2) +
          (f' x * hessianDiag f' x v - f x * hessianDiag f x v) := by ring
      rw [hsum]
      calc _ ≤ |(fderiv ℝ f' x v) ^ 2 - (fderiv ℝ f x v) ^ 2| +
              |f' x * hessianDiag f' x v - f x * hessianDiag f x v| := abs_add_le _ _
        _ ≤ (2 * B + 1) * ε + (2 * B + 1) * ε := add_le_add hterm1 hterm2
        _ < 12 * B * ε := by nlinarith [hB1, hε_pos]
    have hmin2 : m₂ ≤ hessianDiag (energy f) x v := by
      have := hm₂ (show (x, v) ∈ S ×ˢ S from ⟨hx, hv⟩)
      exact this
    linarith [(abs_lt.mp hdiff_E).1]

/-- Multi-site infinite-jet smooth cone gluing for `StrongGauge`. -/
theorem cone_glue_strong (hd : 2 ≤ d) :
    ∀ (N : ℕ) {f : V d → ℝ} (_ : StrongGauge f)
      (u : Fin N → V d) (_ : ∀ i, ‖u i‖ = 1) (_ : Pairwise fun i j => u i ≠ u j)
      (g : Fin N → V d → ℝ) (ρ : Fin N → ℝ) (_ : ∀ i, 0 < ρ i)
      (_ : ∀ i, ∀ y ∈ ball (u i) (ρ i), ContDiffAt ℝ ∞ (g i) y)
      (_ : ∀ i, ∀ᶠ x in 𝓝 (u i), ∀ a : ℝ, 0 < a → g i (a • x) = a * g i x)
      (_ : ∀ i j, iteratedFDeriv ℝ j (g i) (u i) = iteratedFDeriv ℝ j f (u i))
      (k : ℕ) {r_keep ε : ℝ} (_ : 0 < r_keep) (_ : 0 < ε),
      ∃ f' : V d → ℝ, StrongGauge f' ∧
        (∀ i, f' =ᶠ[𝓝 (u i)] g i) ∧
        (∀ x, x ≠ 0 → (∀ i, r_keep ≤ ‖‖x‖⁻¹ • x - u i‖) → f' x = f x) ∧
        (∀ x ∈ Metric.sphere (0 : V d) 1, ∀ j ≤ k,
          dist (iteratedFDeriv ℝ j f' x) (iteratedFDeriv ℝ j f x) < ε)
  | 0, f, hf, _, _, _, _, _, _, _, _, _, _, _, ε, _, hε =>
    ⟨f, hf, fun i => i.elim0, fun _ _ _ => rfl, fun _ _ _ _ => by simpa using hε⟩
  | N + 1, f, hf, u, hu, hpair, g, ρ, hρ, hg_sm, hg_hom, hjet, k, r_keep, ε, hrk, hε => by
    obtain ⟨ε₂, hε₂, hstrong⟩ := strongGauge_of_close2 hd hf
    let k' := max k 2
    let ε' := min (ε / 2) ε₂
    have hε' : 0 < ε' := lt_min (half_pos hε) hε₂
    have hr₁_ex : ∃ r₁ : ℝ, 0 < r₁ ∧ r₁ ≤ r_keep ∧ ∀ i : Fin N, r₁ < ‖u i.succ - u 0‖ := by
      cases N with
      | zero => exact ⟨r_keep, hrk, le_rfl, fun i => i.elim0⟩
      | succ M =>
        let ds : Fin (M + 1) → ℝ := fun i => ‖u i.succ - u 0‖
        have hpos : ∀ i, 0 < ds i := fun i =>
          norm_pos_iff.mpr (sub_ne_zero.mpr (hpair (Fin.succ_ne_zero i)))
        let dmin := Finset.univ.inf' Finset.univ_nonempty ds
        have hdmin_pos : 0 < dmin := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ => hpos i
        refine ⟨min r_keep (dmin / 2), lt_min hrk (half_pos hdmin_pos), min_le_left _ _, fun i => ?_⟩
        exact (min_le_right r_keep (dmin / 2)).trans_lt ((half_lt_self hdmin_pos).trans_le
          (Finset.inf'_le ds (Finset.mem_univ i)))
    obtain ⟨r₁, hr₁_pos, hr₁_le, hr₁_lt⟩ := hr₁_ex
    obtain ⟨δ, f₁, hδ_pos, hδ_lt_r₁, _, hf₁_hom, hf₁_sm, hf₁_u0, hf₁_far, hf₁_close⟩ :=
      cone_glue_one (hu 0) hf.hom hf.smooth (hρ 0) (hg_sm 0) (hg_hom 0) k'
        (fun j _ => hjet 0 j) hr₁_pos hε'
    have hf₁_sg : StrongGauge f₁ :=
      hstrong f₁ hf₁_hom hf₁_sm fun x hx j hj =>
        (hf₁_close x hx j (hj.trans (le_max_right _ _))).trans_le (min_le_right _ _)
    have hf₁_eq_succ (i : Fin N) : f₁ =ᶠ[𝓝 (u i.succ)] f := by
      have hu_nz : u i.succ ≠ 0 := by intro h0; have := hu i.succ; simp [h0] at this
      have hgt : δ < ‖‖u i.succ‖⁻¹ • u i.succ - u 0‖ := by
        rw [hu i.succ, inv_one, one_smul]; exact hδ_lt_r₁.trans (hr₁_lt i)
      have hc : ContinuousAt (fun x : V d => ‖‖x‖⁻¹ • x - u 0‖) (u i.succ) :=
        (((continuousAt_id.norm.inv₀ (norm_ne_zero_iff.mpr hu_nz)).smul continuousAt_id).sub
          continuousAt_const).norm
      filter_upwards [eventually_ne_nhds hu_nz, hc.eventually (lt_mem_nhds hgt)] with x hx hlt
      exact hf₁_far x hx hlt.le
    obtain ⟨f₂, hf₂_sg, hf₂_near, hf₂_far, hf₂_close⟩ :=
      cone_glue_strong hd N hf₁_sg (u ∘ Fin.succ) (fun i => hu i.succ)
        (fun i j hij => hpair ((Fin.succ_injective _).ne hij))
        (g ∘ Fin.succ) (ρ ∘ Fin.succ) (fun i => hρ i.succ)
        (fun i => hg_sm i.succ) (fun i => hg_hom i.succ)
        (fun i j => (hjet i.succ j).trans ((hf₁_eq_succ i).iteratedFDeriv ℝ j).eq_of_nhds.symm)
        k hr₁_pos (half_pos hε)
    refine ⟨f₂, hf₂_sg, ?_, ?_, ?_⟩
    · intro i
      refine Fin.cases ?_ (fun j => hf₂_near j) i
      have hu0_nz : u 0 ≠ 0 := by intro h0; have := hu 0; simp [h0] at this
      have hfar0 : ∀ᶠ x in 𝓝 (u 0), ∀ j : Fin N, r₁ ≤ ‖‖x‖⁻¹ • x - u j.succ‖ := by
        apply eventually_all.mpr
        intro j
        have hgt : r₁ < ‖‖u 0‖⁻¹ • u 0 - u j.succ‖ := by
          rw [hu 0, inv_one, one_smul, norm_sub_rev]; exact hr₁_lt j
        have hc : ContinuousAt (fun x : V d => ‖‖x‖⁻¹ • x - u j.succ‖) (u 0) :=
          (((continuousAt_id.norm.inv₀ (norm_ne_zero_iff.mpr hu0_nz)).smul continuousAt_id).sub
            continuousAt_const).norm
        exact (hc.eventually (lt_mem_nhds hgt)).mono fun _ hlt => hlt.le
      filter_upwards [eventually_ne_nhds hu0_nz, hfar0, hf₁_u0] with x hx hfar h1
      rw [hf₂_far x hx hfar, h1]
    · intro x hx hall
      have h1 : ∀ i : Fin N, r₁ ≤ ‖‖x‖⁻¹ • x - u i.succ‖ := fun i => hr₁_le.trans (hall i.succ)
      have h0 : δ ≤ ‖‖x‖⁻¹ • x - u 0‖ := (hδ_lt_r₁.le.trans hr₁_le).trans (hall 0)
      rw [hf₂_far x hx h1, hf₁_far x hx h0]
    · intro x hx j hj
      calc dist (iteratedFDeriv ℝ j f₂ x) (iteratedFDeriv ℝ j f x)
          ≤ dist (iteratedFDeriv ℝ j f₂ x) (iteratedFDeriv ℝ j f₁ x) +
            dist (iteratedFDeriv ℝ j f₁ x) (iteratedFDeriv ℝ j f x) := dist_triangle _ _ _
        _ < ε / 2 + ε / 2 := add_lt_add (hf₂_close x hx j hj)
            ((hf₁_close x hx j (hj.trans (le_max_left _ _))).trans_le (min_le_left _ _))
        _ = ε := add_halves ε

/-- Single-site symmetric cone gluing preserving evenness `f(-x) = f(x)` (hence `Homogeneous`). -/
theorem cone_glue_sym_one
    {f g : V d → ℝ} {u : V d} (hu : ‖u‖ = 1)
    (hf_hom : Homogeneous f) (hf_sm : ∀ x, x ≠ 0 → ContDiffAt ℝ ∞ f x)
    {ρ : ℝ} (hρ : 0 < ρ) (hg_sm : ∀ y ∈ ball u ρ, ContDiffAt ℝ ∞ g y)
    (hg_hom : ∀ᶠ x in 𝓝 u, ∀ a : ℝ, 0 < a → g (a • x) = a * g x)
    (k : ℕ) (hjet : ∀ j ≤ k, iteratedFDeriv ℝ j g u = iteratedFDeriv ℝ j f u)
    {r₀ ε : ℝ} (hr₀ : 0 < r₀) (hε : 0 < ε) :
    ∃ (δ : ℝ) (f' : V d → ℝ), 0 < δ ∧ δ < r₀ ∧ δ < 1 / 2 ∧
      Homogeneous f' ∧ (∀ x, x ≠ 0 → ContDiffAt ℝ ∞ f' x) ∧
      f' =ᶠ[𝓝 u] g ∧
      (∀ x, x ≠ 0 → δ ≤ ‖‖x‖⁻¹ • x - u‖ → δ ≤ ‖‖x‖⁻¹ • x + u‖ → f' x = f x) ∧
      (∀ x ∈ Metric.sphere (0 : V d) 1, ∀ j ≤ k,
        dist (iteratedFDeriv ℝ j f' x) (iteratedFDeriv ℝ j f x) < ε) := by
  let r₁ := min r₀ (1 / 2)
  have hr₁ : 0 < r₁ := lt_min hr₀ (by norm_num)
  obtain ⟨δ, f₁, hδ_pos, hδ_lt_r₁, _, hf₁_hom, hf₁_sm, hf₁_u, hf₁_far, hf₁_close⟩ :=
    cone_glue_one hu hf_hom.posHom hf_sm hρ hg_sm hg_hom k hjet hr₁ (half_pos hε)
  have hδ_lt_half : δ < 1 / 2 := hδ_lt_r₁.trans_le (min_le_right _ _)
  have hδ_lt_r₀ : δ < r₀ := hδ_lt_r₁.trans_le (min_le_left _ _)
  let f' : V d → ℝ := fun x => f₁ x + f₁ (-x) - f x
  have hfeven (x : V d) : f (-x) = f x := by
    have := hf_hom (-1) x; simpa using this
  refine ⟨δ, f', hδ_pos, hδ_lt_r₀, hδ_lt_half, ?_, ?_, ?_, ?_, ?_⟩
  · intro a x
    by_cases ha : 0 ≤ a
    · rw [Real.norm_of_nonneg ha]
      simp only [f', ← smul_neg, hf₁_hom a ha, hf_hom.posHom a ha]; ring
    · have ha' : 0 ≤ -a := by linarith
      rw [Real.norm_of_nonpos (le_of_not_ge ha)]
      have h1 : a • x = (-a) • (-x) := by rw [neg_smul, smul_neg, neg_neg]
      have h2 : -(a • x) = (-a) • x := by rw [← neg_smul]
      simp only [f']
      rw [h2, h1, hf₁_hom (-a) ha' (-x), hf₁_hom (-a) ha' x, hf_hom.posHom (-a) ha' (-x), hfeven x]
      ring
  · intro x hx
    exact ((hf₁_sm x hx).add ((hf₁_sm (-x) (neg_ne_zero.mpr hx)).comp x contDiffAt_id.neg)).sub
      (hf_sm x hx)
  · have hu0 : u ≠ 0 := by intro h0; simp [h0] at hu
    have hneg_far : ∀ᶠ x in 𝓝 u, δ < ‖‖-x‖⁻¹ • (-x) - u‖ := by
      have hval : δ < ‖‖-u‖⁻¹ • (-u) - u‖ := by
        rw [norm_neg, hu, inv_one, one_smul, ← neg_add', norm_neg, ← two_smul ℝ u, norm_smul,
          Real.norm_of_nonneg (by norm_num), hu, mul_one]
        linarith
      have hc : ContinuousAt (fun x : V d => ‖‖-x‖⁻¹ • (-x) - u‖) u :=
        (((continuousAt_neg.norm.inv₀ (norm_ne_zero_iff.mpr (neg_ne_zero.mpr hu0))).smul
          continuousAt_neg).sub continuousAt_const).norm
      exact hc.eventually (lt_mem_nhds hval)
    filter_upwards [eventually_ne_nhds hu0, hneg_far, hf₁_u] with x hx hnf h1
    have h2 : f₁ (-x) = f (-x) := hf₁_far (-x) (neg_ne_zero.mpr hx) hnf.le
    simp only [f', h2, hfeven x, add_sub_cancel_right, h1]
  · intro x hx h1 h2
    have h2' : δ ≤ ‖‖-x‖⁻¹ • (-x) - u‖ := by
      rw [norm_neg, smul_neg, ← neg_add', norm_neg]; exact h2
    simp only [f', hf₁_far x hx h1, hf₁_far (-x) (neg_ne_zero.mpr hx) h2', hfeven x,
      add_sub_cancel_right]
  · intro x hx j hj
    have hx_norm : ‖x‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hx
    have hx0 : x ≠ 0 := by intro h0; simp [h0] at hx_norm
    have hnx_mem : -x ∈ Metric.sphere (0 : V d) 1 := by
      simpa [Metric.mem_sphere, dist_zero_right] using hx_norm
    have hstrict : δ < ‖‖x‖⁻¹ • x - u‖ ∨ δ < ‖‖x‖⁻¹ • x + u‖ := by
      by_contra h
      push Not at h
      have h2 : ‖(2 : ℝ) • u‖ = 2 := by rw [norm_smul, Real.norm_of_nonneg (by norm_num), hu]; ring
      have htri : ‖(2 : ℝ) • u‖ ≤ ‖‖x‖⁻¹ • x + u‖ + ‖‖x‖⁻¹ • x - u‖ := by
        have heq : (2 : ℝ) • u = (‖x‖⁻¹ • x + u) - (‖x‖⁻¹ • x - u) := by rw [two_smul]; abel
        rw [heq]; exact norm_sub_le _ _
      linarith
    rcases hstrict with hpos_far | hneg_far
    · have hc : ContinuousAt (fun y : V d => ‖‖y‖⁻¹ • y - u‖) x :=
        (((continuousAt_id.norm.inv₀ (norm_ne_zero_iff.mpr hx0)).smul continuousAt_id).sub
          continuousAt_const).norm
      have heq : f' =ᶠ[𝓝 x] fun y => f₁ (-y) := by
        filter_upwards [eventually_ne_nhds hx0, hc.eventually (lt_mem_nhds hpos_far)] with y hy hlt
        dsimp only [f']; rw [hf₁_far y hy hlt.le]; ring
      have hfeq : f =ᶠ[𝓝 x] fun y => f (-y) := Eventually.of_forall fun y => (hfeven y).symm
      rw [(heq.iteratedFDeriv ℝ j).eq_of_nhds, (hfeq.iteratedFDeriv ℝ j).eq_of_nhds]
      have hcd1 : ContDiffAt ℝ (j : ℕ∞ω) f₁ (-x) := (hf₁_sm (-x) (neg_ne_zero.mpr hx0)).of_le (by simp)
      have hcd2 : ContDiffAt ℝ (j : ℕ∞ω) f (-x) := (hf_sm (-x) (neg_ne_zero.mpr hx0)).of_le (by simp)
      have hcd1' : ContDiffAt ℝ (j : ℕ∞ω) (fun y => f₁ (-y)) x :=
        hcd1.comp x ((contDiffAt_id (𝕜 := ℝ) (x := x)).neg.of_le (by simp : (j : ℕ∞ω) ≤ ∞))
      have hcd2' : ContDiffAt ℝ (j : ℕ∞ω) (fun y => f (-y)) x :=
        hcd2.comp x ((contDiffAt_id (𝕜 := ℝ) (x := x)).neg.of_le (by simp : (j : ℕ∞ω) ≤ ∞))
      rw [dist_eq_norm, ← iteratedFDeriv_sub_at j hcd1' hcd2']
      have hsub_eq : (fun y => f₁ (-y)) - (fun y => f (-y)) = fun y => (f₁ - f) (-y) := rfl
      rw [hsub_eq, norm_iteratedFDeriv_comp_neg j (h := f₁ - f) (hcd1.sub hcd2),
        iteratedFDeriv_sub_at j hcd1 hcd2, ← dist_eq_norm]
      exact (hf₁_close (-x) hnx_mem j hj).trans (half_lt_self hε)
    · have hc : ContinuousAt (fun y : V d => ‖‖y‖⁻¹ • y + u‖) x :=
        (((continuousAt_id.norm.inv₀ (norm_ne_zero_iff.mpr hx0)).smul continuousAt_id).add
          continuousAt_const).norm
      have heq : f' =ᶠ[𝓝 x] f₁ := by
        filter_upwards [eventually_ne_nhds hx0, hc.eventually (lt_mem_nhds hneg_far)] with y hy hlt
        have hlt' : δ ≤ ‖‖-y‖⁻¹ • (-y) - u‖ := by
          rw [norm_neg, smul_neg, ← neg_add', norm_neg]; exact hlt.le
        simp only [f', hf₁_far (-y) (neg_ne_zero.mpr hy) hlt', hfeven y, add_sub_cancel_right]
      rw [(heq.iteratedFDeriv ℝ j).eq_of_nhds]
      exact (hf₁_close x hx j hj).trans (half_lt_self hε)

/-- Multi-site symmetric infinite-jet cone gluing for `SmoothNorm`. -/
theorem cone_glue_symmetric (hd : 2 ≤ d) :
    ∀ (N : ℕ) {F : Gauge d} (_ : SmoothNorm F)
      (u : Fin N → V d) (_ : ∀ i, ‖u i‖ = 1) (_ : Pairwise fun i j => u i ≠ u j ∧ u i ≠ -u j)
      (g : Fin N → V d → ℝ) (ρ : Fin N → ℝ) (_ : ∀ i, 0 < ρ i)
      (_ : ∀ i, ∀ y ∈ ball (u i) (ρ i), ContDiffAt ℝ ∞ (g i) y)
      (_ : ∀ i, ∀ᶠ x in 𝓝 (u i), ∀ a : ℝ, 0 < a → g i (a • x) = a * g i x)
      (_ : ∀ i j, iteratedFDeriv ℝ j (g i) (u i) = iteratedFDeriv ℝ j (F : V d → ℝ) (u i))
      (k : ℕ) {r_keep ε : ℝ} (_ : 0 < r_keep) (_ : 0 < ε),
      ∃ F' : Gauge d, SmoothNorm F' ∧
        (∀ i, (F' : V d → ℝ) =ᶠ[𝓝 (u i)] g i) ∧
        (∀ x, x ≠ 0 → (∀ i, r_keep ≤ ‖‖x‖⁻¹ • x - u i‖ ∧ r_keep ≤ ‖‖x‖⁻¹ • x + u i‖) →
          F' x = F x) ∧
        (∀ x ∈ Metric.sphere (0 : V d) 1, ∀ j ≤ k,
          dist (iteratedFDeriv ℝ j (F' : V d → ℝ) x) (iteratedFDeriv ℝ j (F : V d → ℝ) x) < ε)
  | 0, F, hF, _, _, _, _, _, _, _, _, _, _, _, ε, _, hε =>
    ⟨F, hF, fun i => i.elim0, fun _ _ _ => rfl, fun _ _ _ _ => by simpa using hε⟩
  | N + 1, F, hF, u, hu, hpair, g, ρ, hρ, hg_sm, hg_hom, hjet, k, r_keep, ε, hrk, hε => by
    have hF_hom : Homogeneous (F : V d → ℝ) := fun a x => map_smul_eq_mul F a x
    have hF_sg : StrongGauge (F : V d → ℝ) :=
      ⟨hF_hom.posHom, fun x hx => (hF.2.2 x hx).1, fun x hx => hF.pos hx,
        fun x hx => (hF.2.2 x hx).2⟩
    obtain ⟨ε₂, hε₂, hstrong⟩ := strongGauge_of_close2 hd hF_sg
    let k' := max k 2
    let ε' := min (ε / 2) ε₂
    have hε' : 0 < ε' := lt_min (half_pos hε) hε₂
    have hr₁_ex : ∃ r₁ : ℝ, 0 < r₁ ∧ r₁ ≤ r_keep ∧
        ∀ i : Fin N, r₁ < ‖u i.succ - u 0‖ ∧ r₁ < ‖u i.succ + u 0‖ := by
      cases N with
      | zero => exact ⟨r_keep, hrk, le_rfl, fun i => i.elim0⟩
      | succ M =>
        let ds : Fin (M + 1) → ℝ := fun i => min ‖u i.succ - u 0‖ ‖u i.succ + u 0‖
        have hpos : ∀ i, 0 < ds i := fun i =>
          lt_min (norm_pos_iff.mpr (sub_ne_zero.mpr (hpair (Fin.succ_ne_zero i)).1))
            (norm_pos_iff.mpr (by
              intro heq
              exact (hpair (Fin.succ_ne_zero i)).2 (eq_neg_of_add_eq_zero_left heq)))
        let dmin := Finset.univ.inf' Finset.univ_nonempty ds
        have hdmin_pos : 0 < dmin := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ => hpos i
        refine ⟨min r_keep (dmin / 2), lt_min hrk (half_pos hdmin_pos), min_le_left _ _, fun i => ?_⟩
        have hle : min r_keep (dmin / 2) < ds i :=
          (min_le_right r_keep (dmin / 2)).trans_lt ((half_lt_self hdmin_pos).trans_le
            (Finset.inf'_le ds (Finset.mem_univ i)))
        exact lt_min_iff.mp hle
    obtain ⟨r₁, hr₁_pos, hr₁_le, hr₁_lt⟩ := hr₁_ex
    obtain ⟨δ, f₁, hδ_pos, hδ_lt_r₁, _, hf₁_hom, hf₁_sm, hf₁_u0, hf₁_far, hf₁_close⟩ :=
      cone_glue_sym_one (hu 0) hF_hom hF_sg.smooth (hρ 0) (hg_sm 0) (hg_hom 0) k'
        (fun j _ => hjet 0 j) hr₁_pos hε'
    have hf₁_sg : StrongGauge f₁ :=
      hstrong f₁ hf₁_hom.posHom hf₁_sm fun x hx j hj =>
        (hf₁_close x hx j (hj.trans (le_max_right _ _))).trans_le (min_le_right _ _)
    obtain ⟨F₁, hF₁_sm, hF₁_eq⟩ := hf₁_sg.norm hf₁_hom
    have hF₁_eq_succ (i : Fin N) : (F₁ : V d → ℝ) =ᶠ[𝓝 (u i.succ)] (F : V d → ℝ) := by
      rw [hF₁_eq]
      have hu_nz : u i.succ ≠ 0 := by intro h0; have := hu i.succ; simp [h0] at this
      have hgt1 : δ < ‖‖u i.succ‖⁻¹ • u i.succ - u 0‖ := by
        rw [hu i.succ, inv_one, one_smul]; exact hδ_lt_r₁.trans (hr₁_lt i).1
      have hgt2 : δ < ‖‖u i.succ‖⁻¹ • u i.succ + u 0‖ := by
        rw [hu i.succ, inv_one, one_smul]; exact hδ_lt_r₁.trans (hr₁_lt i).2
      have hc1 : ContinuousAt (fun x : V d => ‖‖x‖⁻¹ • x - u 0‖) (u i.succ) :=
        (((continuousAt_id.norm.inv₀ (norm_ne_zero_iff.mpr hu_nz)).smul continuousAt_id).sub
          continuousAt_const).norm
      have hc2 : ContinuousAt (fun x : V d => ‖‖x‖⁻¹ • x + u 0‖) (u i.succ) :=
        (((continuousAt_id.norm.inv₀ (norm_ne_zero_iff.mpr hu_nz)).smul continuousAt_id).add
          continuousAt_const).norm
      filter_upwards [eventually_ne_nhds hu_nz, hc1.eventually (lt_mem_nhds hgt1),
        hc2.eventually (lt_mem_nhds hgt2)] with x hx h1 h2
      exact hf₁_far x hx h1.le h2.le
    obtain ⟨F₂, hF₂_sm, hF₂_near, hF₂_far, hF₂_close⟩ :=
      cone_glue_symmetric hd N hF₁_sm (u ∘ Fin.succ) (fun i => hu i.succ)
        (fun i j hij => hpair ((Fin.succ_injective _).ne hij))
        (g ∘ Fin.succ) (ρ ∘ Fin.succ) (fun i => hρ i.succ)
        (fun i => hg_sm i.succ) (fun i => hg_hom i.succ)
        (fun i j => (hjet i.succ j).trans ((hF₁_eq_succ i).iteratedFDeriv ℝ j).eq_of_nhds.symm)
        k hr₁_pos (half_pos hε)
    refine ⟨F₂, hF₂_sm, ?_, ?_, ?_⟩
    · intro i
      refine Fin.cases ?_ (fun j => hF₂_near j) i
      have hu0_nz : u 0 ≠ 0 := by intro h0; have := hu 0; simp [h0] at this
      have hfar0 : ∀ᶠ x in 𝓝 (u 0), ∀ j : Fin N,
          r₁ ≤ ‖‖x‖⁻¹ • x - u j.succ‖ ∧ r₁ ≤ ‖‖x‖⁻¹ • x + u j.succ‖ := by
        apply eventually_all.mpr
        intro j
        have hgt1 : r₁ < ‖‖u 0‖⁻¹ • u 0 - u j.succ‖ := by
          rw [hu 0, inv_one, one_smul, norm_sub_rev]; exact (hr₁_lt j).1
        have hgt2 : r₁ < ‖‖u 0‖⁻¹ • u 0 + u j.succ‖ := by
          rw [hu 0, inv_one, one_smul, add_comm]; exact (hr₁_lt j).2
        have hc1 : ContinuousAt (fun x : V d => ‖‖x‖⁻¹ • x - u j.succ‖) (u 0) :=
          (((continuousAt_id.norm.inv₀ (norm_ne_zero_iff.mpr hu0_nz)).smul continuousAt_id).sub
            continuousAt_const).norm
        have hc2 : ContinuousAt (fun x : V d => ‖‖x‖⁻¹ • x + u j.succ‖) (u 0) :=
          (((continuousAt_id.norm.inv₀ (norm_ne_zero_iff.mpr hu0_nz)).smul continuousAt_id).add
            continuousAt_const).norm
        exact (hc1.eventually (lt_mem_nhds hgt1)).and (hc2.eventually (lt_mem_nhds hgt2))
          |>.mono fun _ ⟨h1, h2⟩ => ⟨h1.le, h2.le⟩
      filter_upwards [eventually_ne_nhds hu0_nz, hfar0, hf₁_u0] with x hx hfar h1
      rw [hF₂_far x hx hfar, show F₁ x = f₁ x from congrFun hF₁_eq x, h1]
    · intro x hx hall
      have h1 : ∀ i : Fin N, r₁ ≤ ‖‖x‖⁻¹ • x - u i.succ‖ ∧ r₁ ≤ ‖‖x‖⁻¹ • x + u i.succ‖ :=
        fun i => ⟨hr₁_le.trans (hall i.succ).1, hr₁_le.trans (hall i.succ).2⟩
      have h0a : δ ≤ ‖‖x‖⁻¹ • x - u 0‖ := (hδ_lt_r₁.le.trans hr₁_le).trans (hall 0).1
      have h0b : δ ≤ ‖‖x‖⁻¹ • x + u 0‖ := (hδ_lt_r₁.le.trans hr₁_le).trans (hall 0).2
      rw [hF₂_far x hx h1, show F₁ x = f₁ x from congrFun hF₁_eq x, hf₁_far x hx h0a h0b]
    · intro x hx j hj
      have hstep1 : dist (iteratedFDeriv ℝ j (F₁ : V d → ℝ) x) (iteratedFDeriv ℝ j (F : V d → ℝ) x) < ε / 2 := by
        rw [hF₁_eq]
        exact (hf₁_close x hx j (hj.trans (le_max_left _ _))).trans_le (min_le_left _ _)
      calc dist (iteratedFDeriv ℝ j (F₂ : V d → ℝ) x) (iteratedFDeriv ℝ j (F : V d → ℝ) x)
          ≤ dist (iteratedFDeriv ℝ j (F₂ : V d → ℝ) x) (iteratedFDeriv ℝ j (F₁ : V d → ℝ) x) +
            dist (iteratedFDeriv ℝ j (F₁ : V d → ℝ) x) (iteratedFDeriv ℝ j (F : V d → ℝ) x) :=
            dist_triangle _ _ _
        _ < ε / 2 + ε / 2 := add_lt_add (hF₂_close x hx j hj) hstep1
        _ = ε := add_halves ε

end GluingTheorems

end MinkowskiBilliard.V4
