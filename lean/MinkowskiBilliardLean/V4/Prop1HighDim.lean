module

public import MinkowskiBilliardLean.V4.Prop1Holder
public import MinkowskiBilliardLean.V3.EquilateralOrbit
public import MinkowskiBilliardLean.V3.ThirdPolarization
public import MinkowskiBilliardLean.V3.StationaryCriterion

/-! Proof of Proposition 1 in dimensions `d ≥ 3`:
for every `0 < α < 1` and `ε > 0`, a smooth norm `F` within `ε` of Euclidean in `C^{2,α}(S^{d-1})`
and a smooth positively curved table `Ω` admitting a regular triangular orbit with
`OrderGE F Ω s 3 ∧ ¬ OrderLE F Ω s 2`. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff RealInnerProductSpace

namespace MinkowskiBilliard.V4.Prop1HD

open V3 V3.Triangle V3.Triangle.Equilateral V3.Triangle.Isosceles

variable {d : ℕ}

private theorem contDiffAt_deriv_infty {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {x : ℝ} (hf : ContDiffAt ℝ ∞ f x) : ContDiffAt ℝ ∞ (deriv f) x := by
  have h := (ContinuousLinearMap.apply ℝ E (1 : ℝ)).contDiff.contDiffAt.comp x (hf.fderiv_right (m := ∞) (by simp))
  refine h.congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)
  exact rfl

/-! ### Part 1: Compactly supported table bumps preserving `Positive Ω` -/

def tabBumpProto (P : V d → ℝ) (z : V d) : ℝ :=
  Real.smoothTransition (2 - 2 * ‖z‖ ^ 2) * P z

theorem tabBumpProto_smooth {P : V d → ℝ} (hP : ContDiff ℝ ∞ P) :
    ContDiff ℝ ∞ (tabBumpProto P) :=
  (Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_const.mul (contDiff_id.norm_sq ℝ)))).mul hP

theorem tabBumpProto_zero_of_norm_ge (P : V d → ℝ) {z : V d} (hz : 1 ≤ ‖z‖) :
    tabBumpProto P z = 0 := by
  dsimp only [tabBumpProto]
  rw [Real.smoothTransition.zero_of_nonpos (by nlinarith), zero_mul]

def tabBump (v : V d) (P : V d → ℝ) (j : ℕ) (δ : ℝ) (x : V d) : ℝ :=
  δ ^ j * tabBumpProto P (δ⁻¹ • (x - v))

theorem tabBump_smooth (v : V d) {P : V d → ℝ} (hP : ContDiff ℝ ∞ P) (j : ℕ) (δ : ℝ) :
    ContDiff ℝ ∞ (tabBump v P j δ) := by
  have haff : ContDiff ℝ ∞ (fun x : V d => δ⁻¹ • (x - v)) :=
    (δ⁻¹ • ContinuousLinearMap.id ℝ (V d)).contDiff.comp (contDiff_id.sub contDiff_const)
  exact contDiff_const.mul ((tabBumpProto_smooth hP).comp haff)

theorem tabBump_zero_of_dist_ge (v : V d) (P : V d → ℝ) (j : ℕ) {δ : ℝ} (hδ : 0 < δ)
    {x : V d} (hx : δ ≤ ‖x - v‖) : tabBump v P j δ x = 0 := by
  dsimp only [tabBump]
  have h1 : 1 ≤ ‖δ⁻¹ • (x - v)‖ := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hδ.le), inv_mul_eq_div, one_le_div hδ]
    exact hx
  rw [tabBumpProto_zero_of_norm_ge P h1, mul_zero]

theorem tabBump_eq_near (v : V d) {P : V d → ℝ} {j : ℕ}
    (hPhom : ∀ c : ℝ, ∀ w : V d, P (c • w) = c ^ j * P w) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ x in 𝓝 v, tabBump v P j δ x = P (x - v) := by
  have hcont : Continuous (fun x : V d => ‖x - v‖) := (continuous_id.sub continuous_const).norm
  have h0 : ‖v - v‖ < δ / 2 := by rw [sub_self, norm_zero]; positivity
  filter_upwards [hcont.continuousAt.eventually (gt_mem_nhds h0)] with x hx
  have hnorm : ‖δ⁻¹ • (x - v)‖ ≤ 1 / 2 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hδ.le), inv_mul_eq_div]
    exact ((div_lt_iff₀ hδ).mpr (by linarith)).le
  have htr : Real.smoothTransition (2 - 2 * ‖δ⁻¹ • (x - v)‖ ^ 2) = 1 :=
    Real.smoothTransition.one_of_one_le (by nlinarith [norm_nonneg (δ⁻¹ • (x - v))])
  dsimp only [tabBump, tabBumpProto]
  rw [htr, one_mul, hPhom δ⁻¹, inv_pow]
  field_simp [pow_ne_zero j hδ.ne']

theorem tabBump_bounds (v : V d) {P : V d → ℝ} (hP : ContDiff ℝ ∞ P) (j : ℕ) (hj : 2 ≤ j) :
    ∃ C : ℝ, 0 < C ∧ ∀ δ, 0 < δ → ∀ x : V d,
      |tabBump v P j δ x| ≤ C * δ ^ j ∧
      ∀ w : V d, |hessianDiag (tabBump v P j δ) x w| ≤ C * δ ^ (j - 2) * ‖w‖ ^ 2 := by
  let K : Set (V d) := Metric.closedBall (0 : V d) 2
  have hK : IsCompact K := isCompact_closedBall (0 : V d) 2
  have hne : K.Nonempty := ⟨0, Metric.mem_closedBall_self (by norm_num)⟩
  let φ := tabBumpProto P
  have hφ : ContDiff ℝ ∞ φ := tabBumpProto_smooth hP
  obtain ⟨z₀, _, hz₀⟩ := hK.exists_isMaxOn hne hφ.continuous.abs.continuousOn
  obtain ⟨z₂, _, hz₂⟩ := hK.exists_isMaxOn hne
    ((hφ.fderiv_right (m := (2 : ℕ∞ω)) (by decide)).fderiv_right (m := (1 : ℕ∞ω)) (by decide)).continuous.norm.continuousOn
  let C : ℝ := max 1 (max |φ z₀| ‖fderiv ℝ (fderiv ℝ φ) z₂‖)
  have hC : 0 < C := lt_of_lt_of_le one_pos (le_max_left _ _)
  refine ⟨C, hC, fun δ hδ x => ?_⟩
  by_cases hfar : 3 / 2 * δ < ‖x - v‖
  · have hcont : Continuous (fun y : V d => ‖y - v‖) := (continuous_id.sub continuous_const).norm
    have hev0 : tabBump v P j δ =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
      filter_upwards [hcont.continuousAt.eventually (lt_mem_nhds hfar)] with y hy
      exact tabBump_zero_of_dist_ge v P j hδ (by linarith)
    have hval0 : tabBump v P j δ x = 0 := hev0.eq_of_nhds
    have hfd0 : fderiv ℝ (tabBump v P j δ) =ᶠ[𝓝 x] fun _ => (0 : V d →L[ℝ] ℝ) := by
      filter_upwards [hev0.fderiv (𝕜 := ℝ)] with y hy
      rw [hy]; simp
    have hfd20 : fderiv ℝ (fderiv ℝ (tabBump v P j δ)) x = 0 := by
      rw [hfd0.fderiv_eq]; simp
    refine ⟨by rw [hval0, abs_zero]; positivity, fun w => ?_⟩
    unfold hessianDiag
    rw [hfd20]; simp; positivity
  · push Not at hfar
    let z : V d := δ⁻¹ • (x - v)
    have hzK : z ∈ K := by
      rw [Metric.mem_closedBall, dist_zero_right]
      dsimp only [z]
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hδ.le), inv_mul_eq_div]
      exact (div_le_iff₀ hδ).mpr (by linarith)
    have h0 : |tabBump v P j δ x| ≤ C * δ ^ j := by
      dsimp only [tabBump]
      rw [abs_mul, abs_of_pos (pow_pos hδ j), mul_comm (δ ^ j)]
      exact mul_le_mul_of_nonneg_right ((hz₀ hzK).trans ((le_max_left _ _).trans (le_max_right _ _))) (by positivity)
    refine ⟨h0, fun w => ?_⟩
    let A : V d → V d := fun y => δ⁻¹ • (y - v)
    have hA_fd (y : V d) : HasFDerivAt A (δ⁻¹ • ContinuousLinearMap.id ℝ (V d)) y :=
      ((hasFDerivAt_id y).sub_const v).const_smul δ⁻¹
    have hfd1 (y : V d) : fderiv ℝ (tabBump v P j δ) y = (δ ^ j * δ⁻¹) • fderiv ℝ φ (A y) := by
      have h1 := ((hφ.differentiable (by simp) (A y)).hasFDerivAt.comp y (hA_fd y)).const_mul (δ ^ j)
      have h2 : fderiv ℝ (tabBump v P j δ) y =
          δ ^ j • ((fderiv ℝ φ (A y)).comp (δ⁻¹ • ContinuousLinearMap.id ℝ (V d))) := h1.fderiv
      rw [h2]; ext u; simp [mul_assoc]
    have heq2 : fderiv ℝ (fderiv ℝ (tabBump v P j δ)) x = (δ ^ j * δ⁻¹ * δ⁻¹) • fderiv ℝ (fderiv ℝ φ) z := by
      have hφ2 := ((hφ.fderiv_right (m := (1 : ℕ∞ω)) (by simp)).differentiable (by simp) z).hasFDerivAt
      have h1 := (hφ2.comp x (hA_fd x)).const_smul (δ ^ j * δ⁻¹)
      have h2 : fderiv ℝ (fderiv ℝ (tabBump v P j δ)) x =
          (δ ^ j * δ⁻¹) • ((fderiv ℝ (fderiv ℝ φ) z).comp (δ⁻¹ • ContinuousLinearMap.id ℝ (V d))) :=
        (h1.congr_of_eventuallyEq (Eventually.of_forall hfd1)).fderiv
      rw [h2]; ext u₁ u₂; simp [mul_assoc, mul_left_comm]
    unfold hessianDiag
    rw [heq2]
    simp only [smul_apply, smul_eq_mul]
    have hpow : δ ^ j * δ⁻¹ * δ⁻¹ = δ ^ (j - 2) := by
      rw [mul_assoc, ← mul_inv, ← sq, ← pow_sub₀ _ hδ.ne' hj]
    rw [hpow, abs_mul, abs_of_pos (pow_pos hδ (j - 2))]
    have hnorm2 : |fderiv ℝ (fderiv ℝ φ) z w w| ≤ C * ‖w‖ ^ 2 := by
      calc |fderiv ℝ (fderiv ℝ φ) z w w| = ‖fderiv ℝ (fderiv ℝ φ) z w w‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖fderiv ℝ (fderiv ℝ φ) z w‖ * ‖w‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ (‖fderiv ℝ (fderiv ℝ φ) z‖ * ‖w‖) * ‖w‖ :=
            mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
        _ = ‖fderiv ℝ (fderiv ℝ φ) z‖ * ‖w‖ ^ 2 := by ring
        _ ≤ C * ‖w‖ ^ 2 := mul_le_mul_of_nonneg_right
            ((hz₂ hzK).trans ((le_max_right _ _).trans (le_max_right _ _))) (sq_nonneg _)
    calc δ ^ (j - 2) * |fderiv ℝ (fderiv ℝ φ) z w w|
        ≤ δ ^ (j - 2) * (C * ‖w‖ ^ 2) := mul_le_mul_of_nonneg_left hnorm2 (by positivity)
      _ = C * δ ^ (j - 2) * ‖w‖ ^ 2 := by ring

theorem convexOn_of_hessianDiag_nonneg {g : V d → ℝ} (hg : ContDiff ℝ ∞ g)
    (hpos : ∀ x v : V d, 0 ≤ hessianDiag g x v) : ConvexOn ℝ univ g := by
  refine ⟨convex_univ, fun x _ y _ r s hr hs hrs => ?_⟩
  let φ : ℝ → ℝ := fun t => g (x + t • (y - x))
  have hφ : ContDiff ℝ ∞ φ := hg.comp (contDiff_const.add (contDiff_id.smul contDiff_const))
  have hφ' : ContDiff ℝ ∞ (deriv φ) :=
    contDiff_iff_contDiffAt.mpr fun t => contDiffAt_deriv_infty hφ.contDiffAt
  have hφ_cv : ConvexOn ℝ univ φ := by
    apply convexOn_of_deriv2_nonneg convex_univ hφ.continuous.continuousOn
      (hφ.differentiable (by simp)).differentiableOn
      (hφ'.differentiable (by simp)).differentiableOn
    intro t _
    have hdd : HasDerivAt (deriv φ) (hessianDiag g (x + t • (y - x)) (y - x)) t := by
      have h1 := dd_line (f := g) (x := x + t • (y - x)) (v := y - x) (t := 0) hg.contDiffAt
      have heq : (fun u : ℝ => g (x + t • (y - x) + u • (y - x))) = fun u => φ (t + u) := by
        funext u; dsimp only [φ]; congr 1; module
      rw [heq] at h1
      have hderiv_shift : deriv (fun u => φ (t + u)) = fun u => deriv φ (t + u) := by
        funext u
        have hd := ((hφ.differentiable (by simp) (t + u)).hasDerivAt.comp u ((hasDerivAt_id u).const_add t)).deriv
        change deriv (fun u => φ (t + u)) u = deriv φ (t + u) * 1 at hd
        simpa using hd
      rw [hderiv_shift] at h1
      have hsub : HasDerivAt (fun u : ℝ => u - t) 1 t := (hasDerivAt_id t).sub_const t
      have h1' : HasDerivAt (fun u => deriv φ (t + u))
          (hessianDiag g (x + t • (y - x) + 0 • (y - x)) (y - x)) (t - t) := by
        simpa using h1
      have h2 := HasDerivAt.comp (h₂ := fun u => deriv φ (t + u)) (h := fun u => u - t) t h1' hsub
      have hfun : ((fun u => deriv φ (t + u)) ∘ fun u => u - t) = deriv φ := by funext u; simp
      rw [hfun, mul_one, zero_smul, add_zero] at h2
      exact h2
    change 0 ≤ deriv (deriv φ) t
    rw [hdd.deriv]
    exact hpos (x + t • (y - x)) (y - x)
  have hcomb : r • x + s • y = x + s • (y - x) := by
    have : r = 1 - s := by linarith
    rw [this]; module
  rw [hcomb]
  have hcv := hφ_cv.2 (mem_univ (0 : ℝ)) (mem_univ (1 : ℝ)) hr hs hrs
  simp only [φ, smul_eq_mul, mul_zero, mul_one, zero_add, zero_smul, add_zero, one_smul,
    add_sub_cancel] at hcv
  exact hcv

/-! ### Part 2: Exact rational cubic-cancellation parameters & scalar identities -/

def hd_r (t : ℝ) : Fin 3 → ℝ
  | 0 => 1 / (1 + 2 * t)
  | 1 => 1
  | 2 => 1 / (1 + t)

def hd_a (t : ℝ) : Fin 3 → ℝ
  | 0 => 1
  | 1 => 1 + t
  | 2 => 1 + 2 * t

def hd_sig (t : ℝ) : Fin 3 → ℝ
  | 0 => hd_r t 0 + hd_r t 2 - 1 - hd_r t 0 * hd_r t 2 / hd_r t 1
  | 1 => hd_r t 1 + hd_r t 0 - 1 - hd_r t 1 * hd_r t 0 / hd_r t 2
  | 2 => hd_r t 2 + hd_r t 1 - 1 - hd_r t 2 * hd_r t 1 / hd_r t 0

def hd_al_rat (t : ℝ) : Fin 3 → ℝ
  | 0 => -(4 * t ^ 2 + 9 * t + 3) / (18 * t * (2 * t + 1) ^ 2)
  | 1 => 0
  | 2 => 0

def hd_gam_rat (t : ℝ) : Fin 3 → ℝ
  | 0 => -(20 * t ^ 3 + 31 * t ^ 2 + 18 * t + 3) / (36 * (t + 1) ^ 2 * (2 * t + 1) ^ 2)
  | 1 => (17 * t ^ 2 + 12 * t + 3) / (36 * (2 * t + 1) ^ 2)
  | 2 => (25 * t ^ 3 + 56 * t ^ 2 + 33 * t + 6) / (36 * t * (t + 1) ^ 2)

def hd_bet_rat (t : ℝ) : Fin 3 → ℝ
  | 0 => -(t ^ 3 + 20 * t ^ 2 + 39 * t + 18) / (6 * t ^ 3)
  | 1 => -(15 * t ^ 3 + 50 * t ^ 2 + 57 * t + 18) / (6 * t ^ 3)
  | 2 => (2 * t ^ 3 - 43 * t ^ 2 - 96 * t - 36) / (12 * t ^ 3)

def hd_mu_rat (t : ℝ) : Fin 3 → ℝ
  | 0 => -(3 * t ^ 2 + 6 * t + 2) * (41 * t ^ 2 + 57 * t + 18) / (3 * t ^ 3 * (t + 1) * (2 * t + 1))
  | 1 => -(21 * t ^ 4 + 132 * t ^ 3 + 253 * t ^ 2 + 168 * t + 36) / (3 * t ^ 3 * (2 * t + 1))
  | 2 => (15 * t ^ 4 + 9 * t ^ 3 - 82 * t ^ 2 - 114 * t - 36) / (3 * t ^ 3 * (t + 1))

def hd_al (t : ℝ) (i : Fin 3) : ℝ := Real.sqrt 3 * hd_al_rat t i
def hd_gam (t : ℝ) (i : Fin 3) : ℝ := Real.sqrt 3 * hd_gam_rat t i
def hd_bet (t : ℝ) (i : Fin 3) : ℝ := Real.sqrt 3 * hd_bet_rat t i
def hd_mu (t : ℝ) (i : Fin 3) : ℝ := Real.sqrt 3 * hd_mu_rat t i

theorem quad_plane_id {t x0 x1 x2 : ℝ} (ht : 0 < t) :
    hd_r t 0 * (x0 + x1) ^ 2 + hd_r t 1 * (x1 + x2) ^ 2 + hd_r t 2 * (x2 + x0) ^ 2 -
      ((1 + hd_sig t 0) * x0 ^ 2 + (1 + hd_sig t 1) * x1 ^ 2 + (1 + hd_sig t 2) * x2 ^ 2) =
    hd_r t 0 * hd_r t 1 * hd_r t 2 * (hd_a t 0 * x0 + hd_a t 1 * x1 + hd_a t 2 * x2) ^ 2 := by
  have h1t : 1 + t ≠ 0 := by linarith
  have h12t : 1 + 2 * t ≠ 0 := by linarith
  dsimp only [hd_sig, hd_r, hd_a]
  field_simp [h1t, h12t]; ring

theorem bilin_plane_id {t x0 x1 x2 w0 w1 w2 : ℝ} (ht : 0 < t) :
    hd_r t 0 * (x0 + x1) * (w0 + w1) + hd_r t 1 * (x1 + x2) * (w1 + w2) + hd_r t 2 * (x2 + x0) * (w2 + w0) -
      ((1 + hd_sig t 0) * x0 * w0 + (1 + hd_sig t 1) * x1 * w1 + (1 + hd_sig t 2) * x2 * w2) =
    hd_r t 0 * hd_r t 1 * hd_r t 2 * (hd_a t 0 * x0 + hd_a t 1 * x1 + hd_a t 2 * x2) *
      (hd_a t 0 * w0 + hd_a t 1 * w1 + hd_a t 2 * w2) := by
  have h1t : 1 + t ≠ 0 := by linarith
  have h12t : 1 + 2 * t ≠ 0 := by linarith
  dsimp only [hd_sig, hd_r, hd_a]
  field_simp [h1t, h12t]; ring

theorem pure_cubic_cancel {t x0 x1 x2 : ℝ} (ht : 0 < t)
    (hker : hd_a t 0 * x0 + hd_a t 1 * x1 + hd_a t 2 * x2 = 0) :
    let r := hd_r t
    let s := hd_sig t
    let g := hd_gam t
    let al := hd_al t
    let s3 := Real.sqrt 3
    (3 / 16 : ℝ) * r 0 * (x0 + x1) * ((1 + s 1) * x1 ^ 2 - (1 + s 0) * x0 ^ 2) -
      (3 / 8 : ℝ) * r 0 * (x1 - x0) * (x0 + x1) ^ 2 +
    ((3 / 16 : ℝ) * r 1 * (x1 + x2) * ((1 + s 2) * x2 ^ 2 - (1 + s 1) * x1 ^ 2) -
      (3 / 8 : ℝ) * r 1 * (x2 - x1) * (x1 + x2) ^ 2) +
    ((3 / 16 : ℝ) * r 2 * (x2 + x0) * ((1 + s 0) * x0 ^ 2 - (1 + s 2) * x2 ^ 2) -
      (3 / 8 : ℝ) * r 2 * (x0 - x2) * (x2 + x0) ^ 2) +
    (-(3 * s3 / 4) * g 0 * x0 ^ 3 - (3 * s3 / 4) * g 1 * x1 ^ 3 - (3 * s3 / 4) * g 2 * x2 ^ 3) +
    ((3 * s3 / 4) * al 0 * (x0 + x1) ^ 3 + (3 * s3 / 4) * al 1 * (x1 + x2) ^ 3 +
      (3 * s3 / 4) * al 2 * (x2 + x0) ^ 3) = 0 := by
  have ht1 : t + 1 ≠ 0 := by linarith
  have ht2 : 2 * t + 1 ≠ 0 := by linarith
  have h1t : 1 + t ≠ 0 := by linarith
  have h12t : 1 + 2 * t ≠ 0 := by linarith
  have hx2 : x2 = -(x0 + (1 + t) * x1) / (1 + 2 * t) := by
    dsimp only [hd_a] at hker
    rw [eq_div_iff h12t]; linarith
  have hsq : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hsimp_s3 (c : ℝ) : 3 * Real.sqrt 3 / 4 * (Real.sqrt 3 * c) = 9 / 4 * c := by
    calc 3 * Real.sqrt 3 / 4 * (Real.sqrt 3 * c) = 3 / 4 * (Real.sqrt 3 * Real.sqrt 3) * c := by ring
      _ = 3 / 4 * 3 * c := by rw [hsq]
      _ = 9 / 4 * c := by ring
  dsimp only [hd_gam, hd_al]
  simp only [neg_mul, hsimp_s3]
  dsimp only [hd_sig, hd_r, hd_gam_rat, hd_al_rat]
  rw [hx2]
  field_simp [ht.ne', ht1, ht2, h1t, h12t]
  ring

theorem mixed_cubic_cancel {t x0 x1 x2 Y0 Y1 Y2 : ℝ} (ht : 0 < t)
    (hker : hd_a t 0 * x0 + hd_a t 1 * x1 + hd_a t 2 * x2 = 0) :
    let r := hd_r t
    let m := hd_mu t
    let b := hd_bet t
    let s3 := Real.sqrt 3
    let W0 := 2 * Y1 + 2 * Y0 - Y2
    let W1 := 2 * Y2 + 2 * Y1 - Y0
    let W2 := 2 * Y0 + 2 * Y2 - Y1
    ((3 / 4 : ℝ) * r 0 * (x0 + x1) * (Y1 - Y0) - (1 / 2 : ℝ) * (x1 - x0) * W0) +
    ((3 / 4 : ℝ) * r 1 * (x1 + x2) * (Y2 - Y1) - (1 / 2 : ℝ) * (x2 - x1) * W1) +
    ((3 / 4 : ℝ) * r 2 * (x2 + x0) * (Y0 - Y2) - (1 / 2 : ℝ) * (x0 - x2) * W2) +
    (-(3 * s3 / 4) * m 0 * x0 * Y0 - (3 * s3 / 4) * m 1 * x1 * Y1 - (3 * s3 / 4) * m 2 * x2 * Y2) +
    (s3 * b 0 * (x0 + x1) * W0 + s3 * b 1 * (x1 + x2) * W1 + s3 * b 2 * (x2 + x0) * W2) = 0 := by
  have ht1 : t + 1 ≠ 0 := by linarith
  have ht2 : 2 * t + 1 ≠ 0 := by linarith
  have h1t : 1 + t ≠ 0 := by linarith
  have h12t : 1 + 2 * t ≠ 0 := by linarith
  have hx2 : x2 = -(x0 + (1 + t) * x1) / (1 + 2 * t) := by
    dsimp only [hd_a] at hker
    rw [eq_div_iff h12t]; linarith
  have hsq : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hsimp_m (c : ℝ) : 3 * Real.sqrt 3 / 4 * (Real.sqrt 3 * c) = 9 / 4 * c := by
    calc 3 * Real.sqrt 3 / 4 * (Real.sqrt 3 * c) = 3 / 4 * (Real.sqrt 3 * Real.sqrt 3) * c := by ring
      _ = 3 / 4 * 3 * c := by rw [hsq]
      _ = 9 / 4 * c := by ring
  have hsimp_b (c : ℝ) : Real.sqrt 3 * (Real.sqrt 3 * c) = 3 * c := by
    rw [← mul_assoc, hsq]
  dsimp only [hd_mu, hd_bet]
  simp only [neg_mul, hsimp_m, hsimp_b]
  dsimp only [hd_r, hd_mu_rat, hd_bet_rat]
  rw [hx2]
  field_simp [ht.ne', ht1, ht2, h1t, h12t]
  ring

/-! ### Part 3: 1-variable curve derivatives for the perturbed norm and table -/

private theorem deriv_add_at3 {u v : ℝ → ℝ} (hu : ContDiffAt ℝ ∞ u 0) (hv : ContDiffAt ℝ ∞ v 0) :
    deriv (fun s => u s + v s) 0 = deriv u 0 + deriv v 0 ∧
    deriv (deriv (fun s => u s + v s)) 0 = deriv (deriv u) 0 + deriv (deriv v) 0 ∧
    deriv (deriv (deriv (fun s => u s + v s))) 0 =
      deriv (deriv (deriv u)) 0 + deriv (deriv (deriv v)) 0 := by
  have hev1 : deriv (fun s => u s + v s) =ᶠ[𝓝 0] fun s => deriv u s + deriv v s := by
    filter_upwards [(hu.of_le (by decide : (2 : ℕ∞ω) ≤ ∞)).eventually (by simp),
      (hv.of_le (by decide : (2 : ℕ∞ω) ≤ ∞)).eventually (by simp)] with s h1 h2
    exact deriv_add (h1.differentiableAt (by decide)) (h2.differentiableAt (by decide))
  have hu1 : ContDiffAt ℝ ∞ (deriv u) 0 := contDiffAt_deriv_infty hu
  have hv1 : ContDiffAt ℝ ∞ (deriv v) 0 := contDiffAt_deriv_infty hv
  have hev2 : deriv (deriv (fun s => u s + v s)) =ᶠ[𝓝 0] fun s => deriv (deriv u) s + deriv (deriv v) s := by
    filter_upwards [hev1.deriv, (hu1.of_le (by decide : (2 : ℕ∞ω) ≤ ∞)).eventually (by simp),
      (hv1.of_le (by decide : (2 : ℕ∞ω) ≤ ∞)).eventually (by simp)] with s h1 h2 h3
    rw [h1]; exact deriv_add (h2.differentiableAt (by decide)) (h3.differentiableAt (by decide))
  exact ⟨hev1.eq_of_nhds, hev2.eq_of_nhds, by
    rw [hev2.deriv_eq]
    exact deriv_add ((contDiffAt_deriv_infty hu1).differentiableAt (by simp))
      ((contDiffAt_deriv_infty hv1).differentiableAt (by simp))⟩

private theorem deriv_const_mul_at3 (c : ℝ) (u : ℝ → ℝ) :
    deriv (fun s => c * u s) 0 = c * deriv u 0 ∧
    deriv (deriv (fun s => c * u s)) 0 = c * deriv (deriv u) 0 ∧
    deriv (deriv (deriv (fun s => c * u s))) 0 = c * deriv (deriv (deriv u)) 0 := by
  have h1 : deriv (fun s => c * u s) = fun s => c * deriv u s := funext fun s => deriv_const_mul_field c
  have h2 : deriv (deriv (fun s => c * u s)) = fun s => c * deriv (deriv u) s := by
    rw [h1]; exact funext fun s => deriv_const_mul_field c
  have h3 : deriv (deriv (deriv (fun s => c * u s))) = fun s => c * deriv (deriv (deriv u)) s := by
    rw [h2]; exact funext fun s => deriv_const_mul_field c
  exact ⟨congrFun h1 0, congrFun h2 0, congrFun h3 0⟩

private theorem deriv_prod_at3 {u v : ℝ → ℝ} (hu : ContDiffAt ℝ ∞ u 0) (hv : ContDiffAt ℝ ∞ v 0) :
    deriv (fun s => u s * v s) 0 = deriv u 0 * v 0 + u 0 * deriv v 0 ∧
    deriv (deriv (fun s => u s * v s)) 0 =
      deriv (deriv u) 0 * v 0 + 2 * deriv u 0 * deriv v 0 + u 0 * deriv (deriv v) 0 ∧
    deriv (deriv (deriv (fun s => u s * v s))) 0 =
      deriv (deriv (deriv u)) 0 * v 0 + 3 * deriv (deriv u) 0 * deriv v 0 +
      3 * deriv u 0 * deriv (deriv v) 0 + u 0 * deriv (deriv (deriv v)) 0 := by
  have hu1 := contDiffAt_deriv_infty hu; have hv1 := contDiffAt_deriv_infty hv
  have hu2 := contDiffAt_deriv_infty hu1; have hv2 := contDiffAt_deriv_infty hv1
  have hev1 : deriv (fun s => u s * v s) =ᶠ[𝓝 0] fun s => deriv u s * v s + u s * deriv v s := by
    filter_upwards [(hu.of_le (by decide : (2 : ℕ∞ω) ≤ ∞)).eventually (by simp),
      (hv.of_le (by decide : (2 : ℕ∞ω) ≤ ∞)).eventually (by simp)] with s hsu hsv
    exact ((hsu.differentiableAt (by decide)).hasDerivAt.mul (hsv.differentiableAt (by decide)).hasDerivAt).deriv
  have hev2 : deriv (deriv (fun s => u s * v s)) =ᶠ[𝓝 0] fun s =>
      deriv (deriv u) s * v s + 2 * deriv u s * deriv v s + u s * deriv (deriv v) s := by
    filter_upwards [hev1.deriv, (hu.of_le (by decide : (3 : ℕ∞ω) ≤ ∞)).eventually (by simp),
      (hv.of_le (by decide : (3 : ℕ∞ω) ≤ ∞)).eventually (by simp),
      (hu1.of_le (by decide : (2 : ℕ∞ω) ≤ ∞)).eventually (by simp),
      (hv1.of_le (by decide : (2 : ℕ∞ω) ≤ ∞)).eventually (by simp)] with s h1 hsu hsv hsu1 hsv1
    rw [h1]
    have ha := (hsu1.differentiableAt (by decide)).hasDerivAt.mul (hsv.differentiableAt (by decide)).hasDerivAt
    have hb := (hsu.differentiableAt (by decide)).hasDerivAt.mul (hsv1.differentiableAt (by decide)).hasDerivAt
    have hab := (ha.add hb).deriv
    change deriv (fun s => deriv u s * v s + u s * deriv v s) s = _ at hab
    rw [hab]; ring
  refine ⟨hev1.eq_of_nhds, hev2.eq_of_nhds, ?_⟩
  rw [hev2.deriv_eq]
  have ha := (hu2.differentiableAt (by simp)).hasDerivAt.mul (hv.differentiableAt (by simp)).hasDerivAt
  have hb := ((hu1.differentiableAt (by simp)).hasDerivAt.const_mul 2).mul (hv1.differentiableAt (by simp)).hasDerivAt
  have hc := (hu.differentiableAt (by simp)).hasDerivAt.mul (hv2.differentiableAt (by simp)).hasDerivAt
  have hd := ((ha.add hb).add hc).deriv
  change deriv (fun s => deriv (deriv u) s * v s + 2 * deriv u s * deriv v s + u s * deriv (deriv v) s) 0 = _ at hd
  rw [hd]; ring

private theorem deriv_lin_at3 (v : V d) {u : ℝ → V d} (hu : ContDiffAt ℝ ∞ u 0) :
    deriv (fun s => ⟪v, u s⟫) 0 = ⟪v, deriv u 0⟫ ∧
    deriv (deriv (fun s => ⟪v, u s⟫)) 0 = ⟪v, deriv (deriv u) 0⟫ ∧
    deriv (deriv (deriv (fun s => ⟪v, u s⟫))) 0 = ⟪v, deriv (deriv (deriv u)) 0⟫ := by
  let L := innerSL ℝ v
  have hu1 := contDiffAt_deriv_infty hu
  have hu2 := contDiffAt_deriv_infty hu1
  have hev1 : deriv (fun s => L (u s)) =ᶠ[𝓝 0] fun s => L (deriv u s) := by
    filter_upwards [(hu.of_le (by decide : (2 : ℕ∞ω) ≤ ∞)).eventually (by simp)] with s hs
    exact (L.hasFDerivAt.comp_hasDerivAt s (hs.differentiableAt (by decide)).hasDerivAt).deriv
  have hev2 : deriv (deriv (fun s => L (u s))) =ᶠ[𝓝 0] fun s => L (deriv (deriv u) s) := by
    filter_upwards [hev1.deriv, (hu1.of_le (by decide : (2 : ℕ∞ω) ≤ ∞)).eventually (by simp)] with s h1 hs
    rw [h1]; exact (L.hasFDerivAt.comp_hasDerivAt s (hs.differentiableAt (by decide)).hasDerivAt).deriv
  exact ⟨hev1.eq_of_nhds, hev2.eq_of_nhds, by
    change deriv (deriv (deriv (fun s => L (u s)))) 0 = L (deriv (deriv (deriv u)) 0)
    rw [hev2.deriv_eq]
    exact (L.hasFDerivAt.comp_hasDerivAt 0 (hu2.differentiableAt (by simp)).hasDerivAt).deriv⟩

private theorem deriv_clm_at2 (L : V d →L[ℝ] V d) {u : ℝ → V d} (hu : ContDiffAt ℝ ∞ u 0) :
    deriv (fun s => L (u s)) 0 = L (deriv u 0) ∧
    deriv (deriv (fun s => L (u s))) 0 = L (deriv (deriv u) 0) := by
  have hu1 := contDiffAt_deriv_infty hu
  have hev : deriv (fun s => L (u s)) =ᶠ[𝓝 0] fun s => L (deriv u s) := by
    filter_upwards [(hu.of_le (by decide : (2 : ℕ∞ω) ≤ ∞)).eventually (by simp)] with s hs
    exact (L.hasFDerivAt.comp_hasDerivAt s (hs.differentiableAt (by decide)).hasDerivAt).deriv
  exact ⟨hev.eq_of_nhds, by
    rw [hev.deriv_eq]
    exact (L.hasFDerivAt.comp_hasDerivAt 0 (hu1.differentiableAt (by simp)).hasDerivAt).deriv⟩

private theorem deriv_sub_vec_at3 {u v : ℝ → V d} (hu : ContDiffAt ℝ ∞ u 0) (hv : ContDiffAt ℝ ∞ v 0) :
    deriv (fun s => u s - v s) 0 = deriv u 0 - deriv v 0 ∧
    deriv (deriv (fun s => u s - v s)) 0 = deriv (deriv u) 0 - deriv (deriv v) 0 ∧
    deriv (deriv (deriv (fun s => u s - v s))) 0 = deriv (deriv (deriv u)) 0 - deriv (deriv (deriv v)) 0 := by
  have hu1 := contDiffAt_deriv_infty hu; have hv1 := contDiffAt_deriv_infty hv
  have hu2 := contDiffAt_deriv_infty hu1; have hv2 := contDiffAt_deriv_infty hv1
  have hev1 : deriv (fun s => u s - v s) =ᶠ[𝓝 0] fun s => deriv u s - deriv v s := by
    filter_upwards [(hu.of_le (by decide : (2 : ℕ∞ω) ≤ ∞)).eventually (by simp),
      (hv.of_le (by decide : (2 : ℕ∞ω) ≤ ∞)).eventually (by simp)] with s h1 h2
    exact deriv_sub (h1.differentiableAt (by decide)) (h2.differentiableAt (by decide))
  have hev2 : deriv (deriv (fun s => u s - v s)) =ᶠ[𝓝 0] fun s => deriv (deriv u) s - deriv (deriv v) s := by
    filter_upwards [hev1.deriv, (hu1.of_le (by decide : (2 : ℕ∞ω) ≤ ∞)).eventually (by simp),
      (hv1.of_le (by decide : (2 : ℕ∞ω) ≤ ∞)).eventually (by simp)] with s h1 h2 h3
    rw [h1]; exact deriv_sub (h2.differentiableAt (by decide)) (h3.differentiableAt (by decide))
  exact ⟨hev1.eq_of_nhds, hev2.eq_of_nhds, by
    rw [hev2.deriv_eq]
    exact deriv_sub (hu2.differentiableAt (by simp)) (hv2.differentiableAt (by simp))⟩

private theorem deriv_norm_sq_curve {W : ℝ → V d} (hW : ContDiffAt ℝ ∞ W 0) :
    deriv (fun s => ‖W s‖ ^ 2) 0 = 2 * ⟪W 0, deriv W 0⟫ ∧
    deriv (deriv (fun s => ‖W s‖ ^ 2)) 0 = 2 * ⟪W 0, deriv (deriv W) 0⟫ + 2 * ‖deriv W 0‖ ^ 2 ∧
    deriv (deriv (deriv (fun s => ‖W s‖ ^ 2))) 0 =
      2 * ⟪W 0, deriv (deriv (deriv W)) 0⟫ + 6 * ⟪deriv W 0, deriv (deriv W) 0⟫ := by
  have hW_ev : ∀ᶠ s in 𝓝 (0 : ℝ), ContDiffAt ℝ (3 : ℕ∞ω) W s :=
    (hW.of_le (by decide)).eventually (by simp)
  have hd1_ev : deriv (fun r => ‖W r‖ ^ 2) =ᶠ[𝓝 (0 : ℝ)] fun s => 2 * ⟪W s, deriv W s⟫ := by
    filter_upwards [hW_ev] with s hs
    have hd := (hs.differentiableAt (by decide)).hasDerivAt
    have h1 := hd.inner ℝ hd
    have hfun : (fun r => ⟪W r, W r⟫) = fun r => ‖W r‖ ^ 2 := funext fun r => real_inner_self_eq_norm_sq (W r)
    rw [hfun] at h1
    rw [h1.deriv, real_inner_comm (W s) (deriv W s)]; ring
  have hW1 : ContDiffAt ℝ ∞ (deriv W) 0 := contDiffAt_deriv_infty hW
  have hW2 : ContDiffAt ℝ ∞ (deriv (deriv W)) 0 := contDiffAt_deriv_infty hW1
  have hd2_ev : deriv (deriv (fun r => ‖W r‖ ^ 2)) =ᶠ[𝓝 (0 : ℝ)] fun s =>
      2 * ⟪W s, deriv (deriv W) s⟫ + 2 * ⟪deriv W s, deriv W s⟫ := by
    have hW1_ev : ∀ᶠ s in 𝓝 (0 : ℝ), ContDiffAt ℝ (2 : ℕ∞ω) (deriv W) s :=
      (hW1.of_le (by decide)).eventually (by simp)
    filter_upwards [hd1_ev.deriv, hW_ev, hW1_ev] with s hs hws hw1s
    rw [hs]
    have h1 := ((hws.differentiableAt (by decide)).hasDerivAt.inner ℝ
      (hw1s.differentiableAt (by decide)).hasDerivAt).const_mul 2
    rw [h1.deriv]; ring
  have hd3_0 : deriv (deriv (deriv (fun r => ‖W r‖ ^ 2))) 0 =
      2 * ⟪W 0, deriv (deriv (deriv W)) 0⟫ + 6 * ⟪deriv W 0, deriv (deriv W) 0⟫ := by
    rw [hd2_ev.deriv_eq]
    have h1 := ((hW.differentiableAt (by simp)).hasDerivAt.inner ℝ
      (hW2.differentiableAt (by simp)).hasDerivAt).const_mul 2
    have h2 := ((hW1.differentiableAt (by simp)).hasDerivAt.inner ℝ
      (hW1.differentiableAt (by simp)).hasDerivAt).const_mul 2
    have hadd := (h1.add h2).deriv
    change deriv (fun s => 2 * ⟪W s, deriv (deriv W) s⟫ + 2 * ⟪deriv W s, deriv W s⟫) 0 = _ at hadd
    rw [hadd, real_inner_comm (deriv W 0) (deriv (deriv W) 0)]; ring
  refine ⟨hd1_ev.eq_of_nhds, ?_, hd3_0⟩
  have h2 := hd2_ev.eq_of_nhds
  rwa [real_inner_self_eq_norm_sq] at h2

private theorem deriv_edge_model {A B : ℝ → ℝ} {W : ℝ → V d}
    (hA : ContDiffAt ℝ ∞ A 0) (hB : ContDiffAt ℝ ∞ B 0) (hW : ContDiffAt ℝ ∞ W 0)
    (hA0 : A 0 = Real.sqrt 3) (hB0 : B 0 = 0) (hW0 : W 0 = 0)
    (η α β : ℝ) :
    let L : ℝ → ℝ := fun s =>
      Real.sqrt (A s ^ 2 + B s ^ 2 + ‖W s‖ ^ 2) +
        (η / 2) * (B s ^ 2 / A s) + α * (B s ^ 3 / A s ^ 2) + β * (B s * ‖W s‖ ^ 2 / A s ^ 2)
    let A1 := deriv A 0; let A2 := deriv (deriv A) 0; let A3 := deriv (deriv (deriv A)) 0
    let B1 := deriv B 0; let B2 := deriv (deriv B) 0
    let W1 := deriv W 0; let W2 := deriv (deriv W) 0
    deriv (deriv L) 0 = A2 + (1 + η) * B1 ^ 2 / Real.sqrt 3 + ‖W1‖ ^ 2 / Real.sqrt 3 ∧
    deriv (deriv (deriv L)) 0 =
      A3 + (1 + η) * (Real.sqrt 3 * B1 * B2 - A1 * B1 ^ 2) +
        Real.sqrt 3 * ⟪W1, W2⟫ - A1 * ‖W1‖ ^ 2 + 2 * α * B1 ^ 3 + 2 * β * B1 * ‖W1‖ ^ 2 := by
  have hs3 : (0 : ℝ) < Real.sqrt 3 := by positivity
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  let Q : ℝ → ℝ := fun s => B s ^ 2 + ‖W s‖ ^ 2
  have hWsq : ContDiffAt ℝ ∞ (fun s => ‖W s‖ ^ 2) 0 := hW.norm_sq ℝ
  have hQ : ContDiffAt ℝ ∞ Q 0 := (hB.pow 2).add hWsq
  obtain ⟨hW1_d, hW2_d, hW3_d⟩ := deriv_norm_sq_curve hW
  rw [hW0, inner_zero_left, mul_zero] at hW1_d hW2_d hW3_d
  rw [zero_add] at hW2_d hW3_d
  have hBsq_fun : (fun s => B s ^ 2) = fun s => B s * B s := funext fun s => sq (B s)
  have hBsq_d := deriv_prod_at3 hB hB
  rw [← hBsq_fun] at hBsq_d
  have hBsq_1 : deriv (fun s => B s ^ 2) 0 = 0 := by rw [hBsq_d.1, hB0]; ring
  have hBsq_2 : deriv (deriv (fun s => B s ^ 2)) 0 = 2 * deriv B 0 ^ 2 := by rw [hBsq_d.2.1, hB0]; ring
  have hBsq_3 : deriv (deriv (deriv (fun s => B s ^ 2))) 0 = 6 * deriv B 0 * deriv (deriv B) 0 := by
    rw [hBsq_d.2.2, hB0]; ring
  have hQ_d := deriv_add_at3 (hB.pow 2) hWsq
  have hQ0 : Q 0 = 0 := by simp [Q, hB0, hW0]
  have hQ1 : deriv Q 0 = 0 := by change deriv (fun s => B s ^ 2 + ‖W s‖ ^ 2) 0 = 0; rw [hQ_d.1, hBsq_1, hW1_d, add_zero]
  have hQ2 : deriv (deriv Q) 0 = 2 * (deriv B 0 ^ 2 + ‖deriv W 0‖ ^ 2) := by
    change deriv (deriv (fun s => B s ^ 2 + ‖W s‖ ^ 2)) 0 = _; rw [hQ_d.2.1, hBsq_2, hW2_d]; ring
  have hQ3 : deriv (deriv (deriv Q)) 0 = 6 * (deriv B 0 * deriv (deriv B) 0 + ⟪deriv W 0, deriv (deriv W) 0⟫) := by
    change deriv (deriv (deriv (fun s => B s ^ 2 + ‖W s‖ ^ 2))) 0 = _; rw [hQ_d.2.2, hBsq_3, hW3_d]; ring
  let f : ℝ → ℝ := fun s => Real.sqrt (A s ^ 2 + Q s)
  have hf_pos : 0 < A 0 ^ 2 + Q 0 := by rw [hA0, hQ0, hsq3]; norm_num
  have hf_sm : ContDiffAt ℝ ∞ f 0 := (((hA.pow 2).add hQ).sqrt hf_pos.ne')
  have hf0 : f 0 = Real.sqrt 3 := by dsimp only [f]; rw [hA0, hQ0, add_zero, Real.sqrt_sq hs3.le]
  have hf_sq : (fun s => f s ^ 2) =ᶠ[𝓝 0] fun s => A s ^ 2 + Q s := by
    filter_upwards [((hA.pow 2).add hQ).continuousAt.eventually (lt_mem_nhds hf_pos)] with s hs
    exact Real.sq_sqrt hs.le
  have hfsq_d := deriv_prod_at3 hf_sm hf_sm
  have hAsq_d := deriv_prod_at3 hA hA
  have hAQ_d := deriv_add_at3 (hA.pow 2) hQ
  have hf_sq_fun : (fun s => f s ^ 2) = fun s => f s * f s := funext fun s => sq (f s)
  have hA_sq_fun : (fun s => A s ^ 2) = fun s => A s * A s := funext fun s => sq (A s)
  have hf1 : deriv f 0 = deriv A 0 := by
    have h := hf_sq.deriv_eq; rw [hAQ_d.1, hf_sq_fun, hfsq_d.1, hA_sq_fun, hAsq_d.1, hf0, hA0, hQ1] at h
    have : 2 * Real.sqrt 3 * (deriv f 0 - deriv A 0) = 0 := by linarith
    linarith [(mul_eq_zero.mp this).resolve_left (by positivity)]
  have hf2 : deriv (deriv f) 0 = deriv (deriv A) 0 + (deriv B 0 ^ 2 + ‖deriv W 0‖ ^ 2) / Real.sqrt 3 := by
    have h := hf_sq.deriv.deriv_eq; rw [hAQ_d.2.1, hf_sq_fun, hfsq_d.2.1, hA_sq_fun, hAsq_d.2.1, hf0, hA0, hf1, hQ2] at h
    field_simp [hs3.ne']; linarith
  have hf3 : deriv (deriv (deriv f)) 0 = deriv (deriv (deriv A)) 0 +
      Real.sqrt 3 * (deriv B 0 * deriv (deriv B) 0 + ⟪deriv W 0, deriv (deriv W) 0⟫) -
      deriv A 0 * (deriv B 0 ^ 2 + ‖deriv W 0‖ ^ 2) := by
    have h := hf_sq.deriv.deriv.deriv_eq
    rw [hAQ_d.2.2, hf_sq_fun, hfsq_d.2.2, hA_sq_fun, hAsq_d.2.2, hf0, hA0, hf1, hf2, hQ3] at h
    have h1 : 2 * Real.sqrt 3 * deriv (deriv (deriv f)) 0 =
        2 * Real.sqrt 3 * deriv (deriv (deriv A)) 0 +
        6 * (deriv B 0 * deriv (deriv B) 0 + ⟪deriv W 0, deriv (deriv W) 0⟫) -
        6 * deriv A 0 * ((deriv B 0 ^ 2 + ‖deriv W 0‖ ^ 2) / Real.sqrt 3) := by linarith
    have h3 : 2 * Real.sqrt 3 * (Real.sqrt 3 * (deriv B 0 * deriv (deriv B) 0 + ⟪deriv W 0, deriv (deriv W) 0⟫)) =
        6 * (deriv B 0 * deriv (deriv B) 0 + ⟪deriv W 0, deriv (deriv W) 0⟫) := by
      linear_combination 2 * (deriv B 0 * deriv (deriv B) 0 + ⟪deriv W 0, deriv (deriv W) 0⟫) * hsq3
    have h4 : 2 * Real.sqrt 3 * (deriv A 0 * (deriv B 0 ^ 2 + ‖deriv W 0‖ ^ 2)) =
        6 * deriv A 0 * ((deriv B 0 ^ 2 + ‖deriv W 0‖ ^ 2) / Real.sqrt 3) := by
      field_simp [hs3.ne']
      linear_combination 2 * deriv A 0 * (deriv B 0 ^ 2 + ‖deriv W 0‖ ^ 2) * hsq3
    have h5 : 2 * Real.sqrt 3 * (deriv (deriv (deriv f)) 0 -
        (deriv (deriv (deriv A)) 0 + Real.sqrt 3 * (deriv B 0 * deriv (deriv B) 0 + ⟪deriv W 0, deriv (deriv W) 0⟫) -
          deriv A 0 * (deriv B 0 ^ 2 + ‖deriv W 0‖ ^ 2))) = 0 := by linarith
    linarith [(mul_eq_zero.mp h5).resolve_left (by positivity)]
  let g₂ : ℝ → ℝ := fun s => B s ^ 2 / A s
  have hg₂_sm : ContDiffAt ℝ ∞ g₂ 0 := (hB.pow 2).div hA (by rw [hA0]; exact hs3.ne')
  have hg₂_eq : (fun s => A s * g₂ s) =ᶠ[𝓝 0] fun s => B s ^ 2 := by
    filter_upwards [hA.continuousAt.eventually_ne (by rw [hA0]; exact hs3.ne')] with s hs
    exact mul_div_cancel₀ _ hs
  have hg₂0 : g₂ 0 = 0 := by simp [g₂, hB0]
  have hAg₂_d := deriv_prod_at3 hA hg₂_sm
  have hg₂1 : deriv g₂ 0 = 0 := by
    have h := hg₂_eq.deriv_eq; rw [hAg₂_d.1, hA0, hg₂0, hBsq_1] at h
    exact (mul_eq_zero.mp (show Real.sqrt 3 * deriv g₂ 0 = 0 by linarith)).resolve_left hs3.ne'
  have hg₂2 : deriv (deriv g₂) 0 = 2 * deriv B 0 ^ 2 / Real.sqrt 3 := by
    have h := hg₂_eq.deriv.deriv_eq; rw [hAg₂_d.2.1, hA0, hg₂0, hg₂1, hBsq_2] at h
    field_simp [hs3.ne']; linarith
  have hg₂3 : deriv (deriv (deriv g₂)) 0 = 2 * Real.sqrt 3 * deriv B 0 * deriv (deriv B) 0 - 2 * deriv A 0 * deriv B 0 ^ 2 := by
    have h := hg₂_eq.deriv.deriv.deriv_eq; rw [hAg₂_d.2.2, hA0, hg₂0, hg₂1, hg₂2, hBsq_3] at h
    have h1 : Real.sqrt 3 * deriv (deriv (deriv g₂)) 0 =
        6 * deriv B 0 * deriv (deriv B) 0 - 3 * deriv A 0 * (2 * deriv B 0 ^ 2 / Real.sqrt 3) := by linarith
    have h3 : Real.sqrt 3 * (2 * Real.sqrt 3 * deriv B 0 * deriv (deriv B) 0) = 6 * deriv B 0 * deriv (deriv B) 0 := by
      linear_combination 2 * deriv B 0 * deriv (deriv B) 0 * hsq3
    have h4 : Real.sqrt 3 * (2 * deriv A 0 * deriv B 0 ^ 2) = 3 * deriv A 0 * (2 * deriv B 0 ^ 2 / Real.sqrt 3) := by
      field_simp [hs3.ne']
      linear_combination deriv A 0 * deriv B 0 ^ 2 * hsq3
    have h5 : Real.sqrt 3 * (deriv (deriv (deriv g₂)) 0 -
        (2 * Real.sqrt 3 * deriv B 0 * deriv (deriv B) 0 - 2 * deriv A 0 * deriv B 0 ^ 2)) = 0 := by linarith
    linarith [(mul_eq_zero.mp h5).resolve_left hs3.ne']
  let g₃ : ℝ → ℝ := fun s => B s ^ 3 / A s ^ 2
  have hA2_ne : A 0 ^ 2 ≠ 0 := by rw [hA0, hsq3]; norm_num
  have hg₃_sm : ContDiffAt ℝ ∞ g₃ 0 := (hB.pow 3).div (hA.pow 2) hA2_ne
  have hg₃_eq : (fun s => A s ^ 2 * g₃ s) =ᶠ[𝓝 0] fun s => B s * B s ^ 2 := by
    filter_upwards [(hA.pow 2).continuousAt.eventually_ne hA2_ne] with s hs
    rw [mul_div_cancel₀ _ hs]; ring
  have hg₃0 : g₃ 0 = 0 := by simp [g₃, hB0]
  have hAg₃_d := deriv_prod_at3 (hA.pow 2) hg₃_sm
  have hBB2_d := deriv_prod_at3 hB (hB.pow 2)
  have hg₃1 : deriv g₃ 0 = 0 := by
    have h := hg₃_eq.deriv_eq; rw [hAg₃_d.1, hBB2_d.1, hA0, hsq3, hB0, hg₃0, hBsq_1] at h; linarith
  have hg₃2 : deriv (deriv g₃) 0 = 0 := by
    have h := hg₃_eq.deriv.deriv_eq; rw [hAg₃_d.2.1, hBB2_d.2.1, hA0, hsq3, hB0, hg₃0, hg₃1, hBsq_1] at h; linarith
  have hg₃3 : deriv (deriv (deriv g₃)) 0 = 2 * deriv B 0 ^ 3 := by
    have h := hg₃_eq.deriv.deriv.deriv_eq
    rw [hAg₃_d.2.2, hBB2_d.2.2, hA0, hsq3, hB0, hg₃0, hg₃1, hg₃2, hBsq_1, hBsq_2] at h; linarith
  let g₄ : ℝ → ℝ := fun s => B s * ‖W s‖ ^ 2 / A s ^ 2
  have hg₄_sm : ContDiffAt ℝ ∞ g₄ 0 := (hB.mul hWsq).div (hA.pow 2) hA2_ne
  have hg₄_eq : (fun s => A s ^ 2 * g₄ s) =ᶠ[𝓝 0] fun s => B s * ‖W s‖ ^ 2 := by
    filter_upwards [(hA.pow 2).continuousAt.eventually_ne hA2_ne] with s hs
    exact mul_div_cancel₀ _ hs
  have hg₄0 : g₄ 0 = 0 := by simp [g₄, hB0]
  have hAg₄_d := deriv_prod_at3 (hA.pow 2) hg₄_sm
  have hBW_d := deriv_prod_at3 hB hWsq
  have hg₄1 : deriv g₄ 0 = 0 := by
    have h := hg₄_eq.deriv_eq; rw [hAg₄_d.1, hBW_d.1, hA0, hsq3, hB0, hW0, norm_zero, zero_pow two_ne_zero, hg₄0, hW1_d] at h
    linarith
  have hg₄2 : deriv (deriv g₄) 0 = 0 := by
    have h := hg₄_eq.deriv.deriv_eq; rw [hAg₄_d.2.1, hBW_d.2.1, hA0, hsq3, hB0, hW0, norm_zero, zero_pow two_ne_zero, hg₄0, hg₄1, hW1_d] at h
    linarith
  have hg₄3 : deriv (deriv (deriv g₄)) 0 = 2 * deriv B 0 * ‖deriv W 0‖ ^ 2 := by
    have h := hg₄_eq.deriv.deriv.deriv_eq
    rw [hAg₄_d.2.2, hBW_d.2.2, hA0, hsq3, hB0, hW0, norm_zero, zero_pow two_ne_zero, hg₄0, hg₄1, hg₄2, hW1_d, hW2_d] at h
    linarith
  have h2m : ContDiffAt ℝ ∞ (fun s => (η / 2) * g₂ s) 0 := (contDiffAt_const (c := η / 2)).mul hg₂_sm
  have h3m : ContDiffAt ℝ ∞ (fun s => α * g₃ s) 0 := (contDiffAt_const (c := α)).mul hg₃_sm
  have h4m : ContDiffAt ℝ ∞ (fun s => β * g₄ s) 0 := (contDiffAt_const (c := β)).mul hg₄_sm
  have h12 := deriv_add_at3 hf_sm h2m
  have h123 := deriv_add_at3 (hf_sm.add h2m) h3m
  have h1234 := deriv_add_at3 ((hf_sm.add h2m).add h3m) h4m
  have hs2 := deriv_const_mul_at3 (η / 2) g₂
  have hs3' := deriv_const_mul_at3 α g₃
  have hs4 := deriv_const_mul_at3 β g₄
  have hL_eq : (fun s => Real.sqrt (A s ^ 2 + B s ^ 2 + ‖W s‖ ^ 2) +
      (η / 2) * (B s ^ 2 / A s) + α * (B s ^ 3 / A s ^ 2) + β * (B s * ‖W s‖ ^ 2 / A s ^ 2)) =
      fun s => f s + (η / 2) * g₂ s + α * g₃ s + β * g₄ s := by
    funext s; simp only [f, Q, g₂, g₃, g₄, add_assoc]
  dsimp only
  rw [hL_eq]
  constructor
  · rw [h1234.2.1, h123.2.1, h12.2.1, hs2.2.1, hs3'.2.1, hs4.2.1, hf2, hg₂2, hg₃2, hg₄2]; ring
  · rw [h1234.2.2, h123.2.2, h12.2.2, hs2.2.2, hs3'.2.2, hs4.2.2, hf3, hg₂3, hg₃3, hg₄3]; ring

/-! ### Part 4: Curve boundary derivatives from `G_i (γ s) = 0` -/

private theorem deriv_wall_model {a b c t_v : V d} {σ γ_c μ : ℝ}
    (hf : Frame a b c)
    {γ : ℝ → V d} (hγ : ContDiffAt ℝ ∞ γ 0) (hγ0 : γ 0 = a)
    (hG : ∀ᶠ s in 𝓝 (0 : ℝ),
      ‖γ s‖ ^ 2 + 3 * ‖perp a b c (γ s)‖ ^ 2 + 6 * ⟪a, γ s⟫ - 7 +
        σ * ⟪t_v, γ s - a⟫ ^ 2 + γ_c * ⟪t_v, γ s - a⟫ ^ 3 +
        μ * ⟪t_v, γ s - a⟫ * ‖perp a b c (γ s)‖ ^ 2 = 0) :
    let x := ⟪t_v, deriv γ 0⟫
    let y := perp a b c (deriv γ 0)
    let z := ⟪a, deriv (deriv γ) 0⟫
    let w := ⟪t_v, deriv (deriv γ) 0⟫
    let q := perp a b c (deriv (deriv γ) 0)
    let z3 := ⟪a, deriv (deriv (deriv γ)) 0⟫
    ⟪a, deriv γ 0⟫ = 0 ∧
    (‖deriv γ 0‖ ^ 2 = x ^ 2 + ‖y‖ ^ 2 →
      8 * z + 2 * (1 + σ) * x ^ 2 + 8 * ‖y‖ ^ 2 = 0) ∧
    (⟪deriv γ 0, deriv (deriv γ) 0⟫ = x * w + ⟪y, q⟫ →
      8 * z3 + 6 * (1 + σ) * x * w + 24 * ⟪y, q⟫ + 6 * γ_c * x ^ 3 + 6 * μ * x * ‖y‖ ^ 2 = 0) := by
  let P := perp a b c
  let W : ℝ → V d := fun s => P (γ s)
  let φ : ℝ → ℝ := fun s => ⟪t_v, γ s - a⟫
  have hW : ContDiffAt ℝ ∞ W 0 := P.contDiff.contDiffAt.comp 0 hγ
  have hφ : ContDiffAt ℝ ∞ φ 0 := (innerSL ℝ t_v).contDiff.contDiffAt.comp 0 (hγ.sub contDiffAt_const)
  have hW0 : W 0 = 0 := by simp [W, P, hγ0, hf.zero]
  have hφ0 : φ 0 = 0 := by simp [φ, hγ0]
  have hW_d := deriv_clm_at2 P hγ
  have hφ_d : deriv φ 0 = ⟪t_v, deriv γ 0⟫ ∧ deriv (deriv φ) 0 = ⟪t_v, deriv (deriv γ) 0⟫ := by
    have h := deriv_lin_at3 t_v (u := fun s => γ s - a) (hγ.sub contDiffAt_const)
    have hd1 : deriv (fun s => γ s - a) = deriv γ := funext fun s => deriv_sub_const a
    have hd2 : deriv (deriv (fun s => γ s - a)) = deriv (deriv γ) := by rw [hd1]
    exact ⟨by rw [← hd1]; exact h.1, by rw [← hd2]; exact h.2.1⟩
  have ha_d := deriv_lin_at3 a hγ
  obtain ⟨hγsq1, hγsq2, hγsq3⟩ := deriv_norm_sq_curve hγ
  rw [hγ0] at hγsq1 hγsq2 hγsq3
  obtain ⟨hWsq1, hWsq2, hWsq3⟩ := deriv_norm_sq_curve hW
  rw [hW0, inner_zero_left, mul_zero] at hWsq1 hWsq2 hWsq3
  rw [zero_add, hW_d.1] at hWsq2 hWsq3; rw [hW_d.2] at hWsq3
  have hφ2 := deriv_prod_at3 hφ hφ
  have hφ3 := deriv_prod_at3 hφ (hφ.pow 2)
  have hφW := deriv_prod_at3 hφ (hW.norm_sq ℝ)
  have hsq_φ : (fun s => φ s ^ 2) = fun s => φ s * φ s := funext fun s => sq (φ s)
  have hcb_φ : (fun s => φ s ^ 3) = fun s => φ s * φ s ^ 2 := funext fun s => by ring
  let T1 : ℝ → ℝ := fun s => ‖γ s‖ ^ 2
  let T2 : ℝ → ℝ := fun s => 3 * ‖W s‖ ^ 2
  let T3 : ℝ → ℝ := fun s => 6 * ⟪a, γ s⟫ - 7
  let T4 : ℝ → ℝ := fun s => σ * φ s ^ 2
  let T5 : ℝ → ℝ := fun s => γ_c * φ s ^ 3
  let T6 : ℝ → ℝ := fun s => μ * (φ s * ‖W s‖ ^ 2)
  have hT1 : ContDiffAt ℝ ∞ T1 0 := hγ.norm_sq ℝ
  have hT2 : ContDiffAt ℝ ∞ T2 0 := contDiffAt_const.mul (hW.norm_sq ℝ)
  have hT3 : ContDiffAt ℝ ∞ T3 0 := (contDiffAt_const.mul ((innerSL ℝ a).contDiff.contDiffAt.comp 0 hγ)).sub contDiffAt_const
  have hT4 : ContDiffAt ℝ ∞ T4 0 := contDiffAt_const.mul (hφ.pow 2)
  have hT5 : ContDiffAt ℝ ∞ T5 0 := contDiffAt_const.mul (hφ.pow 3)
  have hT6 : ContDiffAt ℝ ∞ T6 0 := contDiffAt_const.mul (hφ.mul (hW.norm_sq ℝ))
  have hG' : (fun s => T1 s + T2 s + T3 s + T4 s + T5 s + T6 s) =ᶠ[𝓝 0] fun _ => (0 : ℝ) := by
    filter_upwards [hG] with s hs; dsimp only [T1, T2, T3, T4, T5, T6, W, P, φ]; linarith
  have hT3_d : deriv T3 0 = 6 * ⟪a, deriv γ 0⟫ ∧
      deriv (deriv T3) 0 = 6 * ⟪a, deriv (deriv γ) 0⟫ ∧
      deriv (deriv (deriv T3)) 0 = 6 * ⟪a, deriv (deriv (deriv γ)) 0⟫ := by
    have h1 : deriv T3 = deriv (fun s => 6 * ⟪a, γ s⟫) := funext fun s => deriv_sub_const 7
    have hsc := deriv_const_mul_at3 6 (fun s => ⟪a, γ s⟫)
    exact ⟨by rw [h1, hsc.1, ha_d.1], by rw [h1, hsc.2.1, ha_d.2.1], by rw [h1, hsc.2.2, ha_d.2.2]⟩
  have hS12 := deriv_add_at3 hT1 hT2
  have hS123 := deriv_add_at3 (hT1.add hT2) hT3
  have hS1234 := deriv_add_at3 ((hT1.add hT2).add hT3) hT4
  have hS12345 := deriv_add_at3 (((hT1.add hT2).add hT3).add hT4) hT5
  have hS := deriv_add_at3 ((((hT1.add hT2).add hT3).add hT4).add hT5) hT6
  have h0_1 : deriv (fun s => T1 s + T2 s + T3 s + T4 s + T5 s + T6 s) 0 = 0 := by rw [hG'.deriv_eq, deriv_const]
  have h0_2 : deriv (deriv (fun s => T1 s + T2 s + T3 s + T4 s + T5 s + T6 s)) 0 = 0 := by
    have h1 : deriv (fun s => T1 s + T2 s + T3 s + T4 s + T5 s + T6 s) =ᶠ[𝓝 0] fun _ => (0 : ℝ) := by
      filter_upwards [hG'.deriv] with s hs; rw [hs, deriv_const]
    rw [h1.deriv_eq, deriv_const]
  have h0_3 : deriv (deriv (deriv (fun s => T1 s + T2 s + T3 s + T4 s + T5 s + T6 s))) 0 = 0 := by
    have h1 : deriv (fun s => T1 s + T2 s + T3 s + T4 s + T5 s + T6 s) =ᶠ[𝓝 0] fun _ => (0 : ℝ) := by
      filter_upwards [hG'.deriv] with s hs; rw [hs, deriv_const]
    have h2 : deriv (deriv (fun s => T1 s + T2 s + T3 s + T4 s + T5 s + T6 s)) =ᶠ[𝓝 0] fun _ => (0 : ℝ) := by
      filter_upwards [h1.deriv] with s hs; rw [hs, deriv_const]
    rw [h2.deriv_eq, deriv_const]
  have hT2d := deriv_const_mul_at3 3 (fun s => ‖W s‖ ^ 2)
  have hT4d := deriv_const_mul_at3 σ (fun s => φ s ^ 2)
  have hT5d := deriv_const_mul_at3 γ_c (fun s => φ s ^ 3)
  have hT6d := deriv_const_mul_at3 μ (fun s => φ s * ‖W s‖ ^ 2)
  have hφ2_0 : φ 0 ^ 2 = 0 := by rw [hφ0]; norm_num
  have hW2_0 : ‖W 0‖ ^ 2 = 0 := by rw [hW0]; simp
  refine ⟨?_, ?_, ?_⟩
  · rw [hS.1, hS12345.1, hS1234.1, hS123.1, hS12.1] at h0_1
    change deriv (fun s => ‖γ s‖ ^ 2) 0 + deriv (fun s => 3 * ‖W s‖ ^ 2) 0 + deriv T3 0 +
      deriv (fun s => σ * φ s ^ 2) 0 + deriv (fun s => γ_c * φ s ^ 3) 0 +
      deriv (fun s => μ * (φ s * ‖W s‖ ^ 2)) 0 = 0 at h0_1
    rw [hγsq1, hT2d.1, hWsq1, hT3_d.1, hT4d.1, hT5d.1, hT6d.1, hsq_φ, hφ2.1, hcb_φ, hφ3.1, hφW.1,
      hφ2_0, hφ0, hW2_0] at h0_1
    linarith
  · intro hnorm
    rw [hS.2.1, hS12345.2.1, hS1234.2.1, hS123.2.1, hS12.2.1] at h0_2
    change deriv (deriv (fun s => ‖γ s‖ ^ 2)) 0 + deriv (deriv (fun s => 3 * ‖W s‖ ^ 2)) 0 + deriv (deriv T3) 0 +
      deriv (deriv (fun s => σ * φ s ^ 2)) 0 + deriv (deriv (fun s => γ_c * φ s ^ 3)) 0 +
      deriv (deriv (fun s => μ * (φ s * ‖W s‖ ^ 2))) 0 = 0 at h0_2
    rw [hγsq2, hT2d.2.1, hWsq2, hT3_d.2.1, hT4d.2.1, hT5d.2.1, hT6d.2.1, hcb_φ, hφ3.2.1,
      hsq_φ, hφ2.2.1, hφ2.1, hφW.2.1, hφ2_0, hφ0, hW2_0, hWsq1, hφ_d.1, hnorm] at h0_2
    linarith
  · intro hinn
    rw [hS.2.2, hS12345.2.2, hS1234.2.2, hS123.2.2, hS12.2.2] at h0_3
    change deriv (deriv (deriv (fun s => ‖γ s‖ ^ 2))) 0 + deriv (deriv (deriv (fun s => 3 * ‖W s‖ ^ 2))) 0 +
      deriv (deriv (deriv T3)) 0 + deriv (deriv (deriv (fun s => σ * φ s ^ 2))) 0 +
      deriv (deriv (deriv (fun s => γ_c * φ s ^ 3))) 0 +
      deriv (deriv (deriv (fun s => μ * (φ s * ‖W s‖ ^ 2)))) 0 = 0 at h0_3
    rw [hγsq3, hT2d.2.2, hWsq3, hT3_d.2.2, hT4d.2.2, hT5d.2.2, hT6d.2.2, hcb_φ, hφ3.2.2,
      hsq_φ, hφ2.2.2, hφ2.2.1, hφ2.1, hφW.2.2, hφ2_0, hφ0, hW2_0, hWsq1, hWsq2, hφ_d.1, hφ_d.2, hinn] at h0_3
    linarith

/-! ### Part 5: Frame geometry & clean modular helpers -/

private theorem frame_decomp {a b c : V d} (hf : Frame a b c) (x : V d) :
    let t₀ := (Real.sqrt 3)⁻¹ • (b - c)
    x = ⟪a, x⟫ • a + ⟪t₀, x⟫ • t₀ + perp a b c x := by
  dsimp only
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hc : c = -(a + b) := eq_neg_of_add_eq_zero_right hf.sum
  have hinv : (Real.sqrt 3)⁻¹ * (Real.sqrt 3)⁻¹ = (3 : ℝ)⁻¹ := by rw [← mul_inv, ← sq, hsq3]
  have hbc : b - c = a + (2 : ℝ) • b := by rw [hc]; module
  have hinner_t : ⟪(Real.sqrt 3)⁻¹ • (b - c), x⟫ = (Real.sqrt 3)⁻¹ * (⟪a, x⟫ + 2 * ⟪b, x⟫) := by
    rw [hbc, real_inner_smul_left, inner_add_left, real_inner_smul_left]
  have hterm : ⟪(Real.sqrt 3)⁻¹ • (b - c), x⟫ • ((Real.sqrt 3)⁻¹ • (b - c)) =
      ((1 / 3 : ℝ) * (⟪a, x⟫ + 2 * ⟪b, x⟫)) • (a + (2 : ℝ) • b) := by
    rw [hinner_t, hbc, smul_smul]
    congr 1
    calc (Real.sqrt 3)⁻¹ * (⟪a, x⟫ + 2 * ⟪b, x⟫) * (Real.sqrt 3)⁻¹
        = ((Real.sqrt 3)⁻¹ * (Real.sqrt 3)⁻¹) * (⟪a, x⟫ + 2 * ⟪b, x⟫) := by ring
      _ = (3 : ℝ)⁻¹ * (⟪a, x⟫ + 2 * ⟪b, x⟫) := by rw [hinv]
      _ = (1 / 3 : ℝ) * (⟪a, x⟫ + 2 * ⟪b, x⟫) := by ring
  rw [hterm, perp_apply, hc]
  simp only [inner_neg_left, inner_add_left]
  module

private theorem perp_rot2 (a b c : V d) : perp c a b = perp a b c :=
  (perp_rot b c a).trans (perp_rot a b c)

private theorem frame_inner_perp_zero {a b c : V d} (hf : Frame a b c) (x : V d) :
    ⟪a, perp a b c x⟫ = 0 ∧ ⟪b, perp a b c x⟫ = 0 ∧ ⟪c, perp a b c x⟫ = 0 := by
  have hba : ⟪b, a⟫ = -1 / 2 := (real_inner_comm a b).trans hf.ab
  have hcb : ⟪c, b⟫ = -1 / 2 := (real_inner_comm b c).trans hf.bc
  have hac : ⟪a, c⟫ = -1 / 2 := (real_inner_comm c a).trans hf.ca
  have hsum_x : ⟪a, x⟫ + ⟪b, x⟫ + ⟪c, x⟫ = 0 := by
    rw [← inner_add_left, ← inner_add_left, hf.sum, inner_zero_left]
  refine ⟨?_, ?_, ?_⟩
  · rw [perp_apply, inner_sub_right, real_inner_smul_right, inner_add_right, inner_add_right,
      real_inner_smul_right, real_inner_smul_right, real_inner_smul_right, hf.unit, hf.ab, hac]; linarith
  · rw [perp_apply, inner_sub_right, real_inner_smul_right, inner_add_right, inner_add_right,
      real_inner_smul_right, real_inner_smul_right, real_inner_smul_right, hba, hf.next, hf.bc]; linarith
  · rw [perp_apply, inner_sub_right, real_inner_smul_right, inner_add_right, inner_add_right,
      real_inner_smul_right, real_inner_smul_right, real_inner_smul_right, hf.ca, hcb, hf.last]; linarith

private theorem frame_decomp_edge {a b c : V d} (hf : Frame a b c) (x : V d) :
    x = ⟪ray a b, x⟫ • ray a b + ⟪c, x⟫ • c + perp a b c x := by
  have h1 := frame_decomp hf.rot.rot x
  have hperp : perp c a b = perp a b c := perp_rot2 a b c
  have hray : (Real.sqrt 3)⁻¹ • (a - b) = -ray a b := by unfold ray; module
  rw [hperp, hray] at h1
  simpa [inner_neg_left, smul_neg, neg_smul, add_comm, add_left_comm, add_assoc] using h1

private theorem frame_norm_sq_edge {a b c : V d} (hf : Frame a b c) (x : V d) :
    ‖x‖ ^ 2 = ⟪ray a b, x⟫ ^ 2 + ⟪c, x⟫ ^ 2 + ‖perp a b c x‖ ^ 2 := by
  have hac : ⟪a, c⟫ = -1 / 2 := (real_inner_comm c a).trans hf.ca
  have hec : ⟪ray a b, c⟫ = 0 := by
    rw [ray, real_inner_smul_left, inner_sub_left, hf.bc, hac]; ring
  have hce : ⟪c, ray a b⟫ = 0 := (real_inner_comm (ray a b) c).trans hec
  have h0 := frame_inner_perp_zero hf x
  have hep : ⟪ray a b, perp a b c x⟫ = 0 := by
    rw [ray, real_inner_smul_left, inner_sub_left, h0.2.1, h0.1]; ring
  have hcp : ⟪c, perp a b c x⟫ = 0 := h0.2.2
  have hpe : ⟪perp a b c x, ray a b⟫ = 0 := (real_inner_comm (ray a b) (perp a b c x)).trans hep
  have hpc : ⟪perp a b c x, c⟫ = 0 := (real_inner_comm c (perp a b c x)).trans hcp
  have hee : ⟪ray a b, ray a b⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hf.speed, one_pow]
  conv_lhs => rw [← real_inner_self_eq_norm_sq, frame_decomp_edge hf x]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    hee, hf.last, hec, hce, hep, hcp, hpe, hpc]
  rw [real_inner_self_eq_norm_sq]
  ring

private theorem frame_inner_orth {a b c : V d} (hf : Frame a b c) (u v : V d)
    (hu : ⟪a, u⟫ = 0) :
    let t₀ := (Real.sqrt 3)⁻¹ • (b - c)
    ⟪u, v⟫ = ⟪t₀, u⟫ * ⟪t₀, v⟫ + ⟪perp a b c u, perp a b c v⟫ := by
  intro t₀
  have hba : ⟪b, a⟫ = -1 / 2 := (real_inner_comm a b).trans hf.ab
  have hta : ⟪t₀, a⟫ = 0 := by
    dsimp only [t₀]; rw [real_inner_smul_left, inner_sub_left, hba, hf.ca]; ring
  have htt : ⟪t₀, t₀⟫ = 1 := by
    dsimp only [t₀]
    rw [real_inner_self_eq_norm_sq, show (Real.sqrt 3)⁻¹ • (b - c) = -ray b c by unfold ray; module,
      norm_neg, hf.rot.speed, one_pow]
  have htp (w : V d) : ⟪t₀, perp a b c w⟫ = 0 := by
    dsimp only [t₀]; have h0 := frame_inner_perp_zero hf w
    rw [real_inner_smul_left, inner_sub_left, h0.2.1, h0.2.2]; ring
  have hpt (w : V d) : ⟪perp a b c w, t₀⟫ = 0 := (real_inner_comm _ _).trans (htp w)
  have hpa (w : V d) : ⟪perp a b c w, a⟫ = 0 := (real_inner_comm a (perp a b c w)).trans (frame_inner_perp_zero hf w).1
  have hdu : u = ⟪t₀, u⟫ • t₀ + perp a b c u := by
    have h := frame_decomp hf u; dsimp only at h; rw [hu, zero_smul, zero_add] at h; exact h
  have hdv : v = ⟪a, v⟫ • a + ⟪t₀, v⟫ • t₀ + perp a b c v := frame_decomp hf v
  conv_lhs => rw [hdu, hdv]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    hta, htt, htp, hpt, hpa]
  ring

private theorem frame_perp_t {a b c : V d} (hf : Frame a b c) :
    perp a b c ((Real.sqrt 3)⁻¹ • (b - c)) = 0 := by
  rw [show (Real.sqrt 3)⁻¹ • (b - c) = (Real.sqrt 3)⁻¹ • b - (Real.sqrt 3)⁻¹ • c by module,
    map_sub, map_smul, map_smul, show perp a b c b = 0 by rw [← perp_rot a b c]; exact hf.rot.zero,
    show perp a b c c = 0 by rw [← perp_rot a b c, ← perp_rot b c a]; exact hf.rot.rot.zero,
    smul_zero, sub_self]

private theorem capBumpEven_zero_near_of_lt {v w : V d} (hv : ‖v‖ = 1) (hw : ‖w‖ = 1)
    {δ : ℝ} (hδ0 : 0 < δ) (hδlt : 2 * δ < ‖w - ⟪v, w⟫ • v‖) (P : V d → ℝ) (j : ℕ) :
    ∀ᶠ x in 𝓝 w, capBumpEven v P j δ x = 0 := by
  have hlt : δ * |⟪v, w⟫| < ‖w - ⟪v, w⟫ • v‖ := by
    have habs : |⟪v, w⟫| ≤ 1 := by
      calc |⟪v, w⟫| ≤ ‖v‖ * ‖w‖ := abs_real_inner_le_norm v w
        _ = 1 := by rw [hv, hw, mul_one]
    nlinarith
  have hcont : Continuous (fun x : V d => ‖x - ⟪v, x⟫ • v‖ - δ * |⟪v, x⟫|) :=
    (continuous_id.sub ((innerSL ℝ v).continuous.smul continuous_const)).norm.sub
      (continuous_const.mul (innerSL ℝ v).continuous.abs)
  filter_upwards [hcont.continuousAt.eventually (lt_mem_nhds (sub_pos.mpr hlt))] with x hx
  have hstrict : δ * |⟪v, x⟫| < ‖x - ⟪v, x⟫ • v‖ := sub_pos.mp hx
  have hzero_side : ∀ y : V d, δ * |⟪v, y⟫| < ‖y - ⟪v, y⟫ • v‖ → capBump v P j δ y = 0 := by
    intro y hy
    dsimp only [capBump, capProto]
    split_ifs with hyp
    · rw [inner_capScale hv] at hyp
      rw [perp_capScale hv, inner_capScale hv, smul_comm]
      have hgt1 : 1 < ‖δ⁻¹ • ((⟪v, y⟫)⁻¹ • (y - ⟪v, y⟫ • v))‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hδ0.le),
          Real.norm_of_nonneg (inv_nonneg.mpr hyp.le), ← mul_assoc, ← mul_inv, inv_mul_eq_div,
          lt_div_iff₀ (mul_pos hδ0 hyp), one_mul]
        rw [abs_of_pos hyp] at hy; linarith
      have htr : Real.smoothTransition (2 - 2 * ‖δ⁻¹ • ((⟪v, y⟫)⁻¹ • (y - ⟪v, y⟫ • v))‖ ^ 2) = 0 :=
        Real.smoothTransition.zero_of_nonpos (by nlinarith)
      rw [htr, mul_zero, zero_mul, mul_zero]
    · simp
  have hneg_strict : δ * |⟪v, -x⟫| < ‖-x - ⟪v, -x⟫ • v‖ := by
    rw [inner_neg_right, abs_neg, show -x - (-⟪v, x⟫) • v = -(x - ⟪v, x⟫ • v) by module, norm_neg]
    exact hstrict
  simp only [capBumpEven, hzero_side x hstrict, hzero_side (-x) hneg_strict, add_zero]

private theorem norm_sq_hessianDiag (x w : V d) :
    hessianDiag (fun y : V d => ‖y‖ ^ 2) x w = 2 * ‖w‖ ^ 2 := by
  have h1 : fderiv ℝ (fun y : V d => ‖y‖ ^ 2) = fun y => 2 • innerSL ℝ y :=
    funext fun y => (hasStrictFDerivAt_norm_sq y).hasFDerivAt.fderiv
  have h2 : fderiv ℝ (fderiv ℝ (fun y : V d => ‖y‖ ^ 2)) x = (2 : ℕ) • (innerSL ℝ (E := V d)) := by
    rw [h1]
    exact ((innerSL ℝ (E := V d)).hasFDerivAt (x := x)).const_smul (2 : ℕ) |>.fderiv
  unfold hessianDiag
  rw [h2]
  simp only [smul_apply, nsmul_eq_mul, Nat.cast_ofNat]
  change 2 * ⟪w, w⟫ = 2 * ‖w‖ ^ 2
  rw [real_inner_self_eq_norm_sq]

private theorem hessianDiag_add_fn {f g : V d → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (x w : V d) :
    hessianDiag (fun y => f y + g y) x w = hessianDiag f x w + hessianDiag g x w := by
  have h1 : fderiv ℝ (fun y => f y + g y) = fun y => fderiv ℝ f y + fderiv ℝ g y :=
    funext fun y => ((hf.differentiable (by simp) y).hasFDerivAt.add
      (hg.differentiable (by simp) y).hasFDerivAt).fderiv
  have h2 : fderiv ℝ (fderiv ℝ (fun y => f y + g y)) x =
      fderiv ℝ (fderiv ℝ f) x + fderiv ℝ (fderiv ℝ g) x := by
    rw [h1]
    exact (((hf.fderiv_right (m := (1 : ℕ∞ω)) (by simp)).differentiable (by simp) x).hasFDerivAt.add
      ((hg.fderiv_right (m := (1 : ℕ∞ω)) (by simp)).differentiable (by simp) x).hasFDerivAt).fderiv
  unfold hessianDiag; rw [h2]; simp

private theorem hessianDiag_const_mul_fn (c : ℝ) {f : V d → ℝ} (hf : ContDiff ℝ ∞ f) (x w : V d) :
    hessianDiag (fun y => c * f y) x w = c * hessianDiag f x w := by
  have h1 : fderiv ℝ (fun y => c * f y) = fun y => c • fderiv ℝ f y :=
    funext fun y => ((hf.differentiable (by simp) y).hasFDerivAt.const_mul c).fderiv
  have h2 : fderiv ℝ (fderiv ℝ (fun y => c * f y)) x = c • fderiv ℝ (fderiv ℝ f) x := by
    rw [h1]
    exact (((hf.fderiv_right (m := (1 : ℕ∞ω)) (by simp)).differentiable (by simp) x).hasFDerivAt.const_smul c).fderiv
  unfold hessianDiag; rw [h2]; simp

private theorem local_fderiv_edge_zero {a b c : V d} (hf : Frame a b c) (η α β : ℝ) :
    let e := ray a b
    let g : V d → ℝ := fun x =>
      (η / 2) * (⟪c, x⟫ ^ 2 / ⟪e, x⟫) + α * (⟪c, x⟫ ^ 3 / ⟪e, x⟫ ^ 2) +
        β * (⟪c, x⟫ * ‖perp a b c x‖ ^ 2 / ⟪e, x⟫ ^ 2)
    g e = 0 ∧ fderiv ℝ g e = 0 := by
  dsimp only
  have hcb : ⟪c, b⟫ = -1 / 2 := (real_inner_comm b c).trans hf.bc
  have hec : ⟪c, ray a b⟫ = 0 := by
    rw [ray, real_inner_smul_right, inner_sub_right, hcb, hf.ca]; ring
  have hee : ⟪ray a b, ray a b⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hf.speed, one_pow]
  have hep : perp a b c (ray a b) = 0 := by
    rw [ray, map_smul, map_sub, show perp a b c b = 0 by rw [← perp_rot a b c]; exact hf.rot.zero,
      hf.zero, sub_self, smul_zero]
  constructor
  · simp [hec]
  · have hA : HasFDerivAt (fun x : V d => ⟪ray a b, x⟫) (innerSL ℝ (ray a b)) (ray a b) :=
      (innerSL ℝ (ray a b)).hasFDerivAt
    have hB : HasFDerivAt (fun x : V d => ⟪c, x⟫) (innerSL ℝ c) (ray a b) := (innerSL ℝ c).hasFDerivAt
    have hWsq : HasFDerivAt (fun x : V d => ‖perp a b c x‖ ^ 2) (0 : V d →L[ℝ] ℝ) (ray a b) := by
      have h := (perp a b c).hasFDerivAt (x := ray a b) |>.inner ℝ ((perp a b c).hasFDerivAt (x := ray a b))
      have heq : (fun x : V d => ⟪perp a b c x, perp a b c x⟫) = fun x => ‖perp a b c x‖ ^ 2 :=
        funext fun x => real_inner_self_eq_norm_sq _
      rw [heq, hep] at h
      have hzero : fderivInnerCLM ℝ ((0 : V d), (0 : V d)) ∘L (perp a b c).prod (perp a b c) = 0 := by
        apply ContinuousLinearMap.ext; intro w; simp
      rwa [hzero] at h
    have hAinv := (hasDerivAt_inv (show ⟪ray a b, ray a b⟫ ≠ 0 by rw [hee]; norm_num)).comp_hasFDerivAt (ray a b) hA
    have hA2inv := (hasDerivAt_inv (show ⟪ray a b, ray a b⟫ ^ 2 ≠ 0 by rw [hee]; norm_num)).comp_hasFDerivAt (ray a b) (hA.pow 2)
    have h1 := ((hB.pow 2).mul hAinv).const_mul (η / 2)
    have h2 := ((hB.pow 3).mul hA2inv).const_mul α
    have h3 := ((hB.mul hWsq).mul hA2inv).const_mul β
    have htot : HasFDerivAt (fun x : V d => (η / 2) * (⟪c, x⟫ ^ 2 / ⟪ray a b, x⟫) +
        α * (⟪c, x⟫ ^ 3 / ⟪ray a b, x⟫ ^ 2) + β * (⟪c, x⟫ * ‖perp a b c x‖ ^ 2 / ⟪ray a b, x⟫ ^ 2)) _ (ray a b) :=
      ((h1.add h2).add h3).congr_of_eventuallyEq (Eventually.of_forall fun x => by
        simp only [Function.comp_apply, Pi.add_apply, Pi.mul_apply, div_eq_mul_inv])
    rw [htot.fderiv]
    apply ContinuousLinearMap.ext; intro w
    simp [hec, hep]

private theorem local_fderiv_wall_zero {a b c t_v : V d} (hf : Frame a b c) (σ γ_c μ : ℝ) :
    let g : V d → ℝ := fun x =>
      σ * ⟪t_v, x - a⟫ ^ 2 + γ_c * ⟪t_v, x - a⟫ ^ 3 + μ * ⟪t_v, x - a⟫ * ‖perp a b c x‖ ^ 2
    g a = 0 ∧ fderiv ℝ g a = 0 := by
  dsimp only
  constructor
  · simp [hf.zero]
  · have hφ : HasFDerivAt (fun x : V d => ⟪t_v, x - a⟫) (innerSL ℝ t_v) a := by
      have h1 : HasFDerivAt (fun x : V d => innerSL ℝ t_v (x - a)) ((innerSL ℝ t_v).comp (ContinuousLinearMap.id ℝ (V d))) a :=
        (innerSL ℝ t_v).hasFDerivAt.comp a ((hasFDerivAt_id a).sub_const a)
      simpa using h1
    have hWsq : HasFDerivAt (fun x : V d => ‖perp a b c x‖ ^ 2) (0 : V d →L[ℝ] ℝ) a := by
      have h := (perp a b c).hasFDerivAt (x := a) |>.inner ℝ ((perp a b c).hasFDerivAt (x := a))
      have heq : (fun x : V d => ⟪perp a b c x, perp a b c x⟫) = fun x => ‖perp a b c x‖ ^ 2 :=
        funext fun x => real_inner_self_eq_norm_sq _
      rw [heq, hf.zero] at h
      have hzero : fderivInnerCLM ℝ ((0 : V d), (0 : V d)) ∘L (perp a b c).prod (perp a b c) = 0 := by
        apply ContinuousLinearMap.ext; intro w; simp
      rwa [hzero] at h
    have htot := (((hφ.pow 2).const_mul σ).add ((hφ.pow 3).const_mul γ_c)).add ((hφ.const_mul μ).mul hWsq)
    have hfd := htot.fderiv
    change fderiv ℝ (fun x : V d => σ * ⟪t_v, x - a⟫ ^ 2 + γ_c * ⟪t_v, x - a⟫ ^ 3 +
      μ * ⟪t_v, x - a⟫ * ‖perp a b c x‖ ^ 2) a = _ at hfd
    rw [hfd]
    apply ContinuousLinearMap.ext; intro w
    simp [hf.zero]

/-! ### Part 6: Modular builders for `F` and `Ω` and `proposition_1_highdim` -/

private theorem frame_unit_norm {a b c : V d} (hf : Frame a b c) :
    ‖a‖ = 1 ∧ ‖b‖ = 1 ∧ ‖c‖ = 1 := by
  have ha : ‖a‖ ^ 2 = 1 := by rw [← real_inner_self_eq_norm_sq]; exact hf.unit
  have hb : ‖b‖ ^ 2 = 1 := by rw [← real_inner_self_eq_norm_sq]; exact hf.next
  have hc : ‖c‖ ^ 2 = 1 := by rw [← real_inner_self_eq_norm_sq]; exact hf.last
  exact ⟨by nlinarith [norm_nonneg a], by nlinarith [norm_nonneg b], by nlinarith [norm_nonneg c]⟩

private theorem frame_edge_perp_dist {a b c : V d} (hf : Frame a b c) :
    let ee : Fin 3 → V d := ![ray a b, ray b c, ray c a]
    ∀ i j : Fin 3, i ≠ j → ‖ee j - ⟪ee i, ee j⟫ • ee i‖ = Real.sqrt 3 / 2 := by
  intro ee i j hij
  have he_norm (k : Fin 3) : ‖ee k‖ = 1 := by
    fin_cases k
    · exact hf.speed
    · exact hf.rot.speed
    · exact hf.rot.rot.speed
  have hba : ⟪b, a⟫ = -1 / 2 := (real_inner_comm a b).trans hf.ab
  have hcb : ⟪c, b⟫ = -1 / 2 := (real_inner_comm b c).trans hf.bc
  have hac : ⟪a, c⟫ = -1 / 2 := (real_inner_comm c a).trans hf.ca
  have hsq : (Real.sqrt 3)⁻¹ * (Real.sqrt 3)⁻¹ = 1 / 3 := by
    rw [← mul_inv, ← sq, Real.sq_sqrt (by norm_num)]; norm_num
  have hstep_ray {u v w : V d} (hf' : Frame u v w) : ⟪ray u v, ray v w⟫ = -1 / 2 := by
    have hvu : ⟪v, u⟫ = -1 / 2 := (real_inner_comm u v).trans hf'.ab
    have hwu : ⟪w, u⟫ = -1 / 2 := hf'.ca
    have huw : ⟪u, w⟫ = -1 / 2 := (real_inner_comm w u).trans hwu
    rw [ray, ray, real_inner_smul_left, real_inner_smul_right, inner_sub_left, inner_sub_right, inner_sub_right,
      hf'.bc, hf'.next, huw, hf'.ab]
    linear_combination (-3 / 2 : ℝ) * hsq
  have h01 : ⟪ray a b, ray b c⟫ = -1 / 2 := hstep_ray hf
  have h12 : ⟪ray b c, ray c a⟫ = -1 / 2 := hstep_ray hf.rot
  have h20 : ⟪ray c a, ray a b⟫ = -1 / 2 := hstep_ray hf.rot.rot
  have hinner : ⟪ee i, ee j⟫ = -1 / 2 := by
    fin_cases i <;> fin_cases j <;> try exact absurd rfl hij
    · exact h01
    · exact (real_inner_comm _ _).trans h20
    · exact (real_inner_comm _ _).trans h01
    · exact h12
    · exact h20
    · exact (real_inner_comm _ _).trans h12
  have hsq_n : ‖ee j - ⟪ee i, ee j⟫ • ee i‖ ^ 2 = 3 / 4 := by
    rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
      real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_comm (ee i) (ee j), real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
      he_norm i, he_norm j, hinner]; ring
  have hsq2 : (Real.sqrt 3 / 2) ^ 2 = 3 / 4 := by rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  nlinarith [norm_nonneg (ee j - ⟪ee i, ee j⟫ • ee i), Real.sqrt_nonneg 3]

set_option maxHeartbeats 600000 in
/-- Build the perturbed norm `F` and table `Ω` for a given `Frame a b c` and `(α, ε)`,
returning the exact local formulas for `F` near each `ee i` and `Defining Ω (Vv i) (Gv i)`. -/
private theorem hd_build_pair {a b c : V d} (hf : Frame a b c)
    {α ε : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hε : 0 < ε) :
    let Vv : Fin 3 → V d := ![a, b, c]
    let ee : Fin 3 → V d := ![ray a b, ray b c, ray c a]
    let uu : Fin 3 → V d := ![c, a, b]
    let tt : Fin 3 → V d := ![(Real.sqrt 3)⁻¹ • (b - c), (Real.sqrt 3)⁻¹ • (c - a), (Real.sqrt 3)⁻¹ • (a - b)]
    let P := perp a b c
    ∃ (t : ℝ) (F : Gauge d) (Ω : Set (V d)),
      0 < t ∧ SmoothNorm F ∧ HolderClose 2 α ε F ∧ Domain Ω ∧ Positive Ω ∧
      (∀ i : Fin 3, ∀ᶠ x in 𝓝 (ee i),
        F x = ‖x‖ + ((hd_r t i - 1) / 2) * (⟪uu i, x⟫ ^ 2 / ⟪ee i, x⟫) +
          hd_al t i * (⟪uu i, x⟫ ^ 3 / ⟪ee i, x⟫ ^ 2) +
          hd_bet t i * (⟪uu i, x⟫ * ‖P x‖ ^ 2 / ⟪ee i, x⟫ ^ 2)) ∧
      (∀ i : Fin 3, Defining Ω (Vv i) (fun x =>
        localLevel P (Vv i) x + hd_sig t i * ⟪tt i, x - Vv i⟫ ^ 2 +
          hd_gam t i * ⟪tt i, x - Vv i⟫ ^ 3 + hd_mu t i * ⟪tt i, x - Vv i⟫ * ‖P x‖ ^ 2)) := by
  intro Vv ee uu tt P
  obtain ⟨F₀, hF₀, hF₀_eq⟩ := round_exists d
  have hh₀ : StrongGauge (norm : V d → ℝ) := by
    rw [← hF₀_eq]
    exact ⟨fun r hr x => by rw [map_smul_eq_mul, Real.norm_of_nonneg hr],
      fun x hx => (hF₀.2.2 x hx).1, fun x hx => hF₀.pos hx, fun x hx => (hF₀.2.2 x hx).2⟩
  have he_norm (i : Fin 3) : ‖ee i‖ = 1 := by
    fin_cases i; exact hf.speed; exact hf.rot.speed; exact hf.rot.rot.speed
  have hVv_norm (i : Fin 3) : ‖Vv i‖ = 1 := by
    have hu := frame_unit_norm hf
    fin_cases i; exact hu.1; exact hu.2.1; exact hu.2.2
  have hVv_dist (i j : Fin 3) (hij : i ≠ j) : ‖Vv i - Vv j‖ = Real.sqrt 3 := by
    fin_cases i <;> fin_cases j <;> try exact absurd rfl hij
    · exact (norm_sub_rev a b).trans hf.edge
    · exact hf.rot.rot.edge
    · exact hf.edge
    · exact (norm_sub_rev b c).trans hf.rot.edge
    · exact (norm_sub_rev c a).trans hf.rot.rot.edge
    · exact hf.rot.edge
  have he_perp_dist := frame_edge_perp_dist hf
  let Pq : Fin 3 → V d → ℝ := fun i w => (1 / 2 : ℝ) * ⟪uu i, w⟫ ^ 2
  have hPq_sm (i : Fin 3) : ContDiff ℝ ∞ (Pq i) := contDiff_const.mul ((innerSL ℝ (uu i)).contDiff.pow 2)
  have hPq_hom (i : Fin 3) (r : ℝ) (w : V d) : Pq i (r • w) = r ^ 2 * Pq i w := by
    simp only [Pq, real_inner_smul_right]; ring
  let TabQ : Fin 3 → V d → ℝ := fun i w => ⟪tt i, w⟫ ^ 2
  have hTabQ_sm (i : Fin 3) : ContDiff ℝ ∞ (TabQ i) := (innerSL ℝ (tt i)).contDiff.pow 2
  have hTabQ_hom (i : Fin 3) (r : ℝ) (w : V d) : TabQ i (r • w) = r ^ 2 * TabQ i w := by
    simp only [TabQ, real_inner_smul_right]; ring
  have hCq_ex : ∀ i : Fin 3, ∀ r : Fin 4, ∃ C : ℝ, 0 < C ∧ ∀ x ∈ Metric.sphere (0 : V d) 1,
      ‖iteratedFDeriv ℝ r.val (capBumpEven (ee i) (Pq i) 2 (1 / 8)) x‖ ≤ C := by
    intro i r
    let K : Set (V d) := Metric.sphere (0 : V d) 1
    have hK : IsCompact K := isCompact_sphere (0 : V d) 1
    have hne : K.Nonempty := ⟨a, by simp [K, (frame_unit_norm hf).1]⟩
    have hcont : ContinuousOn (fun x => ‖iteratedFDeriv ℝ r.val (capBumpEven (ee i) (Pq i) 2 (1 / 8)) x‖) K :=
      fun x hx => ((capBumpEven_smooth (he_norm i) (hPq_sm i) 2 (by norm_num)
        (fun h0 => by simp [K, h0] at hx)).iteratedFDeriv_right (m := (1 : ℕ∞ω)) (by simp)).continuousAt.norm.continuousWithinAt
    obtain ⟨x₀, _, hx₀⟩ := hK.exists_isMaxOn hne hcont
    exact ⟨max 1 ‖iteratedFDeriv ℝ r.val (capBumpEven (ee i) (Pq i) 2 (1 / 8)) x₀‖, by positivity,
      fun x hx => (hx₀ hx).trans (le_max_right _ _)⟩
  choose Cq_fn hCq_pos hCq_bd using hCq_ex
  let Cq : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun p : Fin 3 × Fin 4 => Cq_fn p.1 p.2)
  have hCq0 : 0 < Cq := (hCq_pos 0 0).trans_le (Finset.le_sup' (fun p : Fin 3 × Fin 4 => Cq_fn p.1 p.2) (Finset.mem_univ (0, 0)))
  have hCtq_ex : ∀ i : Fin 3, ∃ C : ℝ, 0 < C ∧ ∀ x : V d,
      |tabBump (Vv i) (TabQ i) 2 (1 / 4) x| ≤ C ∧
      ∀ w : V d, |hessianDiag (tabBump (Vv i) (TabQ i) 2 (1 / 4)) x w| ≤ C * ‖w‖ ^ 2 := by
    intro i
    obtain ⟨C, hC0, hCb⟩ := tabBump_bounds (Vv i) (hTabQ_sm i) 2 le_rfl
    refine ⟨C, hC0, fun x => ?_⟩
    have h := hCb (1 / 4) (by norm_num) x
    exact ⟨h.1.trans (by nlinarith), by simpa using h.2⟩
  choose Ctq_fn hCtq_pos hCtq_bd using hCtq_ex
  let Ctq : ℝ := Finset.univ.sup' Finset.univ_nonempty Ctq_fn
  have hCtq0 : 0 < Ctq := (hCtq_pos 0).trans_le (Finset.le_sup' Ctq_fn (Finset.mem_univ 0))
  obtain ⟨η_sg0, hη_sg0, hsg0⟩ := strongGauge_add_of_c2_small hh₀
  let t_bound : ℝ := min (min (1 / 8) (min (η_sg0 / (12 * Cq)) (ε / (256 * Cq)))) (1 / (256 * Ctq))
  have ht_pos : 0 < t_bound := lt_min (lt_min (by norm_num) (lt_min (by positivity) (by positivity))) (by positivity)
  let t : ℝ := t_bound / 2
  have ht0 : 0 < t := by positivity
  have ht_lt : t < t_bound := half_lt_self ht_pos
  have ht_small : t < 1 / 8 := ht_lt.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hη_bound (i : Fin 3) : |hd_r t i - 1| ≤ 2 * t := by
    have h1t : (0 : ℝ) < 1 + t := by linarith
    have h12t : (0 : ℝ) < 1 + 2 * t := by linarith
    fin_cases i <;> dsimp only [hd_r]
    · rw [show 1 / (1 + 2 * t) - 1 = -(2 * t) / (1 + 2 * t) by field_simp [h12t.ne']; ring,
        abs_div, abs_neg, abs_of_pos (by linarith : 0 < 2 * t), abs_of_pos h12t, div_le_iff₀ h12t]; nlinarith
    · simp; linarith
    · rw [show 1 / (1 + t) - 1 = -t / (1 + t) by field_simp [h1t.ne']; ring,
        abs_div, abs_neg, abs_of_pos ht0, abs_of_pos h1t, div_le_iff₀ h1t]; nlinarith
  have hsig_bound (i : Fin 3) : |hd_sig t i| ≤ 8 * t := by
    have h1t : (0 : ℝ) < 1 + t := by linarith
    have h12t : (0 : ℝ) < 1 + 2 * t := by linarith
    fin_cases i <;> dsimp only [hd_sig, hd_r]
    · rw [show 1 / (1 + 2 * t) + 1 / (1 + t) - 1 - 1 / (1 + 2 * t) * (1 / (1 + t)) / 1 =
        -(2 * t ^ 2) / ((1 + 2 * t) * (1 + t)) by field_simp [h1t.ne', h12t.ne']; ring,
        abs_div, abs_neg, abs_of_pos (by positivity : 0 < 2 * t ^ 2), abs_of_pos (mul_pos h12t h1t),
        div_le_iff₀ (mul_pos h12t h1t)]; nlinarith
    · rw [show 1 + 1 / (1 + 2 * t) - 1 - 1 * (1 / (1 + 2 * t)) / (1 / (1 + t)) =
        -t / (1 + 2 * t) by field_simp [h1t.ne', h12t.ne']; ring, abs_div, abs_neg, abs_of_pos ht0,
        abs_of_pos h12t, div_le_iff₀ h12t]; nlinarith
    · rw [show 1 / (1 + t) + 1 - 1 - 1 / (1 + t) * 1 / (1 / (1 + 2 * t)) = -(2 * t) / (1 + t) by
        field_simp [h1t.ne', h12t.ne']; ring, abs_div, abs_neg, abs_of_pos (by linarith : 0 < 2 * t),
        abs_of_pos h1t, div_le_iff₀ h1t]; nlinarith
  -- Step 1: Quadratic norm `F₁ = ‖·‖ + g_q`!
  let g_q : V d → ℝ := fun x => ∑ i : Fin 3, (hd_r t i - 1) * capBumpEven (ee i) (Pq i) 2 (1 / 8) x
  have hgq_hom : Homogeneous g_q := fun r x => by
    dsimp only [g_q]; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [capBumpEven_hom (ee i) (Pq i) 2 (1 / 8) r x]; ring
  have hgq_sm (x : V d) (hx : x ≠ 0) : ContDiffAt ℝ ∞ g_q x :=
    ContDiffAt.sum fun i _ => contDiffAt_const.mul (capBumpEven_smooth (he_norm i) (hPq_sm i) 2 (by norm_num) hx)
  have hgq_bd (x : V d) (hx : x ∈ Metric.sphere (0 : V d) 1) (k : ℕ) (hk : k ≤ 3) :
      ‖iteratedFDeriv ℝ k g_q x‖ ≤ 6 * t * Cq := by
    have hx_ne : x ≠ 0 := by intro h0; simp [h0] at hx
    have hsum : iteratedFDeriv ℝ k g_q x =
        ∑ i : Fin 3, (hd_r t i - 1) • iteratedFDeriv ℝ k (capBumpEven (ee i) (Pq i) 2 (1 / 8)) x := by
      have h1 : iteratedFDeriv ℝ k g_q x =
          ∑ i : Fin 3, iteratedFDeriv ℝ k (fun z => (hd_r t i - 1) * capBumpEven (ee i) (Pq i) 2 (1 / 8) z) x := by
        have hsm_i (i : Fin 3) : ContDiffAt ℝ k (fun z => (hd_r t i - 1) * capBumpEven (ee i) (Pq i) 2 (1 / 8) z) x :=
          (contDiffAt_const.mul (capBumpEven_smooth (he_norm i) (hPq_sm i) 2 (by norm_num) hx_ne)).of_le (by simp)
        have hfun : g_q = fun z => ((hd_r t 0 - 1) * capBumpEven (ee 0) (Pq 0) 2 (1 / 8) z +
            (hd_r t 1 - 1) * capBumpEven (ee 1) (Pq 1) 2 (1 / 8) z) +
            (hd_r t 2 - 1) * capBumpEven (ee 2) (Pq 2) 2 (1 / 8) z := by
          funext z; dsimp only [g_q]; rw [Fin.sum_univ_three]
        rw [hfun, Fin.sum_univ_three]
        have h12 := iteratedFDeriv_add_apply (f := fun z => (hd_r t 0 - 1) * capBumpEven (ee 0) (Pq 0) 2 (1 / 8) z +
            (hd_r t 1 - 1) * capBumpEven (ee 1) (Pq 1) 2 (1 / 8) z)
          (g := fun z => (hd_r t 2 - 1) * capBumpEven (ee 2) (Pq 2) 2 (1 / 8) z) ((hsm_i 0).add (hsm_i 1)) (hsm_i 2)
        have h01 := iteratedFDeriv_add_apply (f := fun z => (hd_r t 0 - 1) * capBumpEven (ee 0) (Pq 0) 2 (1 / 8) z)
          (g := fun z => (hd_r t 1 - 1) * capBumpEven (ee 1) (Pq 1) 2 (1 / 8) z) (hsm_i 0) (hsm_i 1)
        exact h12.trans (congrArg (· + _) h01)
      rw [h1]
      refine Finset.sum_congr rfl fun i _ => ?_
      exact iteratedFDeriv_const_smul_apply (a := hd_r t i - 1)
        ((capBumpEven_smooth (he_norm i) (hPq_sm i) 2 (by norm_num) hx_ne).of_le (by simp))
    rw [hsum]
    calc ‖∑ i : Fin 3, (hd_r t i - 1) • iteratedFDeriv ℝ k (capBumpEven (ee i) (Pq i) 2 (1 / 8)) x‖
        ≤ ∑ i : Fin 3, ‖(hd_r t i - 1) • iteratedFDeriv ℝ k (capBumpEven (ee i) (Pq i) 2 (1 / 8)) x‖ := norm_sum_le _ _
      _ ≤ ∑ _i : Fin 3, (2 * t) * Cq := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [norm_smul, Real.norm_eq_abs]
          have hcb := (hCq_bd i ⟨k, by omega⟩ x hx).trans
            (Finset.le_sup' (fun p : Fin 3 × Fin 4 => Cq_fn p.1 p.2) (Finset.mem_univ (i, ⟨k, by omega⟩)))
          exact mul_le_mul (hη_bound i) hcb (norm_nonneg _) (by positivity)
      _ = 6 * t * Cq := by simp; ring
  have h6t_sg0 : 6 * t * Cq < η_sg0 := by
    have h1 : t < η_sg0 / (12 * Cq) := ht_lt.trans_le (((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_left _ _))
    have h2 := (lt_div_iff₀ (by positivity : (0 : ℝ) < 12 * Cq)).mp h1
    linarith
  have h6t_eps : 6 * t * Cq < ε / 32 := by
    have h1 : t < ε / (256 * Cq) := ht_lt.trans_le (((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_right _ _))
    have h2 := (lt_div_iff₀ (by positivity : (0 : ℝ) < 256 * Cq)).mp h1
    linarith
  have hh₁ : StrongGauge (fun x => ‖x‖ + g_q x) :=
    hsg0 g_q hgq_hom.posHom hgq_sm (fun x hx j hj => (hgq_bd x hx j (by omega)).trans_lt h6t_sg0)
  have hh₁_hom : Homogeneous (fun x => ‖x‖ + g_q x) := fun c x => by
    simp only [norm_smul, hgq_hom c x]; ring
  obtain ⟨F₁, hF₁, hF₁_eq⟩ := hh₁.norm hh₁_hom
  have hF₁_holder : HolderClose 2 α (ε / 2) F₁ := by
    apply holderClose_of_close_succ hF₁ hα0 hα1 (by positivity : (0 : ℝ) ≤ 7 * t * Cq)
    · intro x hx j hj
      have hx_ne : x ≠ 0 := by intro h0; simp [h0] at hx
      rw [hF₁_eq, dist_eq_norm]
      have hadd : iteratedFDeriv ℝ j (fun y => ‖y‖ + g_q y) x =
          iteratedFDeriv ℝ j (fun y : V d => ‖y‖) x + iteratedFDeriv ℝ j g_q x :=
        iteratedFDeriv_add_apply ((contDiffAt_norm ℝ hx_ne).of_le (WithTop.coe_le_coe.mpr le_top))
          ((hgq_sm x hx_ne).of_le (by simp))
      rw [hadd, add_sub_cancel_left]
      exact (hgq_bd x hx j hj).trans_lt (by nlinarith)
    · have : (2 : ℝ) ^ (2 + 1) * (7 * t * Cq) = 56 * t * Cq := by ring
      rw [this]; linarith only [h6t_eps, hε, ht0, hCq0]
  -- Step 2: Cubic norm perturbation `g_c` at tiny scale `δ_c`!
  let Pc : Fin 3 → V d → ℝ := fun i w => hd_al t i * ⟪uu i, w⟫ ^ 3 + hd_bet t i * ⟪uu i, w⟫ * ‖P w‖ ^ 2
  have hPc_sm (i : Fin 3) : ContDiff ℝ ∞ (Pc i) :=
    (contDiff_const.mul ((innerSL ℝ (uu i)).contDiff.pow 3)).add
      ((contDiff_const.mul (innerSL ℝ (uu i)).contDiff).mul (P.contDiff.norm_sq ℝ))
  have hPc_hom (i : Fin 3) (r : ℝ) (w : V d) : Pc i (r • w) = r ^ 3 * Pc i w := by
    simp only [Pc, real_inner_smul_right, map_smul, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]; ring
  obtain ⟨η_sg1, hη_sg1, hsg1⟩ := strongGauge_add_of_c2_small hh₁
  let eps_c : ℝ := min (η_sg1 / 6) (ε / 12)
  have heps_c : 0 < eps_c := lt_min (by positivity) (by positivity)
  have hδc_ex : ∀ i : Fin 3, ∃ δ₀ : ℝ, 0 < δ₀ ∧ δ₀ ≤ 1 / 4 ∧ ∀ δ, 0 < δ → δ < δ₀ →
      (∀ x ∈ Metric.sphere (0 : V d) 1, ∀ r ≤ 2, ‖iteratedFDeriv ℝ r (capBumpEven (ee i) (Pc i) 3 δ) x‖ < eps_c) ∧
      (∀ x ∈ Metric.sphere (0 : V d) 1, ∀ y ∈ Metric.sphere (0 : V d) 1, x ≠ y →
        ‖iteratedFDeriv ℝ 2 (capBumpEven (ee i) (Pc i) 3 δ) x -
          iteratedFDeriv ℝ 2 (capBumpEven (ee i) (Pc i) 3 δ) y‖ / dist x y ^ α < eps_c) :=
    fun i => capBumpEven_holder_small (he_norm i) (hPc_sm i) le_rfl hα0 hα1 heps_c
  choose δc_fn hδc_pos hδc_le hδc_bd using hδc_ex
  let δc : ℝ := min (1 / 8) (min (δc_fn 0) (min (δc_fn 1) (δc_fn 2))) / 2
  have hδc0 : 0 < δc := by
    have : 0 < min (1 / 8) (min (δc_fn 0) (min (δc_fn 1) (δc_fn 2))) :=
      lt_min (by norm_num) (lt_min (hδc_pos 0) (lt_min (hδc_pos 1) (hδc_pos 2)))
    positivity
  have hδc_lt (i : Fin 3) : δc < δc_fn i := by
    have hle : min (1 / 8) (min (δc_fn 0) (min (δc_fn 1) (δc_fn 2))) ≤ δc_fn i := by
      fin_cases i
      · exact (min_le_right _ _).trans (min_le_left _ _)
      · exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
      · exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    have hhalf : min (1 / 8) (min (δc_fn 0) (min (δc_fn 1) (δc_fn 2))) / 2 < min (1 / 8) (min (δc_fn 0) (min (δc_fn 1) (δc_fn 2))) :=
      half_lt_self (lt_min (by norm_num) (lt_min (hδc_pos 0) (lt_min (hδc_pos 1) (hδc_pos 2))))
    exact hhalf.trans_le hle
  have hδc_18 : δc < 1 / 8 := by
    have hle : min (1 / 8) (min (δc_fn 0) (min (δc_fn 1) (δc_fn 2))) ≤ 1 / 8 := min_le_left _ _
    have hhalf : min (1 / 8) (min (δc_fn 0) (min (δc_fn 1) (δc_fn 2))) / 2 < min (1 / 8) (min (δc_fn 0) (min (δc_fn 1) (δc_fn 2))) :=
      half_lt_self (lt_min (by norm_num) (lt_min (hδc_pos 0) (lt_min (hδc_pos 1) (hδc_pos 2))))
    exact hhalf.trans_le hle
  let g_c : V d → ℝ := fun x => ∑ i : Fin 3, capBumpEven (ee i) (Pc i) 3 δc x
  have hgc_hom : Homogeneous g_c := fun r x => by
    dsimp only [g_c]; rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => capBumpEven_hom (ee i) (Pc i) 3 δc r x
  have hgc_sm (x : V d) (hx : x ≠ 0) : ContDiffAt ℝ ∞ g_c x :=
    ContDiffAt.sum fun i _ => capBumpEven_smooth (he_norm i) (hPc_sm i) 3 hδc0.ne' hx
  have hgc_deriv_sum (k : ℕ) (x : V d) (hx : x ≠ 0) :
      iteratedFDeriv ℝ k g_c x = ∑ i : Fin 3, iteratedFDeriv ℝ k (capBumpEven (ee i) (Pc i) 3 δc) x := by
    have hsm_i (i : Fin 3) : ContDiffAt ℝ k (capBumpEven (ee i) (Pc i) 3 δc) x :=
      (capBumpEven_smooth (he_norm i) (hPc_sm i) 3 hδc0.ne' hx).of_le (by simp)
    have hfun : g_c = fun z => (capBumpEven (ee 0) (Pc 0) 3 δc z + capBumpEven (ee 1) (Pc 1) 3 δc z) +
        capBumpEven (ee 2) (Pc 2) 3 δc z := by funext z; dsimp only [g_c]; rw [Fin.sum_univ_three]
    rw [hfun, Fin.sum_univ_three]
    have h12 := iteratedFDeriv_add_apply (f := fun z => capBumpEven (ee 0) (Pc 0) 3 δc z + capBumpEven (ee 1) (Pc 1) 3 δc z)
      (g := capBumpEven (ee 2) (Pc 2) 3 δc) ((hsm_i 0).add (hsm_i 1)) (hsm_i 2)
    have h01 := iteratedFDeriv_add_apply (f := capBumpEven (ee 0) (Pc 0) 3 δc)
      (g := capBumpEven (ee 1) (Pc 1) 3 δc) (hsm_i 0) (hsm_i 1)
    exact h12.trans (congrArg (· + _) h01)
  have hgc_c2 (x : V d) (hx : x ∈ Metric.sphere (0 : V d) 1) (r : ℕ) (hr : r ≤ 2) :
      ‖iteratedFDeriv ℝ r g_c x‖ < 3 * eps_c := by
    have hx_ne : x ≠ 0 := by intro h0; simp [h0] at hx
    rw [hgc_deriv_sum r x hx_ne]
    calc ‖∑ i : Fin 3, iteratedFDeriv ℝ r (capBumpEven (ee i) (Pc i) 3 δc) x‖
        ≤ ∑ i : Fin 3, ‖iteratedFDeriv ℝ r (capBumpEven (ee i) (Pc i) 3 δc) x‖ := norm_sum_le _ _
      _ < ∑ _i : Fin 3, eps_c := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
          (fun i _ => (hδc_bd i δc hδc0 (hδc_lt i)).1 x hx r hr)
      _ = 3 * eps_c := by simp
  have hhF : StrongGauge (fun x => (‖x‖ + g_q x) + g_c x) :=
    hsg1 g_c hgc_hom.posHom hgc_sm (fun x hx j hj =>
      (hgc_c2 x hx j hj).trans_le (by linarith [min_le_left (η_sg1 / 6) (ε / 12)]))
  have hhF_hom : Homogeneous (fun x => (‖x‖ + g_q x) + g_c x) := fun r x => by
    simp only [hh₁_hom r x, hgc_hom r x]; ring
  obtain ⟨F, hF, hF_eq⟩ := hhF.norm hhF_hom
  have hF_holder : HolderClose 2 α ε F := by
    have hF_add (z : V d) : F z = F₁ z + g_c z := by rw [hF_eq, hF₁_eq]
    have hne (u : V d) (hu : u ∈ Metric.sphere (0 : V d) 1) : u ≠ 0 := by intro h0; simp [h0] at hu
    have hadd_d (k : ℕ) (z : V d) (hz : z ≠ 0) :
        iteratedFDeriv ℝ k (F : V d → ℝ) z = iteratedFDeriv ℝ k (F₁ : V d → ℝ) z + iteratedFDeriv ℝ k g_c z := by
      have hfun : (F : V d → ℝ) = fun w => F₁ w + g_c w := funext hF_add
      rw [hfun]
      exact iteratedFDeriv_add_apply ((hF₁.2.2 z hz).1.of_le (by simp)) ((hgc_sm z hz).of_le (by simp))
    have h3e : 3 * eps_c < ε / 2 := by linarith [min_le_right (η_sg1 / 6) (ε / 12)]
    constructor
    · intro x hx j hj
      rw [hadd_d j x (hne x hx), dist_eq_norm]
      have hre : iteratedFDeriv ℝ j (F₁ : V d → ℝ) x + iteratedFDeriv ℝ j g_c x -
          iteratedFDeriv ℝ j (fun y : V d => ‖y‖) x =
          (iteratedFDeriv ℝ j (F₁ : V d → ℝ) x - iteratedFDeriv ℝ j (fun y : V d => ‖y‖) x) +
          iteratedFDeriv ℝ j g_c x := by abel
      rw [hre]
      calc ‖(iteratedFDeriv ℝ j (F₁ : V d → ℝ) x - iteratedFDeriv ℝ j (fun y : V d => ‖y‖) x) +
              iteratedFDeriv ℝ j g_c x‖
          ≤ ‖iteratedFDeriv ℝ j (F₁ : V d → ℝ) x - iteratedFDeriv ℝ j (fun y : V d => ‖y‖) x‖ +
              ‖iteratedFDeriv ℝ j g_c x‖ := norm_add_le _ _
        _ < ε / 2 + 3 * eps_c := add_lt_add (by simpa [dist_eq_norm] using hF₁_holder.1 x hx j hj) (hgc_c2 x hx j hj)
        _ < ε := by linarith
    · intro x hx y hy hxy
      rw [hadd_d 2 x (hne x hx), hadd_d 2 y (hne y hy)]
      have hre : (iteratedFDeriv ℝ 2 (F₁ : V d → ℝ) x + iteratedFDeriv ℝ 2 g_c x -
            iteratedFDeriv ℝ 2 (fun z : V d => ‖z‖) x) -
          (iteratedFDeriv ℝ 2 (F₁ : V d → ℝ) y + iteratedFDeriv ℝ 2 g_c y -
            iteratedFDeriv ℝ 2 (fun z : V d => ‖z‖) y) =
          ((iteratedFDeriv ℝ 2 (F₁ : V d → ℝ) x - iteratedFDeriv ℝ 2 (fun z : V d => ‖z‖) x) -
            (iteratedFDeriv ℝ 2 (F₁ : V d → ℝ) y - iteratedFDeriv ℝ 2 (fun z : V d => ‖z‖) y)) +
          (iteratedFDeriv ℝ 2 g_c x - iteratedFDeriv ℝ 2 g_c y) := by abel
      rw [hre]
      have hpos : 0 < dist x y ^ α := Real.rpow_pos_of_pos (dist_pos.mpr hxy) α
      have htri := norm_add_le
        ((iteratedFDeriv ℝ 2 (F₁ : V d → ℝ) x - iteratedFDeriv ℝ 2 (fun z : V d => ‖z‖) x) -
          (iteratedFDeriv ℝ 2 (F₁ : V d → ℝ) y - iteratedFDeriv ℝ 2 (fun z : V d => ‖z‖) y))
        (iteratedFDeriv ℝ 2 g_c x - iteratedFDeriv ℝ 2 g_c y)
      have hgc_hol : ‖iteratedFDeriv ℝ 2 g_c x - iteratedFDeriv ℝ 2 g_c y‖ / dist x y ^ α < 3 * eps_c := by
        rw [hgc_deriv_sum 2 x (hne x hx), hgc_deriv_sum 2 y (hne y hy), ← Finset.sum_sub_distrib]
        calc ‖∑ i : Fin 3, (iteratedFDeriv ℝ 2 (capBumpEven (ee i) (Pc i) 3 δc) x -
                iteratedFDeriv ℝ 2 (capBumpEven (ee i) (Pc i) 3 δc) y)‖ / dist x y ^ α
            ≤ (∑ i : Fin 3, ‖iteratedFDeriv ℝ 2 (capBumpEven (ee i) (Pc i) 3 δc) x -
                iteratedFDeriv ℝ 2 (capBumpEven (ee i) (Pc i) 3 δc) y‖) / dist x y ^ α :=
              div_le_div_of_nonneg_right (norm_sum_le _ _) hpos.le
          _ = ∑ i : Fin 3, ‖iteratedFDeriv ℝ 2 (capBumpEven (ee i) (Pc i) 3 δc) x -
                iteratedFDeriv ℝ 2 (capBumpEven (ee i) (Pc i) 3 δc) y‖ / dist x y ^ α := Finset.sum_div _ _ _
          _ < ∑ _i : Fin 3, eps_c := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
              (fun i _ => (hδc_bd i δc hδc0 (hδc_lt i)).2 x hx y hy hxy)
          _ = 3 * eps_c := by simp
      have hdiv : ‖((iteratedFDeriv ℝ 2 (F₁ : V d → ℝ) x - iteratedFDeriv ℝ 2 (fun z : V d => ‖z‖) x) -
            (iteratedFDeriv ℝ 2 (F₁ : V d → ℝ) y - iteratedFDeriv ℝ 2 (fun z : V d => ‖z‖) y)) +
          (iteratedFDeriv ℝ 2 g_c x - iteratedFDeriv ℝ 2 g_c y)‖ / dist x y ^ α ≤
          ‖(iteratedFDeriv ℝ 2 (F₁ : V d → ℝ) x - iteratedFDeriv ℝ 2 (fun z : V d => ‖z‖) x) -
            (iteratedFDeriv ℝ 2 (F₁ : V d → ℝ) y - iteratedFDeriv ℝ 2 (fun z : V d => ‖z‖) y)‖ / dist x y ^ α +
          ‖iteratedFDeriv ℝ 2 g_c x - iteratedFDeriv ℝ 2 g_c y‖ / dist x y ^ α := by
        rw [← add_div]; exact div_le_div_of_nonneg_right htri hpos.le
      exact hdiv.trans_lt (by linarith [hF₁_holder.2 x hx y hy hxy])
  -- Step 3: Perturbed positively curved table `Ω`!
  let TabC : Fin 3 → V d → ℝ := fun i w => hd_gam t i * ⟪tt i, w⟫ ^ 3 + hd_mu t i * ⟪tt i, w⟫ * ‖P w‖ ^ 2
  have hTabC_sm (i : Fin 3) : ContDiff ℝ ∞ (TabC i) :=
    (contDiff_const.mul ((innerSL ℝ (tt i)).contDiff.pow 3)).add
      ((contDiff_const.mul (innerSL ℝ (tt i)).contDiff).mul (P.contDiff.norm_sq ℝ))
  have hTabC_hom (i : Fin 3) (r : ℝ) (w : V d) : TabC i (r • w) = r ^ 3 * TabC i w := by
    simp only [TabC, real_inner_smul_right, map_smul, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]; ring
  have hCtc_ex : ∀ i : Fin 3, ∃ C : ℝ, 0 < C ∧ ∀ δ, 0 < δ → ∀ x : V d,
      |tabBump (Vv i) (TabC i) 3 δ x| ≤ C * δ ^ 3 ∧
      ∀ w : V d, |hessianDiag (tabBump (Vv i) (TabC i) 3 δ) x w| ≤ C * δ * ‖w‖ ^ 2 := by
    intro i
    obtain ⟨C, hC0, hCb⟩ := tabBump_bounds (Vv i) (hTabC_sm i) 3 (by norm_num)
    exact ⟨C, hC0, fun δ hδ x => by simpa using hCb δ hδ x⟩
  choose Ctc_fn hCtc_pos hCtc_bd using hCtc_ex
  let Ctc : ℝ := Finset.univ.sup' Finset.univ_nonempty Ctc_fn
  have hCtc0 : 0 < Ctc := (hCtc_pos 0).trans_le (Finset.le_sup' Ctc_fn (Finset.mem_univ 0))
  let δt : ℝ := min (1 / 4) (1 / (24 * Ctc))
  have hδt0 : 0 < δt := lt_min (by norm_num) (by positivity)
  have hδt14 : δt ≤ 1 / 4 := min_le_left _ _
  have hδt_bd : 3 * Ctc * δt ≤ 1 / 8 := by
    have h1 : δt ≤ 1 / (24 * Ctc) := min_le_right _ _
    have h2 := (le_div_iff₀ (by positivity : (0 : ℝ) < 24 * Ctc)).mp h1
    linarith
  let ψ_tab : V d → ℝ := fun x =>
    ∑ i : Fin 3, (hd_sig t i * tabBump (Vv i) (TabQ i) 2 (1 / 4) x + tabBump (Vv i) (TabC i) 3 δt x)
  have hψ_sm : ContDiff ℝ ∞ ψ_tab :=
    ContDiff.sum fun i _ =>
      (contDiff_const.mul (tabBump_smooth (Vv i) (hTabQ_sm i) 2 (1 / 4))).add
        (tabBump_smooth (Vv i) (hTabC_sm i) 3 δt)
  have hsig_ctq : 24 * t * Ctq ≤ 1 / 8 := by
    have h1 : t < 1 / (256 * Ctq) := ht_lt.trans_le (min_le_right _ _)
    have h2 := (lt_div_iff₀ (by positivity : (0 : ℝ) < 256 * Ctq)).mp h1
    linarith
  have hψ_abs (x : V d) : |ψ_tab x| ≤ 1 / 4 := by
    calc |ψ_tab x| ≤ ∑ i : Fin 3, |hd_sig t i * tabBump (Vv i) (TabQ i) 2 (1 / 4) x +
            tabBump (Vv i) (TabC i) 3 δt x| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin 3, (8 * t * Ctq + Ctc * δt) := by
          refine Finset.sum_le_sum fun i _ => ?_
          have hq := (hCtq_bd i x).1.trans (Finset.le_sup' Ctq_fn (Finset.mem_univ i))
          have hc := (hCtc_bd i δt hδt0 x).1
          have hc_le : Ctc_fn i * δt ^ 3 ≤ Ctc * δt := by
            have hpow : δt ^ 3 ≤ δt := by nlinarith [hδt0, hδt14, sq_nonneg δt]
            exact mul_le_mul (Finset.le_sup' Ctc_fn (Finset.mem_univ i)) hpow (by positivity) hCtc0.le
          calc |hd_sig t i * tabBump (Vv i) (TabQ i) 2 (1 / 4) x + tabBump (Vv i) (TabC i) 3 δt x|
              ≤ |hd_sig t i| * |tabBump (Vv i) (TabQ i) 2 (1 / 4) x| + |tabBump (Vv i) (TabC i) 3 δt x| := by
                rw [← abs_mul]; exact abs_add_le _ _
            _ ≤ (8 * t) * Ctq + Ctc * δt :=
                add_le_add (mul_le_mul (hsig_bound i) hq (abs_nonneg _) (by positivity)) (hc.trans hc_le)
      _ = 24 * t * Ctq + 3 * Ctc * δt := by simp; ring
      _ ≤ 1 / 4 := by linarith
  have hψ_hess (x w : V d) : |hessianDiag ψ_tab x w| ≤ (1 / 2) * ‖w‖ ^ 2 := by
    have hsum : hessianDiag ψ_tab x w =
        ∑ i : Fin 3, (hd_sig t i * hessianDiag (tabBump (Vv i) (TabQ i) 2 (1 / 4)) x w +
          hessianDiag (tabBump (Vv i) (TabC i) 3 δt) x w) := by
      have hsm_q (i : Fin 3) : ContDiff ℝ ∞ (tabBump (Vv i) (TabQ i) 2 (1 / 4)) :=
        tabBump_smooth (Vv i) (hTabQ_sm i) 2 (1 / 4)
      have hsm_c (i : Fin 3) : ContDiff ℝ ∞ (tabBump (Vv i) (TabC i) 3 δt) :=
        tabBump_smooth (Vv i) (hTabC_sm i) 3 δt
      have hsm_t (i : Fin 3) : ContDiff ℝ ∞ (fun y => hd_sig t i * tabBump (Vv i) (TabQ i) 2 (1 / 4) y +
          tabBump (Vv i) (TabC i) 3 δt y) := (contDiff_const.mul (hsm_q i)).add (hsm_c i)
      have hfun : ψ_tab = fun y =>
          ((hd_sig t 0 * tabBump (Vv 0) (TabQ 0) 2 (1 / 4) y + tabBump (Vv 0) (TabC 0) 3 δt y) +
           (hd_sig t 1 * tabBump (Vv 1) (TabQ 1) 2 (1 / 4) y + tabBump (Vv 1) (TabC 1) 3 δt y)) +
           (hd_sig t 2 * tabBump (Vv 2) (TabQ 2) 2 (1 / 4) y + tabBump (Vv 2) (TabC 2) 3 δt y) := by
        funext y; dsimp only [ψ_tab]; rw [Fin.sum_univ_three]
      rw [hfun, Fin.sum_univ_three, hessianDiag_add_fn ((hsm_t 0).add (hsm_t 1)) (hsm_t 2),
        hessianDiag_add_fn (hsm_t 0) (hsm_t 1)]
      simp only [hessianDiag_add_fn (contDiff_const.mul (hsm_q _)) (hsm_c _),
        hessianDiag_const_mul_fn _ (hsm_q _)]
    rw [hsum]
    calc |∑ i : Fin 3, (hd_sig t i * hessianDiag (tabBump (Vv i) (TabQ i) 2 (1 / 4)) x w +
            hessianDiag (tabBump (Vv i) (TabC i) 3 δt) x w)|
        ≤ ∑ i : Fin 3, |hd_sig t i * hessianDiag (tabBump (Vv i) (TabQ i) 2 (1 / 4)) x w +
            hessianDiag (tabBump (Vv i) (TabC i) 3 δt) x w| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin 3, (8 * t * Ctq + Ctc * δt) * ‖w‖ ^ 2 := by
          refine Finset.sum_le_sum fun i _ => ?_
          have hq := (hCtq_bd i x).2 w
          have hq' : |hessianDiag (tabBump (Vv i) (TabQ i) 2 (1 / 4)) x w| ≤ Ctq * ‖w‖ ^ 2 :=
            hq.trans (mul_le_mul_of_nonneg_right (Finset.le_sup' Ctq_fn (Finset.mem_univ i)) (sq_nonneg _))
          have hc := (hCtc_bd i δt hδt0 x).2 w
          have hc' : |hessianDiag (tabBump (Vv i) (TabC i) 3 δt) x w| ≤ Ctc * δt * ‖w‖ ^ 2 :=
            hc.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
              (Finset.le_sup' Ctc_fn (Finset.mem_univ i)) hδt0.le) (sq_nonneg _))
          calc |hd_sig t i * hessianDiag (tabBump (Vv i) (TabQ i) 2 (1 / 4)) x w +
                hessianDiag (tabBump (Vv i) (TabC i) 3 δt) x w|
              ≤ |hd_sig t i| * |hessianDiag (tabBump (Vv i) (TabQ i) 2 (1 / 4)) x w| +
                |hessianDiag (tabBump (Vv i) (TabC i) 3 δt) x w| := by
                rw [← abs_mul]; exact abs_add_le _ _
            _ ≤ (8 * t) * (Ctq * ‖w‖ ^ 2) + Ctc * δt * ‖w‖ ^ 2 :=
                add_le_add (mul_le_mul (hsig_bound i) hq' (abs_nonneg _) (by positivity)) hc'
            _ = (8 * t * Ctq + Ctc * δt) * ‖w‖ ^ 2 := by ring
      _ = (24 * t * Ctq + 3 * Ctc * δt) * ‖w‖ ^ 2 := by simp; ring
      _ ≤ (1 / 2) * ‖w‖ ^ 2 := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  let f_extra : V d → ℝ := fun x => (‖x‖ ^ 2 + 2 * ψ_tab x) + 2 * penalty a b c x
  let Ω : Set (V d) := {x : V d | ‖x‖ ^ 2 + f_extra x < 2 * (1 + Smoothing.ramp 6)}
  have hpen_sm : ContDiff ℝ ∞ (penalty a b c) := by
    have hcap (v : V d) : ContDiff ℝ ∞ (cap v) :=
      Smoothing.ramp_smooth.comp (contDiff_const.mul (innerSL ℝ v).contDiff)
    exact (contDiff_const.mul (P.contDiff.norm_sq ℝ)).add (((hcap a).add (hcap b)).add (hcap c))
  have hpen_cv : ConvexOn ℝ univ (penalty a b c) := by
    have cv (v : V d) : ConvexOn ℝ univ (cap v) := by
      apply ramp_comp (g := fun x => 6 * ⟪v, x⟫)
      refine ⟨convex_univ, fun x _ y _ r s _ _ _ => le_of_eq ?_⟩
      dsimp only
      rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, smul_eq_mul, smul_eq_mul]; ring
    refine ConvexOn.add ?_ (((cv a).add (cv b)).add (cv c))
    refine ⟨convex_univ, fun x _ y _ r s hr hs he => ?_⟩
    dsimp only
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    have h := (convexOn_univ_norm.pow (fun _ _ => norm_nonneg _) 2).2
      (mem_univ (P x)) (mem_univ (P y)) hr hs he
    simp only [smul_eq_mul, Pi.pow_apply] at h; linarith
  have hpen_nn (x : V d) : 0 ≤ penalty a b c x := by
    unfold penalty cap
    exact add_nonneg (by positivity) (add_nonneg (add_nonneg (Smoothing.ramp_nonneg _)
      (Smoothing.ramp_nonneg _)) (Smoothing.ramp_nonneg _))
  have hquad_cv : ConvexOn ℝ univ (fun x : V d => ‖x‖ ^ 2 + 2 * ψ_tab x) := by
    apply convexOn_of_hessianDiag_nonneg ((contDiff_id.norm_sq ℝ).add (contDiff_const.mul hψ_sm))
    intro x w
    rw [hessianDiag_add_fn (contDiff_id.norm_sq ℝ) (contDiff_const.mul hψ_sm),
      show hessianDiag (fun y : V d => ‖id y‖ ^ 2) x w = 2 * ‖w‖ ^ 2 from norm_sq_hessianDiag x w,
      hessianDiag_const_mul_fn 2 hψ_sm]
    linarith [(abs_le.mp (hψ_hess x w)).1, sq_nonneg ‖w‖]
  have hψ_zero_at (x : V d) (hfar : ∀ i : Fin 3, 1 / 4 ≤ ‖x - Vv i‖) : ψ_tab x = 0 := by
    dsimp only [ψ_tab]
    apply Finset.sum_eq_zero; intro i _
    rw [tabBump_zero_of_dist_ge (Vv i) (TabQ i) 2 (by norm_num) (hfar i), mul_zero,
      tabBump_zero_of_dist_ge (Vv i) (TabC i) 3 hδt0 (hδt14.trans (hfar i)), add_zero]
  have hquad_nn (x : V d) : 0 ≤ ‖x‖ ^ 2 + 2 * ψ_tab x := by
    by_cases hnear : ∃ i : Fin 3, ‖x - Vv i‖ < 1 / 4
    · obtain ⟨i, hi⟩ := hnear
      have hx_lb : 3 / 4 ≤ ‖x‖ := by
        have h1 := norm_sub_norm_le (Vv i) x
        rw [hVv_norm i, norm_sub_rev] at h1; linarith
      have hx_sq : 9 / 16 ≤ ‖x‖ ^ 2 := by nlinarith only [hx_lb]
      linarith [(abs_le.mp (hψ_abs x)).1]
    · push Not at hnear
      rw [hψ_zero_at x hnear, mul_zero, add_zero]; positivity
  have hΩ_pos : Domain Ω ∧ Positive Ω := by
    apply positive_level (f := f_extra)
    · exact ((contDiff_id.norm_sq ℝ).add (contDiff_const.mul hψ_sm)).add (contDiff_const.mul hpen_sm)
    · exact hquad_cv.add (hpen_cv.smul (by norm_num : (0 : ℝ) ≤ 2))
    · intro x; exact add_nonneg (hquad_nn x) (mul_nonneg (by norm_num) (hpen_nn x))
    · have h0far : ∀ i : Fin 3, 1 / 4 ≤ ‖(0 : V d) - Vv i‖ := fun i => by
        rw [zero_sub, norm_neg, hVv_norm i]; norm_num
      have hpen0 : penalty a b c 0 = 0 := by
        simp [penalty, cap, Smoothing.ramp_vanish le_rfl]
      simp [f_extra, hψ_zero_at 0 h0far, hpen0]
      linarith [Smoothing.ramp_nonneg 6]
  have hP_Vv (i : Fin 3) : P (Vv i) = 0 := by
    fin_cases i
    · exact hf.zero
    · change perp a b c b = 0; rw [← perp_rot a b c]; exact hf.rot.zero
    · change perp a b c c = 0; rw [← perp_rot a b c, ← perp_rot b c a]; exact hf.rot.rot.zero
  have hGv_def (i : Fin 3) : Defining Ω (Vv i) (fun x =>
      localLevel P (Vv i) x + hd_sig t i * ⟪tt i, x - Vv i⟫ ^ 2 +
        hd_gam t i * ⟪tt i, x - Vv i⟫ ^ 3 + hd_mu t i * ⟪tt i, x - Vv i⟫ * ‖P x‖ ^ 2) := by
    have hhf_i : Frame (Vv i) (Vv (i + 1)) (Vv (i + 2)) := by
      fin_cases i; exact hf; exact hf.rot; exact hf.rot.rot
    have hPeq : perp (Vv i) (Vv (i + 1)) (Vv (i + 2)) = P := by
      fin_cases i
      · rfl
      · exact perp_rot a b c
      · exact (perp_rot b c a).trans (perp_rot a b c)
    have hdef0 : Defining (table a b c) (Vv i) (localLevel P (Vv i)) := by
      have h := hhf_i.defining
      rw [hPeq] at h
      fin_cases i
      · exact h
      · change Defining (table b c a) (Vv 1) (localLevel P (Vv 1)) at h; rwa [table_rot a b c] at h
      · change Defining (table c a b) (Vv 2) (localLevel P (Vv 2)) at h; rwa [table_rot b c a, table_rot a b c] at h
    have hloc_ψ : ∀ᶠ x in 𝓝 (Vv i), ψ_tab x =
        hd_sig t i * ⟪tt i, x - Vv i⟫ ^ 2 +
        hd_gam t i * ⟪tt i, x - Vv i⟫ ^ 3 + hd_mu t i * ⟪tt i, x - Vv i⟫ * ‖P x‖ ^ 2 := by
      have hself_q := tabBump_eq_near (Vv i) (hTabQ_hom i) (by norm_num : (0 : ℝ) < 1 / 4)
      have hself_c := tabBump_eq_near (Vv i) (hTabC_hom i) hδt0
      have hother (j : Fin 3) (hji : j ≠ i) :
          ∀ᶠ x in 𝓝 (Vv i), hd_sig t j * tabBump (Vv j) (TabQ j) 2 (1 / 4) x +
            tabBump (Vv j) (TabC j) 3 δt x = 0 := by
        have hgt : 1 / 4 < ‖Vv i - Vv j‖ := by
          rw [hVv_dist i j hji.symm]
          nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), Real.sqrt_nonneg 3]
        have hct : Continuous (fun x : V d => ‖x - Vv j‖) := (continuous_id.sub continuous_const).norm
        filter_upwards [hct.continuousAt.eventually (lt_mem_nhds hgt)] with x hx
        rw [tabBump_zero_of_dist_ge (Vv j) (TabQ j) 2 (by norm_num) hx.le, mul_zero,
          tabBump_zero_of_dist_ge (Vv j) (TabC j) 3 hδt0 (hδt14.trans hx.le), add_zero]
      have hall : ∀ᶠ x in 𝓝 (Vv i), ∀ j : Fin 3, j ≠ i →
          hd_sig t j * tabBump (Vv j) (TabQ j) 2 (1 / 4) x + tabBump (Vv j) (TabC j) 3 δt x = 0 :=
        Filter.eventually_all.mpr fun j => if h : j = i then Eventually.of_forall (fun _ hn => absurd h hn) else (hother j h).mono fun _ hx _ => hx
      filter_upwards [hself_q, hself_c, hall] with x hsq hsc ho
      dsimp only [ψ_tab]
      rw [Finset.sum_eq_single i (fun j _ hji => ho j hji) (fun h => absurd (Finset.mem_univ i) h),
        hsq, hsc]
      dsimp only [TabQ, TabC]
      rw [map_sub, hP_Vv i, sub_zero]; ring
    have hfd_extra := local_fderiv_wall_zero hhf_i (hd_sig t i) (hd_gam t i) (hd_mu t i) (t_v := tt i)
    rw [hPeq] at hfd_extra
    have hex_sm : ContDiff ℝ ∞ (fun x => hd_sig t i * ⟪tt i, x - Vv i⟫ ^ 2 +
        hd_gam t i * ⟪tt i, x - Vv i⟫ ^ 3 + hd_mu t i * ⟪tt i, x - Vv i⟫ * ‖P x‖ ^ 2) :=
      ((contDiff_const.mul ((innerSL ℝ (tt i)).contDiff.comp (contDiff_id.sub contDiff_const) |>.pow 2)).add
        (contDiff_const.mul ((innerSL ℝ (tt i)).contDiff.comp (contDiff_id.sub contDiff_const) |>.pow 3))).add
        ((contDiff_const.mul ((innerSL ℝ (tt i)).contDiff.comp (contDiff_id.sub contDiff_const))).mul (P.contDiff.norm_sq ℝ))
    have hGv_sm : ContDiff ℝ ∞ (fun x => localLevel P (Vv i) x + hd_sig t i * ⟪tt i, x - Vv i⟫ ^ 2 +
        hd_gam t i * ⟪tt i, x - Vv i⟫ ^ 3 + hd_mu t i * ⟪tt i, x - Vv i⟫ * ‖P x‖ ^ 2) := by
      have hfun : (fun x => localLevel P (Vv i) x + hd_sig t i * ⟪tt i, x - Vv i⟫ ^ 2 +
          hd_gam t i * ⟪tt i, x - Vv i⟫ ^ 3 + hd_mu t i * ⟪tt i, x - Vv i⟫ * ‖P x‖ ^ 2) =
          fun x => localLevel P (Vv i) x + (hd_sig t i * ⟪tt i, x - Vv i⟫ ^ 2 +
          hd_gam t i * ⟪tt i, x - Vv i⟫ ^ 3 + hd_mu t i * ⟪tt i, x - Vv i⟫ * ‖P x‖ ^ 2) := by funext x; ring
      rw [hfun]; exact (local_smooth P (Vv i)).add hex_sm
    have hGv_fd : fderiv ℝ (fun x => localLevel P (Vv i) x + hd_sig t i * ⟪tt i, x - Vv i⟫ ^ 2 +
        hd_gam t i * ⟪tt i, x - Vv i⟫ ^ 3 + hd_mu t i * ⟪tt i, x - Vv i⟫ * ‖P x‖ ^ 2) (Vv i) =
        fderiv ℝ (localLevel P (Vv i)) (Vv i) := by
      have hfun : (fun x => localLevel P (Vv i) x + hd_sig t i * ⟪tt i, x - Vv i⟫ ^ 2 +
          hd_gam t i * ⟪tt i, x - Vv i⟫ ^ 3 + hd_mu t i * ⟪tt i, x - Vv i⟫ * ‖P x‖ ^ 2) =
          localLevel P (Vv i) + (fun x => hd_sig t i * ⟪tt i, x - Vv i⟫ ^ 2 +
          hd_gam t i * ⟪tt i, x - Vv i⟫ ^ 3 + hd_mu t i * ⟪tt i, x - Vv i⟫ * ‖P x‖ ^ 2) := by funext x; simp; ring
      rw [hfun, ((local_smooth P (Vv i)).differentiable (by simp) _ |>.hasFDerivAt.add
        (hex_sm.differentiable (by simp) _ |>.hasFDerivAt)).fderiv, hfd_extra.2, add_zero]
    refine ⟨by have h0 := hdef0.1; have h1 := hfd_extra.1; linarith,
      by rw [hGv_fd]; exact hdef0.2.1, ?_⟩
    have hhc (v : V d) : Continuous (fun x : V d => 6 * ⟪v, x⟫) :=
      continuous_const.mul (innerSL ℝ v).continuous
    have hha1 : ∀ᶠ x in 𝓝 (Vv i), 1 < 6 * ⟪Vv i, x⟫ :=
      (hhc (Vv i)).continuousAt.eventually (lt_mem_nhds (show 1 < 6 * ⟪Vv i, Vv i⟫ by
        rw [hhf_i.unit]; norm_num))
    have hha2 : ∀ᶠ x in 𝓝 (Vv i), 6 * ⟪Vv (i + 1), x⟫ < 0 :=
      (hhc (Vv (i + 1))).continuousAt.eventually (gt_mem_nhds (show 6 * ⟪Vv (i + 1), Vv i⟫ < 0 by
        rw [real_inner_comm (Vv i) (Vv (i + 1)), hhf_i.ab]; norm_num))
    have hha3 : ∀ᶠ x in 𝓝 (Vv i), 6 * ⟪Vv (i + 2), x⟫ < 0 :=
      (hhc (Vv (i + 2))).continuousAt.eventually (gt_mem_nhds (show 6 * ⟪Vv (i + 2), Vv i⟫ < 0 by
        rw [hhf_i.ca]; norm_num))
    filter_upwards [hha1, hha2, hha3, hloc_ψ] with x hx1 hx2 hx3 hxψ
    refine ⟨hGv_sm.contDiffAt, ?_⟩
    have hcap_sum : cap a x + cap b x + cap c x = cap (Vv i) x + cap (Vv (i + 1)) x + cap (Vv (i + 2)) x := by
      fin_cases i <;> simp [Vv] <;> ring
    have hpen_eq : ‖x‖ ^ 2 + penalty a b c x - (1 + Smoothing.ramp 6) = localLevel P (Vv i) x := by
      dsimp only [penalty, localLevel]
      rw [hcap_sum]
      dsimp only [cap]
      rw [Smoothing.ramp_vanish hx2.le, Smoothing.ramp_vanish hx3.le]
      have hlin := Smoothing.ramp_linear (by norm_num : (1 : ℝ) ≤ 6) hx1.le
      linarith
    change (‖x‖ ^ 2 + ((‖x‖ ^ 2 + 2 * ψ_tab x) + 2 * penalty a b c x) < 2 * (1 + Smoothing.ramp 6)) ↔ _
    rw [hxψ]
    constructor <;> intro h <;> linarith
  have hF_loc_edge (i : Fin 3) : ∀ᶠ x in 𝓝 (ee i),
      F x = ‖x‖ + ((hd_r t i - 1) / 2) * (⟪uu i, x⟫ ^ 2 / ⟪ee i, x⟫) +
        hd_al t i * (⟪uu i, x⟫ ^ 3 / ⟪ee i, x⟫ ^ 2) +
        hd_bet t i * (⟪uu i, x⟫ * ‖P x‖ ^ 2 / ⟪ee i, x⟫ ^ 2) := by
    have hba : ⟪b, a⟫ = -1 / 2 := (real_inner_comm a b).trans hf.ab
    have hcb : ⟪c, b⟫ = -1 / 2 := (real_inner_comm b c).trans hf.bc
    have hac : ⟪a, c⟫ = -1 / 2 := (real_inner_comm c a).trans hf.ca
    have heu : ⟪uu i, ee i⟫ = 0 := by
      fin_cases i
      · change ⟪c, ray a b⟫ = 0; rw [ray, real_inner_smul_right, inner_sub_right, hcb, hf.ca]; ring
      · change ⟪a, ray b c⟫ = 0; rw [ray, real_inner_smul_right, inner_sub_right, hac, hf.ab]; ring
      · change ⟪b, ray c a⟫ = 0; rw [ray, real_inner_smul_right, inner_sub_right, hba, hf.bc]; ring
    have hep : P (ee i) = 0 := by
      have hPa : P a = 0 := hf.zero
      have hPb : P b = 0 := by dsimp only [P]; rw [← perp_rot a b c]; exact hf.rot.zero
      have hPc : P c = 0 := by dsimp only [P]; rw [← perp_rot a b c, ← perp_rot b c a]; exact hf.rot.rot.zero
      fin_cases i
      · change P (ray a b) = 0; rw [ray, map_smul, map_sub, hPb, hPa, sub_self, smul_zero]
      · change P (ray b c) = 0; rw [ray, map_smul, map_sub, hPc, hPb, sub_self, smul_zero]
      · change P (ray c a) = 0; rw [ray, map_smul, map_sub, hPa, hPc, sub_self, smul_zero]
    have hself_q := capBumpEven_eq_near (he_norm i) (hPq_hom i) (by norm_num : (0 : ℝ) < 1 / 8)
    have hself_c := capBumpEven_eq_near (he_norm i) (hPc_hom i) hδc0
    have hother_q (j : Fin 3) (hji : j ≠ i) : ∀ᶠ x in 𝓝 (ee i), capBumpEven (ee j) (Pq j) 2 (1 / 8) x = 0 := by
      apply capBumpEven_zero_near_of_lt (he_norm j) (he_norm i) (by norm_num)
      rw [he_perp_dist j i hji]
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), Real.sqrt_nonneg 3]
    have hother_c (j : Fin 3) (hji : j ≠ i) : ∀ᶠ x in 𝓝 (ee i), capBumpEven (ee j) (Pc j) 3 δc x = 0 := by
      apply capBumpEven_zero_near_of_lt (he_norm j) (he_norm i) hδc0
      rw [he_perp_dist j i hji]
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), Real.sqrt_nonneg 3, hδc_18]
    have hall_q : ∀ᶠ x in 𝓝 (ee i), ∀ j : Fin 3, j ≠ i → capBumpEven (ee j) (Pq j) 2 (1 / 8) x = 0 :=
      Filter.eventually_all.mpr fun j => if h : j = i then Eventually.of_forall (fun _ hn => absurd h hn) else (hother_q j h).mono fun _ hx _ => hx
    have hall_c : ∀ᶠ x in 𝓝 (ee i), ∀ j : Fin 3, j ≠ i → capBumpEven (ee j) (Pc j) 3 δc x = 0 :=
      Filter.eventually_all.mpr fun j => if h : j = i then Eventually.of_forall (fun _ hn => absurd h hn) else (hother_c j h).mono fun _ hx _ => hx
    have hpos_A : ∀ᶠ x in 𝓝 (ee i), (0 : ℝ) < ⟪ee i, x⟫ :=
      (innerSL ℝ (ee i)).continuous.continuousAt.eventually
        (lt_mem_nhds (show (0 : ℝ) < ⟪ee i, ee i⟫ by rw [real_inner_self_eq_norm_sq, he_norm i]; norm_num))
    filter_upwards [hself_q, hself_c, hall_q, hall_c, hpos_A] with x hsq hsc hoq hoc hAp
    rw [hF_eq]; dsimp only [g_q, g_c]
    rw [Finset.sum_eq_single i (fun j _ hji => by rw [hoq j hji, mul_zero]) (fun h => absurd (Finset.mem_univ i) h),
      Finset.sum_eq_single i (fun j _ hji => hoc j hji) (fun h => absurd (Finset.mem_univ i) h), hsq, hsc]
    dsimp only [Pq, Pc]
    have hB_eq : ⟪uu i, (⟪ee i, x⟫)⁻¹ • (x - ⟪ee i, x⟫ • ee i)⟫ = ⟪uu i, x⟫ / ⟪ee i, x⟫ := by
      rw [real_inner_smul_right, inner_sub_right, real_inner_smul_right, heu, mul_zero, sub_zero, inv_mul_eq_div]
    have hW_eq : ‖P ((⟪ee i, x⟫)⁻¹ • (x - ⟪ee i, x⟫ • ee i))‖ ^ 2 = ‖P x‖ ^ 2 / ⟪ee i, x⟫ ^ 2 := by
      rw [map_smul, map_sub, map_smul, hep, smul_zero, sub_zero, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr hAp.le), mul_pow, inv_pow, inv_mul_eq_div]
    rw [hB_eq, hW_eq]
    field_simp [hAp.ne']
    ring
  exact ⟨t, F, Ω, ht0, hF, hF_holder, hΩ_pos.1, hΩ_pos.2, hF_loc_edge, hGv_def⟩

/-- Edge-projection identities in the equilateral frame. -/
private theorem frame_proj_edge {a b c : V d} (hf : Frame a b c) (vL vR : V d) :
    let e := ray a b
    let t₀ := (Real.sqrt 3)⁻¹ • (b - c)
    let t₁ := (Real.sqrt 3)⁻¹ • (c - a)
    ⟪e, vR - vL⟫ = (1 / 2) * (⟪t₁, vR⟫ - ⟪t₀, vL⟫) + (Real.sqrt 3 / 2) * (⟪b, vR⟫ + ⟪a, vL⟫) ∧
    ⟪c, vR - vL⟫ = (Real.sqrt 3 / 2) * (⟪t₁, vR⟫ + ⟪t₀, vL⟫) - (1 / 2) * (⟪b, vR⟫ - ⟪a, vL⟫) := by
  dsimp only
  have hba : ⟪b, a⟫ = -1 / 2 := (real_inner_comm a b).trans hf.ab
  have hcb : ⟪c, b⟫ = -1 / 2 := (real_inner_comm b c).trans hf.bc
  have hac : ⟪a, c⟫ = -1 / 2 := (real_inner_comm c a).trans hf.ca
  have hdecL := frame_decomp hf vL
  have hdecR := frame_decomp hf.rot vR
  rw [perp_rot a b c] at hdecR
  have hinv3 : (Real.sqrt 3)⁻¹ * (Real.sqrt 3)⁻¹ = 1 / 3 := by
    rw [← mul_inv, ← sq, Real.sq_sqrt (by norm_num)]; norm_num
  have hs3_inv : (Real.sqrt 3)⁻¹ * (3 / 2 : ℝ) = Real.sqrt 3 / 2 := by
    field_simp [show Real.sqrt 3 ≠ 0 by positivity]
    rw [Real.sq_sqrt (by norm_num)]
  have hep (w : V d) : ⟪ray a b, perp a b c w⟫ = 0 := by
    have h0 := frame_inner_perp_zero hf w
    rw [ray, real_inner_smul_left, inner_sub_left, h0.2.1, h0.1]; ring
  have hcp (w : V d) : ⟪c, perp a b c w⟫ = 0 := (frame_inner_perp_zero hf w).2.2
  have h1 : ⟪ray a b, b⟫ = Real.sqrt 3 / 2 := by
    rw [ray, real_inner_smul_left, inner_sub_left, hf.next, hf.ab]; linarith [hs3_inv]
  have h2 : ⟪ray a b, a⟫ = -(Real.sqrt 3 / 2) := by
    rw [ray, real_inner_smul_left, inner_sub_left, hba, hf.unit]; linarith [hs3_inv]
  have hec : ⟪ray a b, c⟫ = 0 := by
    rw [ray, real_inner_smul_left, inner_sub_left, hf.bc, hac]; ring
  have hinv_s3 : (Real.sqrt 3)⁻¹ * (Real.sqrt 3 / 2) = 1 / 2 := by
    field_simp [show Real.sqrt 3 ≠ 0 by positivity]
  constructor
  · conv_lhs => rw [hdecR, hdecL]
    simp only [inner_sub_right, inner_add_right, hep vR, hep vL, add_zero, real_inner_smul_right]
    rw [h1, h2, hec]
    linear_combination (⟪(Real.sqrt 3)⁻¹ • (c - a), vR⟫ - ⟪(Real.sqrt 3)⁻¹ • (b - c), vL⟫) * hinv_s3
  · conv_lhs => rw [hdecR, hdecL]
    simp only [inner_sub_right, inner_add_right, hcp vR, hcp vL, add_zero, real_inner_smul_right]
    rw [hcb, hf.ca, hf.last]
    linear_combination (⟪(Real.sqrt 3)⁻¹ • (c - a), vR⟫ + ⟪(Real.sqrt 3)⁻¹ • (b - c), vL⟫) * hs3_inv

private theorem frame_sumA_id {a b c : V d} (hf : Frame a b c) (v0 v1 v2 : V d) :
    ⟪ray a b, v1 - v0⟫ + ⟪ray b c, v2 - v1⟫ + ⟪ray c a, v0 - v2⟫ =
      Real.sqrt 3 * (⟪a, v0⟫ + ⟪b, v1⟫ + ⟪c, v2⟫) := by
  have hc_sub : c = -(a + b) := eq_neg_of_add_eq_zero_right hf.sum
  have ha_eq : (2 : ℝ) • a - b - c = (3 : ℝ) • a := by rw [hc_sub]; module
  have hb_eq : (2 : ℝ) • b - c - a = (3 : ℝ) • b := by rw [hc_sub]; module
  have hc_eq : (2 : ℝ) • c - a - b = (3 : ℝ) • c := by rw [hc_sub]; module
  have hsq : (Real.sqrt 3)⁻¹ * 3 = Real.sqrt 3 := by
    field_simp [show Real.sqrt 3 ≠ 0 by positivity]; exact (Real.sq_sqrt (by norm_num)).symm
  dsimp only [ray]
  simp only [real_inner_smul_left, inner_sub_left, inner_sub_right]
  have hcomb : (⟪b, v1⟫ - ⟪b, v0⟫ - (⟪a, v1⟫ - ⟪a, v0⟫)) +
      (⟪c, v2⟫ - ⟪c, v1⟫ - (⟪b, v2⟫ - ⟪b, v1⟫)) +
      (⟪a, v0⟫ - ⟪a, v2⟫ - (⟪c, v0⟫ - ⟪c, v2⟫)) =
      ⟪(2 : ℝ) • a - b - c, v0⟫ + ⟪(2 : ℝ) • b - c - a, v1⟫ + ⟪(2 : ℝ) • c - a - b, v2⟫ := by
    simp only [inner_sub_left, real_inner_smul_left]; ring
  have h1 : (Real.sqrt 3)⁻¹ * (⟪b, v1⟫ - ⟪a, v1⟫) - (Real.sqrt 3)⁻¹ * (⟪b, v0⟫ - ⟪a, v0⟫) +
      ((Real.sqrt 3)⁻¹ * (⟪c, v2⟫ - ⟪b, v2⟫) - (Real.sqrt 3)⁻¹ * (⟪c, v1⟫ - ⟪b, v1⟫)) +
      ((Real.sqrt 3)⁻¹ * (⟪a, v0⟫ - ⟪c, v0⟫) - (Real.sqrt 3)⁻¹ * (⟪a, v2⟫ - ⟪c, v2⟫)) =
      (Real.sqrt 3)⁻¹ * (⟪(2 : ℝ) • a - b - c, v0⟫ + ⟪(2 : ℝ) • b - c - a, v1⟫ + ⟪(2 : ℝ) • c - a - b, v2⟫) := by
    rw [← hcomb]; ring
  rw [h1, ha_eq, hb_eq, hc_eq]
  simp only [real_inner_smul_left]
  calc (Real.sqrt 3)⁻¹ * (3 * ⟪a, v0⟫ + 3 * ⟪b, v1⟫ + 3 * ⟪c, v2⟫)
      = ((Real.sqrt 3)⁻¹ * 3) * (⟪a, v0⟫ + ⟪b, v1⟫ + ⟪c, v2⟫) := by ring
    _ = Real.sqrt 3 * (⟪a, v0⟫ + ⟪b, v1⟫ + ⟪c, v2⟫) := by rw [hsq]


private theorem hd_cubic_assemble {t x0 x1 x2 w0 w1 w2 z0 z1 z2 z30 z31 z32 Y0 Y1 Y2 yq0 yq1 yq2 yq_sum : ℝ}
    (ht0 : 0 < t)
    (hker_x : hd_a t 0 * x0 + hd_a t 1 * x1 + hd_a t 2 * x2 = 0)
    (hz0 : 8 * z0 + 2 * (1 + hd_sig t 0) * x0 ^ 2 + 8 * Y0 = 0)
    (hz1 : 8 * z1 + 2 * (1 + hd_sig t 1) * x1 ^ 2 + 8 * Y1 = 0)
    (hz2 : 8 * z2 + 2 * (1 + hd_sig t 2) * x2 ^ 2 + 8 * Y2 = 0)
    (hz30 : 8 * z30 + 6 * (1 + hd_sig t 0) * x0 * w0 + 24 * yq0 + 6 * hd_gam t 0 * x0 ^ 3 + 6 * hd_mu t 0 * x0 * Y0 = 0)
    (hz31 : 8 * z31 + 6 * (1 + hd_sig t 1) * x1 * w1 + 24 * yq1 + 6 * hd_gam t 1 * x1 ^ 3 + 6 * hd_mu t 1 * x1 * Y1 = 0)
    (hz32 : 8 * z32 + 6 * (1 + hd_sig t 2) * x2 * w2 + 24 * yq2 + 6 * hd_gam t 2 * x2 ^ 3 + 6 * hd_mu t 2 * x2 * Y2 = 0)
    (hyq : yq_sum = 3 * (yq0 + yq1 + yq2)) :
    Real.sqrt 3 * (z30 + z31 + z32) +
    hd_r t 0 * (Real.sqrt 3 * (Real.sqrt 3 / 2 * (x1 + x0) - 1 / 2 * (0 - 0)) * (Real.sqrt 3 / 2 * (w1 + w0) - 1 / 2 * (z1 - z0)) -
      (1 / 2 * (x1 - x0) + Real.sqrt 3 / 2 * (0 + 0)) * (Real.sqrt 3 / 2 * (x1 + x0) - 1 / 2 * (0 - 0)) ^ 2) +
    hd_r t 1 * (Real.sqrt 3 * (Real.sqrt 3 / 2 * (x2 + x1) - 1 / 2 * (0 - 0)) * (Real.sqrt 3 / 2 * (w2 + w1) - 1 / 2 * (z2 - z1)) -
      (1 / 2 * (x2 - x1) + Real.sqrt 3 / 2 * (0 + 0)) * (Real.sqrt 3 / 2 * (x2 + x1) - 1 / 2 * (0 - 0)) ^ 2) +
    hd_r t 2 * (Real.sqrt 3 * (Real.sqrt 3 / 2 * (x0 + x2) - 1 / 2 * (0 - 0)) * (Real.sqrt 3 / 2 * (w0 + w2) - 1 / 2 * (z0 - z2)) -
      (1 / 2 * (x0 - x2) + Real.sqrt 3 / 2 * (0 + 0)) * (Real.sqrt 3 / 2 * (x0 + x2) - 1 / 2 * (0 - 0)) ^ 2) +
    Real.sqrt 3 * yq_sum -
    ((1 / 2 * (x1 - x0) + Real.sqrt 3 / 2 * (0 + 0)) * (2 * Y1 + 2 * Y0 - Y2) +
      (1 / 2 * (x2 - x1) + Real.sqrt 3 / 2 * (0 + 0)) * (2 * Y2 + 2 * Y1 - Y0) +
      (1 / 2 * (x0 - x2) + Real.sqrt 3 / 2 * (0 + 0)) * (2 * Y0 + 2 * Y2 - Y1)) +
    (2 * hd_al t 0 * (Real.sqrt 3 / 2 * (x1 + x0) - 1 / 2 * (0 - 0)) ^ 3 +
      2 * hd_al t 1 * (Real.sqrt 3 / 2 * (x2 + x1) - 1 / 2 * (0 - 0)) ^ 3 +
      2 * hd_al t 2 * (Real.sqrt 3 / 2 * (x0 + x2) - 1 / 2 * (0 - 0)) ^ 3) +
    (2 * hd_bet t 0 * (Real.sqrt 3 / 2 * (x1 + x0) - 1 / 2 * (0 - 0)) * (2 * Y1 + 2 * Y0 - Y2) +
      2 * hd_bet t 1 * (Real.sqrt 3 / 2 * (x2 + x1) - 1 / 2 * (0 - 0)) * (2 * Y2 + 2 * Y1 - Y0) +
      2 * hd_bet t 2 * (Real.sqrt 3 / 2 * (x0 + x2) - 1 / 2 * (0 - 0)) * (2 * Y0 + 2 * Y2 - Y1)) = 0 := by
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs3_3 : Real.sqrt 3 ^ 3 = 3 * Real.sqrt 3 := by
    calc Real.sqrt 3 ^ 3 = Real.sqrt 3 ^ 2 * Real.sqrt 3 := by ring
      _ = 3 * Real.sqrt 3 := by rw [hsq3]
  have hbil := bilin_plane_id (t := t) (x0 := x0) (x1 := x1) (x2 := x2) (w0 := w0) (w1 := w1) (w2 := w2) ht0
  rw [hker_x, mul_zero, zero_mul] at hbil
  have hpure := pure_cubic_cancel (t := t) (x0 := x0) (x1 := x1) (x2 := x2) ht0 hker_x
  have hmix := mixed_cubic_cancel (t := t) (x0 := x0) (x1 := x1) (x2 := x2) (Y0 := Y0) (Y1 := Y1) (Y2 := Y2) ht0 hker_x
  have hz0' : z0 = -(1 + hd_sig t 0) * x0 ^ 2 / 4 - Y0 := by linarith only [hz0]
  have hz1' : z1 = -(1 + hd_sig t 1) * x1 ^ 2 / 4 - Y1 := by linarith only [hz1]
  have hz2' : z2 = -(1 + hd_sig t 2) * x2 ^ 2 / 4 - Y2 := by linarith only [hz2]
  have hz3sum : z30 + z31 + z32 =
      -(3 / 4) * ((1 + hd_sig t 0) * x0 * w0 + (1 + hd_sig t 1) * x1 * w1 + (1 + hd_sig t 2) * x2 * w2) -
      3 * (yq0 + yq1 + yq2) -
      (3 / 4) * (hd_gam t 0 * x0 ^ 3 + hd_gam t 1 * x1 ^ 3 + hd_gam t 2 * x2 ^ 3) -
      (3 / 4) * (hd_mu t 0 * x0 * Y0 + hd_mu t 1 * x1 * Y1 + hd_mu t 2 * x2 * Y2) := by
    linarith only [hz30, hz31, hz32]
  simp only [sub_self, add_zero, mul_zero, sub_zero]
  rw [hz3sum, hz0', hz1', hz2', hyq]
  have hstep_full (r_v dx x w dz : ℝ) :
      r_v * (Real.sqrt 3 * (Real.sqrt 3 / 2 * x) * (Real.sqrt 3 / 2 * w - 1 / 2 * dz) -
        1 / 2 * dx * (Real.sqrt 3 / 2 * x) ^ 2) =
      (3 * Real.sqrt 3 / 4) * r_v * x * w - (3 / 4) * r_v * x * dz - (3 / 8) * r_v * dx * x ^ 2 := by
    linear_combination ((Real.sqrt 3 / 4) * r_v * x * w - (1 / 4) * r_v * x * dz - (1 / 8) * r_v * dx * x ^ 2) * hsq3
  have hstep_al (al x : ℝ) :
      2 * al * (Real.sqrt 3 / 2 * x) ^ 3 = (3 * Real.sqrt 3 / 4) * al * x ^ 3 := by
    linear_combination ((Real.sqrt 3 / 4) * al * x ^ 3) * hsq3
  rw [hstep_full, hstep_full, hstep_full, hstep_al, hstep_al, hstep_al]
  linear_combination (3 * Real.sqrt 3 / 4) * hbil + hpure + hmix

private theorem hd_edge_eval {a' b' c' : V d} {F : Gauge d} (P : V d →L[ℝ] V d)
    (hf' : Frame a' b' c') (hP' : perp a' b' c' = P)
    {r_e al_e bet_e : ℝ}
    (hFe : ∀ᶠ x in 𝓝 (ray a' b'),
      F x = ‖x‖ + ((r_e - 1) / 2) * (⟪c', x⟫ ^ 2 / ⟪ray a' b', x⟫) +
        al_e * (⟪c', x⟫ ^ 3 / ⟪ray a' b', x⟫ ^ 2) +
        bet_e * (⟪c', x⟫ * ‖P x‖ ^ 2 / ⟪ray a' b', x⟫ ^ 2))
    {γL γR : ℝ → V d} (hL : ContDiffAt ℝ ∞ γL 0) (hR : ContDiffAt ℝ ∞ γR 0)
    (hL0 : γL 0 = a') (hR0 : γR 0 = b') :
    let Δ : ℝ → V d := fun s => γR s - γL s
    let Afn : ℝ → ℝ := fun s => ⟪ray a' b', Δ s⟫
    let Bfn : ℝ → ℝ := fun s => ⟪c', Δ s⟫
    let Wfn : ℝ → V d := fun s => P (Δ s)
    deriv (deriv (fun s => F (Δ s))) 0 =
      deriv (deriv Afn) 0 + r_e * deriv Bfn 0 ^ 2 / Real.sqrt 3 + ‖deriv Wfn 0‖ ^ 2 / Real.sqrt 3 ∧
    deriv (deriv (deriv (fun s => F (Δ s)))) 0 =
      deriv (deriv (deriv Afn)) 0 +
        r_e * (Real.sqrt 3 * deriv Bfn 0 * deriv (deriv Bfn) 0 - deriv Afn 0 * deriv Bfn 0 ^ 2) +
        Real.sqrt 3 * ⟪deriv Wfn 0, deriv (deriv Wfn) 0⟫ - deriv Afn 0 * ‖deriv Wfn 0‖ ^ 2 +
        2 * al_e * deriv Bfn 0 ^ 3 + 2 * bet_e * deriv Bfn 0 * ‖deriv Wfn 0‖ ^ 2 := by
  dsimp only
  let Δ : ℝ → V d := fun s => γR s - γL s
  have hΔ : ContDiffAt ℝ ∞ Δ 0 := hR.sub hL
  have hs3 : (0 : ℝ) < Real.sqrt 3 := by positivity
  have hΔ0 : Δ 0 = Real.sqrt 3 • ray a' b' := by
    dsimp only [Δ]; rw [hR0, hL0, ray, smul_inv_smul₀ hs3.ne']
  have hsc_tend : Tendsto (fun s : ℝ => (Real.sqrt 3)⁻¹ • Δ s) (𝓝 0) (𝓝 (ray a' b')) := by
    have h1 : Tendsto (fun s : ℝ => (Real.sqrt 3)⁻¹ • Δ s) (𝓝 0) (𝓝 ((Real.sqrt 3)⁻¹ • Δ 0)) :=
      ((continuousAt_const (y := (Real.sqrt 3)⁻¹)).smul hΔ.continuousAt).tendsto
    rwa [hΔ0, inv_smul_smul₀ hs3.ne'] at h1
  have hF_ev : (fun s => F (Δ s)) =ᶠ[𝓝 0] fun s =>
      Real.sqrt (⟪ray a' b', Δ s⟫ ^ 2 + ⟪c', Δ s⟫ ^ 2 + ‖P (Δ s)‖ ^ 2) +
        ((r_e - 1) / 2) * (⟪c', Δ s⟫ ^ 2 / ⟪ray a' b', Δ s⟫) +
        al_e * (⟪c', Δ s⟫ ^ 3 / ⟪ray a' b', Δ s⟫ ^ 2) +
        bet_e * (⟪c', Δ s⟫ * ‖P (Δ s)‖ ^ 2 / ⟪ray a' b', Δ s⟫ ^ 2) := by
    filter_upwards [hsc_tend.eventually hFe] with s hs
    have hhom : F (Δ s) = Real.sqrt 3 * F ((Real.sqrt 3)⁻¹ • Δ s) := by
      rw [map_smul_eq_mul, Real.norm_of_nonneg (by positivity), mul_inv_cancel_left₀ hs3.ne']
    rw [hhom, hs]
    have hnorm_eq : Real.sqrt 3 * ‖(Real.sqrt 3)⁻¹ • Δ s‖ =
        Real.sqrt (⟪ray a' b', Δ s⟫ ^ 2 + ⟪c', Δ s⟫ ^ 2 + ‖P (Δ s)‖ ^ 2) := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_inv_cancel_left₀ hs3.ne']
      have hsq := frame_norm_sq_edge hf' (Δ s)
      rw [hP'] at hsq
      rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
    rw [mul_add, mul_add, mul_add, hnorm_eq]
    simp only [real_inner_smul_right, map_smul, norm_smul,
      Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ (Real.sqrt 3)⁻¹)]
    congr 1; congr 1; congr 1
    · field_simp [hs3.ne']
    · field_simp [hs3.ne']
    · field_simp [hs3.ne']
  have hA0 : ⟪ray a' b', Δ 0⟫ = Real.sqrt 3 := by
    rw [hΔ0, real_inner_smul_right, real_inner_self_eq_norm_sq, hf'.speed]; ring
  have hB0 : ⟪c', Δ 0⟫ = 0 := by
    have hcb' : ⟪c', b'⟫ = -1 / 2 := (real_inner_comm b' c').trans hf'.bc
    rw [hΔ0, real_inner_smul_right, ray, real_inner_smul_right, inner_sub_right, hcb', hf'.ca]; ring
  have hW0 : P (Δ 0) = 0 := by
    rw [hΔ0, map_smul, ray, map_smul, map_sub, ← hP',
      show perp a' b' c' b' = 0 by rw [← perp_rot a' b' c']; exact hf'.rot.zero, hf'.zero]; simp
  have hA_sm : ContDiffAt ℝ ∞ (fun s => ⟪ray a' b', Δ s⟫) 0 :=
    (innerSL ℝ (ray a' b')).contDiff.contDiffAt.comp 0 hΔ
  have hB_sm : ContDiffAt ℝ ∞ (fun s => ⟪c', Δ s⟫) 0 :=
    (innerSL ℝ c').contDiff.contDiffAt.comp 0 hΔ
  have hW_sm : ContDiffAt ℝ ∞ (fun s => P (Δ s)) 0 :=
    P.contDiff.contDiffAt.comp 0 hΔ
  have hmod := deriv_edge_model hA_sm hB_sm hW_sm hA0 hB0 hW0 (r_e - 1) al_e bet_e
  rw [hF_ev.deriv.deriv_eq, hF_ev.deriv.deriv.deriv_eq]
  rw [show 1 + (r_e - 1) = r_e by ring] at hmod
  exact hmod

set_option maxHeartbeats 600000 in
/-- Evaluate the 2nd and 3rd directional derivatives of `length F A B C` along ANY `q : Three d`. -/
private theorem hd_ray_eval {a b c : V d} {t : ℝ} {F : Gauge d} {Ω : Set (V d)}
    (hf : Frame a b c) (ht0 : 0 < t) (hF : SmoothNorm F)
    (hstep0 : Step F Ω (state a b) (state b c))
    (hstep1 : Step F Ω (state b c) (state c a))
    (hstep2 : Step F Ω (state c a) (state a b))
    (A : Wall Ω a) (B : Wall Ω b) (C : Wall Ω c)
    (hF0 : ∀ᶠ x in 𝓝 (ray a b),
      F x = ‖x‖ + ((hd_r t 0 - 1) / 2) * (⟪c, x⟫ ^ 2 / ⟪ray a b, x⟫) +
        hd_al t 0 * (⟪c, x⟫ ^ 3 / ⟪ray a b, x⟫ ^ 2) +
        hd_bet t 0 * (⟪c, x⟫ * ‖perp a b c x‖ ^ 2 / ⟪ray a b, x⟫ ^ 2))
    (hF1 : ∀ᶠ x in 𝓝 (ray b c),
      F x = ‖x‖ + ((hd_r t 1 - 1) / 2) * (⟪a, x⟫ ^ 2 / ⟪ray b c, x⟫) +
        hd_al t 1 * (⟪a, x⟫ ^ 3 / ⟪ray b c, x⟫ ^ 2) +
        hd_bet t 1 * (⟪a, x⟫ * ‖perp a b c x‖ ^ 2 / ⟪ray b c, x⟫ ^ 2))
    (hF2 : ∀ᶠ x in 𝓝 (ray c a),
      F x = ‖x‖ + ((hd_r t 2 - 1) / 2) * (⟪b, x⟫ ^ 2 / ⟪ray c a, x⟫) +
        hd_al t 2 * (⟪b, x⟫ ^ 3 / ⟪ray c a, x⟫ ^ 2) +
        hd_bet t 2 * (⟪b, x⟫ * ‖perp a b c x‖ ^ 2 / ⟪ray c a, x⟫ ^ 2))
    (hG0 : Defining Ω a (fun x => localLevel (perp a b c) a x +
      hd_sig t 0 * ⟪(Real.sqrt 3)⁻¹ • (b - c), x - a⟫ ^ 2 +
      hd_gam t 0 * ⟪(Real.sqrt 3)⁻¹ • (b - c), x - a⟫ ^ 3 +
      hd_mu t 0 * ⟪(Real.sqrt 3)⁻¹ • (b - c), x - a⟫ * ‖perp a b c x‖ ^ 2))
    (hG1 : Defining Ω b (fun x => localLevel (perp a b c) b x +
      hd_sig t 1 * ⟪(Real.sqrt 3)⁻¹ • (c - a), x - b⟫ ^ 2 +
      hd_gam t 1 * ⟪(Real.sqrt 3)⁻¹ • (c - a), x - b⟫ ^ 3 +
      hd_mu t 1 * ⟪(Real.sqrt 3)⁻¹ • (c - a), x - b⟫ * ‖perp a b c x‖ ^ 2))
    (hG2 : Defining Ω c (fun x => localLevel (perp a b c) c x +
      hd_sig t 2 * ⟪(Real.sqrt 3)⁻¹ • (a - b), x - c⟫ ^ 2 +
      hd_gam t 2 * ⟪(Real.sqrt 3)⁻¹ • (a - b), x - c⟫ ^ 3 +
      hd_mu t 2 * ⟪(Real.sqrt 3)⁻¹ • (a - b), x - c⟫ * ‖perp a b c x‖ ^ 2))
    (q : Three d) :
    let t₀ := (Real.sqrt 3)⁻¹ • (b - c)
    let t₁ := (Real.sqrt 3)⁻¹ • (c - a)
    let t₂ := (Real.sqrt 3)⁻¹ • (a - b)
    let x0 := ⟪t₀, fderiv ℝ A.pt 0 q.1⟫
    let x1 := ⟪t₁, fderiv ℝ B.pt 0 q.2.1⟫
    let x2 := ⟪t₂, fderiv ℝ C.pt 0 q.2.2⟫
    let y0 := perp a b c (fderiv ℝ A.pt 0 q.1)
    let y1 := perp a b c (fderiv ℝ B.pt 0 q.2.1)
    let y2 := perp a b c (fderiv ℝ C.pt 0 q.2.2)
    second (length F A B C) q q =
      (Real.sqrt 3 / 4) * (hd_r t 0 * hd_r t 1 * hd_r t 2) *
        (hd_a t 0 * x0 + hd_a t 1 * x1 + hd_a t 2 * x2) ^ 2 -
      (1 / Real.sqrt 3) * ‖y0 + y1 + y2‖ ^ 2 ∧
    (hd_a t 0 * x0 + hd_a t 1 * x1 + hd_a t 2 * x2 = 0 → y0 + y1 + y2 = 0 →
      second (fderiv ℝ (length F A B C)) q q q = 0) := by
  let P := perp a b c
  let t₀ := (Real.sqrt 3)⁻¹ • (b - c)
  let t₁ := (Real.sqrt 3)⁻¹ • (c - a)
  let t₂ := (Real.sqrt 3)⁻¹ • (a - b)
  let γ0 : ℝ → V d := fun s => A.pt (s • q.1)
  let γ1 : ℝ → V d := fun s => B.pt (s • q.2.1)
  let γ2 : ℝ → V d := fun s => C.pt (s • q.2.2)
  have hγ0 : ContDiffAt ℝ ∞ γ0 0 := (show ContDiffAt ℝ ∞ A.pt ((0 : ℝ) • q.1) by
    rw [zero_smul]; exact A.smooth.self_of_nhds.1).comp 0 (contDiffAt_id.smul contDiffAt_const)
  have hγ1 : ContDiffAt ℝ ∞ γ1 0 := (show ContDiffAt ℝ ∞ B.pt ((0 : ℝ) • q.2.1) by
    rw [zero_smul]; exact B.smooth.self_of_nhds.1).comp 0 (contDiffAt_id.smul contDiffAt_const)
  have hγ2 : ContDiffAt ℝ ∞ γ2 0 := (show ContDiffAt ℝ ∞ C.pt ((0 : ℝ) • q.2.2) by
    rw [zero_smul]; exact C.smooth.self_of_nhds.1).comp 0 (contDiffAt_id.smul contDiffAt_const)
  have hγ0_0 : γ0 0 = a := by simp [γ0, A.base]
  have hγ1_0 : γ1 0 = b := by simp [γ1, B.base]
  have hγ2_0 : γ2 0 = c := by simp [γ2, C.base]
  have hγ0_d : deriv γ0 0 = fderiv ℝ A.pt 0 q.1 := by
    have h1 : HasFDerivAt A.pt (fderiv ℝ A.pt ((0 : ℝ) • q.1)) ((0 : ℝ) • q.1) := by
      rw [zero_smul]; exact (A.smooth.self_of_nhds.1.differentiableAt (by simp)).hasFDerivAt
    have h2 : HasDerivAt (fun s : ℝ => s • q.1) q.1 (0 : ℝ) := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const q.1
    have h3 := (h1.comp_hasDerivAt (0 : ℝ) h2).deriv
    change deriv γ0 0 = fderiv ℝ A.pt ((0 : ℝ) • q.1) q.1 at h3
    simpa using h3
  have hγ1_d : deriv γ1 0 = fderiv ℝ B.pt 0 q.2.1 := by
    have h1 : HasFDerivAt B.pt (fderiv ℝ B.pt ((0 : ℝ) • q.2.1)) ((0 : ℝ) • q.2.1) := by
      rw [zero_smul]; exact (B.smooth.self_of_nhds.1.differentiableAt (by simp)).hasFDerivAt
    have h2 : HasDerivAt (fun s : ℝ => s • q.2.1) q.2.1 (0 : ℝ) := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const q.2.1
    have h3 := (h1.comp_hasDerivAt (0 : ℝ) h2).deriv
    change deriv γ1 0 = fderiv ℝ B.pt ((0 : ℝ) • q.2.1) q.2.1 at h3
    simpa using h3
  have hγ2_d : deriv γ2 0 = fderiv ℝ C.pt 0 q.2.2 := by
    have h1 : HasFDerivAt C.pt (fderiv ℝ C.pt ((0 : ℝ) • q.2.2)) ((0 : ℝ) • q.2.2) := by
      rw [zero_smul]; exact (C.smooth.self_of_nhds.1.differentiableAt (by simp)).hasFDerivAt
    have h2 : HasDerivAt (fun s : ℝ => s • q.2.2) q.2.2 (0 : ℝ) := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const q.2.2
    have h3 := (h1.comp_hasDerivAt (0 : ℝ) h2).deriv
    change deriv γ2 0 = fderiv ℝ C.pt ((0 : ℝ) • q.2.2) q.2.2 at h3
    simpa using h3
  have hG_ev {v : V d} {G : V d → ℝ} (W : Wall Ω v) (hG : Defining Ω v G) (u : U d) :
      ∀ᶠ s in 𝓝 (0 : ℝ), G (W.pt (s • u)) = 0 := by
    have htend : Tendsto (fun s : ℝ => s • u) (𝓝 (0 : ℝ)) (𝓝 (0 : U d)) := by
      have hc : Continuous (fun s : ℝ => s • u) := continuous_id.smul continuous_const
      simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto
    have htend_W : Tendsto (fun s => W.pt (s • u)) (𝓝 (0 : ℝ)) (𝓝 v) := by
      have h1 : Tendsto W.pt (𝓝 0) (𝓝 v) := by
        have := W.smooth.self_of_nhds.1.continuousAt.tendsto
        rwa [W.base] at this
      exact h1.comp htend
    filter_upwards [htend.eventually W.smooth, htend_W.eventually (Defining.frontier_iff hG)] with s hs hfr
    exact hfr.mp hs.2
  have hw0 := deriv_wall_model hf hγ0 hγ0_0 (by simpa [localLevel] using hG_ev A hG0 q.1)
  have hw1 := deriv_wall_model hf.rot hγ1 hγ1_0 (by simpa [localLevel, perp_rot a b c] using hG_ev B hG1 q.2.1)
  have hw2 := deriv_wall_model hf.rot.rot hγ2 hγ2_0
    (by simpa [localLevel, perp_rot b c a, perp_rot a b c] using hG_ev C hG2 q.2.2)
  have hnorm0 : ‖deriv γ0 0‖ ^ 2 = ⟪t₀, deriv γ0 0⟫ ^ 2 + ‖P (deriv γ0 0)‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, frame_inner_orth hf (deriv γ0 0) (deriv γ0 0) hw0.1,
      real_inner_self_eq_norm_sq]; ring
  have hnorm1 : ‖deriv γ1 0‖ ^ 2 = ⟪t₁, deriv γ1 0⟫ ^ 2 + ‖P (deriv γ1 0)‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, frame_inner_orth hf.rot (deriv γ1 0) (deriv γ1 0) hw1.1,
      perp_rot a b c, real_inner_self_eq_norm_sq]; ring
  have hnorm2 : ‖deriv γ2 0‖ ^ 2 = ⟪t₂, deriv γ2 0⟫ ^ 2 + ‖P (deriv γ2 0)‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, frame_inner_orth hf.rot.rot (deriv γ2 0) (deriv γ2 0) hw2.1,
      perp_rot b c a, perp_rot a b c, real_inner_self_eq_norm_sq]; ring
  have hinn0 : ⟪deriv γ0 0, deriv (deriv γ0) 0⟫ =
      ⟪t₀, deriv γ0 0⟫ * ⟪t₀, deriv (deriv γ0) 0⟫ + ⟪P (deriv γ0 0), P (deriv (deriv γ0) 0)⟫ :=
    frame_inner_orth hf _ _ hw0.1
  have hinn1 : ⟪deriv γ1 0, deriv (deriv γ1) 0⟫ =
      ⟪t₁, deriv γ1 0⟫ * ⟪t₁, deriv (deriv γ1) 0⟫ + ⟪P (deriv γ1 0), P (deriv (deriv γ1) 0)⟫ := by
    simpa [perp_rot a b c] using frame_inner_orth hf.rot (deriv γ1 0) (deriv (deriv γ1) 0) hw1.1
  have hinn2 : ⟪deriv γ2 0, deriv (deriv γ2) 0⟫ =
      ⟪t₂, deriv γ2 0⟫ * ⟪t₂, deriv (deriv γ2) 0⟫ + ⟪P (deriv γ2 0), P (deriv (deriv γ2) 0)⟫ := by
    simpa [perp_rot b c a, perp_rot a b c] using frame_inner_orth hf.rot.rot (deriv γ2 0) (deriv (deriv γ2) 0) hw2.1
  have hz0 := hw0.2.1 hnorm0
  have hz1 := hw1.2.1 (by simpa [perp_rot a b c] using hnorm1)
  have hz2 := hw2.2.1 (by simpa [perp_rot b c a, perp_rot a b c] using hnorm2)
  have hz30 := hw0.2.2 hinn0
  have hz31 := hw1.2.2 (by simpa [perp_rot a b c] using hinn1)
  have hz32 := hw2.2.2 (by simpa [perp_rot b c a, perp_rot a b c] using hinn2)
  rw [perp_rot a b c] at hz1 hz31
  rw [perp_rot b c a, perp_rot a b c] at hz2 hz32
  have he0 := hd_edge_eval P hf rfl hF0 hγ0 hγ1 hγ0_0 hγ1_0
  have he1 := hd_edge_eval P hf.rot (perp_rot a b c) hF1 hγ1 hγ2 hγ1_0 hγ2_0
  have he2 := hd_edge_eval P hf.rot.rot ((perp_rot b c a).trans (perp_rot a b c)) hF2 hγ2 hγ0 hγ2_0 hγ0_0
  have hlen_sm : ContDiffAt ℝ ∞ (length F A B C) 0 := length_smooth hF hstep0 hstep1 hstep2 A B C
  have hon := on_line hlen_sm q
  have hsum_fn : (fun s : ℝ => length F A B C (s • q)) = fun s =>
      F (γ1 s - γ0 s) + F (γ2 s - γ1 s) + F (γ0 s - γ2 s) := rfl
  have hsm_e0 : ContDiffAt ℝ ∞ (fun s => F (γ1 s - γ0 s)) 0 := by
    have hne : γ1 0 - γ0 0 ≠ 0 := by rw [hγ1_0, hγ0_0]; exact norm_ne_zero_iff.mp (by rw [hf.edge]; positivity)
    exact (hF.2.2 _ hne).1.comp 0 (hγ1.sub hγ0)
  have hsm_e1 : ContDiffAt ℝ ∞ (fun s => F (γ2 s - γ1 s)) 0 := by
    have hne : γ2 0 - γ1 0 ≠ 0 := by rw [hγ2_0, hγ1_0]; exact norm_ne_zero_iff.mp (by rw [hf.rot.edge]; positivity)
    exact (hF.2.2 _ hne).1.comp 0 (hγ2.sub hγ1)
  have hsm_e2 : ContDiffAt ℝ ∞ (fun s => F (γ0 s - γ2 s)) 0 := by
    have hne : γ0 0 - γ2 0 ≠ 0 := by rw [hγ0_0, hγ2_0]; exact norm_ne_zero_iff.mp (by rw [hf.rot.rot.edge]; positivity)
    exact (hF.2.2 _ hne).1.comp 0 (hγ0.sub hγ2)
  have hsum12 := deriv_add_at3 hsm_e0 hsm_e1
  have hsum123 := deriv_add_at3 (hsm_e0.add hsm_e1) hsm_e2
  have hs01 := deriv_sub_vec_at3 hγ1 hγ0
  have hs12 := deriv_sub_vec_at3 hγ2 hγ1
  have hs20 := deriv_sub_vec_at3 hγ0 hγ2
  have hA0d := deriv_lin_at3 (ray a b) (hγ1.sub hγ0)
  have hA1d := deriv_lin_at3 (ray b c) (hγ2.sub hγ1)
  have hA2d := deriv_lin_at3 (ray c a) (hγ0.sub hγ2)
  have hB0d := deriv_lin_at3 c (hγ1.sub hγ0)
  have hB1d := deriv_lin_at3 a (hγ2.sub hγ1)
  have hB2d := deriv_lin_at3 b (hγ0.sub hγ2)
  have hW0d := deriv_clm_at2 P (hγ1.sub hγ0)
  have hW1d := deriv_clm_at2 P (hγ2.sub hγ1)
  have hW2d := deriv_clm_at2 P (hγ0.sub hγ2)
  set x0 := ⟪t₀, deriv γ0 0⟫
  set x1 := ⟪t₁, deriv γ1 0⟫
  set x2 := ⟪t₂, deriv γ2 0⟫
  set y0 := P (deriv γ0 0)
  set y1 := P (deriv γ1 0)
  set y2 := P (deriv γ2 0)
  set z0 := ⟪a, deriv (deriv γ0) 0⟫
  set z1 := ⟪b, deriv (deriv γ1) 0⟫
  set z2 := ⟪c, deriv (deriv γ2) 0⟫
  set w0 := ⟪t₀, deriv (deriv γ0) 0⟫
  set w1 := ⟪t₁, deriv (deriv γ1) 0⟫
  set w2 := ⟪t₂, deriv (deriv γ2) 0⟫
  set q0 := P (deriv (deriv γ0) 0)
  set q1 := P (deriv (deriv γ1) 0)
  set q2 := P (deriv (deriv γ2) 0)
  set z30 := ⟪a, deriv (deriv (deriv γ0)) 0⟫
  set z31 := ⟪b, deriv (deriv (deriv γ1)) 0⟫
  set z32 := ⟪c, deriv (deriv (deriv γ2)) 0⟫
  have hp0_1 := frame_proj_edge hf (deriv γ0 0) (deriv γ1 0)
  have hp1_1 := frame_proj_edge hf.rot (deriv γ1 0) (deriv γ2 0)
  have hp2_1 := frame_proj_edge hf.rot.rot (deriv γ2 0) (deriv γ0 0)
  have hp0_2 := frame_proj_edge hf (deriv (deriv γ0) 0) (deriv (deriv γ1) 0)
  have hp1_2 := frame_proj_edge hf.rot (deriv (deriv γ1) 0) (deriv (deriv γ2) 0)
  have hp2_2 := frame_proj_edge hf.rot.rot (deriv (deriv γ2) 0) (deriv (deriv γ0) 0)
  rw [hw0.1, hw1.1] at hp0_1
  rw [hw1.1, hw2.1] at hp1_1
  rw [hw2.1, hw0.1] at hp2_1
  have hnorm_y_id : ‖y1 - y0‖ ^ 2 + ‖y2 - y1‖ ^ 2 + ‖y0 - y2‖ ^ 2 =
      3 * (‖y0‖ ^ 2 + ‖y1‖ ^ 2 + ‖y2‖ ^ 2) - ‖y0 + y1 + y2‖ ^ 2 := by
    simp only [norm_sub_sq_real, norm_add_sq_real, inner_add_left,
      real_inner_comm y1 y0, real_inner_comm y2 y1]; ring
  have hinner_yq_id : ⟪y1 - y0, q1 - q0⟫ + ⟪y2 - y1, q2 - q1⟫ + ⟪y0 - y2, q0 - q2⟫ =
      3 * (⟪y0, q0⟫ + ⟪y1, q1⟫ + ⟪y2, q2⟫) - ⟪y0 + y1 + y2, q0 + q1 + q2⟫ := by
    simp only [inner_sub_left, inner_sub_right, inner_add_left, inner_add_right]; ring
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs3_ne : Real.sqrt 3 ≠ 0 := by positivity
  constructor
  · rw [← hon.1, hsum_fn, hsum123.2.1, hsum12.2.1, he0.1, he1.1, he2.1,
      hA0d.2.1, hA1d.2.1, hA2d.2.1, hs01.2.1, hs12.2.1, hs20.2.1,
      hB0d.1, hB1d.1, hB2d.1, hs01.1, hs12.1, hs20.1,
      hW0d.1, hW1d.1, hW2d.1, hs01.1, hs12.1, hs20.1, map_sub, map_sub, map_sub,
      hp0_1.2, hp1_1.2, hp2_1.2]
    have hA_sum := frame_sumA_id hf (deriv (deriv γ0) 0) (deriv (deriv γ1) 0) (deriv (deriv γ2) 0)
    have hq_id := quad_plane_id (t := t) (x0 := x0) (x1 := x1) (x2 := x2) ht0
    rw [← hγ0_d, ← hγ1_d, ← hγ2_d]
    have hstep (r_v u : ℝ) : r_v * (Real.sqrt 3 / 2 * u - 1 / 2 * (0 - 0)) ^ 2 / Real.sqrt 3 =
        Real.sqrt 3 / 4 * (r_v * u ^ 2) := by
      field_simp [hs3_ne]; ring
    rw [hstep, hstep, hstep]
    have hrearr :
        (⟪ray a b, deriv (deriv γ1) 0 - deriv (deriv γ0) 0⟫ + Real.sqrt 3 / 4 * (hd_r t 0 * (x1 + x0) ^ 2) + ‖y1 - y0‖ ^ 2 / Real.sqrt 3) +
        (⟪ray b c, deriv (deriv γ2) 0 - deriv (deriv γ1) 0⟫ + Real.sqrt 3 / 4 * (hd_r t 1 * (x2 + x1) ^ 2) + ‖y2 - y1‖ ^ 2 / Real.sqrt 3) +
        (⟪ray c a, deriv (deriv γ0) 0 - deriv (deriv γ2) 0⟫ + Real.sqrt 3 / 4 * (hd_r t 2 * (x0 + x2) ^ 2) + ‖y0 - y2‖ ^ 2 / Real.sqrt 3) =
        Real.sqrt 3 * (z0 + z1 + z2) +
        Real.sqrt 3 / 4 * (hd_r t 0 * (x0 + x1) ^ 2 + hd_r t 1 * (x1 + x2) ^ 2 + hd_r t 2 * (x2 + x0) ^ 2) +
        (‖y1 - y0‖ ^ 2 + ‖y2 - y1‖ ^ 2 + ‖y0 - y2‖ ^ 2) / Real.sqrt 3 := by
      linear_combination hA_sum
    rw [hrearr, hnorm_y_id]
    have hzsum : z0 + z1 + z2 = -((1 + hd_sig t 0) * x0 ^ 2 + (1 + hd_sig t 1) * x1 ^ 2 +
        (1 + hd_sig t 2) * x2 ^ 2) / 4 - (‖y0‖ ^ 2 + ‖y1‖ ^ 2 + ‖y2‖ ^ 2) := by linarith only [hz0, hz1, hz2]
    rw [hzsum]
    change _ = Real.sqrt 3 / 4 * (hd_r t 0 * hd_r t 1 * hd_r t 2) *
      (hd_a t 0 * x0 + hd_a t 1 * x1 + hd_a t 2 * x2) ^ 2 - 1 / Real.sqrt 3 * ‖y0 + y1 + y2‖ ^ 2
    have hdiv3 : ∀ u : ℝ, u / Real.sqrt 3 = Real.sqrt 3 * u / 3 := fun u => by
      field_simp [hs3_ne]; linear_combination -u * hsq3
    rw [hdiv3, show (1 : ℝ) / Real.sqrt 3 = Real.sqrt 3 / 3 by rw [hdiv3, mul_one]]
    linear_combination (Real.sqrt 3 / 4) * hq_id
  · intro hker_x hker_y
    rw [← hγ0_d, ← hγ1_d, ← hγ2_d] at hker_x hker_y
    rw [← hon.2, hsum_fn, hsum123.2.2, hsum12.2.2, he0.2, he1.2, he2.2,
      hA0d.1, hA1d.1, hA2d.1, hA0d.2.2, hA1d.2.2, hA2d.2.2,
      hB0d.1, hB1d.1, hB2d.1, hB0d.2.1, hB1d.2.1, hB2d.2.1,
      hW0d.1, hW1d.1, hW2d.1, hW0d.2, hW1d.2, hW2d.2,
      hs01.1, hs12.1, hs20.1, hs01.2.1, hs12.2.1, hs20.2.1, hs01.2.2, hs12.2.2, hs20.2.2,
      map_sub, map_sub, map_sub, map_sub, map_sub, map_sub,
      hp0_1.1, hp1_1.1, hp2_1.1, hp0_1.2, hp1_1.2, hp2_1.2, hp0_2.2, hp1_2.2, hp2_2.2]
    have hA3_sum := frame_sumA_id hf (deriv (deriv (deriv γ0)) 0) (deriv (deriv (deriv γ1)) 0) (deriv (deriv (deriv γ2)) 0)
    have hyq := hinner_yq_id; rw [hker_y, inner_zero_left, sub_zero] at hyq
    have hW0_sq : ‖y1 - y0‖ ^ 2 = 2 * ‖y1‖ ^ 2 + 2 * ‖y0‖ ^ 2 - ‖y2‖ ^ 2 := by
      have h : y2 = -(y0 + y1) := eq_neg_of_add_eq_zero_right hker_y
      rw [h, norm_neg, norm_sub_sq_real, norm_add_sq_real, real_inner_comm y1 y0]; ring
    have hW1_sq : ‖y2 - y1‖ ^ 2 = 2 * ‖y2‖ ^ 2 + 2 * ‖y1‖ ^ 2 - ‖y0‖ ^ 2 := by
      have h : y0 = -(y1 + y2) := eq_neg_of_add_eq_zero_left (by rw [← add_assoc]; exact hker_y)
      rw [h, norm_neg, norm_sub_sq_real, norm_add_sq_real, real_inner_comm y2 y1]; ring
    have hW2_sq : ‖y0 - y2‖ ^ 2 = 2 * ‖y0‖ ^ 2 + 2 * ‖y2‖ ^ 2 - ‖y1‖ ^ 2 := by
      have h : y1 = -(y2 + y0) := by
        have h1 : y1 + (y2 + y0) = 0 := by
          calc y1 + (y2 + y0) = y0 + y1 + y2 := by abel
            _ = 0 := hker_y
        exact eq_neg_of_add_eq_zero_left h1
      rw [h, norm_neg, norm_sub_sq_real, norm_add_sq_real, real_inner_comm y0 y2]; ring
    rw [hW0_sq, hW1_sq, hW2_sq]
    have hkey := hd_cubic_assemble ht0 hker_x hz0 hz1 hz2 hz30 hz31 hz32 hyq
    linear_combination hkey + hA3_sum

/-- **Proposition 1 in dimensions `d ≥ 3`**: `HolderClose 2 α ε F` + `OrderGE F Ω s 3 ∧ ¬ OrderLE F Ω s 2`. -/
theorem proposition_1_highdim {d : ℕ} (hd : 3 ≤ d) {α ε : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hε : 0 < ε) :
    ∃ F : Gauge d, SmoothNorm F ∧ HolderClose 2 α ε F ∧
      ∃ Ω, Domain Ω ∧ Positive Ω ∧
        ∃ s ∈ triangles F Ω, OrderGE F Ω s 3 ∧ ¬ OrderLE F Ω s 2 := by
  have hd2 : 2 ≤ d := by omega
  obtain ⟨a, b, c, hf⟩ := frame_exists (d := d) hd2
  obtain ⟨t, F, Ω, ht0, hF, hF_holder, hΩ, hΩpos, hF_loc, hGv_def⟩ := hd_build_pair hf hα0 hα1 hε
  obtain ⟨F₀, _, hF₀_eq⟩ := round_exists d
  let Vv : Fin 3 → V d := ![a, b, c]
  let ee : Fin 3 → V d := ![ray a b, ray b c, ray c a]
  let uu : Fin 3 → V d := ![c, a, b]
  let tt : Fin 3 → V d := ![(Real.sqrt 3)⁻¹ • (b - c), (Real.sqrt 3)⁻¹ • (c - a), (Real.sqrt 3)⁻¹ • (a - b)]
  let P := perp a b c
  let Gv : Fin 3 → V d → ℝ := fun i x =>
    localLevel P (Vv i) x + hd_sig t i * ⟪tt i, x - Vv i⟫ ^ 2 +
      hd_gam t i * ⟪tt i, x - Vv i⟫ ^ 3 + hd_mu t i * ⟪tt i, x - Vv i⟫ * ‖P x‖ ^ 2
  have he_norm (i : Fin 3) : ‖ee i‖ = 1 := by
    fin_cases i; exact hf.speed; exact hf.rot.speed; exact hf.rot.rot.speed
  have hP_Vv (i : Fin 3) : P (Vv i) = 0 := by
    fin_cases i
    · exact hf.zero
    · change perp a b c b = 0; rw [← perp_rot a b c]; exact hf.rot.zero
    · change perp a b c c = 0; rw [← perp_rot a b c, ← perp_rot b c a]; exact hf.rot.rot.zero
  have hF_unit_mom (i : Fin 3) : F (ee i) = 1 ∧ ∀ v : V d, momentum F (ee i) v = ⟪ee i, v⟫ := by
    have hhf_i : Frame (Vv i) (Vv (i + 1)) (Vv (i + 2)) := by
      fin_cases i; exact hf; exact hf.rot; exact hf.rot.rot
    have hPeq : perp (Vv i) (Vv (i + 1)) (Vv (i + 2)) = P := by
      fin_cases i; rfl; exact perp_rot a b c; exact (perp_rot b c a).trans (perp_rot a b c)
    have hee_eq : ray (Vv i) (Vv (i + 1)) = ee i := by fin_cases i <;> rfl
    have huu_eq : Vv (i + 2) = uu i := by fin_cases i <;> rfl
    have hfd_extra := local_fderiv_edge_zero hhf_i (hd_r t i - 1) (hd_al t i) (hd_bet t i)
    rw [hPeq, hee_eq, huu_eq] at hfd_extra
    have hloc := hF_loc i
    have hval : F (ee i) = 1 := by
      have h0 := hloc.self_of_nhds; rw [he_norm i] at h0; linarith [hfd_extra.1]
    refine ⟨hval, fun v => ?_⟩
    have hne : ee i ≠ 0 := norm_ne_zero_iff.mp (by rw [he_norm i]; norm_num)
    have hnorm_fd : fderiv ℝ (norm : V d → ℝ) (ee i) v = ⟪ee i, v⟫ := by
      have h := momentum_norm hF₀_eq hne v; rw [he_norm i, one_mul, momentum, hF₀_eq] at h; exact h
    have hex_sm : ContDiffAt ℝ ∞ (fun x : V d =>
        ((hd_r t i - 1) / 2) * (⟪uu i, x⟫ ^ 2 / ⟪ee i, x⟫) +
        hd_al t i * (⟪uu i, x⟫ ^ 3 / ⟪ee i, x⟫ ^ 2) +
        hd_bet t i * (⟪uu i, x⟫ * ‖P x‖ ^ 2 / ⟪ee i, x⟫ ^ 2)) (ee i) := by
      have hAne : ⟪ee i, ee i⟫ ≠ 0 := by rw [real_inner_self_eq_norm_sq, he_norm i]; norm_num
      have hA : ContDiffAt ℝ ∞ (fun x : V d => ⟪ee i, x⟫) (ee i) := (innerSL ℝ (ee i)).contDiff.contDiffAt
      have hB : ContDiffAt ℝ ∞ (fun x : V d => ⟪uu i, x⟫) (ee i) := (innerSL ℝ (uu i)).contDiff.contDiffAt
      have hW : ContDiffAt ℝ ∞ (fun x : V d => ‖P x‖ ^ 2) (ee i) := P.contDiff.contDiffAt.norm_sq ℝ
      exact ((contDiffAt_const.mul ((hB.pow 2).div hA hAne)).add
        (contDiffAt_const.mul ((hB.pow 3).div (hA.pow 2) (pow_ne_zero 2 hAne)))).add
        (contDiffAt_const.mul ((hB.mul hW).div (hA.pow 2) (pow_ne_zero 2 hAne)))
    have hfd_eq : fderiv ℝ (F : V d → ℝ) (ee i) = fderiv ℝ (norm : V d → ℝ) (ee i) := by
      have hloc' : (F : V d → ℝ) =ᶠ[𝓝 (ee i)] (norm : V d → ℝ) +
          (fun x => ((hd_r t i - 1) / 2) * (⟪uu i, x⟫ ^ 2 / ⟪ee i, x⟫) +
            hd_al t i * (⟪uu i, x⟫ ^ 3 / ⟪ee i, x⟫ ^ 2) +
            hd_bet t i * (⟪uu i, x⟫ * ‖P x‖ ^ 2 / ⟪ee i, x⟫ ^ 2)) := by
        filter_upwards [hloc] with x hx; change F x = ‖x‖ + _; linarith
      rw [hloc'.fderiv_eq, (((contDiffAt_norm ℝ hne).differentiableAt (by decide : (1 : ℕ∞ω) ≠ 0)).hasFDerivAt.add
        (hex_sm.differentiableAt (by simp) |>.hasFDerivAt)).fderiv, hfd_extra.2, add_zero]
    change fderiv ℝ (F : V d → ℝ) (ee i) v = ⟪ee i, v⟫
    rw [hfd_eq, hnorm_fd]
  have hGv_fd_at (i : Fin 3) (v : V d) : fderiv ℝ (Gv i) (Vv i) v = 8 * ⟪Vv i, v⟫ := by
    have hhf_i : Frame (Vv i) (Vv (i + 1)) (Vv (i + 2)) := by
      fin_cases i; exact hf; exact hf.rot; exact hf.rot.rot
    have hPeq : perp (Vv i) (Vv (i + 1)) (Vv (i + 2)) = P := by
      fin_cases i; rfl; exact perp_rot a b c; exact (perp_rot b c a).trans (perp_rot a b c)
    have hex_fd := (local_fderiv_wall_zero hhf_i (hd_sig t i) (hd_gam t i) (hd_mu t i) (t_v := tt i)).2
    rw [hPeq] at hex_fd
    have hfun : Gv i = localLevel P (Vv i) +
        (fun x => hd_sig t i * ⟪tt i, x - Vv i⟫ ^ 2 + hd_gam t i * ⟪tt i, x - Vv i⟫ ^ 3 +
          hd_mu t i * ⟪tt i, x - Vv i⟫ * ‖P x‖ ^ 2) := funext fun x => by dsimp only [Gv]; change _ = localLevel P (Vv i) x + _; ring
    have hex_sm : ContDiff ℝ ∞ (fun x => hd_sig t i * ⟪tt i, x - Vv i⟫ ^ 2 +
        hd_gam t i * ⟪tt i, x - Vv i⟫ ^ 3 + hd_mu t i * ⟪tt i, x - Vv i⟫ * ‖P x‖ ^ 2) :=
      ((contDiff_const.mul ((innerSL ℝ (tt i)).contDiff.comp (contDiff_id.sub contDiff_const) |>.pow 2)).add
        (contDiff_const.mul ((innerSL ℝ (tt i)).contDiff.comp (contDiff_id.sub contDiff_const) |>.pow 3))).add
        ((contDiff_const.mul ((innerSL ℝ (tt i)).contDiff.comp (contDiff_id.sub contDiff_const))).mul (P.contDiff.norm_sq ℝ))
    rw [hfun, ((local_smooth P (Vv i)).differentiable (by simp) _ |>.hasFDerivAt.add
      (hex_sm.differentiable (by simp) _ |>.hasFDerivAt)).fderiv, hex_fd, add_zero]
    exact at_center P (hP_Vv i) v
  have hout_i (i : Fin 3) : fderiv ℝ (Gv i) (Vv i) (ee i) < 0 := by
    rw [hGv_fd_at i (ee i)]
    have hhf_i : Frame (Vv i) (Vv (i + 1)) (Vv (i + 2)) := by
      fin_cases i; exact hf; exact hf.rot; exact hf.rot.rot
    have hee_eq : ee i = ray (Vv i) (Vv (i + 1)) := by fin_cases i <;> rfl
    rw [hee_eq, ray, real_inner_smul_right, inner_sub_right, hhf_i.ab, hhf_i.unit]
    exact mul_neg_of_pos_of_neg (by norm_num) (mul_neg_of_pos_of_neg (by positivity) (by norm_num))
  have hfront_i (i : Fin 3) : Vv i ∈ frontier Ω := frontier_of_defining (hGv_def i) (hout_i i)
  have hstep_i (i : Fin 3) : Step F Ω (Vv i, ee i) (Vv (i + 1), ee (i + 1)) := by
    have hhf_i : Frame (Vv i) (Vv (i + 1)) (Vv (i + 2)) := by
      fin_cases i; exact hf; exact hf.rot; exact hf.rot.rot
    have hee_eq : ee i = ray (Vv i) (Vv (i + 1)) := by fin_cases i <;> rfl
    have hee1_eq : ee (i + 1) = ray (Vv (i + 1)) (Vv (i + 2)) := by fin_cases i <;> rfl
    have hch : Vv i + Real.sqrt 3 • ee i = Vv (i + 1) := by
      rw [hee_eq, ray, smul_inv_smul₀ (by positivity), add_sub_cancel]
    have hfl := convex_firstFlight hΩ.1.2.2.1 hΩ.2 (hGv_def i) (hout_i i)
      (by positivity : (0 : ℝ) < Real.sqrt 3) (hch.symm ▸ hfront_i (i + 1))
    rw [hch] at hfl
    refine ⟨⟨hfront_i i, (hF_unit_mom i).1, Gv i, hGv_def i, hout_i i⟩, hfl,
      (hF_unit_mom (i + 1)).1, Gv (i + 1), hGv_def (i + 1), ?_, hout_i (i + 1), ?_⟩
    · rw [hGv_fd_at (i + 1) (ee i), hee_eq, ray, real_inner_smul_right, inner_sub_right,
        hhf_i.next, real_inner_comm (Vv i) (Vv (i + 1)), hhf_i.ab]; positivity
    · intro v hv
      rw [hGv_fd_at (i + 1) v] at hv
      have hv' : ⟪Vv (i + 1), v⟫ = 0 := by linarith
      have hz := congrArg (fun z => ⟪z, v⟫) hhf_i.sum
      simp only [inner_add_left, inner_zero_left, hv'] at hz
      rw [(hF_unit_mom i).2 v, (hF_unit_mom (i + 1)).2 v, hee_eq, hee1_eq, ray, ray,
        real_inner_smul_left, real_inner_smul_left, inner_sub_left, inner_sub_left, hv']
      congr 1; linarith
  have htri : state a b ∈ triangles F Ω := by
    let S : ℕ → State d := fun i => if i = 1 then state b c else if i = 2 then state c a else state a b
    have hp : Polygon F Ω 3 S := by
      refine ⟨by decide, rfl, ?_, ?_⟩
      · intro i hi hj
        interval_cases i
        · intro e; have h1 := hf.edge; rw [show b = a from e, sub_self, norm_zero] at h1
          exact (show (0 : ℝ) < Real.sqrt 3 by positivity).ne h1
        · intro e; have h1 := hf.rot.rot.edge; rw [show c = a from e, sub_self, norm_zero] at h1
          exact (show (0 : ℝ) < Real.sqrt 3 by positivity).ne h1
      · intro i hi
        interval_cases i
        · exact hstep_i 0
        · exact hstep_i 1
        · exact hstep_i 2
    exact hp.regular hF hΩ.1.2.2.1
  obtain ⟨A⟩ := wall_exists hd2 hΩ (hfront_i 0)
  obtain ⟨B⟩ := wall_exists hd2 hΩ (hfront_i 1)
  obtain ⟨C⟩ := wall_exists hd2 hΩ (hfront_i 2)
  have hlen_sm : ContDiffAt ℝ ∞ (length F A B C) 0 :=
    length_smooth hF (hstep_i 0) (hstep_i 1) (hstep_i 2) A B C
  have hray (q : Three d) := hd_ray_eval hf ht0 hF (hstep_i 0) (hstep_i 1) (hstep_i 2) A B C
    (hF_loc 0) (hF_loc 1) (hF_loc 2) (hGv_def 0) (hGv_def 1) (hGv_def 2) q
  have hW_tan (i : Fin 3) (W : Wall Ω (Vv i)) (u : U d) : ⟪Vv i, fderiv ℝ W.pt 0 u⟫ = 0 := by
    have h1 := W.tangent hΩ W.smooth (by rw [W.base]; exact hGv_def i) u
    rw [W.base, hGv_fd_at i] at h1; linarith
  have hW_realize (i : Fin 3) (W : Wall Ω (Vv i)) (v : V d) (hv : ⟪Vv i, v⟫ = 0) :
      ∃ u : U d, fderiv ℝ W.pt 0 u = v := by
    obtain ⟨u, r, he⟩ := W.span hd2 hΩ (hGv_def i) (hout_i i).ne v
    have hz := congrArg (fderiv ℝ (Gv i) (Vv i)) he
    rw [map_add, map_smul, smul_eq_mul, hGv_fd_at i v, hv, mul_zero,
      hGv_fd_at i (fderiv ℝ W.pt 0 u), hW_tan i W u, mul_zero, zero_add] at hz
    have hr := (mul_eq_zero.mp hz.symm).resolve_right (hout_i i).ne
    exact ⟨u, by simpa [hr] using he.symm⟩
  have hker_iff (q : Three d) : second (length F A B C) q = 0 ↔
      hd_a t 0 * ⟪tt 0, fderiv ℝ A.pt 0 q.1⟫ + hd_a t 1 * ⟪tt 1, fderiv ℝ B.pt 0 q.2.1⟫ +
        hd_a t 2 * ⟪tt 2, fderiv ℝ C.pt 0 q.2.2⟫ = 0 ∧
      P (fderiv ℝ A.pt 0 q.1) + P (fderiv ℝ B.pt 0 q.2.1) + P (fderiv ℝ C.pt 0 q.2.2) = 0 := by
    let Lx : Three d → ℝ := fun p =>
      hd_a t 0 * ⟪tt 0, fderiv ℝ A.pt 0 p.1⟫ + hd_a t 1 * ⟪tt 1, fderiv ℝ B.pt 0 p.2.1⟫ +
        hd_a t 2 * ⟪tt 2, fderiv ℝ C.pt 0 p.2.2⟫
    let Ly : Three d → V d := fun p =>
      P (fderiv ℝ A.pt 0 p.1) + P (fderiv ℝ B.pt 0 p.2.1) + P (fderiv ℝ C.pt 0 p.2.2)
    have hLx_add (p₁ p₂ : Three d) : Lx (p₁ + p₂) = Lx p₁ + Lx p₂ := by
      simp only [Lx, Prod.fst_add, Prod.snd_add, map_add, inner_add_right]; ring
    have hLy_add (p₁ p₂ : Three d) : Ly (p₁ + p₂) = Ly p₁ + Ly p₂ := by
      simp only [Ly, Prod.fst_add, Prod.snd_add, map_add]; abel
    have hpol (p₁ p₂ : Three d) :
        second (length F A B C) p₁ p₂ =
          (Real.sqrt 3 / 4) * (hd_r t 0 * hd_r t 1 * hd_r t 2) * (Lx p₁ * Lx p₂) -
          (1 / Real.sqrt 3) * ⟪Ly p₁, Ly p₂⟫ := by
      have h1 := (hray (p₁ + p₂)).1
      have h2 := (hray p₁).1
      have h3 := (hray p₂).1
      have hsym : second (length F A B C) p₂ p₁ = second (length F A B C) p₁ p₂ :=
        hlen_sm.isSymmSndFDerivAt (by simp) p₂ p₁
      have hquad : second (length F A B C) (p₁ + p₂) (p₁ + p₂) =
          second (length F A B C) p₁ p₁ + 2 * second (length F A B C) p₁ p₂ + second (length F A B C) p₂ p₂ := by
        simp only [map_add, add_apply]; linarith [hsym]
      have hnorm_add : ‖Ly p₁ + Ly p₂‖ ^ 2 = ‖Ly p₁‖ ^ 2 + 2 * ⟪Ly p₁, Ly p₂⟫ + ‖Ly p₂‖ ^ 2 :=
        norm_add_sq_real (Ly p₁) (Ly p₂)
      change second (length F A B C) (p₁ + p₂) (p₁ + p₂) =
        (Real.sqrt 3 / 4) * (hd_r t 0 * hd_r t 1 * hd_r t 2) * Lx (p₁ + p₂) ^ 2 -
        (1 / Real.sqrt 3) * ‖Ly (p₁ + p₂)‖ ^ 2 at h1
      change second (length F A B C) p₁ p₁ =
        (Real.sqrt 3 / 4) * (hd_r t 0 * hd_r t 1 * hd_r t 2) * Lx p₁ ^ 2 -
        (1 / Real.sqrt 3) * ‖Ly p₁‖ ^ 2 at h2
      change second (length F A B C) p₂ p₂ =
        (Real.sqrt 3 / 4) * (hd_r t 0 * hd_r t 1 * hd_r t 2) * Lx p₂ ^ 2 -
        (1 / Real.sqrt 3) * ‖Ly p₂‖ ^ 2 at h3
      rw [hLx_add, hLy_add, hnorm_add] at h1; linarith
    constructor
    · intro hq
      have hLx0 : Lx q = 0 := by
        have hac : ⟪a, c⟫ = -1 / 2 := (real_inner_comm c a).trans hf.ca
        obtain ⟨u, hu⟩ := hW_realize 0 A (tt 0) (by
          change ⟪a, (Real.sqrt 3)⁻¹ • (b - c)⟫ = 0
          rw [real_inner_smul_right, inner_sub_right, hf.ab, hac]; ring)
        have hv := hpol q (u, 0, 0)
        rw [hq, zero_apply] at hv
        have hLy_u : Ly (u, 0, 0) = 0 := by
          simp only [Ly, hu, map_zero, add_zero]; exact frame_perp_t hf
        have hLx_u : Lx (u, 0, 0) = 1 := by
          simp only [Lx, hu, map_zero, inner_zero_right, mul_zero, add_zero, hd_a, one_mul]
          have h1 : ⟪tt 0, tt 0⟫ = 1 := by
            have htt0 : tt 0 = -ray b c := by
              change (Real.sqrt 3)⁻¹ • (b - c) = -ray b c; unfold ray; module
            rw [real_inner_self_eq_norm_sq, htt0, norm_neg, hf.rot.speed, one_pow]
          exact h1
        rw [hLy_u, hLx_u, inner_zero_right, mul_zero, sub_zero, mul_one] at hv
        have hr_pos : 0 < (Real.sqrt 3 / 4) * (hd_r t 0 * hd_r t 1 * hd_r t 2) := by
          dsimp only [hd_r]; positivity
        exact (mul_eq_zero.mp hv.symm).resolve_left hr_pos.ne'
      have hLy0 : Ly q = 0 := by
        have hv : second (length F A B C) q q =
            (Real.sqrt 3 / 4) * (hd_r t 0 * hd_r t 1 * hd_r t 2) * Lx q ^ 2 -
              (1 / Real.sqrt 3) * ‖Ly q‖ ^ 2 := (hray q).1
        rw [hq, zero_apply] at hv
        rw [hLx0, zero_pow two_ne_zero, mul_zero, zero_sub] at hv
        have hv' : 1 / Real.sqrt 3 * ‖Ly q‖ ^ 2 = 0 := by linarith
        have hn0 : ‖Ly q‖ ^ 2 = 0 := (mul_eq_zero.mp hv').resolve_left (by positivity)
        exact norm_eq_zero.mp (sq_eq_zero_iff.mp hn0)
      exact ⟨hLx0, hLy0⟩
    · rintro ⟨hLx0, hLy0⟩
      have hLx0' : Lx q = 0 := hLx0
      have hLy0' : Ly q = 0 := hLy0
      apply ContinuousLinearMap.ext; intro v; rw [hpol q v, hLx0', hLy0']; simp
  have hmax : MaxKernel (length F A B C) := by
    intro u₀ u₁
    let x0 := ⟪tt 0, fderiv ℝ A.pt 0 u₀⟫
    let x1 := ⟪tt 1, fderiv ℝ B.pt 0 u₁⟫
    let y0 := P (fderiv ℝ A.pt 0 u₀)
    let y1 := P (fderiv ℝ B.pt 0 u₁)
    let v2 : V d := (-(hd_a t 0 * x0 + hd_a t 1 * x1) / hd_a t 2) • tt 2 - (y0 + y1)
    have hcb : ⟪c, b⟫ = -1 / 2 := (real_inner_comm b c).trans hf.bc
    have hv2_orth : ⟪c, v2⟫ = 0 := by
      have htc : ⟪c, tt 2⟫ = 0 := by
        rw [show tt 2 = (Real.sqrt 3)⁻¹ • (a - b) from rfl, real_inner_smul_right, inner_sub_right,
          hf.ca, hcb]; ring
      have hpc (w : V d) : ⟪c, P w⟫ = 0 := (frame_inner_perp_zero hf w).2.2
      simp only [v2, y0, y1, inner_sub_right, real_inner_smul_right, inner_add_right, htc, hpc, mul_zero, add_zero, sub_self]
    obtain ⟨u₂, hu₂⟩ := hW_realize 2 C v2 hv2_orth
    refine ⟨u₂, (hker_iff (u₀, u₁, u₂)).mpr ⟨?_, ?_⟩⟩
    · have ht2_2 : ⟪tt 2, tt 2⟫ = 1 := by
        have htt2 : tt 2 = -ray a b := by
          change (Real.sqrt 3)⁻¹ • (a - b) = -ray a b; unfold ray; module
        rw [real_inner_self_eq_norm_sq, htt2, norm_neg, hf.speed, one_pow]
      have ht2_p (w : V d) : ⟪tt 2, P w⟫ = 0 := by
        have h0 := frame_inner_perp_zero hf w
        rw [show tt 2 = (Real.sqrt 3)⁻¹ • (a - b) from rfl, real_inner_smul_left, inner_sub_left, h0.1, h0.2.1]; ring
      rw [hu₂]
      simp only [v2, y0, y1, inner_sub_right, real_inner_smul_right, inner_add_right, ht2_2, ht2_p, mul_one, add_zero, sub_zero]
      change hd_a t 0 * x0 + hd_a t 1 * x1 + hd_a t 2 * (-(hd_a t 0 * x0 + hd_a t 1 * x1) / hd_a t 2) = 0
      have ha2_ne : hd_a t 2 ≠ 0 := by dsimp only [hd_a]; linarith
      field_simp [ha2_ne]; ring
    · have hPt2 : P (tt 2) = 0 := by
        dsimp only [P]; rw [← perp_rot a b c, ← perp_rot b c a]; exact frame_perp_t hf.rot.rot
      have hPidem (w : V d) : P (P w) = P w := by
        have h0 := frame_inner_perp_zero hf w
        dsimp only [P]; rw [perp_apply, h0.1, h0.2.1, h0.2.2]; simp
      rw [hu₂]
      simp only [v2, map_sub, map_smul, map_add, hPt2, smul_zero, zero_sub, hPidem, y0, y1]
      abel
  have hcubic : CubicZero (length F A B C) :=
    polarize hlen_sm fun q hq => (hray q).2 ((hker_iff q).mp hq).1 ((hker_iff q).mp hq).2
  have hnot2 : ¬ OrderLE F Ω (state a b) 2 :=
    (second_agreement hd2 hF hΩ (hstep_i 0) (hstep_i 1) (hstep_i 2) A B C htri).mpr ⟨hmax, hcubic⟩
  obtain ⟨Z, hZ⟩ := (stationary_iff hd2 hF hΩ htri (hstep_i 0) (hstep_i 1) (hstep_i 2) A B C).mp hnot2
  have hGE3 : OrderGE F Ω (state a b) 3 := by
    refine ⟨?_, ?_⟩
    · obtain ⟨D, φ, hφ, x, hx, hφx⟩ := hasCharts_of_table hd2 hF hΩ.1 (state a b) (hstep_i 0).1
      exact ⟨D, φ, hφ, x, hx, hφx⟩
    · intro D φ hφ x hx hφx
      have hvan := hZ.chart hd2 hF hΩ htri (hstep_i 0) (hstep_i 1) (hstep_i 2) hφ hx hφx
      have hsm_def : ContDiffAt ℝ ∞ (defect F Ω φ) x := by
        obtain ⟨g, hg_sm, _, hg_eq⟩ := iterate_billiard_smooth_near hF hΩ htri 3 le_rfl
        have hφ_sm := (hφ.2.2 x hx).1
        have h1 : ContDiffAt ℝ ∞ g (φ x) := by rw [hφx]; exact hg_sm.self_of_nhds
        refine ((h1.comp x hφ_sm).sub hφ_sm).congr_of_eventuallyEq ?_
        filter_upwards [hφ.1.eventually_mem hx,
          (hφ_sm.continuousAt.tendsto.mono_right (by rw [hφx])).eventually hg_eq] with y hy hgy
        exact congrArg (· - φ y) (hgy (hφ.2.1 hy)).1
      exact ⟨hsm_def, fun j hj => hvan j (by omega)⟩
  exact ⟨F, hF, hF_holder, Ω, hΩ, hΩpos, state a b, htri, hGE3, hnot2⟩

end MinkowskiBilliard.V4.Prop1HD
