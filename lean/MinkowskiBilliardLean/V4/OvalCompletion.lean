module

public import MinkowskiBilliardLean.V4.PlanarRealize
public import MinkowskiBilliardLean.V4.SharpOrder4Base
public import Mathlib.Analysis.Calculus.ParametricIntegral

/-! Global smooth positively curved planar oval completion (`complete_support_of_arcs`)
for Proposition 2.

Given finitely many smooth strictly convex planar graph arcs `(x_a, b_a, f_a)` with
strictly outward unit normals `N_a` satisfying strict global supporting gaps and
positive origin-to-tangent distances (and optional central symmetry), constructs a
global `StrongGauge h : P → ℝ` (even / `Homogeneous` whenever the input arcs are
centrally symmetric) whose Legendre-dual boundary `frontier (StrongGauge.body (StrongGauge.dual h) 0)`
coincides identically with every input arc `arc (x_a) (b_a) (f_a)` in a neighborhood of `0`. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function MeasureTheory Real
open scoped ContDiff RealInnerProductSpace

namespace MinkowskiBilliard.V4

open V3 Planar

private lemma contDiffAt_iteratedDeriv' {f : ℝ → ℝ} {x : ℝ} (hf : ContDiffAt ℝ ∞ f x) (m : ℕ) :
    ContDiffAt ℝ ∞ (iteratedDeriv m f) x := by
  induction m with
  | zero => simpa using hf
  | succ m ih =>
    rw [iteratedDeriv_succ]
    exact (ih.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const

private lemma contDiffAt_deriv' {f : ℝ → ℝ} {x : ℝ} (hf : ContDiffAt ℝ ∞ f x) :
    ContDiffAt ℝ ∞ (deriv f) x := by
  simpa [iteratedDeriv_one] using contDiffAt_iteratedDeriv' hf 1

private lemma contDiff_iteratedDeriv' {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (m : ℕ) :
    ContDiff ℝ ∞ (iteratedDeriv m f) :=
  contDiff_iff_contDiffAt.mpr fun _ => contDiffAt_iteratedDeriv' hf.contDiffAt m

private lemma contDiff_deriv_infty {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (deriv f) :=
  contDiff_iff_contDiffAt.mpr fun _ => contDiffAt_deriv' hf.contDiffAt

/-! ### Part 1: Lifting smooth `2π`-periodic functions to planar gauges -/

lemma direction_eq_iff_exists_int {t₁ t₂ : ℝ} (h : direction t₁ = direction t₂) :
    ∃ k : ℤ, t₁ = t₂ + k * (2 * Real.pi) := by
  have hc : Real.cos t₁ = Real.cos t₂ := by
    have := congrArg (fun v : P => v 0) h; simpa [direction] using this
  have hs : Real.sin t₁ = Real.sin t₂ := by
    have := congrArg (fun v : P => v 1) h; simpa [direction] using this
  have h1 : Real.cos (t₁ - t₂) = Real.cos 0 := by
    rw [Real.cos_sub, Real.cos_zero, hc, hs]; simpa [sq] using Real.cos_sq_add_sin_sq t₂
  rcases Real.cos_eq_cos_iff.mp h1 with ⟨k, hk | hk⟩
  · exact ⟨-k, by push_cast; linarith⟩
  · exact ⟨k, by linarith⟩

lemma periodic_add_int {g : ℝ → ℝ} (hper : ∀ t, g (t + 2 * Real.pi) = g t) (t : ℝ) (k : ℤ) :
    g (t + k * (2 * Real.pi)) = g t := by
  induction k using Int.induction_on with
  | zero => simp
  | succ n ih =>
    have h1 : t + ↑((n : ℤ) + 1) * (2 * Real.pi) = (t + ↑(n : ℤ) * (2 * Real.pi)) + 2 * Real.pi := by
      push_cast; ring
    rw [h1, hper, ih]
  | pred n ih =>
    have h1 : t + ↑(-(n : ℤ) - 1) * (2 * Real.pi) + 2 * Real.pi = t + ↑(-(n : ℤ)) * (2 * Real.pi) := by
      push_cast; ring
    rw [← hper, h1, ih]

lemma periodic_eq_of_direction_eq {g : ℝ → ℝ} (hper : ∀ t, g (t + 2 * Real.pi) = g t)
    {t₁ t₂ : ℝ} (h : direction t₁ = direction t₂) : g t₁ = g t₂ := by
  obtain ⟨k, rfl⟩ := direction_eq_iff_exists_int h
  exact periodic_add_int hper t₂ k

private lemma iteratedDeriv_periodic_shift {f : ℝ → ℝ}
    (hper : ∀ t, f (t + 2 * Real.pi) = f t) (m : ℕ) (t : ℝ) (k : ℤ) :
    iteratedDeriv m f (t + k * (2 * Real.pi)) = iteratedDeriv m f t := by
  have heq : (fun τ => f (τ + k * (2 * Real.pi))) = f :=
    funext fun τ => periodic_add_int hper τ k
  have h1 := congrFun (iteratedDeriv_comp_add_const m f (k * (2 * Real.pi))) t
  rw [heq] at h1; exact h1.symm

lemma direction_add_pi (t : ℝ) : direction (t + Real.pi) = -direction t := by
  ext i; fin_cases i <;> simp [direction, Real.cos_add_pi, Real.sin_add_pi]

lemma direction_add_two_pi (t : ℝ) : direction (t + 2 * Real.pi) = direction t := by
  ext i; fin_cases i <;> simp [direction, Real.cos_add_two_pi, Real.sin_add_two_pi]

lemma direction_add_sub_symm (t s : ℝ) :
    direction (t + s) + direction (t - s) = (2 * Real.cos s) • direction t := by
  ext i; fin_cases i <;>
    simp [direction, Real.cos_add, Real.cos_sub, Real.sin_add, Real.sin_sub] <;> ring

lemma norm_smul_inv_self {x : P} (hx : x ≠ 0) : ‖‖x‖⁻¹ • x‖ = 1 := by
  rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]

/-- Canonical `1`-homogeneous lift of a `2π`-periodic angular function `g : ℝ → ℝ` to `P = ℝ²`. -/
def liftAngular (g : ℝ → ℝ) (x : P) : ℝ :=
  if hx : x = 0 then 0
  else ‖x‖ * g (Classical.choose (exists_direction_of_norm_one (norm_smul_inv_self hx)))

lemma liftAngular_zero (g : ℝ → ℝ) : liftAngular g 0 = 0 := by simp [liftAngular]

lemma liftAngular_smul_direction {g : ℝ → ℝ} (hper : ∀ t, g (t + 2 * Real.pi) = g t)
    {r : ℝ} (hr : 0 ≤ r) (t : ℝ) :
    liftAngular g (r • direction t) = r * g t := by
  rcases hr.eq_or_lt with rfl | hrpos
  · simp [liftAngular]
  · have hne : r • direction t ≠ 0 := smul_ne_zero hrpos.ne' (direction_ne t)
    have hnorm : ‖r • direction t‖ = r := by
      rw [norm_smul, Real.norm_of_nonneg hrpos.le, direction_norm, mul_one]
    have hdir : direction (Classical.choose (exists_direction_of_norm_one (norm_smul_inv_self hne))) =
        direction t := by
      rw [Classical.choose_spec (exists_direction_of_norm_one (norm_smul_inv_self hne)), hnorm,
        smul_smul, inv_mul_cancel₀ hrpos.ne', one_smul]
    unfold liftAngular
    rw [dite_eq_right_of_eq_false (eq_false hne), periodic_eq_of_direction_eq hper hdir, hnorm]

lemma liftAngular_direction {g : ℝ → ℝ} (hper : ∀ t, g (t + 2 * Real.pi) = g t) (t : ℝ) :
    liftAngular g (direction t) = g t := by
  simpa using liftAngular_smul_direction hper zero_le_one t

lemma liftAngular_posHom {g : ℝ → ℝ} (hper : ∀ t, g (t + 2 * Real.pi) = g t) :
    PosHom (liftAngular g) := by
  intro a ha x
  by_cases hx : x = 0
  · simp [hx, liftAngular]
  · obtain ⟨t, ht⟩ := exists_direction_of_norm_one (norm_smul_inv_self hx)
    have hx_eq : x = ‖x‖ • direction t := by
      rw [ht, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hx), one_smul]
    rw [hx_eq, smul_smul, liftAngular_smul_direction hper (mul_nonneg ha (norm_nonneg x)),
      liftAngular_smul_direction hper (norm_nonneg x), mul_assoc]

lemma liftAngular_homogeneous {g : ℝ → ℝ} (hperπ : ∀ t, g (t + Real.pi) = g t) :
    Homogeneous (liftAngular g) := by
  have hper : ∀ t, g (t + 2 * Real.pi) = g t := fun t => by
    have : t + 2 * Real.pi = (t + Real.pi) + Real.pi := by ring
    rw [this, hperπ, hperπ]
  intro a x
  by_cases hx : x = 0
  · simp [hx, liftAngular]
  · obtain ⟨t, ht⟩ := exists_direction_of_norm_one (norm_smul_inv_self hx)
    have hx_eq : x = ‖x‖ • direction t := by
      rw [ht, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hx), one_smul]
    rcases le_total 0 a with ha | ha
    · rw [Real.norm_of_nonneg ha]; exact liftAngular_posHom hper a ha x
    · rw [Real.norm_of_nonpos ha]
      have hax : a • x = ((-a) * ‖x‖) • direction (t + Real.pi) := by
        rw [direction_add_pi, smul_neg, ← neg_smul]
        conv_lhs => rw [hx_eq]
        rw [smul_smul]; congr 1; ring
      have hx_val : liftAngular g x = ‖x‖ * g t := by
        conv_lhs => rw [hx_eq]
        exact liftAngular_smul_direction hper (norm_nonneg x) t
      rw [hax, liftAngular_smul_direction hper (mul_nonneg (neg_nonneg.mpr ha) (norm_nonneg x)),
        hperπ, hx_val, mul_assoc]

lemma direction_add_arctan {t₀ : ℝ} {x : P} (hu : 0 < inner ℝ (direction t₀) x) :
    direction (t₀ + Real.arctan (inner ℝ (rot90 (direction t₀)) x / inner ℝ (direction t₀) x)) =
      ‖x‖⁻¹ • x := by
  set u := inner ℝ (direction t₀) x
  set v := inner ℝ (rot90 (direction t₀)) x
  have hx_dec : x = u • direction t₀ + v • rot90 (direction t₀) := direction_decomp t₀ x
  have hsq : ‖x‖ ^ 2 = u ^ 2 + v ^ 2 := by
    simp only [u, v, direction, rot90_apply, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
      EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    linear_combination (x 0 ^ 2 + x 1 ^ 2) * (Real.cos_sq_add_sin_sq t₀).symm
  have hnorm_pos : 0 < ‖x‖ := by
    have : 0 < ‖x‖ ^ 2 := by rw [hsq]; nlinarith
    exact lt_of_le_of_ne (norm_nonneg x) (fun h => by rw [← h] at this; norm_num at this)
  have hsqrt : Real.sqrt (1 + (v / u) ^ 2) = ‖x‖ / u := by
    rw [Real.sqrt_eq_iff_mul_self_eq (by positivity) (div_nonneg hnorm_pos.le hu.le)]
    field_simp [hu.ne']; linarith [hsq]
  have hcos : Real.cos (Real.arctan (v / u)) = u / ‖x‖ := by
    rw [Real.cos_arctan, hsqrt]; field_simp [hu.ne', hnorm_pos.ne']
  have hsin : Real.sin (Real.arctan (v / u)) = v / ‖x‖ := by
    rw [Real.sin_arctan, hsqrt]; field_simp [hu.ne', hnorm_pos.ne']
  ext i; fin_cases i
  · have hx0 : x 0 = u * Real.cos t₀ - v * Real.sin t₀ := by
      have h := congrArg (fun w : P => w 0) hx_dec
      simp [rot90_apply, direction] at h; linarith
    change Real.cos (t₀ + Real.arctan (v / u)) = ‖x‖⁻¹ * x 0
    rw [Real.cos_add, hcos, hsin, hx0]; field_simp [hnorm_pos.ne']
  · have hx1 : x 1 = u * Real.sin t₀ + v * Real.cos t₀ := by
      have h := congrArg (fun w : P => w 1) hx_dec
      simp [rot90_apply, direction] at h; linarith
    change Real.sin (t₀ + Real.arctan (v / u)) = ‖x‖⁻¹ * x 1
    rw [Real.sin_add, hcos, hsin, hx1]; field_simp [hnorm_pos.ne']

lemma liftAngular_smooth {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g)
    (hper : ∀ t, g (t + 2 * Real.pi) = g t) {x₀ : P} (hx₀ : x₀ ≠ 0) :
    ContDiffAt ℝ ∞ (liftAngular g) x₀ := by
  obtain ⟨t₀, ht₀⟩ := exists_direction_of_norm_one (norm_smul_inv_self hx₀)
  let u : P → ℝ := fun x => inner ℝ (direction t₀) x
  let v : P → ℝ := fun x => inner ℝ (rot90 (direction t₀)) x
  have hu0 : 0 < u x₀ := by
    have hx_eq : x₀ = ‖x₀‖ • direction t₀ := by
      rw [ht₀, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hx₀), one_smul]
    dsimp only [u]; conv_rhs => rw [hx_eq]
    rw [inner_smul_right, real_inner_self_eq_norm_sq, direction_norm]
    simpa using norm_pos_iff.mpr hx₀
  have hev : liftAngular g =ᶠ[𝓝 x₀] fun x => ‖x‖ * g (t₀ + Real.arctan (v x / u x)) := by
    have hu_cont : Continuous u := (innerSL ℝ (direction t₀)).continuous
    filter_upwards [hu_cont.continuousAt.eventually (lt_mem_nhds hu0),
      isOpen_ne.mem_nhds hx₀] with x hux hxne
    have hdir := direction_add_arctan hux
    have hx_eq : x = ‖x‖ • direction (t₀ + Real.arctan (v x / u x)) := by
      rw [hdir, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hxne), one_smul]
    conv_lhs => rw [hx_eq]
    exact liftAngular_smul_direction hper (norm_nonneg x) _
  refine ContDiffAt.congr_of_eventuallyEq ?_ hev
  have hu_sm : ContDiffAt ℝ ∞ u x₀ := (innerSL ℝ (direction t₀)).contDiff.contDiffAt
  have hv_sm : ContDiffAt ℝ ∞ v x₀ := (innerSL ℝ (rot90 (direction t₀))).contDiff.contDiffAt
  have hnorm_sm : ContDiffAt ℝ ∞ (fun x : P => ‖x‖) x₀ := contDiffAt_norm ℝ hx₀
  have harg_sm : ContDiffAt ℝ ∞ (fun x : P => t₀ + Real.arctan (v x / u x)) x₀ :=
    contDiffAt_const.add (Real.contDiff_arctan.contDiffAt.comp x₀ (hv_sm.div hu_sm hu0.ne'))
  exact hnorm_sm.mul (hg.contDiffAt.comp x₀ harg_sm)

/-! ### Part 2: Smooth `2π`-periodic spherical-cap cutoff `angCutoff` -/

/-- Smooth `2π`-periodic bump supported in `{t | ‖direction t - N‖ < r}` and equal to `1`
on `{t | ‖direction t - N‖ ≤ r / 2}` (when `‖N‖ = 1` and `r > 0`). -/
def angCutoff (N : P) (r : ℝ) (t : ℝ) : ℝ :=
  Real.smoothTransition (2 - 2 * (2 - 2 * inner ℝ (direction t) N) / r ^ 2)

lemma angCutoff_smooth (N : P) (r : ℝ) : ContDiff ℝ ∞ (angCutoff N r) := by
  have hin : ContDiff ℝ ∞ (fun t => inner ℝ (direction t) N) := by
    have : (fun t => inner ℝ (direction t) N) = (innerSL ℝ N) ∘ direction := by
      funext t; exact real_inner_comm _ _
    rw [this]; exact (innerSL ℝ N).contDiff.comp direction_contDiff
  unfold angCutoff
  exact Real.smoothTransition.contDiff.comp
    (contDiff_const.sub ((contDiff_const.mul (contDiff_const.sub (contDiff_const.mul hin))).div_const _))

lemma angCutoff_periodic (N : P) (r t : ℝ) : angCutoff N r (t + 2 * Real.pi) = angCutoff N r t := by
  simp [angCutoff, direction_add_two_pi]

lemma angCutoff_neg_add_pi (N : P) (r t : ℝ) : angCutoff (-N) r (t + Real.pi) = angCutoff N r t := by
  simp [angCutoff, direction_add_pi, inner_neg_left, inner_neg_right]

lemma angCutoff_nonneg (N : P) (r t : ℝ) : 0 ≤ angCutoff N r t :=
  Real.smoothTransition.nonneg _

lemma angCutoff_le_one (N : P) (r t : ℝ) : angCutoff N r t ≤ 1 :=
  Real.smoothTransition.le_one _

lemma norm_sub_direction_sq {N : P} (hN : ‖N‖ = 1) (t : ℝ) :
    ‖direction t - N‖ ^ 2 = 2 - 2 * inner ℝ (direction t) N := by
  rw [norm_sub_sq_real, direction_norm, hN]; ring

lemma angCutoff_one {N : P} (hN : ‖N‖ = 1) {r : ℝ} (hr : 0 < r) {t : ℝ}
    (ht : ‖direction t - N‖ ≤ r / 2) : angCutoff N r t = 1 := by
  unfold angCutoff
  rw [← norm_sub_direction_sq hN t]
  apply Real.smoothTransition.one_of_one_le
  have hsq : ‖direction t - N‖ ^ 2 ≤ r ^ 2 / 4 := by
    have := sq_le_sq' (by linarith [norm_nonneg (direction t - N)]) ht
    nlinarith
  have hr2 : 0 < r ^ 2 := sq_pos_of_pos hr
  have hdiv : 2 * ‖direction t - N‖ ^ 2 / r ^ 2 ≤ 1 := by
    rw [div_le_iff₀ hr2]; linarith
  linarith

lemma angCutoff_zero {N : P} (hN : ‖N‖ = 1) {r : ℝ} (hr : 0 < r) {t : ℝ}
    (ht : r ≤ ‖direction t - N‖) : angCutoff N r t = 0 := by
  unfold angCutoff
  rw [← norm_sub_direction_sq hN t]
  apply Real.smoothTransition.zero_of_nonpos
  have hsq : r ^ 2 ≤ ‖direction t - N‖ ^ 2 :=
    sq_le_sq' (by linarith [norm_nonneg (direction t - N)]) ht
  have hr2 : 0 < r ^ 2 := sq_pos_of_pos hr
  rw [sub_nonpos, le_div_iff₀ hr2]
  linarith

/-! ### Part 3: 1D smooth periodic mollifier, convexity (`h + h'' ≥ 0`), and uniform `C^2` convergence -/

def mollRaw (ε s : ℝ) : ℝ := bumpChi (s / ε)
def mollMass (ε : ℝ) : ℝ := ∫ s in (-ε)..ε, mollRaw ε s
def mollKernel (ε s : ℝ) : ℝ := (mollMass ε)⁻¹ * mollRaw ε s

lemma mollRaw_nonneg (ε s : ℝ) : 0 ≤ mollRaw ε s :=
  Real.smoothTransition.nonneg _

lemma mollRaw_smooth {ε : ℝ} : ContDiff ℝ ∞ (mollRaw ε) :=
  bumpChi_smooth.comp (contDiff_id.div_const ε)

lemma mollRaw_zero_of_ge {ε s : ℝ} (hε : 0 < ε) (hs : ε ≤ |s|) : mollRaw ε s = 0 := by
  apply bumpChi_zero
  rw [abs_div, abs_of_pos hε, one_le_div hε]
  exact hs

lemma mollMass_pos {ε : ℝ} (hε : 0 < ε) : 0 < mollMass ε := by
  unfold mollMass
  have hcont : Continuous (mollRaw ε) := mollRaw_smooth.continuous
  have hsplit1 : ∫ s in (-ε)..ε, mollRaw ε s =
      (∫ s in (-ε)..(-ε / 2), mollRaw ε s) + ∫ s in (-ε / 2)..ε, mollRaw ε s :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)).symm
  have hsplit2 : ∫ s in (-ε / 2)..ε, mollRaw ε s =
      (∫ s in (-ε / 2)..(ε / 2), mollRaw ε s) + ∫ s in (ε / 2)..ε, mollRaw ε s :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)).symm
  have h1 : 0 ≤ ∫ s in (-ε)..(-ε / 2), mollRaw ε s :=
    intervalIntegral.integral_nonneg (by linarith) (fun s _ => mollRaw_nonneg ε s)
  have h3 : 0 ≤ ∫ s in (ε / 2)..ε, mollRaw ε s :=
    intervalIntegral.integral_nonneg (by linarith) (fun s _ => mollRaw_nonneg ε s)
  have h2 : ∫ s in (-ε / 2)..(ε / 2), mollRaw ε s = ε := by
    have heq : EqOn (mollRaw ε) (fun _ => (1 : ℝ)) (uIcc (-ε / 2) (ε / 2)) := by
      intro s hs
      rw [Set.uIcc_of_le (by linarith)] at hs
      apply bumpChi_one
      rw [abs_div, abs_of_pos hε, div_le_iff₀ hε]
      rw [abs_le]; constructor <;> linarith [hs.1, hs.2]
    rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_const, smul_eq_mul, mul_one]
    ring
  linarith

lemma mollKernel_nonneg {ε : ℝ} (hε : 0 < ε) (s : ℝ) : 0 ≤ mollKernel ε s :=
  mul_nonneg (inv_pos.mpr (mollMass_pos hε)).le (mollRaw_nonneg ε s)

lemma mollKernel_smooth (ε : ℝ) : ContDiff ℝ ∞ (mollKernel ε) :=
  contDiff_const.mul mollRaw_smooth

lemma mollKernel_zero_of_ge {ε s : ℝ} (hε : 0 < ε) (hs : ε ≤ |s|) : mollKernel ε s = 0 := by
  simp [mollKernel, mollRaw_zero_of_ge hε hs]

lemma mollKernel_integral_one {ε : ℝ} (hε : 0 < ε) :
    ∫ s in (-ε)..ε, mollKernel ε s = 1 := by
  unfold mollKernel
  rw [intervalIntegral.integral_const_mul]
  exact inv_mul_cancel₀ (mollMass_pos hε).ne'

/-- Periodic 1D mollification `h_ε(t) = ∫_{-ε}^ε g(t - s) φ_ε(s) ds`. -/
def mollify (g : ℝ → ℝ) (ε t : ℝ) : ℝ :=
  ∫ s in (-ε)..ε, g (t - s) * mollKernel ε s

lemma mollify_periodic {g : ℝ → ℝ} {p : ℝ} (hper : ∀ t, g (t + p) = g t) (ε t : ℝ) :
    mollify g ε (t + p) = mollify g ε t := by
  unfold mollify
  congr 1; ext s; rw [show t + p - s = (t - s) + p by ring, hper]

lemma mollify_nonneg {g : ℝ → ℝ} (hg : ∀ t, 0 ≤ g t) {ε : ℝ} (hε : 0 < ε) (t : ℝ) :
    0 ≤ mollify g ε t :=
  intervalIntegral.integral_nonneg (by linarith) fun s _ =>
    mul_nonneg (hg _) (mollKernel_nonneg hε s)

/-- Differentiating `t ↦ ∫ u in a..b, g u * ψ (t - u)` under the integral sign for continuous `g`
and smooth `ψ`. -/
private lemma hasDerivAt_conv_fixed {g ψ : ℝ → ℝ} (hg : Continuous g) (hψ : ContDiff ℝ ∞ ψ)
    {a b : ℝ} (hab : a ≤ b) (t₀ : ℝ) :
    HasDerivAt (fun t => ∫ u in a..b, g u * ψ (t - u))
      (∫ u in a..b, g u * deriv ψ (t₀ - u)) t₀ := by
  have heq : (fun t => ∫ u in a..b, g u * ψ (t - u)) =
      fun t => ∫ u in Ioc a b, g u * ψ (t - u) := by
    funext t; exact intervalIntegral.integral_of_le hab
  rw [heq, intervalIntegral.integral_of_le hab]
  let μ : Measure ℝ := volume.restrict (Ioc a b)
  have hcomp_g : ContinuousOn (fun u => |g u|) (Icc a b) := (continuous_abs.comp hg).continuousOn
  obtain ⟨Mg, hMg⟩ := isCompact_Icc.exists_bound_of_continuousOn hcomp_g
  have hψ' : Continuous (deriv ψ) := (contDiff_deriv_infty hψ).continuous
  let S_prod : Set (ℝ × ℝ) := Icc (t₀ - 1) (t₀ + 1) ×ˢ Icc a b
  have hS_comp : IsCompact S_prod := isCompact_Icc.prod isCompact_Icc
  obtain ⟨Mψ, hMψ⟩ := hS_comp.exists_bound_of_continuousOn
    ((hψ'.comp (continuous_fst.sub continuous_snd)).continuousOn)
  let M : ℝ := (max Mg 0) * (max Mψ 0)
  have hres := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := μ) (x₀ := t₀) (s := Ioo (t₀ - 1) (t₀ + 1))
    (F := fun t u => g u * ψ (t - u))
    (F' := fun t u => g u * deriv ψ (t - u))
    (bound := fun _ => M)
    (Ioo_mem_nhds (by linarith) (by linarith))
    (Eventually.of_forall fun t =>
      (hg.mul (hψ.continuous.comp (continuous_const.sub continuous_id))).aestronglyMeasurable)
    ((hg.mul (hψ.continuous.comp (continuous_const.sub continuous_id))).continuousOn.integrableOn_Icc.mono_set
      Ioc_subset_Icc_self)
    ((hg.mul (hψ'.comp (continuous_const.sub continuous_id))).aestronglyMeasurable)
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu t ht
      have hu_cc : u ∈ Icc a b := Ioc_subset_Icc_self hu
      have ht_cc : t ∈ Icc (t₀ - 1) (t₀ + 1) := Ioo_subset_Icc_self ht
      have h1 : ‖g u‖ ≤ max Mg 0 := by
        have := hMg u hu_cc; rw [Real.norm_eq_abs, abs_abs] at this
        rw [Real.norm_eq_abs]; exact this.trans (le_max_left _ _)
      have h2 : ‖deriv ψ (t - u)‖ ≤ max Mψ 0 :=
        (hMψ (t, u) ⟨ht_cc, hu_cc⟩).trans (le_max_left _ _)
      rw [norm_mul]
      exact mul_le_mul h1 h2 (norm_nonneg _) (le_max_right _ _))
    (integrableOn_const (hs := measure_Ioc_lt_top.ne))
    (by
      filter_upwards with u t _
      have hd1 : HasDerivAt (fun x => x - u) 1 t := (hasDerivAt_id t).sub_const u
      have hd2 : HasDerivAt (fun x => ψ (x - u)) (deriv ψ (t - u) * 1) t :=
        ((hψ.differentiable (by simp) (t - u)).hasDerivAt).comp t hd1
      simpa using hd2.const_mul (g u))
  exact hres.2

private lemma contDiff_conv_fixed {g ψ : ℝ → ℝ} (hg : Continuous g) (hψ : ContDiff ℝ ∞ ψ)
    {a b : ℝ} (hab : a ≤ b) :
    ContDiff ℝ ∞ (fun t => ∫ u in a..b, g u * ψ (t - u)) := by
  rw [contDiff_infty_iff_deriv]
  have step : ∀ (n : ℕ) (φ : ℝ → ℝ), ContDiff ℝ ∞ φ →
      ContDiff ℝ ((n : ℕ∞) : WithTop ℕ∞) (fun t => ∫ u in a..b, g u * φ (t - u)) := by
    intro n
    induction n with
    | zero =>
      intro φ hφ
      rw [Nat.cast_zero, WithTop.coe_zero, contDiff_zero]
      exact continuous_iff_continuousAt.mpr fun t => (hasDerivAt_conv_fixed hg hφ hab t).continuousAt
    | succ n ih =>
      intro φ hφ
      have hcast : (((n + 1 : ℕ) : ℕ∞) : WithTop ℕ∞) = ((n : ℕ∞) : WithTop ℕ∞) + 1 := by norm_cast
      rw [hcast, contDiff_succ_iff_deriv]
      refine ⟨fun t => (hasDerivAt_conv_fixed hg hφ hab t).differentiableAt, ?_⟩
      have hdeq : deriv (fun t => ∫ u in a..b, g u * φ (t - u)) =
          fun t => ∫ u in a..b, g u * deriv φ (t - u) := by
        funext t; exact (hasDerivAt_conv_fixed hg hφ hab t).deriv
      rw [hdeq]
      exact ⟨fun h => absurd h (by simp), ih (deriv φ) (contDiff_deriv_infty hφ)⟩
  refine ⟨fun t => (hasDerivAt_conv_fixed hg hψ hab t).differentiableAt, ?_⟩
  rw [contDiff_infty]
  intro n
  have hdeq : deriv (fun t => ∫ u in a..b, g u * ψ (t - u)) =
      fun t => ∫ u in a..b, g u * deriv ψ (t - u) := by
    funext t; exact (hasDerivAt_conv_fixed hg hψ hab t).deriv
  rw [hdeq]
  exact step n (deriv ψ) (contDiff_deriv_infty hψ)

lemma mollify_smooth {g : ℝ → ℝ} (hg : Continuous g) {ε : ℝ} (hε : 0 < ε) :
    ContDiff ℝ ∞ (mollify g ε) := by
  rw [contDiff_iff_contDiffAt]
  intro t₀
  have hsm := (contDiff_conv_fixed hg (mollKernel_smooth ε) (a := t₀ - 2 * ε) (b := t₀ + 2 * ε)
    (by linarith)).contDiffAt (x := t₀)
  refine hsm.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds (a := t₀ - ε) (b := t₀ + ε) (by linarith) (by linarith)] with t ht
  unfold mollify
  have hsub := intervalIntegral.integral_comp_sub_left (fun u => g u * mollKernel ε (t - u)) t (a := -ε) (b := ε)
  -- `∫ s in (-ε)..ε, g (t - s) * mollKernel ε (t - (t - s)) = ∫ u in (t - ε)..(t + ε), g u * mollKernel ε (t - u)`
  have hsimp : (fun s => g (t - s) * mollKernel ε s) =
      fun s => g (t - s) * mollKernel ε (t - (t - s)) := by funext s; ring_nf
  rw [hsimp, hsub, show t - -ε = t + ε by ring]
  have hcont : Continuous (fun u => g u * mollKernel ε (t - u)) :=
    hg.mul ((mollKernel_smooth ε).continuous.comp (continuous_const.sub continuous_id))
  have h1 : ∫ u in (t₀ - 2 * ε)..(t - ε), g u * mollKernel ε (t - u) = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun u hu => ?_, intervalIntegral.integral_zero]
    rw [Set.uIcc_of_le (by linarith [ht.1])] at hu
    dsimp only; rw [mollKernel_zero_of_ge hε (by rw [abs_of_nonneg (by linarith [hu.2])]; linarith [hu.2]), mul_zero]
  have h2 : ∫ u in (t + ε)..(t₀ + 2 * ε), g u * mollKernel ε (t - u) = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun u hu => ?_, intervalIntegral.integral_zero]
    rw [Set.uIcc_of_le (by linarith [ht.2])] at hu
    dsimp only; rw [mollKernel_zero_of_ge hε (by rw [abs_of_nonpos (by linarith [hu.1])]; linarith [hu.1]), mul_zero]
  have hs1 := intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (μ := volume) (t₀ - 2 * ε) (t - ε))
    (hcont.intervalIntegrable (μ := volume) (t - ε) (t + ε))
  have hs2 := intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (μ := volume) (t₀ - 2 * ε) (t + ε))
    (hcont.intervalIntegrable (μ := volume) (t + ε) (t₀ + 2 * ε))
  linarith

/-- Symmetric second-difference limit for any smooth function `f : ℝ → ℝ`. -/
private lemma tendsto_symm_second_diff {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (t : ℝ) :
    Tendsto (fun s : ℝ => (f (t + s) - 2 * f t + f (t - s)) / s ^ 2)
      (𝓝[>] (0 : ℝ)) (𝓝 (iteratedDeriv 2 f t)) := by
  have hd1 : ∀ x, HasDerivAt f (deriv f x) x := fun x => (hf.differentiable (by simp) x).hasDerivAt
  have hd2 : HasDerivAt (deriv f) (iteratedDeriv 2 f t) t := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    exact ((contDiff_deriv_infty hf).differentiable (by simp) t).hasDerivAt
  -- By Cauchy MVT on `[0, s]`, `(f(t+s)+f(t-s)-2f(t)) / s^2 = (f'(t+c) - f'(t-c)) / (2*c)` for some `c ∈ (0, s)`.
  have hq : Tendsto (fun c : ℝ => (deriv f (t + c) - deriv f (t - c)) / (2 * c))
      (𝓝[>] (0 : ℝ)) (𝓝 (iteratedDeriv 2 f t)) := by
    have hpos : Tendsto (fun c : ℝ => (deriv f (t + c) - deriv f t) / c)
        (𝓝[>] (0 : ℝ)) (𝓝 (iteratedDeriv 2 f t)) := by
      have hle : 𝓝[>] (0 : ℝ) ≤ 𝓝[≠] (0 : ℝ) := nhdsWithin_mono 0 fun x hx => ne_of_gt hx
      simpa [div_eq_inv_mul] using (hasDerivAt_iff_tendsto_slope_zero.mp hd2).mono_left hle
    have hneg : Tendsto (fun c : ℝ => (deriv f t - deriv f (t - c)) / c)
        (𝓝[>] (0 : ℝ)) (𝓝 (iteratedDeriv 2 f t)) := by
      have h0 := hasDerivAt_iff_tendsto_slope_zero.mp hd2
      have hmap : Tendsto (fun c : ℝ => -c) (𝓝[>] (0 : ℝ)) (𝓝[≠] (0 : ℝ)) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨by simpa [neg_zero] using (continuous_neg.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
        filter_upwards [self_mem_nhdsWithin] with c hc; exact neg_ne_zero.mpr (ne_of_gt hc)
      have hcomp := h0.comp hmap
      refine hcomp.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with c hc
      dsimp only [Function.comp_apply]
      rw [smul_eq_mul, ← sub_eq_add_neg]; field_simp [ne_of_gt hc]; ring
    have havg := (hpos.add hneg).div_const 2
    rw [show (iteratedDeriv 2 f t + iteratedDeriv 2 f t) / 2 = iteratedDeriv 2 f t by ring] at havg
    refine havg.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with c hc
    field_simp [ne_of_gt hc]; ring
  rw [Metric.tendsto_nhds] at hq ⊢
  intro δ hδ
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhdsWithin_iff.mp (hq δ hδ)
  filter_upwards [Ioo_mem_nhdsGT hr] with s ⟨hs0, hsr⟩
  let φ : ℝ → ℝ := fun x => f (t + x) + f (t - x) - 2 * f t
  let ψ : ℝ → ℝ := fun x => x ^ 2
  have hφd : ∀ x, HasDerivAt φ (deriv f (t + x) - deriv f (t - x)) x := fun x => by
    have h1 : HasDerivAt (fun y => f (t + y)) (deriv f (t + x) * 1) x :=
      (hd1 (t + x)).comp x ((hasDerivAt_id x).const_add t)
    have h2 : HasDerivAt (fun y => f (t - y)) (deriv f (t - x) * (-1)) x :=
      (hd1 (t - x)).comp x ((hasDerivAt_id x).const_sub t)
    have h3 : HasDerivAt (fun y => f (t + y) + f (t - y) - 2 * f t)
        (deriv f (t + x) * 1 + deriv f (t - x) * (-1) - 0) x :=
      (h1.fun_add h2).fun_sub (hasDerivAt_const x (2 * f t))
    simpa [φ, ← sub_eq_add_neg] using h3
  have hψd : ∀ x, HasDerivAt ψ (2 * x) x := fun x => by simpa [ψ] using hasDerivAt_pow 2 x
  obtain ⟨c, ⟨hc0, hcs⟩, hcmvt⟩ := exists_ratio_hasDerivAt_eq_ratio_slope φ _ hs0
    (fun x _ => (hφd x).continuousAt.continuousWithinAt) (fun x _ => hφd x)
    ψ _ (fun x _ => (hψd x).continuousAt.continuousWithinAt) (fun x _ => hψd x)
  have heq : (f (t + s) - 2 * f t + f (t - s)) / s ^ 2 = (deriv f (t + c) - deriv f (t - c)) / (2 * c) := by
    have hφ0 : φ 0 = 0 := by simp [φ]; ring
    have hψ0 : ψ 0 = 0 := by simp [ψ]
    rw [hφ0, hψ0, sub_zero, sub_zero] at hcmvt
    have hc_ne : 2 * c ≠ 0 := by linarith
    have hs_ne : s ^ 2 ≠ 0 := pow_ne_zero 2 hs0.ne'
    rw [div_eq_div_iff hs_ne hc_ne]
    dsimp only [φ, ψ] at hcmvt
    linarith
  rw [heq]
  exact hball ⟨by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hc0]; linarith, hc0⟩

/-- Elementary convexity transfer: if `g` is continuous and satisfies the support-function
mid-angle inequality `2 cos s * g t ≤ g (t + s) + g (t - s)` for `|s| < π/2`, then its
mollification `h_ε = mollify g ε` satisfies `0 ≤ h_ε t + h_ε'' t` everywhere! -/
lemma mollify_curv_nonneg {g : ℝ → ℝ} (hg : Continuous g)
    (hconv : ∀ t s : ℝ, |s| < Real.pi / 2 → 2 * Real.cos s * g t ≤ g (t + s) + g (t - s))
    {ε : ℝ} (hε : 0 < ε) (t : ℝ) :
    0 ≤ mollify g ε t + iteratedDeriv 2 (mollify g ε) t := by
  have hsm := mollify_smooth hg hε
  have hineq : ∀ s : ℝ, 0 < s → s < Real.pi / 2 →
      0 ≤ (mollify g ε (t + s) - 2 * mollify g ε t + mollify g ε (t - s)) / s ^ 2 +
        (2 * (1 - Real.cos s) / s ^ 2) * mollify g ε t := by
    intro s hs0 hsπ
    have hstep : 2 * Real.cos s * mollify g ε t ≤ mollify g ε (t + s) + mollify g ε (t - s) := by
      unfold mollify
      have hint (τ : ℝ) : IntervalIntegrable (fun u => g (τ - u) * mollKernel ε u) volume (-ε) ε :=
        ((hg.comp (continuous_const.sub continuous_id)).mul (mollKernel_smooth ε).continuous).intervalIntegrable _ _
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add (hint (t + s)) (hint (t - s))]
      apply intervalIntegral.integral_mono_on (by linarith) ((hint t).const_mul _) ((hint (t + s)).add (hint (t - s)))
      intro u _
      have h1 := hconv (t - u) s (by rw [abs_of_pos hs0]; exact hsπ)
      have hpos := mollKernel_nonneg hε u
      have hsub1 : t - u + s = t + s - u := by ring
      have hsub2 : t - u - s = t - s - u := by ring
      rw [hsub1, hsub2] at h1
      nlinarith
    have hnum : 0 ≤ (mollify g ε (t + s) - 2 * mollify g ε t + mollify g ε (t - s)) +
        2 * (1 - Real.cos s) * mollify g ε t := by linarith
    have hs2 : 0 < s ^ 2 := sq_pos_of_pos hs0
    have hdiv := div_nonneg hnum hs2.le
    convert hdiv using 1; field_simp [hs2.ne']
  have hcos_lim : Tendsto (fun s : ℝ => 2 * (1 - Real.cos s) / s ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    have h1 := tendsto_symm_second_diff Real.contDiff_cos 0
    have hval : iteratedDeriv 2 Real.cos 0 = -1 := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
      have hcos' : deriv Real.cos = fun x => -Real.sin x := by funext x; exact (Real.hasDerivAt_cos x).deriv
      rw [hcos']
      have hsin' : HasDerivAt (fun x => -Real.sin x) (-Real.cos 0) 0 := (Real.hasDerivAt_sin 0).neg
      rw [hsin'.deriv, Real.cos_zero]
    rw [hval] at h1
    have h2 := h1.neg
    rw [neg_neg] at h2
    refine h2.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s _
    simp only [zero_add, zero_sub, Real.cos_neg, Real.cos_zero]
    ring
  have htot := (tendsto_symm_second_diff hsm t).add (hcos_lim.mul_const (mollify g ε t))
  rw [one_mul, add_comm] at htot
  exact ge_of_tendsto htot (by filter_upwards [Ioo_mem_nhdsGT (half_pos Real.pi_pos)] with s hs; exact hineq s hs.1 hs.2)

/-- Uniform `C^2` approximation of a local smooth function `h` on `[a, b]` by `mollify g ε`
whenever `g` agrees with `h` on `[a - δ, b + δ]`. -/
lemma mollify_uniform_c2_close {g h : ℝ → ℝ} (_hg : Continuous g) {a b δ : ℝ} (_hab : a ≤ b)
    (hδ : 0 < δ) (hh : ContDiffOn ℝ ∞ h (Icc (a - δ) (b + δ)))
    (hagree : ∀ t ∈ Icc (a - δ) (b + δ), g t = h t) {η : ℝ} (hη : 0 < η) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ < δ / 2 ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      ∀ t ∈ Icc a b, ∀ k : Fin 3,
        |iteratedDeriv k.val (mollify g ε) t - iteratedDeriv k.val h t| < η := by
  -- Use a smooth global extension of `h`? Better: differentiate `∫_{-ε}^ε h(t - s) φ_ε(s) ds` directly!
  have hIoo_sub : Ioo (a - δ) (b + δ) ⊆ Icc (a - δ) (b + δ) := Ioo_subset_Icc_self
  have hsm_at : ∀ x ∈ Ioo (a - δ) (b + δ), ContDiffAt ℝ ∞ h x := fun x hx =>
    hh.contDiffAt (Icc_mem_nhds hx.1 hx.2)
  -- `iteratedDeriv k h` is continuous on the compact `[a - δ/2, b + δ/2]`, hence uniformly continuous!
  have hcont_k (k : Fin 3) : ContinuousOn (iteratedDeriv k.val h) (Icc (a - δ / 2) (b + δ / 2)) := by
    intro x hx
    have hx_oo : x ∈ Ioo (a - δ) (b + δ) := ⟨by linarith [hx.1], by linarith [hx.2]⟩
    exact (contDiffAt_iteratedDeriv' (hsm_at x hx_oo) k.val).continuousAt.continuousWithinAt
  have huc (k : Fin 3) : ∃ r > 0, ∀ x ∈ Icc (a - δ / 2) (b + δ / 2), ∀ y ∈ Icc (a - δ / 2) (b + δ / 2),
      |x - y| < r → |iteratedDeriv k.val h x - iteratedDeriv k.val h y| < η := by
    have h1 := isCompact_Icc.uniformContinuousOn_of_continuous (hcont_k k)
    rw [Metric.uniformContinuousOn_iff] at h1
    obtain ⟨r, hr, hball⟩ := h1 η hη
    exact ⟨r, hr, fun x hx y hy hxy => by simpa [Real.dist_eq] using hball x hx y hy (by simpa [Real.dist_eq] using hxy)⟩
  choose r hr_pos hr_uc using huc
  let ε₀ : ℝ := min (δ / 4) (min (r 0) (min (r 1) (r 2)))
  have hε₀_pos : 0 < ε₀ := lt_min (by positivity) (lt_min (hr_pos 0) (lt_min (hr_pos 1) (hr_pos 2)))
  have hε₀_lt : ε₀ < δ / 2 := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  refine ⟨ε₀, hε₀_pos, hε₀_lt, fun ε hε hε_lt t ht k => ?_⟩
  have hε_d4 : ε < δ / 4 := lt_of_lt_of_le hε_lt (min_le_left _ _)
  -- First show `iteratedDeriv k (mollify g ε) t = ∫ s in (-ε)..ε, iteratedDeriv k h (t - s) * mollKernel ε s`!
  have hderiv_rep (m : ℕ) (hm : m ≤ 2) :
      ∀ τ ∈ Ioo (a - δ / 4) (b + δ / 4),
        iteratedDeriv m (mollify g ε) τ =
          ∫ s in (-ε)..ε, iteratedDeriv m h (τ - s) * mollKernel ε s := by
    induction m with
    | zero =>
      intro τ hτ
      simp only [iteratedDeriv_zero, mollify]
      apply intervalIntegral.integral_congr
      intro s hs
      rw [Set.uIcc_of_le (by linarith)] at hs
      dsimp only; rw [hagree (τ - s) ⟨by linarith [hτ.1, hs.2], by linarith [hτ.2, hs.1]⟩]
    | succ m ih =>
      intro τ hτ
      have hτ_nhds : Ioo (a - δ / 4) (b + δ / 4) ∈ 𝓝 τ := Ioo_mem_nhds hτ.1 hτ.2
      have hev : iteratedDeriv m (mollify g ε) =ᶠ[𝓝 τ]
          fun x => ∫ s in (-ε)..ε, iteratedDeriv m h (x - s) * mollKernel ε s :=
        Filter.eventually_of_mem hτ_nhds fun x hx => ih (by omega) x hx
      rw [iteratedDeriv_succ, hev.deriv_eq]
      -- Differentiate `x ↦ ∫ s in (-ε)..ε, iteratedDeriv m h (x - s) * mollKernel ε s` at `τ`!
      have hbox : ∃ ρ > 0, Icc (τ - ρ) (τ + ρ) ⊆ Ioo (a - δ / 4) (b + δ / 4) := by
        let ρ := min (τ - (a - δ / 4)) ((b + δ / 4) - τ) / 2
        have hρ_pos : 0 < ρ := half_pos (lt_min (sub_pos.mpr hτ.1) (sub_pos.mpr hτ.2))
        refine ⟨ρ, hρ_pos, fun x hx => ⟨?_, ?_⟩⟩
        · have h1 := min_le_left (τ - (a - δ / 4)) ((b + δ / 4) - τ); dsimp only [ρ] at hx; linarith [hx.1, hτ.1]
        · have h2 := min_le_right (τ - (a - δ / 4)) ((b + δ / 4) - τ); dsimp only [ρ] at hx; linarith [hx.2, hτ.2]
      obtain ⟨ρ, hρ, hρ_sub⟩ := hbox
      have heq_Ioc : (fun x => ∫ s in (-ε)..ε, iteratedDeriv m h (x - s) * mollKernel ε s) =
          fun x => ∫ s in Ioc (-ε) ε, iteratedDeriv m h (x - s) * mollKernel ε s := by
        funext x; exact intervalIntegral.integral_of_le (by linarith)
      rw [heq_Ioc, intervalIntegral.integral_of_le (by linarith)]
      have hS_sub : ∀ x ∈ Icc (τ - ρ) (τ + ρ), ∀ s ∈ Icc (-ε) ε, x - s ∈ Icc (a - δ / 2) (b + δ / 2) := by
        intro x hx s hs
        have hx' := hρ_sub hx
        exact ⟨by linarith [hx'.1, hs.2], by linarith [hx'.2, hs.1]⟩
      have hcont_m1 : ContinuousOn (iteratedDeriv (m + 1) h) (Icc (a - δ / 2) (b + δ / 2)) :=
        hcont_k ⟨m + 1, by omega⟩
      have hcont_m0 : ContinuousOn (iteratedDeriv m h) (Icc (a - δ / 2) (b + δ / 2)) :=
        hcont_k ⟨m, by omega⟩
      obtain ⟨Mm, hMm⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont_m1
      obtain ⟨Mk, hMk⟩ := (isCompact_Icc (a := -ε) (b := ε)).exists_bound_of_continuousOn
        (mollKernel_smooth ε).continuous.continuousOn
      let M : ℝ := max Mm 0 * max Mk 0
      have hd := hasDerivAt_integral_of_dominated_loc_of_deriv_le
        (μ := volume.restrict (Ioc (-ε) ε)) (x₀ := τ) (s := Ioo (τ - ρ) (τ + ρ))
        (F := fun x s => iteratedDeriv m h (x - s) * mollKernel ε s)
        (F' := fun x s => iteratedDeriv (m + 1) h (x - s) * mollKernel ε s)
        (bound := fun _ => M)
        (Ioo_mem_nhds (by linarith) (by linarith))
        (Filter.eventually_of_mem (Ioo_mem_nhds (a := τ - ρ) (b := τ + ρ) (by linarith) (by linarith))
          fun x hx => by
            have hc : ContinuousOn (fun s => iteratedDeriv m h (x - s) * mollKernel ε s) (Icc (-ε) ε) :=
              (hcont_m0.comp (continuous_const.sub continuous_id).continuousOn fun s hs =>
                hS_sub x (Ioo_subset_Icc_self hx) s hs).mul (mollKernel_smooth ε).continuous.continuousOn
            exact (hc.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)
        (by
          have hc : ContinuousOn (fun s => iteratedDeriv m h (τ - s) * mollKernel ε s) (Icc (-ε) ε) :=
            (hcont_m0.comp (continuous_const.sub continuous_id).continuousOn fun s hs =>
              hS_sub τ ⟨by linarith, by linarith⟩ s hs).mul (mollKernel_smooth ε).continuous.continuousOn
          exact hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
        (by
          have hc : ContinuousOn (fun s => iteratedDeriv (m + 1) h (τ - s) * mollKernel ε s) (Icc (-ε) ε) :=
            (hcont_m1.comp (continuous_const.sub continuous_id).continuousOn fun s hs =>
              hS_sub τ ⟨by linarith, by linarith⟩ s hs).mul (mollKernel_smooth ε).continuous.continuousOn
          exact (hc.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)
        (by
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs x hx
          have hmem := hS_sub x (Ioo_subset_Icc_self hx) s (Ioc_subset_Icc_self hs)
          rw [norm_mul]
          exact mul_le_mul ((hMm _ hmem).trans (le_max_left _ _))
            ((hMk _ (Ioc_subset_Icc_self hs)).trans (le_max_left _ _)) (norm_nonneg _) (le_max_right _ _))
        (integrableOn_const (hs := measure_Ioc_lt_top.ne))
        (by
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs x hx
          have hmem := hS_sub x (Ioo_subset_Icc_self hx) s (Ioc_subset_Icc_self hs)
          have hmem_oo : x - s ∈ Ioo (a - δ) (b + δ) := ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
          have hd_h : HasDerivAt (iteratedDeriv m h) (iteratedDeriv (m + 1) h (x - s)) (x - s) := by
            rw [iteratedDeriv_succ]
            exact ((contDiffAt_iteratedDeriv' (hsm_at (x - s) hmem_oo) m).differentiableAt (by simp)).hasDerivAt
          have hd_comp : HasDerivAt (fun y => iteratedDeriv m h (y - s))
              (iteratedDeriv (m + 1) h (x - s) * 1) x :=
            show HasDerivAt (iteratedDeriv m h ∘ fun y => y - s) _ x from hd_h.comp x ((hasDerivAt_id x).sub_const s)
          simpa using hd_comp.mul_const (mollKernel ε s))
      exact hd.2.deriv
  have ht_oo : t ∈ Ioo (a - δ / 4) (b + δ / 4) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  rw [hderiv_rep k.val (by omega) t ht_oo]
  -- Now bound `|∫ (h^(k)(t - s) - h^(k)(t)) φ_ε(s) ds| < η`!
  have hconst_int : iteratedDeriv k.val h t = ∫ s in (-ε)..ε, iteratedDeriv k.val h t * mollKernel ε s := by
    rw [intervalIntegral.integral_const_mul, mollKernel_integral_one hε, mul_one]
  rw [hconst_int]
  have hint1 : IntervalIntegrable (fun s => iteratedDeriv k.val h (t - s) * mollKernel ε s) volume (-ε) ε := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le (by linarith)]
    have hsub_cont : ContinuousOn (fun s => t - s) (Icc (-ε) ε) :=
      (continuous_const.sub continuous_id).continuousOn
    exact ((hcont_k k).comp hsub_cont fun s hs =>
      ⟨by linarith [ht.1, hs.2, hε_d4, hδ], by linarith [ht.2, hs.1, hε_d4, hδ]⟩).mul (mollKernel_smooth ε).continuous.continuousOn
  have hint2 : IntervalIntegrable (fun s => iteratedDeriv k.val h t * mollKernel ε s) volume (-ε) ε :=
    (continuous_const.mul (mollKernel_smooth ε).continuous).intervalIntegrable _ _
  rw [← intervalIntegral.integral_sub hint1 hint2]
  have hrk : ε < r k := by
    fin_cases k
    · exact lt_of_lt_of_le hε_lt ((min_le_right _ _).trans (min_le_left _ _))
    · exact lt_of_lt_of_le hε_lt ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    · exact lt_of_lt_of_le hε_lt ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  -- Strict uniform bound: use compact supremum `< η` on `[-ε, ε]`!
  have hcont_diff : ContinuousOn (fun s => |iteratedDeriv k.val h (t - s) - iteratedDeriv k.val h t|) (Icc (-ε) ε) := by
    have hsub_cont : ContinuousOn (fun s => t - s) (Icc (-ε) ε) :=
      (continuous_const.sub continuous_id).continuousOn
    exact continuous_abs.continuousOn.comp (((hcont_k k).comp hsub_cont fun s hs =>
      ⟨by linarith [ht.1, hs.2, hε_d4, hδ], by linarith [ht.2, hs.1, hε_d4, hδ]⟩).sub continuousOn_const) (fun _ _ => mem_univ _)
  obtain ⟨s_max, hs_max, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨0, by linarith, by linarith⟩ hcont_diff
  have hM_lt : |iteratedDeriv k.val h (t - s_max) - iteratedDeriv k.val h t| < η := by
    apply hr_uc k (t - s_max) ⟨by linarith [ht.1, hs_max.2, hε_d4, hδ], by linarith [ht.2, hs_max.1, hε_d4, hδ]⟩
      t ⟨by linarith [ht.1, hδ], by linarith [ht.2, hδ]⟩
    have : |t - s_max - t| = |s_max| := by rw [show t - s_max - t = -s_max by ring, abs_neg]
    rw [this]; exact lt_of_le_of_lt (abs_le.mpr hs_max) hrk
  set M_err := |iteratedDeriv k.val h (t - s_max) - iteratedDeriv k.val h t|
  have habs_le : |∫ s in (-ε)..ε, (iteratedDeriv k.val h (t - s) * mollKernel ε s -
      iteratedDeriv k.val h t * mollKernel ε s)| ≤ M_err := by
    have hle1 := intervalIntegral.abs_integral_le_integral_abs (μ := volume) (a := -ε) (b := ε) (by linarith)
      (f := fun s => iteratedDeriv k.val h (t - s) * mollKernel ε s - iteratedDeriv k.val h t * mollKernel ε s)
    refine hle1.trans ?_
    calc ∫ s in (-ε)..ε, |iteratedDeriv k.val h (t - s) * mollKernel ε s -
            iteratedDeriv k.val h t * mollKernel ε s|
        ≤ ∫ s in (-ε)..ε, M_err * mollKernel ε s := by
          apply intervalIntegral.integral_mono_on (by linarith)
            ((hint1.sub hint2).abs) ((continuous_const.mul (mollKernel_smooth ε).continuous).intervalIntegrable _ _)
          intro s hs
          rw [← sub_mul, abs_mul, abs_of_nonneg (mollKernel_nonneg hε s)]
          exact mul_le_mul_of_nonneg_right (hmax hs) (mollKernel_nonneg hε s)
      _ = M_err := by rw [intervalIntegral.integral_const_mul, mollKernel_integral_one hε, mul_one]
  exact lt_of_le_of_lt habs_le hM_lt

/-! ### Part 4: Exact local Legendre support function of a strictly convex planar arc -/

/-- Given a smooth strictly convex planar graph arc `γ(u) = arc x₀ b₀ f₀ u` with outward unit
normal `N₀` at `u = 0` (`inner N₀ x₀ > 0`, `inner N₀ (f₀'' 0 • e_{!b₀}) < 0`), constructs its
exact local Legendre support function `hloc` on `[θ₀ - δ_t, θ₀ + δ_t]` together with the
angle-to-parameter map `u` and parameter-to-angle map `θ`. -/
lemma local_support_of_arc {x₀ N₀ : P} (hN₀ : ‖N₀‖ = 1) {b₀ : Bool} {f₀ : ℝ → ℝ}
    (hf0 : f₀ 0 = 0) (hf_ev : ∀ᶠ s in 𝓝 (0 : ℝ), ContDiffAt ℝ ∞ f₀ s)
    (htan : inner ℝ N₀ (basisVec b₀ + deriv f₀ 0 • basisVec (!b₀)) = 0)
    (hpos : 0 < inner ℝ N₀ x₀)
    (hcurv : inner ℝ N₀ (iteratedDeriv 2 f₀ 0 • basisVec (!b₀)) < 0) :
    ∃ (θ₀ δ_u δ_t : ℝ) (u θ hloc : ℝ → ℝ),
      direction θ₀ = N₀ ∧ 0 < δ_u ∧ 0 < δ_t ∧ δ_t < Real.pi / 4 ∧
      u θ₀ = 0 ∧ θ 0 = θ₀ ∧
      ContDiffOn ℝ ∞ f₀ (Icc (-δ_u) δ_u) ∧
      ContDiffOn ℝ ∞ θ (Icc (-δ_u) δ_u) ∧
      ContDiffOn ℝ ∞ u (Icc (θ₀ - δ_t) (θ₀ + δ_t)) ∧
      ContDiffOn ℝ ∞ hloc (Icc (θ₀ - δ_t) (θ₀ + δ_t)) ∧
      (∀ t ∈ Icc (θ₀ - δ_t) (θ₀ + δ_t), u t ∈ Ioo (-δ_u) δ_u ∧ θ (u t) = t) ∧
      (∀ s ∈ Icc (-δ_u) δ_u,
        inner ℝ (direction (θ s)) (basisVec b₀ + deriv f₀ s • basisVec (!b₀)) = 0) ∧
      (∀ t ∈ Icc (θ₀ - δ_t) (θ₀ + δ_t), hloc t = inner ℝ (direction t) (arc x₀ b₀ f₀ (u t))) ∧
      (∀ t ∈ Icc (θ₀ - δ_t) (θ₀ + δ_t), 0 < hloc t ∧ 0 < hloc t + iteratedDeriv 2 hloc t) ∧
      (∀ t ∈ Icc (θ₀ - δ_t) (θ₀ + δ_t),
        hloc t • direction t + deriv hloc t • rot90 (direction t) = arc x₀ b₀ f₀ (u t)) ∧
      (∀ t ∈ Icc (θ₀ - δ_t) (θ₀ + δ_t), ∀ s ∈ Icc (-δ_u) δ_u,
        inner ℝ (direction t) (arc x₀ b₀ f₀ s) ≤ hloc t) := by
  have hf_sm : ContDiffAt ℝ ∞ f₀ 0 := hf_ev.self_of_nhds
  obtain ⟨θ₀, hθ₀⟩ := exists_direction_of_norm_one hN₀
  let γ : ℝ → P := fun s => arc x₀ b₀ f₀ s
  let T : ℝ → P := fun s => basisVec b₀ + deriv f₀ s • basisVec (!b₀)
  have hT0_ne : T 0 ≠ 0 := by
    intro h0
    have := congrArg (along b₀) h0
    cases b₀ <;> simp [T, along, basisVec] at this
  -- Outward normal sign `sgn ∈ {-1, 1}` so that `inner N₀ (sgn • rot90 (T 0)) > 0`.
  have hrot_ne : inner ℝ N₀ (rot90 (T 0)) ≠ 0 := by
    intro h0
    have hdec := direction_decomp θ₀ (T 0)
    rw [hθ₀, htan, zero_smul, zero_add] at hdec
    have hinner_rot : inner ℝ (rot90 N₀) (T 0) = -inner ℝ N₀ (rot90 (T 0)) := by
      simp [rot90_apply, PiLp.inner_apply, Fin.sum_univ_two]
    rw [hinner_rot, h0, neg_zero, zero_smul] at hdec
    exact hT0_ne hdec
  let sgn : ℝ := if 0 < inner ℝ N₀ (rot90 (T 0)) then 1 else -1
  let ν : ℝ → P := fun s => sgn • rot90 (T s)
  have hν0_pos : 0 < inner ℝ N₀ (ν 0) := by
    dsimp only [ν, sgn]; rw [inner_smul_right]
    split_ifs with h
    · simpa using h
    · have hlt : inner ℝ N₀ (rot90 (T 0)) < 0 := lt_of_le_of_ne (not_lt.mp h) hrot_ne
      linarith
  have hν0_orth : inner ℝ (rot90 N₀) (ν 0) = 0 := by
    have h1 : inner ℝ (rot90 N₀) (rot90 (T 0)) = inner ℝ N₀ (T 0) := by
      simp [rot90_apply, PiLp.inner_apply, Fin.sum_univ_two]; ring
    dsimp only [ν]; rw [inner_smul_right, h1, htan, mul_zero]
  let θ : ℝ → ℝ := fun s => θ₀ + Real.arctan (inner ℝ (rot90 N₀) (ν s) / inner ℝ N₀ (ν s))
  have hθ_0 : θ 0 = θ₀ := by simp [θ, hν0_orth]
  have hT_sm : ContDiffAt ℝ ∞ T 0 := contDiffAt_const.add ((contDiffAt_deriv' hf_sm).smul contDiffAt_const)
  have hν_sm : ContDiffAt ℝ ∞ ν 0 :=
    (rot90.contDiff.contDiffAt.comp (0 : ℝ) hT_sm).const_smul sgn
  have hθ_sm : ContDiffAt ℝ ∞ θ 0 :=
    contDiffAt_const.add (Real.contDiff_arctan.contDiffAt.comp 0
      (((innerSL ℝ (rot90 N₀)).contDiff.contDiffAt.comp 0 hν_sm).div
        ((innerSL ℝ N₀).contDiff.contDiffAt.comp 0 hν_sm) hν0_pos.ne'))
  -- Check `direction (θ s) = ‖ν s‖⁻¹ • ν s` near `0`, hence `inner (direction (θ s)) (T s) = 0`!
  have hν_dir_ev : ∀ᶠ s in 𝓝 (0 : ℝ), 0 < inner ℝ N₀ (ν s) ∧
      direction (θ s) = ‖ν s‖⁻¹ • ν s ∧ inner ℝ (direction (θ s)) (T s) = 0 := by
    have hc : ContinuousAt (fun s => inner ℝ N₀ (ν s)) 0 :=
      ((innerSL ℝ N₀).continuous.continuousAt.comp hν_sm.continuousAt)
    filter_upwards [hc.eventually (lt_mem_nhds hν0_pos)] with s hs
    have hdir : direction (θ s) = ‖ν s‖⁻¹ • ν s := by
      have := direction_add_arctan (t₀ := θ₀) (x := ν s) (by rwa [hθ₀])
      simpa [θ, hθ₀] using this
    refine ⟨hs, hdir, ?_⟩
    rw [hdir, inner_smul_left, show ν s = sgn • rot90 (T s) from rfl, inner_smul_left, inner_rot90_self]
    simp
  -- Compute `deriv θ 0 ≠ 0` by differentiating `inner (direction (θ s)) (T s) = 0` at `0`!
  have hdT0 : HasDerivAt T (iteratedDeriv 2 f₀ 0 • basisVec (!b₀)) 0 := by
    have hd : HasDerivAt (deriv f₀) (iteratedDeriv 2 f₀ 0) 0 := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
      exact ((contDiffAt_deriv' hf_sm).differentiableAt (by simp)).hasDerivAt
    simpa [T] using (hd.smul_const (basisVec (!b₀))).const_add (basisVec b₀)
  have hθ_d0 : HasDerivAt θ (deriv θ 0) 0 := (hθ_sm.differentiableAt (by simp)).hasDerivAt
  have hd_prod : HasDerivAt (fun s => inner ℝ (direction (θ s)) (T s))
      (inner ℝ (deriv θ 0 • rot90 (direction θ₀)) (T 0) +
        inner ℝ (direction θ₀) (iteratedDeriv 2 f₀ 0 • basisVec (!b₀))) 0 := by
    have h1 : HasDerivAt (fun s => direction (θ s)) (deriv θ 0 • rot90 (direction θ₀)) 0 := by
      have hc : HasDerivAt (fun s => direction (θ s)) (deriv θ 0 • rot90 (direction (θ 0))) 0 :=
        (hasDerivAt_direction_rot90 (θ 0)).scomp (0 : ℝ) hθ_d0
      rwa [hθ_0] at hc
    have h2 := h1.inner ℝ hdT0
    simpa [hθ_0, add_comm] using h2
  have hzero_d : deriv θ 0 * inner ℝ (rot90 N₀) (T 0) +
      inner ℝ N₀ (iteratedDeriv 2 f₀ 0 • basisVec (!b₀)) = 0 := by
    have hconst : HasDerivAt (fun s => inner ℝ (direction (θ s)) (T s)) 0 0 :=
      (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq (hν_dir_ev.mono fun s hs => hs.2.2)
    have huniq := hd_prod.unique hconst
    rw [hθ₀, inner_smul_left] at huniq
    simpa using huniq
  have hrot_T0_ne : inner ℝ (rot90 N₀) (T 0) ≠ 0 := by
    have : inner ℝ (rot90 N₀) (T 0) = -inner ℝ N₀ (rot90 (T 0)) := by
      simp [rot90_apply, PiLp.inner_apply, Fin.sum_univ_two]
    rw [this]; exact neg_ne_zero.mpr hrot_ne
  have hθ'_ne : deriv θ 0 ≠ 0 := by
    intro h0; rw [h0, zero_mul, zero_add] at hzero_d; linarith
  -- Apply 1D inverse function theorem to `θ` at `0`!
  let Lθ : ℝ ≃L[ℝ] ℝ := ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 (deriv θ 0) hθ'_ne)
  have hstrict : HasStrictFDerivAt θ (Lθ : ℝ →L[ℝ] ℝ) 0 := by
    have h1 := (hθ_sm.hasStrictDerivAt (by simp)).hasStrictFDerivAt
    convert h1 using 1; ext; simp [Lθ, smul_eq_mul]
  let loc := hstrict.toOpenPartialHomeomorph θ
  let u : ℝ → ℝ := loc.symm
  have hu_θ0 : u θ₀ = 0 := by
    have hmem : (0 : ℝ) ∈ loc.source := hstrict.mem_toOpenPartialHomeomorph_source
    have : loc 0 = θ₀ := hθ_0
    rw [← this]; exact loc.left_inv hmem
  have hu_sm : ContDiffAt ℝ ∞ u θ₀ := by
    have hli : ContDiffAt ℝ ∞ (hstrict.localInverse θ Lθ 0) (θ 0) :=
      hθ_sm.to_localInverse hstrict.hasFDerivAt (by simp)
    have heq_u : u = hstrict.localInverse θ Lθ 0 := rfl
    rw [heq_u]; rwa [hθ_0] at hli
  have hγ0 : γ 0 = x₀ := by simp [γ, arc, hf0]
  have hγ_sm : ContDiffAt ℝ ∞ γ 0 :=
    contDiffAt_const.add ((contDiffAt_id.smul contDiffAt_const).add (hf_sm.smul contDiffAt_const))
  let hloc : ℝ → ℝ := fun t => inner ℝ (direction t) (γ (u t))
  have hhloc_sm : ContDiffAt ℝ ∞ hloc θ₀ := by
    have hγ_u0 : ContDiffAt ℝ ∞ γ (u θ₀) := by rw [hu_θ0]; exact hγ_sm
    exact direction_contDiff.contDiffAt.inner ℝ (hγ_u0.comp θ₀ hu_sm)
  -- Open-neighborhood `C^∞` smoothness of `θ` near `0`!
  have hθ_ev : ∀ᶠ s in 𝓝 (0 : ℝ), ContDiffAt ℝ ∞ θ s := by
    filter_upwards [hf_ev, hν_dir_ev] with s hfs hνs
    have hTs : ContDiffAt ℝ ∞ T s := contDiffAt_const.add ((contDiffAt_deriv' hfs).smul contDiffAt_const)
    have hνs_sm : ContDiffAt ℝ ∞ ν s := (rot90.contDiff.contDiffAt.comp s hTs).const_smul sgn
    exact contDiffAt_const.add (Real.contDiff_arctan.contDiffAt.comp s
      (((innerSL ℝ (rot90 N₀)).contDiff.contDiffAt.comp s hνs_sm).div
        ((innerSL ℝ N₀).contDiff.contDiffAt.comp s hνs_sm) hνs.1.ne'))
  -- Shrink `δ_u > 0` and `δ_t > 0` so ALL smooth, inverse, positivity, and strict concavity properties hold!
  have hγ_d_ev : ∀ᶠ s in 𝓝 (0 : ℝ), ContDiffAt ℝ ∞ f₀ s ∧
      HasDerivAt γ (T s) s ∧ HasDerivAt T (iteratedDeriv 2 f₀ s • basisVec (!b₀)) s ∧
      inner ℝ N₀ (iteratedDeriv 2 f₀ s • basisVec (!b₀)) < 0 ∧
      ContDiffAt ℝ ∞ θ s := by
    have hc2 : ContinuousAt (fun s => inner ℝ N₀ (iteratedDeriv 2 f₀ s • basisVec (!b₀))) 0 :=
      (innerSL ℝ N₀).continuous.continuousAt.comp
        (((contDiffAt_iteratedDeriv' hf_sm 2).continuousAt).smul continuousAt_const)
    filter_upwards [hf_ev, hθ_ev, hc2.eventually (gt_mem_nhds hcurv)] with s hfs hθs hcs
    have hd1 : HasDerivAt f₀ (deriv f₀ s) s := (hfs.differentiableAt (by simp)).hasDerivAt
    have hd2 : HasDerivAt (deriv f₀) (iteratedDeriv 2 f₀ s) s := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
      exact ((contDiffAt_deriv' hfs).differentiableAt (by simp)).hasDerivAt
    refine ⟨hfs, ?_, ?_, hcs, hθs⟩
    · simpa [γ, arc, T] using
        (((hasDerivAt_id s).smul_const (basisVec b₀)).fun_add (hd1.smul_const (basisVec (!b₀)))).const_add x₀
    · simpa [T] using (hd2.smul_const (basisVec (!b₀))).const_add (basisVec b₀)
  -- Compute `hloc' t` and `hloc t + hloc'' t` near `θ₀`!
  have hu_tend : Tendsto u (𝓝 θ₀) (𝓝 0) := by simpa [hu_θ0] using hu_sm.continuousAt.tendsto
  have hinv_ev : ∀ᶠ t in 𝓝 θ₀, θ (u t) = t ∧ ContDiffAt ℝ ∞ u t := by
    have htgt : θ₀ ∈ loc.target := by
      rw [← hθ_0]; exact loc.map_source hstrict.mem_toOpenPartialHomeomorph_source
    have hdθ_ne_ev : ∀ᶠ s in 𝓝 (0 : ℝ), deriv θ s ≠ 0 :=
      (contDiffAt_deriv' hθ_sm).continuousAt.eventually (eventually_ne_nhds hθ'_ne)
    filter_upwards [loc.open_target.mem_nhds htgt,
      hu_tend.eventually hθ_ev, hu_tend.eventually hdθ_ne_ev] with t ht hθut hdt_ne
    have ht_nhds : loc.target ∈ 𝓝 t := loc.open_target.mem_nhds ht
    have hright : θ (u t) = t := loc.right_inv ht
    refine ⟨hright, ?_⟩
    let Lt : ℝ ≃L[ℝ] ℝ := ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 (deriv θ (u t)) hdt_ne)
    have hst : HasStrictFDerivAt θ (Lt : ℝ →L[ℝ] ℝ) (u t) := by
      have h1 := (hθut.hasStrictDerivAt (by simp)).hasStrictFDerivAt
      convert h1 using 1; ext; simp [Lt, smul_eq_mul]
    have hli_sm : ContDiffAt ℝ ∞ (hst.localInverse θ Lt (u t)) t := by
      have h1 := hθut.to_localInverse hst.hasFDerivAt (by simp)
      rwa [hright] at h1
    have hu_cont_t : ContinuousAt u t := loc.continuousAt_symm ht
    have hli_eq : u =ᶠ[𝓝 t] hst.localInverse θ Lt (u t) := by
      filter_upwards [ht_nhds, hu_cont_t.tendsto.eventually hst.eventually_left_inverse] with τ hτ hliτ
      have hrτ : θ (u τ) = τ := loc.right_inv hτ
      have h1 : hst.localInverse θ Lt (u t) (θ (u τ)) = u τ := hliτ
      rw [hrτ] at h1; exact h1.symm
    exact hli_sm.congr_of_eventuallyEq hli_eq
  have hloc_ev : ∀ᶠ t in 𝓝 θ₀,
      hloc t • direction t + deriv hloc t • rot90 (direction t) = γ (u t) ∧
      deriv hloc t = inner ℝ (rot90 (direction t)) (γ (u t)) ∧
      hloc t + iteratedDeriv 2 hloc t = inner ℝ (rot90 (direction t)) (T (u t)) * deriv u t ∧
      0 < hloc t := by
    have hsub_ev : ∀ᶠ t in 𝓝 θ₀,
        θ (u t) = t ∧ ContDiffAt ℝ ∞ u t ∧
        inner ℝ (direction (θ (u t))) (T (u t)) = 0 ∧
        HasDerivAt γ (T (u t)) (u t) ∧
        ContDiffAt ℝ ∞ f₀ (u t) := by
      filter_upwards [hinv_ev, hu_tend.eventually hν_dir_ev, hu_tend.eventually hγ_d_ev] with t ht1 ht2 ht3
      exact ⟨ht1.1, ht1.2, ht2.2.2, ht3.2.1, ht3.1⟩
    have hh_pos0 : 0 < hloc θ₀ := by simpa [hloc, hθ₀, hu_θ0, hγ0] using hpos
    have hderiv_ev : ∀ᶠ t in 𝓝 θ₀, deriv hloc t = inner ℝ (rot90 (direction t)) (γ (u t)) := by
      filter_upwards [hsub_ev] with t ht
      have hdu : HasDerivAt u (deriv u t) t := (ht.2.1.differentiableAt (by simp)).hasDerivAt
      have hdγu : HasDerivAt (fun τ => γ (u τ)) (deriv u t • T (u t)) t :=
        show HasDerivAt (γ ∘ u) _ t from ht.2.2.2.1.scomp t hdu
      have hdh : HasDerivAt hloc
          (inner ℝ (direction t) (deriv u t • T (u t)) + inner ℝ (rot90 (direction t)) (γ (u t))) t :=
        (hasDerivAt_direction_rot90 t).inner ℝ hdγu
      have hkill : inner ℝ (direction t) (deriv u t • T (u t)) = 0 := by
        have hdir_eq : direction t = direction (θ (u t)) := congrArg direction ht.1.symm
        rw [inner_smul_right, hdir_eq, ht.2.2.1, mul_zero]
      rw [hkill, zero_add] at hdh
      exact hdh.deriv
    filter_upwards [hsub_ev, hderiv_ev, hderiv_ev.eventually_nhds,
      hhloc_sm.continuousAt.eventually (lt_mem_nhds hh_pos0)] with t ht hd1 hd1_nhds hht_pos
    have hdu : HasDerivAt u (deriv u t) t := (ht.2.1.differentiableAt (by simp)).hasDerivAt
    have hdγu : HasDerivAt (fun τ => γ (u τ)) (deriv u t • T (u t)) t :=
      show HasDerivAt (γ ∘ u) _ t from ht.2.2.2.1.scomp t hdu
    have hd2 : HasDerivAt (fun τ => inner ℝ (rot90 (direction τ)) (γ (u τ)))
        (inner ℝ (rot90 (direction t)) (deriv u t • T (u t)) + inner ℝ (-direction t) (γ (u t))) t :=
      (hasDerivAt_rot90_direction t).inner ℝ hdγu
    have hd2' : HasDerivAt (deriv hloc)
        (-hloc t + inner ℝ (rot90 (direction t)) (T (u t)) * deriv u t) t := by
      refine (hd2.congr_of_eventuallyEq hd1_nhds).congr_deriv ?_
      rw [inner_neg_left, inner_smul_right]; dsimp only [hloc]; ring
    have h2eq : iteratedDeriv 2 hloc t = -hloc t + inner ℝ (rot90 (direction t)) (T (u t)) * deriv u t := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]; exact hd2'.deriv
    refine ⟨?_, hd1, by linarith, hht_pos⟩
    rw [hd1]; exact (direction_decomp t (γ (u t))).symm
  -- Check positivity of `hloc θ₀ + iteratedDeriv 2 hloc θ₀ > 0`!
  have hcurv_loc0 : 0 < hloc θ₀ + iteratedDeriv 2 hloc θ₀ := by
    have h0 := hloc_ev.self_of_nhds.2.2.1
    -- `deriv u θ₀ * deriv θ 0 = 1`
    have hdu0 : deriv u θ₀ = (deriv θ 0)⁻¹ := by
      have hcomp : HasDerivAt (fun t => θ (u t)) (deriv θ (u θ₀) * deriv u θ₀) θ₀ :=
        show HasDerivAt (θ ∘ u) _ θ₀ from
          (hu_θ0.symm ▸ hθ_d0).comp θ₀ ((hu_sm.differentiableAt (by simp)).hasDerivAt)
      have hid : HasDerivAt (fun t => θ (u t)) 1 θ₀ :=
        (hasDerivAt_id θ₀).congr_of_eventuallyEq (hinv_ev.mono fun t ht => ht.1)
      have hmul : deriv θ 0 * deriv u θ₀ = 1 := by
        have := hcomp.unique hid; rwa [hu_θ0] at this
      exact eq_inv_of_mul_eq_one_right hmul
    rw [h0, hθ₀, hu_θ0, hdu0]
    have hrel : deriv θ 0 = -inner ℝ N₀ (iteratedDeriv 2 f₀ 0 • basisVec (!b₀)) /
        inner ℝ (rot90 N₀) (T 0) := by
      field_simp [hrot_T0_ne]; linarith [hzero_d]
    rw [hrel, inv_div]
    have hnum_pos : 0 < (inner ℝ (rot90 N₀) (T 0)) ^ 2 := sq_pos_of_ne_zero hrot_T0_ne
    have hden_pos : 0 < -inner ℝ N₀ (iteratedDeriv 2 f₀ 0 • basisVec (!b₀)) := by linarith
    calc inner ℝ (rot90 N₀) (T 0) * (inner ℝ (rot90 N₀) (T 0) /
            -inner ℝ N₀ (iteratedDeriv 2 f₀ 0 • basisVec (!b₀)))
        = (inner ℝ (rot90 N₀) (T 0)) ^ 2 / -inner ℝ N₀ (iteratedDeriv 2 f₀ 0 • basisVec (!b₀)) := by ring
      _ > 0 := div_pos hnum_pos hden_pos
  -- Choose `δ_u > 0` first so everything on `[-δ_u, δ_u]` holds, AND `⟨direction t, γ'' s⟩ < 0` on `|t - θ₀| ≤ δ_t, |s| ≤ δ_u`!
  obtain ⟨r_u, hr_u, hball_u⟩ := Metric.mem_nhds_iff.mp (hν_dir_ev.and hγ_d_ev)
  have hcurv2_prod : ∃ r_2 > 0, ∀ t ∈ Metric.ball θ₀ r_2, ∀ τ ∈ Metric.ball (0 : ℝ) r_2,
      inner ℝ (direction t) (iteratedDeriv 2 f₀ τ • basisVec (!b₀)) < 0 := by
    let F2 : ℝ × ℝ → ℝ := fun p => inner ℝ (direction p.1) (iteratedDeriv 2 f₀ p.2 • basisVec (!b₀))
    have hc : ContinuousAt F2 (θ₀, 0) :=
      (direction_contDiff.continuous.comp continuous_fst).continuousAt.inner
        ((show ContinuousAt ((iteratedDeriv 2 f₀) ∘ Prod.snd) (θ₀, 0) from
          ContinuousAt.comp (g := iteratedDeriv 2 f₀) (f := Prod.snd)
            (contDiffAt_iteratedDeriv' hf_sm 2).continuousAt continuousAt_snd).smul continuousAt_const)
    have hF0 : F2 (θ₀, 0) < 0 := by simpa [F2, hθ₀] using hcurv
    obtain ⟨r_2, hr_2, hball⟩ := Metric.continuousAt_iff.mp hc (-F2 (θ₀, 0)) (neg_pos.mpr hF0)
    refine ⟨r_2, hr_2, fun t ht τ hτ => ?_⟩
    have hd : dist (t, τ) (θ₀, (0 : ℝ)) < r_2 := by
      rw [Prod.dist_eq, max_lt_iff]; exact ⟨Metric.mem_ball.mp ht, Metric.mem_ball.mp hτ⟩
    have h1 := hball hd
    rw [Real.dist_eq, abs_lt] at h1
    dsimp only [F2] at h1; linarith only [h1.2]
  obtain ⟨r_2, hr_2, hball_2⟩ := hcurv2_prod
  let δ_u : ℝ := min (r_u / 2) (r_2 / 2)
  have hδ_u : 0 < δ_u := lt_min (half_pos hr_u) (half_pos hr_2)
  have hcurv_cont : ContinuousAt (fun t => hloc t + iteratedDeriv 2 hloc t) θ₀ :=
    hhloc_sm.continuousAt.add (contDiffAt_iteratedDeriv' hhloc_sm 2).continuousAt
  have hhloc_ev : ∀ᶠ t in 𝓝 θ₀, ContDiffAt ℝ ∞ hloc t := by
    filter_upwards [hinv_ev, hu_tend.eventually hf_ev] with t ht hfut
    have hγut : ContDiffAt ℝ ∞ γ (u t) :=
      contDiffAt_const.add ((contDiffAt_id.smul contDiffAt_const).add (hfut.smul contDiffAt_const))
    exact direction_contDiff.contDiffAt.inner ℝ (hγut.comp t ht.2)
  obtain ⟨r_t, hr_t, hball_t⟩ := Metric.mem_nhds_iff.mp
    ((hinv_ev.and hloc_ev).and
      ((hu_tend.eventually (Ioo_mem_nhds (neg_lt_zero.mpr hδ_u) hδ_u)).and
        (hhloc_ev.and (hcurv_cont.eventually (lt_mem_nhds hcurv_loc0)))))
  let δ_t : ℝ := min (min (r_t / 2) (r_2 / 2)) (Real.pi / 8)
  have hδ_t : 0 < δ_t := lt_min (lt_min (half_pos hr_t) (half_pos hr_2)) (by positivity)
  have hmem_u : ∀ s ∈ Icc (-δ_u) δ_u, s ∈ Metric.ball (0 : ℝ) r_u := fun s hs => by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero]
    exact lt_of_le_of_lt (abs_le.mpr hs) (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr_u))
  have hmem_t : ∀ t ∈ Icc (θ₀ - δ_t) (θ₀ + δ_t), t ∈ Metric.ball θ₀ r_t := fun t ht => by
    rw [Metric.mem_ball, Real.dist_eq]
    have hab : |t - θ₀| ≤ δ_t := abs_le.mpr ⟨by linarith only [ht.1], by linarith only [ht.2]⟩
    exact lt_of_le_of_lt hab (lt_of_le_of_lt ((min_le_left _ _).trans (min_le_left _ _)) (half_lt_self hr_t))
  refine ⟨θ₀, δ_u, δ_t, u, θ, hloc, hθ₀, hδ_u, hδ_t,
    lt_of_le_of_lt (min_le_right _ _) (by linarith only [Real.pi_pos]),
    hu_θ0, hθ_0,
    fun s hs => (hball_u (hmem_u s hs)).2.1.contDiffWithinAt,
    fun s hs => (hball_u (hmem_u s hs)).2.2.2.2.2.contDiffWithinAt,
    fun t ht => (hball_t (hmem_t t ht)).1.1.2.contDiffWithinAt,
    fun t ht => (hball_t (hmem_t t ht)).2.2.1.contDiffWithinAt,
    fun t ht => ⟨(hball_t (hmem_t t ht)).2.1, (hball_t (hmem_t t ht)).1.1.1⟩,
    fun s hs => (hball_u (hmem_u s hs)).1.2.2,
    fun t _ => rfl,
    fun t ht => ⟨(hball_t (hmem_t t ht)).1.2.2.2.2, (hball_t (hmem_t t ht)).2.2.2⟩,
    fun t ht => (hball_t (hmem_t t ht)).1.2.1,
    ?_⟩
  -- Strict concavity of `s ↦ inner (direction t) (γ s)` on `[-δ_u, δ_u]` with stationary point `u t`:
  intro t ht s hs
  let φ : ℝ → ℝ := fun τ => inner ℝ (direction t) (γ τ)
  let φ' : ℝ → ℝ := fun τ => inner ℝ (direction t) (T τ)
  have hφd : ∀ τ ∈ Icc (-δ_u) δ_u, HasDerivAt φ (φ' τ) τ := fun τ hτ =>
    (hasDerivAt_const τ (direction t)).inner ℝ (hball_u (hmem_u τ hτ)).2.2.1 |> fun h => by
      simpa [φ, φ', inner_zero_left, zero_add] using h
  have hφ'd : ∀ τ ∈ Icc (-δ_u) δ_u,
      HasDerivAt φ' (inner ℝ (direction t) (iteratedDeriv 2 f₀ τ • basisVec (!b₀))) τ := fun τ hτ =>
    (hasDerivAt_const τ (direction t)).inner ℝ (hball_u (hmem_u τ hτ)).2.2.2.1 |> fun h => by
      simpa [φ', inner_zero_left, zero_add] using h
  have hφ''_neg : ∀ τ ∈ Icc (-δ_u) δ_u,
      inner ℝ (direction t) (iteratedDeriv 2 f₀ τ • basisVec (!b₀)) < 0 := fun τ hτ => by
    apply hball_2 t
    · rw [Metric.mem_ball, Real.dist_eq]
      have : |t - θ₀| ≤ δ_t := abs_le.mpr ⟨by linarith only [ht.1], by linarith only [ht.2]⟩
      exact lt_of_le_of_lt (this.trans ((min_le_left _ _).trans (min_le_right _ _))) (half_lt_self hr_2)
    · rw [Metric.mem_ball, Real.dist_eq, sub_zero]
      have : |τ| ≤ δ_u := abs_le.mpr hτ
      exact lt_of_le_of_lt (this.trans (min_le_right _ _)) (half_lt_self hr_2)
  have hanti : AntitoneOn φ' (Icc (-δ_u) δ_u) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      (fun τ hτ => (hφ'd τ hτ).continuousAt.continuousWithinAt)
      (fun τ hτ => (hφ'd τ (interior_subset hτ)).differentiableAt.differentiableWithinAt)
    intro τ hτ
    rw [(hφ'd τ (interior_subset hτ)).deriv]
    exact (hφ''_neg τ (interior_subset hτ)).le
  have hut_mem : u t ∈ Icc (-δ_u) δ_u := Ioo_subset_Icc_self (hball_t (hmem_t t ht)).2.1
  have hφ'_zero : φ' (u t) = 0 := by
    dsimp only [φ']
    have hdir : direction t = direction (θ (u t)) :=
      congrArg direction (hball_t (hmem_t t ht)).1.1.1.symm
    rw [hdir]
    exact (hball_u (hmem_u (u t) hut_mem)).1.2.2
  change φ s ≤ φ (u t)
  rcases le_total s (u t) with hle | hge
  · rcases hle.eq_or_lt with rfl | hlt
    · exact le_rfl
    · obtain ⟨c, hc, hcmvt⟩ := exists_hasDerivAt_eq_slope φ φ' hlt
        (fun τ hτ => (hφd τ ⟨by linarith [hs.1, hτ.1], by linarith [hut_mem.2, hτ.2]⟩).continuousAt.continuousWithinAt)
        (fun τ hτ => hφd τ ⟨by linarith [hs.1, hτ.1], by linarith [hut_mem.2, hτ.2]⟩)
      have hc_mem : c ∈ Icc (-δ_u) δ_u := ⟨by linarith [hs.1, hc.1], by linarith [hut_mem.2, hc.2]⟩
      have hpos_d : 0 ≤ φ' c := by rw [← hφ'_zero]; exact hanti hc_mem hut_mem hc.2.le
      rw [hcmvt, le_div_iff₀ (sub_pos.mpr hlt), zero_mul] at hpos_d
      linarith
  · rcases hge.eq_or_lt with rfl | hlt
    · exact le_rfl
    · obtain ⟨c, hc, hcmvt⟩ := exists_hasDerivAt_eq_slope φ φ' hlt
        (fun τ hτ => (hφd τ ⟨by linarith [hut_mem.1, hτ.1], by linarith [hs.2, hτ.2]⟩).continuousAt.continuousWithinAt)
        (fun τ hτ => hφd τ ⟨by linarith [hut_mem.1, hτ.1], by linarith [hs.2, hτ.2]⟩)
      have hc_mem : c ∈ Icc (-δ_u) δ_u := ⟨by linarith [hut_mem.1, hc.1], by linarith [hs.2, hc.2]⟩
      have hneg_d : φ' c ≤ 0 := by rw [← hφ'_zero]; exact hanti hut_mem hc_mem hc.1.le
      rw [hcmvt, div_le_iff₀ (sub_pos.mpr hlt), zero_mul] at hneg_d
      linarith

/-! ### Part 5: Master global smooth positively curved oval completion -/

/-- **Global Smooth Oval Completion (`complete_support_of_arcs`)**:
Given `m` smooth strictly convex planar graph arcs with pairwise distinct outward unit normals
`N a` satisfying positive origin-to-tangent distances and strict supporting gaps, constructs a
global `StrongGauge h : P → ℝ` (automatically `Homogeneous` whenever the input arcs carry a
central-symmetry involution `ι`) whose Legendre-dual oval boundary coincides identically with
each input arc near `0`. -/
theorem complete_support_of_arcs {m : ℕ} (hm : 0 < m)
    (x N : Fin m → P) (b : Fin m → Bool) (f : Fin m → ℝ → ℝ)
    (hN_norm : ∀ a, ‖N a‖ = 1)
    (hN_disj : Pairwise fun a c => N a ≠ N c)
    (hf0 : ∀ a, f a 0 = 0)
    (hf_ev : ∀ a, ∀ᶠ s in 𝓝 (0 : ℝ), ContDiffAt ℝ ∞ (f a) s)
    (htan : ∀ a, inner ℝ (N a) (basisVec (b a) + deriv (f a) 0 • basisVec (!(b a))) = 0)
    (hpos : ∀ a, 0 < inner ℝ (N a) (x a))
    (hgap : ∀ a c, c ≠ a → inner ℝ (N a) (x c) < inner ℝ (N a) (x a))
    (hcurv : ∀ a, inner ℝ (N a) (iteratedDeriv 2 (f a) 0 • basisVec (!(b a))) < 0) :
    ∃ h : P → ℝ,
      StrongGauge h ∧
      ((∃ ι : Fin m ≃ Fin m, ∀ a,
        x (ι a) = -x a ∧ N (ι a) = -N a ∧ b (ι a) = b a ∧ ∀ s, f (ι a) s = -f a (-s)) →
        Homogeneous h) ∧
      (∀ a, ∃ θ : ℝ → ℝ,
        direction (θ 0) = N a ∧ ContDiffAt ℝ ∞ θ 0 ∧
        (∀ᶠ s in 𝓝 (0 : ℝ), supportPt h (θ s) = arc (x a) (b a) (f a) s) ∧
        (∀ᶠ s in 𝓝 (0 : ℝ),
          inner ℝ (direction (θ s)) (basisVec (b a) + deriv (f a) s • basisVec (!(b a))) = 0) ∧
        GraphAt (frontier (StrongGauge.body (StrongGauge.dual h) 0)) (x a) (b a) (f a)) := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have hf_sm (a : Fin m) : ContDiffAt ℝ ∞ (f a) 0 := (hf_ev a).self_of_nhds
  -- Step 1: Build local Legendre support data on every arc `a : Fin m`.
  have hloc_all (a : Fin m) := local_support_of_arc (hN_norm a) (hf0 a) (hf_ev a) (htan a) (hpos a) (hcurv a)
  choose θ₀ δ_u δ_t u θ hloc hθ₀ hδ_u hδ_t hδ_t_pi hu0 hθ_at0 hf_on hθ_on hu_on hh_on
    hu_inv hθ_orth hh_val hh_pos hsup_eq hconcave using hloc_all
  -- Step 2: Shrink to ONE uniform arc half-length `u₀ > 0` and ONE uniform spherical-cap radius `r₀ > 0`!
  -- First pick `r_sep > 0` so caps `‖direction t - N a‖ ≤ 2 * r_sep` are pairwise disjoint and stay inside `|t - θ₀ a| ≤ δ_t a / 2`!
  have hcap_cond (a : Fin m) : ∃ r > 0, r < 1 / 2 ∧
      (∀ c ≠ a, 2 * r < ‖N a - N c‖) ∧
      (∀ t : ℝ, ‖direction t - N a‖ ≤ 2 * r →
        0 < inner ℝ (N a) (direction t) ∧
        |Real.arctan (inner ℝ (rot90 (N a)) (direction t) / inner ℝ (N a) (direction t))| ≤ δ_t a / 2) := by
    have hsep_min : ∃ d > 0, ∀ c ≠ a, d < ‖N a - N c‖ := by
      let S := (Finset.univ : Finset (Fin m)).erase a
      by_cases hS : S.Nonempty
      · let d := S.inf' hS (fun c => ‖N a - N c‖) / 2
        have hd_pos : 0 < d := by
          dsimp only [d]; apply half_pos
          rw [Finset.lt_inf'_iff]; intro c hc
          exact norm_pos_iff.mpr (sub_ne_zero.mpr (hN_disj (Finset.ne_of_mem_erase hc).symm))
        exact ⟨d, hd_pos, fun c hc => by
          have hmem : c ∈ S := Finset.mem_erase.mpr ⟨hc, Finset.mem_univ _⟩
          have hle := Finset.inf'_le (f := fun c => ‖N a - N c‖) hmem
          dsimp only [d] at hd_pos ⊢; linarith⟩
      · exact ⟨1, one_pos, fun c hc => absurd ⟨c, Finset.mem_erase.mpr ⟨hc, Finset.mem_univ _⟩⟩ hS⟩
    obtain ⟨d_sep, hd_sep, hsep⟩ := hsep_min
    -- Near `N a`, `inner (N a) y > 0` and `|arctan (⟨rot90 (N a), y⟩ / ⟨N a, y⟩)| ≤ δ_t a / 2`.
    have hc_in : ContinuousAt (fun y : P => inner ℝ (N a) y) (N a) := (innerSL ℝ (N a)).continuous.continuousAt
    have h1_in : inner ℝ (N a) (N a) = 1 := by rw [real_inner_self_eq_norm_sq, hN_norm a]; norm_num
    have hc_ang : ContinuousAt (fun y : P =>
        |Real.arctan (inner ℝ (rot90 (N a)) y / inner ℝ (N a) y)|) (N a) := by
      refine continuous_abs.continuousAt.comp (Real.continuous_arctan.continuousAt.comp ?_)
      exact ((innerSL ℝ (rot90 (N a))).continuous.continuousAt).div hc_in (by rw [h1_in]; norm_num)
    have h0_ang : |Real.arctan (inner ℝ (rot90 (N a)) (N a) / inner ℝ (N a) (N a))| = 0 := by
      rw [inner_rot90_self, zero_div, Real.arctan_zero, abs_zero]
    obtain ⟨r_ang, hr_ang, hball_ang⟩ := Metric.mem_nhds_iff.mp
      ((hc_in.eventually (lt_mem_nhds (by linarith : (0 : ℝ) < inner ℝ (N a) (N a)))).and
        (hc_ang.eventually (gt_mem_nhds (show (fun y : P =>
          |Real.arctan (inner ℝ (rot90 (N a)) y / inner ℝ (N a) y)|) (N a) < δ_t a / 2 by
            dsimp only; rw [h0_ang]; exact half_pos (hδ_t a)))))
    let r := min (min (1 / 4) (d_sep / 3)) (r_ang / 3)
    refine ⟨r, by positivity, lt_of_le_of_lt ((min_le_left _ _).trans (min_le_left _ _)) (by norm_num),
      fun c hc => by
        have h1 : r ≤ d_sep / 3 := (min_le_left _ _).trans (min_le_right _ _)
        linarith [hsep c hc],
      fun t ht => ?_⟩
    have hmem : direction t ∈ Metric.ball (N a) r_ang := by
      rw [Metric.mem_ball, dist_eq_norm]
      have h1 : r ≤ r_ang / 3 := min_le_right _ _
      linarith
    exact ⟨(hball_ang hmem).1, (hball_ang hmem).2.le⟩
  choose r_cap hr_cap_pos hr_cap_half hr_sep hr_ang using hcap_cond
  -- Now choose uniform `u₀ > 0` and uniform `r₀ > 0` so strict global gaps hold on every `[-u₀, u₀]` & cap `2 * r₀`!
  have hgap_all (a : Fin m) : ∃ u1 > 0, ∃ r1 > 0, u1 ≤ δ_u a ∧ r1 ≤ r_cap a ∧
      (∀ t : ℝ, ‖direction t - N a‖ ≤ 2 * r1 →
        ∀ c : Fin m, c ≠ a → ∀ s ∈ Icc (-u1) u1,
          inner ℝ (direction t) (arc (x c) (b c) (f c) s) <
            inner ℝ (direction t) (arc (x a) (b a) (f a)
              (u a (θ₀ a + Real.arctan (inner ℝ (rot90 (N a)) (direction t) / inner ℝ (N a) (direction t)))))) ∧
      (∀ t : ℝ, ‖direction t - N a‖ ≤ 2 * r1 →
        0 < inner ℝ (direction t) (arc (x a) (b a) (f a)
          (u a (θ₀ a + Real.arctan (inner ℝ (rot90 (N a)) (direction t) / inner ℝ (N a) (direction t)))))) := by
    let α_a : P → ℝ := fun y => θ₀ a + Real.arctan (inner ℝ (rot90 (N a)) y / inner ℝ (N a) y)
    let ψ_a : P → ℝ := fun y => hloc a (α_a y)
    have h1_in : inner ℝ (N a) (N a) = 1 := by rw [real_inner_self_eq_norm_sq, hN_norm a]; norm_num
    have hα_cont : ContinuousAt α_a (N a) := by
      refine continuousAt_const.add (Real.continuous_arctan.continuousAt.comp ?_)
      exact (innerSL ℝ (rot90 (N a))).continuous.continuousAt.div
        (innerSL ℝ (N a)).continuous.continuousAt (by rw [h1_in]; norm_num)
    have hα_0 : α_a (N a) = θ₀ a := by simp [α_a, inner_rot90_self]
    have hh_cont : ContinuousAt (hloc a) (θ₀ a) :=
      (hh_on a).continuousOn.continuousAt (Icc_mem_nhds (by linarith [hδ_t a]) (by linarith [hδ_t a]))
    have hψ_cont : ContinuousAt ψ_a (N a) :=
      show ContinuousAt (hloc a ∘ α_a) (N a) from (hα_0.symm ▸ hh_cont).comp hα_cont
    have hψ_0 : ψ_a (N a) = inner ℝ (N a) (x a) := by
      dsimp only [ψ_a]; rw [hα_0, hh_val a (θ₀ a) ⟨by linarith [hδ_t a], by linarith [hδ_t a]⟩,
        hθ₀ a, hu0 a]; simp [arc, hf0 a]
    have hgap_c (c : Fin m) (hc : c ≠ a) : ∃ ρ > 0, ∀ y ∈ Metric.ball (N a) ρ, ∀ s ∈ Metric.ball (0 : ℝ) ρ,
        inner ℝ y (arc (x c) (b c) (f c) s) < ψ_a y := by
      have hc_arc : ContinuousAt (fun s => arc (x c) (b c) (f c) s) 0 :=
        continuousAt_const.add ((continuousAt_id.smul continuousAt_const).add
          ((hf_sm c).continuousAt.smul continuousAt_const))
      have hc_pair : ContinuousAt (fun p : P × ℝ => ψ_a p.1 - inner ℝ p.1 (arc (x c) (b c) (f c) p.2))
          (N a, 0) := by
        have h1 : ContinuousAt (fun p : P × ℝ => ψ_a p.1) (N a, 0) :=
          show ContinuousAt (ψ_a ∘ Prod.fst) (N a, 0) from
            ContinuousAt.comp (g := ψ_a) (f := Prod.fst) hψ_cont continuousAt_fst
        have h2 : ContinuousAt (fun p : P × ℝ => arc (x c) (b c) (f c) p.2) (N a, 0) :=
          show ContinuousAt ((fun s => arc (x c) (b c) (f c) s) ∘ Prod.snd) (N a, 0) from
            ContinuousAt.comp (g := fun s => arc (x c) (b c) (f c) s) (f := Prod.snd) hc_arc continuousAt_snd
        exact h1.sub (continuousAt_fst.inner h2)
      have hpos_0 : 0 < ψ_a (N a) - inner ℝ (N a) (arc (x c) (b c) (f c) 0) := by
        rw [hψ_0]; simp only [arc, hf0 c, zero_smul, add_zero]; exact sub_pos.mpr (hgap a c hc)
      obtain ⟨ρ, hρ, hball⟩ := Metric.continuousAt_iff.mp hc_pair _ hpos_0
      refine ⟨ρ, hρ, fun y hy s hs => ?_⟩
      have hd : dist (y, s) (N a, (0 : ℝ)) < ρ := by
        rw [Prod.dist_eq, max_lt_iff]; exact ⟨Metric.mem_ball.mp hy, Metric.mem_ball.mp hs⟩
      have h1 := hball hd
      rw [Real.dist_eq, abs_lt] at h1
      linarith only [h1.1]
    have hpos_ev : ∃ ρ > 0, ∀ y ∈ Metric.ball (N a) ρ, 0 < ψ_a y := by
      have hψ_pos0 : 0 < ψ_a (N a) := by rw [hψ_0]; exact hpos a
      obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.mp
        (hψ_cont.preimage_mem_nhds (isOpen_Ioi.mem_nhds hψ_pos0))
      exact ⟨ρ, hρ, fun y hy => hball hy⟩
    obtain ⟨ρ_pos, hρ_pos, hball_pos⟩ := hpos_ev
    have hfin : ∃ ρ > 0, ∀ c : Fin m, c ≠ a → ∀ y ∈ Metric.ball (N a) ρ, ∀ s ∈ Metric.ball (0 : ℝ) ρ,
        inner ℝ y (arc (x c) (b c) (f c) s) < ψ_a y := by
      have hcl (c : Fin m) : ∃ ρ > 0, c ≠ a → ∀ y ∈ Metric.ball (N a) ρ, ∀ s ∈ Metric.ball (0 : ℝ) ρ,
          inner ℝ y (arc (x c) (b c) (f c) s) < ψ_a y := by
        by_cases hc : c ≠ a
        · obtain ⟨ρ, hρ, h⟩ := hgap_c c hc; exact ⟨ρ, hρ, fun _ => h⟩
        · exact ⟨1, one_pos, fun h => absurd h hc⟩
      choose ρc hρc_pos hρc using hcl
      let ρ := (Finset.univ : Finset (Fin m)).inf' Finset.univ_nonempty ρc
      have hρ : 0 < ρ := by rw [Finset.lt_inf'_iff]; intro c _; exact hρc_pos c
      refine ⟨ρ, hρ, fun c hc y hy s hs => hρc c hc y (Metric.ball_subset_ball (Finset.inf'_le _ (Finset.mem_univ c)) hy)
        s (Metric.ball_subset_ball (Finset.inf'_le _ (Finset.mem_univ c)) hs)⟩
    obtain ⟨ρ_gap, hρ_gap, hball_gap⟩ := hfin
    let u1 := min (δ_u a) (ρ_gap / 2)
    let r1 := min (r_cap a) (min (ρ_gap / 3) (ρ_pos / 3))
    refine ⟨u1, lt_min (hδ_u a) (half_pos hρ_gap), r1,
      lt_min (hr_cap_pos a) (lt_min (div_pos hρ_gap three_pos) (div_pos hρ_pos three_pos)),
      min_le_left _ _, min_le_left _ _, ?_, ?_⟩
    · intro t ht c hc s hs
      have ht_cap : ‖direction t - N a‖ ≤ 2 * r_cap a := ht.trans (by linarith [min_le_left (r_cap a) (min (ρ_gap / 3) (ρ_pos / 3))])
      have hang := hr_ang a t ht_cap
      have hdir_eq : direction (α_a (direction t)) = direction t := by
        have hin_t : 0 < inner ℝ (direction (θ₀ a)) (direction t) := by rw [hθ₀ a]; exact hang.1
        have := direction_add_arctan (t₀ := θ₀ a) (x := direction t) hin_t
        simpa [α_a, hθ₀ a, direction_norm] using this
      have hmem_Icc : α_a (direction t) ∈ Icc (θ₀ a - δ_t a) (θ₀ a + δ_t a) := by
        have h1 := abs_le.mp hang.2
        exact ⟨by dsimp only [α_a]; linarith [hδ_t a], by dsimp only [α_a]; linarith [hδ_t a]⟩
      have hval : ψ_a (direction t) =
          inner ℝ (direction t) (arc (x a) (b a) (f a) (u a (α_a (direction t)))) := by
        dsimp only [ψ_a]; rw [hh_val a _ hmem_Icc, hdir_eq]
      rw [← hval]
      apply hball_gap c hc (direction t)
      · rw [Metric.mem_ball, dist_eq_norm]
        have : r1 ≤ ρ_gap / 3 := (min_le_right _ _).trans (min_le_left _ _)
        linarith
      · rw [Metric.mem_ball, Real.dist_eq, sub_zero]
        exact lt_of_le_of_lt (abs_le.mpr hs) (lt_of_le_of_lt (min_le_right _ _) (half_lt_self hρ_gap))
    · intro t ht
      have ht_cap : ‖direction t - N a‖ ≤ 2 * r_cap a := ht.trans (by linarith [min_le_left (r_cap a) (min (ρ_gap / 3) (ρ_pos / 3))])
      have hang := hr_ang a t ht_cap
      have hdir_eq : direction (α_a (direction t)) = direction t := by
        have hin_t : 0 < inner ℝ (direction (θ₀ a)) (direction t) := by rw [hθ₀ a]; exact hang.1
        have := direction_add_arctan (t₀ := θ₀ a) (x := direction t) hin_t
        simpa [α_a, hθ₀ a, direction_norm] using this
      have hmem_Icc : α_a (direction t) ∈ Icc (θ₀ a - δ_t a) (θ₀ a + δ_t a) := by
        have h1 := abs_le.mp hang.2
        exact ⟨by dsimp only [α_a]; linarith [hδ_t a], by dsimp only [α_a]; linarith [hδ_t a]⟩
      have hval : ψ_a (direction t) =
          inner ℝ (direction t) (arc (x a) (b a) (f a) (u a (α_a (direction t)))) := by
        dsimp only [ψ_a]; rw [hh_val a _ hmem_Icc, hdir_eq]
      rw [← hval]
      apply hball_pos (direction t)
      rw [Metric.mem_ball, dist_eq_norm]
      have : r1 ≤ ρ_pos / 3 := (min_le_right _ _).trans (min_le_right _ _)
      linarith
  choose u1 hu1_pos r1 hr1_pos hu1_le hr1_le hgap_loc hpos_loc using hgap_all
  -- Take ONE uniform `u₀` and ONE uniform `r₀` across ALL `a : Fin m`!
  -- Also ensure `u a (α_a (direction t)) ∈ (-u₀, u₀)` when `‖direction t - N a‖ ≤ 2 * r₀`!
  let u₀ : ℝ := (Finset.univ : Finset (Fin m)).inf' Finset.univ_nonempty u1
  have hu₀_pos : 0 < u₀ := by rw [Finset.lt_inf'_iff]; intro a _; exact hu1_pos a
  have hu₀_le (a : Fin m) : u₀ ≤ u1 a := Finset.inf'_le _ (Finset.mem_univ a)
  have hr_u0 (a : Fin m) : ∃ r2 > 0, r2 ≤ r1 a ∧ ∀ t : ℝ, ‖direction t - N a‖ ≤ 2 * r2 →
      u a (θ₀ a + Real.arctan (inner ℝ (rot90 (N a)) (direction t) / inner ℝ (N a) (direction t))) ∈
        Icc (-u₀) u₀ := by
    let α_a : P → ℝ := fun y => θ₀ a + Real.arctan (inner ℝ (rot90 (N a)) y / inner ℝ (N a) y)
    have h1_in : inner ℝ (N a) (N a) = 1 := by rw [real_inner_self_eq_norm_sq, hN_norm a]; norm_num
    have hα_cont : ContinuousAt α_a (N a) := by
      refine continuousAt_const.add (Real.continuous_arctan.continuousAt.comp ?_)
      exact (innerSL ℝ (rot90 (N a))).continuous.continuousAt.div
        (innerSL ℝ (N a)).continuous.continuousAt (by rw [h1_in]; norm_num)
    have hα_0 : α_a (N a) = θ₀ a := by simp [α_a, inner_rot90_self]
    have hu_cont : ContinuousAt (u a) (θ₀ a) :=
      (hu_on a).continuousOn.continuousAt (Icc_mem_nhds (by linarith [hδ_t a]) (by linarith [hδ_t a]))
    have hcomp : ContinuousAt (u a ∘ α_a) (N a) := (hα_0.symm ▸ hu_cont).comp hα_cont
    have hval0 : (u a ∘ α_a) (N a) = 0 := by simp [hα_0, hu0 a]
    obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.mp
      (hcomp.eventually (by rw [hval0]; exact Ioo_mem_nhds (neg_lt_zero.mpr hu₀_pos) hu₀_pos))
    refine ⟨min (r1 a) (ρ / 3), lt_min (hr1_pos a) (div_pos hρ three_pos), min_le_left _ _, fun t ht => ?_⟩
    have hmem : direction t ∈ Metric.ball (N a) ρ := by
      rw [Metric.mem_ball, dist_eq_norm]; linarith [min_le_right (r1 a) (ρ / 3)]
    exact Ioo_subset_Icc_self (hball hmem)
  choose r2 hr2_pos hr2_le hr2_u using hr_u0
  let r₀ : ℝ := (Finset.univ : Finset (Fin m)).inf' Finset.univ_nonempty r2
  have hr₀_pos : 0 < r₀ := by rw [Finset.lt_inf'_iff]; intro a _; exact hr2_pos a
  have hr₀_le (a : Fin m) : r₀ ≤ r2 a := Finset.inf'_le _ (Finset.mem_univ a)
  have hr₀_le_r1 (a : Fin m) : r₀ ≤ r1 a := (hr₀_le a).trans (hr2_le a)
  have hr₀_le_rcap (a : Fin m) : r₀ ≤ r_cap a := (hr₀_le_r1 a).trans (hr1_le a)
  -- Step 3: Build compact support set `K = {0} ∪ ⋃_a arc_a([-u₀, u₀])` and its support function `h_K`!
  let γ (a : Fin m) (s : ℝ) : P := arc (x a) (b a) (f a) s
  let K : Set P := {0} ∪ ⋃ a : Fin m, γ a '' Icc (-u₀) u₀
  have hγ_cont (a : Fin m) : ContinuousOn (γ a) (Icc (-u₀) u₀) := by
    have hsub : Icc (-u₀) u₀ ⊆ Icc (-δ_u a) (δ_u a) :=
      Icc_subset_Icc (by linarith [hu₀_le a, hu1_le a]) (by linarith [hu₀_le a, hu1_le a])
    exact continuousOn_const.add ((continuousOn_id.smul continuousOn_const).add
      (((hf_on a).continuousOn.mono hsub).smul continuousOn_const))
  have hK_comp : IsCompact K :=
    isCompact_singleton.union (isCompact_iUnion fun a => isCompact_Icc.image_of_continuousOn (hγ_cont a))
  have hK_nonempty : K.Nonempty := ⟨0, Or.inl rfl⟩
  let hK : P → ℝ := fun y => sSup ((fun w => inner ℝ y w) '' K)
  have hK_bdd (y : P) : BddAbove ((fun w => inner ℝ y w) '' K) :=
    (hK_comp.image (innerSL ℝ y).continuous).bddAbove
  have hK_nonneg (y : P) : 0 ≤ hK y := by
    have h0 : (0 : ℝ) ∈ (fun w => inner ℝ y w) '' K := ⟨0, Or.inl rfl, inner_zero_right y⟩
    exact le_csSup (hK_bdd y) h0
  have hK_le_of_mem {y w : P} (hw : w ∈ K) : inner ℝ y w ≤ hK y :=
    le_csSup (hK_bdd y) ⟨w, hw, rfl⟩
  have hK_subadd (y₁ y₂ : P) : hK (y₁ + y₂) ≤ hK y₁ + hK y₂ := by
    apply csSup_le (hK_nonempty.image _)
    rintro _ ⟨w, hw, rfl⟩
    dsimp only; rw [inner_add_left]
    exact add_le_add (hK_le_of_mem hw) (hK_le_of_mem hw)
  have hK_posHom {c : ℝ} (hc : 0 ≤ c) (y : P) : hK (c • y) = c * hK y := by
    rcases hc.eq_or_lt with rfl | hcpos
    · simp only [zero_smul, zero_mul]
      apply le_antisymm
      · apply csSup_le (hK_nonempty.image _); rintro _ ⟨w, _, rfl⟩; simp
      · exact hK_nonneg 0
    · apply le_antisymm
      · apply csSup_le (hK_nonempty.image _); rintro _ ⟨w, hw, rfl⟩
        dsimp only; rw [inner_smul_left]; exact mul_le_mul_of_nonneg_left (hK_le_of_mem hw) hcpos.le
      · rw [← le_div_iff₀' hcpos]
        apply csSup_le (hK_nonempty.image _); rintro _ ⟨w, hw, rfl⟩
        dsimp only; rw [le_div_iff₀' hcpos, ← real_inner_smul_left]
        exact hK_le_of_mem hw
  have hK_cont : Continuous hK := by
    obtain ⟨M, hM⟩ := hK_comp.isBounded.subset_closedBall (0 : P)
    have hlip : LipschitzWith (Real.toNNReal (max M 0)) hK := by
      refine LipschitzWith.of_dist_le_mul fun y₁ y₂ => ?_
      rw [Real.dist_eq, Real.coe_toNNReal _ (le_max_right _ _)]
      have hsub_le (a c : P) : hK a - hK c ≤ max M 0 * ‖a - c‖ := by
        rw [sub_le_iff_le_add]
        apply csSup_le (hK_nonempty.image _)
        rintro _ ⟨w, hw, rfl⟩
        have hwM : ‖w‖ ≤ max M 0 := by
          have := mem_closedBall_zero_iff.mp (hM hw)
          exact this.trans (le_max_left _ _)
        calc inner ℝ a w = inner ℝ (a - c) w + inner ℝ c w := by rw [inner_sub_left]; ring
          _ ≤ ‖a - c‖ * ‖w‖ + hK c := add_le_add (real_inner_le_norm _ _) (hK_le_of_mem hw)
          _ ≤ max M 0 * ‖a - c‖ + hK c := by nlinarith [norm_nonneg (a - c)]
      rw [dist_eq_norm, abs_le]; constructor
      · have := hsub_le y₂ y₁; rw [norm_sub_rev] at this; linarith
      · exact hsub_le y₁ y₂
    exact hlip.continuous
  let gK : ℝ → ℝ := fun t => hK (direction t)
  have hgK_cont : Continuous gK := hK_cont.comp direction_contDiff.continuous
  have hgK_per : ∀ t, gK (t + 2 * Real.pi) = gK t := fun t => by simp [gK, direction_add_two_pi]
  have hgK_conv : ∀ t s : ℝ, |s| < Real.pi / 2 → 2 * Real.cos s * gK t ≤ gK (t + s) + gK (t - s) := by
    intro t s hs
    have hcos : 0 ≤ 2 * Real.cos s := by
      have := Real.cos_pos_of_mem_Ioo (abs_lt.mp hs); linarith
    calc 2 * Real.cos s * gK t = hK ((2 * Real.cos s) • direction t) := (hK_posHom hcos _).symm
      _ = hK (direction (t + s) + direction (t - s)) := by rw [direction_add_sub_symm]
      _ ≤ gK (t + s) + gK (t - s) := hK_subadd _ _
  -- Step 4: Verify `gK t = hloc a (α_a (direction t))` identically on the cap `‖direction t - N a‖ ≤ 2 * r₀`!
  let α_a (a : Fin m) (t : ℝ) : ℝ :=
    θ₀ a + Real.arctan (inner ℝ (rot90 (N a)) (direction t) / inner ℝ (N a) (direction t))
  have hα_dir (a : Fin m) {t : ℝ} (ht : ‖direction t - N a‖ ≤ 2 * r₀) :
      direction (α_a a t) = direction t := by
    have hin := (hr_ang a t (ht.trans (by linarith [hr₀_le_rcap a]))).1
    have := direction_add_arctan (t₀ := θ₀ a) (x := direction t) (by rwa [hθ₀ a])
    simpa [α_a, hθ₀ a, direction_norm] using this
  have hα_Icc (a : Fin m) {t : ℝ} (ht : ‖direction t - N a‖ ≤ 2 * r₀) :
      α_a a t ∈ Icc (θ₀ a - δ_t a) (θ₀ a + δ_t a) := by
    have h1 := abs_le.mp (hr_ang a t (ht.trans (by linarith [hr₀_le_rcap a]))).2
    exact ⟨by dsimp only [α_a]; linarith [hδ_t a], by dsimp only [α_a]; linarith [hδ_t a]⟩
  have hgK_eq_loc (a : Fin m) {t : ℝ} (ht : ‖direction t - N a‖ ≤ 2 * r₀) :
      gK t = hloc a (α_a a t) := by
    have ht_r1 : ‖direction t - N a‖ ≤ 2 * r1 a := ht.trans (by linarith [hr₀_le_r1 a])
    have ht_r2 : ‖direction t - N a‖ ≤ 2 * r2 a := ht.trans (by linarith [hr₀_le a])
    have hIcc := hα_Icc a ht
    have hdir := hα_dir a ht
    have hval : hloc a (α_a a t) = inner ℝ (direction t) (γ a (u a (α_a a t))) := by
      rw [hh_val a _ hIcc, hdir]
    apply le_antisymm
    · apply csSup_le (hK_nonempty.image _)
      rintro _ ⟨w, hw, rfl⟩
      rcases hw with rfl | hwU
      · dsimp only; rw [inner_zero_right, hval]; exact (hpos_loc a t ht_r1).le
      · rw [mem_iUnion] at hwU
        obtain ⟨c, s, hs, rfl⟩ := hwU
        by_cases hca : c = a
        · subst hca
          have hs_du : s ∈ Icc (-δ_u c) (δ_u c) :=
            ⟨by linarith [hs.1, hu₀_le c, hu1_le c], by linarith [hs.2, hu₀_le c, hu1_le c]⟩
          rw [← hdir]; exact hconcave c _ hIcc s hs_du
        · rw [hval]
          have hs_u1 : s ∈ Icc (-u1 a) (u1 a) :=
            ⟨by linarith [hs.1, hu₀_le a], by linarith [hs.2, hu₀_le a]⟩
          exact (hgap_loc a t ht_r1 c hca s hs_u1).le
    · rw [hval]
      apply hK_le_of_mem
      exact Or.inr (mem_iUnion.mpr ⟨a, u a (α_a a t), hr2_u a t ht_r2, rfl⟩)
  -- Step 5: Define the smooth `2π`-periodic local piece `piece a t := angCutoff (N a) r₀ t * hloc a (α_a a t)`
  -- (using `0` outside the open cap `‖direction t - N a‖ < 2 * r₀`), and notice its symmetry!
  let hExt (a : Fin m) (t : ℝ) : ℝ :=
    if ‖direction t - N a‖ ≤ 3 / 2 * r₀ then hloc a (α_a a t) else 0
  have hpiece_sm (a : Fin m) : ContDiff ℝ ∞ (fun t => angCutoff (N a) r₀ t * hExt a t) := by
    rw [contDiff_iff_contDiffAt]
    intro t
    by_cases ht : ‖direction t - N a‖ < 5 / 4 * r₀
    · have hev : (fun τ => angCutoff (N a) r₀ τ * hExt a τ) =ᶠ[𝓝 t]
          fun τ => angCutoff (N a) r₀ τ * hloc a (α_a a τ) := by
        have hc : Continuous (fun τ => ‖direction τ - N a‖) :=
          (direction_contDiff.continuous.sub continuous_const).norm
        filter_upwards [hc.continuousAt.eventually (gt_mem_nhds (by linarith : ‖direction t - N a‖ < 3 / 2 * r₀))]
          with τ hτ
        simp [hExt, hτ.le]
      refine ContDiffAt.congr_of_eventuallyEq ?_ hev
      have hin := (hr_ang a t (by linarith [hr₀_le_rcap a])).1
      have hα_sm : ContDiffAt ℝ ∞ (α_a a) t :=
        contDiffAt_const.add (Real.contDiff_arctan.contDiffAt.comp t
          ((((innerSL ℝ (rot90 (N a))).contDiff.comp direction_contDiff).contDiffAt).div
            (((innerSL ℝ (N a)).contDiff.comp direction_contDiff).contDiffAt) hin.ne'))
      have hα_oo : α_a a t ∈ Ioo (θ₀ a - δ_t a) (θ₀ a + δ_t a) := by
        have h1 := abs_le.mp (hr_ang a t (by linarith [hr₀_le_rcap a])).2
        exact ⟨by dsimp only [α_a]; linarith [hδ_t a], by dsimp only [α_a]; linarith [hδ_t a]⟩
      have hh_at : ContDiffAt ℝ ∞ (hloc a) (α_a a t) :=
        (hh_on a).contDiffAt (Icc_mem_nhds hα_oo.1 hα_oo.2)
      exact (angCutoff_smooth (N a) r₀).contDiffAt.mul (hh_at.comp t hα_sm)
    · push Not at ht
      have hev : (fun τ => angCutoff (N a) r₀ τ * hExt a τ) =ᶠ[𝓝 t] fun _ => 0 := by
        have hc : Continuous (fun τ => ‖direction τ - N a‖) :=
          (direction_contDiff.continuous.sub continuous_const).norm
        filter_upwards [hc.continuousAt.eventually (lt_mem_nhds (by linarith : r₀ < ‖direction t - N a‖))]
          with τ hτ
        rw [angCutoff_zero (hN_norm a) hr₀_pos hτ.le, zero_mul]
      exact contDiffAt_const.congr_of_eventuallyEq hev
  -- Step 6: Compute positive curvature floor `ρ_min > 0` on every cap `[θ₀ a - δ_t a, θ₀ a + δ_t a]`
  -- and bound `‖angCutoff (N a) r₀‖_{C^2}` so we can choose `η, ε > 0`!
  have hcurv_floor : ∃ ρ > 0, ∀ a : Fin m, ∀ t ∈ Icc (θ₀ a - δ_t a / 2) (θ₀ a + δ_t a / 2),
      ρ ≤ hloc a t ∧ ρ ≤ hloc a t + iteratedDeriv 2 (hloc a) t := by
    have hone (a : Fin m) : ∃ ρ > 0, ∀ t ∈ Icc (θ₀ a - δ_t a / 2) (θ₀ a + δ_t a / 2),
        ρ ≤ hloc a t ∧ ρ ≤ hloc a t + iteratedDeriv 2 (hloc a) t := by
      have hc1 : ContinuousOn (hloc a) (Icc (θ₀ a - δ_t a / 2) (θ₀ a + δ_t a / 2)) :=
        (hh_on a).continuousOn.mono (Icc_subset_Icc (by linarith [hδ_t a]) (by linarith [hδ_t a]))
      have hc2 : ContinuousOn (fun t => hloc a t + iteratedDeriv 2 (hloc a) t)
          (Icc (θ₀ a - δ_t a / 2) (θ₀ a + δ_t a / 2)) := by
        intro t ht
        have hsm := (hh_on a).contDiffAt (Icc_mem_nhds (a := θ₀ a - δ_t a) (b := θ₀ a + δ_t a) (x := t)
          (by linarith [ht.1, hδ_t a]) (by linarith [ht.2, hδ_t a]))
        exact (hsm.continuousAt.add (contDiffAt_iteratedDeriv' hsm 2).continuousAt).continuousWithinAt
      obtain ⟨t1, ht1, hm1⟩ := isCompact_Icc.exists_isMinOn ⟨θ₀ a, by linarith [hδ_t a], by linarith [hδ_t a]⟩ hc1
      obtain ⟨t2, ht2, hm2⟩ := isCompact_Icc.exists_isMinOn ⟨θ₀ a, by linarith [hδ_t a], by linarith [hδ_t a]⟩ hc2
      have hp1 := (hh_pos a t1 ⟨by linarith [ht1.1, hδ_t a], by linarith [ht1.2, hδ_t a]⟩).1
      have hp2 := (hh_pos a t2 ⟨by linarith [ht2.1, hδ_t a], by linarith [ht2.2, hδ_t a]⟩).2
      exact ⟨min (hloc a t1) (hloc a t2 + iteratedDeriv 2 (hloc a) t2), lt_min hp1 hp2,
        fun t ht => ⟨(min_le_left _ _).trans (hm1 ht), (min_le_right _ _).trans (hm2 ht)⟩⟩
    choose ρa hρa_pos hρa using hone
    let ρ := (Finset.univ : Finset (Fin m)).inf' Finset.univ_nonempty ρa
    exact ⟨ρ, show 0 < ρ by dsimp only [ρ]; rw [Finset.lt_inf'_iff]; intro a _; exact hρa_pos a, fun a t ht =>
      ⟨(Finset.inf'_le _ (Finset.mem_univ a)).trans (hρa a t ht).1,
       (Finset.inf'_le _ (Finset.mem_univ a)).trans (hρa a t ht).2⟩⟩
  obtain ⟨ρ_min, hρ_min, hfloor⟩ := hcurv_floor
  -- Bound `|iteratedDeriv k (angCutoff (N a) r₀) t| ≤ M_chi` uniformly on `ℝ` (by `2π`-periodicity)!
  have hchi_bdd : ∃ M : ℝ, 1 ≤ M ∧ ∀ a : Fin m, ∀ k : Fin 3, ∀ t : ℝ,
      |iteratedDeriv k.val (angCutoff (N a) r₀) t| ≤ M := by
    have hone (a : Fin m) (k : Fin 3) : ∃ M : ℝ, ∀ t : ℝ,
        |iteratedDeriv k.val (angCutoff (N a) r₀) t| ≤ M := by
      have hc : Continuous (iteratedDeriv k.val (angCutoff (N a) r₀)) :=
        (contDiff_iteratedDeriv' (angCutoff_smooth (N a) r₀) k.val).continuous
      obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 2 * Real.pi)).exists_bound_of_continuousOn hc.continuousOn
      refine ⟨M, fun t => ?_⟩
      let n : ℤ := ⌊t / (2 * Real.pi)⌋
      let s : ℝ := t - n * (2 * Real.pi)
      have hs : s ∈ Icc (0 : ℝ) (2 * Real.pi) := by
        have h2p : 0 < 2 * Real.pi := by positivity
        have hfl := Int.floor_le (t / (2 * Real.pi))
        have hlt := Int.lt_floor_add_one (t / (2 * Real.pi))
        rw [le_div_iff₀ h2p] at hfl; rw [div_lt_iff₀ h2p] at hlt
        exact ⟨by dsimp only [s]; linarith, by dsimp only [s]; linarith⟩
      have heq_f : (fun τ => angCutoff (N a) r₀ (τ + n * (2 * Real.pi))) = angCutoff (N a) r₀ := by
        funext τ; exact periodic_add_int (angCutoff_periodic (N a) r₀) τ n
      have hd_eq : iteratedDeriv k.val (angCutoff (N a) r₀) t =
          iteratedDeriv k.val (angCutoff (N a) r₀) s := by
        have h1 : iteratedDeriv k.val (fun τ => angCutoff (N a) r₀ (τ + n * (2 * Real.pi))) s =
            iteratedDeriv k.val (angCutoff (N a) r₀) (s + n * (2 * Real.pi)) :=
          congrFun (iteratedDeriv_comp_add_const k.val (angCutoff (N a) r₀) (n * (2 * Real.pi))) s
        rw [heq_f, show s + n * (2 * Real.pi) = t by dsimp only [s]; ring] at h1
        exact h1.symm
      rw [hd_eq]; simpa [Real.norm_eq_abs] using hM s hs
    choose Ma hMa using hone
    let M : ℝ := max 1 ((Finset.univ : Finset (Fin m × Fin 3)).sup' Finset.univ_nonempty
      fun p => Ma p.1 p.2)
    exact ⟨M, le_max_left _ _, fun a k t =>
      (hMa a k t).trans ((Finset.le_sup' (f := fun p : Fin m × Fin 3 => Ma p.1 p.2)
        (Finset.mem_univ (a, k))).trans (le_max_right _ _))⟩
  obtain ⟨M_chi, hM_chi_ge, hM_chi⟩ := hchi_bdd
  -- Pick `η := ρ_min / (16 * M_chi)` and choose `ε > 0` so `|h_ε^(k) - hloc^(k)| < η` on every cap!
  let η : ℝ := ρ_min / (16 * M_chi)
  have hη_pos : 0 < η := by positivity
  -- Notice `‖direction t - N a‖ ≤ 2 * r₀` holds whenever `|t - θ₀ a| ≤ 2 * r₀` (since `‖direction t - direction s‖ ≤ |t - s|`)!
  have hdir_lip (s t : ℝ) : ‖direction t - direction s‖ ≤ |t - s| := by
    have h1 : LipschitzWith 1 direction := by
      refine lipschitzWith_of_nnnorm_deriv_le (fun τ => (hasDerivAt_direction_rot90 τ).differentiableAt) fun τ => ?_
      rw [(hasDerivAt_direction_rot90 τ).deriv, ← NNReal.coe_le_coe, coe_nnnorm, norm_rot90, direction_norm]
      simp
    simpa [dist_eq_norm, Real.dist_eq] using h1.dist_le_mul t s
  -- Also whenever `‖direction t - N a‖ ≤ r₀`, `α_a a t ∈ [θ₀ a - δ_arc, θ₀ a + δ_arc]` where `δ_arc := r₀ * 2 / 3`?
  -- Actually simpler: for `t ∈ [θ₀ a - δ_cap, θ₀ a + δ_cap]` with `δ_cap = min (δ_t a / 2) (r₀ / 2)`, Wait: we need ALL `t` with `‖direction t - N a‖ ≤ r₀` to have `α_a a t` inside the interval where `gK = hloc a`!
  -- Wait: `‖direction t - N a‖ ≤ r₀` implies `|α_a a t - θ₀ a| ≤ δ_t a / 2` AND `‖direction (α_a a t) - N a‖ = ‖direction t - N a‖ ≤ r₀`!
  -- Even better: for any `s ∈ [α_a a t - r₀/2, α_a a t + r₀/2]`, `‖direction s - N a‖ ≤ ‖direction s - direction (α_a a t)‖ + ‖direction t - N a‖ ≤ r₀/2 + r₀ < 2 * r₀`!
  -- So `gK = hloc a` on `[α_a a t - r₀/2, α_a a t + r₀/2]` for EVERY `t` with `‖direction t - N a‖ ≤ r₀`!
  -- Let `w_a` be the angle radius such that `‖direction t - N a‖ ≤ r₀ → |α_a a t - θ₀ a| ≤ w_a` and `‖direction s - N a‖ ≤ 2 * r₀` on `[θ₀ a - (w_a + r₀/4), θ₀ a + (w_a + r₀/4)]`!
  -- Check: for `r₀ < 1/2`, `‖direction (θ₀ + τ) - direction θ₀‖ = 2 * |sin (τ / 2)|`. Since `|τ| ≤ π / 4`, `|sin (τ / 2)| ≥ |τ| / 3`, so `‖direction t - N a‖ ≤ r₀ → |τ| ≤ 3/2 * r₀`? Wait: for `|τ| ≤ π/2`, `sin (|τ|/2) ≥ (2/π) * (|τ|/2) = |τ|/π`, so `2 * |sin(τ/2)| ≥ (2/π) |τ|`, so `|τ| ≤ (π/2) * r₀` — wait `(π/2) * r₀ < 2 * r₀`!
  -- YES!! `|τ| ≤ 1.6 * r₀` and `1.6 * r₀ + 0.3 * r₀ = 1.9 * r₀ < 2 * r₀`!!
  -- Let's prove that crisp 5-line trig inequality: for `|τ| ≤ π / 2`, `(2 / π) * |τ| ≤ ‖direction (θ + τ) - direction θ‖`!
  have hchord_ge (θ τ : ℝ) (hτ : |τ| ≤ Real.pi / 2) :
      2 / Real.pi * |τ| ≤ ‖direction (θ + τ) - direction θ‖ := by
    have hnorm : ‖direction (θ + τ) - direction θ‖ ^ 2 = 4 * Real.sin (τ / 2) ^ 2 := by
      rw [norm_sub_direction_sq (direction_norm θ) (θ + τ)]
      have hin : inner ℝ (direction (θ + τ)) (direction θ) = Real.cos τ := by
        simp [direction, PiLp.inner_apply, Fin.sum_univ_two, Real.cos_add, Real.sin_add]
        linear_combination Real.cos τ * Real.cos_sq_add_sin_sq θ
      have hcos2 : Real.cos τ = 1 - 2 * Real.sin (τ / 2) ^ 2 := by
        have h := Real.cos_two_mul' (τ / 2)
        rw [show 2 * (τ / 2) = τ by ring] at h
        linear_combination h + Real.cos_sq_add_sin_sq (τ / 2)
      rw [hin, hcos2]; ring
    have hsin_ge : 2 / Real.pi * (|τ| / 2) ≤ |Real.sin (τ / 2)| := by
      have h2 : (0 : ℝ) < 2 := by norm_num
      have h1 : 2 / Real.pi * |τ / 2| ≤ Real.sin |τ / 2| :=
        Real.mul_le_sin (abs_nonneg _) (by rw [abs_div, abs_of_pos h2]; linarith [hτ, Real.pi_pos])
      have habs : Real.sin |τ / 2| = |Real.sin (τ / 2)| := by
        rcases le_total 0 (τ / 2) with h | h
        · rw [abs_of_nonneg h, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi h
            (by linarith [(abs_le.mp hτ).2, Real.pi_pos]))]
        · rw [abs_of_nonpos h, Real.sin_neg, abs_of_nonpos (Real.sin_nonpos_of_nonpos_of_neg_pi_le h
            (by linarith [(abs_le.mp hτ).1, Real.pi_pos]))]
      rw [habs, abs_div, abs_of_pos h2] at h1
      exact h1
    have hsq : (2 / Real.pi * |τ|) ^ 2 ≤ ‖direction (θ + τ) - direction θ‖ ^ 2 := by
      rw [hnorm]
      have : 2 * (2 / Real.pi * (|τ| / 2)) = 2 / Real.pi * |τ| := by ring
      rw [← this, mul_pow, show (2 : ℝ) ^ 2 = 4 by norm_num]
      have hnn : 0 ≤ 2 / Real.pi * (|τ| / 2) := by positivity
      have hsq1 : (2 / Real.pi * (|τ| / 2)) ^ 2 ≤ Real.sin (τ / 2) ^ 2 := by
        rw [← sq_abs (Real.sin (τ / 2))]
        nlinarith only [hsin_ge, hnn, abs_nonneg (Real.sin (τ / 2))]
      exact mul_le_mul_of_nonneg_left hsq1 (by norm_num)
    exact le_of_sq_le_sq hsq (norm_nonneg _)
  -- Now let `w₀ := Real.pi / 2 * r₀` and `δ_mol := min (r₀ / 4) (min (δ_t ...))` — wait, `w₀` might exceed `δ_t a / 2` if `r₀` wasn't shrunk; so let's define `r_fin := min r₀ (min_a (δ_t a / 4))`?
  -- Wait: we ALREADY know `‖direction t - N a‖ ≤ 2 * r₀ → |α_a a t - θ₀ a| ≤ δ_t a / 2`!
  -- And on `[θ₀ a - w_a, θ₀ a + w_a]` where `w_a := min (δ_t a / 2) (Real.pi / 2 * r₀)`, let `δ_m := min (r₀ / 8) ((Finset.univ : Finset (Fin m)).inf' Finset.univ_nonempty (fun a => δ_t a / 4))`!
  -- Check: if `‖direction t - N a‖ ≤ r₀`, then `|α_a a t - θ₀ a| ≤ w_a`!
  -- And for ANY `s ∈ [θ₀ a - (w_a + δ_m), θ₀ a + (w_a + δ_m)]`:
  --   `|s - θ₀ a| ≤ w_a + δ_m ≤ Real.pi / 2 * r₀ + r₀ / 8 < 2 * r₀` (since `π / 2 < 1.58`, `1.58 + 0.125 < 2`!)
  --   AND `|s - θ₀ a| ≤ δ_t a / 2 + δ_t a / 4 < δ_t a`!!
  --   So `‖direction s - N a‖ ≤ |s - θ₀ a| ≤ 2 * r₀` AND `s ∈ [θ₀ a - δ_t a, θ₀ a + δ_t a]`!!
  --   AND THEREFORE `gK s = hloc a s` ON THE ENTIRE INTERVAL `[θ₀ a - (w_a + δ_m), θ₀ a + (w_a + δ_m)]`!!
  let δ_m : ℝ := min (r₀ / 8) ((Finset.univ : Finset (Fin m)).inf' Finset.univ_nonempty fun a => δ_t a / 4)
  have hδ_m_pos : 0 < δ_m := lt_min (by positivity) (by rw [Finset.lt_inf'_iff]; intro a _; exact div_pos (hδ_t a) (by norm_num))
  have hδ_m_r : δ_m ≤ r₀ / 8 := min_le_left _ _
  have hδ_m_t (a : Fin m) : δ_m ≤ δ_t a / 4 :=
    (min_le_right _ _).trans (Finset.inf'_le (f := fun a => δ_t a / 4) (Finset.mem_univ a))
  let w_a (a : Fin m) : ℝ := min (δ_t a / 2) (Real.pi / 2 * r₀)
  have hgK_eq_on_w (a : Fin m) : ∀ s ∈ Icc (θ₀ a - w_a a - δ_m) (θ₀ a + w_a a + δ_m),
      gK s = hloc a s := by
    intro s hs
    have hdist : |s - θ₀ a| ≤ w_a a + δ_m := abs_le.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hlt2r : ‖direction s - N a‖ ≤ 2 * r₀ := by
      rw [← hθ₀ a]
      calc ‖direction s - direction (θ₀ a)‖ ≤ |s - θ₀ a| := hdir_lip (θ₀ a) s
        _ ≤ Real.pi / 2 * r₀ + r₀ / 8 := by linarith [min_le_right (δ_t a / 2) (Real.pi / 2 * r₀), hδ_m_r]
        _ ≤ 2 * r₀ := by nlinarith [Real.pi_lt_d2, hr₀_pos]
    have h1 := hgK_eq_loc a hlt2r
    -- Show `α_a a s = s` because `|s - θ₀ a| < π / 2`!
    have hs_ang : |s - θ₀ a| < Real.pi / 2 := by
      have : w_a a + δ_m ≤ δ_t a / 2 + δ_t a / 4 := add_le_add (min_le_left _ _) (hδ_m_t a)
      linarith [hdist, hδ_t_pi a, this, Real.pi_pos]
    have hα_id : α_a a s = s := by
      have hc_pos : 0 < Real.cos (s - θ₀ a) := Real.cos_pos_of_mem_Ioo (abs_lt.mp hs_ang)
      have hin1 : inner ℝ (N a) (direction s) = Real.cos (s - θ₀ a) := by
        rw [← hθ₀ a]; simp [direction, PiLp.inner_apply, Fin.sum_univ_two, Real.cos_sub]
      have hin2 : inner ℝ (rot90 (N a)) (direction s) = Real.sin (s - θ₀ a) := by
        rw [← hθ₀ a]; simp [direction, rot90_apply, PiLp.inner_apply, Fin.sum_univ_two, Real.sin_sub]; ring
      dsimp only [α_a]
      rw [hin1, hin2, ← Real.tan_eq_sin_div_cos, Real.arctan_tan (abs_lt.mp hs_ang).1 (abs_lt.mp hs_ang).2]
      ring
    rwa [hα_id] at h1
  -- Apply `mollify_uniform_c2_close` to every `a : Fin m`!
  have hmol_all (a : Fin m) :=
    mollify_uniform_c2_close hgK_cont (a := θ₀ a - w_a a) (b := θ₀ a + w_a a) (δ := δ_m)
      (by have : 0 ≤ w_a a := le_min (by linarith [hδ_t a]) (by positivity); linarith)
      hδ_m_pos
      ((hh_on a).mono (Icc_subset_Icc (by linarith [min_le_left (δ_t a / 2) (Real.pi / 2 * r₀), hδ_m_t a])
        (by linarith [min_le_left (δ_t a / 2) (Real.pi / 2 * r₀), hδ_m_t a])))
      (hgK_eq_on_w a) hη_pos
  choose εa hεa_pos hεa_lt hεa_close using hmol_all
  let ε : ℝ := ((Finset.univ : Finset (Fin m)).inf' Finset.univ_nonempty εa) / 2
  have hε_pos : 0 < ε := by
    apply half_pos; rw [Finset.lt_inf'_iff]; intro a _; exact hεa_pos a
  have hε_close (a : Fin m) : ∀ t ∈ Icc (θ₀ a - w_a a) (θ₀ a + w_a a), ∀ k : Fin 3,
      |iteratedDeriv k.val (mollify gK ε) t - iteratedDeriv k.val (hloc a) t| < η := by
    apply hεa_close a ε hε_pos
    have hle := Finset.inf'_le (f := εa) (Finset.mem_univ a)
    dsimp only [ε]; linarith [hle, hεa_pos a]
  -- Step 7: Define the blended `2π`-periodic smooth support function `h_fin`!
  let h_fin : ℝ → ℝ := fun t =>
    (1 - ∑ a : Fin m, angCutoff (N a) r₀ t) * (mollify gK ε t + η) +
      ∑ a : Fin m, angCutoff (N a) r₀ t * hExt a t
  have hh_fin_sm : ContDiff ℝ ∞ h_fin := by
    have hsum_chi : ContDiff ℝ ∞ (fun t => ∑ a : Fin m, angCutoff (N a) r₀ t) :=
      ContDiff.sum fun a _ => angCutoff_smooth (N a) r₀
    have hsum_p : ContDiff ℝ ∞ (fun t => ∑ a : Fin m, angCutoff (N a) r₀ t * hExt a t) :=
      ContDiff.sum fun a _ => hpiece_sm a
    exact ((contDiff_const.sub hsum_chi).mul ((mollify_smooth hgK_cont hε_pos).add contDiff_const)).add hsum_p
  have hh_fin_per : ∀ t, h_fin (t + 2 * Real.pi) = h_fin t := fun t => by
    dsimp only [h_fin]
    have h1 : ∀ a : Fin m, angCutoff (N a) r₀ (t + 2 * Real.pi) = angCutoff (N a) r₀ t :=
      fun a => angCutoff_periodic (N a) r₀ t
    have h2 : ∀ a : Fin m, hExt a (t + 2 * Real.pi) = hExt a t := fun a => by
      simp [hExt, α_a, direction_add_two_pi]
    simp [h1, h2, mollify_periodic hgK_per]
  -- Check disjointness of closed caps `‖direction t - N a‖ ≤ r₀`!
  have hcap_disj (a c : Fin m) (hca : c ≠ a) {t : ℝ} (ht : ‖direction t - N a‖ ≤ r₀) :
      r₀ < ‖direction t - N c‖ := by
    have hsep := hr_sep a c hca
    have htri : ‖N a - N c‖ ≤ ‖direction t - N a‖ + ‖direction t - N c‖ := by
      have : N a - N c = -(direction t - N a) + (direction t - N c) := by abel
      rw [this]; exact (norm_add_le _ _).trans (by rw [norm_neg])
    linarith [hr₀_le_rcap a]
  -- Check positivity `h_fin t > 0` AND strict curvature `h_fin t + h_fin'' t > 0` for ALL `t : ℝ`!
  have hpos_curv (t : ℝ) : 0 < h_fin t ∧ 0 < h_fin t + iteratedDeriv 2 h_fin t := by
    by_cases hcap : ∃ a : Fin m, ‖direction t - N a‖ ≤ r₀
    · obtain ⟨a, ha⟩ := hcap
      -- Near `t`, ALL other `angCutoff (N c) r₀` (`c ≠ a`) vanish identically, AND `hExt a = hloc a ∘ α_a a`!
      have hα_in_w : α_a a t ∈ Icc (θ₀ a - w_a a) (θ₀ a + w_a a) := by
        have hang := hr_ang a t (by linarith [hr₀_le_rcap a])
        have hdir := hα_dir a (by linarith)
        have hτ : |α_a a t - θ₀ a| ≤ Real.pi / 2 * r₀ := by
          have hle_pi : |α_a a t - θ₀ a| ≤ Real.pi / 2 := by
            have := abs_le.mp hang.2; rw [abs_le]; constructor <;>
              (dsimp only [α_a]; linarith [hδ_t_pi a])
          have hch := hchord_ge (θ₀ a) (α_a a t - θ₀ a) hle_pi
          rw [show θ₀ a + (α_a a t - θ₀ a) = α_a a t by ring, hdir, hθ₀ a] at hch
          have hpi : 0 < Real.pi := Real.pi_pos
          have : 2 / Real.pi * |α_a a t - θ₀ a| ≤ r₀ := hch.trans ha
          rw [div_mul_eq_mul_div, div_le_iff₀ hpi] at this
          linarith
        have habs_w : |α_a a t - θ₀ a| ≤ w_a a :=
          le_min (by simpa [α_a] using hang.2) hτ
        exact ⟨by linarith [(abs_le.mp habs_w).1], by linarith [(abs_le.mp habs_w).2]⟩
      -- Shift `t` by a multiple of `2π` to `s := α_a a t` so `h_fin` equals `hloc a + (1 - χ_a) * (h_ε + η - hloc a)` near `s`!
      let s : ℝ := α_a a t
      obtain ⟨k_per, hk_per⟩ := direction_eq_iff_exists_int (hα_dir a (by linarith))
      -- `s = t + k_per * (2 * π)` so `h_fin` and `h_fin''` at `t` equal those at `s`!
      have hshift_eq (m_d : ℕ) : iteratedDeriv m_d h_fin t = iteratedDeriv m_d h_fin s := by
        dsimp only [s]; rw [hk_per]; exact (iteratedDeriv_periodic_shift hh_fin_per m_d t k_per).symm
      have hval_eq : h_fin t = h_fin s := by simpa [iteratedDeriv_zero] using hshift_eq 0
      rw [hval_eq, hshift_eq 2]
      -- Near `s`: `h_fin τ = hloc a τ + (1 - angCutoff (N a) r₀ τ) * (mollify gK ε τ + η - hloc a τ)`!
      let χ : ℝ → ℝ := fun τ => 1 - angCutoff (N a) r₀ τ
      let Δ : ℝ → ℝ := fun τ => mollify gK ε τ + η - hloc a τ
      have hs_cap : ‖direction s - N a‖ ≤ r₀ := by rwa [hα_dir a (by linarith)]
      have hev_s : h_fin =ᶠ[𝓝 s] fun τ => hloc a τ + χ τ * Δ τ := by
        have hc (c : Fin m) : Continuous (fun τ => ‖direction τ - N c‖) :=
          (direction_contDiff.continuous.sub continuous_const).norm
        have hother : ∀ᶠ τ in 𝓝 s, ∀ c : Fin m, c ≠ a → angCutoff (N c) r₀ τ = 0 := by
          rw [eventually_all]; intro c
          by_cases hca : c ≠ a
          · filter_upwards [(hc c).continuousAt.eventually (lt_mem_nhds (hcap_disj a c hca hs_cap))] with τ hτ _
            exact angCutoff_zero (hN_norm c) hr₀_pos hτ.le
          · exact Eventually.of_forall fun _ h => absurd h hca
        have hs_ang : |s - θ₀ a| < Real.pi / 2 := by
          have : w_a a ≤ δ_t a / 2 := min_le_left _ _
          rw [abs_lt]; constructor <;> linarith [hα_in_w.1, hα_in_w.2, hδ_t_pi a]
        filter_upwards [hother,
          (hc a).continuousAt.eventually (gt_mem_nhds (by linarith : ‖direction s - N a‖ < 3 / 2 * r₀)),
          Ioo_mem_nhds (a := θ₀ a - Real.pi / 2) (b := θ₀ a + Real.pi / 2)
            (by linarith [(abs_lt.mp hs_ang).1]) (by linarith [(abs_lt.mp hs_ang).2])] with τ hoth hτ_cap hτ_ang
        have hα_τ : α_a a τ = τ := by
          have h1 : |τ - θ₀ a| < Real.pi / 2 := abs_lt.mpr ⟨by linarith [hτ_ang.1], by linarith [hτ_ang.2]⟩
          have hin1 : inner ℝ (N a) (direction τ) = Real.cos (τ - θ₀ a) := by
            rw [← hθ₀ a]; simp [direction, PiLp.inner_apply, Fin.sum_univ_two, Real.cos_sub]
          have hin2 : inner ℝ (rot90 (N a)) (direction τ) = Real.sin (τ - θ₀ a) := by
            rw [← hθ₀ a]; simp [direction, rot90_apply, PiLp.inner_apply, Fin.sum_univ_two, Real.sin_sub]; ring
          dsimp only [α_a]
          rw [hin1, hin2, ← Real.tan_eq_sin_div_cos, Real.arctan_tan (abs_lt.mp h1).1 (abs_lt.mp h1).2]; ring
        have hsum1 : ∑ c : Fin m, angCutoff (N c) r₀ τ = angCutoff (N a) r₀ τ :=
          Finset.sum_eq_single a (fun c _ hca => hoth c hca) (fun ha' => absurd (Finset.mem_univ a) ha')
        have hsum2 : ∑ c : Fin m, angCutoff (N c) r₀ τ * hExt c τ =
            angCutoff (N a) r₀ τ * hloc a τ := by
          rw [Finset.sum_eq_single a (fun c _ hca => by rw [hoth c hca, zero_mul])
            (fun ha' => absurd (Finset.mem_univ a) ha')]
          simp [hExt, hτ_cap.le, hα_τ]
        dsimp only [h_fin, χ, Δ]; rw [hsum1, hsum2]; ring
      have hs_Icc_half : s ∈ Icc (θ₀ a - δ_t a / 2) (θ₀ a + δ_t a / 2) :=
        ⟨by linarith [hα_in_w.1, min_le_left (δ_t a / 2) (Real.pi / 2 * r₀)],
         by linarith [hα_in_w.2, min_le_left (δ_t a / 2) (Real.pi / 2 * r₀)]⟩
      have hΔ0 : |Δ s| < 2 * η := by
        have h0 := hε_close a s hα_in_w 0
        simp only [Fin.val_zero, iteratedDeriv_zero] at h0
        dsimp only [Δ]; rw [show mollify gK ε s + η - hloc a s = (mollify gK ε s - hloc a s) + η by ring]
        exact (abs_add_le _ _).trans_lt (by rw [abs_of_pos hη_pos]; linarith only [h0, hη_pos])
      have hχ_0 : 0 ≤ χ s ∧ χ s ≤ 1 :=
        ⟨by linarith only [angCutoff_le_one (N a) r₀ s], by linarith only [angCutoff_nonneg (N a) r₀ s]⟩
      have hval_s : h_fin s = hloc a s + χ s * Δ s := hev_s.self_of_nhds
      have hpos_s : 0 < h_fin s := by
        rw [hval_s]
        have h1 : |χ s * Δ s| ≤ 2 * η := by
          rw [abs_mul, abs_of_nonneg hχ_0.1]; nlinarith only [hχ_0.1, hχ_0.2, hΔ0, abs_nonneg (Δ s)]
        have hfl := (hfloor a s hs_Icc_half).1
        have h2η : 2 * η < ρ_min := by
          dsimp only [η]; rw [mul_div_assoc', div_lt_iff₀ (by positivity : (0 : ℝ) < 16 * M_chi)]
          nlinarith only [hM_chi_ge, hρ_min]
        linarith only [(abs_le.mp h1).1, hfl, h2η]
      -- Compute 2nd derivative via Leibniz rule!
      have hχ_sm : ContDiffAt ℝ ∞ χ s := contDiffAt_const.sub (angCutoff_smooth (N a) r₀).contDiffAt
      have hhloc_s : ContDiffAt ℝ ∞ (hloc a) s :=
        (hh_on a).contDiffAt (Icc_mem_nhds (by linarith [hs_Icc_half.1, hδ_t a]) (by linarith [hs_Icc_half.2, hδ_t a]))
      have hΔ_sm : ContDiffAt ℝ ∞ Δ s :=
        ((mollify_smooth hgK_cont hε_pos).contDiffAt.add contDiffAt_const).sub hhloc_s
      have hd2_eq : iteratedDeriv 2 h_fin s =
          iteratedDeriv 2 (hloc a) s +
            (iteratedDeriv 2 χ s * Δ s + 2 * deriv χ s * deriv Δ s + χ s * iteratedDeriv 2 Δ s) := by
        rw [hev_s.iteratedDeriv_eq 2]
        have hadd : iteratedDeriv 2 (fun τ => hloc a τ + χ τ * Δ τ) s =
            iteratedDeriv 2 (hloc a) s + iteratedDeriv 2 (fun τ => χ τ * Δ τ) s :=
          iteratedDeriv_fun_add (hhloc_s.of_le (by simp)) ((hχ_sm.mul hΔ_sm).of_le (by simp))
        have hmul : iteratedDeriv 2 (fun τ => χ τ * Δ τ) s =
            iteratedDeriv 2 χ s * Δ s + 2 * deriv χ s * deriv Δ s + χ s * iteratedDeriv 2 Δ s := by
          rw [iteratedDeriv_fun_mul (hχ_sm.of_le (by simp)) (hΔ_sm.of_le (by simp))]
          simp [Finset.sum_range_succ, Nat.choose, iteratedDeriv_zero, iteratedDeriv_one]; ring
        rw [hadd, hmul]
      have hΔ1 : |deriv Δ s| < η := by
        have h1 := hε_close a s hα_in_w 1
        simp only [Fin.val_one, iteratedDeriv_one] at h1
        have hd : deriv Δ s = deriv (mollify gK ε) s - deriv (hloc a) s := by
          have h_m := ((mollify_smooth hgK_cont hε_pos).differentiable (by simp) s).hasDerivAt
          have h_l := (hhloc_s.differentiableAt (by simp)).hasDerivAt
          exact ((h_m.add_const η).fun_sub h_l).deriv
        rwa [hd]
      have hΔ2 : |iteratedDeriv 2 Δ s| < η := by
        have h2 := hε_close a s hα_in_w 2
        have hd : iteratedDeriv 2 Δ s = iteratedDeriv 2 (mollify gK ε) s - iteratedDeriv 2 (hloc a) s := by
          have h1 : iteratedDeriv 2 (fun τ => (mollify gK ε τ + η) - hloc a τ) s =
              iteratedDeriv 2 (fun τ => mollify gK ε τ + η) s - iteratedDeriv 2 (hloc a) s :=
            iteratedDeriv_fun_sub (((mollify_smooth hgK_cont hε_pos).contDiffAt.add contDiffAt_const).of_le (by simp))
              (hhloc_s.of_le (by simp))
          have h2' : iteratedDeriv 2 (fun τ => mollify gK ε τ + η) s = iteratedDeriv 2 (mollify gK ε) s := by
            rw [iteratedDeriv_fun_add ((mollify_smooth hgK_cont hε_pos).contDiffAt.of_le (by simp))
              (contDiffAt_const (n := (2 : ℕ)) (c := η)), iteratedDeriv_const]
            simp
          exact h1.trans (by rw [h2'])
        rwa [hd]
      have hχ1 : |deriv χ s| ≤ M_chi := by
        have hd : deriv χ s = -deriv (angCutoff (N a) r₀) s := by
          dsimp only [χ]
          exact ((((angCutoff_smooth (N a) r₀).differentiable (by simp) s).hasDerivAt).const_sub (1 : ℝ)).deriv
        rw [hd, abs_neg, ← iteratedDeriv_one]; exact hM_chi a 1 s
      have hχ2 : |iteratedDeriv 2 χ s| ≤ M_chi := by
        have hd : iteratedDeriv 2 χ s = -iteratedDeriv 2 (angCutoff (N a) r₀) s := by
          rw [iteratedDeriv_fun_sub (contDiffAt_const (n := (2 : ℕ)) (c := (1 : ℝ)))
            ((angCutoff_smooth (N a) r₀).contDiffAt.of_le (by simp)), iteratedDeriv_const]
          simp
        rw [hd, abs_neg]; exact hM_chi a 2 s
      have herr_bd : |χ s * Δ s + (iteratedDeriv 2 χ s * Δ s + 2 * deriv χ s * deriv Δ s +
          χ s * iteratedDeriv 2 Δ s)| < ρ_min := by
        have t1 : |χ s * Δ s| ≤ 2 * η := by
          rw [abs_mul, abs_of_nonneg hχ_0.1]; nlinarith only [hχ_0.1, hχ_0.2, hΔ0, abs_nonneg (Δ s)]
        have t2 : |iteratedDeriv 2 χ s * Δ s| ≤ 2 * M_chi * η := by
          rw [abs_mul]; nlinarith only [hχ2, hΔ0, abs_nonneg (Δ s), hM_chi_ge, hη_pos]
        have t3 : |2 * deriv χ s * deriv Δ s| ≤ 2 * M_chi * η := by
          rw [abs_mul, abs_mul, abs_of_pos two_pos]
          nlinarith only [hχ1, hΔ1, abs_nonneg (deriv Δ s), hM_chi_ge, hη_pos]
        have t4 : |χ s * iteratedDeriv 2 Δ s| ≤ η := by
          rw [abs_mul, abs_of_nonneg hχ_0.1]
          nlinarith only [hχ_0.1, hχ_0.2, hΔ2, abs_nonneg (iteratedDeriv 2 Δ s)]
        have hsum_le : |χ s * Δ s + (iteratedDeriv 2 χ s * Δ s + 2 * deriv χ s * deriv Δ s +
            χ s * iteratedDeriv 2 Δ s)| ≤ (3 + 4 * M_chi) * η := by
          have hab1 := abs_add_le (χ s * Δ s)
            (iteratedDeriv 2 χ s * Δ s + 2 * deriv χ s * deriv Δ s + χ s * iteratedDeriv 2 Δ s)
          have hab2 := abs_add_le (iteratedDeriv 2 χ s * Δ s + 2 * deriv χ s * deriv Δ s)
            (χ s * iteratedDeriv 2 Δ s)
          have hab3 := abs_add_le (iteratedDeriv 2 χ s * Δ s) (2 * deriv χ s * deriv Δ s)
          linarith only [hab1, hab2, hab3, t1, t2, t3, t4]
        have hlt : (3 + 4 * M_chi) * η < ρ_min := by
          dsimp only [η]; rw [mul_div_assoc', div_lt_iff₀ (by positivity : (0 : ℝ) < 16 * M_chi)]
          nlinarith only [hM_chi_ge, hρ_min]
        exact lt_of_le_of_lt hsum_le hlt
      refine ⟨hpos_s, ?_⟩
      rw [hval_s, hd2_eq]
      have hfl := (hfloor a s hs_Icc_half).2
      linarith only [(abs_lt.mp herr_bd).1, hfl]
    · -- Strictly outside ALL closed caps `‖direction t - N a‖ ≤ r₀`!
      push Not at hcap
      have hev_out : h_fin =ᶠ[𝓝 t] fun τ => mollify gK ε τ + η := by
        have hzero : ∀ᶠ τ in 𝓝 t, ∀ a : Fin m, angCutoff (N a) r₀ τ = 0 := by
          rw [eventually_all]; intro a
          have hc : Continuous (fun τ => ‖direction τ - N a‖) :=
            (direction_contDiff.continuous.sub continuous_const).norm
          filter_upwards [hc.continuousAt.eventually (lt_mem_nhds (hcap a))] with τ hτ
          exact angCutoff_zero (hN_norm a) hr₀_pos hτ.le
        filter_upwards [hzero] with τ hτ
        dsimp only [h_fin]
        simp [hτ]
      have hval : h_fin t = mollify gK ε t + η := hev_out.self_of_nhds
      have hd2 : iteratedDeriv 2 h_fin t = iteratedDeriv 2 (mollify gK ε) t := by
        rw [hev_out.iteratedDeriv_eq 2,
          iteratedDeriv_fun_add ((mollify_smooth hgK_cont hε_pos).contDiffAt.of_le (by simp))
            (contDiffAt_const (n := (2 : ℕ)) (c := η)),
          iteratedDeriv_const]
        simp
      have hmol_nn : 0 ≤ mollify gK ε t := mollify_nonneg (fun τ => hK_nonneg _) hε_pos t
      have hmol_cv : 0 ≤ mollify gK ε t + iteratedDeriv 2 (mollify gK ε) t :=
        mollify_curv_nonneg hgK_cont hgK_conv hε_pos t
      exact ⟨by linarith, by linarith⟩
  -- Step 8: Lift `h_fin` to `h : P → ℝ` and verify `StrongGauge`, symmetry, `supportPt`, and `GraphAt`!
  let h : P → ℝ := liftAngular h_fin
  have hh_dir : h ∘ direction = h_fin := by funext t; exact liftAngular_direction hh_fin_per t
  have hh_sg : StrongGauge h := by
    apply strongGauge_of_angular_pos (liftAngular_posHom hh_fin_per)
      (fun y hy => liftAngular_smooth hh_fin_sm hh_fin_per hy)
    · intro t; rw [liftAngular_direction hh_fin_per]; exact (hpos_curv t).1
    · intro t; rw [liftAngular_direction hh_fin_per, hh_dir]; exact (hpos_curv t).2
  refine ⟨h, hh_sg, ?_, ?_⟩
  · -- Central symmetry → `Homogeneous h`!
    rintro ⟨ι, hι⟩
    apply liftAngular_homogeneous
    -- First show `K = -K`, hence `gK (t + π) = gK t`!
    have hK_sym : ∀ w, w ∈ K ↔ -w ∈ K := by
      have hdir_sym : ∀ w ∈ K, -w ∈ K := by
        rintro w (rfl | hwU)
        · exact Or.inl (by simp)
        · rw [mem_iUnion] at hwU; obtain ⟨a, s, hs, rfl⟩ := hwU
          refine Or.inr (mem_iUnion.mpr ⟨ι a, -s, ⟨by linarith [hs.2], by linarith [hs.1]⟩, ?_⟩)
          have h1 := hι a
          dsimp only [γ, arc]
          rw [h1.1, h1.2.2.1, h1.2.2.2 (-s), neg_neg]
          ext c; simp [PiLp.neg_apply, PiLp.add_apply, PiLp.smul_apply]; ring
      intro w; exact ⟨hdir_sym w, fun h => by simpa using hdir_sym (-w) h⟩
    have hgK_pi : ∀ t, gK (t + Real.pi) = gK t := fun t => by
      dsimp only [gK, hK]; rw [direction_add_pi]
      congr 1; ext y; constructor
      · rintro ⟨w, hw, rfl⟩; exact ⟨-w, (hK_sym w).mp hw, by simp⟩
      · rintro ⟨w, hw, rfl⟩; exact ⟨-w, (hK_sym w).mp hw, by simp⟩
    intro t
    dsimp only [h_fin]
    have hsum_chi : ∑ a : Fin m, angCutoff (N a) r₀ (t + Real.pi) =
        ∑ a : Fin m, angCutoff (N a) r₀ t := by
      rw [← Equiv.sum_comp ι]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [(hι a).2.1, angCutoff_neg_add_pi]
    have hsum_piece : ∑ a : Fin m, angCutoff (N a) r₀ (t + Real.pi) * hExt a (t + Real.pi) =
        ∑ a : Fin m, angCutoff (N a) r₀ t * hExt a t := by
      rw [← Equiv.sum_comp ι]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [(hι a).2.1, angCutoff_neg_add_pi]
      by_cases ht : ‖direction t - N a‖ ≤ 3 / 2 * r₀
      · have ht_pi : ‖direction (t + Real.pi) - N (ι a)‖ ≤ 3 / 2 * r₀ := by
          rw [direction_add_pi, (hι a).2.1, show -direction t - -N a = -(direction t - N a) by abel,
            norm_neg]; exact ht
        have heq1 : hExt a t = gK t := by
          simp only [hExt, ht, ↓reduceIte]; exact (hgK_eq_loc a (by linarith)).symm
        have heq2 : hExt (ι a) (t + Real.pi) = gK (t + Real.pi) := by
          simp only [hExt, ht_pi, ↓reduceIte]; exact (hgK_eq_loc (ι a) (by linarith)).symm
        rw [heq1, heq2, hgK_pi]
      · have ht_pi : ¬ ‖direction (t + Real.pi) - N (ι a)‖ ≤ 3 / 2 * r₀ := by
          rw [direction_add_pi, (hι a).2.1, show -direction t - -N a = -(direction t - N a) by abel,
            norm_neg]; exact ht
        simp [hExt, ht, ht_pi]
    rw [hsum_chi, hsum_piece, mollify_periodic hgK_pi]
  · -- Verify `supportPt h (θ a s) = arc (x a) (b a) (f a) s` and `GraphAt` for EVERY `a : Fin m`!
    intro a
    have hθ_sm_a : ContDiffAt ℝ ∞ (θ a) 0 :=
      (hθ_on a).contDiffAt (Icc_mem_nhds (neg_lt_zero.mpr (hδ_u a)) (hδ_u a))
    have hh_eq_core : (h ∘ direction) =ᶠ[𝓝 (θ₀ a)] hloc a := by
      rw [hh_dir]
      have hcap_nhds : ∀ᶠ τ in 𝓝 (θ₀ a), ‖direction τ - N a‖ < r₀ / 2 := by
        have hc : Continuous (fun τ => ‖direction τ - N a‖) :=
          (direction_contDiff.continuous.sub continuous_const).norm
        have h0 : ‖direction (θ₀ a) - N a‖ = 0 := by rw [hθ₀ a, sub_self, norm_zero]
        exact hc.continuousAt.eventually (gt_mem_nhds (show (fun τ => ‖direction τ - N a‖) (θ₀ a) < r₀ / 2 by
          dsimp only; rw [h0]; exact half_pos hr₀_pos))
      have hother : ∀ᶠ τ in 𝓝 (θ₀ a), ∀ c : Fin m, c ≠ a → angCutoff (N c) r₀ τ = 0 := by
        rw [eventually_all]; intro c
        by_cases hca : c ≠ a
        · filter_upwards [hcap_nhds] with τ hτ _
          exact angCutoff_zero (hN_norm c) hr₀_pos (hcap_disj a c hca (by linarith)).le
        · exact Eventually.of_forall fun _ h => absurd h hca
      filter_upwards [hcap_nhds, hother,
        Ioo_mem_nhds (a := θ₀ a - Real.pi / 4) (b := θ₀ a + Real.pi / 4)
          (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])] with τ hτ hoth hτ_ang
      have h1_chi : angCutoff (N a) r₀ τ = 1 := angCutoff_one (hN_norm a) hr₀_pos hτ.le
      have hsum1 : ∑ c : Fin m, angCutoff (N c) r₀ τ = 1 := by
        rw [Finset.sum_eq_single a (fun c _ hca => hoth c hca)
          (fun ha' => absurd (Finset.mem_univ a) ha'), h1_chi]
      have hα_τ : α_a a τ = τ := by
        have h1 : |τ - θ₀ a| < Real.pi / 2 :=
          abs_lt.mpr ⟨by linarith [hτ_ang.1, Real.pi_pos], by linarith [hτ_ang.2, Real.pi_pos]⟩
        have hin1 : inner ℝ (N a) (direction τ) = Real.cos (τ - θ₀ a) := by
          rw [← hθ₀ a]; simp [direction, PiLp.inner_apply, Fin.sum_univ_two, Real.cos_sub]
        have hin2 : inner ℝ (rot90 (N a)) (direction τ) = Real.sin (τ - θ₀ a) := by
          rw [← hθ₀ a]; simp [direction, rot90_apply, PiLp.inner_apply, Fin.sum_univ_two, Real.sin_sub]; ring
        dsimp only [α_a]
        rw [hin1, hin2, ← Real.tan_eq_sin_div_cos, Real.arctan_tan (abs_lt.mp h1).1 (abs_lt.mp h1).2]; ring
      have hsum2 : ∑ c : Fin m, angCutoff (N c) r₀ τ * hExt c τ = hloc a τ := by
        rw [Finset.sum_eq_single a (fun c _ hca => by rw [hoth c hca, zero_mul])
          (fun ha' => absurd (Finset.mem_univ a) ha'), h1_chi, one_mul]
        simp [hExt, show ‖direction τ - N a‖ ≤ 3 / 2 * r₀ by linarith, hα_τ]
      dsimp only [h_fin]; rw [hsum1, sub_self, zero_mul, zero_add, hsum2]
    have hsup_core : ∀ᶠ τ in 𝓝 (θ₀ a), supportPt h τ = γ a (u a τ) := by
      filter_upwards [hh_eq_core, hh_eq_core.eventually_nhds,
        Icc_mem_nhds (a := θ₀ a - δ_t a) (b := θ₀ a + δ_t a)
          (by linarith [hδ_t a]) (by linarith [hδ_t a])] with τ hτ hτ_nhds hτ_Icc
      have hτ_ev : (h ∘ direction) =ᶠ[𝓝 τ] hloc a := hτ_nhds
      rw [supportPt_eq hh_sg τ, show h (direction τ) = (h ∘ direction) τ from rfl, hτ,
        hτ_ev.deriv_eq]
      exact hsup_eq a τ hτ_Icc
    -- Show `u a (θ a s) = s` for all `s` near `0` (by uniqueness on the local homeomorph, or even simpler: `θ a` is injective near `0` because `u a` is left-inverse of `θ a` on `θ a ⁻¹' Icc`? Wait: we know `θ a (u a τ) = τ` for `τ` near `θ₀ a` AND `u a` is continuous with `u a (θ₀ a) = 0`, wait: `θ a` is strictly monotone near `0` because `deriv (θ a) 0 ≠ 0`? Let's check!).
    -- Even better: `inner (direction (θ a s)) (γ a s) = h (direction (θ a s))` is NOT needed if we just note `u a (θ a s) = s` near `0`!
    -- Wait: from `θ a (u a τ) = τ` near `θ₀ a` and `deriv (u a) (θ₀ a) ≠ 0`, `u a` maps a neighborhood of `θ₀ a` onto a neighborhood of `0`!
    -- Wait: `hstrict` wasn't exported from `local_support_of_arc`, so check if `θ a` is injective near `0`:
    -- We have `hsup_eq` and `hθ_orth`! Even simpler: differentiate `τ ↦ θ a (u a τ) = τ` at `θ₀ a` to get `deriv (u a) (θ₀ a) ≠ 0`, hence by 1D open mapping (`HasStrictFDerivAt.toOpenPartialHomeomorph` on `u a` at `θ₀ a`!), `u a` is surjective onto `𝓝 0`, so every `s` near `0` has `s = u a τ` for some `τ` near `θ₀ a`, hence `θ a s = θ a (u a τ) = τ`, hence `u a (θ a s) = u a τ = s`!!
    have hθ_tend : Tendsto (θ a) (𝓝 (0 : ℝ)) (𝓝 (θ₀ a)) := by
      simpa [hθ_at0 a] using hθ_sm_a.continuousAt.tendsto
    have hu_θ_id : ∀ᶠ s in 𝓝 (0 : ℝ), u a (θ a s) = s := by
      have hu_sm_a : ContDiffAt ℝ ∞ (u a) (θ₀ a) :=
        (hu_on a).contDiffAt (Icc_mem_nhds (by linarith [hδ_t a]) (by linarith [hδ_t a]))
      have hd_comp : HasDerivAt (fun τ => θ a (u a τ)) (deriv (θ a) 0 * deriv (u a) (θ₀ a)) (θ₀ a) := by
        have hθ_at : HasDerivAt (θ a) (deriv (θ a) 0) (u a (θ₀ a)) := by
          rw [hu0 a]; exact (hθ_sm_a.differentiableAt (by simp)).hasDerivAt
        exact show HasDerivAt (θ a ∘ u a) _ (θ₀ a) from
          hθ_at.comp (θ₀ a) ((hu_sm_a.differentiableAt (by simp)).hasDerivAt)
      have hd_id : HasDerivAt (fun τ => θ a (u a τ)) 1 (θ₀ a) :=
        (hasDerivAt_id (θ₀ a)).congr_of_eventuallyEq
          (Filter.eventually_of_mem (Icc_mem_nhds (by linarith [hδ_t a]) (by linarith [hδ_t a]))
            fun τ hτ => (hu_inv a τ hτ).2)
      have hmul : deriv (θ a) 0 * deriv (u a) (θ₀ a) = 1 := hd_comp.unique hd_id
      have hdu_ne : deriv (u a) (θ₀ a) ≠ 0 := right_ne_zero_of_mul (by rw [hmul]; exact one_ne_zero)
      let Lu : ℝ ≃L[ℝ] ℝ := ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 (deriv (u a) (θ₀ a)) hdu_ne)
      have hst : HasStrictFDerivAt (u a) (Lu : ℝ →L[ℝ] ℝ) (θ₀ a) := by
        have h1 := (hu_sm_a.hasStrictDerivAt (by simp)).hasStrictFDerivAt
        convert h1 using 1; ext; simp [Lu, smul_eq_mul]
      let locU := hst.toOpenPartialHomeomorph (u a)
      have h0_tgt : (0 : ℝ) ∈ locU.target := by
        rw [← hu0 a]; exact locU.map_source hst.mem_toOpenPartialHomeomorph_source
      have hloc_inv_tend : Tendsto locU.symm (𝓝 (0 : ℝ)) (𝓝 (θ₀ a)) := by
        have h0_eq : locU.symm 0 = θ₀ a := by
          rw [← hu0 a]; exact locU.left_inv hst.mem_toOpenPartialHomeomorph_source
        simpa [h0_eq] using (locU.continuousAt_symm h0_tgt).tendsto
      filter_upwards [locU.open_target.mem_nhds h0_tgt,
        hloc_inv_tend.eventually (Icc_mem_nhds (a := θ₀ a - δ_t a) (b := θ₀ a + δ_t a)
          (by linarith [hδ_t a]) (by linarith [hδ_t a]))] with s hs_tgt hs_Icc
      have h1 : u a (locU.symm s) = s := locU.right_inv hs_tgt
      have h2 : θ a s = locU.symm s := by conv_lhs => rw [← h1]; exact (hu_inv a (locU.symm s) hs_Icc).2
      rw [h2, h1]
    have hsup_arc : ∀ᶠ s in 𝓝 (0 : ℝ), supportPt h (θ a s) = γ a s := by
      filter_upwards [hθ_tend.eventually hsup_core, hu_θ_id] with s hs1 hs2
      rw [hs1, hs2]
    -- Finally deduce `GraphAt (frontier (body (dual h) 0)) (x a) (b a) (f a)` from `graphAt_of_support`!
    have hc₀ : axisCos (b a) (θ₀ a) ≠ 0 := by
      intro h0
      have h1 := htan a
      rw [← hθ₀ a] at h1
      cases hba : b a
      · simp [hba, axisCos] at h0
        simp [hba, basisVec, direction, PiLp.inner_apply, Fin.sum_univ_two, h0] at h1
        have hsq := Real.cos_sq_add_sin_sq (θ₀ a)
        rw [h0, h1] at hsq; norm_num at hsq
      · simp [hba, axisCos] at h0
        simp [hba, basisVec, direction, PiLp.inner_apply, Fin.sum_univ_two, h0] at h1
        have hsq := Real.cos_sq_add_sin_sq (θ₀ a)
        rw [h0, h1] at hsq; norm_num at hsq
    obtain ⟨g, hg_gr, _⟩ := graphAt_of_support hh_sg (t₀ := θ₀ a) (b₀ := b a) hc₀
    have hsup0 : supportPt h (θ₀ a) = x a := by
      have := hsup_arc.self_of_nhds
      rw [hθ_at0 a] at this; simpa [γ, arc, hf0 a] using this
    rw [hsup0] at hg_gr
    have hfg : f a =ᶠ[𝓝 (0 : ℝ)] g := by
      have hγ_tend : Tendsto (γ a) (𝓝 (0 : ℝ)) (𝓝 (x a)) := by
        have hc : ContinuousAt (γ a) 0 :=
          continuousAt_const.add ((continuousAt_id.smul continuousAt_const).add
            ((hf_sm a).continuousAt.smul continuousAt_const))
        simpa [γ, arc, hf0 a] using hc.tendsto
      filter_upwards [hsup_arc, hγ_tend.eventually hg_gr.2.2.2] with s hs_eq hs_gr
      have hmem : γ a s ∈ frontier (StrongGauge.body (StrongGauge.dual h) 0) := by
        rw [← hs_eq]; exact supportPt_mem_frontier hh_sg (θ a s)
      have hiff := hs_gr.mp hmem
      have ha1 : along (b a) (γ a s - x a) = s := by
        cases hba : b a <;> simp [γ, arc, along, basisVec, hba]
      have ha2 : along (!(b a)) (γ a s - x a) = f a s := by
        cases hba : b a <;> simp [γ, arc, along, basisVec, hba]
      rwa [ha1, ha2] at hiff
    have hgraph_a : GraphAt (frontier (StrongGauge.body (StrongGauge.dual h) 0)) (x a) (b a) (f a) := by
      refine ⟨hg_gr.1, hf0 a, hf_ev a, ?_⟩
      have halong_tend : Tendsto (fun y : P => along (b a) (y - x a)) (𝓝 (x a)) (𝓝 (0 : ℝ)) := by
        have hc : Continuous (fun y : P => along (b a) (y - x a)) := by
          cases hba : b a <;> simp only [along, Bool.false_eq_true, ↓reduceIte]
          · exact (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 0).comp (continuous_id.sub continuous_const)
          · exact (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 1).comp (continuous_id.sub continuous_const)
        have h0 : along (b a) 0 = 0 := by cases b a <;> simp [along]
        simpa [sub_self, h0] using (hc.continuousAt (x := x a)).tendsto
      filter_upwards [hg_gr.2.2.2, halong_tend.eventually hfg] with y hy hfeq
      rw [hy, hfeq]
    exact ⟨θ a, by rw [hθ_at0 a, hθ₀ a], hθ_sm_a, hsup_arc,
      Filter.eventually_of_mem (Icc_mem_nhds (neg_lt_zero.mpr (hδ_u a)) (hδ_u a)) (hθ_orth a),
      hgraph_a⟩

end MinkowskiBilliard.V4
