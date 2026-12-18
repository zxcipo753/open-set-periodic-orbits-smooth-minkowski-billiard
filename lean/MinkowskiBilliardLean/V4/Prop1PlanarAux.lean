module

public import MinkowskiBilliardLean.V4.Prop1Holder
public import MinkowskiBilliardLean.V4.PlanarRealize
public import MinkowskiBilliardLean.V4.Order4Reconstruct
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Algebra.Polynomial.Roots

/-! Auxiliary analytic and algebraic lemmas for Proposition 1 in the plane (`d = 2`):
1. Exact angular Taylor jets of `capBumpEven` (`tanBumpVal`, `capBumpEven_ang_deriv_*`),
2. Exact 0..3 angular derivatives of quadratic norms `√(l cos² θ + sin² θ)` (`quad_support_derivs`),
3. Homogeneous binary polynomial vanishing from `n + 1` evaluations (`IsHomogBinary`, `R3/R4/R5_homog`,
   `solveJetSlice_vanish_all`),
4. Support identity `support (body (dual h) 0) = h` and `GraphAt` germ uniqueness (`graphAt_eventuallyEq`). -/

@[expose] public section
noncomputable section
open Set Filter Topology Function Real
open scoped ContDiff RealInnerProductSpace
namespace MinkowskiBilliard.V4.Prop1P

open V3 V3.Planar V4

/-! ### Part 1: Angular Taylor jets of `capBumpEven` -/

/-- Exact local angular profile of `capBumpEven (direction a) (⟪rot90 (direction a), ·⟫^m / m!) m δ`
evaluated at `direction (a + u)`. -/
def tanBumpVal (m : ℕ) (u : ℝ) : ℝ :=
  Real.cos u * Real.tan u ^ m / (m.factorial : ℝ)

private lemma contDiffAt_deriv_infty_r {f : ℝ → ℝ} {x : ℝ} (hf : ContDiffAt ℝ ∞ f x) :
    ContDiffAt ℝ ∞ (deriv f) x := by
  have h1 : ContDiffAt ℝ ∞ (fun y => (fderiv ℝ f y) (1 : ℝ)) x :=
    (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff.contDiffAt.comp x (hf.fderiv_right (m := ∞) (by simp))
  have heq : (fun y => (fderiv ℝ f y) (1 : ℝ)) = deriv f := funext fun y => by simp [fderiv_eq_smul_deriv]
  rwa [heq] at h1

private lemma nat_le_infty (k : ℕ) : (k : ℕ∞ω) ≤ ∞ :=
  WithTop.coe_le_coe.mpr le_top

private lemma iteratedDeriv_comp_neg_zero {f : ℝ → ℝ} (hf : ContDiffAt ℝ ∞ f 0) :
    ∀ k : ℕ, iteratedDeriv k (fun u => f (-u)) 0 = (-1 : ℝ) ^ k * iteratedDeriv k f 0
  | 0 => by simp [iteratedDeriv_zero]
  | k + 1 => by
      have hev : deriv (fun u => f (-u)) =ᶠ[𝓝 0] fun u => -deriv f (-u) := by
        have hcont : Tendsto (fun u : ℝ => -u) (𝓝 (0 : ℝ)) (𝓝 (0 : ℝ)) := by
          simpa using (continuous_neg.continuousAt (x := (0 : ℝ))).tendsto
        filter_upwards [hcont.eventually ((hf.of_le (by decide : (2 : ℕ∞ω) ≤ ∞)).eventually (by simp))] with u hu
        have hd : HasDerivAt (fun t => f (-t)) (deriv f (-u) * (-1)) u :=
          show HasDerivAt (f ∘ fun t => -t) _ u from (hu.differentiableAt (by decide)).hasDerivAt.comp u (hasDerivAt_neg u)
        simpa using hd.deriv
      rw [iteratedDeriv_succ', hev.iteratedDeriv_eq k]
      have hneg_eq : (fun u => -deriv f (-u)) = fun u => (-1 : ℝ) * deriv f (-u) := by funext u; ring
      rw [hneg_eq, iteratedDeriv_const_mul_field, iteratedDeriv_comp_neg_zero (contDiffAt_deriv_infty_r hf) k,
        ← iteratedDeriv_succ']
      ring

private lemma iteratedDeriv_sin_pow_zero :
    ∀ (m k : ℕ), k ≤ m → iteratedDeriv k (fun u => Real.sin u ^ m) 0 = if k = m then (m.factorial : ℝ) else 0
  | 0, k, hk => by
      have hk0 : k = 0 := Nat.eq_zero_of_le_zero hk
      subst hk0; simp [iteratedDeriv_zero]
  | m + 1, k, hk => by
      have hfun : (fun u => Real.sin u ^ (m + 1)) = (fun u => Real.sin u) * (fun u => Real.sin u ^ m) := by
        funext u; simp [pow_succ']
      rw [hfun, iteratedDeriv_mul (Real.contDiff_sin.contDiffAt.of_le (nat_le_infty k))
        ((Real.contDiff_sin.pow m).contDiffAt.of_le (nat_le_infty k))]
      have hterm : ∀ i ∈ Finset.range (k + 1),
          (k.choose i : ℝ) * iteratedDeriv i Real.sin 0 * iteratedDeriv (k - i) (fun u => Real.sin u ^ m) 0 =
          if k = m + 1 ∧ i = 1 then ((m + 1).factorial : ℝ) else 0 := by
        intro i hi
        have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        by_cases hi0 : i = 0
        · subst hi0; simp [iteratedDeriv_zero]
        · by_cases hi1 : i = 1
          · subst hi1
            have hle : k - 1 ≤ m := by omega
            rw [iteratedDeriv_one, Real.deriv_sin, Real.cos_zero, mul_one,
              iteratedDeriv_sin_pow_zero m (k - 1) hle]
            by_cases hkm : k = m + 1
            · subst hkm
              simp only [Nat.add_sub_cancel, ↓reduceIte, and_self, Nat.choose_one_right, Nat.factorial_succ]
              push_cast; ring
            · have hne : k - 1 ≠ m := by omega
              simp [hne, hkm]
          · have hlt : k - i < m := by omega
            rw [iteratedDeriv_sin_pow_zero m (k - i) hlt.le]
            simp [hlt.ne, hi1]
      rw [Finset.sum_congr rfl hterm]
      by_cases hkm : k = m + 1
      · subst hkm
        simp only [true_and]
        rw [Finset.sum_ite_eq' (Finset.range (m + 1 + 1)) 1 (fun _ => ((m + 1).factorial : ℝ))]
        have h1mem : (1 : ℕ) ∈ Finset.range (m + 1 + 1) := Finset.mem_range.mpr (by omega)
        simp [h1mem]
      · simp [hkm]

theorem tanBumpVal_smooth {m : ℕ} (hm : 1 ≤ m) : ContDiffAt ℝ ∞ (tanBumpVal m) 0 := by
  have hev : tanBumpVal m =ᶠ[𝓝 0] fun u => Real.sin u ^ m / (Real.cos u ^ (m - 1) * (m.factorial : ℝ)) := by
    filter_upwards [Real.continuous_cos.continuousAt.eventually_ne (by simp : Real.cos 0 ≠ 0)] with u hu
    dsimp only [tanBumpVal]
    rw [Real.tan_eq_sin_div_cos, div_pow]
    cases m with
    | zero => omega
    | succ k =>
      simp only [Nat.add_sub_cancel]
      field_simp [hu, pow_ne_zero k hu]
      ring
  have hden : Real.cos 0 ^ (m - 1) * (m.factorial : ℝ) ≠ 0 := by
    simp [Nat.factorial_ne_zero]
  have hsm : ContDiffAt ℝ ∞ (fun u => Real.sin u ^ m / (Real.cos u ^ (m - 1) * (m.factorial : ℝ))) 0 :=
    (Real.contDiff_sin.pow m).contDiffAt.div ((Real.contDiff_cos.pow (m - 1)).contDiffAt.mul contDiffAt_const) hden
  exact hsm.congr_of_eventuallyEq hev

theorem tanBumpVal_iteratedDeriv_le (m : ℕ) (hm : 1 ≤ m) :
    ∀ k : ℕ, k ≤ m → iteratedDeriv k (tanBumpVal m) 0 = if k = m then 1 else 0 := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro hkm
    have hev : (fun u => Real.cos u ^ (m - 1) * tanBumpVal m u) =ᶠ[𝓝 0]
        fun u => ((m.factorial : ℝ)⁻¹) * Real.sin u ^ m := by
      filter_upwards [Real.continuous_cos.continuousAt.eventually_ne (by simp : Real.cos 0 ≠ 0)] with u hu
      dsimp only [tanBumpVal]
      rw [Real.tan_eq_sin_div_cos, div_pow]
      cases m with
      | zero => omega
      | succ n =>
        simp only [Nat.add_sub_cancel]
        field_simp [hu, pow_ne_zero n hu]
        ring
    have h1 := hev.iteratedDeriv_eq k
    rw [iteratedDeriv_const_mul_field, iteratedDeriv_sin_pow_zero m k hkm] at h1
    have hmul := iteratedDeriv_mul (x := (0 : ℝ)) (n := k)
      ((Real.contDiff_cos.pow (m - 1)).contDiffAt.of_le (nat_le_infty k))
      ((tanBumpVal_smooth hm).of_le (nat_le_infty k))
    change iteratedDeriv k (fun u => Real.cos u ^ (m - 1) * tanBumpVal m u) 0 = _ at hmul
    rw [hmul] at h1
    have hsum_eq : ∑ i ∈ Finset.range (k + 1),
        (k.choose i : ℝ) * iteratedDeriv i (fun u => Real.cos u ^ (m - 1)) 0 *
          iteratedDeriv (k - i) (tanBumpVal m) 0 =
        iteratedDeriv k (tanBumpVal m) 0 := by
      rw [Finset.sum_eq_single 0]
      · simp [iteratedDeriv_zero]
      · intro i hi hi0
        have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        have hlt : k - i < k := by omega
        have hne : k - i ≠ m := by omega
        rw [ih (k - i) hlt (by omega)]; simp [hne]
      · intro h0; exact absurd (Finset.mem_range.mpr (Nat.succ_pos k)) h0
    rw [hsum_eq] at h1
    rw [h1]
    by_cases heq : k = m
    · subst heq; simp [inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k) : (k.factorial : ℝ) ≠ 0)]
    · simp [heq]

theorem tanBumpVal_iteratedDeriv_succ {m : ℕ} (hm : 1 ≤ m) :
    iteratedDeriv (m + 1) (tanBumpVal m) 0 = 0 := by
  have hev : (fun u => tanBumpVal m (-u)) = fun u => (-1 : ℝ) ^ m * tanBumpVal m u := by
    funext u
    dsimp only [tanBumpVal]
    rw [Real.cos_neg, Real.tan_neg, neg_pow]; ring
  have h1 := iteratedDeriv_comp_neg_zero (tanBumpVal_smooth hm) (m + 1)
  rw [hev, iteratedDeriv_const_mul_field] at h1
  have hsign : (-1 : ℝ) ^ (m + 1) = -((-1 : ℝ) ^ m) := by rw [pow_succ]; ring
  rw [hsign] at h1
  have hne : (-1 : ℝ) ^ m ≠ 0 := pow_ne_zero m (by norm_num)
  have h2 : (-1 : ℝ) ^ m * (2 * iteratedDeriv (m + 1) (tanBumpVal m) 0) = 0 := by linarith
  linarith [(mul_eq_zero.mp h2).resolve_left hne]

/-- Tangent-hyperplane monomial `⟪rot90 (direction a), w⟫^m / m!`. -/
def angMono (a : ℝ) (m : ℕ) (w : P) : ℝ :=
  ⟪rot90 (direction a), w⟫ ^ m / (m.factorial : ℝ)

theorem angMono_smooth (a : ℝ) (m : ℕ) : ContDiff ℝ ∞ (angMono a m) :=
  ((innerSL ℝ (rot90 (direction a))).contDiff.pow m).div_const _

theorem angMono_hom (a : ℝ) (m : ℕ) (r : ℝ) (w : P) : angMono a m (r • w) = r ^ m * angMono a m w := by
  simp only [angMono, real_inner_smul_right, mul_pow]; ring

theorem capBumpEven_ang_eq_near (a : ℝ) (m : ℕ) {δ : ℝ} (hδ0 : 0 < δ) :
    (capBumpEven (direction a) (angMono a m) m δ ∘ direction) =ᶠ[𝓝 a]
      fun u => tanBumpVal m (u - a) := by
  have hnear := capBumpEven_eq_near (direction_norm a) (angMono_hom a m) hδ0
  have htend : Tendsto direction (𝓝 a) (𝓝 (direction a)) := direction_smooth.continuous.continuousAt.tendsto
  have hcos_pos : ∀ᶠ u in 𝓝 a, 0 < Real.cos (u - a) :=
    (Real.continuous_cos.comp (continuous_id.sub continuous_const)).continuousAt.eventually
      (lt_mem_nhds (by simp : (0 : ℝ) < Real.cos (a - a)))
  filter_upwards [htend.eventually hnear, hcos_pos] with u hu hcp
  rw [Function.comp_apply, hu]
  have hc : ⟪direction a, direction u⟫ = Real.cos (u - a) := by
    simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, direction, Real.cos_sub, mul_comm]
  have hs : ⟪rot90 (direction a), direction u⟫ = Real.sin (u - a) := by
    simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, direction, rot90_apply,
      Real.sin_sub]; ring
  have hrot_orth : ⟪rot90 (direction a), direction a⟫ = 0 := by
    simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, direction, rot90_apply]; ring
  dsimp only [angMono, tanBumpVal]
  rw [real_inner_smul_right, inner_sub_right, real_inner_smul_right, hc, hs, hrot_orth, mul_zero, sub_zero,
    inv_mul_eq_div, Real.tan_eq_sin_div_cos]
  ring

theorem capBumpEven_ang_deriv_self (a : ℝ) (m : ℕ) {δ : ℝ} (hδ0 : 0 < δ) (k : ℕ) :
    iteratedDeriv k (capBumpEven (direction a) (angMono a m) m δ ∘ direction) a =
      iteratedDeriv k (tanBumpVal m) 0 := by
  rw [(capBumpEven_ang_eq_near a m hδ0).iteratedDeriv_eq k,
    iteratedDeriv_comp_sub_const k (tanBumpVal m) a]
  dsimp only; rw [sub_self]

theorem capBumpEven_ang_zero_near {a b : ℝ} (m : ℕ) {δ : ℝ} (hδ0 : 0 < δ)
    (hsep : 2 * δ < ‖direction b - ⟪direction a, direction b⟫ • direction a‖) :
    (capBumpEven (direction a) (angMono a m) m δ ∘ direction) =ᶠ[𝓝 b] fun _ => 0 := by
  have habs : |⟪direction a, direction b⟫| ≤ 1 := by
    have h := abs_real_inner_le_norm (direction a) (direction b)
    rwa [direction_norm, direction_norm, mul_one] at h
  have hlt : δ * |⟪direction a, direction b⟫| < ‖direction b - ⟪direction a, direction b⟫ • direction a‖ := by
    nlinarith
  have hcont_l : ContinuousAt (fun x : P => δ * |⟪direction a, x⟫|) (direction b) :=
    continuousAt_const.mul (innerSL ℝ (direction a)).continuous.abs.continuousAt
  have hcont_r : ContinuousAt (fun x : P => ‖x - ⟪direction a, x⟫ • direction a‖) (direction b) :=
    (continuous_id.sub ((innerSL ℝ (direction a)).continuous.smul continuous_const)).norm.continuousAt
  have hzero : ∀ᶠ x in 𝓝 (direction b), capBumpEven (direction a) (angMono a m) m δ x = 0 := by
    filter_upwards [hcont_l.eventually_lt hcont_r hlt] with x hx
    have h_half (z : P) (hz : δ * |⟪direction a, z⟫| < ‖z - ⟪direction a, z⟫ • direction a‖) :
        capBump (direction a) (angMono a m) m δ z = 0 := by
      dsimp only [capBump, capProto]
      split_ifs with hyp
      · rw [inner_capScale (direction_norm a)] at hyp
        rw [perp_capScale (direction_norm a), inner_capScale (direction_norm a), smul_comm]
        have hgt1 : 1 < ‖δ⁻¹ • ((⟪direction a, z⟫)⁻¹ • (z - ⟪direction a, z⟫ • direction a))‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hδ0.le),
            Real.norm_of_nonneg (inv_nonneg.mpr hyp.le), ← mul_assoc, ← mul_inv, inv_mul_eq_div,
            lt_div_iff₀ (mul_pos hδ0 hyp), one_mul]
          rw [abs_of_pos hyp] at hz; linarith
        have hsq : 1 ≤ ‖δ⁻¹ • ((⟪direction a, z⟫)⁻¹ • (z - ⟪direction a, z⟫ • direction a))‖ ^ 2 := by nlinarith
        rw [Real.smoothTransition.zero_of_nonpos (by linarith)]; ring
      · ring
    have hx_neg : δ * |⟪direction a, -x⟫| < ‖-x - ⟪direction a, -x⟫ • direction a‖ := by
      rw [inner_neg_right, abs_neg, neg_smul, sub_neg_eq_add, show -x + ⟪direction a, x⟫ • direction a =
        -(x - ⟪direction a, x⟫ • direction a) by abel, norm_neg]
      exact hx
    unfold capBumpEven
    rw [h_half x hx, h_half (-x) hx_neg, add_zero]
  have htend : Tendsto direction (𝓝 b) (𝓝 (direction b)) := direction_smooth.continuous.continuousAt.tendsto
  exact htend.eventually hzero

/-! ### Part 2: Exact 0..3 angular derivatives of quadratic norms `√(l cos² θ + sin² θ)` -/

private lemma deriv_mul_at3 {u v : ℝ → ℝ} {θ : ℝ} (hu : ContDiffAt ℝ ∞ u θ) (hv : ContDiffAt ℝ ∞ v θ) :
    deriv (fun t => u t * v t) θ = deriv u θ * v θ + u θ * deriv v θ ∧
    iteratedDeriv 2 (fun t => u t * v t) θ =
      iteratedDeriv 2 u θ * v θ + 2 * deriv u θ * deriv v θ + u θ * iteratedDeriv 2 v θ ∧
    iteratedDeriv 3 (fun t => u t * v t) θ =
      iteratedDeriv 3 u θ * v θ + 3 * iteratedDeriv 2 u θ * deriv v θ +
      3 * deriv u θ * iteratedDeriv 2 v θ + u θ * iteratedDeriv 3 v θ := by
  have h1 := iteratedDeriv_mul (x := θ) (n := 1) (hu.of_le (nat_le_infty 1)) (hv.of_le (nat_le_infty 1))
  have h2 := iteratedDeriv_mul (x := θ) (n := 2) (hu.of_le (nat_le_infty 2)) (hv.of_le (nat_le_infty 2))
  have h3 := iteratedDeriv_mul (x := θ) (n := 3) (hu.of_le (nat_le_infty 3)) (hv.of_le (nat_le_infty 3))
  have hfun : u * v = fun t => u t * v t := rfl
  rw [hfun, iteratedDeriv_one] at h1
  rw [hfun] at h2 h3
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    Nat.sub_zero, Nat.sub_self, show 2 - 1 = 1 by decide,
    iteratedDeriv_zero, iteratedDeriv_one,
    Nat.choose_zero_right, Nat.choose_self, Nat.choose_one_right, show Nat.choose 3 2 = 3 by decide,
    Nat.cast_one, Nat.cast_ofNat, one_mul] at h1 h2 h3
  exact ⟨by linarith, by linarith, by linarith⟩

theorem quad_support_derivs {l : ℝ} (hl : 0 < l) (θ : ℝ) :
    let f : ℝ → ℝ := fun u => Real.sqrt (l * Real.cos u ^ 2 + Real.sin u ^ 2)
    f θ ^ 2 = l * Real.cos θ ^ 2 + Real.sin θ ^ 2 ∧
    0 < f θ ∧
    deriv f θ = ((1 - l) * Real.sin θ * Real.cos θ) / f θ ∧
    iteratedDeriv 2 f θ = ((1 - l) * (Real.cos θ ^ 2 - Real.sin θ ^ 2) - deriv f θ ^ 2) / f θ ∧
    iteratedDeriv 3 f θ =
      (-4 * (1 - l) * Real.sin θ * Real.cos θ - 3 * deriv f θ * iteratedDeriv 2 f θ) / f θ := by
  dsimp only
  let Q : ℝ → ℝ := fun u => l * Real.cos u ^ 2 + Real.sin u ^ 2
  let f : ℝ → ℝ := fun u => Real.sqrt (Q u)
  have hQ_pos (u : ℝ) : 0 < Q u := by
    dsimp only [Q]
    have hcs : Real.cos u ^ 2 + Real.sin u ^ 2 = 1 := Real.cos_sq_add_sin_sq u
    have hmin : min l 1 * (Real.cos u ^ 2 + Real.sin u ^ 2) ≤ l * Real.cos u ^ 2 + Real.sin u ^ 2 := by
      have h1 : min l 1 ≤ l := min_le_left _ _
      have h2 : min l 1 ≤ 1 := min_le_right _ _
      nlinarith [sq_nonneg (Real.cos u), sq_nonneg (Real.sin u)]
    have hm_pos : 0 < min l 1 := lt_min hl one_pos
    rw [hcs, mul_one] at hmin
    linarith
  have hQ_sm : ContDiff ℝ ∞ Q := (contDiff_const.mul (Real.contDiff_cos.pow 2)).add (Real.contDiff_sin.pow 2)
  have hf_sm : ContDiffAt ℝ ∞ f θ := hQ_sm.contDiffAt.sqrt (hQ_pos θ).ne'
  have hf_pos : 0 < f θ := Real.sqrt_pos.mpr (hQ_pos θ)
  have hf_sq : (fun u => f u * f u) = Q := by
    funext u; rw [← sq]; exact Real.sq_sqrt (hQ_pos u).le
  have hQ_eq : Q = fun u => l + (1 - l) * Real.sin u ^ 2 := by
    funext u; dsimp only [Q]; nlinarith [Real.cos_sq_add_sin_sq u]
  have hQ1 : deriv Q = fun u => 2 * (1 - l) * Real.sin u * Real.cos u := by
    funext u; rw [hQ_eq]
    have hd : HasDerivAt (fun t => l + (1 - l) * Real.sin t ^ 2) (0 + (1 - l) * (2 * Real.sin u ^ 1 * Real.cos u)) u :=
      (hasDerivAt_const u l).add (((Real.hasDerivAt_sin u).pow 2).const_mul (1 - l))
    rw [hd.deriv]; ring
  have hQ2 : iteratedDeriv 2 Q = fun u => 2 * (1 - l) * (Real.cos u ^ 2 - Real.sin u ^ 2) := by
    funext u; rw [iteratedDeriv_succ, iteratedDeriv_one, hQ1]
    have hd : HasDerivAt (fun t => (2 * (1 - l)) * (Real.sin t * Real.cos t))
        ((2 * (1 - l)) * (Real.cos u * Real.cos u + Real.sin u * (-Real.sin u))) u :=
      ((Real.hasDerivAt_sin u).mul (Real.hasDerivAt_cos u)).const_mul (2 * (1 - l))
    have hfun : (fun t => 2 * (1 - l) * Real.sin t * Real.cos t) = fun t => (2 * (1 - l)) * (Real.sin t * Real.cos t) := by
      funext t; ring
    rw [hfun, hd.deriv]; ring
  have hQ3 : iteratedDeriv 3 Q = fun u => -8 * (1 - l) * Real.sin u * Real.cos u := by
    funext u; rw [iteratedDeriv_succ, hQ2]
    have hd : HasDerivAt (fun t => (2 * (1 - l)) * (Real.cos t ^ 2 - Real.sin t ^ 2))
        ((2 * (1 - l)) * (2 * Real.cos u ^ 1 * (-Real.sin u) - 2 * Real.sin u ^ 1 * Real.cos u)) u :=
      (((Real.hasDerivAt_cos u).pow 2).sub ((Real.hasDerivAt_sin u).pow 2)).const_mul (2 * (1 - l))
    rw [hd.deriv]; ring
  have hfd := deriv_mul_at3 hf_sm hf_sm
  rw [hf_sq] at hfd
  refine ⟨Real.sq_sqrt (hQ_pos θ).le, hf_pos, ?_, ?_, ?_⟩
  · change deriv f θ = ((1 - l) * Real.sin θ * Real.cos θ) / f θ
    have h1 := hfd.1; rw [hQ1] at h1; dsimp only at h1
    field_simp [hf_pos.ne']; linarith
  · change iteratedDeriv 2 f θ = ((1 - l) * (Real.cos θ ^ 2 - Real.sin θ ^ 2) - deriv f θ ^ 2) / f θ
    have h2 := hfd.2.1; rw [hQ2] at h2; dsimp only at h2
    field_simp [hf_pos.ne']; linarith
  · change iteratedDeriv 3 f θ = (-4 * (1 - l) * Real.sin θ * Real.cos θ - 3 * deriv f θ * iteratedDeriv 2 f θ) / f θ
    have h3 := hfd.2.2; rw [hQ3] at h3; dsimp only at h3
    field_simp [hf_pos.ne']; linarith

/-! ### Part 3: Homogeneous binary polynomials & Vandermonde full-space vanishing -/

/-- `F : P → ℝ` is a homogeneous binary polynomial of degree `n` in `(v 0, v 1)`. -/
def IsHomogBinary (n : ℕ) (F : P → ℝ) : Prop :=
  ∃ c : Fin (n + 1) → ℝ, ∀ v : P, F v = ∑ k : Fin (n + 1), c k * v 0 ^ (n - k.val) * v 1 ^ k.val

namespace IsHomogBinary

theorem zero (n : ℕ) : IsHomogBinary n (fun _ => 0) :=
  ⟨fun _ => 0, fun _ => by simp⟩

theorem add {n : ℕ} {F G : P → ℝ} (hF : IsHomogBinary n F) (hG : IsHomogBinary n G) :
    IsHomogBinary n (fun v => F v + G v) := by
  obtain ⟨cF, hcF⟩ := hF; obtain ⟨cG, hcG⟩ := hG
  refine ⟨fun k => cF k + cG k, fun v => ?_⟩
  dsimp only; rw [hcF v, hcG v, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => by ring

theorem sub {n : ℕ} {F G : P → ℝ} (hF : IsHomogBinary n F) (hG : IsHomogBinary n G) :
    IsHomogBinary n (fun v => F v - G v) := by
  obtain ⟨cF, hcF⟩ := hF; obtain ⟨cG, hcG⟩ := hG
  refine ⟨fun k => cF k - cG k, fun v => ?_⟩
  dsimp only; rw [hcF v, hcG v, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => by ring

theorem neg {n : ℕ} {F : P → ℝ} (hF : IsHomogBinary n F) :
    IsHomogBinary n (fun v => -F v) := by
  obtain ⟨c, hc⟩ := hF
  refine ⟨fun k => -c k, fun v => ?_⟩
  dsimp only; rw [hc v, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ => by ring

theorem const_mul {n : ℕ} (a : ℝ) {F : P → ℝ} (hF : IsHomogBinary n F) :
    IsHomogBinary n (fun v => a * F v) := by
  obtain ⟨c, hc⟩ := hF
  refine ⟨fun k => a * c k, fun v => ?_⟩
  dsimp only; rw [hc v, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => by ring

theorem sum {ι : Type*} [Fintype ι] {n : ℕ} {F : ι → P → ℝ} (hF : ∀ i, IsHomogBinary n (F i)) :
    IsHomogBinary n (fun v => ∑ i : ι, F i v) := by
  classical
  choose c hc using hF
  refine ⟨fun k => ∑ i : ι, c i k, fun v => ?_⟩
  dsimp only; simp_rw [hc, Finset.sum_mul]
  rw [Finset.sum_comm]

theorem lin (a b : ℝ) : IsHomogBinary 1 (fun v => a * v 0 + b * v 1) := by
  refine ⟨![a, b], fun v => ?_⟩
  rw [Fin.sum_univ_two]; simp

theorem mul {m n : ℕ} {F G : P → ℝ} (hF : IsHomogBinary m F) (hG : IsHomogBinary n G) :
    IsHomogBinary (m + n) (fun v => F v * G v) := by
  obtain ⟨cF, hcF⟩ := hF; obtain ⟨cG, hcG⟩ := hG
  refine ⟨fun k => ∑ a : Fin (m + 1), ∑ b : Fin (n + 1), if a.val + b.val = k.val then cF a * cG b else 0, fun v => ?_⟩
  dsimp only; rw [hcF v, hcG v, Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  calc ∑ a : Fin (m + 1), ∑ b : Fin (n + 1), (cF a * v 0 ^ (m - a.val) * v 1 ^ a.val) *
        (cG b * v 0 ^ (n - b.val) * v 1 ^ b.val)
      = ∑ a : Fin (m + 1), ∑ b : Fin (n + 1), ∑ k : Fin (m + n + 1),
          (if a.val + b.val = k.val then cF a * cG b else 0) * v 0 ^ (m + n - k.val) * v 1 ^ k.val := by
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        have hlt : a.val + b.val < m + n + 1 := by omega
        rw [Finset.sum_eq_single ⟨a.val + b.val, hlt⟩]
        · simp only [↓reduceIte]
          have hsub : m + n - (a.val + b.val) = (m - a.val) + (n - b.val) := by omega
          rw [hsub, pow_add, pow_add]; ring
        · intro k _ hk
          have hne : a.val + b.val ≠ k.val := fun h => hk (Fin.ext h.symm)
          simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
    _ = ∑ k : Fin (m + n + 1),
          (∑ a : Fin (m + 1), ∑ b : Fin (n + 1), if a.val + b.val = k.val then cF a * cG b else 0) *
          v 0 ^ (m + n - k.val) * v 1 ^ k.val := by
        have h1 : ∀ a : Fin (m + 1),
            (∑ b : Fin (n + 1), ∑ k : Fin (m + n + 1),
              (if a.val + b.val = k.val then cF a * cG b else 0) * v 0 ^ (m + n - k.val) * v 1 ^ k.val) =
            ∑ k : Fin (m + n + 1), ∑ b : Fin (n + 1),
              (if a.val + b.val = k.val then cF a * cG b else 0) * v 0 ^ (m + n - k.val) * v 1 ^ k.val :=
          fun a => Finset.sum_comm
        simp_rw [h1]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => ?_
        simp_rw [Finset.sum_mul]

theorem pow {m : ℕ} {F : P → ℝ} (hF : IsHomogBinary m F) :
    ∀ k : ℕ, IsHomogBinary (k * m) (fun v => F v ^ k)
  | 0 => ⟨fun _ => 1, fun v => by dsimp only; rw [pow_zero]; rw [show 0 * m = 0 by ring, Fin.sum_univ_one]; simp⟩
  | k + 1 => by
      have h := (pow hF k).mul hF
      have heq : (fun v => F v ^ (k + 1)) = fun v => F v ^ k * F v := by funext v; rw [pow_succ]
      rw [heq, Nat.succ_mul]
      exact h

theorem eq_zero_of_eval {n : ℕ} {F : P → ℝ} (hF : IsHomogBinary n F)
    (heval : ∀ m : Fin (n + 1), F !₂[(1 : ℝ), (m.val : ℝ)] = 0) :
    ∀ v : P, F v = 0 := by
  obtain ⟨c, hc⟩ := hF
  let q : Polynomial ℝ := ∑ k : Fin (n + 1), Polynomial.C (c k) * Polynomial.X ^ k.val
  have hdeg : q.natDegree ≤ n :=
    Polynomial.natDegree_sum_le_of_forall_le _ _ fun k _ =>
      (Polynomial.natDegree_C_mul_X_pow_le (c k) k.val).trans (Nat.le_of_lt_succ k.isLt)
  have hroots : ∀ m : Fin (n + 1), q.eval (m.val : ℝ) = 0 := by
    intro m
    have hm := heval m
    rw [hc] at hm
    simpa [q, Polynomial.eval_finsetSum, Matrix.cons_val_zero, Matrix.cons_val_one, one_pow, mul_one] using hm
  have hq0 : q = 0 := by
    by_contra hne
    let S : Finset ℝ := Finset.image (fun m : Fin (n + 1) => (m.val : ℝ)) Finset.univ
    have hcard : S.card = n + 1 := by
      rw [Finset.card_image_of_injective _ (fun a b h => Fin.ext (Nat.cast_injective h)), Finset.card_univ, Fintype.card_fin]
    have hsub : S.val ≤ q.roots := by
      rw [Multiset.le_iff_subset S.nodup]
      intro x hx
      obtain ⟨m, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_def.mpr hx)
      exact (Polynomial.mem_roots hne).mpr (hroots m)
    have hle := Multiset.card_le_card hsub
    have hbd := Polynomial.card_roots' q
    have hS_val : S.val.card = n + 1 := hcard
    omega
  have hc0 (k : Fin (n + 1)) : c k = 0 := by
    have h1 := congrArg (fun p : Polynomial ℝ => p.coeff k.val) hq0
    simp only [q, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      Polynomial.coeff_zero, mul_ite, mul_one, mul_zero] at h1
    rw [Finset.sum_eq_single k] at h1
    · simpa using h1
    · intro j _ hjk
      have hne : k.val ≠ j.val := fun h => hjk (Fin.ext h.symm)
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ k) h
  intro v; rw [hc v]; simp [hc0]

end IsHomogBinary

theorem linFormVec_homog (dv ev : Six) (i : Idx) :
    IsHomogBinary 1 (fun v => linFormVec dv ev v i) :=
  IsHomogBinary.lin (linForm dv ev i).1 (linForm dv ev i).2

theorem solveBlock4_homog {n : ℕ} (dv ev : Six) {rhs : P → Six}
    (hrhs : ∀ i, IsHomogBinary n (fun v => rhs v i)) (i : Idx) :
    IsHomogBinary n (fun v => solveBlock4 dv ev (rhs v) i) := by
  have h10 : ((1 : Fin 3) = 0) = False := by decide
  have h20 : ((2 : Fin 3) = 0) = False := by decide
  have h21 : ((2 : Fin 3) = 1) = False := by decide
  have hR2 : IsHomogBinary n (fun v => rhs v (2, false) -
      ev (2, false) * (rhs v (2, true) / dv (2, true)) -
      ev (1, true) * (rhs v (1, true) / dv (1, true))) := by
    have heq : (fun v => rhs v (2, false) -
        ev (2, false) * (rhs v (2, true) / dv (2, true)) -
        ev (1, true) * (rhs v (1, true) / dv (1, true))) =
        fun v => rhs v (2, false) - (ev (2, false) / dv (2, true)) * rhs v (2, true) -
          (ev (1, true) / dv (1, true)) * rhs v (1, true) := by funext v; ring
    rw [heq]; exact ((hrhs _).sub ((hrhs _).const_mul _)).sub ((hrhs _).const_mul _)
  have hxf2 : IsHomogBinary n (fun v => (rhs v (2, false) -
      ev (2, false) * (rhs v (2, true) / dv (2, true)) -
      ev (1, true) * (rhs v (1, true) / dv (1, true))) / schurDiag dv ev 2) := by
    have heq : (fun v => (rhs v (2, false) -
        ev (2, false) * (rhs v (2, true) / dv (2, true)) -
        ev (1, true) * (rhs v (1, true) / dv (1, true))) / schurDiag dv ev 2) =
        fun v => (schurDiag dv ev 2)⁻¹ * (rhs v (2, false) -
          ev (2, false) * (rhs v (2, true) / dv (2, true)) -
          ev (1, true) * (rhs v (1, true) / dv (1, true))) := by funext v; ring
    rw [heq]; exact hR2.const_mul _
  rcases i with ⟨j, sg⟩
  cases sg
  · rcases fin3_cases' j with rfl | rfl | rfl
    · exact IsHomogBinary.zero n
    · exact IsHomogBinary.zero n
    · simpa [solveBlock4, h20, h21, show (2 : Fin 3) - 1 = 1 by decide] using hxf2
  · rcases fin3_cases' j with rfl | rfl | rfl
    · have heq : (fun v => solveBlock4 dv ev (rhs v) (0, true)) = fun v => (dv (0, true))⁻¹ * rhs v (0, true) := by
        funext v; simp [solveBlock4]; ring
      rw [heq]; exact (hrhs _).const_mul _
    · have heq : (fun v => solveBlock4 dv ev (rhs v) (1, true)) =
          fun v => (dv (1, true))⁻¹ * rhs v (1, true) +
            (-ev (1, true) / dv (1, true)) * ((rhs v (2, false) -
              ev (2, false) * (rhs v (2, true) / dv (2, true)) -
              ev (1, true) * (rhs v (1, true) / dv (1, true))) / schurDiag dv ev 2) := by
        funext v; simp [solveBlock4, h10]; ring
      rw [heq]; exact ((hrhs _).const_mul _).add (hxf2.const_mul _)
    · have heq : (fun v => solveBlock4 dv ev (rhs v) (2, true)) =
          fun v => (dv (2, true))⁻¹ * rhs v (2, true) +
            (-ev (2, false) / dv (2, true)) * ((rhs v (2, false) -
              ev (2, false) * (rhs v (2, true) / dv (2, true)) -
              ev (1, true) * (rhs v (1, true) / dv (1, true))) / schurDiag dv ev 2) := by
        funext v; simp [solveBlock4, h20, h21]; ring
      rw [heq]; exact ((hrhs _).const_mul _).add (hxf2.const_mul _)

private lemma inner_homog {m n : ℕ} {A B : P → P}
    (hA : ∀ c : Fin 2, IsHomogBinary m (fun v => A v c))
    (hB : ∀ c : Fin 2, IsHomogBinary n (fun v => B v c)) :
    IsHomogBinary (m + n) (fun v => inner ℝ (A v) (B v)) := by
  have heq : (fun v => inner ℝ (A v) (B v)) = fun v => A v 0 * B v 0 + A v 1 * B v 1 := by
    funext v; simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]; ring
  rw [heq]; exact ((hA 0).mul (hB 0)).add ((hA 1).mul (hB 1))

private lemma vec_smul_homog {n : ℕ} {f : P → ℝ} (hf : IsHomogBinary n f) (w : P) (c : Fin 2) :
    IsHomogBinary n (fun v => (f v • w) c) := by
  have heq : (fun v => (f v • w) c) = fun v => w c * f v := by funext v; simp [PiLp.smul_apply, mul_comm]
  rw [heq]; exact hf.const_mul _

private lemma vec_add_homog {n : ℕ} {A B : P → P}
    (hA : ∀ c : Fin 2, IsHomogBinary n (fun v => A v c))
    (hB : ∀ c : Fin 2, IsHomogBinary n (fun v => B v c)) (c : Fin 2) :
    IsHomogBinary n (fun v => (A v + B v) c) := by
  simpa [PiLp.add_apply] using (hA c).add (hB c)

private lemma vec_sub_homog {n : ℕ} {A B : P → P}
    (hA : ∀ c : Fin 2, IsHomogBinary n (fun v => A v c))
    (hB : ∀ c : Fin 2, IsHomogBinary n (fun v => B v c)) (c : Fin 2) :
    IsHomogBinary n (fun v => (A v - B v) c) := by
  simpa [PiLp.sub_apply] using (hA c).sub (hB c)

private lemma inner_const_homog {n : ℕ} {A : P → P} (hA : ∀ c : Fin 2, IsHomogBinary n (fun v => A v c)) (w : P) :
    IsHomogBinary n (fun v => inner ℝ (A v) w) := by
  have heq : (fun v => inner ℝ (A v) w) = fun v => w 0 * A v 0 + w 1 * A v 1 := by
    funext v; simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  rw [heq]; exact ((hA 0).const_mul _).add ((hA 1).const_mul _)

theorem R3_homog (X : Idx → P) (b : Axis) (d : Jet5) (dv ev : Six) :
    IsHomogBinary 3 (fun v => R3 X b d (linFormVec dv ev v)) := by
  have hx1 (i : Idx) := linFormVec_homog dv ev i
  have hγ1 (i : Idx) (c : Fin 2) : IsHomogBinary 1 (fun v => γ1 b d (linFormVec dv ev v) i c) :=
    vec_smul_homog (hx1 i) (Tvec b d i) c
  unfold R3
  refine IsHomogBinary.add ?_ (IsHomogBinary.const_mul 3 ?_)
  · refine IsHomogBinary.sum fun i => ?_
    have heq : (fun v => normalCoeff X b i * d i 2 * linFormVec dv ev v i ^ 3) =
        fun v => (normalCoeff X b i * d i 2) * linFormVec dv ev v i ^ 3 := by funext v; ring
    rw [heq]; exact ((hx1 i).pow 3).const_mul _
  · refine IsHomogBinary.sum fun i => ?_
    have h2 : IsHomogBinary 2 (fun v => (sign i * d i 1) * linFormVec dv ev v i ^ 2) :=
      ((hx1 i).pow 2).const_mul _
    have h1 : IsHomogBinary 1 (fun v => inner ℝ (γ1 b d (linFormVec dv ev v) (forward i) -
        γ1 b d (linFormVec dv ev v) (back i)) (basisVec (!(b i)))) :=
      inner_const_homog (vec_sub_homog (hγ1 (forward i)) (hγ1 (back i))) (basisVec (!(b i)))
    have heq : (fun v => sign i * (d i 1 * linFormVec dv ev v i ^ 2) *
        inner ℝ (basisVec (!(b i))) (γ1 b d (linFormVec dv ev v) (forward i) -
          γ1 b d (linFormVec dv ev v) (back i))) =
        fun v => ((sign i * d i 1) * linFormVec dv ev v i ^ 2) *
          inner ℝ (γ1 b d (linFormVec dv ev v) (forward i) -
            γ1 b d (linFormVec dv ev v) (back i)) (basisVec (!(b i))) := by
      funext v; rw [real_inner_comm]; ring
    rw [heq]; exact h2.mul h1

theorem rhs2_homog (X : Idx → P) (b : Axis) (d : Jet5) (dv ev : Six) (i : Idx) :
    IsHomogBinary 2 (fun v => rhs2 X b d (linFormVec dv ev v) i) := by
  have hx1 (k : Idx) := linFormVec_homog dv ev k
  have hγ1 (k : Idx) (c : Fin 2) : IsHomogBinary 1 (fun v => γ1 b d (linFormVec dv ev v) k c) :=
    vec_smul_homog (hx1 k) (Tvec b d k) c
  unfold rhs2
  have h1 : IsHomogBinary 2 (fun v => normalCoeff X b i * d i 2 * linFormVec dv ev v i ^ 2) := by
    have heq : (fun v => normalCoeff X b i * d i 2 * linFormVec dv ev v i ^ 2) =
        fun v => (normalCoeff X b i * d i 2) * linFormVec dv ev v i ^ 2 := by funext v; ring
    rw [heq]; exact ((hx1 i).pow 2).const_mul _
  have h2 : IsHomogBinary 2 (fun v => 2 * sign i * (d i 1 * linFormVec dv ev v i) *
      inner ℝ (basisVec (!(b i))) (γ1 b d (linFormVec dv ev v) (forward i) -
        γ1 b d (linFormVec dv ev v) (back i))) := by
    have heq : (fun v => 2 * sign i * (d i 1 * linFormVec dv ev v i) *
        inner ℝ (basisVec (!(b i))) (γ1 b d (linFormVec dv ev v) (forward i) -
          γ1 b d (linFormVec dv ev v) (back i))) =
        fun v => ((2 * sign i * d i 1) * linFormVec dv ev v i) *
          inner ℝ (γ1 b d (linFormVec dv ev v) (forward i) -
            γ1 b d (linFormVec dv ev v) (back i)) (basisVec (!(b i))) := by
      funext v; rw [real_inner_comm]; ring
    rw [heq]
    exact ((hx1 i).const_mul _).mul (inner_const_homog (vec_sub_homog (hγ1 _) (hγ1 _)) _)
  have h3 : IsHomogBinary 2 (fun v => sign i * inner ℝ (Tvec b d i)
      ((d (forward i) 1 * linFormVec dv ev v (forward i) ^ 2) • basisVec (!(b (forward i))) -
       (d (back i) 1 * linFormVec dv ev v (back i) ^ 2) • basisVec (!(b (back i))))) := by
    have hsub := vec_sub_homog
      (vec_smul_homog (((hx1 (forward i)).pow 2).const_mul (d (forward i) 1)) (basisVec (!(b (forward i)))))
      (vec_smul_homog (((hx1 (back i)).pow 2).const_mul (d (back i) 1)) (basisVec (!(b (back i)))))
    simpa [real_inner_comm] using (inner_const_homog hsub (Tvec b d i)).const_mul (sign i)
  exact (h1.add h2).add h3

theorem R4_homog (X : Idx → P) (b : Axis) (d : Jet5) (dv ev : Six) :
    IsHomogBinary 4 (fun v =>
      let x1 := linFormVec dv ev v
      let x2 := solveBlock4 dv ev (-rhs2 X b d x1)
      R4 X b d x1 x2) := by
  have hx1 (k : Idx) := linFormVec_homog dv ev k
  have hx2 (k : Idx) : IsHomogBinary 2 (fun v => solveBlock4 dv ev (-rhs2 X b d (linFormVec dv ev v)) k) :=
    solveBlock4_homog dv ev (fun i => (rhs2_homog X b d dv ev i).neg) k
  have hγ1 (k : Idx) (c : Fin 2) := vec_smul_homog (hx1 k) (Tvec b d k) c
  have hγ2 (k : Idx) (c : Fin 2) :
      IsHomogBinary 2 (fun v => γ2 b d (linFormVec dv ev v) (solveBlock4 dv ev (-rhs2 X b d (linFormVec dv ev v))) k c) :=
    vec_add_homog (vec_smul_homog (hx2 k) (Tvec b d k))
      (vec_smul_homog (((hx1 k).pow 2).const_mul (d k 1)) (basisVec (!(b k)))) c
  have hγ3 (k : Idx) (c : Fin 2) :
      IsHomogBinary 3 (fun v => γ3 b d (linFormVec dv ev v) (solveBlock4 dv ev (-rhs2 X b d (linFormVec dv ev v))) 0 k c) := by
    have hcoef : IsHomogBinary 3 (fun v => 3 * d k 1 * linFormVec dv ev v k *
        solveBlock4 dv ev (-rhs2 X b d (linFormVec dv ev v)) k + d k 2 * linFormVec dv ev v k ^ 3) :=
      ((((hx1 k).const_mul (3 * d k 1)).mul (hx2 k)).add (((hx1 k).pow 3).const_mul (d k 2)))
    simpa [γ3, zero_smul, zero_add] using vec_smul_homog hcoef (basisVec (!(b k))) c
  have hγ4 (k : Idx) (c : Fin 2) :
      IsHomogBinary 4 (fun v => γ4Red b d (linFormVec dv ev v) (solveBlock4 dv ev (-rhs2 X b d (linFormVec dv ev v))) 0 k c) := by
    have ht1 : IsHomogBinary 4 (fun v => d k 1 * (4 * linFormVec dv ev v k * 0 +
        3 * solveBlock4 dv ev (-rhs2 X b d (linFormVec dv ev v)) k ^ 2)) := by
      have heq : (fun v => d k 1 * (4 * linFormVec dv ev v k * 0 +
          3 * solveBlock4 dv ev (-rhs2 X b d (linFormVec dv ev v)) k ^ 2)) =
          fun v => (3 * d k 1) * solveBlock4 dv ev (-rhs2 X b d (linFormVec dv ev v)) k ^ 2 := by funext v; ring
      rw [heq]; exact ((hx2 k).pow 2).const_mul _
    have ht2 : IsHomogBinary 4 (fun v => 6 * d k 2 * linFormVec dv ev v k ^ 2 *
        solveBlock4 dv ev (-rhs2 X b d (linFormVec dv ev v)) k) :=
      (((hx1 k).pow 2).const_mul (6 * d k 2)).mul (hx2 k)
    have ht3 : IsHomogBinary 4 (fun v => d k 3 * linFormVec dv ev v k ^ 4) :=
      ((hx1 k).pow 4).const_mul (d k 3)
    exact vec_smul_homog ((ht1.add ht2).add ht3) (basisVec (!(b k))) c
  dsimp only
  unfold R4
  refine ((IsHomogBinary.sum fun i => (inner_const_homog (hγ4 i) _).const_mul (sign i)).add
    (IsHomogBinary.const_mul 4 (IsHomogBinary.sum fun i =>
      (inner_homog (hγ3 i) (vec_sub_homog (hγ1 (forward i)) (hγ1 (back i)))).const_mul (sign i)))).add
    (IsHomogBinary.const_mul 6 (IsHomogBinary.sum fun j =>
      inner_homog (hγ2 (j, true)) (vec_sub_homog (hγ2 (j + 1, false)) (hγ2 (j, false)))))

theorem rhs3_homog (X : Idx → P) (b : Axis) (d : Jet5) (dv ev : Six) (i : Idx) :
    IsHomogBinary 3 (fun v =>
      let x1 := linFormVec dv ev v
      let x2 := solveBlock4 dv ev (-rhs2 X b d x1)
      rhs3 X b d x1 x2 i) := by
  have hx1 (k : Idx) := linFormVec_homog dv ev k
  have hx2 (k : Idx) : IsHomogBinary 2 (fun v => solveBlock4 dv ev (-rhs2 X b d (linFormVec dv ev v)) k) :=
    solveBlock4_homog dv ev (fun j => (rhs2_homog X b d dv ev j).neg) k
  have hγ1 (k : Idx) (c : Fin 2) := vec_smul_homog (hx1 k) (Tvec b d k) c
  have hγ2 (k : Idx) (c : Fin 2) :
      IsHomogBinary 2 (fun v => γ2 b d (linFormVec dv ev v) (solveBlock4 dv ev (-rhs2 X b d (linFormVec dv ev v))) k c) :=
    vec_add_homog (vec_smul_homog (hx2 k) (Tvec b d k))
      (vec_smul_homog (((hx1 k).pow 2).const_mul (d k 1)) (basisVec (!(b k)))) c
  have htail (k : Idx) : IsHomogBinary 3 (fun v => 3 * d k 1 * linFormVec dv ev v k *
      solveBlock4 dv ev (-rhs2 X b d (linFormVec dv ev v)) k + d k 2 * linFormVec dv ev v k ^ 3) :=
    (((hx1 k).const_mul (3 * d k 1)).mul (hx2 k)).add (((hx1 k).pow 3).const_mul (d k 2))
  dsimp only
  unfold rhs3
  have h1 : IsHomogBinary 3 (fun v => normalCoeff X b i *
      (3 * d i 2 * linFormVec dv ev v i * solveBlock4 dv ev (-rhs2 X b d (linFormVec dv ev v)) i +
        d i 3 * linFormVec dv ev v i ^ 3)) :=
    ((((hx1 i).const_mul (3 * d i 2)).mul (hx2 i)).add (((hx1 i).pow 3).const_mul (d i 3))).const_mul _
  have h2 : IsHomogBinary 3 (fun v => 3 * sign i *
      (d i 1 * solveBlock4 dv ev (-rhs2 X b d (linFormVec dv ev v)) i + d i 2 * linFormVec dv ev v i ^ 2) *
      inner ℝ (basisVec (!(b i))) (γ1 b d (linFormVec dv ev v) (forward i) - γ1 b d (linFormVec dv ev v) (back i))) := by
    have heq : (fun v => 3 * sign i *
        (d i 1 * solveBlock4 dv ev (-rhs2 X b d (linFormVec dv ev v)) i + d i 2 * linFormVec dv ev v i ^ 2) *
        inner ℝ (basisVec (!(b i))) (γ1 b d (linFormVec dv ev v) (forward i) - γ1 b d (linFormVec dv ev v) (back i))) =
        fun v => ((3 * sign i) * (d i 1 * solveBlock4 dv ev (-rhs2 X b d (linFormVec dv ev v)) i +
          d i 2 * linFormVec dv ev v i ^ 2)) *
          inner ℝ (γ1 b d (linFormVec dv ev v) (forward i) - γ1 b d (linFormVec dv ev v) (back i)) (basisVec (!(b i))) := by
      funext v; rw [real_inner_comm]
    rw [heq]
    exact ((((hx2 i).const_mul (d i 1)).add (((hx1 i).pow 2).const_mul (d i 2))).const_mul _).mul
      (inner_const_homog (vec_sub_homog (hγ1 _) (hγ1 _)) _)
  have h3 : IsHomogBinary 3 (fun v => 3 * sign i * (d i 1 * linFormVec dv ev v i) *
      inner ℝ (basisVec (!(b i))) (γ2 b d (linFormVec dv ev v) (solveBlock4 dv ev (-rhs2 X b d (linFormVec dv ev v))) (forward i) -
        γ2 b d (linFormVec dv ev v) (solveBlock4 dv ev (-rhs2 X b d (linFormVec dv ev v))) (back i))) := by
    have heq : (fun v => 3 * sign i * (d i 1 * linFormVec dv ev v i) *
        inner ℝ (basisVec (!(b i))) (γ2 b d (linFormVec dv ev v) (solveBlock4 dv ev (-rhs2 X b d (linFormVec dv ev v))) (forward i) -
          γ2 b d (linFormVec dv ev v) (solveBlock4 dv ev (-rhs2 X b d (linFormVec dv ev v))) (back i))) =
        fun v => ((3 * sign i * d i 1) * linFormVec dv ev v i) *
          inner ℝ (γ2 b d (linFormVec dv ev v) (solveBlock4 dv ev (-rhs2 X b d (linFormVec dv ev v))) (forward i) -
            γ2 b d (linFormVec dv ev v) (solveBlock4 dv ev (-rhs2 X b d (linFormVec dv ev v))) (back i)) (basisVec (!(b i))) := by
      funext v; rw [real_inner_comm]; ring
    rw [heq]
    exact ((hx1 i).const_mul _).mul (inner_const_homog (vec_sub_homog (hγ2 _) (hγ2 _)) _)
  have h4 : IsHomogBinary 3 (fun v => sign i * inner ℝ (Tvec b d i)
      ((3 * d (forward i) 1 * linFormVec dv ev v (forward i) *
          solveBlock4 dv ev (-rhs2 X b d (linFormVec dv ev v)) (forward i) +
          d (forward i) 2 * linFormVec dv ev v (forward i) ^ 3) • basisVec (!(b (forward i))) -
       (3 * d (back i) 1 * linFormVec dv ev v (back i) *
          solveBlock4 dv ev (-rhs2 X b d (linFormVec dv ev v)) (back i) +
          d (back i) 2 * linFormVec dv ev v (back i) ^ 3) • basisVec (!(b (back i))))) := by
    have hsub := vec_sub_homog (vec_smul_homog (htail (forward i)) (basisVec (!(b (forward i)))))
      (vec_smul_homog (htail (back i)) (basisVec (!(b (back i)))))
    simpa [real_inner_comm] using (inner_const_homog hsub (Tvec b d i)).const_mul (sign i)
  exact ((h1.add h2).add h3).add h4

theorem R5_homog (X : Idx → P) (b : Axis) (d : Jet5) (dv ev : Six) :
    IsHomogBinary 5 (fun v =>
      let x1 := linFormVec dv ev v
      let x2 := solveBlock4 dv ev (-rhs2 X b d x1)
      let x3 := solveBlock4 dv ev (-rhs3 X b d x1 x2)
      R5 X b d x1 x2 x3) := by
  have hx1 (k : Idx) := linFormVec_homog dv ev k
  have hx2 (k : Idx) : IsHomogBinary 2 (fun v => solveBlock4 dv ev (-rhs2 X b d (linFormVec dv ev v)) k) :=
    solveBlock4_homog dv ev (fun j => (rhs2_homog X b d dv ev j).neg) k
  have hx3 (k : Idx) : IsHomogBinary 3 (fun v =>
      solveBlock4 dv ev (-rhs3 X b d (linFormVec dv ev v) (solveBlock4 dv ev (-rhs2 X b d (linFormVec dv ev v)))) k) :=
    solveBlock4_homog dv ev (fun j => (rhs3_homog X b d dv ev j).neg) k
  have hγ1 (k : Idx) (c : Fin 2) := vec_smul_homog (hx1 k) (Tvec b d k) c
  have hγ2 (k : Idx) (c : Fin 2) :
      IsHomogBinary 2 (fun v => γ2 b d (linFormVec dv ev v) (solveBlock4 dv ev (-rhs2 X b d (linFormVec dv ev v))) k c) :=
    vec_add_homog (vec_smul_homog (hx2 k) (Tvec b d k))
      (vec_smul_homog (((hx1 k).pow 2).const_mul (d k 1)) (basisVec (!(b k)))) c
  have hγ3 (k : Idx) (c : Fin 2) :
      IsHomogBinary 3 (fun v => γ3 b d (linFormVec dv ev v)
        (solveBlock4 dv ev (-rhs2 X b d (linFormVec dv ev v)))
        (solveBlock4 dv ev (-rhs3 X b d (linFormVec dv ev v) (solveBlock4 dv ev (-rhs2 X b d (linFormVec dv ev v))))) k c) :=
    vec_add_homog (vec_smul_homog (hx3 k) (Tvec b d k))
      (vec_smul_homog ((((hx1 k).const_mul (3 * d k 1)).mul (hx2 k)).add (((hx1 k).pow 3).const_mul (d k 2)))
        (basisVec (!(b k)))) c
  have hγ4 (k : Idx) (c : Fin 2) :
      IsHomogBinary 4 (fun v => γ4Red b d (linFormVec dv ev v)
        (solveBlock4 dv ev (-rhs2 X b d (linFormVec dv ev v)))
        (solveBlock4 dv ev (-rhs3 X b d (linFormVec dv ev v) (solveBlock4 dv ev (-rhs2 X b d (linFormVec dv ev v))))) k c) := by
    have ht1 : IsHomogBinary 4 (fun v => d k 1 * (4 * linFormVec dv ev v k *
        solveBlock4 dv ev (-rhs3 X b d (linFormVec dv ev v) (solveBlock4 dv ev (-rhs2 X b d (linFormVec dv ev v)))) k +
        3 * solveBlock4 dv ev (-rhs2 X b d (linFormVec dv ev v)) k ^ 2)) :=
      ((((hx1 k).const_mul 4).mul (hx3 k)).add (((hx2 k).pow 2).const_mul 3)).const_mul (d k 1)
    have ht2 : IsHomogBinary 4 (fun v => 6 * d k 2 * linFormVec dv ev v k ^ 2 *
        solveBlock4 dv ev (-rhs2 X b d (linFormVec dv ev v)) k) :=
      (((hx1 k).pow 2).const_mul (6 * d k 2)).mul (hx2 k)
    have ht3 : IsHomogBinary 4 (fun v => d k 3 * linFormVec dv ev v k ^ 4) :=
      ((hx1 k).pow 4).const_mul (d k 3)
    exact vec_smul_homog ((ht1.add ht2).add ht3) (basisVec (!(b k))) c
  have hγ5 (k : Idx) (c : Fin 2) :
      IsHomogBinary 5 (fun v => γ5Red b d (linFormVec dv ev v)
        (solveBlock4 dv ev (-rhs2 X b d (linFormVec dv ev v)))
        (solveBlock4 dv ev (-rhs3 X b d (linFormVec dv ev v) (solveBlock4 dv ev (-rhs2 X b d (linFormVec dv ev v))))) k c) := by
    have ht1 : IsHomogBinary 5 (fun v => 10 * d k 1 * solveBlock4 dv ev (-rhs2 X b d (linFormVec dv ev v)) k *
        solveBlock4 dv ev (-rhs3 X b d (linFormVec dv ev v) (solveBlock4 dv ev (-rhs2 X b d (linFormVec dv ev v)))) k) :=
      ((hx2 k).const_mul (10 * d k 1)).mul (hx3 k)
    have ht2 : IsHomogBinary 5 (fun v => d k 2 * (10 * linFormVec dv ev v k ^ 2 *
        solveBlock4 dv ev (-rhs3 X b d (linFormVec dv ev v) (solveBlock4 dv ev (-rhs2 X b d (linFormVec dv ev v)))) k +
        15 * linFormVec dv ev v k * solveBlock4 dv ev (-rhs2 X b d (linFormVec dv ev v)) k ^ 2)) :=
      (((((hx1 k).pow 2).const_mul 10).mul (hx3 k)).add
        (((hx1 k).const_mul 15).mul ((hx2 k).pow 2))).const_mul (d k 2)
    have ht3 : IsHomogBinary 5 (fun v => 10 * d k 3 * linFormVec dv ev v k ^ 3 *
        solveBlock4 dv ev (-rhs2 X b d (linFormVec dv ev v)) k) :=
      (((hx1 k).pow 3).const_mul (10 * d k 3)).mul (hx2 k)
    have ht4 : IsHomogBinary 5 (fun v => d k 4 * linFormVec dv ev v k ^ 5) :=
      ((hx1 k).pow 5).const_mul (d k 4)
    exact vec_smul_homog (((ht1.add ht2).add ht3).add ht4) (basisVec (!(b k))) c
  dsimp only
  unfold R5
  refine ((IsHomogBinary.sum fun i => (inner_const_homog (hγ5 i) _).const_mul (sign i)).add
    (IsHomogBinary.const_mul 5 (IsHomogBinary.sum fun i =>
      (inner_homog (hγ4 i) (vec_sub_homog (hγ1 (forward i)) (hγ1 (back i)))).const_mul (sign i)))).add
    (IsHomogBinary.const_mul 10 (IsHomogBinary.sum fun j => ?_))
  have ha := inner_homog (hγ3 (j, true)) (vec_sub_homog (hγ2 (j + 1, false)) (hγ2 (j, false)))
  have hb := inner_homog (hγ2 (j, true)) (vec_sub_homog (hγ3 (j + 1, false)) (hγ3 (j, false)))
  exact ha.add hb

/-- If `S.card = n + 1` and `(vanderMat n S r dv ev).det ≠ 0`, then `w = solveJetSlice n S r X b dv ev free rem`
annihilates `(∑ i, normalCoeff X b i * w i * (linFormVec dv ev v i) ^ n) + rem v` for **ALL** `v : P`! -/
theorem solveJetSlice_vanish_all {n : ℕ} {S : Finset Idx} {r : S → Fin (n + 1)}
    {X : Idx → P} {b : Axis} {dv ev : Six} {free : Idx → ℝ} {rem : P → ℝ}
    (hcard : S.card = n + 1)
    (hdet : (vanderMat n S r dv ev).det ≠ 0)
    (hnc : ∀ i : Idx, normalCoeff X b i ≠ 0)
    (hrem : IsHomogBinary n rem) :
    let w := solveJetSlice n S r X b dv ev free rem
    ∀ v : P, (∑ i : Idx, normalCoeff X b i * w i * (linFormVec dv ev v i) ^ n) + rem v = 0 := by
  intro w
  have hr_inj : Function.Injective r := by
    intro a₁ a₂ hreq
    by_contra hne
    have hrow : vanderMat n S r dv ev a₁ = vanderMat n S r dv ev a₂ := by
      funext i; simp [vanderMat, hreq]
    exact hdet (Matrix.det_zero_of_row_eq hne hrow)
  have hr_surj : Function.Surjective r := by
    have hfin : Fintype.card S = Fintype.card (Fin (n + 1)) := by simp [hcard]
    exact (Fintype.bijective_iff_injective_and_card r).mpr ⟨hr_inj, hfin⟩ |>.2
  have hhom : IsHomogBinary n (fun v => (∑ i : Idx, normalCoeff X b i * w i * (linFormVec dv ev v i) ^ n) + rem v) := by
    refine IsHomogBinary.add (IsHomogBinary.sum fun i => ?_) hrem
    have heq : (fun v => normalCoeff X b i * w i * (linFormVec dv ev v i) ^ n) =
        fun v => (normalCoeff X b i * w i) * (linFormVec dv ev v i) ^ n := by funext v; ring
    rw [heq]
    have hp := (linFormVec_homog dv ev i).pow n
    rw [mul_one] at hp
    exact hp.const_mul _
  apply hhom.eq_zero_of_eval
  intro m
  obtain ⟨a, ha⟩ := hr_surj m
  let A := vanderMat n S r dv ev
  let rhs : S → ℝ := fun a' =>
    let v : P := !₂[1, ((r a').val : ℝ)];
    -(rem v + ∑ i ∈ (Finset.univ : Finset Idx) \ S,
      normalCoeff X b i * free i * (linFormVec dv ev v i) ^ n)
  let sol : S → ℝ := A⁻¹.mulVec rhs
  have hAsol : A.mulVec sol = rhs := by
    dsimp only [sol]; rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet), Matrix.one_mulVec]
  have ha_eq := congrFun hAsol a
  let v : P := !₂[(1 : ℝ), (m.val : ℝ)]
  have hv_eq : !₂[(1 : ℝ), ((r a).val : ℝ)] = v := by simp [v, ha]
  have hsplit : (∑ i : Idx, normalCoeff X b i * w i * (linFormVec dv ev v i) ^ n) =
      (∑ i ∈ S, normalCoeff X b i * w i * (linFormVec dv ev v i) ^ n) +
      (∑ i ∈ (Finset.univ : Finset Idx) \ S, normalCoeff X b i * w i * (linFormVec dv ev v i) ^ n) := by
    rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset (Finset.subset_univ S)]
  have hS_sum : ∑ i ∈ S, normalCoeff X b i * w i * (linFormVec dv ev v i) ^ n = A.mulVec sol a := by
    rw [Matrix.mulVec, dotProduct, ← Finset.sum_attach S]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hwi : w i.1 = sol i / normalCoeff X b i.1 := by simp [w, solveJetSlice, i.2, sol, A, rhs]
    rw [hwi, mul_div_cancel₀ _ (hnc i.1)]
    simp only [A, vanderMat, Matrix.of_apply, linFormVec, v, ha, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one]; ring
  have hC_sum : ∑ i ∈ (Finset.univ : Finset Idx) \ S, normalCoeff X b i * w i * (linFormVec dv ev v i) ^ n =
      ∑ i ∈ (Finset.univ : Finset Idx) \ S, normalCoeff X b i * free i * (linFormVec dv ev v i) ^ n := by
    refine Finset.sum_congr rfl fun i hi => ?_
    have hni : i ∉ S := (Finset.mem_sdiff.mp hi).2
    have hwi : w i = free i := by simp [w, solveJetSlice, hni]
    rw [hwi]
  rw [hsplit, hS_sum, hC_sum, ha_eq]
  dsimp only [rhs]; rw [hv_eq]; ring

/-! ### Part 4: `support (body (dual h) 0) = h` and `GraphAt` germ uniqueness -/

theorem support_body_dual_eq {h : P → ℝ} (hh : StrongGauge h) :
    support (StrongGauge.body (StrongGauge.dual h) 0) = h := by
  let μ := StrongGauge.dual h
  let Ω := StrongGauge.body μ 0
  have hμ : StrongGauge μ := hh.strong_dual le_rfl
  have hdom : Domain Ω := hμ.body_domain le_rfl 0
  have hpos : Positive Ω := hμ.body_positive 0
  have ho : (0 : P) ∈ Ω := hμ.body_mem 0
  funext v
  have hsup_cent : support Ω v = centered Ω 0 v := by
    rw [Polar.support_translate hdom 0 v, inner_zero_right, add_zero]
  rw [hsup_cent]
  apply le_antisymm
  · let A := ContinuousLinearEquiv.refl ℝ P
    obtain ⟨q, hq, hm⟩ := Polar.max_exists hdom (Polar.pull A v)
    rw [centered, Polar.height_eq hdom hq hm]
    simp only [A, sub_zero, Polar.pull_apply, ContinuousLinearEquiv.refl_apply]
    have hμq : μ q ≤ 1 := by simpa using hμ.closure_le hq
    by_cases hv : v = 0
    · rw [hv, inner_zero_left, hh.zero]
    · have hhv : 0 < h v := hh.pos v hv
      have hx1 : h ((h v)⁻¹ • v) ≤ 1 := by
        rw [hh.hom _ (inv_pos.mpr hhv).le, inv_mul_cancel₀ hhv.ne']
      have hge_d : inner ℝ q ((h v)⁻¹ • v) ≤ μ q := hh.dual_ge le_rfl hx1
      rw [real_inner_smul_right, real_inner_comm] at hge_d
      have h1 : inner ℝ v q ≤ h v * μ q := by
        have := mul_le_mul_of_nonneg_left hge_d hhv.le
        rwa [← mul_assoc, mul_inv_cancel₀ hhv.ne', one_mul] at this
      exact h1.trans (mul_le_of_le_one_right hhv.le hμq)
  · by_cases hv0 : v = 0
    · rw [hv0, hh.zero, (Polar.strong_centered hdom hpos ho).zero]
    · have hnv : 0 < ‖v‖ := norm_pos_iff.mpr hv0
      have hunit : ‖‖v‖⁻¹ • v‖ = 1 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnv.le), inv_mul_cancel₀ hnv.ne']
      obtain ⟨t, ht⟩ := exists_direction_of_norm_one hunit
      let q : P := supportPt h t
      have hq_cl : q ∈ closure Ω := (supportPt_mem_frontier hh t).1
      have hge := Polar.height_ge (A := ContinuousLinearEquiv.refl ℝ P) (o := 0) (v := v) hdom hq_cl
      have hv_eq : v = ‖v‖ • direction t := by
        rw [ht, smul_inv_smul₀ hnv.ne']
      have hinn : inner ℝ v q = h v := by
        conv_lhs => rw [hv_eq]
        dsimp only [q]
        rw [real_inner_smul_left, real_inner_comm (supportPt h t) (direction t), inner_supportPt_eq,
          hh.hom.euler hh.smooth (direction_ne t),
          show h v = ‖v‖ * h (direction t) by
            conv_lhs => rw [hv_eq]
            exact hh.hom ‖v‖ hnv.le (direction t)]
      simpa [centered, Polar.pull_apply, sub_zero, hinn] using hge

theorem graphAt_eventuallyEq {S : Set P} {x₀ : P} {b₀ : Bool} {f₁ f₂ : ℝ → ℝ}
    (h₁ : GraphAt S x₀ b₀ f₁) (h₂ : GraphAt S x₀ b₀ f₂) :
    f₁ =ᶠ[𝓝 0] f₂ := by
  have htend : Tendsto (arc x₀ b₀ f₁) (𝓝 0) (𝓝 x₀) := by
    have hc : ContinuousAt (arc x₀ b₀ f₁) 0 :=
      continuousAt_const.add ((continuousAt_id.smul continuousAt_const).add
        ((h₁.2.2.1.self_of_nhds.continuousAt).smul continuousAt_const))
    have h0 : arc x₀ b₀ f₁ 0 = x₀ := by simp [arc, h₁.2.1]
    have h1 := hc.tendsto
    rwa [h0] at h1
  have halong (t : ℝ) : along b₀ (arc x₀ b₀ f₁ t - x₀) = t ∧ along (!b₀) (arc x₀ b₀ f₁ t - x₀) = f₁ t := by
    cases b₀ <;> simp [along, arc, basisVec]
  filter_upwards [htend.eventually h₁.2.2.2, htend.eventually h₂.2.2.2] with t h1t h2t
  have hmem : arc x₀ b₀ f₁ t ∈ S := by
    rw [h1t, (halong t).1, (halong t).2]
  rw [h2t, (halong t).1, (halong t).2] at hmem
  exact hmem

end MinkowskiBilliard.V4.Prop1P
