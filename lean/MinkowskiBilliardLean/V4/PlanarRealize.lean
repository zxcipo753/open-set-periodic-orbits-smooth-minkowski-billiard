module

public import MinkowskiBilliardLean.V4.PlanarBumps
public import MinkowskiBilliardLean.V3.OvalGraphs

/-! Planar support-function-to-graph 5-jet correspondence and billiard triangle realization:
1. `supportPt h t` and its boundary/normal/derivative properties on `body (StrongGauge.dual h) 0`.
2. Exact 5-jet formulas `graphJet5OfSupport` and their explicit triangular inverse
   `supportJet5OfGraph`, verified against `GraphAt` via `graphAt_of_support`.
3. `triangle_of_support_pair`: turns any pair `(F, Ω)` with 3 matching support-point chords and
   jumps into a verified regular triangle `s ∈ triangles F Ω` together with `LocalGraphs F Ω s b f`
   whose 5-jets match `graphJet5OfSupport` verbatim. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function Real
open scoped ContDiff
namespace MinkowskiBilliard.V4

open V3 V3.Planar

/-! ### Part 1: Planar support point `supportPt h t` and its dual boundary geometry -/

/-- The support contact point on `∂(body (dual h) 0)` with outward normal `direction t`. -/
def supportPt (h : P → ℝ) (t : ℝ) : P :=
  (InnerProductSpace.toDual ℝ P).symm (fderiv ℝ h (direction t))

theorem inner_supportPt_eq {h : P → ℝ} (t : ℝ) (v : P) :
    inner ℝ (supportPt h t) v = fderiv ℝ h (direction t) v := by
  simp [supportPt]

/-- Explicit polar formula `γ(t) = h(u) • u + (h ∘ dir)'(t) • rot90 u`. -/
theorem supportPt_eq {h : P → ℝ} (hh : StrongGauge h) (t : ℝ) :
    supportPt h t = h (direction t) • direction t + deriv (h ∘ direction) t • rot90 (direction t) := by
  have h1 : inner ℝ (direction t) (supportPt h t) = h (direction t) := by
    rw [real_inner_comm, inner_supportPt_eq]
    exact hh.hom.euler hh.smooth (direction_ne t)
  have h2 : inner ℝ (rot90 (direction t)) (supportPt h t) = deriv (h ∘ direction) t := by
    rw [real_inner_comm, inner_supportPt_eq]
    have hd := ((hh.smooth _ (direction_ne t)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t
      (hasDerivAt_direction_rot90 t)
    exact hd.deriv.symm
  conv_lhs => rw [direction_decomp t (supportPt h t), h1, h2]

/-- Exact derivative `γ'(t) = (h(u) + (h ∘ dir)''(t)) • rot90 u`. -/
theorem hasDerivAt_supportPt {h : P → ℝ} (hh : StrongGauge h) (t : ℝ) :
    HasDerivAt (supportPt h)
      ((h (direction t) + iteratedDeriv 2 (h ∘ direction) t) • rot90 (direction t)) t := by
  have hsm : ContDiffAt ℝ ∞ (h ∘ direction) t :=
    (hh.smooth _ (direction_ne t)).comp t direction_smooth.contDiffAt
  have h1 : HasDerivAt (h ∘ direction) (deriv (h ∘ direction) t) t :=
    (hsm.differentiableAt (by simp)).hasDerivAt
  have h2 : HasDerivAt (deriv (h ∘ direction)) (iteratedDeriv 2 (h ∘ direction) t) t := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    exact ((contDiffAt_deriv hsm).differentiableAt (by simp)).hasDerivAt
  have ha := h1.fun_smul (hasDerivAt_direction_rot90 t)
  have hb := h2.fun_smul (hasDerivAt_rot90_direction t)
  have hsum := ha.fun_add hb
  have hfun : (fun s => (h ∘ direction) s • direction s + deriv (h ∘ direction) s • rot90 (direction s)) =
      supportPt h := funext fun s => (supportPt_eq hh s).symm
  rw [hfun] at hsum
  convert hsum using 1
  dsimp only [Function.comp_def]; rw [add_smul, smul_neg]; abel

theorem supportPt_dual_eq {h : P → ℝ} (hh : StrongGauge h) (t : ℝ) :
    StrongGauge.dual h (supportPt h t) = 1 := by
  have hle : StrongGauge.dual h (supportPt h t) ≤ 1 :=
    hh.dual_gradient le_rfl (direction_ne t)
  have hpos : 0 < h (direction t) := hh.pos _ (direction_ne t)
  have hge : 1 ≤ StrongGauge.dual h (supportPt h t) := by
    have hd_st : StrongGauge (StrongGauge.dual h) := hh.strong_dual le_rfl
    have hpt_ne : supportPt h t ≠ 0 := by
      intro h0
      have hi : inner ℝ (supportPt h t) (direction t) = h (direction t) := by
        rw [inner_supportPt_eq]; exact hh.hom.euler hh.smooth (direction_ne t)
      rw [h0, inner_zero_left] at hi; linarith
    have hd_pos : 0 < StrongGauge.dual h (supportPt h t) := hd_st.pos _ hpt_ne
    have hunit : StrongGauge.dual h ((StrongGauge.dual h (supportPt h t))⁻¹ • supportPt h t) ≤ 1 := by
      rw [hd_st.hom _ (inv_nonneg.mpr hd_pos.le), inv_mul_cancel₀ hd_pos.ne']
    have hpair := hh.pairing_le le_rfl (x := direction t) hunit
    rw [inner_smul_right, real_inner_comm, inner_supportPt_eq,
      hh.hom.euler hh.smooth (direction_ne t)] at hpair
    have h1 : h (direction t) ≤ StrongGauge.dual h (supportPt h t) * h (direction t) := by
      have := mul_le_mul_of_nonneg_left hpair hd_pos.le
      rwa [← mul_assoc, mul_inv_cancel₀ hd_pos.ne', one_mul] at this
    nlinarith
  exact le_antisymm hle hge

theorem supportPt_mem_frontier {h : P → ℝ} (hh : StrongGauge h) (t : ℝ) :
    supportPt h t ∈ frontier (StrongGauge.body (StrongGauge.dual h) 0) :=
  (hh.strong_dual le_rfl).frontier_of_val (by simpa using supportPt_dual_eq hh t)

theorem supportPt_normal {h : P → ℝ} (hh : StrongGauge h) (t : ℝ) :
    ∃ c : ℝ, 0 < c ∧ c • fderiv ℝ (StrongGauge.dual h) (supportPt h t) = innerSL ℝ (direction t) := by
  let μ := StrongGauge.dual h
  have hμ : StrongGauge μ := hh.strong_dual le_rfl
  let x := supportPt h t
  have hx1 : μ x = 1 := supportPt_dual_eq hh t
  have hdef : Defining (StrongGauge.body μ 0) x (fun z => μ (z - 0) - 1) :=
    (hμ.defining (by simpa using hx1)).1
  have hmax : ∀ y ∈ closure (StrongGauge.body μ 0), inner ℝ (direction t) y ≤ inner ℝ (direction t) x := by
    intro y hy
    have hy1 : μ y ≤ 1 := by simpa using hμ.closure_le hy
    have hle := hh.pairing_le le_rfl (x := direction t) hy1
    have heq : inner ℝ (direction t) x = h (direction t) := by
      rw [real_inner_comm, inner_supportPt_eq]; exact hh.hom.euler hh.smooth (direction_ne t)
    rwa [heq]
  have hL_ne : innerSL ℝ (direction t) ≠ 0 := by
    intro h0
    have := congrArg (fun L : P →L[ℝ] ℝ => L (direction t)) h0
    simp [innerSL_apply_apply, direction_norm] at this
  obtain ⟨c, hc_pos, hc_eq⟩ := Polar.max_normal hdef hL_ne hmax
  have hfd_eq : fderiv ℝ (fun z => μ (z - 0) - 1) x = fderiv ℝ μ x := by
    have hfun : (fun z => μ (z - 0) - 1) = fun z => μ z - 1 := by funext z; simp
    have hx_ne : x ≠ 0 := fun h0 => by rw [h0, hμ.zero] at hx1; norm_num at hx1
    rw [hfun, ((hμ.smooth x hx_ne).differentiableAt (by simp)).hasFDerivAt.sub_const 1 |>.fderiv]
  exact ⟨c, hc_pos, hfd_eq ▸ hc_eq.symm⟩

/-! ### Part 2: Exact support-to-graph 5-jet bijection -/

def axisCos (b : Bool) (t : ℝ) : ℝ := if b then Real.cos t else Real.sin t
def axisSin (b : Bool) (t : ℝ) : ℝ := if b then -Real.sin t else -Real.cos t
def axisSign (b : Bool) : ℝ := if b then 1 else -1

theorem axisCos_sq_add_axisSin_sq (b : Bool) (t : ℝ) :
    axisCos b t ^ 2 + axisSin b t ^ 2 = 1 := by
  cases b <;> simp [axisCos, axisSin, Real.sin_sq_add_cos_sq, Real.cos_sq_add_sin_sq]

theorem axisSign_sq (b : Bool) : axisSign b ^ 2 = 1 := by
  cases b <;> simp [axisSign]

theorem hasDerivAt_axisCos (b : Bool) (t : ℝ) :
    HasDerivAt (axisCos b) (axisSign b * axisSin b t) t := by
  cases b
  · have hfun : axisCos false = Real.sin := funext fun _ => rfl
    rw [hfun]; simpa [axisSin, axisSign] using Real.hasDerivAt_sin t
  · have hfun : axisCos true = Real.cos := funext fun _ => rfl
    rw [hfun]; simpa [axisSin, axisSign] using Real.hasDerivAt_cos t

theorem hasDerivAt_axisSin (b : Bool) (t : ℝ) :
    HasDerivAt (axisSin b) (-axisSign b * axisCos b t) t := by
  cases b
  · have hfun : axisSin false = fun u => -Real.cos u := funext fun _ => rfl
    rw [hfun]; simpa [axisCos, axisSign] using (Real.hasDerivAt_cos t).fun_neg
  · have hfun : axisSin true = fun u => -Real.sin u := funext fun _ => rfl
    rw [hfun]; simpa [axisCos, axisSign] using (Real.hasDerivAt_sin t).fun_neg

theorem along_rot90_direction (b : Bool) (t : ℝ) :
    along b (rot90 (direction t)) = axisSign b * axisCos b t ∧
    along (!b) (rot90 (direction t)) = axisSign b * axisSin b t := by
  cases b <;> simp [along, rot90_apply, direction, axisCos, axisSin, axisSign]

/-- Explicit 5-jet of the local Cartesian graph of `∂(body (dual h) 0)` at `supportPt h t` along
axis `b`, as a rational function of `t` and `(h^{(0)}(t), ..., h^{(5)}(t))`. -/
def graphJet5OfSupport (b : Bool) (t : ℝ) (hj : Fin 6 → ℝ) : Fin 5 → ℝ :=
  let c := axisCos b t
  let s := axisSin b t
  let σ := axisSign b
  let r0 := hj 0 + hj 2
  let r1 := hj 1 + hj 3
  let r2 := hj 2 + hj 4
  let r3 := hj 3 + hj 5
  ![s / c,
    -1 / (c ^ 3 * r0),
    (σ * r1) / (c ^ 4 * r0 ^ 3) + (3 * s) / (c ^ 5 * r0 ^ 2),
    r2 / (c ^ 5 * r0 ^ 4) +
      (12 * c ^ 2 * r0 ^ 2 - 3 * c ^ 2 * r1 ^ 2 - 10 * c * r0 * r1 * s * σ - 15 * r0 ^ 2) / (c ^ 7 * r0 ^ 5),
    (σ * r3) / (c ^ 6 * r0 ^ 5) +
      σ * (-86 * c ^ 3 * r0 ^ 2 * r1 - 10 * c ^ 3 * r0 * r1 * r2 + 15 * c ^ 3 * r1 ^ 3 -
        60 * c ^ 2 * r0 ^ 3 * s * σ - 15 * c ^ 2 * r0 ^ 2 * r2 * s * σ +
        55 * c ^ 2 * r0 * r1 ^ 2 * s * σ + 105 * c * r0 ^ 2 * r1 + 105 * r0 ^ 3 * s * σ) / (c ^ 9 * r0 ^ 7)]

/-- Explicit triangular inverse of `graphJet5OfSupport`: given `(b, t, h₀, h₁)` and target graph
derivatives `d : Fin 5 → ℝ` (`d 0 = g'(0), ..., d 4 = g'''''(0)`), produces the unique support
5-jet `Fin 6 → ℝ` realizing `d`! -/
def supportJet5OfGraph (b : Bool) (t h₀ h₁ : ℝ) (d : Fin 5 → ℝ) : Fin 6 → ℝ :=
  let c := axisCos b t
  let s := axisSin b t
  let σ := axisSign b
  let r0 := -1 / (c ^ 3 * d 1)
  let r1 := (d 2 - (3 * s) / (c ^ 5 * r0 ^ 2)) * (σ * c ^ 4 * r0 ^ 3)
  let r2 := (d 3 - (12 * c ^ 2 * r0 ^ 2 - 3 * c ^ 2 * r1 ^ 2 - 10 * c * r0 * r1 * s * σ - 15 * r0 ^ 2) /
      (c ^ 7 * r0 ^ 5)) * (c ^ 5 * r0 ^ 4)
  let r3 := (d 4 - σ * (-86 * c ^ 3 * r0 ^ 2 * r1 - 10 * c ^ 3 * r0 * r1 * r2 + 15 * c ^ 3 * r1 ^ 3 -
      60 * c ^ 2 * r0 ^ 3 * s * σ - 15 * c ^ 2 * r0 ^ 2 * r2 * s * σ +
      55 * c ^ 2 * r0 * r1 ^ 2 * s * σ + 105 * c * r0 ^ 2 * r1 + 105 * r0 ^ 3 * s * σ) / (c ^ 9 * r0 ^ 7)) *
      (σ * c ^ 6 * r0 ^ 5)
  ![h₀, h₁, r0 - h₀, r1 - h₁, r2 - (r0 - h₀), r3 - (r1 - h₁)]

theorem graphJet5_of_supportJet5 {b : Bool} {t h₀ h₁ : ℝ} {d : Fin 5 → ℝ}
    (hc : axisCos b t ≠ 0) (hd1 : d 1 ≠ 0) (hd0 : d 0 = axisSin b t / axisCos b t) :
    graphJet5OfSupport b t (supportJet5OfGraph b t h₀ h₁ d) = d := by
  have hsig : axisSign b ^ 2 = 1 := axisSign_sq b
  have hsig_ne : axisSign b ≠ 0 := by cases b <;> simp [axisSign]
  let c := axisCos b t
  let s := axisSin b t
  let σ := axisSign b
  let r0 := -1 / (c ^ 3 * d 1)
  have hc' : c ≠ 0 := hc
  have hr0_ne : r0 ≠ 0 := by dsimp only [r0]; exact div_ne_zero (by norm_num) (mul_ne_zero (pow_ne_zero 3 hc') hd1)
  let r1 := (d 2 - 3 * s / (c ^ 5 * r0 ^ 2)) * (σ * c ^ 4 * r0 ^ 3)
  let r2 := (d 3 - (12 * c ^ 2 * r0 ^ 2 - 3 * c ^ 2 * r1 ^ 2 - 10 * c * r0 * r1 * s * σ - 15 * r0 ^ 2) /
    (c ^ 7 * r0 ^ 5)) * (c ^ 5 * r0 ^ 4)
  let rest5 := σ * (-86 * c ^ 3 * r0 ^ 2 * r1 - 10 * c ^ 3 * r0 * r1 * r2 + 15 * c ^ 3 * r1 ^ 3 -
    60 * c ^ 2 * r0 ^ 3 * s * σ - 15 * c ^ 2 * r0 ^ 2 * r2 * s * σ +
    55 * c ^ 2 * r0 * r1 ^ 2 * s * σ + 105 * c * r0 ^ 2 * r1 + 105 * r0 ^ 3 * s * σ) / (c ^ 9 * r0 ^ 7)
  let r3 := (d 4 - rest5) * (σ * c ^ 6 * r0 ^ 5)
  have h02 : supportJet5OfGraph b t h₀ h₁ d 0 + supportJet5OfGraph b t h₀ h₁ d 2 = r0 := by
    change h₀ + (r0 - h₀) = r0; ring
  have h13 : supportJet5OfGraph b t h₀ h₁ d 1 + supportJet5OfGraph b t h₀ h₁ d 3 = r1 := by
    change h₁ + (r1 - h₁) = r1; ring
  have h24 : supportJet5OfGraph b t h₀ h₁ d 2 + supportJet5OfGraph b t h₀ h₁ d 4 = r2 := by
    change (r0 - h₀) + (r2 - (r0 - h₀)) = r2; ring
  have h35 : supportJet5OfGraph b t h₀ h₁ d 3 + supportJet5OfGraph b t h₀ h₁ d 5 = r3 := by
    change (r1 - h₁) + (r3 - (r1 - h₁)) = r3; ring
  ext k; fin_cases k
  · change s / c = d 0; exact hd0.symm
  · change -1 / (c ^ 3 * (supportJet5OfGraph b t h₀ h₁ d 0 + supportJet5OfGraph b t h₀ h₁ d 2)) = d 1
    rw [h02]; dsimp only [r0]; field_simp [hc', hd1]
  · change σ * (supportJet5OfGraph b t h₀ h₁ d 1 + supportJet5OfGraph b t h₀ h₁ d 3) /
      (c ^ 4 * (supportJet5OfGraph b t h₀ h₁ d 0 + supportJet5OfGraph b t h₀ h₁ d 2) ^ 3) +
      3 * s / (c ^ 5 * (supportJet5OfGraph b t h₀ h₁ d 0 + supportJet5OfGraph b t h₀ h₁ d 2) ^ 2) = d 2
    rw [h02, h13]; dsimp only [r1]
    generalize r0 = R0 at hr0_ne ⊢
    field_simp [hc', hr0_ne]; linear_combination (d 2 * c ^ 5 * R0 ^ 2 - 3 * s) * hsig
  · change (supportJet5OfGraph b t h₀ h₁ d 2 + supportJet5OfGraph b t h₀ h₁ d 4) /
      (c ^ 5 * (supportJet5OfGraph b t h₀ h₁ d 0 + supportJet5OfGraph b t h₀ h₁ d 2) ^ 4) +
      (12 * c ^ 2 * (supportJet5OfGraph b t h₀ h₁ d 0 + supportJet5OfGraph b t h₀ h₁ d 2) ^ 2 -
        3 * c ^ 2 * (supportJet5OfGraph b t h₀ h₁ d 1 + supportJet5OfGraph b t h₀ h₁ d 3) ^ 2 -
        10 * c * (supportJet5OfGraph b t h₀ h₁ d 0 + supportJet5OfGraph b t h₀ h₁ d 2) *
          (supportJet5OfGraph b t h₀ h₁ d 1 + supportJet5OfGraph b t h₀ h₁ d 3) * s * σ -
        15 * (supportJet5OfGraph b t h₀ h₁ d 0 + supportJet5OfGraph b t h₀ h₁ d 2) ^ 2) /
      (c ^ 7 * (supportJet5OfGraph b t h₀ h₁ d 0 + supportJet5OfGraph b t h₀ h₁ d 2) ^ 5) = d 3
    rw [h02, h13, h24]; dsimp only [r2]
    generalize r0 = R0 at hr0_ne ⊢; generalize r1 = R1
    field_simp [hc', hr0_ne]; ring
  · change σ * (supportJet5OfGraph b t h₀ h₁ d 3 + supportJet5OfGraph b t h₀ h₁ d 5) /
      (c ^ 6 * (supportJet5OfGraph b t h₀ h₁ d 0 + supportJet5OfGraph b t h₀ h₁ d 2) ^ 5) +
      σ * (-86 * c ^ 3 * (supportJet5OfGraph b t h₀ h₁ d 0 + supportJet5OfGraph b t h₀ h₁ d 2) ^ 2 *
          (supportJet5OfGraph b t h₀ h₁ d 1 + supportJet5OfGraph b t h₀ h₁ d 3) -
        10 * c ^ 3 * (supportJet5OfGraph b t h₀ h₁ d 0 + supportJet5OfGraph b t h₀ h₁ d 2) *
          (supportJet5OfGraph b t h₀ h₁ d 1 + supportJet5OfGraph b t h₀ h₁ d 3) *
          (supportJet5OfGraph b t h₀ h₁ d 2 + supportJet5OfGraph b t h₀ h₁ d 4) +
        15 * c ^ 3 * (supportJet5OfGraph b t h₀ h₁ d 1 + supportJet5OfGraph b t h₀ h₁ d 3) ^ 3 -
        60 * c ^ 2 * (supportJet5OfGraph b t h₀ h₁ d 0 + supportJet5OfGraph b t h₀ h₁ d 2) ^ 3 * s * σ -
        15 * c ^ 2 * (supportJet5OfGraph b t h₀ h₁ d 0 + supportJet5OfGraph b t h₀ h₁ d 2) ^ 2 *
          (supportJet5OfGraph b t h₀ h₁ d 2 + supportJet5OfGraph b t h₀ h₁ d 4) * s * σ +
        55 * c ^ 2 * (supportJet5OfGraph b t h₀ h₁ d 0 + supportJet5OfGraph b t h₀ h₁ d 2) *
          (supportJet5OfGraph b t h₀ h₁ d 1 + supportJet5OfGraph b t h₀ h₁ d 3) ^ 2 * s * σ +
        105 * c * (supportJet5OfGraph b t h₀ h₁ d 0 + supportJet5OfGraph b t h₀ h₁ d 2) ^ 2 *
          (supportJet5OfGraph b t h₀ h₁ d 1 + supportJet5OfGraph b t h₀ h₁ d 3) +
        105 * (supportJet5OfGraph b t h₀ h₁ d 0 + supportJet5OfGraph b t h₀ h₁ d 2) ^ 3 * s * σ) /
      (c ^ 9 * (supportJet5OfGraph b t h₀ h₁ d 0 + supportJet5OfGraph b t h₀ h₁ d 2) ^ 7) = d 4
    rw [h02, h13, h24, h35]; change (σ * r3) / (c ^ 6 * r0 ^ 5) + rest5 = d 4
    dsimp only [r3]; generalize r0 = R0 at hr0_ne ⊢; generalize rest5 = R5
    field_simp [hc', hr0_ne]; linear_combination (d 4 - R5) * hsig

private theorem contDiff_iteratedDeriv_infty_local {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
    ∀ k : ℕ, ContDiff ℝ ∞ (iteratedDeriv k f)
  | 0 => by simpa [iteratedDeriv_zero] using hf
  | k + 1 => by
    rw [iteratedDeriv_succ]
    exact contDiff_iff_contDiffAt.mpr fun x =>
      contDiffAt_deriv ((contDiff_iteratedDeriv_infty_local hf k).contDiffAt)

private theorem iteratedDeriv_add_right_local (f : ℝ → ℝ) (k : ℕ) :
    ∀ m : ℕ, iteratedDeriv m (iteratedDeriv k f) = iteratedDeriv (m + k) f
  | 0 => by simp [iteratedDeriv_zero]
  | m + 1 => by
    rw [iteratedDeriv_succ, iteratedDeriv_add_right_local f k m, show m + 1 + k = (m + k) + 1 by omega,
      iteratedDeriv_succ]

-- Fast standalone algebraic identities over opaque reals (prevents expanding `ρ = H + H''`!).
private theorem alg_F2 {b : Bool} {c s r0 : ℝ} (hc : c ≠ 0) (hr0 : r0 ≠ 0)
    (hcs : c ^ 2 + s ^ 2 = 1) :
    ((-axisSign b * c * c - s * (axisSign b * s)) / c ^ 2) / (axisSign b * c * r0) =
      -1 / (c ^ 3 * r0) := by
  cases b <;> simp only [axisSign, Bool.false_eq_true, ↓reduceIte] <;>
  · field_simp [hc, hr0]; linear_combination -hcs

private theorem alg_F3 {b : Bool} {c s r0 r1 : ℝ} (hc : c ≠ 0) (hr0 : r0 ≠ 0) :
    ((0 * (c ^ 3 * r0) - (-1) * (3 * c ^ 2 * (axisSign b * s) * r0 + c ^ 3 * r1)) /
      (c ^ 3 * r0) ^ 2) / (axisSign b * c * r0) =
      axisSign b * r1 / (c ^ 4 * r0 ^ 3) + 3 * s / (c ^ 5 * r0 ^ 2) := by
  cases b <;> simp only [axisSign, Bool.false_eq_true, ↓reduceIte] <;>
  · field_simp [hc, hr0]; ring

private theorem alg_F4 {b : Bool} {c s r0 r1 r2 : ℝ} (hc : c ≠ 0) (hr0 : r0 ≠ 0)
    (hcs : c ^ 2 + s ^ 2 = 1) :
    (((axisSign b * r2 * (c ^ 4 * r0 ^ 3) -
        axisSign b * r1 * (4 * c ^ 3 * (axisSign b * s) * r0 ^ 3 + c ^ 4 * (3 * r0 ^ 2 * r1))) /
        (c ^ 4 * r0 ^ 3) ^ 2) +
      ((3 * (-axisSign b * c) * (c ^ 5 * r0 ^ 2) -
        3 * s * (5 * c ^ 4 * (axisSign b * s) * r0 ^ 2 + c ^ 5 * (2 * r0 * r1))) /
        (c ^ 5 * r0 ^ 2) ^ 2)) / (axisSign b * c * r0) =
      r2 / (c ^ 5 * r0 ^ 4) +
      (12 * c ^ 2 * r0 ^ 2 - 3 * c ^ 2 * r1 ^ 2 - 10 * c * r0 * r1 * s * axisSign b - 15 * r0 ^ 2) /
      (c ^ 7 * r0 ^ 5) := by
  cases b <;> simp only [axisSign, Bool.false_eq_true, ↓reduceIte] <;>
  · field_simp [hc, hr0]; linear_combination (-15 * r0 ^ 2) * hcs

private theorem alg_F5 {b : Bool} {c s r0 r1 r2 r3 : ℝ} (hc : c ≠ 0) (hr0 : r0 ≠ 0)
    (hcs : c ^ 2 + s ^ 2 = 1) :
    ((c * r0 * r3 - 5 * axisSign b * s * r0 * r2 - 4 * c * r1 * r2) / (c ^ 6 * r0 ^ 5) +
      (c * r0 * (24 * c * axisSign b * s * r0 ^ 2 + 24 * c ^ 2 * r0 * r1 -
        6 * c * axisSign b * s * r1 ^ 2 - 6 * c ^ 2 * r1 * r2 -
        10 * axisSign b ^ 2 * s ^ 2 * r0 * r1 - 10 * c * r1 ^ 2 * s * axisSign b -
        10 * c * r0 * r2 * s * axisSign b + 10 * c ^ 2 * r0 * r1 * axisSign b ^ 2 - 30 * r0 * r1) -
      (7 * axisSign b * s * r0 + 5 * c * r1) *
        (12 * c ^ 2 * r0 ^ 2 - 3 * c ^ 2 * r1 ^ 2 - 10 * c * r0 * r1 * s * axisSign b - 15 * r0 ^ 2)) /
      (c ^ 8 * r0 ^ 6)) / (axisSign b * c * r0) =
      axisSign b * r3 / (c ^ 6 * r0 ^ 5) +
      axisSign b * (-86 * c ^ 3 * r0 ^ 2 * r1 - 10 * c ^ 3 * r0 * r1 * r2 + 15 * c ^ 3 * r1 ^ 3 -
        60 * c ^ 2 * r0 ^ 3 * s * axisSign b - 15 * c ^ 2 * r0 ^ 2 * r2 * s * axisSign b +
        55 * c ^ 2 * r0 * r1 ^ 2 * s * axisSign b + 105 * c * r0 ^ 2 * r1 + 105 * r0 ^ 3 * s * axisSign b) /
      (c ^ 9 * r0 ^ 7) := by
  cases b <;> simp only [axisSign, Bool.false_eq_true, ↓reduceIte]
  · field_simp [hc, hr0]; linear_combination (-60 * c * r0 ^ 2 * r1) * hcs
  · field_simp [hc, hr0]; linear_combination (60 * c * r0 ^ 2 * r1) * hcs

/-- Construct a local Cartesian graph germ `GraphAt` at `supportPt h t₀` along ANY chosen transverse
axis `b₀` (`axisCos b₀ t₀ ≠ 0`), and verify all 5 derivatives equal `graphJet5OfSupport`! -/
theorem graphAt_of_support {h : P → ℝ} (hh : StrongGauge h) {t₀ : ℝ} {b₀ : Bool}
    (hc₀ : axisCos b₀ t₀ ≠ 0) :
    ∃ g : ℝ → ℝ, GraphAt (frontier (StrongGauge.body (StrongGauge.dual h) 0)) (supportPt h t₀) b₀ g ∧
      ∀ k : Fin 5, iteratedDeriv (k.val + 1) g 0 =
        graphJet5OfSupport b₀ t₀ (fun j => iteratedDeriv j.val (h ∘ direction) t₀) k := by
  let μ := StrongGauge.dual h
  have hμ : StrongGauge μ := hh.strong_dual le_rfl
  let x₀ := supportPt h t₀
  have hx₀1 : μ x₀ = 1 := supportPt_dual_eq hh t₀
  have hdef : Defining (StrongGauge.body μ 0) x₀ (fun z => μ (z - 0) - 1) :=
    (hμ.defining (by simpa using hx₀1)).1
  obtain ⟨c_n, hc_n_pos, hnorm_eq⟩ := supportPt_normal hh t₀
  have hfd_def : fderiv ℝ (fun z => μ (z - 0) - 1) x₀ = fderiv ℝ μ x₀ := by
    have hfun : (fun z => μ (z - 0) - 1) = fun z => μ z - 1 := by funext z; simp
    have hx_ne : x₀ ≠ 0 := fun h0 => by rw [h0, hμ.zero] at hx₀1; norm_num at hx₀1
    rw [hfun, ((hμ.smooth x₀ hx_ne).differentiableAt (by simp)).hasFDerivAt.sub_const 1 |>.fderiv]
  -- Check injectivity of `(axisMap b₀, fderiv def x₀)`!
  have h_inj : ∀ u : P, axisMap b₀ u = 0 → fderiv ℝ (fun z => μ (z - 0) - 1) x₀ u = 0 → u = 0 := by
    intro u hu0 hdu
    rw [hfd_def] at hdu
    have hi : inner ℝ (direction t₀) u = 0 := by
      have h1 := congrArg (fun L : P →L[ℝ] ℝ => L u) hnorm_eq
      change c_n * fderiv ℝ μ x₀ u = inner ℝ (direction t₀) u at h1
      rw [hdu, mul_zero] at h1
      exact h1.symm
    cases b₀
    · change u 0 = 0 at hu0
      have h1 : Real.cos t₀ * u 0 + Real.sin t₀ * u 1 = 0 := by
        simpa [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, direction, mul_comm] using hi
      rw [hu0, mul_zero, zero_add] at h1
      have hu1 : u 1 = 0 := (mul_eq_zero.mp h1).resolve_left (by simpa [axisCos] using hc₀)
      ext i; fin_cases i <;> assumption
    · change u 1 = 0 at hu0
      have h1 : Real.cos t₀ * u 0 + Real.sin t₀ * u 1 = 0 := by
        simpa [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, direction, mul_comm] using hi
      rw [hu0, mul_zero, add_zero] at h1
      have hu0' : u 0 = 0 := (mul_eq_zero.mp h1).resolve_left (by simpa [axisCos] using hc₀)
      ext i; fin_cases i <;> assumption
  -- Exact `OvalGraphs.graph_exists` construction along our chosen axis `b₀`!
  let T : P → ℝ × ℝ := fun u => (axisMap b₀ u, μ (x₀ + u - 0) - 1)
  have hz : T 0 = 0 := by simp [T, hx₀1]
  have hc_add : Tendsto (fun u : P => x₀ + u) (𝓝 0) (𝓝 x₀) :=
    by simpa using (tendsto_const_nhds (x := x₀)).add (tendsto_id (x := 𝓝 (0 : P)))
  have hs_T : ∀ᶠ u in 𝓝 0, ContDiffAt ℝ ∞ T u := by
    filter_upwards [hc_add.eventually hdef.2.2] with u hu
    exact (axisMap b₀).contDiff.contDiffAt.prodMk (hu.1.comp u (contDiffAt_const.add contDiffAt_id))
  have hr_T (u : P) (hu : fderiv ℝ T 0 u = 0) : u = 0 := by
    have hd : ContDiffAt ℝ ∞ (fun z => μ (z - 0) - 1) (x₀ + 0) := by rw [add_zero]; exact hdef.2.2.self_of_nhds.1
    have hh_fd := (axisMap b₀).hasFDerivAt.prodMk
      ((hd.differentiableAt (by simp)).hasFDerivAt.comp (f := fun y => x₀ + y) 0 ((hasFDerivAt_id _).const_add x₀))
    rw [show fderiv ℝ T 0 = _ from hh_fd.fderiv, add_zero] at hu
    exact h_inj u (congrArg Prod.fst hu) (congrArg Prod.snd hu)
  obtain ⟨R, hR0, hRl, hRr⟩ := Caps.inverse_germ hz hs_T (by simp [P, V, Module.finrank_prod]) hr_T
  let Y : ℝ → P := fun ξ => R (ξ, 0)
  have hpair : Tendsto (fun ξ : ℝ => (ξ, (0 : ℝ))) (𝓝 0) (𝓝 0) := tendsto_id.prodMk_nhds tendsto_const_nhds
  have hY : ∀ᶠ ξ in 𝓝 0, ContDiffAt ℝ ∞ Y ξ ∧ T (Y ξ) = (ξ, 0) := by
    filter_upwards [hpair.eventually hRr] with ξ hξ
    exact ⟨hξ.1.comp ξ (contDiffAt_id.prodMk contDiffAt_const), hξ.2⟩
  let g : ℝ → ℝ := fun ξ => axisMap (!b₀) (Y ξ)
  have hGraph : GraphAt (frontier (StrongGauge.body μ 0)) x₀ b₀ g := by
    refine ⟨supportPt_mem_frontier hh t₀, by simp [g, Y, show ((0 : ℝ), (0 : ℝ)) = 0 from rfl, hR0], ?_, ?_⟩
    · exact hY.mono fun ξ hξ => (axisMap (!b₀)).contDiff.contDiffAt.comp ξ hξ.1
    · have hsub : Tendsto (fun y => y - x₀) (𝓝 x₀) (𝓝 0) :=
        by simpa using (tendsto_id (x := 𝓝 x₀)).sub (tendsto_const_nhds (x := x₀))
      have hm : Tendsto (axisMap b₀) (𝓝 0) (𝓝 0) :=
        ((axisMap b₀).continuous.tendsto 0).mono_right (by rw [map_zero])
      filter_upwards [hsub.eventually hRl, hsub.eventually (hm.eventually hY), Defining.frontier_iff hdef]
        with y h1 h2 hf
      rw [hf, ← axis_apply, ← axis_apply]
      constructor
      · intro h0
        have eq : T (y - x₀) = (axisMap b₀ (y - x₀), 0) := by simp [T, add_sub_cancel]; simpa using h0
        rw [eq] at h1
        exact congrArg (axisMap (!b₀)) h1.symm
      · intro h0
        have et := h2.2
        have eq := axes_ext b₀ (congrArg Prod.fst et).symm h0
        have h0' : μ (x₀ + Y (axisMap b₀ (y - x₀)) - 0) - 1 = 0 := congrArg Prod.snd et
        rwa [← eq, add_sub_cancel] at h0'
  refine ⟨g, hGraph, ?_⟩
  -- Compute all 5 derivatives of `g` at `0` by differentiating `g (ξ t) = η t` along `t ↦ supportPt h t`!
  let ξ : ℝ → ℝ := fun t => along b₀ (supportPt h t - x₀)
  let η : ℝ → ℝ := fun t => along (!b₀) (supportPt h t - x₀)
  let H : ℝ → ℝ := h ∘ direction
  have hH_sm : ContDiff ℝ ∞ H :=
    contDiff_iff_contDiffAt.mpr fun t => (hh.smooth _ (direction_ne t)).comp t direction_smooth.contDiffAt
  let ρ : ℝ → ℝ := fun t => H t + iteratedDeriv 2 H t
  have hρ_pos (t : ℝ) : 0 < ρ t := angular_curv_pos hh t
  have hρ_sm : ContDiff ℝ ∞ ρ := hH_sm.add (contDiff_iteratedDeriv_infty_local hH_sm 2)
  have hξ0 : ξ t₀ = 0 := by simp [ξ, x₀, along]
  have hξ_d (t : ℝ) : HasDerivAt ξ (axisSign b₀ * axisCos b₀ t * ρ t) t := by
    have h1 := (axisMap b₀).hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_supportPt hh t).sub_const x₀)
    have h2 : (axisMap b₀) ((h (direction t) + iteratedDeriv 2 (h ∘ direction) t) • rot90 (direction t)) =
        axisSign b₀ * axisCos b₀ t * ρ t := by
      rw [map_smul, axis_apply, (along_rot90_direction b₀ t).1, smul_eq_mul]; dsimp only [ρ, H, Function.comp_def]; ring
    have hfun : (⇑(axisMap b₀) ∘ fun x => supportPt h x - x₀) = ξ := funext fun _ => axis_apply b₀ _
    rw [← hfun]; exact h1.congr_deriv h2
  have hη_d (t : ℝ) : HasDerivAt η (axisSign b₀ * axisSin b₀ t * ρ t) t := by
    have h1 := (axisMap (!b₀)).hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_supportPt hh t).sub_const x₀)
    have h2 : (axisMap (!b₀)) ((h (direction t) + iteratedDeriv 2 (h ∘ direction) t) • rot90 (direction t)) =
        axisSign b₀ * axisSin b₀ t * ρ t := by
      rw [map_smul, axis_apply, (along_rot90_direction b₀ t).2, smul_eq_mul]; dsimp only [ρ, H, Function.comp_def]; ring
    have hfun : (⇑(axisMap (!b₀)) ∘ fun x => supportPt h x - x₀) = η := funext fun _ => axis_apply (!b₀) _
    rw [← hfun]; exact h1.congr_deriv h2
  have hsp_cont : Continuous (supportPt h) := continuous_iff_continuousAt.mpr fun t =>
    (hasDerivAt_supportPt hh t).continuousAt
  have hsp_t : Tendsto (supportPt h) (𝓝 t₀) (𝓝 x₀) := hsp_cont.continuousAt.tendsto
  have hξ_t : Tendsto ξ (𝓝 t₀) (𝓝 0) := by
    have := (hξ_d t₀).continuousAt.tendsto; rwa [hξ0] at this
  have hg_ev : (fun t => g (ξ t)) =ᶠ[𝓝 t₀] η := by
    filter_upwards [hsp_t.eventually hGraph.2.2.2] with t ht
    exact (ht.mp (supportPt_mem_frontier hh t)).symm
  have hc_ne_ev : ∀ᶠ t in 𝓝 t₀, axisCos b₀ t ≠ 0 :=
    (hasDerivAt_axisCos b₀ t₀).continuousAt.eventually_ne hc₀
  have hσ_ne : axisSign b₀ ≠ 0 := by cases b₀ <;> simp [axisSign]
  have hstep : ∀ (n : ℕ) (F : ℝ → ℝ),
      (∀ᶠ t in 𝓝 t₀, iteratedDeriv n g (ξ t) = F t) →
      ∀ᶠ t in 𝓝 t₀, iteratedDeriv (n + 1) g (ξ t) =
        deriv F t / (axisSign b₀ * axisCos b₀ t * ρ t) := by
    intro n F hF_eq
    filter_upwards [eventually_eventually_nhds.mpr hF_eq, hξ_t.eventually hGraph.2.2.1, hc_ne_ev]
      with t hFt hgt hct
    have hg_n_sm : ContDiffAt ℝ ∞ (iteratedDeriv n g) (ξ t) := by
      clear hF_eq hFt hct
      induction n with
      | zero => simpa [iteratedDeriv_zero] using hgt
      | succ m ih => rw [iteratedDeriv_succ]; exact contDiffAt_deriv ih
    have hcomp : HasDerivAt (fun s => iteratedDeriv n g (ξ s))
        (iteratedDeriv (n + 1) g (ξ t) * (axisSign b₀ * axisCos b₀ t * ρ t)) t := by
      have h1 : HasDerivAt (iteratedDeriv n g) (iteratedDeriv (n + 1) g (ξ t)) (ξ t) := by
        rw [iteratedDeriv_succ]; exact (hg_n_sm.differentiableAt (by simp)).hasDerivAt
      exact h1.comp t (hξ_d t)
    have hFt' : (fun s => iteratedDeriv n g (ξ s)) =ᶠ[𝓝 t] F := hFt
    have hdeq : deriv F t = iteratedDeriv (n + 1) g (ξ t) * (axisSign b₀ * axisCos b₀ t * ρ t) := by
      rw [← hFt'.deriv_eq]; exact hcomp.deriv
    have hden : axisSign b₀ * axisCos b₀ t * ρ t ≠ 0 :=
      mul_ne_zero (mul_ne_zero hσ_ne hct) (hρ_pos t).ne'
    rw [hdeq, mul_div_cancel_right₀ _ hden]
  have hρ_d (m : ℕ) (t : ℝ) : iteratedDeriv m ρ t = iteratedDeriv m H t + iteratedDeriv (m + 2) H t := by
    have h1 : iteratedDeriv m (fun u => H u + iteratedDeriv 2 H u) t =
        iteratedDeriv m H t + iteratedDeriv m (iteratedDeriv 2 H) t :=
      iteratedDeriv_fun_add (hH_sm.contDiffAt.of_le (by simp))
        ((contDiff_iteratedDeriv_infty_local hH_sm 2).contDiffAt.of_le (by simp))
    rw [show ρ = fun u => H u + iteratedDeriv 2 H u from rfl, h1, iteratedDeriv_add_right_local H 2 m]
  have hρ1_d (t : ℝ) : HasDerivAt ρ (deriv ρ t) t := (hρ_sm.differentiable (by simp) t).hasDerivAt
  have hρ2_d (t : ℝ) : HasDerivAt (deriv ρ) (iteratedDeriv 2 ρ t) t := by
    have h1 := ((contDiff_iteratedDeriv_infty_local hρ_sm 1).differentiable (by simp) t).hasDerivAt
    simpa [iteratedDeriv_succ, iteratedDeriv_one] using h1
  have hρ3_d (t : ℝ) : HasDerivAt (iteratedDeriv 2 ρ) (iteratedDeriv 3 ρ t) t := by
    have h1 := ((contDiff_iteratedDeriv_infty_local hρ_sm 2).differentiable (by simp) t).hasDerivAt
    rwa [← iteratedDeriv_succ] at h1
  let F1 : ℝ → ℝ := fun t => axisSin b₀ t / axisCos b₀ t
  have hF1_ev : ∀ᶠ t in 𝓝 t₀, iteratedDeriv 1 g (ξ t) = F1 t := by
    have h1 := hstep 0 η hg_ev
    filter_upwards [h1, hc_ne_ev] with t ht hct
    rw [ht, (hη_d t).deriv]
    dsimp only [F1]; field_simp [hct, hσ_ne, (hρ_pos t).ne']
  let F2 : ℝ → ℝ := fun t => -1 / (axisCos b₀ t ^ 3 * ρ t)
  have hF2_ev : ∀ᶠ t in 𝓝 t₀, iteratedDeriv 2 g (ξ t) = F2 t := by
    have h2 := hstep 1 F1 hF1_ev
    filter_upwards [h2, hc_ne_ev] with t ht hct
    have hd : HasDerivAt F1
        ((-axisSign b₀ * axisCos b₀ t * axisCos b₀ t - axisSin b₀ t * (axisSign b₀ * axisSin b₀ t)) /
          axisCos b₀ t ^ 2) t := (hasDerivAt_axisSin b₀ t).fun_div (hasDerivAt_axisCos b₀ t) hct
    rw [ht, hd.deriv]
    exact alg_F2 hct (hρ_pos t).ne' (axisCos_sq_add_axisSin_sq b₀ t)
  let F3 : ℝ → ℝ := fun t =>
    axisSign b₀ * deriv ρ t / (axisCos b₀ t ^ 4 * ρ t ^ 3) + 3 * axisSin b₀ t / (axisCos b₀ t ^ 5 * ρ t ^ 2)
  have hF3_ev : ∀ᶠ t in 𝓝 t₀, iteratedDeriv 3 g (ξ t) = F3 t := by
    have h3 := hstep 2 F2 hF2_ev
    filter_upwards [h3, hc_ne_ev] with t ht hct
    have hρ_ne : ρ t ≠ 0 := (hρ_pos t).ne'
    have hden_d : HasDerivAt (fun u => axisCos b₀ u ^ 3 * ρ u)
        (3 * axisCos b₀ t ^ 2 * (axisSign b₀ * axisSin b₀ t) * ρ t + axisCos b₀ t ^ 3 * deriv ρ t) t := by
      have := ((hasDerivAt_axisCos b₀ t).fun_pow 3).fun_mul (hρ1_d t)
      exact this.congr_deriv (by ring)
    have hd := (hasDerivAt_const t (-1 : ℝ)).fun_div hden_d (mul_ne_zero (pow_ne_zero 3 hct) hρ_ne)
    rw [ht, hd.deriv]
    exact alg_F3 hct hρ_ne
  let F4 : ℝ → ℝ := fun t =>
    iteratedDeriv 2 ρ t / (axisCos b₀ t ^ 5 * ρ t ^ 4) +
    (12 * axisCos b₀ t ^ 2 * ρ t ^ 2 - 3 * axisCos b₀ t ^ 2 * deriv ρ t ^ 2 -
      10 * axisCos b₀ t * ρ t * deriv ρ t * axisSin b₀ t * axisSign b₀ - 15 * ρ t ^ 2) /
    (axisCos b₀ t ^ 7 * ρ t ^ 5)
  have hF4_ev : ∀ᶠ t in 𝓝 t₀, iteratedDeriv 4 g (ξ t) = F4 t := by
    have h4 := hstep 3 F3 hF3_ev
    filter_upwards [h4, hc_ne_ev] with t ht hct
    have hρ_ne : ρ t ≠ 0 := (hρ_pos t).ne'
    have hda := ((hasDerivAt_const t (axisSign b₀)).fun_mul (hρ2_d t)).fun_div
      (((hasDerivAt_axisCos b₀ t).fun_pow 4).fun_mul ((hρ1_d t).fun_pow 3))
      (mul_ne_zero (pow_ne_zero 4 hct) (pow_ne_zero 3 hρ_ne))
    have hdb := ((hasDerivAt_const t (3 : ℝ)).fun_mul (hasDerivAt_axisSin b₀ t)).fun_div
      (((hasDerivAt_axisCos b₀ t).fun_pow 5).fun_mul ((hρ1_d t).fun_pow 2))
      (mul_ne_zero (pow_ne_zero 5 hct) (pow_ne_zero 2 hρ_ne))
    have hda' : HasDerivAt (fun u => axisSign b₀ * deriv ρ u / (axisCos b₀ u ^ 4 * ρ u ^ 3))
        ((axisSign b₀ * iteratedDeriv 2 ρ t * (axisCos b₀ t ^ 4 * ρ t ^ 3) -
          axisSign b₀ * deriv ρ t *
            (4 * axisCos b₀ t ^ 3 * (axisSign b₀ * axisSin b₀ t) * ρ t ^ 3 +
              axisCos b₀ t ^ 4 * (3 * ρ t ^ 2 * deriv ρ t))) /
          (axisCos b₀ t ^ 4 * ρ t ^ 3) ^ 2) t :=
      hda.congr_deriv (by ring)
    have hdb' : HasDerivAt (fun u => 3 * axisSin b₀ u / (axisCos b₀ u ^ 5 * ρ u ^ 2))
        ((3 * (-axisSign b₀ * axisCos b₀ t) * (axisCos b₀ t ^ 5 * ρ t ^ 2) -
          3 * axisSin b₀ t *
            (5 * axisCos b₀ t ^ 4 * (axisSign b₀ * axisSin b₀ t) * ρ t ^ 2 +
              axisCos b₀ t ^ 5 * (2 * ρ t * deriv ρ t))) /
          (axisCos b₀ t ^ 5 * ρ t ^ 2) ^ 2) t :=
      hdb.congr_deriv (by ring)
    rw [ht, (hda'.fun_add hdb').deriv]
    exact alg_F4 hct hρ_ne (axisCos_sq_add_axisSin_sq b₀ t)
  have hF5_at0 : iteratedDeriv 5 g 0 =
      graphJet5OfSupport b₀ t₀ (fun j => iteratedDeriv j.val H t₀) 4 := by
    have h5 := (hstep 4 F4 hF4_ev).self_of_nhds
    rw [hξ0] at h5; rw [h5]
    have hρ_ne : ρ t₀ ≠ 0 := (hρ_pos t₀).ne'
    have hc_d := hasDerivAt_axisCos b₀ t₀
    have hs_d := hasDerivAt_axisSin b₀ t₀
    have hr0_d := hρ1_d t₀
    have hr1_d := hρ2_d t₀
    have hr2_d := hρ3_d t₀
    have hda := hr2_d.fun_div ((hc_d.fun_pow 5).fun_mul (hr0_d.fun_pow 4))
      (mul_ne_zero (pow_ne_zero 5 hc₀) (pow_ne_zero 4 hρ_ne))
    have hnum_d :=
      ((((hasDerivAt_const t₀ (12 : ℝ)).fun_mul (hc_d.fun_pow 2)).fun_mul (hr0_d.fun_pow 2)).fun_sub
        (((hasDerivAt_const t₀ (3 : ℝ)).fun_mul (hc_d.fun_pow 2)).fun_mul (hr1_d.fun_pow 2))).fun_sub
      ((((((hasDerivAt_const t₀ (10 : ℝ)).fun_mul hc_d).fun_mul hr0_d).fun_mul hr1_d).fun_mul hs_d).fun_mul
        (hasDerivAt_const t₀ (axisSign b₀))) |>.fun_sub
      ((hasDerivAt_const t₀ (15 : ℝ)).fun_mul (hr0_d.fun_pow 2))
    have hdb := hnum_d.fun_div ((hc_d.fun_pow 7).fun_mul (hr0_d.fun_pow 5))
      (mul_ne_zero (pow_ne_zero 7 hc₀) (pow_ne_zero 5 hρ_ne))
    have hda_val : deriv (fun t => iteratedDeriv 2 ρ t / (axisCos b₀ t ^ 5 * ρ t ^ 4)) t₀ =
        (axisCos b₀ t₀ * ρ t₀ * iteratedDeriv 3 ρ t₀ -
          5 * axisSign b₀ * axisSin b₀ t₀ * ρ t₀ * iteratedDeriv 2 ρ t₀ -
          4 * axisCos b₀ t₀ * deriv ρ t₀ * iteratedDeriv 2 ρ t₀) /
        (axisCos b₀ t₀ ^ 6 * ρ t₀ ^ 5) := by
      rw [hda.deriv]; generalize axisCos b₀ t₀ = c at hc₀ ⊢; generalize axisSin b₀ t₀ = s
      generalize ρ t₀ = r0 at hρ_ne ⊢; generalize deriv ρ t₀ = r1
      generalize iteratedDeriv 2 ρ t₀ = r2; generalize iteratedDeriv 3 ρ t₀ = r3
      field_simp [hc₀, hρ_ne]; ring
    have hdb_val : deriv (fun t => (12 * axisCos b₀ t ^ 2 * ρ t ^ 2 - 3 * axisCos b₀ t ^ 2 * deriv ρ t ^ 2 -
        10 * axisCos b₀ t * ρ t * deriv ρ t * axisSin b₀ t * axisSign b₀ - 15 * ρ t ^ 2) /
        (axisCos b₀ t ^ 7 * ρ t ^ 5)) t₀ =
        (axisCos b₀ t₀ * ρ t₀ * (24 * axisCos b₀ t₀ * axisSign b₀ * axisSin b₀ t₀ * ρ t₀ ^ 2 +
          24 * axisCos b₀ t₀ ^ 2 * ρ t₀ * deriv ρ t₀ -
          6 * axisCos b₀ t₀ * axisSign b₀ * axisSin b₀ t₀ * deriv ρ t₀ ^ 2 -
          6 * axisCos b₀ t₀ ^ 2 * deriv ρ t₀ * iteratedDeriv 2 ρ t₀ -
          10 * axisSign b₀ ^ 2 * axisSin b₀ t₀ ^ 2 * ρ t₀ * deriv ρ t₀ -
          10 * axisCos b₀ t₀ * deriv ρ t₀ ^ 2 * axisSin b₀ t₀ * axisSign b₀ -
          10 * axisCos b₀ t₀ * ρ t₀ * iteratedDeriv 2 ρ t₀ * axisSin b₀ t₀ * axisSign b₀ +
          10 * axisCos b₀ t₀ ^ 2 * ρ t₀ * deriv ρ t₀ * axisSign b₀ ^ 2 -
          30 * ρ t₀ * deriv ρ t₀) -
        (7 * axisSign b₀ * axisSin b₀ t₀ * ρ t₀ + 5 * axisCos b₀ t₀ * deriv ρ t₀) *
          (12 * axisCos b₀ t₀ ^ 2 * ρ t₀ ^ 2 - 3 * axisCos b₀ t₀ ^ 2 * deriv ρ t₀ ^ 2 -
            10 * axisCos b₀ t₀ * ρ t₀ * deriv ρ t₀ * axisSin b₀ t₀ * axisSign b₀ - 15 * ρ t₀ ^ 2)) /
        (axisCos b₀ t₀ ^ 8 * ρ t₀ ^ 6) := by
      rw [hdb.deriv]; generalize axisCos b₀ t₀ = c at hc₀ ⊢; generalize axisSin b₀ t₀ = s
      generalize ρ t₀ = r0 at hρ_ne ⊢; generalize deriv ρ t₀ = r1
      generalize iteratedDeriv 2 ρ t₀ = r2
      field_simp [hc₀, hρ_ne]; ring
    dsimp only [F4]
    rw [deriv_fun_add hda.differentiableAt hdb.differentiableAt, hda_val, hdb_val]
    have hrhs : graphJet5OfSupport b₀ t₀ (fun j => iteratedDeriv j.val H t₀) 4 =
        axisSign b₀ * iteratedDeriv 3 ρ t₀ / (axisCos b₀ t₀ ^ 6 * ρ t₀ ^ 5) +
        axisSign b₀ * (-86 * axisCos b₀ t₀ ^ 3 * ρ t₀ ^ 2 * deriv ρ t₀ -
          10 * axisCos b₀ t₀ ^ 3 * ρ t₀ * deriv ρ t₀ * iteratedDeriv 2 ρ t₀ +
          15 * axisCos b₀ t₀ ^ 3 * deriv ρ t₀ ^ 3 -
          60 * axisCos b₀ t₀ ^ 2 * ρ t₀ ^ 3 * axisSin b₀ t₀ * axisSign b₀ -
          15 * axisCos b₀ t₀ ^ 2 * ρ t₀ ^ 2 * iteratedDeriv 2 ρ t₀ * axisSin b₀ t₀ * axisSign b₀ +
          55 * axisCos b₀ t₀ ^ 2 * ρ t₀ * deriv ρ t₀ ^ 2 * axisSin b₀ t₀ * axisSign b₀ +
          105 * axisCos b₀ t₀ * ρ t₀ ^ 2 * deriv ρ t₀ +
          105 * ρ t₀ ^ 3 * axisSin b₀ t₀ * axisSign b₀) /
        (axisCos b₀ t₀ ^ 9 * ρ t₀ ^ 7) := by
      have e0 : (fun j : Fin 6 => iteratedDeriv j.val H t₀) 0 + (fun j : Fin 6 => iteratedDeriv j.val H t₀) 2 = ρ t₀ := by
        have := hρ_d 0 t₀; simpa [iteratedDeriv_zero] using this.symm
      have e1 : (fun j : Fin 6 => iteratedDeriv j.val H t₀) 1 + (fun j : Fin 6 => iteratedDeriv j.val H t₀) 3 = deriv ρ t₀ := by
        have := hρ_d 1 t₀; simpa [iteratedDeriv_one] using this.symm
      have e2 : (fun j : Fin 6 => iteratedDeriv j.val H t₀) 2 + (fun j : Fin 6 => iteratedDeriv j.val H t₀) 4 = iteratedDeriv 2 ρ t₀ :=
        (hρ_d 2 t₀).symm
      have e3 : (fun j : Fin 6 => iteratedDeriv j.val H t₀) 3 + (fun j : Fin 6 => iteratedDeriv j.val H t₀) 5 = iteratedDeriv 3 ρ t₀ :=
        (hρ_d 3 t₀).symm
      change axisSign b₀ * ((fun j : Fin 6 => iteratedDeriv j.val H t₀) 3 + (fun j : Fin 6 => iteratedDeriv j.val H t₀) 5) /
          (axisCos b₀ t₀ ^ 6 * ((fun j : Fin 6 => iteratedDeriv j.val H t₀) 0 + (fun j : Fin 6 => iteratedDeriv j.val H t₀) 2) ^ 5) + _ = _
      rw [e0, e1, e2, e3]
    rw [hrhs]
    exact alg_F5 hc₀ hρ_ne (axisCos_sq_add_axisSin_sq b₀ t₀)
  intro k; fin_cases k
  · have h1 := hF1_ev.self_of_nhds; rw [hξ0] at h1; simpa [graphJet5OfSupport, F1] using h1
  · have h2 := hF2_ev.self_of_nhds; rw [hξ0] at h2
    simpa [graphJet5OfSupport, F2, ρ, H] using h2
  · have h3 := hF3_ev.self_of_nhds; rw [hξ0] at h3
    have h0 := hρ_d 0 t₀; rw [iteratedDeriv_zero, iteratedDeriv_zero] at h0
    have h1 := hρ_d 1 t₀; rw [iteratedDeriv_one, iteratedDeriv_one] at h1
    change iteratedDeriv 3 g 0 =
      axisSign b₀ * (iteratedDeriv 1 H t₀ + iteratedDeriv 3 H t₀) /
        (axisCos b₀ t₀ ^ 4 * (iteratedDeriv 0 H t₀ + iteratedDeriv 2 H t₀) ^ 3) +
      3 * axisSin b₀ t₀ / (axisCos b₀ t₀ ^ 5 * (iteratedDeriv 0 H t₀ + iteratedDeriv 2 H t₀) ^ 2)
    rw [iteratedDeriv_zero, iteratedDeriv_one, ← h0, ← h1]; exact h3
  · have h4 := hF4_ev.self_of_nhds; rw [hξ0] at h4
    have h0 := hρ_d 0 t₀; rw [iteratedDeriv_zero, iteratedDeriv_zero] at h0
    have h1 := hρ_d 1 t₀; rw [iteratedDeriv_one, iteratedDeriv_one] at h1
    have h2 := hρ_d 2 t₀
    change iteratedDeriv 4 g 0 =
      (iteratedDeriv 2 H t₀ + iteratedDeriv 4 H t₀) /
        (axisCos b₀ t₀ ^ 5 * (iteratedDeriv 0 H t₀ + iteratedDeriv 2 H t₀) ^ 4) +
      (12 * axisCos b₀ t₀ ^ 2 * (iteratedDeriv 0 H t₀ + iteratedDeriv 2 H t₀) ^ 2 -
        3 * axisCos b₀ t₀ ^ 2 * (iteratedDeriv 1 H t₀ + iteratedDeriv 3 H t₀) ^ 2 -
        10 * axisCos b₀ t₀ * (iteratedDeriv 0 H t₀ + iteratedDeriv 2 H t₀) *
          (iteratedDeriv 1 H t₀ + iteratedDeriv 3 H t₀) * axisSin b₀ t₀ * axisSign b₀ -
        15 * (iteratedDeriv 0 H t₀ + iteratedDeriv 2 H t₀) ^ 2) /
      (axisCos b₀ t₀ ^ 7 * (iteratedDeriv 0 H t₀ + iteratedDeriv 2 H t₀) ^ 5)
    rw [iteratedDeriv_zero, iteratedDeriv_one, ← h0, ← h1, ← h2]; exact h4
  · exact hF5_at0

/-! ### Part 3: Regular billiard triangle & `LocalGraphs` from a matching support-function pair -/

/-- Strictly interior chord on `body μ 0` between two boundary points with strict inward initial slope. -/
private theorem chord_mem_body_of_inward {μ : P → ℝ} (hμ : StrongGauge μ)
    {x y : P} (hx : μ x = 1) (hy : μ y = 1)
    (hin : fderiv ℝ μ x (y - x) < 0) :
    ∀ t ∈ Ioo (0 : ℝ) 1, (1 - t) • x + t • y ∈ StrongGauge.body μ 0 := by
  intro t ⟨ht0, ht1⟩
  let f : ℝ → ℝ := fun s => μ (x + s • (y - x))
  have hx_ne : x ≠ 0 := fun h0 => by rw [h0, hμ.zero] at hx; norm_num at hx
  have hf_d0 : HasDerivAt f (fderiv ℝ μ x (y - x)) 0 := by
    have h_line : HasDerivAt (fun s : ℝ => x + s • (y - x)) (y - x) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (y - x)).const_add x
    have hμ0 : HasFDerivAt μ (fderiv ℝ μ x) (x + (0 : ℝ) • (y - x)) := by
      simpa using ((hμ.smooth x hx_ne).differentiableAt (by simp)).hasFDerivAt
    have h1 := hμ0.comp_hasDerivAt 0 h_line
    simpa [f, Function.comp_def] using h1
  have hlt_ev : ∀ᶠ s in 𝓝[>] (0 : ℝ), f s < f 0 := by
    have hslope := hf_d0.tendsto_slope_zero_right
    have hneg : ∀ᶠ s in 𝓝[>] (0 : ℝ), s⁻¹ * (f s - f 0) < 0 := by
      filter_upwards [hslope.eventually (gt_mem_nhds hin)] with s hs
      simpa [smul_eq_mul, zero_add] using hs
    filter_upwards [hneg, self_mem_nhdsWithin] with s hs hsp
    have hsp' : 0 < s := hsp
    have hsub : f s - f 0 < 0 := by
      have := mul_neg_of_pos_of_neg hsp' hs
      rwa [← mul_assoc, mul_inv_cancel₀ hsp'.ne', one_mul] at this
    linarith
  have hlt_int : ∀ᶠ s in 𝓝[>] (0 : ℝ), s < t ∧ f s < 1 :=
    (eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds ht0)).and
      (hlt_ev.mono fun s hs => by simpa [f, hx] using hs)
  obtain ⟨δ, hδ_pos, hδ_lt, hfδ⟩ : ∃ δ : ℝ, 0 < δ ∧ δ < t ∧ f δ < 1 := by
    have hne : (𝓝[>] (0 : ℝ)).NeBot := nhdsWithin_Ioi_neBot le_rfl
    obtain ⟨δ, hδ⟩ := (hlt_int.and self_mem_nhdsWithin).exists
    exact ⟨δ, hδ.2, hδ.1.1, hδ.1.2⟩
  let α : ℝ := (1 - t) / (1 - δ)
  let β : ℝ := (t - δ) / (1 - δ)
  have h1δ : 0 < 1 - δ := by linarith
  have hα0 : 0 < α := div_pos (by linarith) h1δ
  have hβ0 : 0 < β := div_pos (by linarith) h1δ
  have hαβ : α + β = 1 := by dsimp only [α, β]; field_simp [h1δ.ne']; ring
  have hcomb : (1 - t) • x + t • y = α • (x + δ • (y - x)) + β • y := by
    have h1 : α * (1 - δ) = 1 - t := div_mul_cancel₀ _ h1δ.ne'
    have h2 : α * δ + β = t := by dsimp only [α, β]; field_simp [h1δ.ne']; ring
    ext i; simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
    linear_combination -x i * h1 - y i * h2 + x i * hαβ * 0
  change μ ((1 - t) • x + t • y - 0) < 1
  rw [sub_zero, hcomb]
  have hcv := hμ.convex.2 (mem_univ (x + δ • (y - x))) (mem_univ y) hα0.le hβ0.le hαβ
  simp only [smul_eq_mul] at hcv
  calc μ (α • (x + δ • (y - x)) + β • y)
      ≤ α * f δ + β * μ y := hcv
    _ < α * 1 + β * 1 := by rw [hy]; nlinarith
    _ = 1 := by linarith

/-- **Master realization theorem**: given a `SmoothNorm F` and a positively curved `Domain Ω` with
`0 ∈ Ω` and `h_Ω := support Ω`, and 3 support contact pairs `(X_j = supportPt h_Ω (ψ j), p_j = supportPt F (φ j))`
satisfying the positive chord and reflection laws, produces:
1. `s ∈ triangles F Ω`,
2. `atContact F Ω s (j, false) = X j` and `atContact F Ω s (j, true) = p j`,
3. `LocalGraphs F Ω s b f` whose 5-jets equal `graphJet5OfSupport` on all 6 arcs! -/
theorem triangle_of_support_pair {F : Gauge 2} (hF : SmoothNorm F)
    {Ω : Set P} (hΩ : Domain Ω) (hp : Positive Ω) (ho : (0 : P) ∈ Ω)
    {φ ψ : Fin 3 → ℝ} {ℓ lam : Fin 3 → ℝ} {b : Axis}
    (hℓ : ∀ j : Fin 3, 0 < ℓ j)
    (hchord : ∀ j : Fin 3, supportPt (support Ω) (ψ (j + 1)) - supportPt (support Ω) (ψ j) = ℓ j • direction (φ j))
    (hjump : ∀ j : Fin 3, supportPt (F : P → ℝ) (φ (j - 1)) - supportPt (F : P → ℝ) (φ j) = lam j • direction (ψ j))
    (hin : ∀ j : Fin 3, inner ℝ (direction (ψ j)) (direction (φ j)) < 0)
    (hout : ∀ j : Fin 3, 0 < inner ℝ (direction (ψ (j + 1))) (direction (φ j)))
    (hc_f : ∀ j : Fin 3, axisCos (b (j, false)) (ψ j) ≠ 0)
    (hc_t : ∀ j : Fin 3, axisCos (b (j, true)) (φ j) ≠ 0) :
    let s : State 2 := (supportPt (support Ω) (ψ 0), normalized F (direction (φ 0)))
    s ∈ triangles F Ω ∧
    (∀ j : Fin 3, atContact F Ω s (j, false) = supportPt (support Ω) (ψ j) ∧
      atContact F Ω s (j, true) = supportPt (F : P → ℝ) (φ j)) ∧
    ∃ f : Arcs, LocalGraphs F Ω s b f ∧
      (∀ j : Fin 3, ∀ k : Fin 5,
        iteratedDeriv (k.val + 1) (f (j, false)) 0 =
          graphJet5OfSupport (b (j, false)) (ψ j) (fun m => iteratedDeriv m.val (support Ω ∘ direction) (ψ j)) k ∧
        iteratedDeriv (k.val + 1) (f (j, true)) 0 =
          graphJet5OfSupport (b (j, true)) (φ j) (fun m => iteratedDeriv m.val ((F : P → ℝ) ∘ direction) (φ j)) k) := by
  -- Identify `support Ω = centered Ω 0` (StrongGauge) and `Ω = body (dual (support Ω)) 0`!
  have hsup_eq : support Ω = centered Ω 0 := by
    funext v; rw [Polar.support_translate hΩ 0 v, inner_zero_right, add_zero]
  have hhΩ : StrongGauge (support Ω) := hsup_eq ▸ Polar.strong_centered hΩ hp ho
  have hΩ_eq : Ω = StrongGauge.body (StrongGauge.dual (support Ω)) 0 := by
    rw [hsup_eq]; exact (body_dual_centered_eq le_rfl hΩ hp ho).symm
  have hhF : StrongGauge (F : P → ℝ) :=
    ⟨fun a ha x => by simpa [Real.norm_of_nonneg ha] using map_smul_eq_mul F a x,
     fun x hx => (hF.2.2 x hx).1, fun x hx => hF.pos hx, fun x hx => (hF.2.2 x hx).2⟩
  -- Identify `frontier (dualBody F) = frontier (body (dual F) 0)`!
  have hdualF_fr : frontier (dualBody F) = frontier (StrongGauge.body (StrongGauge.dual (F : P → ℝ)) 0) := by
    obtain ⟨H, hH, hdualF, hFH⟩ := Polar.dual_body le_rfl hF
    have hH_sg : StrongGauge (H : P → ℝ) :=
      ⟨fun a ha x => by simpa [Real.norm_of_nonneg ha] using map_smul_eq_mul H a x,
       fun x hx => (hH.2.2 x hx).1, fun x hx => hH.pos hx, fun x hx => (hH.2.2 x hx).2⟩
    have hbody_H : StrongGauge.body (H : P → ℝ) 0 = Polar.ball H := by
      ext x; simp [StrongGauge.body, Polar.ball]
    have hcent : centered (StrongGauge.body (H : P → ℝ) 0) 0 = (F : P → ℝ) := by
      funext v
      have hdom := hH_sg.body_domain le_rfl 0
      apply le_antisymm
      · let A := ContinuousLinearEquiv.refl ℝ P
        obtain ⟨q, hq, hm⟩ := Polar.max_exists hdom (Polar.pull A v)
        rw [centered, Polar.height_eq hdom hq hm]
        simp only [A, sub_zero, Polar.pull_apply, ContinuousLinearEquiv.refl_apply]
        have hq_db : q ∈ dualBody F := by rwa [hdualF, ← hbody_H]
        rw [real_inner_comm]; exact hq_db v
      · by_cases hv0 : v = 0
        · rw [hv0, hhF.zero, (Polar.strong_centered hdom (hH_sg.body_positive 0) (hH_sg.body_mem 0)).zero]
        · have hFv_pos : 0 < F v := hhF.pos v hv0
          let w : P := (F v)⁻¹ • v
          have hFw : F w = 1 := by
            rw [hhF.hom _ (inv_pos.mpr hFv_pos).le, inv_mul_cancel₀ hFv_pos.ne']
          let q : P := momVector F w
          have hq_cl : q ∈ closure (StrongGauge.body (H : P → ℝ) 0) :=
            (hH_sg.frontier_of_val (by simpa using (hFH w hFw).1)).1
          have hge := Polar.height_ge (A := ContinuousLinearEquiv.refl ℝ P) (o := 0) (v := v) hdom hq_cl
          have heul : inner ℝ q w = 1 := by
            have := hhF.hom.euler hhF.smooth (unit_ne_zero hFw)
            rw [hFw] at this; simpa [q, momVector, momentum] using this
          have hinner : inner ℝ v q = F v := by
            have hv_eq : v = F v • w := by
              dsimp only [w]; rw [smul_smul, mul_inv_cancel₀ hFv_pos.ne', one_smul]
            conv_lhs => rw [hv_eq]
            rw [real_inner_smul_left, real_inner_comm, heul, mul_one]
          simpa [centered, Polar.pull_apply, sub_zero, real_inner_comm, hinner] using hge
    have hbody_eq : StrongGauge.body (H : P → ℝ) 0 = StrongGauge.body (StrongGauge.dual (F : P → ℝ)) 0 := by
      rw [← hcent]
      exact (body_dual_centered_eq le_rfl (hH_sg.body_domain le_rfl 0)
        (hH_sg.body_positive 0) (hH_sg.body_mem 0)).symm
    rw [hdualF, ← hbody_H, hbody_eq]
    have hd_sg : StrongGauge (StrongGauge.dual (F : P → ℝ)) := hhF.strong_dual le_rfl
    have hcl_eq : closure (StrongGauge.body (StrongGauge.dual (F : P → ℝ)) 0) =
        {x : P | StrongGauge.dual (F : P → ℝ) x ≤ 1} := by
      ext x
      constructor
      · intro hx
        have := (isClosed_le hd_sg.continuous continuous_const).closure_subset_iff.mpr
          (fun y (hy : StrongGauge.dual (F : P → ℝ) (y - 0) < 1) => by simpa using hy.le) hx
        exact this
      · intro hx
        by_cases hlt : StrongGauge.dual (F : P → ℝ) x < 1
        · exact subset_closure (by simpa [StrongGauge.body] using hlt)
        · exact (hd_sg.frontier_of_val (by simpa using le_antisymm hx (not_lt.mp hlt))).1
    have hint_eq : interior (closure (StrongGauge.body (StrongGauge.dual (F : P → ℝ)) 0)) =
        StrongGauge.body (StrongGauge.dual (F : P → ℝ)) 0 := by
      apply subset_antisymm
      · intro x hx
        have hx_le : StrongGauge.dual (F : P → ℝ) x ≤ 1 := by
          have hm : x ∈ closure (StrongGauge.body (StrongGauge.dual (F : P → ℝ)) 0) := interior_subset hx
          rwa [hcl_eq] at hm
        by_contra hnot
        have hx1 : StrongGauge.dual (F : P → ℝ) x = 1 :=
          le_antisymm hx_le (not_lt.mp (by simpa [StrongGauge.body] using hnot))
        obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds hx)
        have hxn : ‖x‖ ≠ 0 := by
          intro h0; have hx0 : x = 0 := norm_eq_zero.mp h0
          rw [hx0, hd_sg.zero] at hx1; norm_num at hx1
        have hxn_pos : 0 < ‖x‖ := lt_of_le_of_ne (norm_nonneg x) hxn.symm
        let t : ℝ := 1 + r / (2 * ‖x‖)
        have ht1 : 1 < t := by dsimp only [t]; linarith [div_pos hr (mul_pos two_pos hxn_pos)]
        have hmem : t • x ∈ Metric.ball x r := by
          rw [Metric.mem_ball, dist_eq_norm, show t • x - x = (r / (2 * ‖x‖)) • x by dsimp only [t]; module,
            norm_smul, Real.norm_of_nonneg (div_nonneg hr.le (by positivity))]
          have hcalc : r / (2 * ‖x‖) * ‖x‖ = r / 2 := by field_simp [hxn]
          linarith
        have hle : StrongGauge.dual (F : P → ℝ) (t • x) ≤ 1 := by
          have := interior_subset (hball hmem); rwa [hcl_eq] at this
        rw [hd_sg.hom t (by linarith) x, hx1, mul_one] at hle
        linarith
      · exact interior_maximal subset_closure (hd_sg.body_open 0)
    rw [frontier, frontier, closure_closure, hint_eq, (hd_sg.body_open 0).interior_eq]
  -- Define states `S j = (X j, normalized F (direction (φ j)))`
  let X : Fin 3 → P := fun j => supportPt (support Ω) (ψ j)
  let p : Fin 3 → P := fun j => supportPt (F : P → ℝ) (φ j)
  let v : Fin 3 → P := fun j => normalized F (direction (φ j))
  have hv_unit (j : Fin 3) : F (v j) = 1 := hF.unit (direction_ne (φ j))
  have hmom_v (j : Fin 3) : momVector F (v j) = p j := by
    dsimp only [v, p, supportPt, momVector]
    rw [hF.momentum_unit (direction_ne (φ j))]
    rfl
  let μ := StrongGauge.dual (support Ω)
  have hμ : StrongGauge μ := hhΩ.strong_dual le_rfl
  have hdef_X (j : Fin 3) : Defining Ω (X j) (fun z => μ (z - 0) - 1) := by
    rw [hΩ_eq]; exact (hμ.defining (by simpa using supportPt_dual_eq hhΩ (ψ j))).1
  have hstep_j (j : Fin 3) : Step F Ω (X j, v j) (X (j + 1), v (j + 1)) := by
    obtain ⟨c0, hc0, hn0⟩ := supportPt_normal hhΩ (ψ j)
    obtain ⟨c1, hc1, hn1⟩ := supportPt_normal hhΩ (ψ (j + 1))
    have hfd_eq (k : Fin 3) : fderiv ℝ (fun z => μ (z - 0) - 1) (X k) = fderiv ℝ μ (X k) := by
      have hfun : (fun z => μ (z - 0) - 1) = fun z => μ z - 1 := by funext z; simp
      have hxk1 : μ (X k) = 1 := supportPt_dual_eq hhΩ (ψ k)
      have hne : X k ≠ 0 := fun h0 => by rw [h0, hμ.zero] at hxk1; norm_num at hxk1
      rw [hfun, ((hμ.smooth _ hne).differentiableAt (by simp)).hasFDerivAt.sub_const 1 |>.fderiv]
    have hdir_sign (k : Fin 3) (c : ℝ) (hc : 0 < c) (hn : c • fderiv ℝ μ (X k) = innerSL ℝ (direction (ψ k))) (w : P) :
        fderiv ℝ (fun z => μ (z - 0) - 1) (X k) w = c⁻¹ * inner ℝ (direction (ψ k)) w := by
      rw [hfd_eq k]
      have h1 := congrArg (fun L : P →L[ℝ] ℝ => L w) hn
      simp only [smul_apply, smul_eq_mul, innerSL_apply_apply] at h1
      rw [← h1, inv_mul_cancel_left₀ hc.ne']
    have hFv_pos : 0 < F (direction (φ j)) := hF.pos (direction_ne (φ j))
    have hFv1_pos : 0 < F (direction (φ (j + 1))) := hF.pos (direction_ne (φ (j + 1)))
    have hout_s : (X j, v j) ∈ outgoing F Ω := by
      refine ⟨hΩ_eq ▸ supportPt_mem_frontier hhΩ (ψ j), hv_unit j, fun z => μ (z - 0) - 1, hdef_X j, ?_⟩
      rw [hdir_sign j c0 hc0 hn0 (v j)]
      simp only [v, normalized, inner_smul_right]
      exact mul_neg_of_pos_of_neg (inv_pos.mpr hc0) (mul_neg_of_pos_of_neg (inv_pos.mpr hFv_pos) (hin j))
    have hflight : FirstFlight Ω (X j) (v j) (X (j + 1)) := by
      refine ⟨hΩ_eq ▸ supportPt_mem_frontier hhΩ (ψ (j + 1)), ℓ j * F (direction (φ j)),
        mul_pos (hℓ j) hFv_pos, ?_, ?_⟩
      · have h1 := hchord j
        simp only [v, normalized, smul_smul]
        rw [mul_assoc, mul_inv_cancel₀ hFv_pos.ne', mul_one]
        exact eq_add_of_sub_eq' h1
      · intro r ⟨hr0, hr1⟩
        let t := r / (ℓ j * F (direction (φ j)))
        have ht0 : 0 < t := div_pos hr0 (mul_pos (hℓ j) hFv_pos)
        have ht1 : t < 1 := (div_lt_one (mul_pos (hℓ j) hFv_pos)).mpr hr1
        have hpt : X j + r • v j = (1 - t) • X j + t • X (j + 1) := by
          have h1 : X (j + 1) - X j = (ℓ j * F (direction (φ j))) • v j := by
            rw [hchord j]; simp only [v, normalized, smul_smul, mul_assoc, mul_inv_cancel₀ hFv_pos.ne', mul_one]
          have hrt : r = t * (ℓ j * F (direction (φ j))) := (div_mul_cancel₀ r (mul_pos (hℓ j) hFv_pos).ne').symm
          rw [hrt, ← smul_smul, ← h1]
          ext i; simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]; ring
        rw [hpt, hΩ_eq]
        apply chord_mem_body_of_inward hμ (supportPt_dual_eq hhΩ (ψ j)) (supportPt_dual_eq hhΩ (ψ (j + 1)))
        · rw [← hfd_eq j, hdir_sign j c0 hc0 hn0, hchord j, inner_smul_right]
          exact mul_neg_of_pos_of_neg (inv_pos.mpr hc0) (mul_neg_of_pos_of_neg (hℓ j) (hin j))
        · exact ⟨ht0, ht1⟩
    have hrefl : Reflects F Ω (X (j + 1)) (v j) (v (j + 1)) := by
      refine ⟨fun z => μ (z - 0) - 1, hdef_X (j + 1), ?_, ?_, ?_⟩
      · rw [hdir_sign (j + 1) c1 hc1 hn1 (v j)]
        simp only [v, normalized, inner_smul_right]
        exact mul_pos (inv_pos.mpr hc1) (mul_pos (inv_pos.mpr hFv_pos) (hout j))
      · rw [hdir_sign (j + 1) c1 hc1 hn1 (v (j + 1))]
        simp only [v, normalized, inner_smul_right]
        exact mul_neg_of_pos_of_neg (inv_pos.mpr hc1) (mul_neg_of_pos_of_neg (inv_pos.mpr hFv1_pos) (hin (j + 1)))
      · intro T hT
        rw [hdir_sign (j + 1) c1 hc1 hn1 T] at hT
        have hT0 : inner ℝ (direction (ψ (j + 1))) T = 0 := (mul_eq_zero.mp hT).resolve_left (inv_ne_zero hc1.ne')
        have hjp := hjump (j + 1)
        rw [add_sub_cancel_right] at hjp
        have hdiff : inner ℝ (p j - p (j + 1)) T = 0 := by
          rw [hjp, real_inner_smul_left, hT0, mul_zero]
        rw [inner_sub_left, sub_eq_zero] at hdiff
        rw [← mom_apply, ← mom_apply, hmom_v j, hmom_v (j + 1)]
        exact hdiff
    exact ⟨hout_s, hflight, hv_unit (j + 1), hrefl⟩
  -- Build the 3-cycle `Polygon`!
  let Sseq : ℕ → State 2 := fun n => (X (Fin.ofNat 3 n), v (Fin.ofNat 3 n))
  have hS0 : Sseq 0 = (X 0, v 0) := rfl
  have hS1 : Sseq 1 = (X 1, v 1) := rfl
  have hS2 : Sseq 2 = (X 2, v 2) := rfl
  have hS3 : Sseq 3 = (X 0, v 0) := rfl
  have hpoly : Polygon F Ω 3 Sseq := by
    refine ⟨by decide, rfl, ?_, ?_⟩
    · intro i hi hi'
      interval_cases i
      · intro heq
        rw [hS1, hS0] at heq
        have hX01 : X 1 = X 0 := heq
        have h0 := hchord 0; rw [show (0 : Fin 3) + 1 = 1 by decide] at h0
        change X 1 - X 0 = _ at h0; rw [hX01, sub_self] at h0
        exact smul_ne_zero (hℓ 0).ne' (direction_ne (φ 0)) h0.symm
      · intro heq
        rw [hS2, hS0] at heq
        have hX20 : X 2 = X 0 := heq
        have h0 := hchord 2; rw [show (2 : Fin 3) + 1 = 0 by decide] at h0
        change X 0 - X 2 = _ at h0; rw [hX20, sub_self] at h0
        exact smul_ne_zero (hℓ 2).ne' (direction_ne (φ 2)) h0.symm
    · intro i hi
      interval_cases i
      · rw [hS0, hS1]; exact hstep_j 0
      · rw [hS1, hS2]; exact hstep_j 1
      · rw [hS2, hS3]; exact hstep_j 2
  have htri : (X 0, v 0) ∈ triangles F Ω := hpoly.regular hF hΩ.1.2.2.1
  have hiter (j : Fin 3) : (billiard F Ω)^[j.val] (X 0, v 0) = (X j, v j) := by
    have h := hpoly.iterate hF hΩ.1.2.2.1 j.val
    simpa [Sseq, Fin.ofNat_eq_cast, Fin.cast_val_eq_self] using h
  have hcontact (j : Fin 3) : atContact F Ω (X 0, v 0) (j, false) = X j ∧
      atContact F Ω (X 0, v 0) (j, true) = p j := by
    simp only [atContact, hiter j, Bool.false_eq_true, ↓reduceIte, hmom_v j, and_self]
  -- Extract `GraphAt` for all 6 arcs using `graphAt_of_support`!
  have hg_f (j : Fin 3) := graphAt_of_support hhΩ (hc_f j)
  have hg_t (j : Fin 3) := graphAt_of_support hhF (hc_t j)
  choose ff hff_g hff_j using hg_f
  choose ft hft_g hft_j using hg_t
  let f : Arcs := fun i => if i.2 then ft i.1 else ff i.1
  refine ⟨htri, hcontact, f, ?_, fun j k => ⟨hff_j j k, hft_j j k⟩⟩
  rintro ⟨j, m⟩; cases m with
  | false =>
    change GraphAt (frontier Ω) (atContact F Ω (X 0, v 0) (j, false)) (b (j, false)) (ff j)
    rw [(hcontact j).1, hΩ_eq]; exact hff_g j
  | true =>
    change GraphAt (frontier (dualBody F)) (atContact F Ω (X 0, v 0) (j, true)) (b (j, true)) (ft j)
    rw [(hcontact j).2, hdualF_fr]; exact hft_g j

end MinkowskiBilliard.V4
