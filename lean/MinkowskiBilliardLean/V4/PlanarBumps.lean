module

public import MinkowskiBilliardLean.V4.OrderCriteria
public import MinkowskiBilliardLean.V4.Corollary2Aux
public import MinkowskiBilliardLean.V3.AngularJets
public import Mathlib.Analysis.Calculus.BumpFunction.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! Reusable 2D support-function engine for `SharpOrder4` and `Proposition1`:
1. Angular curvature criterion `strongGauge_of_angular_pos` (`h > 0 ∧ h + h'' > 0 → StrongGauge h`)
   and its converse `angular_curv_pos`.
2. Explicit even hexagonal `StrongGauge` `hexGauge θ₀` with exact radius of curvature `4`
   (`h = 1, h' = 0, h'' = 3`) at the 3 equilateral angles `θ₀ + π/2 + 2πj/3`.
3. `δ`-rescaled localized even angular monomial bumps `bumpEven a m δ` with exact scaling
   `O(δ^{m - k})` in `C^k` and `O(δ^{m - k - α})` in `C^{k, α}`, plus `realize_even_jets`. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function Real
open scoped ContDiff
namespace MinkowskiBilliard.V4

open V3 V3.Planar

/-! ### Part 0: Small 1D calculus & planar rotation helpers -/

theorem rot90_apply (v : P) : rot90 v = !₂[-v 1, v 0] := rfl

theorem dirDeriv_eq_rot90 (t : ℝ) : dirDeriv t = rot90 (direction t) := by
  ext i; fin_cases i <;> simp [dirDeriv, rot90_apply, direction]

theorem hasDerivAt_direction_rot90 (t : ℝ) : HasDerivAt direction (rot90 (direction t)) t := by
  rw [← dirDeriv_eq_rot90]; exact hasDerivAt_direction t

theorem deriv_direction (t : ℝ) : deriv direction t = rot90 (direction t) :=
  (hasDerivAt_direction_rot90 t).deriv

theorem hasDerivAt_rot90_direction (t : ℝ) : HasDerivAt (fun s => rot90 (direction s)) (-direction t) t := by
  have h := rot90.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_direction_rot90 t)
  have hrr : rot90 (rot90 (direction t)) = -direction t := by
    ext i; fin_cases i <;> simp [rot90_apply, direction]
  simpa [Function.comp_def, hrr] using h

theorem direction_decomp (t : ℝ) (v : P) :
    v = inner ℝ (direction t) v • direction t + inner ℝ (rot90 (direction t)) v • rot90 (direction t) := by
  ext i; fin_cases i <;> simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two,
    direction, rot90_apply]
  · linear_combination -v 0 * Real.sin_sq_add_cos_sq t
  · linear_combination -v 1 * Real.sin_sq_add_cos_sq t

theorem exists_direction_of_norm_one {x : P} (hx : ‖x‖ = 1) : ∃ t : ℝ, direction t = x := by
  have hsq : x 0 ^ 2 + x 1 ^ 2 = 1 := by
    have h1 := congrArg (· ^ 2) hx
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two] at h1
    simpa [Real.norm_eq_abs, sq_abs] using h1
  refine ⟨Complex.arg ⟨x 0, x 1⟩, ?_⟩
  have hz : (⟨x 0, x 1⟩ : ℂ) ≠ 0 := by
    intro h0
    have hre : x 0 = 0 := congrArg Complex.re h0
    have him : x 1 = 0 := congrArg Complex.im h0
    rw [hre, him] at hsq; norm_num at hsq
  have hnorm : ‖(⟨x 0, x 1⟩ : ℂ)‖ = 1 := by
    rw [Complex.norm_def, Complex.normSq_apply]
    simpa [sq] using congrArg Real.sqrt hsq
  ext i; fin_cases i
  · simpa [direction, hnorm] using Complex.cos_arg hz
  · simpa [direction, hnorm] using Complex.sin_arg (⟨x 0, x 1⟩ : ℂ)

private theorem contDiff_iteratedDeriv_infty {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
    ∀ k : ℕ, ContDiff ℝ ∞ (iteratedDeriv k f)
  | 0 => by simpa [iteratedDeriv_zero] using hf
  | k + 1 => by
    rw [iteratedDeriv_succ]
    exact contDiff_iff_contDiffAt.mpr fun x =>
      contDiffAt_deriv ((contDiff_iteratedDeriv_infty hf k).contDiffAt)

private theorem iteratedDeriv_const_zero_fun (k : ℕ) (x : ℝ) :
    iteratedDeriv k (fun _ : ℝ => (0 : ℝ)) x = 0 := by
  change iteratedDeriv k (0 : ℝ → ℝ) x = 0
  rw [iteratedDeriv_const_zero]

private theorem iteratedDeriv_comp_affine :
    ∀ (k : ℕ) (f : ℝ → ℝ) (c d x : ℝ),
      iteratedDeriv k (fun u => f (c * u + d)) x = c ^ k * iteratedDeriv k f (c * x + d)
  | 0, f, c, d, x => by simp
  | k + 1, f, c, d, x => by
    rw [iteratedDeriv_succ', iteratedDeriv_succ']
    have hderiv : deriv (fun u => f (c * u + d)) = fun u => c * deriv f (c * u + d) := by
      funext u
      let g : ℝ → ℝ := fun z => f (z + d)
      change deriv (fun y => g (c * y)) u = c * deriv f (c * u + d)
      rw [deriv_comp_mul_left, deriv_comp_add_const, smul_eq_mul]
    rw [hderiv, iteratedDeriv_const_mul_field, iteratedDeriv_comp_affine k (deriv f) c d x]
    ring

private theorem abs_le_abs_arcsin {y : ℝ} (hy : |y| ≤ 1) : |y| ≤ |Real.arcsin y| := by
  let θ := Real.arcsin y
  have hθ_mem : θ ∈ Icc (-(π / 2)) (π / 2) := ⟨Real.neg_pi_div_two_le_arcsin y, Real.arcsin_le_pi_div_two y⟩
  have hsin : Real.sin θ = y := Real.sin_arcsin (abs_le.mp hy).1 (abs_le.mp hy).2
  change |y| ≤ |θ|
  rw [← hsin]
  by_cases h0 : 0 ≤ θ
  · rw [abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi h0 (by linarith [hθ_mem.2, Real.pi_pos])),
      abs_of_nonneg h0]
    exact Real.sin_le h0
  · push Not at h0
    have hpos : 0 ≤ -θ := by linarith
    have h1 : Real.sin (-θ) ≤ -θ := Real.sin_le hpos
    rw [Real.sin_neg] at h1
    have hsn : Real.sin θ ≤ 0 := by
      have := Real.sin_nonneg_of_nonneg_of_le_pi hpos (by linarith [hθ_mem.1, Real.pi_pos])
      rw [Real.sin_neg] at this; linarith
    rw [abs_of_nonpos hsn, abs_of_neg h0]; linarith

private theorem periodic_shift_mem {T : ℝ} (hT : 0 < T) (f : ℝ → ℝ) (hf : ∀ u, f (u + T) = f u) (t : ℝ) :
    ∃ u ∈ Icc (0 : ℝ) T, f t = f u := by
  have hz : ∀ m : ℤ, ∀ u : ℝ, f (u + (m : ℝ) * T) = f u := by
    intro m
    induction m using Int.induction_on with
    | zero => intro u; simp
    | succ m ih =>
      intro u; push_cast at ih ⊢
      rw [show u + ((m : ℝ) + 1) * T = (u + (m : ℝ) * T) + T by ring, hf, ih]
    | pred m ih =>
      intro u; push_cast at ih ⊢
      have h := hf (u + (-(m : ℝ) - 1) * T)
      rw [show u + (-(m : ℝ) - 1) * T + T = u + (-(m : ℝ)) * T by ring] at h
      rw [← h]; exact ih u
  let n : ℤ := ⌊t / T⌋
  refine ⟨t - (n : ℝ) * T, ?_, ?_⟩
  · have h1 := Int.floor_le (t / T)
    have h2 := Int.lt_floor_add_one (t / T)
    exact ⟨by nlinarith [(le_div_iff₀ hT).mp h1], by nlinarith [(div_lt_iff₀ hT).mp h2]⟩
  · have h := hz n (t - (n : ℝ) * T)
    rwa [show t - (n : ℝ) * T + (n : ℝ) * T = t by ring] at h

/-! ### Part 1: 2D angular curvature characterization of `StrongGauge` -/

/-- Exact 2D polar formula for the Hessian of `E(x) = h(x)^2 / 2` along `v = a • u + b • w`. -/
theorem energy_hessianDiag_polar {h : P → ℝ} (hh : PosHom h)
    (hsm : ∀ x : P, x ≠ 0 → ContDiffAt ℝ ∞ h x) (t a b : ℝ) :
    hessianDiag (fun y => h y ^ 2 / 2) (direction t)
      (a • direction t + b • rot90 (direction t)) =
    (a * h (direction t) + b * deriv (h ∘ direction) t) ^ 2 +
      b ^ 2 * h (direction t) * (h (direction t) + iteratedDeriv 2 (h ∘ direction) t) := by
  let u := direction t
  let w := rot90 u
  let v := a • u + b • w
  let E : P → ℝ := fun y => h y ^ 2 / 2
  have hu_ne : u ≠ 0 := direction_ne t
  have hE_sm : ContDiffAt ℝ ∞ E u := ((hsm u hu_ne).pow 2).div_const 2
  have h_hd : hessianDiag E u v = iteratedDeriv 2 (fun s : ℝ => E (u + s • v)) 0 := by
    rw [iteratedDeriv_line_eq 2 v hE_sm]
    unfold hessianDiag
    have hfd_eq : iteratedFDeriv ℝ 2 E u (fun _ => v) = fderiv ℝ (fderiv ℝ E) u v v := by
      simp [iteratedFDeriv_two_apply]
    exact hfd_eq.symm
  let q : ℝ → ℝ := fun s => (1 + s * a) ^ 2 + (s * b) ^ 2
  let r : ℝ → ℝ := fun s => Real.sqrt (q s)
  let θ : ℝ → ℝ := fun s => t + Real.arctan (s * b / (1 + s * a))
  have hr_pos : ∀ᶠ s in 𝓝 (0 : ℝ), 0 < 1 + s * a :=
    (continuousAt_const.add (continuousAt_id.mul continuousAt_const)).eventually
      (lt_mem_nhds (by norm_num : (0 : ℝ) < 1 + 0 * a))
  have hpolar : (fun s : ℝ => E (u + s • v)) =ᶠ[𝓝 (0 : ℝ)]
      fun s => q s * (h (direction (θ s))) ^ 2 / 2 := by
    filter_upwards [hr_pos] with s hs
    have hden_pos : 0 < q s := by dsimp only [q]; positivity
    have hr_p : 0 < r s := Real.sqrt_pos.mpr hden_pos
    have hsq : 1 + (s * b / (1 + s * a)) ^ 2 = q s / (1 + s * a) ^ 2 := by
      dsimp only [q]; field_simp [hs.ne']
    have hcos_at : Real.cos (Real.arctan (s * b / (1 + s * a))) = (1 + s * a) / r s := by
      rw [Real.cos_arctan, hsq, Real.sqrt_div hden_pos.le, Real.sqrt_sq hs.le]
      dsimp only [r]; field_simp [hs.ne', hr_p.ne']
    have hsin_at : Real.sin (Real.arctan (s * b / (1 + s * a))) = (s * b) / r s := by
      rw [Real.sin_arctan, hsq, Real.sqrt_div hden_pos.le, Real.sqrt_sq hs.le]
      dsimp only [r]; field_simp [hs.ne', hr_p.ne']
    have hvec : u + s • v = r s • direction (θ s) := by
      ext i; fin_cases i
      · simp [u, w, v, θ, direction, rot90_apply, Real.cos_add, hcos_at, hsin_at]
        field_simp [hr_p.ne']; ring
      · simp [u, w, v, θ, direction, rot90_apply, Real.sin_add, hcos_at, hsin_at]
        field_simp [hr_p.ne']; ring
    simp only [E, hvec, hh (r s) hr_p.le, mul_pow, r, Real.sq_sqrt hden_pos.le]
  rw [h_hd, hpolar.iteratedDeriv_eq 2]
  let H : ℝ → ℝ := h ∘ direction
  have hH_sm : ContDiffAt ℝ ∞ H t := (hsm u hu_ne).comp t direction_smooth.contDiffAt
  have hH1 : HasDerivAt H (deriv H t) t := (hH_sm.differentiableAt (by simp)).hasDerivAt
  have hH2 : HasDerivAt (deriv H) (iteratedDeriv 2 H t) t := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    exact ((contDiffAt_deriv hH_sm).differentiableAt (by simp)).hasDerivAt
  have hq0 : q 0 = 1 := by simp [q]
  have hq1 (s : ℝ) : HasDerivAt q (2 * (1 + s * a) * a + 2 * (s * b) * b) s := by
    have h1a : HasDerivAt (fun x : ℝ => 1 + x * a) a s := by
      simpa using (hasDerivAt_const s (1 : ℝ)).fun_add ((hasDerivAt_id' s).mul_const a)
    have h1 := h1a.pow 2
    have h2 := ((hasDerivAt_id' s).mul_const b).pow 2
    convert h1.fun_add h2 using 1; ring
  have hθ0 : θ 0 = t := by simp [θ]
  have hθ1_ev : ∀ᶠ s in 𝓝 (0 : ℝ), HasDerivAt θ (b / q s) s := by
    filter_upwards [hr_pos] with s hs
    have hdiv : HasDerivAt (fun x : ℝ => x * b / (1 + x * a))
        ((b * (1 + s * a) - s * b * a) / (1 + s * a) ^ 2) s := by
      have hn : HasDerivAt (fun x : ℝ => x * b) b s := by simpa using (hasDerivAt_id' s).mul_const b
      have hd : HasDerivAt (fun x : ℝ => 1 + x * a) a s := by
        simpa using (hasDerivAt_const s (1 : ℝ)).fun_add ((hasDerivAt_id' s).mul_const a)
      exact hn.div hd hs.ne'
    have hat : HasDerivAt (fun x => Real.arctan (x * b / (1 + x * a)))
        (1 / (1 + (s * b / (1 + s * a)) ^ 2) * ((b * (1 + s * a) - s * b * a) / (1 + s * a) ^ 2)) s :=
      by simpa [Function.comp_def] using (Real.hasDerivAt_arctan (s * b / (1 + s * a))).comp s hdiv
    have hadd := (hasDerivAt_const s t).fun_add hat
    have hden_pos : 0 < q s := by dsimp only [q]; positivity
    convert hadd using 1
    field_simp [hs.ne', hden_pos.ne']; ring
  have hθ_sm : ContDiffAt ℝ 2 θ 0 := by
    have hdiv : ContDiffAt ℝ 2 (fun s : ℝ => s * b / (1 + s * a)) 0 :=
      (contDiffAt_id.mul contDiffAt_const).div (contDiffAt_const.add (contDiffAt_id.mul contDiffAt_const)) (by norm_num)
    exact contDiffAt_const.add ((Real.contDiff_arctan.contDiffAt (n := (2 : ℕ∞ω))).comp 0 hdiv)
  have hH_ev : ∀ᶠ s in 𝓝 (0 : ℝ), ContDiffAt ℝ 2 H (θ s) := by
    have ht : Tendsto θ (𝓝 (0 : ℝ)) (𝓝 t) := by
      have := hθ_sm.continuousAt.tendsto; rwa [hθ0] at this
    exact ht.eventually ((hH_sm.of_le (by simp : (2 : ℕ∞ω) ≤ ∞)).eventually (by simp))
  have hf1_simp : (fun s : ℝ => deriv (fun x => q x * H (θ x) ^ 2 / 2) s) =ᶠ[𝓝 (0 : ℝ)]
      fun s => ((1 + s * a) * a + s * b ^ 2) * H (θ s) ^ 2 + b * H (θ s) * deriv H (θ s) := by
    filter_upwards [hθ1_ev, hH_ev, hr_pos] with s hθs hHs _
    have hcomp : HasDerivAt (fun x => H (θ x)) (deriv H (θ s) * (b / q s)) s :=
      ((hHs.differentiableAt (by simp)).hasDerivAt).comp s hθs
    have hsq : HasDerivAt (fun x => H (θ x) ^ 2) (2 * H (θ s) * (deriv H (θ s) * (b / q s))) s := by
      convert hcomp.pow 2 using 1; ring
    have hd := (((hq1 s).fun_mul hsq).div_const 2).deriv
    have hq_ne : q s ≠ 0 := (show 0 < q s by dsimp only [q]; positivity).ne'
    rw [hd]; field_simp [hq_ne]
  change iteratedDeriv 2 (fun s => q s * H (θ s) ^ 2 / 2) 0 = _
  rw [iteratedDeriv_succ, iteratedDeriv_one, hf1_simp.deriv_eq]
  have hθ0_d : HasDerivAt θ b 0 := by simpa [hq0] using hθ1_ev.self_of_nhds
  have hHθ : HasDerivAt (fun s => H (θ s)) (deriv H t * b) 0 := by
    have h1 : HasDerivAt H (deriv H t) (θ 0) := by rwa [hθ0]
    exact h1.comp 0 hθ0_d
  have hdHθ : HasDerivAt (fun s => deriv H (θ s)) (iteratedDeriv 2 H t * b) 0 := by
    have h1 : HasDerivAt (deriv H) (iteratedDeriv 2 H t) (θ 0) := by rwa [hθ0]
    exact h1.comp 0 hθ0_d
  have hlin : HasDerivAt (fun s : ℝ => (1 + s * a) * a + s * b ^ 2) (a ^ 2 + b ^ 2) 0 := by
    have h1 := (((hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_add ((hasDerivAt_id' (0 : ℝ)).mul_const a)).mul_const a)
    have h2 := (hasDerivAt_id' (0 : ℝ)).mul_const (b ^ 2)
    convert h1.fun_add h2 using 1; ring
  have hHθ_sq : HasDerivAt (fun s => H (θ s) ^ 2) (2 * H (θ 0) ^ (2 - 1) * (deriv H t * b)) 0 :=
    hHθ.fun_pow 2
  have htot := (hlin.fun_mul hHθ_sq).fun_add (((hasDerivAt_const (0 : ℝ) b).fun_mul hHθ).fun_mul hdHθ)
  rw [htot.deriv, hθ0]
  simp only [H, Function.comp_apply, zero_mul, add_zero, one_mul]
  ring

/-- **2D angular curvature criterion**: a positively homogeneous function `h : P → ℝ` smooth on
`P \ {0}` is a `StrongGauge` whenever `h(direction t) > 0` and `h(direction t) + (h ∘ direction)''(t) > 0`
for all `t ∈ ℝ`. -/
theorem strongGauge_of_angular_pos {h : P → ℝ} (hh : PosHom h)
    (hsm : ∀ x : P, x ≠ 0 → ContDiffAt ℝ ∞ h x)
    (hpos : ∀ t : ℝ, 0 < h (direction t))
    (hcurv : ∀ t : ℝ, 0 < h (direction t) + iteratedDeriv 2 (h ∘ direction) t) :
    StrongGauge h := by
  apply strong_of_sphere hh hsm
  intro x hx
  obtain ⟨t, rfl⟩ := exists_direction_of_norm_one (by simpa [Metric.mem_sphere] using hx)
  refine ⟨hpos t, fun v hv => ?_⟩
  have hv_ne : v ≠ 0 := fun h0 => by simp [h0] at hv
  let a := inner ℝ (direction t) v
  let b := inner ℝ (rot90 (direction t)) v
  have hv_eq : v = a • direction t + b • rot90 (direction t) := direction_decomp t v
  rw [hv_eq]
  change 0 < hessianDiag (fun y => h y ^ 2 / 2) (direction t) (a • direction t + b • rot90 (direction t))
  rw [energy_hessianDiag_polar hh hsm t a b]
  by_cases hb : b = 0
  · have ha : a ≠ 0 := by
      intro ha0; apply hv_ne; rw [hv_eq, ha0, hb, zero_smul, zero_smul, add_zero]
    rw [hb]; simp only [zero_mul, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    exact sq_pos_of_ne_zero (mul_ne_zero ha (hpos t).ne')
  · exact add_pos_of_nonneg_of_pos (sq_nonneg _)
      (mul_pos (mul_pos (sq_pos_of_ne_zero hb) (hpos t)) (hcurv t))

/-- Converse: any planar `StrongGauge h` has strictly positive radius of curvature `h + h'' > 0`. -/
theorem angular_curv_pos {h : P → ℝ} (hh : StrongGauge h) (t : ℝ) :
    0 < h (direction t) + iteratedDeriv 2 (h ∘ direction) t := by
  let a := -deriv (h ∘ direction) t / h (direction t)
  have hpos : 0 < h (direction t) := hh.pos _ (direction_ne t)
  have hv_ne : a • direction t + (1 : ℝ) • rot90 (direction t) ≠ 0 := by
    intro h0
    have := congrArg (inner ℝ (rot90 (direction t))) h0
    rw [inner_zero_right, inner_add_right, real_inner_smul_right, real_inner_smul_right,
      inner_rot90_self, mul_zero, zero_add, one_mul, real_inner_self_eq_norm_sq,
      norm_rot90, direction_norm] at this
    norm_num at this
  have hhd : 0 < hessianDiag (fun y => h y ^ 2 / 2) (direction t)
      (a • direction t + (1 : ℝ) • rot90 (direction t)) :=
    hh.curved _ (direction_ne t) _ hv_ne
  rw [energy_hessianDiag_polar hh.hom hh.smooth t a 1] at hhd
  have hlin : a * h (direction t) + 1 * deriv (h ∘ direction) t = 0 := by
    dsimp only [a]; field_simp [hpos.ne']; ring
  rw [hlin] at hhd
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add, one_pow, one_mul] at hhd
  exact pos_of_mul_pos_right hhd hpos.le

/-! ### Part 2: Explicit even hexagonal `StrongGauge` with exact radius of curvature `4` -/

/-- Hexagonal `L^{16}` support gauge rotated by `θ₀`: exact radius of curvature `5` at
`θ₀ + π/2 + 2πj/3`. -/
def hexL16 (θ₀ : ℝ) (x : P) : ℝ :=
  (2 / Real.sqrt 3) * (2 : ℝ) ^ (-(1 / 16 : ℝ)) *
    (∑ k : Fin 3, (inner ℝ (direction (θ₀ + k.val * (π / 3))) x) ^ 16) ^ (1 / 16 : ℝ)

/-- Convex combination `(1/4) ‖x‖ + (3/4) hexL16 θ₀ x`: even `StrongGauge` with exact
value `1`, slope `0`, and curvature radius `4` (`h'' = 3`) at `θ₀ + π/2 + 2πj/3`. -/
def hexGauge (θ₀ : ℝ) (x : P) : ℝ :=
  (1 / 4 : ℝ) * ‖x‖ + (3 / 4 : ℝ) * hexL16 θ₀ x

private theorem hexSum_pos (θ₀ : ℝ) {x : P} (hx : x ≠ 0) :
    0 < ∑ k : Fin 3, (inner ℝ (direction (θ₀ + k.val * (π / 3))) x) ^ 16 := by
  have hnn : ∀ k : Fin 3, 0 ≤ (inner ℝ (direction (θ₀ + k.val * (π / 3))) x) ^ 16 := fun k => by positivity
  by_contra hle; push Not at hle
  have h0 : ∀ k : Fin 3, inner ℝ (direction (θ₀ + k.val * (π / 3))) x = 0 := by
    intro k
    have hle0 : (inner ℝ (direction (θ₀ + k.val * (π / 3))) x) ^ 16 ≤ 0 :=
      (Finset.single_le_sum (fun j _ => hnn j) (Finset.mem_univ k)).trans hle
    have heq0 : (inner ℝ (direction (θ₀ + k.val * (π / 3))) x) ^ 16 = 0 := le_antisymm hle0 (hnn k)
    exact eq_zero_of_pow_eq_zero heq0
  have h00 := h0 0; have h01 := h0 1
  simp only [Fin.val_zero, Nat.cast_zero, zero_mul, add_zero, Fin.val_one, Nat.cast_one, one_mul] at h00 h01
  have hdir1 : direction (θ₀ + π / 3) = (1 / 2 : ℝ) • direction θ₀ + (Real.sqrt 3 / 2) • rot90 (direction θ₀) := by
    ext i; fin_cases i
    · simp [direction, rot90_apply, Real.cos_add, Real.cos_pi_div_three, Real.sin_pi_div_three]; ring
    · simp [direction, rot90_apply, Real.sin_add, Real.cos_pi_div_three, Real.sin_pi_div_three]; ring
  rw [hdir1, inner_add_left, real_inner_smul_left, real_inner_smul_left, h00, mul_zero, zero_add] at h01
  have hrot0 : inner ℝ (rot90 (direction θ₀)) x = 0 :=
    (mul_eq_zero.mp h01).resolve_left (by positivity)
  have hx0 := direction_decomp θ₀ x
  rw [h00, hrot0, zero_smul, zero_smul, add_zero] at hx0
  exact hx hx0

theorem hexL16_hom (θ₀ : ℝ) : Homogeneous (hexL16 θ₀) := by
  intro a x
  simp only [hexL16, inner_smul_right, mul_pow, ← Finset.mul_sum, Real.norm_eq_abs]
  have h16 : a ^ 16 = |a| ^ 16 := by
    calc a ^ 16 = (a ^ 2) ^ 8 := by ring
      _ = (|a| ^ 2) ^ 8 := by rw [sq_abs]
      _ = |a| ^ 16 := by ring
  have hnn : 0 ≤ ∑ k : Fin 3, (inner ℝ (direction (θ₀ + k.val * (π / 3))) x) ^ 16 :=
    Finset.sum_nonneg fun _ _ => by positivity
  rw [h16, Real.mul_rpow (by positivity) hnn, ← Real.rpow_natCast |a| 16,
    ← Real.rpow_mul (abs_nonneg a)]
  norm_num; ring

theorem hexGauge_hom (θ₀ : ℝ) : Homogeneous (hexGauge θ₀) := by
  intro a x
  simp only [hexGauge, norm_smul, hexL16_hom θ₀ a x]
  ring

theorem hexL16_smooth (θ₀ : ℝ) {x : P} (hx : x ≠ 0) : ContDiffAt ℝ ∞ (hexL16 θ₀) x := by
  have hS : ContDiffAt ℝ ∞ (fun y : P => ∑ k : Fin 3, (inner ℝ (direction (θ₀ + k.val * (π / 3))) y) ^ 16) x :=
    ContDiffAt.sum fun k _ => ((innerSL ℝ (direction (θ₀ + k.val * (π / 3)))).contDiff.contDiffAt).pow 16
  have hrp : ContDiffAt ℝ ∞ (fun y : P => (∑ k : Fin 3, (inner ℝ (direction (θ₀ + k.val * (π / 3))) y) ^ 16) ^ (1 / 16 : ℝ)) x :=
    ContDiffAt.comp (g := fun u : ℝ => u ^ (1 / 16 : ℝ)) x
      (Real.contDiffAt_rpow_const_of_ne (p := (1 / 16 : ℝ)) (hexSum_pos θ₀ hx).ne') hS
  exact contDiffAt_const.mul hrp

theorem hexGauge_smooth (θ₀ : ℝ) {x : P} (hx : x ≠ 0) : ContDiffAt ℝ ∞ (hexGauge θ₀) x :=
  (contDiffAt_const.mul (contDiffAt_norm ℝ hx)).add (contDiffAt_const.mul (hexL16_smooth θ₀ hx))

private theorem hexL16_curv_nonneg (θ₀ t : ℝ) :
    0 ≤ hexL16 θ₀ (direction t) + iteratedDeriv 2 (hexL16 θ₀ ∘ direction) t := by
  let c : Fin 3 → ℝ → ℝ := fun k u => Real.cos (u - (θ₀ + k.val * (π / 3)))
  let s : Fin 3 → ℝ → ℝ := fun k u => Real.sin (u - (θ₀ + k.val * (π / 3)))
  let S : ℝ → ℝ := fun u => ∑ k : Fin 3, c k u ^ 16
  let C : ℝ := (2 / Real.sqrt 3) * (2 : ℝ) ^ (-(1 / 16 : ℝ))
  have hC_pos : 0 < C := by positivity
  have h_eq : hexL16 θ₀ ∘ direction = fun u => C * S u ^ (1 / 16 : ℝ) := by
    funext u
    have hc (k : Fin 3) : inner ℝ (direction (θ₀ + k.val * (π / 3))) (direction u) = c k u := by
      simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, direction, c, Real.cos_sub]
    simp only [Function.comp_apply, hexL16, C, S, hc]
  have hS_pos (u : ℝ) : 0 < S u := by
    have h1 := hexSum_pos θ₀ (direction_ne u)
    convert h1 using 1
    refine Finset.sum_congr rfl fun k _ => ?_
    congr 1
    simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, direction, c, Real.cos_sub]
  have hc_d (k : Fin 3) (u : ℝ) : HasDerivAt (c k) (-s k u) u := by
    have h := (Real.hasDerivAt_cos (u - (θ₀ + k.val * (π / 3)))).comp u ((hasDerivAt_id' u).sub_const _)
    simpa [c, s, Function.comp_def] using h
  have hs_d (k : Fin 3) (u : ℝ) : HasDerivAt (s k) (c k u) u := by
    have h := (Real.hasDerivAt_sin (u - (θ₀ + k.val * (π / 3)))).comp u ((hasDerivAt_id' u).sub_const _)
    simpa [c, s, Function.comp_def] using h
  have hS1 (u : ℝ) : HasDerivAt S (-16 * ∑ k : Fin 3, c k u ^ 15 * s k u) u := by
    have hterm (k : Fin 3) : HasDerivAt (fun x => c k x ^ 16) (-16 * (c k u ^ 15 * s k u)) u := by
      convert (hc_d k u).pow 16 using 1; ring
    simpa [Finset.mul_sum] using HasDerivAt.fun_sum fun k (_ : k ∈ Finset.univ) => hterm k
  have hS2_sum (u : ℝ) : HasDerivAt (fun x => ∑ k : Fin 3, c k x ^ 15 * s k x)
      (-15 * (∑ k : Fin 3, c k u ^ 14 * s k u ^ 2) + S u) u := by
    have hterm (k : Fin 3) : HasDerivAt (fun x => c k x ^ 15 * s k x)
        (-15 * c k u ^ 14 * s k u ^ 2 + c k u ^ 16) u := by
      convert ((hc_d k u).fun_pow 15).fun_mul (hs_d k u) using 1; ring
    have hsum := HasDerivAt.fun_sum fun k (_ : k ∈ Finset.univ) => hterm k
    convert hsum using 1
    simp only [S, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1; refine Finset.sum_congr rfl fun k _ => by ring
  have hf1 (u : ℝ) : HasDerivAt (fun x => C * S x ^ (1 / 16 : ℝ))
      (-C * S u ^ (-(15 / 16 : ℝ)) * ∑ k : Fin 3, c k u ^ 15 * s k u) u := by
    have hr := (Real.hasDerivAt_rpow_const (p := (1 / 16 : ℝ)) (Or.inl (hS_pos u).ne')).comp u (hS1 u)
    simpa [Function.comp_def] using (hr.const_mul C).congr_deriv (by rw [show (1 / 16 : ℝ) - 1 = -(15 / 16) by norm_num]; ring)
  have hf1_eq : deriv (fun x => C * S x ^ (1 / 16 : ℝ)) =
      fun u => -C * S u ^ (-(15 / 16 : ℝ)) * ∑ k : Fin 3, c k u ^ 15 * s k u :=
    funext fun u => (hf1 u).deriv
  have hf2 : HasDerivAt (deriv (fun x => C * S x ^ (1 / 16 : ℝ)))
      (C * S t ^ (-(31 / 16 : ℝ)) *
        ((15 : ℝ) * (S t * (∑ k : Fin 3, c k t ^ 14 * s k t ^ 2) - (∑ k : Fin 3, c k t ^ 15 * s k t) ^ 2) -
          S t ^ 2)) t := by
    rw [hf1_eq]
    have hpow : HasDerivAt (fun x => S x ^ (-(15 / 16 : ℝ)))
        (-(15 / 16 : ℝ) * S t ^ (-(15 / 16 : ℝ) - 1) * (-16 * ∑ k : Fin 3, c k t ^ 15 * s k t)) t :=
      (Real.hasDerivAt_rpow_const (p := -(15 / 16 : ℝ)) (Or.inl (hS_pos t).ne')).comp t (hS1 t)
    have hprod := (hpow.const_mul (-C)).fun_mul (hS2_sum t)
    have hS_ne : S t ≠ 0 := (hS_pos t).ne'
    have hr1 : S t ^ (-(15 / 16 : ℝ) - 1) = S t ^ (-(31 / 16 : ℝ)) := by norm_num
    have hr2 : S t ^ (-(15 / 16 : ℝ)) = S t ^ (-(31 / 16 : ℝ)) * S t := by
      rw [← Real.rpow_add_one hS_ne]; norm_num
    convert hprod using 1
    rw [hr1, hr2]; ring
  change 0 ≤ (hexL16 θ₀ ∘ direction) t + iteratedDeriv 2 (hexL16 θ₀ ∘ direction) t
  rw [h_eq, iteratedDeriv_succ, iteratedDeriv_one, hf2.deriv]
  have hr3 : S t ^ (1 / 16 : ℝ) = S t ^ (-(31 / 16 : ℝ)) * S t ^ 2 := by
    rw [← Real.rpow_natCast (S t) 2, ← Real.rpow_add (hS_pos t)]; norm_num
  have hcs : 0 ≤ S t * (∑ k : Fin 3, c k t ^ 14 * s k t ^ 2) - (∑ k : Fin 3, c k t ^ 15 * s k t) ^ 2 := by
    have hsum_eq : S t * (∑ k : Fin 3, c k t ^ 14 * s k t ^ 2) - (∑ k : Fin 3, c k t ^ 15 * s k t) ^ 2 =
        (c 0 t ^ 8 * (c 1 t ^ 7 * s 1 t) - c 1 t ^ 8 * (c 0 t ^ 7 * s 0 t)) ^ 2 +
        (c 0 t ^ 8 * (c 2 t ^ 7 * s 2 t) - c 2 t ^ 8 * (c 0 t ^ 7 * s 0 t)) ^ 2 +
        (c 1 t ^ 8 * (c 2 t ^ 7 * s 2 t) - c 2 t ^ 8 * (c 1 t ^ 7 * s 1 t)) ^ 2 := by
      simp only [S, Fin.sum_univ_three]; ring
    rw [hsum_eq]; positivity
  have hcomb : C * S t ^ (1 / 16 : ℝ) +
      C * S t ^ (-(31 / 16 : ℝ)) *
        (15 * (S t * (∑ k : Fin 3, c k t ^ 14 * s k t ^ 2) - (∑ k : Fin 3, c k t ^ 15 * s k t) ^ 2) - S t ^ 2) =
      15 * C * S t ^ (-(31 / 16 : ℝ)) *
        (S t * (∑ k : Fin 3, c k t ^ 14 * s k t ^ 2) - (∑ k : Fin 3, c k t ^ 15 * s k t) ^ 2) := by
    rw [hr3]; ring
  rw [hcomb]
  have hp_rpow : 0 < S t ^ (-(31 / 16 : ℝ)) := Real.rpow_pos_of_pos (hS_pos t) _
  positivity

theorem hexGauge_strong (θ₀ : ℝ) : StrongGauge (hexGauge θ₀) := by
  apply strongGauge_of_angular_pos (hexGauge_hom θ₀).posHom (fun _ hx => hexGauge_smooth θ₀ hx)
  · intro t
    have h1 : 0 ≤ hexL16 θ₀ (direction t) := by unfold hexL16; positivity
    simp only [hexGauge, direction_norm]; linarith
  · intro t
    have hcomp : hexGauge θ₀ ∘ direction = fun u => (1 / 4 : ℝ) + (3 / 4 : ℝ) * (hexL16 θ₀ ∘ direction) u := by
      funext u; simp [hexGauge, direction_norm]
    have h2 : iteratedDeriv 2 (hexGauge θ₀ ∘ direction) t = (3 / 4 : ℝ) * iteratedDeriv 2 (hexL16 θ₀ ∘ direction) t := by
      rw [hcomp, iteratedDeriv_succ, iteratedDeriv_one]
      have hd1 : deriv (fun u => (1 / 4 : ℝ) + (3 / 4 : ℝ) * (hexL16 θ₀ ∘ direction) u) =
          fun u => (3 / 4 : ℝ) * deriv (hexL16 θ₀ ∘ direction) u := by
        funext u
        have hsm : ContDiffAt ℝ ∞ (hexL16 θ₀ ∘ direction) u :=
          (hexL16_smooth θ₀ (direction_ne u)).comp u direction_smooth.contDiffAt
        exact ((hasDerivAt_const u (1 / 4 : ℝ)).fun_add
          ((hsm.differentiableAt (by simp)).hasDerivAt.const_mul (3 / 4 : ℝ))).deriv.trans (by ring)
      rw [hd1]
      have hsm : ContDiffAt ℝ ∞ (hexL16 θ₀ ∘ direction) t :=
        (hexL16_smooth θ₀ (direction_ne t)).comp t direction_smooth.contDiffAt
      rw [deriv_const_mul _ ((contDiffAt_deriv hsm).differentiableAt (by simp)), iteratedDeriv_succ, iteratedDeriv_one]
    rw [h2]
    have h0 : hexGauge θ₀ (direction t) = (1 / 4 : ℝ) + (3 / 4 : ℝ) * hexL16 θ₀ (direction t) := by
      simp [hexGauge, direction_norm]
    rw [h0]
    linarith [hexL16_curv_nonneg θ₀ t]

/-- Exact 0, 1, 2-jets of `hexGauge θ₀ ∘ direction` at all 3 equilateral angles `θ₀ + π/2 + 2πj/3`:
value `1`, 1st deriv `0`, 2nd deriv `3` (so radius of curvature `h + h'' = 4`!). -/
theorem hexGauge_equilateral_jets (θ₀ : ℝ) (j : Fin 3) :
    let t := θ₀ + π / 2 + j.val * (2 * π / 3)
    hexGauge θ₀ (direction t) = 1 ∧
    deriv (hexGauge θ₀ ∘ direction) t = 0 ∧
    iteratedDeriv 2 (hexGauge θ₀ ∘ direction) t = 3 := by
  intro t
  let c : Fin 3 → ℝ → ℝ := fun k u => Real.cos (u - (θ₀ + k.val * (π / 3)))
  let s : Fin 3 → ℝ → ℝ := fun k u => Real.sin (u - (θ₀ + k.val * (π / 3)))
  let S : ℝ → ℝ := fun u => ∑ k : Fin 3, c k u ^ 16
  let C : ℝ := (2 / Real.sqrt 3) * (2 : ℝ) ^ (-(1 / 16 : ℝ))
  have h_eq : hexL16 θ₀ ∘ direction = fun u => C * S u ^ (1 / 16 : ℝ) := by
    funext u
    have hc (k : Fin 3) : inner ℝ (direction (θ₀ + k.val * (π / 3))) (direction u) = c k u := by
      simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, direction, c, Real.cos_sub]
    simp only [Function.comp_apply, hexL16, C, S, hc]
  have hS_val : S t = 2 * (Real.sqrt 3 / 2) ^ 16 := by
    fin_cases j <;> simp only [t, S, c, Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two,
      Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, add_zero]
    · have h1 : θ₀ + π / 2 - θ₀ = π / 2 := by ring
      have h2 : θ₀ + π / 2 - (θ₀ + π / 3) = π / 6 := by ring
      have h3 : θ₀ + π / 2 - (θ₀ + 2 * (π / 3)) = -(π / 6) := by ring
      rw [h1, h2, h3, Real.cos_pi_div_two, Real.cos_neg, Real.cos_pi_div_six]; norm_num; ring
    · have h1 : θ₀ + π / 2 + 2 * π / 3 - θ₀ = π / 6 + π := by ring
      have h2 : θ₀ + π / 2 + 2 * π / 3 - (θ₀ + π / 3) = π - π / 6 := by ring
      have h3 : θ₀ + π / 2 + 2 * π / 3 - (θ₀ + 2 * (π / 3)) = π / 2 := by ring
      rw [h1, h2, h3, Real.cos_add_pi, Real.cos_pi_sub, Real.cos_pi_div_six, Real.cos_pi_div_two]; norm_num; ring
    · have h1 : θ₀ + π / 2 + 2 * (2 * π / 3) - θ₀ = 2 * π - π / 6 := by ring
      have h2 : θ₀ + π / 2 + 2 * (2 * π / 3) - (θ₀ + π / 3) = π / 2 + π := by ring
      have h3 : θ₀ + π / 2 + 2 * (2 * π / 3) - (θ₀ + 2 * (π / 3)) = π / 6 + π := by ring
      rw [h1, h2, h3, Real.cos_two_pi_sub, Real.cos_add_pi, Real.cos_add_pi, Real.cos_pi_div_six, Real.cos_pi_div_two]; norm_num; ring
  have hS1_val : ∑ k : Fin 3, c k t ^ 15 * s k t = 0 := by
    fin_cases j <;> simp only [t, c, s, Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two,
      Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, add_zero]
    · have h1 : θ₀ + π / 2 - θ₀ = π / 2 := by ring
      have h2 : θ₀ + π / 2 - (θ₀ + π / 3) = π / 6 := by ring
      have h3 : θ₀ + π / 2 - (θ₀ + 2 * (π / 3)) = -(π / 6) := by ring
      rw [h1, h2, h3, Real.cos_pi_div_two, Real.cos_neg, Real.sin_neg, Real.cos_pi_div_six, Real.sin_pi_div_six]; ring
    · have h1 : θ₀ + π / 2 + 2 * π / 3 - θ₀ = π / 6 + π := by ring
      have h2 : θ₀ + π / 2 + 2 * π / 3 - (θ₀ + π / 3) = π - π / 6 := by ring
      have h3 : θ₀ + π / 2 + 2 * π / 3 - (θ₀ + 2 * (π / 3)) = π / 2 := by ring
      rw [h1, h2, h3, Real.cos_add_pi, Real.sin_add_pi, Real.cos_pi_sub, Real.sin_pi_sub,
        Real.cos_pi_div_six, Real.sin_pi_div_six, Real.cos_pi_div_two]; ring
    · have h1 : θ₀ + π / 2 + 2 * (2 * π / 3) - θ₀ = 2 * π - π / 6 := by ring
      have h2 : θ₀ + π / 2 + 2 * (2 * π / 3) - (θ₀ + π / 3) = π / 2 + π := by ring
      have h3 : θ₀ + π / 2 + 2 * (2 * π / 3) - (θ₀ + 2 * (π / 3)) = π / 6 + π := by ring
      rw [h1, h2, h3, Real.cos_two_pi_sub, Real.sin_two_pi_sub, Real.cos_add_pi, Real.sin_add_pi,
        Real.cos_add_pi, Real.sin_add_pi, Real.cos_pi_div_six, Real.sin_pi_div_six, Real.cos_pi_div_two]; ring
  have hS2_val : ∑ k : Fin 3, c k t ^ 14 * s k t ^ 2 = (1 / 3 : ℝ) * S t := by
    have hsq3 : (Real.sqrt 3 / 2) ^ 2 = 3 / 4 := by
      rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
    have hrel : (Real.sqrt 3 / 2) ^ 16 = (3 / 4 : ℝ) * (Real.sqrt 3 / 2) ^ 14 := by
      rw [show (16 : ℕ) = 2 + 14 by rfl, pow_add, hsq3]
    rw [hS_val, hrel]
    fin_cases j <;> simp only [t, c, s, Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two,
      Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, add_zero]
    · have h1 : θ₀ + π / 2 - θ₀ = π / 2 := by ring
      have h2 : θ₀ + π / 2 - (θ₀ + π / 3) = π / 6 := by ring
      have h3 : θ₀ + π / 2 - (θ₀ + 2 * (π / 3)) = -(π / 6) := by ring
      rw [h1, h2, h3, Real.cos_pi_div_two, Real.cos_neg, Real.sin_neg, Real.cos_pi_div_six, Real.sin_pi_div_six]; ring
    · have h1 : θ₀ + π / 2 + 2 * π / 3 - θ₀ = π / 6 + π := by ring
      have h2 : θ₀ + π / 2 + 2 * π / 3 - (θ₀ + π / 3) = π - π / 6 := by ring
      have h3 : θ₀ + π / 2 + 2 * π / 3 - (θ₀ + 2 * (π / 3)) = π / 2 := by ring
      rw [h1, h2, h3, Real.cos_add_pi, Real.sin_add_pi, Real.cos_pi_sub, Real.sin_pi_sub,
        Real.cos_pi_div_six, Real.sin_pi_div_six, Real.cos_pi_div_two]; ring
    · have h1 : θ₀ + π / 2 + 2 * (2 * π / 3) - θ₀ = 2 * π - π / 6 := by ring
      have h2 : θ₀ + π / 2 + 2 * (2 * π / 3) - (θ₀ + π / 3) = π / 2 + π := by ring
      have h3 : θ₀ + π / 2 + 2 * (2 * π / 3) - (θ₀ + 2 * (π / 3)) = π / 6 + π := by ring
      rw [h1, h2, h3, Real.cos_two_pi_sub, Real.sin_two_pi_sub, Real.cos_add_pi, Real.sin_add_pi,
        Real.cos_add_pi, Real.sin_add_pi, Real.cos_pi_div_six, Real.sin_pi_div_six, Real.cos_pi_div_two]; ring
  have hS_pos (u : ℝ) : 0 < S u := by
    have h1 := hexSum_pos θ₀ (direction_ne u)
    convert h1 using 1
    refine Finset.sum_congr rfl fun k _ => ?_
    congr 1
    simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, direction, c, Real.cos_sub]
  have h16_val : hexL16 θ₀ (direction t) = 1 := by
    have h1 : (hexL16 θ₀ ∘ direction) t = C * S t ^ (1 / 16 : ℝ) := congrFun h_eq t
    change (hexL16 θ₀ ∘ direction) t = 1
    rw [h1, hS_val, Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_natCast (Real.sqrt 3 / 2) 16, ← Real.rpow_mul (by positivity)]
    have hinv : (2 : ℝ) ^ (-(1 / 16 : ℝ)) * (2 : ℝ) ^ (1 / 16 : ℝ) = 1 := by
      rw [← Real.rpow_add (by norm_num)]; norm_num
    dsimp only [C]
    have h16_1 : ((16 : ℕ) : ℝ) * (1 / 16 : ℝ) = 1 := by norm_num
    rw [h16_1, Real.rpow_one]
    have hs3 : Real.sqrt 3 ≠ 0 := by positivity
    calc (2 / Real.sqrt 3) * (2 : ℝ) ^ (-(1 / 16 : ℝ)) * ((2 : ℝ) ^ (1 / 16 : ℝ) * (Real.sqrt 3 / 2))
        = (2 / Real.sqrt 3) * (Real.sqrt 3 / 2) * ((2 : ℝ) ^ (-(1 / 16 : ℝ)) * (2 : ℝ) ^ (1 / 16 : ℝ)) := by ring
      _ = 1 := by rw [hinv]; field_simp [hs3]
  have hc_d (k : Fin 3) (u : ℝ) : HasDerivAt (c k) (-s k u) u := by
    have h := (Real.hasDerivAt_cos (u - (θ₀ + k.val * (π / 3)))).comp u ((hasDerivAt_id' u).sub_const _)
    simpa [c, s, Function.comp_def] using h
  have hs_d (k : Fin 3) (u : ℝ) : HasDerivAt (s k) (c k u) u := by
    have h := (Real.hasDerivAt_sin (u - (θ₀ + k.val * (π / 3)))).comp u ((hasDerivAt_id' u).sub_const _)
    simpa [c, s, Function.comp_def] using h
  have hS1 (u : ℝ) : HasDerivAt S (-16 * ∑ k : Fin 3, c k u ^ 15 * s k u) u := by
    have hterm (k : Fin 3) : HasDerivAt (fun x => c k x ^ 16) (-16 * (c k u ^ 15 * s k u)) u := by
      convert (hc_d k u).pow 16 using 1; ring
    simpa [Finset.mul_sum] using HasDerivAt.fun_sum fun k (_ : k ∈ Finset.univ) => hterm k
  have hS2 (u : ℝ) : HasDerivAt (fun x => ∑ k : Fin 3, c k x ^ 15 * s k x)
      (-15 * (∑ k : Fin 3, c k u ^ 14 * s k u ^ 2) + S u) u := by
    have hterm (k : Fin 3) : HasDerivAt (fun x => c k x ^ 15 * s k x)
        (-15 * c k u ^ 14 * s k u ^ 2 + c k u ^ 16) u := by
      convert ((hc_d k u).fun_pow 15).fun_mul (hs_d k u) using 1; ring
    have hsum := HasDerivAt.fun_sum fun k (_ : k ∈ Finset.univ) => hterm k
    convert hsum using 1
    simp only [S, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1; refine Finset.sum_congr rfl fun k _ => by ring
  have hf1 (u : ℝ) : HasDerivAt (fun x => C * S x ^ (1 / 16 : ℝ))
      (-C * S u ^ (-(15 / 16 : ℝ)) * ∑ k : Fin 3, c k u ^ 15 * s k u) u := by
    have hr := (Real.hasDerivAt_rpow_const (p := (1 / 16 : ℝ)) (Or.inl (hS_pos u).ne')).comp u (hS1 u)
    simpa [Function.comp_def] using (hr.const_mul C).congr_deriv (by rw [show (1 / 16 : ℝ) - 1 = -(15 / 16) by norm_num]; ring)
  have h16_d1 : deriv (hexL16 θ₀ ∘ direction) t = 0 := by
    rw [h_eq, (hf1 t).deriv, hS1_val, mul_zero]
  have h16_d2 : iteratedDeriv 2 (hexL16 θ₀ ∘ direction) t = 4 := by
    rw [h_eq, iteratedDeriv_succ, iteratedDeriv_one]
    have hdeq : deriv (fun x => C * S x ^ (1 / 16 : ℝ)) =
        fun u => -C * S u ^ (-(15 / 16 : ℝ)) * ∑ k : Fin 3, c k u ^ 15 * s k u :=
      funext fun u => (hf1 u).deriv
    rw [hdeq]
    have hpow : HasDerivAt (fun x => S x ^ (-(15 / 16 : ℝ)))
        (-(15 / 16 : ℝ) * S t ^ (-(15 / 16 : ℝ) - 1) * (-16 * ∑ k : Fin 3, c k t ^ 15 * s k t)) t :=
      (Real.hasDerivAt_rpow_const (p := -(15 / 16 : ℝ)) (Or.inl (hS_pos t).ne')).comp t (hS1 t)
    have hprod := (hpow.const_mul (-C)).fun_mul (hS2 t)
    rw [hprod.deriv, hS1_val, hS2_val]
    have hCSt : C * S t ^ (1 / 16 : ℝ) = 1 := by
      rw [← show (hexL16 θ₀ ∘ direction) t = C * S t ^ (1 / 16 : ℝ) from congrFun h_eq t]
      exact h16_val
    have hS_ne : S t ≠ 0 := (hS_pos t).ne'
    have hr_eq : S t ^ (-(15 / 16 : ℝ)) * S t = S t ^ (1 / 16 : ℝ) := by
      rw [← Real.rpow_add_one hS_ne]; norm_num
    calc _ = 4 * (C * (S t ^ (-(15 / 16 : ℝ)) * S t)) := by ring
      _ = 4 := by rw [hr_eq, hCSt, mul_one]
  have hcomp : hexGauge θ₀ ∘ direction = fun u => (1 / 4 : ℝ) + (3 / 4 : ℝ) * (hexL16 θ₀ ∘ direction) u := by
    funext u; simp [hexGauge, direction_norm]
  refine ⟨?_, ?_, ?_⟩
  · simp [hexGauge, direction_norm, h16_val]; norm_num
  · rw [hcomp]
    have hsm : ContDiffAt ℝ ∞ (hexL16 θ₀ ∘ direction) t :=
      (hexL16_smooth θ₀ (direction_ne t)).comp t direction_smooth.contDiffAt
    have hd := (hasDerivAt_const t (1 / 4 : ℝ)).fun_add ((hsm.differentiableAt (by simp)).hasDerivAt.const_mul (3 / 4 : ℝ))
    rw [hd.deriv, h16_d1]; ring
  · rw [hcomp, iteratedDeriv_succ, iteratedDeriv_one]
    have hd1 : deriv (fun u => (1 / 4 : ℝ) + (3 / 4 : ℝ) * (hexL16 θ₀ ∘ direction) u) =
        fun u => (3 / 4 : ℝ) * deriv (hexL16 θ₀ ∘ direction) u := by
      funext u
      have hsm : ContDiffAt ℝ ∞ (hexL16 θ₀ ∘ direction) u :=
        (hexL16_smooth θ₀ (direction_ne u)).comp u direction_smooth.contDiffAt
      exact ((hasDerivAt_const u (1 / 4 : ℝ)).fun_add
        ((hsm.differentiableAt (by simp)).hasDerivAt.const_mul (3 / 4 : ℝ))).deriv.trans (by ring)
    rw [hd1]
    have hsm : ContDiffAt ℝ ∞ (hexL16 θ₀ ∘ direction) t :=
      (hexL16_smooth θ₀ (direction_ne t)).comp t direction_smooth.contDiffAt
    rw [deriv_const_mul _ ((contDiffAt_deriv hsm).differentiableAt (by simp))]
    have : deriv (deriv (hexL16 θ₀ ∘ direction)) t = iteratedDeriv 2 (hexL16 θ₀ ∘ direction) t := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
    rw [this, h16_d2]; norm_num

/-! ### Part 3: `δ`-rescaled localized even angular monomial bumps and jet realization -/

/-- Smooth fixed compactly supported cutoff `χ(u) = 1` on `[-1/2, 1/2]` and `0` outside `(-1, 1)`. -/
def bumpChi (u : ℝ) : ℝ := Real.smoothTransition (2 - 2 * u ^ 2)

theorem bumpChi_smooth : ContDiff ℝ ∞ bumpChi :=
  Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_const.mul (contDiff_id.pow 2)))

theorem bumpChi_one {u : ℝ} (hu : |u| ≤ 1 / 2) : bumpChi u = 1 := by
  apply Real.smoothTransition.one_of_one_le
  have h1 : u ^ 2 ≤ 1 / 4 := by rw [← sq_abs]; nlinarith [abs_nonneg u]
  linarith

theorem bumpChi_zero {u : ℝ} (hu : 1 ≤ |u|) : bumpChi u = 0 := by
  apply Real.smoothTransition.zero_of_nonpos
  have h1 : 1 ≤ u ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg u]
  linarith

/-- Fixed rescaled prototype `Φ_m(u) = χ(u) * u^m / m!`, compactly supported in `[-1, 1]`. -/
def bumpProto (m : ℕ) (u : ℝ) : ℝ := bumpChi u * u ^ m / (m.factorial : ℝ)

theorem bumpProto_smooth (m : ℕ) : ContDiff ℝ ∞ (bumpProto m) :=
  (bumpChi_smooth.mul (contDiff_id.pow m)).div_const _

theorem bumpProto_zero {m : ℕ} {u : ℝ} (hu : 1 ≤ |u|) : bumpProto m u = 0 := by
  simp [bumpProto, bumpChi_zero hu]

theorem bumpProto_deriv_bounded (m k : ℕ) :
    ∃ M : ℝ, 0 < M ∧ ∀ u : ℝ, |iteratedDeriv k (bumpProto m) u| ≤ M := by
  have hcont : Continuous (iteratedDeriv k (bumpProto m)) :=
    (contDiff_iteratedDeriv_infty (bumpProto_smooth m) k).continuous
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (-2 : ℝ)) (b := 2)).exists_bound_of_continuousOn hcont.continuousOn
  refine ⟨max C 0 + 1, by positivity, fun u => ?_⟩
  by_cases hu : u ∈ Icc (-2 : ℝ) 2
  · have h1 := hC u hu; rw [Real.norm_eq_abs] at h1; linarith [le_max_left C 0]
  · have hfar : 1 < |u| := by
      simp only [mem_Icc, not_and_or, not_le] at hu
      rcases hu with h | h
      · rw [abs_of_neg (by linarith)]; linarith
      · rw [abs_of_pos (by linarith)]; linarith
    have hev : bumpProto m =ᶠ[𝓝 u] fun _ => 0 := by
      filter_upwards [continuous_abs.continuousAt.eventually (lt_mem_nhds hfar)] with y hy
      exact bumpProto_zero hy.le
    rw [hev.iteratedDeriv_eq k, iteratedDeriv_const_zero_fun, abs_zero]
    positivity

/-- Localized half-space angular monomial on `S^1`, extended to `P` via `radial`. -/
def bumpHalf (a : ℝ) (m : ℕ) (δ : ℝ) (x : P) : ℝ :=
  if inner ℝ (direction a) (radial x) ≤ 0 then 0
  else δ ^ m * bumpProto m (Real.arcsin (sine a (radial x)) / δ)

/-- Even 1-homogeneous `δ`-localized bump centered at `±direction a` with exact monomial
`(t - a)^m / m!` on `𝓝 a`. -/
def bumpEven (a : ℝ) (m : ℕ) (δ : ℝ) (x : P) : ℝ :=
  ‖x‖ * (bumpHalf a m δ x + bumpHalf a m δ (-x))

theorem bumpEven_hom (a : ℝ) (m : ℕ) (δ : ℝ) : Homogeneous (bumpEven a m δ) := by
  intro c x
  rcases lt_trichotomy c 0 with hc | rfl | hc
  · have hr : radial (c • x) = -radial x := by
      have h' := radial_smul x (neg_pos.mpr hc)
      rw [neg_smul, radial, norm_neg, smul_neg, ← radial] at h'
      exact neg_eq_iff_eq_neg.mp h'
    have hnr : radial (-(c • x)) = radial x := by
      rw [← neg_smul, radial_smul x (neg_pos.mpr hc)]
    have hh1 : bumpHalf a m δ (c • x) = bumpHalf a m δ (-x) := by
      simp only [bumpHalf, hr, show radial (-x) = -radial x by simp [radial]]
    have hh2 : bumpHalf a m δ (-(c • x)) = bumpHalf a m δ x := by
      simp only [bumpHalf, hnr]
    simp only [bumpEven, norm_smul, hh1, hh2]; ring
  · simp [bumpEven]
  · have hr : radial (c • x) = radial x := radial_smul x hc
    have hnr : radial (-(c • x)) = radial (-x) := by
      rw [← smul_neg, radial_smul (-x) hc]
    have hh1 : bumpHalf a m δ (c • x) = bumpHalf a m δ x := by simp only [bumpHalf, hr]
    have hh2 : bumpHalf a m δ (-(c • x)) = bumpHalf a m δ (-x) := by simp only [bumpHalf, hnr]
    simp only [bumpEven, norm_smul, hh1, hh2]; ring

theorem bumpHalf_smooth {a : ℝ} {m : ℕ} {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 4)
    {x : P} (hx : x ≠ 0) : ContDiffAt ℝ ∞ (bumpHalf a m δ) x := by
  let p := direction a
  let r := radial x
  have hr_norm : ‖r‖ = 1 := by
    simp only [r, radial, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]
  have hcos_sin : (inner ℝ p r) ^ 2 + (sine a r) ^ 2 = 1 := by
    have h1 := congrArg (· ^ 2) hr_norm
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two] at h1
    simp only [Real.norm_eq_abs, sq_abs] at h1
    simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, star_trivial,
      p, direction, sine, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    nlinarith [Real.sin_sq_add_cos_sq a]
  by_cases hpos : 1 / 2 < inner ℝ p r
  · have hsin_lt : |sine a r| < 1 := abs_lt.mpr ⟨by nlinarith, by nlinarith⟩
    have h1 : ∀ᶠ y in 𝓝 x, 0 < inner ℝ p (radial y) :=
      ((innerSL ℝ p).contDiff.contDiffAt.comp x (radial_smooth hx)).continuousAt.eventually
        (lt_mem_nhds (by change (0 : ℝ) < inner ℝ p r; linarith))
    have heq : bumpHalf a m δ =ᶠ[𝓝 x] fun y => δ ^ m * bumpProto m (Real.arcsin (sine a (radial y)) / δ) := by
      filter_upwards [h1] with y hy
      simp only [bumpHalf, show ¬ inner ℝ (direction a) (radial y) ≤ 0 from not_le.mpr hy, ↓reduceIte]
    refine ContDiffAt.congr_of_eventuallyEq ?_ heq
    have hsr : ContDiffAt ℝ ∞ (fun y => sine a (radial y)) x :=
      (sine_smooth a).contDiffAt.comp x (radial_smooth hx)
    have hl : sine a r ≠ -1 := fun h => by rw [h, abs_neg, abs_one] at hsin_lt; exact lt_irrefl _ hsin_lt
    have hu : sine a r ≠ 1 := fun h => by rw [h, abs_one] at hsin_lt; exact lt_irrefl _ hsin_lt
    have harc : ContDiffAt ℝ ∞ (fun y => Real.arcsin (sine a (radial y))) x :=
      ContDiffAt.comp (g := Real.arcsin) x (Real.contDiffAt_arcsin hl hu) hsr
    have harc_sm : ContDiffAt ℝ ∞ (fun y => Real.arcsin (sine a (radial y)) / δ) x :=
      harc.div_const δ
    exact contDiffAt_const.mul ((bumpProto_smooth m).contDiffAt.comp x harc_sm)
  · push Not at hpos
    have hlt : ∀ᶠ y in 𝓝 x, y ≠ 0 ∧ inner ℝ p (radial y) < 3 / 4 :=
      (eventually_ne_nhds hx).and
        (((innerSL ℝ p).contDiff.contDiffAt.comp x (radial_smooth hx)).continuousAt.eventually
          (gt_mem_nhds (by change inner ℝ p r < 3 / 4; linarith)))
    have hz : bumpHalf a m δ =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [hlt] with y ⟨hy_ne, hy_lt⟩
      by_cases hle : inner ℝ (direction a) (radial y) ≤ 0
      · simp only [bumpHalf, hle, ↓reduceIte]
      · simp only [bumpHalf, hle, ↓reduceIte]
        have hpos_y : 0 < inner ℝ p (radial y) := not_le.mp hle
        have hy_norm : ‖radial y‖ = 1 := by
          simp [radial, norm_smul, norm_inv, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hy_ne)]
        have hcs : (inner ℝ p (radial y)) ^ 2 + (sine a (radial y)) ^ 2 = 1 := by
          have h1 := congrArg (· ^ 2) hy_norm
          rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two] at h1
          simp only [Real.norm_eq_abs, sq_abs] at h1
          simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, star_trivial,
            p, direction, sine, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
          nlinarith [Real.sin_sq_add_cos_sq a]
        have hsin_ge : 1 / 4 ≤ |sine a (radial y)| := by
          have : (1 / 4 : ℝ) ^ 2 ≤ (sine a (radial y)) ^ 2 := by nlinarith
          nlinarith [sq_abs (sine a (radial y)), abs_nonneg (sine a (radial y))]
        have hle1 : |sine a (radial y)| ≤ 1 := by
          have : (sine a (radial y)) ^ 2 ≤ 1 := by nlinarith
          nlinarith [sq_abs (sine a (radial y)), abs_nonneg (sine a (radial y))]
        have harc_ge : δ ≤ |Real.arcsin (sine a (radial y))| := by
          linarith [abs_le_abs_arcsin hle1]
        have hdiv : 1 ≤ |Real.arcsin (sine a (radial y)) / δ| := by
          rw [abs_div, abs_of_pos hδ0, one_le_div hδ0]; exact harc_ge
        rw [bumpProto_zero hdiv, mul_zero]
    exact contDiffAt_const.congr_of_eventuallyEq hz

theorem bumpEven_smooth {a : ℝ} {m : ℕ} {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 4)
    {x : P} (hx : x ≠ 0) : ContDiffAt ℝ ∞ (bumpEven a m δ) x :=
  (contDiffAt_norm ℝ hx).mul
    ((bumpHalf_smooth hδ0 hδ1 hx).add ((bumpHalf_smooth hδ0 hδ1 (neg_ne_zero.mpr hx)).comp x contDiffAt_id.neg))

/-- Exact angular formula on `(a - π/2, a + π/2)`: `bumpEven a m δ (direction t) = δ^m * bumpProto m ((t - a) / δ)`. -/
theorem bumpEven_direction_eq {a : ℝ} {m : ℕ} {δ : ℝ}
    {t : ℝ} (ht : |t - a| < π / 2) :
    bumpEven a m δ (direction t) = δ ^ m * bumpProto m ((t - a) / δ) := by
  have hcos : 0 < Real.cos (t - a) := Real.cos_pos_of_mem_Ioo (abs_lt.mp ht)
  have hinn : inner ℝ (direction a) (direction t) = Real.cos (t - a) := by
    simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, direction, Real.cos_sub]
  have hneg_r : radial (-direction t) = -direction t := by simp [radial, direction_norm]
  have h1 : bumpHalf a m δ (direction t) = δ ^ m * bumpProto m ((t - a) / δ) := by
    simp only [bumpHalf, radial_dir, hinn, not_le.mpr hcos, ↓reduceIte, sine_dir,
      Real.arcsin_sin (abs_lt.mp ht).1.le (abs_lt.mp ht).2.le]
  have h2 : bumpHalf a m δ (-direction t) = 0 := by
    simp only [bumpHalf, hneg_r, inner_neg_right, hinn]
    rw [ite_eq_left (by linarith)]
  simp only [bumpEven, direction_norm, one_mul, h1, h2, add_zero]

/-- On `𝓝 a`, `bumpEven a m δ ∘ direction` equals `(t - a)^m / m!` identically. -/
theorem bumpEven_near_center {a : ℝ} {m : ℕ} {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 4) :
    (bumpEven a m δ ∘ direction) =ᶠ[𝓝 a] fun t => (t - a) ^ m / (m.factorial : ℝ) := by
  have hnhds : ∀ᶠ t in 𝓝 a, |t - a| < δ / 2 :=
    ((continuous_id.sub continuous_const).abs.continuousAt (x := a)).eventually
      (gt_mem_nhds (by simp; positivity))
  filter_upwards [hnhds] with t ht
  have hpi : |t - a| < π / 2 := by linarith [Real.pi_gt_three]
  rw [Function.comp_apply, bumpEven_direction_eq hpi]
  have hu : |(t - a) / δ| ≤ 1 / 2 := by
    rw [abs_div, abs_of_pos hδ0, div_le_iff₀ hδ0]; linarith
  simp only [bumpProto, bumpChi_one hu, one_mul, div_pow]
  field_simp [hδ0.ne']

/-- Exact `k`-th angular derivative of `bumpEven a m δ` at `a` is `δ_{k, m}`. -/
theorem bumpEven_iteratedDeriv_self {a : ℝ} {m : ℕ} {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 4) (k : ℕ) :
    iteratedDeriv k (bumpEven a m δ ∘ direction) a = if k = m then 1 else 0 := by
  rw [(bumpEven_near_center hδ0 hδ1).iteratedDeriv_eq k]
  have heq : (fun t => (t - a) ^ m / (m.factorial : ℝ)) = fun t => ((m.factorial : ℝ)⁻¹) * (t - a) ^ m := by
    funext t; ring
  rw [heq, iteratedDeriv_const_mul_field, iteratedDeriv_comp_sub_const k (fun u => u ^ m)]
  simp only [sub_self, iteratedDeriv_fun_pow_zero]
  by_cases hkm : k = m
  · subst hkm
    have hfac : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    simp [inv_mul_cancel₀ hfac]
  · simp [hkm]

/-- Away from `±direction a` (at distance `> 2δ`), `bumpEven a m δ ∘ direction` vanishes identically on `𝓝 b`. -/
theorem bumpEven_near_other {a b : ℝ} {m : ℕ} {δ : ℝ} (hδ0 : 0 < δ)
    (hsep : ‖direction b - direction a‖ > 2 * δ ∧ ‖direction b + direction a‖ > 2 * δ) :
    (bumpEven a m δ ∘ direction) =ᶠ[𝓝 b] fun _ => 0 := by
  have hnhds : ∀ᶠ t in 𝓝 b, ‖direction t - direction a‖ > 2 * δ ∧ ‖direction t + direction a‖ > 2 * δ :=
    ((direction_smooth.continuous.sub continuous_const).norm.continuousAt.eventually (lt_mem_nhds hsep.1)).and
      ((direction_smooth.continuous.add continuous_const).norm.continuousAt.eventually (lt_mem_nhds hsep.2))
  have hzero_half : ∀ u : P, ‖u‖ = 1 → ‖u - direction a‖ > 2 * δ → bumpHalf a m δ u = 0 := by
    intro u hu hdist
    have hrad : radial u = u := by simp [radial, hu]
    by_cases hle : inner ℝ (direction a) u ≤ 0
    · simp [bumpHalf, hrad, hle]
    · push Not at hle
      simp only [bumpHalf, hrad, not_le.mpr hle, ↓reduceIte]
      have hcs : (inner ℝ (direction a) u) ^ 2 + (sine a u) ^ 2 = 1 := by
        have h1 := congrArg (· ^ 2) hu
        rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two] at h1
        simp only [Real.norm_eq_abs, sq_abs] at h1
        simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, star_trivial,
          direction, sine, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        nlinarith [Real.sin_sq_add_cos_sq a]
      have hdist_sq : ‖u - direction a‖ ^ 2 = 2 - 2 * inner ℝ (direction a) u := by
        rw [norm_sub_sq_real, hu, direction_norm, real_inner_comm]; ring
      have hsin_sq : (sine a u) ^ 2 = (1 - inner ℝ (direction a) u) * (1 + inner ℝ (direction a) u) := by nlinarith
      have h1_sub : 2 * δ ^ 2 < 1 - inner ℝ (direction a) u := by nlinarith
      have hsin_ge : δ ≤ |sine a u| := by
        have : δ ^ 2 ≤ (sine a u) ^ 2 := by nlinarith
        nlinarith [sq_abs (sine a u), abs_nonneg (sine a u)]
      have hle1 : |sine a u| ≤ 1 := by
        have : (sine a u) ^ 2 ≤ 1 := by nlinarith
        nlinarith [sq_abs (sine a u), abs_nonneg (sine a u)]
      have harc : δ ≤ |Real.arcsin (sine a u)| := by linarith [abs_le_abs_arcsin hle1]
      have hdiv : 1 ≤ |Real.arcsin (sine a u) / δ| := by
        rw [abs_div, abs_of_pos hδ0, one_le_div hδ0]; exact harc
      rw [bumpProto_zero hdiv, mul_zero]
  filter_upwards [hnhds] with t ⟨ht1, ht2⟩
  have hneg : ‖-direction t - direction a‖ > 2 * δ := by
    have : -direction t - direction a = -(direction t + direction a) := by abel
    rw [this, norm_neg]; exact ht2
  simp only [Function.comp_apply, bumpEven, direction_norm, one_mul,
    hzero_half (direction t) (direction_norm t) ht1,
    hzero_half (-direction t) (by rw [norm_neg, direction_norm]) hneg, add_zero]

/-- **Uniform `O(δ^{m-k})` derivative bound** for `bumpEven a m δ ∘ direction` on ALL of `ℝ`! -/
theorem bumpEven_iteratedDeriv_bound (m k : ℕ) (hkm : k ≤ m) :
    ∃ C : ℝ, 0 < C ∧ ∀ (a δ : ℝ), 0 < δ → δ < 1 / 4 → ∀ t : ℝ,
      |iteratedDeriv k (bumpEven a m δ ∘ direction) t| ≤ C * δ ^ (m - k) := by
  obtain ⟨M, hM, hMb⟩ := bumpProto_deriv_bounded m k
  refine ⟨M, hM, fun a δ hδ0 hδ1 t => ?_⟩
  have hper : ∀ u : ℝ, (bumpEven a m δ ∘ direction) (u + π) = (bumpEven a m δ ∘ direction) u := by
    intro u
    have hd : direction (u + π) = -direction u := by
      ext i; fin_cases i <;> simp [direction, Real.cos_add_pi, Real.sin_add_pi]
    simp only [Function.comp_apply, hd, bumpEven, norm_neg, neg_neg, add_comm]
  have hper_z : ∀ n : ℤ, ∀ u : ℝ, (bumpEven a m δ ∘ direction) (u + (n : ℝ) * π) = (bumpEven a m δ ∘ direction) u := by
    intro n
    induction n using Int.induction_on with
    | zero => intro u; simp
    | succ n ih =>
      intro u; push_cast at ih ⊢
      rw [show u + ((n : ℝ) + 1) * π = (u + (n : ℝ) * π) + π by ring, hper, ih]
    | pred n ih =>
      intro u; push_cast at ih ⊢
      have h1 := hper (u + (-(n : ℝ) - 1) * π)
      rw [show u + (-(n : ℝ) - 1) * π + π = u + (-(n : ℝ)) * π by ring] at h1
      rw [← h1]; exact ih u
  let n : ℤ := ⌊(t - a) / π + 1 / 2⌋
  let t' : ℝ := t - (n : ℝ) * π
  have hshift : (fun u => (bumpEven a m δ ∘ direction) (u + (n : ℝ) * π)) = bumpEven a m δ ∘ direction :=
    funext (hper_z n)
  have hd_eq : iteratedDeriv k (bumpEven a m δ ∘ direction) t = iteratedDeriv k (bumpEven a m δ ∘ direction) t' := by
    have h1 := iteratedDeriv_comp_add_const k (bumpEven a m δ ∘ direction) ((n : ℝ) * π)
    have h2 := congrFun h1 t'
    rw [show t' + (n : ℝ) * π = t by ring] at h2
    rw [← h2, hshift]
  rw [hd_eq]
  have ht'_le : |t' - a| ≤ π / 2 := by
    have hfl := Int.floor_le ((t - a) / π + 1 / 2)
    have hlt := Int.lt_floor_add_one ((t - a) / π + 1 / 2)
    have hpi : 0 < π := Real.pi_pos
    have hlb : ((n : ℝ) - 1 / 2) * π ≤ t - a := by
      have h := (le_div_iff₀ hpi).mp (show (n : ℝ) - 1 / 2 ≤ (t - a) / π by linarith)
      linarith
    have hub : t - a < ((n : ℝ) + 1 / 2) * π := by
      have h := (div_lt_iff₀ hpi).mp (show (t - a) / π < (n : ℝ) + 1 / 2 by linarith)
      linarith
    rw [abs_le]; dsimp only [t']
    constructor <;> linarith
  by_cases hfar : 1 ≤ |t' - a|
  · have hdist1 : ‖direction t' - direction a‖ > 2 * δ := by
      have hcos : Real.cos (t' - a) ≤ Real.cos 1 := by
        rw [← Real.cos_abs (t' - a)]
        exact Real.strictAntiOn_cos.antitoneOn ⟨by positivity, by linarith [Real.pi_gt_three]⟩
          ⟨abs_nonneg _, by linarith [Real.pi_gt_three]⟩ hfar
      have hcos_ub : Real.cos 1 ≤ 2 / 3 := by
        have hsin : 1 - (1 : ℝ) ^ 3 / 6 < Real.sin 1 := Real.sin_gt_sub_cube (by norm_num)
        have hcs := Real.sin_sq_add_cos_sq (1 : ℝ)
        have hcp : 0 ≤ Real.cos 1 := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], by linarith [Real.pi_gt_three]⟩
        nlinarith
      have hsq : ‖direction t' - direction a‖ ^ 2 = 2 - 2 * Real.cos (t' - a) := by
        rw [norm_sub_sq_real, direction_norm, direction_norm]
        have hinn : inner ℝ (direction t') (direction a) = Real.cos (t' - a) := by
          simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, star_trivial,
            direction, Real.cos_sub, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]; ring
        rw [hinn]; ring
      nlinarith [norm_nonneg (direction t' - direction a)]
    have hdist2 : ‖direction t' + direction a‖ > 2 * δ := by
      have hcos_nn : 0 ≤ Real.cos (t' - a) := Real.cos_nonneg_of_mem_Icc (abs_le.mp ht'_le)
      have hsq : ‖direction t' + direction a‖ ^ 2 = 2 + 2 * Real.cos (t' - a) := by
        rw [norm_add_sq_real, direction_norm, direction_norm]
        have hinn : inner ℝ (direction t') (direction a) = Real.cos (t' - a) := by
          simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, star_trivial,
            direction, Real.cos_sub, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]; ring
        rw [hinn]; ring
      nlinarith [norm_nonneg (direction t' + direction a)]
    rw [(bumpEven_near_other hδ0 ⟨hdist1, hdist2⟩).iteratedDeriv_eq k, iteratedDeriv_const_zero_fun, abs_zero]
    positivity
  · push Not at hfar
    have hlt : |t' - a| < π / 2 := by linarith [Real.pi_gt_three]
    have hev : (bumpEven a m δ ∘ direction) =ᶠ[𝓝 t'] fun u => δ ^ m * bumpProto m ((u - a) / δ) := by
      filter_upwards [((continuous_id.sub continuous_const).abs.continuousAt (x := t')).eventually (gt_mem_nhds hlt)] with u hu
      exact bumpEven_direction_eq hu
    rw [hev.iteratedDeriv_eq k, iteratedDeriv_const_mul_field]
    have hcomp : (fun u => bumpProto m ((u - a) / δ)) = fun u => bumpProto m (δ⁻¹ * u + (-a / δ)) := by
      funext u; congr 1; ring
    rw [hcomp, iteratedDeriv_comp_affine k (bumpProto m) δ⁻¹ (-a / δ) t']
    rw [abs_mul, abs_mul, abs_pow, abs_pow, abs_inv, abs_of_pos hδ0]
    have hpow : δ ^ m * (δ⁻¹) ^ k = δ ^ (m - k) := by
      rw [inv_pow, ← pow_sub₀ _ hδ0.ne' hkm]
    calc δ ^ m * ((δ⁻¹) ^ k * |iteratedDeriv k (bumpProto m) (δ⁻¹ * t' + -a / δ)|)
        = (δ ^ m * (δ⁻¹) ^ k) * |iteratedDeriv k (bumpProto m) (δ⁻¹ * t' + -a / δ)| := by ring
      _ = δ ^ (m - k) * |iteratedDeriv k (bumpProto m) (δ⁻¹ * t' + -a / δ)| := by rw [hpow]
      _ ≤ δ ^ (m - k) * M := mul_le_mul_of_nonneg_left (hMb _) (by positivity)
      _ = M * δ ^ (m - k) := mul_comm _ _

/-- **Uniform `O(δ^{m - k - α})` angular `C^{k, α}` Hölder seminorm bound** for `m ≥ k + 1`! -/
theorem bumpEven_holder_bound (m k : ℕ) (hkm : k + 1 ≤ m) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (a δ : ℝ), 0 < δ → δ < 1 / 4 → ∀ t₁ t₂ : ℝ, t₁ ≠ t₂ →
      |iteratedDeriv k (bumpEven a m δ ∘ direction) t₁ -
        iteratedDeriv k (bumpEven a m δ ∘ direction) t₂| / |t₁ - t₂| ^ α ≤
          C * δ ^ ((m - k : ℕ) - α) := by
  obtain ⟨C₀, hC₀, hB₀⟩ := bumpEven_iteratedDeriv_bound m k (by omega)
  obtain ⟨C₁, hC₁, hB₁⟩ := bumpEven_iteratedDeriv_bound m (k + 1) hkm
  refine ⟨max C₁ (2 * C₀), by positivity, fun a δ hδ0 hδ1 t₁ t₂ hne => ?_⟩
  let g := iteratedDeriv k (bumpEven a m δ ∘ direction)
  have hsm : ContDiff ℝ ∞ (bumpEven a m δ ∘ direction) :=
    contDiff_iff_contDiffAt.mpr fun t => (bumpEven_smooth hδ0 hδ1 (direction_ne t)).comp t direction_smooth.contDiffAt
  have hd_diff : ∀ t, DifferentiableAt ℝ g t := fun t =>
    ((contDiff_iteratedDeriv_infty hsm k).differentiable (by simp)).differentiableAt
  have hdist_pos : 0 < |t₁ - t₂| := abs_pos.mpr (sub_ne_zero.mpr hne)
  rw [div_le_iff₀ (Real.rpow_pos_of_pos hdist_pos α)]
  by_cases hle : |t₁ - t₂| ≤ δ
  · have hmvt : ‖g t₁ - g t₂‖ ≤ (C₁ * δ ^ (m - (k + 1))) * ‖t₁ - t₂‖ := by
      have hbd : ∀ t : ℝ, ‖deriv g t‖ ≤ C₁ * δ ^ (m - (k + 1)) := by
        intro t; rw [Real.norm_eq_abs, show deriv g t = iteratedDeriv (k + 1) (bumpEven a m δ ∘ direction) t by
          rw [iteratedDeriv_succ]]
        exact hB₁ a δ hδ0 hδ1 t
      simpa [dist_eq_norm] using Convex.norm_image_sub_le_of_norm_deriv_le (fun t _ => hd_diff t)
        (fun t _ => hbd t) convex_univ (mem_univ t₂) (mem_univ t₁)
    rw [Real.norm_eq_abs, Real.norm_eq_abs] at hmvt
    have hratio : |t₁ - t₂| / δ ≤ (|t₁ - t₂| / δ) ^ α := by
      have hr_le : |t₁ - t₂| / δ ≤ 1 := (div_le_one hδ0).mpr hle
      have hr_pos : 0 < |t₁ - t₂| / δ := div_pos hdist_pos hδ0
      calc |t₁ - t₂| / δ = (|t₁ - t₂| / δ) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ (|t₁ - t₂| / δ) ^ α := Real.rpow_le_rpow_of_exponent_ge hr_pos hr_le hα1.le
    rw [Real.div_rpow hdist_pos.le hδ0.le] at hratio
    have hpow_eq : δ ^ (m - (k + 1)) * δ = δ ^ ((m - k : ℕ) - α) * δ ^ α := by
      have h1 : δ ^ (m - (k + 1)) * δ = δ ^ (m - k) := by
        rw [← pow_succ, show m - (k + 1) + 1 = m - k by omega]
      rw [h1, ← Real.rpow_add hδ0, sub_add_cancel, Real.rpow_natCast]
    have hmul : δ ^ (m - (k + 1)) * |t₁ - t₂| ≤ δ ^ ((m - k : ℕ) - α) * |t₁ - t₂| ^ α := by
      have h1 : |t₁ - t₂| ≤ (|t₁ - t₂| ^ α / δ ^ α) * δ := (div_le_iff₀ hδ0).mp hratio
      calc δ ^ (m - (k + 1)) * |t₁ - t₂|
          ≤ δ ^ (m - (k + 1)) * ((|t₁ - t₂| ^ α / δ ^ α) * δ) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = (δ ^ (m - (k + 1)) * δ) / δ ^ α * |t₁ - t₂| ^ α := by ring
        _ = δ ^ ((m - k : ℕ) - α) * |t₁ - t₂| ^ α := by
            rw [hpow_eq, mul_div_cancel_right₀ _ (Real.rpow_pos_of_pos hδ0 α).ne']
    calc |g t₁ - g t₂| ≤ C₁ * (δ ^ (m - (k + 1)) * |t₁ - t₂|) := by linarith
      _ ≤ C₁ * (δ ^ ((m - k : ℕ) - α) * |t₁ - t₂| ^ α) := mul_le_mul_of_nonneg_left hmul hC₁.le
      _ ≤ max C₁ (2 * C₀) * δ ^ ((m - k : ℕ) - α) * |t₁ - t₂| ^ α := by
          have : 0 ≤ δ ^ ((m - k : ℕ) - α) * |t₁ - t₂| ^ α := by positivity
          nlinarith [le_max_left C₁ (2 * C₀)]
  · push Not at hle
    have htri : |g t₁ - g t₂| ≤ 2 * C₀ * δ ^ (m - k) := by
      calc |g t₁ - g t₂| ≤ |g t₁| + |g t₂| := abs_sub _ _
        _ ≤ C₀ * δ ^ (m - k) + C₀ * δ ^ (m - k) := add_le_add (hB₀ a δ hδ0 hδ1 t₁) (hB₀ a δ hδ0 hδ1 t₂)
        _ = 2 * C₀ * δ ^ (m - k) := by ring
    have hda : δ ^ α ≤ |t₁ - t₂| ^ α := Real.rpow_le_rpow hδ0.le hle.le hα0.le
    have hpow_eq : δ ^ (m - k) = δ ^ ((m - k : ℕ) - α) * δ ^ α := by
      rw [← Real.rpow_add hδ0, sub_add_cancel, Real.rpow_natCast]
    calc |g t₁ - g t₂| ≤ (2 * C₀) * (δ ^ ((m - k : ℕ) - α) * δ ^ α) := by rw [← hpow_eq]; exact htri
      _ ≤ (2 * C₀) * (δ ^ ((m - k : ℕ) - α) * |t₁ - t₂| ^ α) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hda (by positivity)) (by positivity)
      _ ≤ max C₁ (2 * C₀) * δ ^ ((m - k : ℕ) - α) * |t₁ - t₂| ^ α := by
          have : 0 ≤ δ ^ ((m - k : ℕ) - α) * |t₁ - t₂| ^ α := by positivity
          nlinarith [le_max_right C₁ (2 * C₀)]

/-- **Even 5-jet realization theorem**: given ANY even `StrongGauge h₀` and `Separate θ : Fin 3 → ℝ`,
there is `η > 0` such that ANY target low-order jet shifts `|Δ j k| < η` (`k ≤ 2`) and ARBITRARY
higher-order jet shifts `Δ j k ∈ ℝ` (`k = 3, 4, 5`) are realized by an even `StrongGauge h`! -/
theorem realize_even_jets {h₀ : P → ℝ} (hh₀ : StrongGauge h₀) (heven : Homogeneous h₀)
    {θ : Fin 3 → ℝ} (hsep : Separate θ) :
    ∃ η : ℝ, 0 < η ∧ ∀ Δ : Fin 3 → Fin 6 → ℝ,
      (∀ i : Fin 3, ∀ k : Fin 6, k.val ≤ 2 → |Δ i k| < η) →
      ∃ h : P → ℝ, StrongGauge h ∧ Homogeneous h ∧
        ∀ i : Fin 3, ∀ k : Fin 6,
          iteratedDeriv k.val (h ∘ direction) (θ i) =
            iteratedDeriv k.val (h₀ ∘ direction) (θ i) + Δ i k := by
  have hcont0 : Continuous (h₀ ∘ direction) := hh₀.continuous.comp direction_smooth.continuous
  have hsm0 : ContDiff ℝ ∞ (h₀ ∘ direction) :=
    contDiff_iff_contDiffAt.mpr fun t => (hh₀.smooth _ (direction_ne t)).comp t direction_smooth.contDiffAt
  have hcontc : Continuous (fun t => (h₀ ∘ direction) t + iteratedDeriv 2 (h₀ ∘ direction) t) :=
    hcont0.add (contDiff_iteratedDeriv_infty hsm0 2).continuous
  obtain ⟨t₀, _, hm₀⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 2 * π)).exists_isMinOn
    (nonempty_Icc.mpr (by linarith [Real.pi_pos])) hcont0.continuousOn
  obtain ⟨t₁, _, hm₁⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 2 * π)).exists_isMinOn
    (nonempty_Icc.mpr (by linarith [Real.pi_pos])) hcontc.continuousOn
  have hper0 (t : ℝ) : (h₀ ∘ direction) (t + 2 * π) = (h₀ ∘ direction) t := by
    simp [direction, Real.cos_add_two_pi, Real.sin_add_two_pi]
  have h2pi : (0 : ℝ) < 2 * π := by linarith [Real.pi_pos]
  have hmin0 : ∃ m₀ > 0, ∀ t : ℝ, m₀ ≤ h₀ (direction t) := by
    refine ⟨h₀ (direction t₀), hh₀.pos _ (direction_ne t₀), fun t => ?_⟩
    obtain ⟨u, hu, heq⟩ := periodic_shift_mem h2pi (h₀ ∘ direction) hper0 t
    rw [show h₀ (direction t) = (h₀ ∘ direction) t from rfl, heq]; exact hm₀ hu
  have hminc : ∃ mc > 0, ∀ t : ℝ, mc ≤ h₀ (direction t) + iteratedDeriv 2 (h₀ ∘ direction) t := by
    let g_c : ℝ → ℝ := fun t => (h₀ ∘ direction) t + iteratedDeriv 2 (h₀ ∘ direction) t
    have hperc (t : ℝ) : g_c (t + 2 * π) = g_c t := by
      have hsh : (fun u => (h₀ ∘ direction) (u + 2 * π)) = h₀ ∘ direction := funext hper0
      have hd2 := congrFun (iteratedDeriv_comp_add_const 2 (h₀ ∘ direction) (2 * π)) t
      rw [hsh] at hd2; dsimp only [g_c]; rw [hper0, ← hd2]
    refine ⟨g_c t₁, angular_curv_pos hh₀ t₁, fun t => ?_⟩
    obtain ⟨u, hu, heq⟩ := periodic_shift_mem h2pi g_c hperc t
    change g_c t₁ ≤ g_c t; rw [heq]; exact hm₁ hu
  obtain ⟨m₀, hm₀_pos, hlb0⟩ := hmin0
  obtain ⟨mc, hmc_pos, hlbc⟩ := hminc
  let margin : ℝ := min m₀ mc
  have hmargin : 0 < margin := lt_min hm₀_pos hmc_pos
  have hpair_pos : ∀ i j : Fin 3, i ≠ j →
      0 < min ‖direction (θ i) - direction (θ j)‖ ‖direction (θ i) + direction (θ j)‖ := by
    intro i j hij
    have h := hsep hij
    refine lt_min (norm_pos_iff.mpr (sub_ne_zero.mpr h.1)) (norm_pos_iff.mpr ?_)
    intro h0; exact h.2 (eq_neg_of_add_eq_zero_left h0)
  let d01 := min ‖direction (θ 0) - direction (θ 1)‖ ‖direction (θ 0) + direction (θ 1)‖
  let d02 := min ‖direction (θ 0) - direction (θ 2)‖ ‖direction (θ 0) + direction (θ 2)‖
  let d12 := min ‖direction (θ 1) - direction (θ 2)‖ ‖direction (θ 1) + direction (θ 2)‖
  let δ_lo : ℝ := min (1 / 8) (min d01 (min d02 d12) / 4)
  have hδ_lo_pos : 0 < δ_lo := by
    have h01 := hpair_pos 0 1 (by decide)
    have h02 := hpair_pos 0 2 (by decide)
    have h12 := hpair_pos 1 2 (by decide)
    positivity
  have hδ_lo_lt : δ_lo < 1 / 4 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hsep_δ (δ : ℝ) (hδ : δ ≤ δ_lo) (i j : Fin 3) (hij : i ≠ j) :
      ‖direction (θ j) - direction (θ i)‖ > 2 * δ ∧ ‖direction (θ j) + direction (θ i)‖ > 2 * δ := by
    have h1 : 2 * δ < min d01 (min d02 d12) := by
      have : δ ≤ min d01 (min d02 d12) / 4 := hδ.trans (min_le_right _ _)
      have hpos' : 0 < min d01 (min d02 d12) := lt_min (hpair_pos 0 1 (by decide))
        (lt_min (hpair_pos 0 2 (by decide)) (hpair_pos 1 2 (by decide)))
      linarith
    have hmin_le : min d01 (min d02 d12) ≤ min ‖direction (θ j) - direction (θ i)‖ ‖direction (θ j) + direction (θ i)‖ := by
      fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · rw [norm_sub_rev, add_comm]; exact min_le_left _ _
      · rw [norm_sub_rev, add_comm]; exact (min_le_right _ _).trans (min_le_left _ _)
      · exact min_le_left _ _
      · exact absurd rfl hij
      · rw [norm_sub_rev, add_comm]; exact (min_le_right _ _).trans (min_le_right _ _)
      · exact (min_le_right _ _).trans (min_le_left _ _)
      · exact (min_le_right _ _).trans (min_le_right _ _)
      · exact absurd rfl hij
    exact ⟨lt_of_lt_of_le h1 (hmin_le.trans (min_le_left _ _)),
           lt_of_lt_of_le h1 (hmin_le.trans (min_le_right _ _))⟩
  have hlo_bd (i : Fin 3) (m : Fin 3) :
      ∃ M > 0, ∀ t : ℝ, |bumpEven (θ i) m.val δ_lo (direction t)| +
        |iteratedDeriv 2 (bumpEven (θ i) m.val δ_lo ∘ direction) t| ≤ M := by
    have hsm : ContDiff ℝ ∞ (bumpEven (θ i) m.val δ_lo ∘ direction) :=
      contDiff_iff_contDiffAt.mpr fun t => (bumpEven_smooth hδ_lo_pos hδ_lo_lt (direction_ne t)).comp t direction_smooth.contDiffAt
    let g_b : ℝ → ℝ := fun t => |bumpEven (θ i) m.val δ_lo (direction t)| +
      |iteratedDeriv 2 (bumpEven (θ i) m.val δ_lo ∘ direction) t|
    have hcont : Continuous g_b := (hsm.continuous.abs).add ((contDiff_iteratedDeriv_infty hsm 2).continuous.abs)
    obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 2 * π)).exists_bound_of_continuousOn hcont.continuousOn
    refine ⟨max C 0 + 1, by positivity, fun t => ?_⟩
    have hper (u : ℝ) : (bumpEven (θ i) m.val δ_lo ∘ direction) (u + 2 * π) = (bumpEven (θ i) m.val δ_lo ∘ direction) u := by
      simp [direction, Real.cos_add_two_pi, Real.sin_add_two_pi]
    have hper' (u : ℝ) : g_b (u + 2 * π) = g_b u := by
      have hsh : (fun x => (bumpEven (θ i) m.val δ_lo ∘ direction) (x + 2 * π)) = bumpEven (θ i) m.val δ_lo ∘ direction :=
        funext hper
      have hd2 := congrFun (iteratedDeriv_comp_add_const 2 (bumpEven (θ i) m.val δ_lo ∘ direction) (2 * π)) u
      rw [hsh] at hd2; dsimp only [g_b]
      rw [show bumpEven (θ i) m.val δ_lo (direction (u + 2 * π)) = bumpEven (θ i) m.val δ_lo (direction u) from hper u, ← hd2]
    obtain ⟨u, hu, heq⟩ := periodic_shift_mem h2pi g_b hper' t
    change g_b t ≤ max C 0 + 1
    rw [heq]
    have h1 := hC u hu; rw [Real.norm_eq_abs, abs_of_nonneg (by dsimp only [g_b]; positivity)] at h1
    linarith [le_max_left C 0]
  choose Mlo hMlo_pos hMlo using hlo_bd
  let S_lo : ℝ := ∑ i : Fin 3, ∑ m : Fin 3, Mlo i m
  have hS_lo_pos : 0 < S_lo := Finset.sum_pos (fun i _ => Finset.sum_pos (fun m _ => hMlo_pos i m) Finset.univ_nonempty) Finset.univ_nonempty
  obtain ⟨C30, hC30, hB30⟩ := bumpEven_iteratedDeriv_bound 3 0 (by omega)
  obtain ⟨C32, hC32, hB32⟩ := bumpEven_iteratedDeriv_bound 3 2 (by omega)
  obtain ⟨C40, hC40, hB40⟩ := bumpEven_iteratedDeriv_bound 4 0 (by omega)
  obtain ⟨C42, hC42, hB42⟩ := bumpEven_iteratedDeriv_bound 4 2 (by omega)
  obtain ⟨C50, hC50, hB50⟩ := bumpEven_iteratedDeriv_bound 5 0 (by omega)
  obtain ⟨C52, hC52, hB52⟩ := bumpEven_iteratedDeriv_bound 5 2 (by omega)
  let C_hi : ℝ := max (C30 + C32) (max (C40 + C42) (C50 + C52))
  have hC_hi_pos : 0 < C_hi := by positivity
  refine ⟨margin / (4 * S_lo), by positivity, fun Δ hΔ => ?_⟩
  let A_hi : ℝ := ∑ i : Fin 3, (|Δ i 3| + |Δ i 4| + |Δ i 5|)
  have hA_hi_nn : 0 ≤ A_hi := Finset.sum_nonneg fun _ _ => by positivity
  let δ_hi : ℝ := min δ_lo (margin / (4 * C_hi * (A_hi + 1)))
  have hδ_hi_pos : 0 < δ_hi := lt_min hδ_lo_pos (by positivity)
  have hδ_hi_le : δ_hi ≤ δ_lo := min_le_left _ _
  have hδ_hi_lt : δ_hi < 1 / 4 := lt_of_le_of_lt hδ_hi_le hδ_lo_lt
  let term (i : Fin 3) (k : Fin 6) (x : P) : ℝ :=
    Δ i k * bumpEven (θ i) k.val (if k.val ≤ 2 then δ_lo else δ_hi) x
  let h : P → ℝ := fun x => h₀ x + ∑ i : Fin 3, ∑ k : Fin 6, term i k x
  have hterm_hom (i : Fin 3) (k : Fin 6) : Homogeneous (term i k) := by
    intro a x; dsimp only [term]; rw [bumpEven_hom]; ring
  have hterm_sm (i : Fin 3) (k : Fin 6) {x : P} (hx : x ≠ 0) : ContDiffAt ℝ ∞ (term i k) x := by
    have hδp : 0 < (if k.val ≤ 2 then δ_lo else δ_hi) := by split_ifs <;> assumption
    have hδl : (if k.val ≤ 2 then δ_lo else δ_hi) < 1 / 4 := by split_ifs <;> assumption
    exact contDiffAt_const.mul (bumpEven_smooth hδp hδl hx)
  have h_hom : Homogeneous h := by
    intro a x
    simp only [h, heven a x, Finset.mul_sum, mul_add]
    congr 1
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
    exact hterm_hom i k a x
  have h_sm : ∀ x : P, x ≠ 0 → ContDiffAt ℝ ∞ h x := fun x hx =>
    (hh₀.smooth x hx).add (ContDiffAt.sum fun i _ => ContDiffAt.sum fun k _ => hterm_sm i k hx)
  have hterm_ang_sm (i : Fin 3) (k : Fin 6) : ContDiff ℝ ∞ (term i k ∘ direction) :=
    contDiff_iff_contDiffAt.mpr fun t => (hterm_sm i k (direction_ne t)).comp t direction_smooth.contDiffAt
  have hpert_bd (t : ℝ) :
      |∑ i : Fin 3, ∑ k : Fin 6, term i k (direction t)| +
      |iteratedDeriv 2 (fun u => ∑ i : Fin 3, ∑ k : Fin 6, term i k (direction u)) t| ≤ margin / 2 := by
    have hd2_sum : iteratedDeriv 2 (fun u => ∑ i : Fin 3, ∑ k : Fin 6, term i k (direction u)) t =
        ∑ i : Fin 3, ∑ k : Fin 6, Δ i k * iteratedDeriv 2 (bumpEven (θ i) k.val (if k.val ≤ 2 then δ_lo else δ_hi) ∘ direction) t := by
      have h1 : iteratedDeriv 2 (fun u => ∑ i : Fin 3, ∑ k : Fin 6, (term i k ∘ direction) u) t =
          ∑ i : Fin 3, iteratedDeriv 2 (fun u => ∑ k : Fin 6, (term i k ∘ direction) u) t :=
        iteratedDeriv_fun_sum (fun i _ => (ContDiff.sum fun k _ => hterm_ang_sm i k).contDiffAt.of_le (by simp))
      rw [show (fun u => ∑ i : Fin 3, ∑ k : Fin 6, term i k (direction u)) =
        fun u => ∑ i : Fin 3, ∑ k : Fin 6, (term i k ∘ direction) u from rfl, h1]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [iteratedDeriv_fun_sum (fun k _ => (hterm_ang_sm i k).contDiffAt.of_le (by simp))]
      refine Finset.sum_congr rfl fun k _ => ?_
      exact iteratedDeriv_const_mul_field (Δ i k) _
    rw [hd2_sum]
    have htri : |∑ i : Fin 3, ∑ k : Fin 6, term i k (direction t)| +
        |∑ i : Fin 3, ∑ k : Fin 6, Δ i k * iteratedDeriv 2 (bumpEven (θ i) k.val (if k.val ≤ 2 then δ_lo else δ_hi) ∘ direction) t| ≤
        ∑ i : Fin 3, ∑ k : Fin 6, |Δ i k| *
          (|bumpEven (θ i) k.val (if k.val ≤ 2 then δ_lo else δ_hi) (direction t)| +
           |iteratedDeriv 2 (bumpEven (θ i) k.val (if k.val ≤ 2 then δ_lo else δ_hi) ∘ direction) t|) := by
      have h1 := Finset.abs_sum_le_sum_abs (f := fun i : Fin 3 => ∑ k : Fin 6, term i k (direction t)) Finset.univ
      have h2 := Finset.abs_sum_le_sum_abs (f := fun i : Fin 3 => ∑ k : Fin 6, Δ i k *
        iteratedDeriv 2 (bumpEven (θ i) k.val (if k.val ≤ 2 then δ_lo else δ_hi) ∘ direction) t) Finset.univ
      have h1' : ∑ i : Fin 3, |∑ k : Fin 6, term i k (direction t)| ≤
          ∑ i : Fin 3, ∑ k : Fin 6, |Δ i k| * |bumpEven (θ i) k.val (if k.val ≤ 2 then δ_lo else δ_hi) (direction t)| :=
        Finset.sum_le_sum fun i _ => (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun k _ => abs_mul _ _)
      have h2' : ∑ i : Fin 3, |∑ k : Fin 6, Δ i k * iteratedDeriv 2 (bumpEven (θ i) k.val (if k.val ≤ 2 then δ_lo else δ_hi) ∘ direction) t| ≤
          ∑ i : Fin 3, ∑ k : Fin 6, |Δ i k| * |iteratedDeriv 2 (bumpEven (θ i) k.val (if k.val ≤ 2 then δ_lo else δ_hi) ∘ direction) t| :=
        Finset.sum_le_sum fun i _ => (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun k _ => abs_mul _ _)
      calc _ ≤ (∑ i : Fin 3, ∑ k : Fin 6, |Δ i k| * |bumpEven (θ i) k.val (if k.val ≤ 2 then δ_lo else δ_hi) (direction t)|) +
               (∑ i : Fin 3, ∑ k : Fin 6, |Δ i k| * |iteratedDeriv 2 (bumpEven (θ i) k.val (if k.val ≤ 2 then δ_lo else δ_hi) ∘ direction) t|) := by linarith
        _ = _ := by simp only [← Finset.sum_add_distrib, ← mul_add]
    refine htri.trans ?_
    have hsplit (i : Fin 3) :
        ∑ k : Fin 6, |Δ i k| *
          (|bumpEven (θ i) k.val (if k.val ≤ 2 then δ_lo else δ_hi) (direction t)| +
           |iteratedDeriv 2 (bumpEven (θ i) k.val (if k.val ≤ 2 then δ_lo else δ_hi) ∘ direction) t|) ≤
        (margin / (4 * S_lo)) * (∑ m : Fin 3, Mlo i m) +
        C_hi * δ_hi * (|Δ i 3| + |Δ i 4| + |Δ i 5|) := by
      have hlo_k (m : Fin 3) :
          |Δ i ⟨m.val, by omega⟩| *
            (|bumpEven (θ i) m.val δ_lo (direction t)| + |iteratedDeriv 2 (bumpEven (θ i) m.val δ_lo ∘ direction) t|) ≤
          (margin / (4 * S_lo)) * Mlo i m :=
        mul_le_mul (hΔ i ⟨m.val, by omega⟩ (by simp; omega)).le (hMlo i m t) (by positivity) (by positivity)
      have hδ1' : δ_hi ≤ 1 := by linarith
      have hhi3 : |bumpEven (θ i) 3 δ_hi (direction t)| + |iteratedDeriv 2 (bumpEven (θ i) 3 δ_hi ∘ direction) t| ≤ C_hi * δ_hi := by
        have h0 := hB30 (θ i) δ_hi hδ_hi_pos hδ_hi_lt t
        have h2 := hB32 (θ i) δ_hi hδ_hi_pos hδ_hi_lt t
        simp only [iteratedDeriv_zero] at h0
        have hp3 : δ_hi ^ 3 ≤ δ_hi := by nlinarith [sq_nonneg δ_hi]
        have : C30 * δ_hi ^ 3 + C32 * δ_hi ^ 1 ≤ (C30 + C32) * δ_hi := by nlinarith
        exact (add_le_add h0 h2).trans (this.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hδ_hi_pos.le))
      have hhi4 : |bumpEven (θ i) 4 δ_hi (direction t)| + |iteratedDeriv 2 (bumpEven (θ i) 4 δ_hi ∘ direction) t| ≤ C_hi * δ_hi := by
        have h0 := hB40 (θ i) δ_hi hδ_hi_pos hδ_hi_lt t
        have h2 := hB42 (θ i) δ_hi hδ_hi_pos hδ_hi_lt t
        simp only [iteratedDeriv_zero] at h0
        have hp4 : δ_hi ^ 4 ≤ δ_hi := by simpa using pow_le_pow_of_le_one hδ_hi_pos.le hδ1' (show 1 ≤ 4 by decide)
        have hp2 : δ_hi ^ 2 ≤ δ_hi := by simpa using pow_le_pow_of_le_one hδ_hi_pos.le hδ1' (show 1 ≤ 2 by decide)
        have : C40 * δ_hi ^ 4 + C42 * δ_hi ^ 2 ≤ (C40 + C42) * δ_hi := by nlinarith
        exact (add_le_add h0 h2).trans (this.trans (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) hδ_hi_pos.le))
      have hhi5 : |bumpEven (θ i) 5 δ_hi (direction t)| + |iteratedDeriv 2 (bumpEven (θ i) 5 δ_hi ∘ direction) t| ≤ C_hi * δ_hi := by
        have h0 := hB50 (θ i) δ_hi hδ_hi_pos hδ_hi_lt t
        have h2 := hB52 (θ i) δ_hi hδ_hi_pos hδ_hi_lt t
        simp only [iteratedDeriv_zero] at h0
        have hp5 : δ_hi ^ 5 ≤ δ_hi := by simpa using pow_le_pow_of_le_one hδ_hi_pos.le hδ1' (show 1 ≤ 5 by decide)
        have hp3 : δ_hi ^ 3 ≤ δ_hi := by simpa using pow_le_pow_of_le_one hδ_hi_pos.le hδ1' (show 1 ≤ 3 by decide)
        have : C50 * δ_hi ^ 5 + C52 * δ_hi ^ 3 ≤ (C50 + C52) * δ_hi := by nlinarith
        exact (add_le_add h0 h2).trans (this.trans (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) hδ_hi_pos.le))
      rw [Fin.sum_univ_six, Fin.sum_univ_three]
      simp only [Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 6).val = 3 from rfl,
        show (4 : Fin 6).val = 4 from rfl, show (5 : Fin 6).val = 5 from rfl,
        show (0 ≤ 2) = True by decide, show (1 ≤ 2) = True by decide, show (2 ≤ 2) = True by decide,
        show (3 ≤ 2) = False by decide, show (4 ≤ 2) = False by decide, show (5 ≤ 2) = False by decide,
        ↓reduceIte]
      have h0 : |Δ i 0| * (|bumpEven (θ i) 0 δ_lo (direction t)| + |iteratedDeriv 2 (bumpEven (θ i) 0 δ_lo ∘ direction) t|) ≤
          margin / (4 * S_lo) * Mlo i 0 := hlo_k 0
      have h1 : |Δ i 1| * (|bumpEven (θ i) 1 δ_lo (direction t)| + |iteratedDeriv 2 (bumpEven (θ i) 1 δ_lo ∘ direction) t|) ≤
          margin / (4 * S_lo) * Mlo i 1 := hlo_k 1
      have h2 : |Δ i 2| * (|bumpEven (θ i) 2 δ_lo (direction t)| + |iteratedDeriv 2 (bumpEven (θ i) 2 δ_lo ∘ direction) t|) ≤
          margin / (4 * S_lo) * Mlo i 2 := hlo_k 2
      have h3 := mul_le_mul_of_nonneg_left hhi3 (abs_nonneg (Δ i 3))
      have h4 := mul_le_mul_of_nonneg_left hhi4 (abs_nonneg (Δ i 4))
      have h5 := mul_le_mul_of_nonneg_left hhi5 (abs_nonneg (Δ i 5))
      linarith
    have hsum_bd := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hsplit i
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum_bd
    have hlo_tot : margin / (4 * S_lo) * S_lo = margin / 4 := by field_simp [hS_lo_pos.ne']
    have hhi_tot : C_hi * δ_hi * A_hi ≤ margin / 4 := by
      have hδ_bd : δ_hi ≤ margin / (4 * C_hi * (A_hi + 1)) := min_le_right _ _
      calc C_hi * δ_hi * A_hi ≤ C_hi * (margin / (4 * C_hi * (A_hi + 1))) * A_hi :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hδ_bd hC_hi_pos.le) hA_hi_nn
        _ = (margin / 4) * (A_hi / (A_hi + 1)) := by field_simp [hC_hi_pos.ne', (show 0 < A_hi + 1 by linarith).ne']
        _ ≤ (margin / 4) * 1 := mul_le_mul_of_nonneg_left ((div_le_one (by linarith)).mpr (by linarith)) (by positivity)
        _ = margin / 4 := mul_one _
    linarith [hsum_bd, hlo_tot, hhi_tot]
  have hh_strong : StrongGauge h := by
    apply strongGauge_of_angular_pos h_hom.posHom h_sm
    · intro t
      have h0 : m₀ ≤ h₀ (direction t) := hlb0 t
      have hp := hpert_bd t
      have h1 : |∑ i : Fin 3, ∑ k : Fin 6, term i k (direction t)| ≤ margin / 2 := by
        linarith [abs_nonneg (iteratedDeriv 2 (fun u => ∑ i : Fin 3, ∑ k : Fin 6, term i k (direction u)) t)]
      have h2 := (abs_le.mp h1).1
      have h3 : margin ≤ m₀ := min_le_left _ _
      dsimp only [h]; linarith
    · intro t
      have hc : mc ≤ h₀ (direction t) + iteratedDeriv 2 (h₀ ∘ direction) t := hlbc t
      have hp := hpert_bd t
      have hd2_add : iteratedDeriv 2 (h ∘ direction) t =
          iteratedDeriv 2 (h₀ ∘ direction) t +
          iteratedDeriv 2 (fun u => ∑ i : Fin 3, ∑ k : Fin 6, term i k (direction u)) t := by
        have heq : h ∘ direction = (h₀ ∘ direction) + (fun u => ∑ i : Fin 3, ∑ k : Fin 6, term i k (direction u)) := rfl
        rw [heq]
        exact iteratedDeriv_add (hsm0.contDiffAt.of_le (by simp))
          ((ContDiff.sum fun i _ => ContDiff.sum fun k _ => hterm_ang_sm i k).contDiffAt.of_le (by simp))
      rw [hd2_add]
      have h3 : margin ≤ mc := min_le_right _ _
      have hab : -(margin / 2) ≤ (∑ i : Fin 3, ∑ k : Fin 6, term i k (direction t)) +
          iteratedDeriv 2 (fun u => ∑ i : Fin 3, ∑ k : Fin 6, term i k (direction u)) t := by
        linarith [neg_abs_le (∑ i : Fin 3, ∑ k : Fin 6, term i k (direction t)),
          neg_abs_le (iteratedDeriv 2 (fun u => ∑ i : Fin 3, ∑ k : Fin 6, term i k (direction u)) t)]
      change h₀ (direction t) + (∑ i : Fin 3, ∑ k : Fin 6, term i k (direction t)) +
        (iteratedDeriv 2 (h₀ ∘ direction) t +
         iteratedDeriv 2 (fun u => ∑ i : Fin 3, ∑ k : Fin 6, term i k (direction u)) t) > 0
      linarith
  refine ⟨h, hh_strong, h_hom, fun i k => ?_⟩
  have hcomp : h ∘ direction = (h₀ ∘ direction) + (fun u => ∑ j : Fin 3, ∑ m : Fin 6, (term j m ∘ direction) u) := rfl
  rw [hcomp, iteratedDeriv_add (hsm0.contDiffAt.of_le (by simp))
    ((ContDiff.sum fun j _ => ContDiff.sum fun m _ => hterm_ang_sm j m).contDiffAt.of_le (by simp))]
  congr 1
  rw [iteratedDeriv_fun_sum (fun j _ => (ContDiff.sum fun m _ => hterm_ang_sm j m).contDiffAt.of_le (by simp))]
  rw [Finset.sum_eq_single i]
  · rw [iteratedDeriv_fun_sum (fun m _ => (hterm_ang_sm i m).contDiffAt.of_le (by simp))]
    rw [Finset.sum_eq_single k]
    · have hδp : 0 < (if k.val ≤ 2 then δ_lo else δ_hi) := by split_ifs <;> assumption
      have hδl : (if k.val ≤ 2 then δ_lo else δ_hi) < 1 / 4 := by split_ifs <;> assumption
      change iteratedDeriv k.val (fun u => Δ i k * (bumpEven (θ i) k.val _ ∘ direction) u) (θ i) = Δ i k
      rw [iteratedDeriv_const_mul_field, bumpEven_iteratedDeriv_self hδp hδl k.val, ite_eq_left rfl, mul_one]
    · intro m _ hmk
      have hδp : 0 < (if m.val ≤ 2 then δ_lo else δ_hi) := by split_ifs <;> assumption
      have hδl : (if m.val ≤ 2 then δ_lo else δ_hi) < 1 / 4 := by split_ifs <;> assumption
      change iteratedDeriv k.val (fun u => Δ i m * (bumpEven (θ i) m.val _ ∘ direction) u) (θ i) = 0
      rw [iteratedDeriv_const_mul_field, bumpEven_iteratedDeriv_self hδp hδl k.val,
        ite_eq_right (fun he => hmk (Fin.ext he.symm)), mul_zero]
    · intro h; exact absurd (Finset.mem_univ k) h
  · intro j _ hji
    rw [iteratedDeriv_fun_sum (fun m _ => (hterm_ang_sm j m).contDiffAt.of_le (by simp))]
    refine Finset.sum_eq_zero fun m _ => ?_
    have hδp : 0 < (if m.val ≤ 2 then δ_lo else δ_hi) := by split_ifs <;> assumption
    have hδle : (if m.val ≤ 2 then δ_lo else δ_hi) ≤ δ_lo := by split_ifs <;> [exact le_rfl; exact hδ_hi_le]
    change iteratedDeriv k.val (fun u => Δ j m * (bumpEven (θ j) m.val _ ∘ direction) u) (θ i) = 0
    rw [iteratedDeriv_const_mul_field,
      (bumpEven_near_other hδp (hsep_δ _ hδle j i hji)).iteratedDeriv_eq k.val,
      iteratedDeriv_const_zero_fun, mul_zero]
  · intro h; exact absurd (Finset.mem_univ i) h

end MinkowskiBilliard.V4
