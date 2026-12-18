module

public import MinkowskiBilliardLean.V4.Order4Reconstruct

/-! Explicit 8-parameter reconstruction for the `h = 3` regime and the complete
countable open `Inputs17` cover `order4_countable_cover` of all `Order4Config`
fifth-order support jets. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff
namespace MinkowskiBilliard.V4

open V3 V3.Planar

/-! ### Part 1: Explicit 8-parameter algebraic reduction in Case `h = 3` -/

def baseH3_X (φ : ℝ) (X2 : P) (j0 : Fin 3) (la lb : ℝ) (p0 : P) (s0 : ℝ) : Idx → P :=
  let Xpos : Fin 3 → P := fun j => if j = 0 then 0 else if j = 1 then direction φ else X2
  let dj : Fin 3 → P := fun j => Xpos (j + 1) - Xpos j
  let lam : Fin 3 → ℝ := fun j =>
    if j = j0 then 1 else if j = j0 + 1 then la else lb
  let U : Fin 3 → P := fun j => (1 / 2 : ℝ) • (lam j • dj j - lam (j + 1) • dj (j + 1) + lam (j + 2) • dj (j + 2))
  let s2 := -s0 * det2 (U 1) (U 0) / det2 (U 1) (U 2)
  let b0 := s0 • rotJ (U 0)
  let b2 := s2 • rotJ (U 2)
  let p2 := p0 + b0
  let p1 := p2 + b2
  fun i => match i with
    | (j, false) => Xpos j
    | (j, true) => if j = 0 then p0 else if j = 1 then p1 else p2

def baseH3_k (b : Axis) (φ : ℝ) (X2 : P) (j0 : Fin 3) (la lb : ℝ) (p0 : P) (s0 : ℝ) : ℝ :=
  let X := baseH3_X φ X2 j0 la lb p0 s0
  let dj : Fin 3 → P := fun j => X (j + 1, false) - X (j, false)
  let lam : Fin 3 → ℝ := fun j =>
    if j = j0 then 1 else if j = j0 + 1 then la else lb
  let U : Fin 3 → P := fun j => (1 / 2 : ℝ) • (lam j • dj j - lam (j + 1) • dj (j + 1) + lam (j + 2) • dj (j + 2))
  let V1 : Fin 3 → P := fun j => (1 / inner ℝ (U j) (rotJ (dj j))) • rotJ (dj j)
  let Q1 : Fin 3 → P := fun j => (-1 / normalCoeff X b (j, false)) • basisVec (!(b (j, false)))
  let CQ : ℝ := ∑ j : Fin 3, inner ℝ (Q1 j) (V1 (j - 1) + V1 j);
  -(lam 0 + lam 1 + lam 2) / CQ

def baseH3_d0 (b : Axis) (X : Idx → P) (i : Idx) : ℝ :=
  -inner ℝ (basisVec (b i)) (X (forward i) - X (back i)) /
    inner ℝ (basisVec (!(b i))) (X (forward i) - X (back i))

def baseH3_d1 (b : Axis) (φ : ℝ) (X2 : P) (j0 : Fin 3) (la lb : ℝ) (p0 : P) (s0 : ℝ) : Idx → ℝ :=
  let X := baseH3_X φ X2 j0 la lb p0 s0
  let dj : Fin 3 → P := fun j => X (j + 1, false) - X (j, false)
  let lam : Fin 3 → ℝ := fun j =>
    if j = j0 then 1 else if j = j0 + 1 then la else lb
  let U : Fin 3 → P := fun j => (1 / 2 : ℝ) • (lam j • dj j - lam (j + 1) • dj (j + 1) + lam (j + 2) • dj (j + 2))
  let V1 : Fin 3 → P := fun j => (1 / inner ℝ (U j) (rotJ (dj j))) • rotJ (dj j)
  let k := baseH3_k b φ X2 j0 la lb p0 s0
  fun i => match i with
    | (j, false) => -k / (normalCoeff X b (j, false) * (axisMap (b (j, false)) (U j)) ^ 2)
    | (j, true) => -k / (normalCoeff X b (j, true) * (axisMap (b (j, true)) (k • V1 j)) ^ 2)

/-- Helper: unit vector in `ℝ²` equals `direction φ` for `φ = Complex.arg ⟨x 0, x 1⟩`. -/
theorem unit_eq_direction {x : P} (hx : ‖x‖ = 1) :
    direction (Complex.arg ⟨x 0, x 1⟩) = x := by
  have hnorm1 : x 0 ^ 2 + x 1 ^ 2 = 1 := by
    rw [EuclideanSpace.norm_eq, Real.sqrt_eq_iff_eq_sq (by positivity) zero_le_one,
      Fin.sum_univ_two] at hx
    simpa [Real.norm_eq_abs, sq_abs] using hx
  let z : ℂ := ⟨x 0, x 1⟩
  have hz : ‖z‖ = 1 := by
    rw [Complex.norm_def, Complex.normSq_apply]
    simpa [z, sq] using congrArg Real.sqrt hnorm1
  have hcos := Complex.cos_arg (x := z) (by intro h; rw [h, norm_zero] at hz; norm_num at hz)
  have hsin := Complex.sin_arg z
  rw [hz, div_one] at hcos hsin
  ext m
  rcases fin2_cases' m with rfl | rfl
  · simpa [direction, z] using hcos
  · simpa [direction, z] using hsin

/-- Exact reconstruction theorem in Case `h = 3`. -/
theorem case_h3_reconstruct {b : Axis} {σ : Fin 3 → Bool} (C : Order4Config b σ)
    (hh3 : ∀ j : Fin 3, lineDet (dDiag C.X b C.d) (eEdge b C.d) (j, true) (j - 1, false) = 0) :
    ∃ (φ : ℝ) (X2 : P) (j0 : Fin 3) (la lb : ℝ) (p0 : P) (s0 : ℝ),
      baseH3_X φ X2 j0 la lb p0 s0 = C.X ∧
      baseH3_d0 b C.X = (fun i => C.d i 0) ∧
      baseH3_d1 b φ X2 j0 la lb p0 s0 = (fun i => C.d i 1) ∧
      (let X := baseH3_X φ X2 j0 la lb p0 s0
       let dj : Fin 3 → P := fun j => X (j + 1, false) - X (j, false)
       let lam : Fin 3 → ℝ := fun j => if j = j0 then 1 else if j = j0 + 1 then la else lb
       let U : Fin 3 → P := fun j => (1 / 2 : ℝ) • (lam j • dj j - lam (j + 1) • dj (j + 1) + lam (j + 2) • dj (j + 2))
       let V1 : Fin 3 → P := fun j => (1 / inner ℝ (U j) (rotJ (dj j))) • rotJ (dj j)
       let Q1 : Fin 3 → P := fun j => (-1 / normalCoeff X b (j, false)) • basisVec (!(b (j, false)))
       let CQ : ℝ := ∑ j : Fin 3, inner ℝ (Q1 j) (V1 (j - 1) + V1 j)
       let k := baseH3_k b φ X2 j0 la lb p0 s0
       det2 (U 1) (U 2) ≠ 0 ∧ (∀ j : Fin 3, inner ℝ (U j) (rotJ (dj j)) ≠ 0) ∧
       CQ ≠ 0 ∧ k ≠ 0 ∧
       (∀ j : Fin 3, axisMap (b (j, false)) (U j) ≠ 0) ∧
       (∀ j : Fin 3, axisMap (b (j, true)) (k • V1 j) ≠ 0)) := by
  let dv := dDiag C.X b C.d; let ev := eEdge b C.d
  let M0 := Moff dv ev 0; let M1 := Moff dv ev 1; let M2 := Moff dv ev 2
  have hM0 : M0 ≠ 0 := C.Moff_ne 0; have hM1 : M1 ≠ 0 := C.Moff_ne 1; have hM2 : M2 ≠ 0 := C.Moff_ne 2
  have hd0 := C.dDiag_true_ne 0; have hd1 := C.dDiag_true_ne 1; have hd2 := C.dDiag_true_ne 2
  have h10 : ((1 : Fin 3) = 0) = False := by decide
  have h20 : ((2 : Fin 3) = 0) = False := by decide
  have h21 : ((2 : Fin 3) = 1) = False := by decide
  let c : Fin 3 → ℝ := fun j => if j = 0 then M0 / M1 else if j = 1 then M0 / M2 else 1
  have hc_ne (j : Fin 3) : c j ≠ 0 := by
    rcases fin3_cases' j with rfl | rfl | rfl
    · exact div_ne_zero hM0 hM1
    · exact div_ne_zero hM0 hM2
    · exact one_ne_zero
  have hsum_y (v : P) : ∑ j : Fin 3, c j * linFormVec dv ev v (j, false) = 0 := by
    simp only [Fin.sum_univ_three, c, linFormVec, linForm, linFormPos, M0, M1, M2, h10, h20, h21, ↓reduceIte]
    field_simp [hM1, hM2]; ring
  let μ : Fin 3 → ℝ := fun j =>
    if j = 0 then -(ev (0, false) / dv (0, true)) / (-M0 / M1)
    else if j = 1 then (linForm dv ev (1, true)).1 / (M0 / M1)
    else (linForm dv ev (2, true)).2 / (M0 / M2)
  have hμ_eq (j : Fin 3) (v : P) :
      linFormVec dv ev v (j, true) = μ j * (c (j - 1) * linFormVec dv ev v (j - 1, false)) := by
    have hop := hh3 j
    change lineDet dv ev (j, true) (j - 1, false) = 0 at hop
    unfold lineDet at hop
    rcases fin3_cases' j with rfl | rfl | rfl
    · have hc2 : c 2 = 1 := by simp [c, h20, h21]
      have hlf2 : linForm dv ev (2, false) = (-(M0 / M1), -(M0 / M2)) := by
        simp [linForm, linFormPos, M0, M1, M2, h20, h21, neg_div]
      have hlf0t : linForm dv ev (0, true) = (-(ev (0, false) / dv (0, true)), -(ev (0, true) / dv (0, true))) := by
        simp [linForm, linFormPos, h10, neg_div]
      rw [show (0 : Fin 3) - 1 = 2 by decide] at hop ⊢
      rw [hlf2, hlf0t] at hop
      have hop' : -(ev (0, false) / dv (0, true)) * -(M0 / M2) - -(ev (0, true) / dv (0, true)) * -(M0 / M1) = 0 := hop
      have hd0' : dv (0, true) ≠ 0 := hd0
      have hcomp2 : -(ev (0, true) / dv (0, true)) = (-(ev (0, false) / dv (0, true)) / (-M0 / M1)) * -(M0 / M2) := by
        have hnum : ev (0, false) * M1 - ev (0, true) * M2 = 0 := by
          field_simp [hM0, hM1, hM2, hd0'] at hop'
          have hm : M0 * (ev (0, false) * M1 - ev (0, true) * M2) = 0 := by linear_combination hop'
          exact (mul_eq_zero.mp hm).resolve_left hM0
        field_simp [hM0, hM1, hM2, hd0']
        linear_combination hnum
      have hcomp1 : -(ev (0, false) / dv (0, true)) = (-(ev (0, false) / dv (0, true)) / (-M0 / M1)) * -(M0 / M1) := by
        field_simp [hM0, hM1, hd0]
      have hμ0 : μ 0 = -(ev (0, false) / dv (0, true)) / (-M0 / M1) := by simp [μ]
      simp only [linFormVec, hlf2, hlf0t, hc2, hμ0, one_mul]
      linear_combination v 0 * hcomp1 + v 1 * hcomp2
    · have hc0 : c 0 = M0 / M1 := by simp [c]
      have hlf0 : linForm dv ev (0, false) = (1, 0) := by simp [linForm, linFormPos]
      rw [show (1 : Fin 3) - 1 = 0 by decide] at hop ⊢
      rw [hlf0] at hop
      have h0 : (linForm dv ev (1, true)).2 = 0 := by simp at hop; exact hop
      have hμ1 : μ 1 = (linForm dv ev (1, true)).1 / (M0 / M1) := by simp [μ, h10]
      simp only [linFormVec, hlf0, hc0, hμ1, h0, zero_mul, add_zero, one_mul]
      field_simp [hM0, hM1]
    · have hc1 : c 1 = M0 / M2 := by simp [c, h10]
      have hlf1 : linForm dv ev (1, false) = (0, 1) := by simp [linForm, linFormPos, h10]
      rw [show (2 : Fin 3) - 1 = 1 by decide] at hop ⊢
      rw [hlf1] at hop
      have h0 : (linForm dv ev (2, true)).1 = 0 := by simp at hop; exact hop
      have hμ2 : μ 2 = (linForm dv ev (2, true)).2 / (M0 / M2) := by simp [μ, h20, h21]
      simp only [linFormVec, hlf1, hc1, hμ2, h0, zero_mul, zero_add, one_mul]
      field_simp [hM0, hM2]
  have hμ_ne (j : Fin 3) : μ j ≠ 0 := by
    intro h0
    rcases C.linForm_ne_zero (j, true) with h1 | h2
    · have := hμ_eq j !₂[1, 0]; rw [h0, zero_mul] at this
      simp only [linFormVec, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, mul_zero, add_zero] at this
      exact h1 this
    · have := hμ_eq j !₂[0, 1]; rw [h0, zero_mul] at this
      simp only [linFormVec, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, mul_zero, zero_add] at this
      exact h2 this
  let U0 : Fin 3 → P := fun j => (c j)⁻¹ • Tvec b C.d (j, false)
  let V0 : Fin 3 → P := fun j => μ j • Tvec b C.d (j, true)
  let dj : Fin 3 → P := fun j => C.X (j + 1, false) - C.X (j, false)
  let bj : Fin 3 → P := fun j => C.X (j - 1, true) - C.X (j, true)
  have hy_eq (A B D : ℝ) (h : ∀ v : P,
      A * (c 0 * linFormVec dv ev v (0, false)) +
      B * (c 1 * linFormVec dv ev v (1, false)) +
      D * (c 2 * linFormVec dv ev v (2, false)) = 0) : A = D ∧ B = D := by
    have h0 := h !₂[1, 0]; have h1 := h !₂[0, 1]
    have hsy0 := hsum_y !₂[1, 0]; have hsy1 := hsum_y !₂[0, 1]
    simp only [Fin.sum_univ_three] at hsy0 hsy1
    have hz0 : linFormVec dv ev !₂[1, 0] (1, false) = 0 := by simp [linFormVec, linForm, linFormPos, h10]
    have hz1 : linFormVec dv ev !₂[0, 1] (0, false) = 0 := by simp [linFormVec, linForm, linFormPos]
    have ho0 : linFormVec dv ev !₂[1, 0] (0, false) = 1 := by simp [linFormVec, linForm, linFormPos]
    have ho1 : linFormVec dv ev !₂[0, 1] (1, false) = 1 := by simp [linFormVec, linForm, linFormPos, h10]
    have h20' : c 2 * linFormVec dv ev !₂[1, 0] (2, false) = -(c 0 * linFormVec dv ev !₂[1, 0] (0, false)) := by
      rw [hz0, mul_zero, add_zero] at hsy0; linarith
    have h21' : c 2 * linFormVec dv ev !₂[0, 1] (2, false) = -(c 1 * linFormVec dv ev !₂[0, 1] (1, false)) := by
      rw [hz1, mul_zero, zero_add] at hsy1; linarith
    rw [hz0, mul_zero, mul_zero, add_zero, h20', ho0, mul_one] at h0
    rw [hz1, mul_zero, mul_zero, zero_add, h21', ho1, mul_one] at h1
    constructor
    · have : (A - D) * c 0 = 0 := by linarith
      linarith [(mul_eq_zero.mp this).resolve_right (hc_ne 0)]
    · have : (B - D) * c 1 = 0 := by linarith
      linarith [(mul_eq_zero.mp this).resolve_right (hc_ne 1)]
  have hcyclic_t (j : Fin 3) :
      μ j ^ 2 * dv (j, true) = -inner ℝ (U0 j) (V0 j) ∧
      inner ℝ (U0 (j + 1)) (V0 j) = -inner ℝ (U0 j) (V0 j) := by
    have hcyc (v : P) := congrFun (linFormVec_cyclic C.dDiag_true_ne C.Moff_ne C.rank1 v) (j, true)
    have heq (v : P) :
        (μ j ^ 2 * dv (j, true)) * (c (j - 1) * linFormVec dv ev v (j - 1, false)) +
        (-inner ℝ (U0 j) (V0 j)) * (c j * linFormVec dv ev v (j, false)) +
        (inner ℝ (U0 (j + 1)) (V0 j)) * (c (j + 1) * linFormVec dv ev v (j + 1, false)) = 0 := by
      have hv := hcyc v
      simp only [cyclic, forward, back, ↓reduceIte, Pi.zero_apply] at hv
      change dv (j, true) * linFormVec dv ev v (j, true) + ev (j, true) * linFormVec dv ev v (j + 1, false) +
        ev (j, false) * linFormVec dv ev v (j, false) = 0 at hv
      rw [hμ_eq j v] at hv
      have h1 : inner ℝ (U0 j) (V0 j) = -((c j)⁻¹ * μ j * ev (j, false)) := by
        simp only [U0, V0, ev, eEdge, forward, sign, Bool.false_eq_true, ↓reduceIte,
          real_inner_smul_left, real_inner_smul_right]; ring
      have h2 : inner ℝ (U0 (j + 1)) (V0 j) = (c (j + 1))⁻¹ * μ j * ev (j, true) := by
        simp only [U0, V0, ev, eEdge, forward, sign, ↓reduceIte, real_inner_smul_left,
          real_inner_smul_right, real_inner_comm (Tvec b C.d (j + 1, false))]; ring
      rw [h1, h2]
      have hcj := hc_ne j; have hcj1 := hc_ne (j + 1)
      have hmul := congrArg (· * μ j) hv; rw [zero_mul] at hmul
      field_simp [hcj, hcj1]; linarith
    rcases fin3_cases' j with rfl | rfl | rfl
    · have h' := hy_eq (-inner ℝ (U0 0) (V0 0)) (inner ℝ (U0 1) (V0 0)) (μ 0 ^ 2 * dv (0, true))
        (fun v => by have := heq v; simp only [show (0 : Fin 3) - 1 = 2 by decide,
          show (0 : Fin 3) + 1 = 1 by decide] at this; linarith)
      exact ⟨h'.1.symm, h'.2.trans h'.1.symm⟩
    · have h' := hy_eq (μ 1 ^ 2 * dv (1, true)) (-inner ℝ (U0 1) (V0 1)) (inner ℝ (U0 2) (V0 1))
        (fun v => by have := heq v; simp only [show (1 : Fin 3) - 1 = 0 by decide,
          show (1 : Fin 3) + 1 = 2 by decide] at this; linarith)
      exact ⟨h'.1.trans h'.2.symm, h'.2.symm⟩
    · have h' := hy_eq (inner ℝ (U0 0) (V0 2)) (μ 2 ^ 2 * dv (2, true)) (-inner ℝ (U0 2) (V0 2))
        (fun v => by have := heq v; simp only [show (2 : Fin 3) - 1 = 1 by decide,
          show (2 : Fin 3) + 1 = 0 by decide] at this; linarith)
      exact ⟨h'.2, h'.1⟩
  have hcyclic_f (j : Fin 3) :
      (c j)⁻¹ ^ 2 * dv (j, false) = -inner ℝ (U0 j) (V0 j) ∧
      inner ℝ (U0 j) (V0 (j - 1)) = -inner ℝ (U0 j) (V0 j) := by
    have hcyc (v : P) := congrFun (linFormVec_cyclic C.dDiag_true_ne C.Moff_ne C.rank1 v) (j, false)
    have heq (v : P) :
        ((c j)⁻¹ ^ 2 * dv (j, false)) * (c j * linFormVec dv ev v (j, false)) +
        (-inner ℝ (U0 j) (V0 j)) * (c (j - 1) * linFormVec dv ev v (j - 1, false)) +
        (inner ℝ (U0 j) (V0 (j - 1))) * (c (j + 1) * linFormVec dv ev v (j + 1, false)) = 0 := by
      have hv := hcyc v
      simp only [cyclic, forward, back, Bool.false_eq_true, ↓reduceIte, Pi.zero_apply] at hv
      change dv (j, false) * linFormVec dv ev v (j, false) + ev (j, false) * linFormVec dv ev v (j, true) +
        ev (j - 1, true) * linFormVec dv ev v (j - 1, true) = 0 at hv
      rw [hμ_eq j v, hμ_eq (j - 1) v,
        show j - 1 - 1 = j + 1 by rcases fin3_cases' j with rfl | rfl | rfl <;> decide] at hv
      have h1 : inner ℝ (U0 j) (V0 j) = -((c j)⁻¹ * μ j * ev (j, false)) := by
        simp only [U0, V0, ev, eEdge, forward, sign, Bool.false_eq_true, ↓reduceIte,
          real_inner_smul_left, real_inner_smul_right]; ring
      have h2 : inner ℝ (U0 j) (V0 (j - 1)) = (c j)⁻¹ * μ (j - 1) * ev (j - 1, true) := by
        simp only [U0, V0, ev, eEdge, forward, sign, ↓reduceIte, real_inner_smul_left,
          real_inner_smul_right, show (j - 1) + 1 = j from sub_add_cancel j 1,
          real_inner_comm (Tvec b C.d (j, false))]; ring
      rw [h1, h2]
      have hcj := hc_ne j
      have hmul := congrArg (· * (c j)⁻¹) hv; rw [zero_mul] at hmul
      field_simp [hcj]; linarith
    rcases fin3_cases' j with rfl | rfl | rfl
    · have h' := hy_eq ((c 0)⁻¹ ^ 2 * dv (0, false)) (inner ℝ (U0 0) (V0 2)) (-inner ℝ (U0 0) (V0 0))
        (fun v => by have := heq v; simp only [show (0 : Fin 3) - 1 = 2 by decide,
          show (0 : Fin 3) + 1 = 1 by decide] at this; linarith)
      exact ⟨h'.1, h'.2⟩
    · have h' := hy_eq (-inner ℝ (U0 1) (V0 1)) ((c 1)⁻¹ ^ 2 * dv (1, false)) (inner ℝ (U0 1) (V0 0))
        (fun v => by have := heq v; simp only [show (1 : Fin 3) - 1 = 0 by decide,
          show (1 : Fin 3) + 1 = 2 by decide] at this; linarith)
      exact ⟨h'.2.trans h'.1.symm, h'.1.symm⟩
    · have h' := hy_eq (inner ℝ (U0 2) (V0 1)) (-inner ℝ (U0 2) (V0 2)) ((c 2)⁻¹ ^ 2 * dv (2, false))
        (fun v => by have := heq v; simp only [show (2 : Fin 3) - 1 = 1 by decide,
          show (2 : Fin 3) + 1 = 0 by decide] at this; linarith)
      exact ⟨h'.2.symm, h'.1.trans h'.2.symm⟩
  let k0 : ℝ := inner ℝ (U0 0) (V0 0)
  have hk0_eq (j : Fin 3) : inner ℝ (U0 j) (V0 j) = k0 := by
    have h01 : inner ℝ (U0 1) (V0 1) = inner ℝ (U0 0) (V0 0) := by
      have a := (hcyclic_t 0).2; have b' := (hcyclic_f 1).2
      simp only [show (0 : Fin 3) + 1 = 1 by decide, show (1 : Fin 3) - 1 = 0 by decide] at a b'
      linarith
    have h12 : inner ℝ (U0 2) (V0 2) = inner ℝ (U0 1) (V0 1) := by
      have a := (hcyclic_t 1).2; have b' := (hcyclic_f 2).2
      simp only [show (1 : Fin 3) + 1 = 2 by decide, show (2 : Fin 3) - 1 = 1 by decide] at a b'
      linarith
    rcases fin3_cases' j with rfl | rfl | rfl <;> linarith
  have hk0_pos : 0 < k0 := by
    have h := (hcyclic_t 0).1
    have hmul : μ 0 ^ 2 * dv (0, true) < 0 := mul_neg_of_pos_of_neg (sq_pos_of_ne_zero (hμ_ne 0)) (C.curv_true 0)
    dsimp only [k0]; linarith
  have hU_orth (j : Fin 3) : inner ℝ (U0 j) (bj j) = 0 := by
    have hr := C.row0_eq (j, false)
    unfold row0 forward back sign at hr; simp only [Bool.false_eq_true, ↓reduceIte, neg_one_mul] at hr
    have h1 : inner ℝ (Tvec b C.d (j, false)) (bj j) = 0 := by
      dsimp only [bj]; rw [← neg_sub (C.X (j, true)), inner_neg_right]; linarith
    simp only [U0, real_inner_smul_left, h1, mul_zero]
  have hV_orth (j : Fin 3) : inner ℝ (V0 j) (dj j) = 0 := by
    have hr := C.row0_eq (j, true)
    unfold row0 forward back sign at hr; simp only [↓reduceIte, one_mul] at hr
    change inner ℝ (Tvec b C.d (j, true)) (dj j) = 0 at hr
    simp only [V0, real_inner_smul_left, hr, mul_zero]
  have hdj_ne (j : Fin 3) : dj j ≠ 0 := fun h0 => by
    have hs : inner ℝ (dj j) (bj j) < 0 := (C.signs j).1
    rw [h0, inner_zero_left] at hs; exact lt_irrefl 0 hs
  have hbj_ne (j : Fin 3) : bj j ≠ 0 := fun h0 => by
    have hs : inner ℝ (dj j) (bj j) < 0 := (C.signs j).1
    rw [h0, inner_zero_right] at hs; exact lt_irrefl 0 hs
  have hV_ne (j : Fin 3) : V0 j ≠ 0 := fun h0 => by
    have := hk0_eq j; rw [h0, inner_zero_right] at this; linarith
  have hlam0_ex (j : Fin 3) : ∃ l : ℝ, U0 j + U0 (j + 1) = l • dj j := by
    have h0 : inner ℝ (U0 j + U0 (j + 1)) (V0 j) = 0 := by
      rw [inner_add_left, (hcyclic_t j).2]; ring
    obtain ⟨a1, ha1⟩ := eq_smul_rotJ_of_inner_zero (hV_orth j) (hdj_ne j)
    have ha1_ne : a1 ≠ 0 := fun h => hV_ne j (by rw [ha1, h, zero_smul])
    have h1 : inner ℝ (U0 j + U0 (j + 1)) (rotJ (dj j)) = 0 := by
      rw [ha1, real_inner_smul_right] at h0
      exact (mul_eq_zero.mp h0).resolve_left ha1_ne
    have hrot_ne : rotJ (dj j) ≠ 0 := fun h => hdj_ne j (by
      ext m; rcases fin2_cases' m with rfl | rfl
      · simpa [rotJ] using congrArg (fun w : P => w 1) h
      · simpa [rotJ] using neg_eq_zero.mp (congrArg (fun w : P => w 0) h))
    obtain ⟨c1, hc1⟩ := eq_smul_rotJ_of_inner_zero h1 hrot_ne
    refine ⟨-c1, ?_⟩
    rw [hc1]; ext m; rcases fin2_cases' m with rfl | rfl <;> simp [rotJ]
  choose lam0 hlam0 using hlam0_ex
  have hU_rot (j : Fin 3) : ∃ w : ℝ, U0 j = w • rotJ (bj j) :=
    eq_smul_rotJ_of_inner_zero (hU_orth j) (hbj_ne j)
  choose w0 hw0 using hU_rot
  have hV_rot (j : Fin 3) : ∃ m : ℝ, V0 j = m • rotJ (dj j) :=
    eq_smul_rotJ_of_inner_zero (hV_orth j) (hdj_ne j)
  choose m0 hm0 using hV_rot
  have hdet_dj_U (j : Fin 3) : det2 (dj j) (U0 j) = w0 j * inner ℝ (dj j) (bj j) := by
    rw [hw0 j, det2_smul_right, det2_rotJ_right]
  have hdet_same_sign : (∀ j : Fin 3, 0 < det2 (dj j) (U0 j)) ∨ (∀ j : Fin 3, det2 (dj j) (U0 j) < 0) := by
    have hprod (j : Fin 3) : 0 < w0 j * w0 (j + 1) := by
      have ha : inner ℝ (U0 j) (V0 j) = k0 := hk0_eq j
      have hb : inner ℝ (U0 (j + 1)) (V0 j) = -k0 := by rw [(hcyclic_t j).2, hk0_eq j]
      have hinner_rot (u v : P) : inner ℝ (rotJ u) (rotJ v) = inner ℝ u v := by
        simp [rotJ, PiLp.inner_apply, Fin.sum_univ_two]; ring
      rw [hw0 j, hm0 j, real_inner_smul_left, real_inner_smul_right, hinner_rot] at ha
      rw [hw0 (j + 1), hm0 j, real_inner_smul_left, real_inner_smul_right, hinner_rot] at hb
      have hmul : (w0 j * w0 (j + 1)) * (m0 j ^ 2 * inner ℝ (bj j) (dj j) * inner ℝ (bj (j + 1)) (dj j)) = -(k0 ^ 2) := by
        linear_combination (w0 (j + 1) * m0 j * inner ℝ (bj (j + 1)) (dj j)) * ha + k0 * hb
      have hs1 : inner ℝ (bj j) (dj j) < 0 := by rw [real_inner_comm]; exact (C.signs j).1
      have hs2 : 0 < inner ℝ (bj (j + 1)) (dj j) := by
        rw [real_inner_comm]; simpa [bj, dj] using (C.signs j).2
      have hm_ne : m0 j ≠ 0 := fun h => hV_ne j (by rw [hm0 j, h, zero_smul])
      have hfac_neg : m0 j ^ 2 * inner ℝ (bj j) (dj j) * inner ℝ (bj (j + 1)) (dj j) < 0 :=
        mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (sq_pos_of_ne_zero hm_ne) hs1) hs2
      have hk_neg : -(k0 ^ 2) < 0 := neg_lt_zero.mpr (sq_pos_of_pos hk0_pos)
      nlinarith
    have hw0_ne : w0 0 ≠ 0 := fun h => by have := hprod 0; rw [h, zero_mul] at this; exact lt_irrefl 0 this
    rcases lt_or_gt_of_ne hw0_ne with hneg | hpos
    · left; intro j
      have hwj : w0 j < 0 := by
        have h01 := hprod 0; have h12 := hprod 1
        simp only [show (0 : Fin 3) + 1 = 1 by decide, show (1 : Fin 3) + 1 = 2 by decide] at h01 h12
        rcases fin3_cases' j with rfl | rfl | rfl <;> nlinarith
      rw [hdet_dj_U j]; exact mul_pos_of_neg_of_neg hwj (C.signs j).1
    · right; intro j
      have hwj : 0 < w0 j := by
        have h01 := hprod 0; have h12 := hprod 1
        simp only [show (0 : Fin 3) + 1 = 1 by decide, show (1 : Fin 3) + 1 = 2 by decide] at h01 h12
        rcases fin3_cases' j with rfl | rfl | rfl <;> nlinarith
      rw [hdet_dj_U j]; exact mul_neg_of_pos_of_neg hwj (C.signs j).1
  have hd_sum : dj 0 + dj 1 + dj 2 = 0 := by
    simp only [dj, show (0 : Fin 3) + 1 = 1 by decide, show (1 : Fin 3) + 1 = 2 by decide,
      show (2 : Fin 3) + 1 = 0 by decide]; abel
  have hdet_cyc (j : Fin 3) : det2 (dj j) (dj (j + 1)) = det2 (dj 0) (dj 1) := by
    have h2 : dj 2 = -(dj 0 + dj 1) := eq_neg_of_add_eq_zero_right hd_sum
    rcases fin3_cases' j with rfl | rfl | rfl
    · rfl
    · simp only [show (1 : Fin 3) + 1 = 2 by decide, h2, det2, PiLp.neg_apply, PiLp.add_apply]; ring
    · simp only [show (2 : Fin 3) + 1 = 0 by decide, h2, det2, PiLp.neg_apply, PiLp.add_apply]; ring
  have hU_sol (j : Fin 3) :
      U0 j = (1 / 2 : ℝ) • (lam0 j • dj j - lam0 (j + 1) • dj (j + 1) + lam0 (j + 2) • dj (j + 2)) := by
    have h0 := hlam0 j; have h1 := hlam0 (j + 1); have h2 := hlam0 (j + 2)
    have hj3 : j + 2 + 1 = j := by rcases fin3_cases' j with rfl | rfl | rfl <;> decide
    have hj2 : j + 1 + 1 = j + 2 := by rcases fin3_cases' j with rfl | rfl | rfl <;> decide
    rw [hj2] at h1; rw [hj3] at h2
    ext m
    have e0 := congrArg (fun w : P => w m) h0
    have e1 := congrArg (fun w : P => w m) h1
    have e2 := congrArg (fun w : P => w m) h2
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at e0 e1 e2 ⊢
    linarith
  have hdet_lam (j : Fin 3) :
      2 * det2 (dj j) (U0 j) = -(lam0 (j + 1) + lam0 (j + 2)) * det2 (dj 0) (dj 1) := by
    rw [hU_sol j, det2_smul_right]
    have hsub : det2 (dj j) (lam0 j • dj j - lam0 (j + 1) • dj (j + 1) + lam0 (j + 2) • dj (j + 2)) =
        -lam0 (j + 1) * det2 (dj j) (dj (j + 1)) + lam0 (j + 2) * det2 (dj j) (dj (j + 2)) := by
      simp only [sub_eq_add_neg, det2_add_right, det2_smul_right, det2_self, mul_zero, zero_add]
      have : det2 (dj j) (-(lam0 (j + 1) • dj (j + 1))) = -lam0 (j + 1) * det2 (dj j) (dj (j + 1)) := by
        simp [det2]; ring
      rw [this]
    have hj2 : det2 (dj j) (dj (j + 2)) = -det2 (dj 0) (dj 1) := by
      have hj3 : j + 2 + 1 = j := by rcases fin3_cases' j with rfl | rfl | rfl <;> decide
      calc det2 (dj j) (dj (j + 2)) = -det2 (dj (j + 2)) (dj j) := det2_antisymm _ _
        _ = -det2 (dj (j + 2)) (dj (j + 2 + 1)) := by rw [hj3]
        _ = -det2 (dj 0) (dj 1) := by rw [hdet_cyc (j + 2)]
    rw [hsub, hdet_cyc j, hj2]; ring
  have hsum_lam0_ne : lam0 0 + lam0 1 + lam0 2 ≠ 0 := by
    have h0 := hdet_lam 0; have h1 := hdet_lam 1; have h2 := hdet_lam 2
    simp only [show (0 : Fin 3) + 1 = 1 by decide, show (0 : Fin 3) + 2 = 2 by decide,
      show (1 : Fin 3) + 1 = 2 by decide, show (1 : Fin 3) + 2 = 0 by decide,
      show (2 : Fin 3) + 1 = 0 by decide, show (2 : Fin 3) + 2 = 1 by decide] at h0 h1 h2
    have hadd : 2 * (det2 (dj 0) (U0 0) + det2 (dj 1) (U0 1) + det2 (dj 2) (U0 2)) =
        -2 * (lam0 0 + lam0 1 + lam0 2) * det2 (dj 0) (dj 1) := by linarith
    intro h0_sum
    rw [h0_sum, mul_zero, zero_mul] at hadd
    rcases hdet_same_sign with hpos | hneg
    · linarith [hpos 0, hpos 1, hpos 2]
    · linarith [hneg 0, hneg 1, hneg 2]
  have hex_j0 : ∃ j0 : Fin 3, lam0 j0 ≠ 0 := by
    by_contra h; push Not at h
    exact hsum_lam0_ne (by rw [h 0, h 1, h 2]; ring)
  obtain ⟨j0, hj0⟩ := hex_j0
  let t : ℝ := (lam0 j0)⁻¹
  have ht_ne : t ≠ 0 := inv_ne_zero hj0
  let lam : Fin 3 → ℝ := fun j => t * lam0 j
  let U : Fin 3 → P := fun j => t • U0 j
  let V : Fin 3 → P := fun j => t • V0 j
  let k : ℝ := t ^ 2 * k0
  have hk_ne : k ≠ 0 := mul_ne_zero (pow_ne_zero 2 ht_ne) hk0_pos.ne'
  have hlam_j0 : lam j0 = 1 := inv_mul_cancel₀ hj0
  let φ : ℝ := Complex.arg ⟨C.X (1, false) 0, C.X (1, false) 1⟩
  have hdir_φ : direction φ = C.X (1, false) := unit_eq_direction C.pos1
  have hU_eq (j : Fin 3) :
      U j = (1 / 2 : ℝ) • (lam j • dj j - lam (j + 1) • dj (j + 1) + lam (j + 2) • dj (j + 2)) := by
    dsimp only [U, lam]; rw [hU_sol j]; module
  have hs_ex (j : Fin 3) : ∃ s : ℝ, bj j = s • rotJ (U j) := by
    have hUj_ne : U j ≠ 0 := fun h => hk_ne (by
      have : inner ℝ (U j) (V j) = k := by
        simp only [U, V, real_inner_smul_left, real_inner_smul_right, hk0_eq j, k]; ring
      rw [h, inner_zero_left] at this; exact this.symm)
    have hUo : inner ℝ (bj j) (U j) = 0 := by
      rw [real_inner_comm]; simp only [U, real_inner_smul_left, hU_orth j, mul_zero]
    exact eq_smul_rotJ_of_inner_zero hUo hUj_ne
  choose sj hsj using hs_ex
  have hdet_U12_ne : det2 (U 1) (U 2) ≠ 0 := by
    have hmb : det2 (bj 0) (bj 1) ≠ 0 := by
      simpa [bj, show (0 : Fin 3) - 1 = 2 by decide, show (1 : Fin 3) - 1 = 0 by decide] using C.mom_nondeg
    have hb_sum : bj 0 + bj 1 + bj 2 = 0 := by
      simp only [bj, show (0 : Fin 3) - 1 = 2 by decide, show (1 : Fin 3) - 1 = 0 by decide,
        show (2 : Fin 3) - 1 = 1 by decide]; abel
    have hmb12 : det2 (bj 1) (bj 2) ≠ 0 := by
      have h2 : bj 2 = -(bj 0 + bj 1) := eq_neg_of_add_eq_zero_right hb_sum
      rw [h2]; intro h; apply hmb
      simp only [det2, PiLp.neg_apply, PiLp.add_apply] at h ⊢; linarith
    rw [hsj 1, hsj 2, det2_smul_left, det2_smul_right] at hmb12
    have hrot_det (u v : P) : det2 (rotJ u) (rotJ v) = det2 u v := by simp [det2, rotJ]; ring
    rw [hrot_det] at hmb12
    exact right_ne_zero_of_mul (right_ne_zero_of_mul hmb12)
  have hs_rel : sj 0 • U 0 + sj 1 • U 1 + sj 2 • U 2 = 0 := by
    have hb_sum : bj 0 + bj 1 + bj 2 = 0 := by
      simp only [bj, show (0 : Fin 3) - 1 = 2 by decide, show (1 : Fin 3) - 1 = 0 by decide,
        show (2 : Fin 3) - 1 = 1 by decide]; abel
    rw [hsj 0, hsj 1, hsj 2] at hb_sum
    ext m; rcases fin2_cases' m with rfl | rfl
    · have := congrArg (fun w : P => w 1) hb_sum; simpa [rotJ] using this
    · have := congrArg (fun w : P => w 0) hb_sum; simp [rotJ] at this ⊢; linarith
  have hs2_eq : sj 2 = -sj 0 * det2 (U 1) (U 0) / det2 (U 1) (U 2) := by
    have h := congrArg (fun w => det2 (U 1) w) hs_rel
    have h1 : det2 (U 1) (sj 0 • U 0 + sj 1 • U 1 + sj 2 • U 2) =
        sj 0 * det2 (U 1) (U 0) + sj 2 * det2 (U 1) (U 2) := by
      simp only [det2_add_right]
      rw [det2_smul_right (c := sj 0) (u := U 1) (v := U 0),
        det2_smul_right (c := sj 1) (u := U 1) (v := U 1),
        det2_smul_right (c := sj 2) (u := U 1) (v := U 2), det2_self, mul_zero, add_zero]
    rw [h1] at h
    have hz : det2 (U 1) 0 = 0 := by simp [det2]
    rw [hz] at h
    field_simp [hdet_U12_ne]; linarith
  have hlam_eq (j : Fin 3) : (if j = j0 then (1 : ℝ) else if j = j0 + 1 then lam (j0 + 1) else lam (j0 + 2)) = lam j := by
    rcases fin3_cases' j0 with rfl | rfl | rfl <;> rcases fin3_cases' j with rfl | rfl | rfl <;>
      simp [hlam_j0]
  have hXpos_eq (j : Fin 3) : (if j = 0 then (0 : P) else if j = 1 then direction φ else C.X (2, false)) = C.X (j, false) := by
    rcases fin3_cases' j with rfl | rfl | rfl
    · simpa using C.pos0.symm
    · simpa [h10] using hdir_φ
    · simp [h20, h21]
  have hX_rec : baseH3_X φ (C.X (2, false)) j0 (lam (j0 + 1)) (lam (j0 + 2)) (C.X (0, true)) (sj 0) = C.X := by
    have hU_fun : (fun j : Fin 3 => (1 / 2 : ℝ) •
        ((if j = j0 then (1 : ℝ) else if j = j0 + 1 then lam (j0 + 1) else lam (j0 + 2)) •
          ((if j + 1 = 0 then (0 : P) else if j + 1 = 1 then direction φ else C.X (2, false)) -
           (if j = 0 then (0 : P) else if j = 1 then direction φ else C.X (2, false))) -
         (if j + 1 = j0 then (1 : ℝ) else if j + 1 = j0 + 1 then lam (j0 + 1) else lam (j0 + 2)) •
          ((if j + 1 + 1 = 0 then (0 : P) else if j + 1 + 1 = 1 then direction φ else C.X (2, false)) -
           (if j + 1 = 0 then (0 : P) else if j + 1 = 1 then direction φ else C.X (2, false))) +
         (if j + 2 = j0 then (1 : ℝ) else if j + 2 = j0 + 1 then lam (j0 + 1) else lam (j0 + 2)) •
          ((if j + 2 + 1 = 0 then (0 : P) else if j + 2 + 1 = 1 then direction φ else C.X (2, false)) -
           (if j + 2 = 0 then (0 : P) else if j + 2 = 1 then direction φ else C.X (2, false))))) = U := by
      funext j
      rw [hlam_eq j, hlam_eq (j + 1), hlam_eq (j + 2), hXpos_eq (j + 1), hXpos_eq j,
        hXpos_eq (j + 1 + 1), hXpos_eq (j + 2 + 1), hXpos_eq (j + 2)]
      exact (hU_eq j).symm
    funext ⟨j, m⟩
    unfold baseH3_X
    dsimp only
    cases m with
    | false => exact hXpos_eq j
    | true =>
      have hX_helper (u0 u1 u2 : P) (h0 : u0 = U 0) (h1 : u1 = U 1) (h2 : u2 = U 2) :
          (if j = 0 then C.X (0, true)
           else if j = 1 then C.X (0, true) + sj 0 • rotJ u0 +
             (-sj 0 * det2 u1 u0 / det2 u1 u2) • rotJ u2
           else C.X (0, true) + sj 0 • rotJ u0) = C.X (j, true) := by
        subst h0; subst h1; subst h2
        rw [← hs2_eq, ← hsj 0, ← hsj 2]
        rcases fin3_cases' j with rfl | rfl | rfl
        · rfl
        · simp only [h10, ↓reduceIte, bj, show (0 : Fin 3) - 1 = 2 by decide, show (2 : Fin 3) - 1 = 1 by decide]; abel
        · simp only [h20, h21, ↓reduceIte, bj, show (0 : Fin 3) - 1 = 2 by decide]; abel
      exact hX_helper _ _ _ (congrFun hU_fun 0) (congrFun hU_fun 1) (congrFun hU_fun 2)
  have hU_dot_Jdj (j : Fin 3) : inner ℝ (U j) (rotJ (dj j)) ≠ 0 := by
    rw [inner_rotJ_eq_det2]; dsimp only [U]; rw [det2_smul_right]
    rcases hdet_same_sign with hpos | hneg
    · exact mul_ne_zero ht_ne (hpos j).ne'
    · exact mul_ne_zero ht_ne (hneg j).ne
  let V1 : Fin 3 → P := fun j => (1 / inner ℝ (U j) (rotJ (dj j))) • rotJ (dj j)
  let Q1 : Fin 3 → P := fun j => (-1 / normalCoeff C.X b (j, false)) • basisVec (!(b (j, false)))
  have hV_eq (j : Fin 3) : V j = k • V1 j := by
    have hV_rot' : V j = (t * m0 j) • rotJ (dj j) := by dsimp only [V]; rw [hm0 j, smul_smul]
    have hdot : inner ℝ (U j) (V j) = k := by
      simp only [U, V, real_inner_smul_left, real_inner_smul_right, hk0_eq j, k]; ring
    rw [hV_rot', real_inner_smul_right] at hdot
    have hcoeff : t * m0 j = k / inner ℝ (U j) (rotJ (dj j)) := by
      field_simp [hU_dot_Jdj j]; linarith
    rw [hV_rot', hcoeff]; dsimp only [V1]; rw [smul_smul]; ring_nf
  let vA : P := !₂[t / c 0, 0]
  let vB : P := !₂[0, t / c 1]
  let vC : P := !₂[t / c 0, -t / c 1]
  have hy_val (v : P) (j : Fin 3) :
      linFormVec dv ev v (j, false) • Tvec b C.d (j, false) = (t⁻¹ * c j * linFormVec dv ev v (j, false)) • U j ∧
      linFormVec dv ev v (j, true) • Tvec b C.d (j, true) = (t⁻¹ * c (j - 1) * linFormVec dv ev v (j - 1, false)) • V j := by
    constructor
    · dsimp only [U, U0]; rw [smul_smul, smul_smul]; congr 1; field_simp [ht_ne, hc_ne j]
    · rw [hμ_eq j v]; dsimp only [V, V0]; rw [smul_smul, smul_smul]; congr 1; field_simp [ht_ne]
  have hR3_eval (v : P) :
      let y : Fin 3 → ℝ := fun j => t⁻¹ * c j * linFormVec dv ev v (j, false)
      (∑ j : Fin 3, normalCoeff C.X b (j, false) * C.d (j, false) 2 * (linFormVec dv ev v (j, false)) ^ 3) +
      (∑ j : Fin 3, normalCoeff C.X b (j, true) * C.d (j, true) 2 * (linFormVec dv ev v (j, true)) ^ 3) +
      3 * (∑ j : Fin 3, y (j - 1) ^ 2 * inner ℝ ((-k / normalCoeff C.X b (j, true)) • basisVec (!(b (j, true))))
          (y (j + 1) • U (j + 1) - y j • U j)) +
      3 * (∑ j : Fin 3, y j ^ 2 * inner ℝ (k • Q1 j) (y (j + 1) • V (j - 1) - y (j - 1) • V j)) = 0 := by
    have h0 := (C.vanish v).1
    dsimp only [R3, γ1] at h0
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at h0
    simp only [Fintype.sum_bool, forward, back, sign, ↓reduceIte, Bool.false_eq_true, one_mul, neg_one_mul] at h0
    have hP_coeff (j : Fin 3) :
        C.d (j, true) 1 * linFormVec dv ev v (j, true) ^ 2 =
        (t⁻¹ * c (j - 1) * linFormVec dv ev v (j - 1, false)) ^ 2 * (-k / normalCoeff C.X b (j, true)) := by
      rw [hμ_eq j v]
      have hdt' : μ j ^ 2 * (normalCoeff C.X b (j, true) * C.d (j, true) 1) = -k0 := by
        have := (hcyclic_t j).1; rw [hk0_eq j] at this; exact this
      have hk_def : k = t ^ 2 * k0 := rfl
      rw [hk_def]
      have hnc := C.normal_ne (j, true)
      field_simp [ht_ne, hnc]
      linear_combination (c (j - 1) ^ 2 * linFormVec dv ev v (j - 1, false) ^ 2) * hdt'
    have hQ_coeff (j : Fin 3) :
        C.d (j, false) 1 * linFormVec dv ev v (j, false) ^ 2 =
        (t⁻¹ * c j * linFormVec dv ev v (j, false)) ^ 2 * (-k / normalCoeff C.X b (j, false)) := by
      have hdf' : (c j)⁻¹ ^ 2 * (normalCoeff C.X b (j, false) * C.d (j, false) 1) = -k0 := by
        have := (hcyclic_f j).1; rw [hk0_eq j] at this; exact this
      have hk_def : k = t ^ 2 * k0 := rfl
      rw [hk_def]
      have hnc := C.normal_ne (j, false)
      have hcj := hc_ne j
      have hdf2 : normalCoeff C.X b (j, false) * C.d (j, false) 1 = -k0 * c j ^ 2 := by
        field_simp [hcj] at hdf' ⊢; linarith
      field_simp [ht_ne, hnc]
      linear_combination (linFormVec dv ev v (j, false) ^ 2) * hdf2
    have hsub_t (j : Fin 3) :
        linFormVec dv ev v (j + 1, false) • Tvec b C.d (j + 1, false) -
        linFormVec dv ev v (j, false) • Tvec b C.d (j, false) =
        (t⁻¹ * c (j + 1) * linFormVec dv ev v (j + 1, false)) • U (j + 1) -
        (t⁻¹ * c j * linFormVec dv ev v (j, false)) • U j := by
      rw [(hy_val v (j + 1)).1, (hy_val v j).1]
    have hsub_f (j : Fin 3) :
        linFormVec dv ev v (j, true) • Tvec b C.d (j, true) -
        linFormVec dv ev v (j - 1, true) • Tvec b C.d (j - 1, true) =
        -((t⁻¹ * c (j + 1) * linFormVec dv ev v (j + 1, false)) • V (j - 1) -
          (t⁻¹ * c (j - 1) * linFormVec dv ev v (j - 1, false)) • V j) := by
      rw [(hy_val v j).2, (hy_val v (j - 1)).2,
        show j - 1 - 1 = j + 1 by rcases fin3_cases' j with rfl | rfl | rfl <;> decide]; abel
    have hsum1 : ∑ j : Fin 3, (C.d (j, true) 1 * linFormVec dv ev v (j, true) ^ 2 *
        inner ℝ (basisVec (!(b (j, true)))) (linFormVec dv ev v (j + 1, false) • Tvec b C.d (j + 1, false) -
          linFormVec dv ev v (j, false) • Tvec b C.d (j, false))) =
        ∑ j : Fin 3, (t⁻¹ * c (j - 1) * linFormVec dv ev v (j - 1, false)) ^ 2 *
          inner ℝ ((-k / normalCoeff C.X b (j, true)) • basisVec (!(b (j, true))))
            ((t⁻¹ * c (j + 1) * linFormVec dv ev v (j + 1, false)) • U (j + 1) -
             (t⁻¹ * c j * linFormVec dv ev v (j, false)) • U j) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hP_coeff j, hsub_t j, real_inner_smul_left]; ring
    have hsum2 : ∑ j : Fin 3, (-(C.d (j, false) 1 * linFormVec dv ev v (j, false) ^ 2) *
        inner ℝ (basisVec (!(b (j, false)))) (linFormVec dv ev v (j, true) • Tvec b C.d (j, true) -
          linFormVec dv ev v (j - 1, true) • Tvec b C.d (j - 1, true))) =
        ∑ j : Fin 3, (t⁻¹ * c j * linFormVec dv ev v (j, false)) ^ 2 *
          inner ℝ (k • Q1 j)
            ((t⁻¹ * c (j + 1) * linFormVec dv ev v (j + 1, false)) • V (j - 1) -
             (t⁻¹ * c (j - 1) * linFormVec dv ev v (j - 1, false)) • V j) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hQ_coeff j, hsub_f j, inner_neg_right]
      simp only [Q1, real_inner_smul_left]; ring
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at h0
    dsimp only; linarith
  have hlf0 (v : P) : linFormVec dv ev v (0, false) = v 0 := by simp [linFormVec, linForm, linFormPos]
  have hlf1 (v : P) : linFormVec dv ev v (1, false) = v 1 := by simp [linFormVec, linForm, linFormPos, h10]
  have hyA : (fun j : Fin 3 => t⁻¹ * c j * linFormVec dv ev vA (j, false)) = ![1, 0, -1] := by
    have hsy := hsum_y vA; simp only [Fin.sum_univ_three, hlf0, hlf1, vA, Matrix.cons_val_zero,
      Matrix.cons_val_one, mul_zero, add_zero] at hsy
    have hc0t : c 0 * (t / c 0) = t := mul_div_cancel₀ t (hc_ne 0)
    funext j; rcases fin3_cases' j with rfl | rfl | rfl
    · rw [hlf0]; simp only [vA, Matrix.cons_val_zero]; rw [mul_assoc, hc0t]; exact inv_mul_cancel₀ ht_ne
    · rw [hlf1]; simp [vA]
    · have h2 : c 2 * linFormVec dv ev vA (2, false) = -t := by linarith
      rw [mul_assoc, h2]; change t⁻¹ * -t = -1; field_simp [ht_ne]
  have hyB : (fun j : Fin 3 => t⁻¹ * c j * linFormVec dv ev vB (j, false)) = ![0, 1, -1] := by
    have hsy := hsum_y vB; simp only [Fin.sum_univ_three, hlf0, hlf1, vB, Matrix.cons_val_zero,
      Matrix.cons_val_one, mul_zero, zero_add] at hsy
    have hc1t : c 1 * (t / c 1) = t := mul_div_cancel₀ t (hc_ne 1)
    funext j; rcases fin3_cases' j with rfl | rfl | rfl
    · rw [hlf0]; simp [vB]
    · rw [hlf1]; change t⁻¹ * c 1 * (t / c 1) = 1; rw [mul_assoc, hc1t]; exact inv_mul_cancel₀ ht_ne
    · have h2 : c 2 * linFormVec dv ev vB (2, false) = -t := by linarith
      rw [mul_assoc, h2]; change t⁻¹ * -t = -1; field_simp [ht_ne]
  have hyC : (fun j : Fin 3 => t⁻¹ * c j * linFormVec dv ev vC (j, false)) = ![1, -1, 0] := by
    have hsy := hsum_y vC; simp only [Fin.sum_univ_three, hlf0, hlf1, vC, Matrix.cons_val_zero,
      Matrix.cons_val_one] at hsy
    have hc0t : c 0 * (t / c 0) = t := mul_div_cancel₀ t (hc_ne 0)
    have hc1t : c 1 * (-t / c 1) = -t := by rw [neg_div, mul_neg, mul_div_cancel₀ t (hc_ne 1)]
    funext j; rcases fin3_cases' j with rfl | rfl | rfl
    · rw [hlf0]; simp only [vC, Matrix.cons_val_zero]; rw [mul_assoc, hc0t]; exact inv_mul_cancel₀ ht_ne
    · rw [hlf1]; change t⁻¹ * c 1 * (-t / c 1) = -1; rw [mul_assoc, hc1t]
      change t⁻¹ * -t = -1; field_simp [ht_ne]
    · have h2 : c 2 * linFormVec dv ev vC (2, false) = 0 := by linarith
      rw [mul_assoc, h2, mul_zero]; rfl
  have hPhi_eq : k * (lam 0 + lam 1 + lam 2) + k ^ 2 * (∑ j : Fin 3, inner ℝ (Q1 j) (V1 (j - 1) + V1 j)) = 0 := by
    have hA := hR3_eval vA; have hB := hR3_eval vB; have hC := hR3_eval vC
    have hΦ_raw : (∑ j : Fin 3, inner ℝ ((-k / normalCoeff C.X b (j, true)) • basisVec (!(b (j, true))))
          (-(U j + U (j + 1)))) +
        (∑ j : Fin 3, inner ℝ (k • Q1 j) (V (j - 1) + V j)) = 0 := by
      have h1 (j : Fin 3) : (linFormVec dv ev vA (j, false)) ^ 3 - (linFormVec dv ev vB (j, false)) ^ 3 -
          (linFormVec dv ev vC (j, false)) ^ 3 = 0 := by
        have ha := congrFun hyA j; have hb := congrFun hyB j; have hc' := congrFun hyC j
        have hinv (v : P) : linFormVec dv ev v (j, false) = t * (c j)⁻¹ * (t⁻¹ * c j * linFormVec dv ev v (j, false)) := by
          field_simp [ht_ne, hc_ne j]
        rw [hinv vA, hinv vB, hinv vC, ha, hb, hc']
        rcases fin3_cases' j with rfl | rfl | rfl <;> (simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]; ring)
      have h2 (j : Fin 3) : (linFormVec dv ev vA (j, true)) ^ 3 - (linFormVec dv ev vB (j, true)) ^ 3 -
          (linFormVec dv ev vC (j, true)) ^ 3 = 0 := by
        rw [hμ_eq j vA, hμ_eq j vB, hμ_eq j vC]
        linear_combination (μ j * c (j - 1)) ^ 3 * h1 (j - 1)
      have hsub : ((∑ j : Fin 3, normalCoeff C.X b (j, false) * C.d (j, false) 2 * (linFormVec dv ev vA (j, false)) ^ 3) +
          (∑ j : Fin 3, normalCoeff C.X b (j, true) * C.d (j, true) 2 * (linFormVec dv ev vA (j, true)) ^ 3)) -
        ((∑ j : Fin 3, normalCoeff C.X b (j, false) * C.d (j, false) 2 * (linFormVec dv ev vB (j, false)) ^ 3) +
          (∑ j : Fin 3, normalCoeff C.X b (j, true) * C.d (j, true) 2 * (linFormVec dv ev vB (j, true)) ^ 3)) -
        ((∑ j : Fin 3, normalCoeff C.X b (j, false) * C.d (j, false) 2 * (linFormVec dv ev vC (j, false)) ^ 3) +
          (∑ j : Fin 3, normalCoeff C.X b (j, true) * C.d (j, true) 2 * (linFormVec dv ev vC (j, true)) ^ 3)) = 0 := by
        simp only [Fin.sum_univ_three]
        linear_combination
          normalCoeff C.X b (0, false) * C.d (0, false) 2 * h1 0 +
          normalCoeff C.X b (1, false) * C.d (1, false) 2 * h1 1 +
          normalCoeff C.X b (2, false) * C.d (2, false) 2 * h1 2 +
          normalCoeff C.X b (0, true) * C.d (0, true) 2 * h2 0 +
          normalCoeff C.X b (1, true) * C.d (1, true) 2 * h2 1 +
          normalCoeff C.X b (2, true) * C.d (2, true) 2 * h2 2
      have hA0 : t⁻¹ * c 0 * linFormVec dv ev vA (0, false) = 1 := by simpa using congrFun hyA 0
      have hA1 : t⁻¹ * c 1 * linFormVec dv ev vA (1, false) = 0 := by simpa using congrFun hyA 1
      have hA2 : t⁻¹ * c 2 * linFormVec dv ev vA (2, false) = -1 := by simpa using congrFun hyA 2
      have hB0 : t⁻¹ * c 0 * linFormVec dv ev vB (0, false) = 0 := by simpa using congrFun hyB 0
      have hB1 : t⁻¹ * c 1 * linFormVec dv ev vB (1, false) = 1 := by simpa using congrFun hyB 1
      have hB2 : t⁻¹ * c 2 * linFormVec dv ev vB (2, false) = -1 := by simpa using congrFun hyB 2
      have hC0 : t⁻¹ * c 0 * linFormVec dv ev vC (0, false) = 1 := by simpa using congrFun hyC 0
      have hC1 : t⁻¹ * c 1 * linFormVec dv ev vC (1, false) = -1 := by simpa using congrFun hyC 1
      have hC2 : t⁻¹ * c 2 * linFormVec dv ev vC (2, false) = 0 := by simpa using congrFun hyC 2
      simp only [Fin.sum_univ_three] at hsub
      have hA' := hA; have hB' := hB; have hC' := hC
      simp only [Fin.sum_univ_three, show (0 : Fin 3) - 1 = 2 by decide, show (1 : Fin 3) - 1 = 0 by decide,
        show (2 : Fin 3) - 1 = 1 by decide, show (0 : Fin 3) + 1 = 1 by decide,
        show (1 : Fin 3) + 1 = 2 by decide, show (2 : Fin 3) + 1 = 0 by decide,
        hA0, hA1, hA2, hB0, hB1, hB2, hC0, hC1, hC2] at hA' hB' hC'
      simp only [Fin.sum_univ_three, show (0 : Fin 3) - 1 = 2 by decide, show (1 : Fin 3) - 1 = 0 by decide,
        show (2 : Fin 3) - 1 = 1 by decide, show (0 : Fin 3) + 1 = 1 by decide,
        show (1 : Fin 3) + 1 = 2 by decide, show (2 : Fin 3) + 1 = 0 by decide,
        inner_neg_right, inner_add_right, inner_sub_right,
        zero_smul, one_smul, neg_smul, inner_zero_right] at hA' hB' hC' ⊢
      norm_num at hA' hB' hC'
      linarith
    have hP_sum : ∑ j : Fin 3, inner ℝ ((-k / normalCoeff C.X b (j, true)) • basisVec (!(b (j, true)))) (-(U j + U (j + 1))) =
        k * (lam 0 + lam 1 + lam 2) := by
      have hterm (j : Fin 3) :
          inner ℝ ((-k / normalCoeff C.X b (j, true)) • basisVec (!(b (j, true)))) (-(U j + U (j + 1))) = k * lam j := by
        have hUU : U j + U (j + 1) = lam j • dj j := by
          dsimp only [U, lam]; rw [← smul_add, hlam0 j, smul_smul]
        rw [hUU, inner_neg_right, real_inner_smul_left, real_inner_smul_right]
        have hnc : normalCoeff C.X b (j, true) = inner ℝ (basisVec (!(b (j, true)))) (dj j) := by
          simp [normalCoeff, sign, forward, back, dj]
        rw [← hnc]; field_simp [C.normal_ne (j, true)]
      simp only [Fin.sum_univ_three, hterm]; ring
    have hQ_sum : ∑ j : Fin 3, inner ℝ (k • Q1 j) (V (j - 1) + V j) =
        k ^ 2 * ∑ j : Fin 3, inner ℝ (Q1 j) (V1 (j - 1) + V1 j) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
      rw [hV_eq (j - 1), hV_eq j, ← smul_add, real_inner_smul_left, real_inner_smul_right]; ring
    rw [hP_sum, hQ_sum] at hΦ_raw
    exact hΦ_raw
  have hsum_lam_ne : lam 0 + lam 1 + lam 2 ≠ 0 := by
    have : lam 0 + lam 1 + lam 2 = t * (lam0 0 + lam0 1 + lam0 2) := by dsimp only [lam]; ring
    rw [this]; exact mul_ne_zero ht_ne hsum_lam0_ne
  let CQ := ∑ j : Fin 3, inner ℝ (Q1 j) (V1 (j - 1) + V1 j)
  have hCQ_ne : CQ ≠ 0 := by
    intro h0; change k * (lam 0 + lam 1 + lam 2) + k ^ 2 * CQ = 0 at hPhi_eq
    rw [h0, mul_zero, add_zero] at hPhi_eq
    exact hsum_lam_ne ((mul_eq_zero.mp hPhi_eq).resolve_left hk_ne)
  have hk_rec : k = -(lam 0 + lam 1 + lam 2) / CQ := by
    change k * (lam 0 + lam 1 + lam 2) + k ^ 2 * CQ = 0 at hPhi_eq
    have h1 : k * ((lam 0 + lam 1 + lam 2) + k * CQ) = 0 := by linarith
    have h2 := (mul_eq_zero.mp h1).resolve_left hk_ne
    field_simp [hCQ_ne]; linarith
  have haxis_U (j : Fin 3) : axisMap (b (j, false)) (U j) = t * (c j)⁻¹ := by
    have h1 : axisMap (b (j, false)) (Tvec b C.d (j, false)) = 1 := by
      cases hb : b (j, false) <;> simp [Tvec, velocity, basisVec, axisMap, hb]
    simp only [U, U0, map_smul, smul_eq_mul, h1, mul_one]
  have haxis_V (j : Fin 3) : axisMap (b (j, true)) (V j) = t * μ j := by
    have h1 : axisMap (b (j, true)) (Tvec b C.d (j, true)) = 1 := by
      cases hb : b (j, true) <;> simp [Tvec, velocity, basisVec, axisMap, hb]
    simp only [V, V0, map_smul, smul_eq_mul, h1, mul_one]
  have hU_match : (fun j : Fin 3 => (1 / 2 : ℝ) •
      (lam j • (C.X (j + 1, false) - C.X (j, false)) -
       lam (j + 1) • (C.X (j + 1 + 1, false) - C.X (j + 1, false)) +
       lam (j + 2) • (C.X (j + 2 + 1, false) - C.X (j + 2, false)))) = U :=
    funext fun j => (hU_eq j).symm
  have hk_eq_base : baseH3_k b φ (C.X (2, false)) j0 (lam (j0 + 1)) (lam (j0 + 2)) (C.X (0, true)) (sj 0) = k := by
    unfold baseH3_k
    dsimp only
    rw [hX_rec]; simp only [hlam_eq]
    have hU_r (r : Fin 3) : (1 / 2 : ℝ) • (lam r • (C.X (r + 1, false) - C.X (r, false)) -
        lam (r + 1) • (C.X (r + 1 + 1, false) - C.X (r + 1, false)) +
        lam (r + 2) • (C.X (r + 2 + 1, false) - C.X (r + 2, false))) = U r := (hU_eq r).symm
    simp only [hU_r]
    exact hk_rec.symm
  refine ⟨φ, C.X (2, false), j0, lam (j0 + 1), lam (j0 + 2), C.X (0, true), sj 0, hX_rec, ?_, ?_, ?_⟩
  · funext i; exact (C.slope_eq i).symm
  · funext ⟨j, m⟩
    unfold baseH3_d1
    dsimp only
    rw [hX_rec, hk_eq_base]; simp only [hlam_eq]
    have hU_r (r : Fin 3) : (1 / 2 : ℝ) • (lam r • (C.X (r + 1, false) - C.X (r, false)) -
        lam (r + 1) • (C.X (r + 1 + 1, false) - C.X (r + 1, false)) +
        lam (r + 2) • (C.X (r + 2 + 1, false) - C.X (r + 2, false))) = U r := (hU_eq r).symm
    cases m with
    | false =>
      simp only [hU_r, haxis_U j]
      have hdf' : (c j)⁻¹ ^ 2 * (normalCoeff C.X b (j, false) * C.d (j, false) 1) = -k0 := by
        have := (hcyclic_f j).1; rw [hk0_eq j] at this; exact this
      have hk_def : k = t ^ 2 * k0 := rfl
      rw [hk_def]
      have hnc := C.normal_ne (j, false); have hcj := hc_ne j
      have hdf2 : normalCoeff C.X b (j, false) * C.d (j, false) 1 = -k0 * c j ^ 2 := by
        field_simp [hcj] at hdf' ⊢; linarith
      field_simp [hnc, ht_ne, hcj]; linarith
    | true =>
      simp only [hU_r]
      change -k / (normalCoeff C.X b (j, true) * (axisMap (b (j, true)) (k • V1 j)) ^ 2) = C.d (j, true) 1
      rw [← hV_eq j, haxis_V j]
      have hdt' : μ j ^ 2 * (normalCoeff C.X b (j, true) * C.d (j, true) 1) = -k0 := by
        have := (hcyclic_t j).1; rw [hk0_eq j] at this; exact this
      have hk_def : k = t ^ 2 * k0 := rfl
      rw [hk_def]
      have hnc := C.normal_ne (j, true); have hμj := hμ_ne j
      field_simp [hnc, ht_ne, hμj]; linarith
  · dsimp only
    rw [hX_rec, hk_eq_base]; simp only [hlam_eq]
    have hU_r (r : Fin 3) : (1 / 2 : ℝ) • (lam r • (C.X (r + 1, false) - C.X (r, false)) -
        lam (r + 1) • (C.X (r + 1 + 1, false) - C.X (r + 1, false)) +
        lam (r + 2) • (C.X (r + 2 + 1, false) - C.X (r + 2, false))) = U r := (hU_eq r).symm
    simp only [hU_r]
    refine ⟨hdet_U12_ne, hU_dot_Jdj, hCQ_ne, hk_ne, fun j => ?_, fun j => ?_⟩
    · rw [haxis_U j]; exact mul_ne_zero ht_ne (inv_ne_zero (hc_ne j))
    · change axisMap (b (j, true)) (k • V1 j) ≠ 0
      rw [← hV_eq j, haxis_V j]; exact mul_ne_zero ht_ne (hμ_ne j)

end MinkowskiBilliard.V4
