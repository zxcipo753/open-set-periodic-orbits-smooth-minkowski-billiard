module

public import MinkowskiBilliardLean.V4.JetAvoidance5
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Algebra.Polynomial.Derivative

/-! Explicit 5th-order reduced-action jet engine for planar periodic triangles:
- Schur complement and rank-1 identity (`schurDiag j = Moff j * Moff (j-1) / Moff (j+1)`),
- Explicit 4×4 Hessian block solver `solveBlock4`,
- Explicit closed-form Taylor formulas for `rhs2`, `rhs3`, `R3`, `R4`, `R5` and linearity in the
  highest jet (`R3_split`, `R4_split`, `R5_split`),
- Connection from `VanishThrough (rows X b ∘ contact f u) 0 4` to `R3 = R4 = R5 = 0`,
- Binary-form Vandermonde column independence (`vandermonde_exists_minor`).
Shared across `V4.Order4Generic`, `V4.SharpOrder4`, `V4.Proposition1`, and `V4.Proposition2`. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function Real
open scoped ContDiff
namespace MinkowskiBilliard.V4

open V3 V3.Planar

/-! ### Part 1: 5th-order jet algebra, Schur complement, and 4×4 block solver -/

/-- Six local graph jets through order 5 (`d i k` represents `f_i^{(k+1)}(0)`). -/
abbrev Jet5 := Idx → Fin 5 → ℝ

/-- Replace the `k`-th derivative entry (`0`-indexed, so order `k+1`) with `0`. -/
def zeroJet (k : Fin 5) (d : Jet5) : Jet5 :=
  fun i m => if m = k then 0 else d i m

/-- Tangent vector `velocity (b i) (d i 0)` along graph `i`. -/
def Tvec (b : Axis) (d : Jet5) (i : Idx) : P := velocity (b i) (d i 0)

/-- Cyclic off-diagonal Hessian entry `sign i * ⟨T_i, T_{forward i}⟩`. -/
def eEdge (b : Axis) (d : Jet5) (i : Idx) : ℝ :=
  sign i * inner ℝ (Tvec b d i) (Tvec b d (forward i))

/-- Cyclic diagonal Hessian entry `normalCoeff X b i * f_i''(0)`. -/
def dDiag (X : Idx → P) (b : Axis) (d : Jet5) (i : Idx) : ℝ :=
  normalCoeff X b i * d i 1

/-- Stationarity residual at `0`: `sign i * ⟨T_i, X_{fwd} - X_{back}⟩`. -/
def row0 (X : Idx → P) (b : Axis) (d : Jet5) (i : Idx) : ℝ :=
  sign i * inner ℝ (Tvec b d i) (X (forward i) - X (back i))

/-- Off-diagonal entry of the `3 × 3` Schur complement (`j ↦ M_{j, j+1}`). -/
def Moff (d_v e_v : Six) (j : Fin 3) : ℝ :=
  -e_v (j, false) * e_v (j, true) / d_v (j, true)

/-- Diagonal entry of the `3 × 3` Schur complement (`j ↦ M_{j, j}`). -/
def schurDiag (d_v e_v : Six) (j : Fin 3) : ℝ :=
  d_v (j, false) - e_v (j, false) ^ 2 / d_v (j, true) - e_v (j - 1, true) ^ 2 / d_v (j - 1, true)

theorem schur_eq_of_cyclic {d_v e_v a : Six} (hd : ∀ j : Fin 3, d_v (j, true) ≠ 0)
    (hc : cyclic d_v e_v a = 0) :
    (∀ j : Fin 3, a (j, true) =
      -(e_v (j, false) * a (j, false) + e_v (j, true) * a (j + 1, false)) / d_v (j, true)) ∧
    ∀ j : Fin 3,
      schurDiag d_v e_v j * a (j, false) + Moff d_v e_v j * a (j + 1, false) +
        Moff d_v e_v (j - 1) * a (j - 1, false) = 0 := by
  have ht : ∀ j : Fin 3, a (j, true) =
      -(e_v (j, false) * a (j, false) + e_v (j, true) * a (j + 1, false)) / d_v (j, true) := by
    intro j
    have h := congrFun hc (j, true)
    simp only [cyclic, forward, back, ↓reduceIte, Pi.zero_apply] at h
    have hdj := hd j
    field_simp [hdj]; linarith
  refine ⟨ht, fun j => ?_⟩
  have h := congrFun hc (j, false)
  simp only [cyclic, forward, back, Bool.false_eq_true, ↓reduceIte, Pi.zero_apply] at h
  rw [ht j, ht (j - 1)] at h
  have hsub : (j - 1) + 1 = j := sub_add_cancel j 1
  rw [hsub] at h
  have h1 := hd j; have h2 := hd (j - 1)
  unfold schurDiag Moff
  field_simp [h1, h2] at h ⊢
  linarith

/-- The 6 linear forms `(α_i, β_i)` (`x_i(v) = α_i v₀ + β_i v₁`) from `d_v, e_v` under rank 1. -/
def linFormPos (d_v e_v : Six) (j : Fin 3) : ℝ × ℝ :=
  if j = 0 then (1, 0)
  else if j = 1 then (0, 1)
  else (-Moff d_v e_v 0 / Moff d_v e_v 1, -Moff d_v e_v 0 / Moff d_v e_v 2)

def linForm (d_v e_v : Six) (i : Idx) : ℝ × ℝ :=
  match i with
  | (j, false) => linFormPos d_v e_v j
  | (j, true) =>
    (-(e_v (j, false) * (linFormPos d_v e_v j).1 + e_v (j, true) * (linFormPos d_v e_v (j + 1)).1) / d_v (j, true),
     -(e_v (j, false) * (linFormPos d_v e_v j).2 + e_v (j, true) * (linFormPos d_v e_v (j + 1)).2) / d_v (j, true))

def linFormVec (d_v e_v : Six) (v : P) : Six :=
  fun i => (linForm d_v e_v i).1 * v 0 + (linForm d_v e_v i).2 * v 1

theorem rank1_of_two_dim_ker {d_v e_v a0 a1 : Six}
    (hd : ∀ j : Fin 3, d_v (j, true) ≠ 0) (he : ∀ i : Idx, e_v i ≠ 0)
    (h0 : cyclic d_v e_v a0 = 0) (h1 : cyclic d_v e_v a1 = 0)
    (ha0 : a0 (0, false) = 1 ∧ a0 (1, false) = 0)
    (ha1 : a1 (0, false) = 0 ∧ a1 (1, false) = 1) :
    (∀ j : Fin 3, schurDiag d_v e_v j = Moff d_v e_v j * Moff d_v e_v (j - 1) / Moff d_v e_v (j + 1)) ∧
    (∀ i : Idx, a0 i = (linForm d_v e_v i).1 ∧ a1 i = (linForm d_v e_v i).2) := by
  have hm_ne (j : Fin 3) : Moff d_v e_v j ≠ 0 := by
    unfold Moff
    exact div_ne_zero (mul_ne_zero (neg_ne_zero.mpr (he _)) (he _)) (hd j)
  have hM0 := hm_ne 0; have hM1 := hm_ne 1; have hM2 := hm_ne 2
  have hf01 : (0 : Fin 3) + 1 = 1 := by decide
  have hf11 : (1 : Fin 3) + 1 = 2 := by decide
  have hf21 : (2 : Fin 3) + 1 = 0 := by decide
  have hf0m : (0 : Fin 3) - 1 = 2 := by decide
  have hf1m : (1 : Fin 3) - 1 = 0 := by decide
  have hf2m : (2 : Fin 3) - 1 = 1 := by decide
  obtain ⟨ht0, hs0⟩ := schur_eq_of_cyclic hd h0
  obtain ⟨ht1, hs1⟩ := schur_eq_of_cyclic hd h1
  have eq01 := hs0 1; rw [hf11, hf1m, ha0.1, ha0.2] at eq01; simp only [mul_zero, zero_add, mul_one] at eq01
  have ha0_2 : a0 (2, false) = -Moff d_v e_v 0 / Moff d_v e_v 1 := by
    field_simp [hM1]; linarith
  have eq00 := hs0 0; rw [hf01, hf0m, ha0.1, ha0.2, ha0_2] at eq00; simp only [mul_one, mul_zero, add_zero] at eq00
  have hS0 : schurDiag d_v e_v 0 = Moff d_v e_v 0 * Moff d_v e_v 2 / Moff d_v e_v 1 := by
    field_simp [hM1] at eq00 ⊢; linarith
  have eq02 := hs0 2; rw [hf21, hf2m, ha0.1, ha0.2, ha0_2] at eq02; simp only [mul_one, mul_zero, add_zero] at eq02
  have hS2 : schurDiag d_v e_v 2 = Moff d_v e_v 2 * Moff d_v e_v 1 / Moff d_v e_v 0 := by
    field_simp [hM0, hM1] at eq02 ⊢; nlinarith
  have eq10 := hs1 0; rw [hf01, hf0m, ha1.1, ha1.2] at eq10; simp only [mul_zero, zero_add, mul_one] at eq10
  have ha1_2 : a1 (2, false) = -Moff d_v e_v 0 / Moff d_v e_v 2 := by
    field_simp [hM2]; linarith
  have eq11 := hs1 1; rw [hf11, hf1m, ha1.1, ha1.2, ha1_2] at eq11; simp only [mul_one, mul_zero, add_zero] at eq11
  have hS1 : schurDiag d_v e_v 1 = Moff d_v e_v 1 * Moff d_v e_v 0 / Moff d_v e_v 2 := by
    field_simp [hM2] at eq11 ⊢; linarith
  refine ⟨fun j => ?_, fun i => ?_⟩
  · fin_cases j
    · simpa [hf01, hf0m] using hS0
    · simpa [hf11, hf1m] using hS1
    · simpa [hf21, hf2m] using hS2
  · rcases i with ⟨j, k⟩
    cases k with
    | false =>
      fin_cases j
      · simpa [linForm, linFormPos] using ⟨ha0.1, ha1.1⟩
      · simpa [linForm, linFormPos] using ⟨ha0.2, ha1.2⟩
      · simpa [linForm, linFormPos] using ⟨ha0_2, ha1_2⟩
    | true =>
      fin_cases j
      · exact ⟨by simpa [linForm, linFormPos, hf01, ha0.1, ha0.2] using ht0 0,
               by simpa [linForm, linFormPos, hf01, ha1.1, ha1.2] using ht1 0⟩
      · exact ⟨by simpa [linForm, linFormPos, hf11, ha0.2, ha0_2] using ht0 1,
               by simpa [linForm, linFormPos, hf11, ha1.2, ha1_2] using ht1 1⟩
      · exact ⟨by simpa [linForm, linFormPos, hf21, ha0_2, ha0.1] using ht0 2,
               by simpa [linForm, linFormPos, hf21, ha1_2, ha1.1] using ht1 2⟩

private theorem fin3_cases (j : Fin 3) : j = 0 ∨ j = 1 ∨ j = 2 := by
  rcases j with ⟨j, hj⟩
  interval_cases j <;> [left; (right; left); (right; right)] <;> rfl

theorem linFormVec_cyclic {d_v e_v : Six} (hd : ∀ j : Fin 3, d_v (j, true) ≠ 0)
    (hm : ∀ j : Fin 3, Moff d_v e_v j ≠ 0)
    (hrank : ∀ j : Fin 3, schurDiag d_v e_v j = Moff d_v e_v j * Moff d_v e_v (j - 1) / Moff d_v e_v (j + 1))
    (v : P) : cyclic d_v e_v (linFormVec d_v e_v v) = 0 := by
  have hd0 := hd 0; have hd1 := hd 1; have hd2 := hd 2
  have hM0 := hm 0; have hM1 := hm 1; have hM2 := hm 2
  have he_ne (j : Fin 3) : e_v (j, false) ≠ 0 ∧ e_v (j, true) ≠ 0 := by
    have hmj := hm j; unfold Moff at hmj
    have hnum : -e_v (j, false) * e_v (j, true) ≠ 0 := fun h0 => hmj (by rw [h0, zero_div])
    exact ⟨neg_ne_zero.mp (left_ne_zero_of_mul hnum), right_ne_zero_of_mul hnum⟩
  have he0f := (he_ne 0).1; have he0t := (he_ne 0).2
  have he1f := (he_ne 1).1; have he1t := (he_ne 1).2
  have he2f := (he_ne 2).1; have he2t := (he_ne 2).2
  have hS0 := hrank 0; have hS1 := hrank 1; have hS2 := hrank 2
  have hf01 : (0 : Fin 3) + 1 = 1 := by decide
  have hf11 : (1 : Fin 3) + 1 = 2 := by decide
  have hf21 : (2 : Fin 3) + 1 = 0 := by decide
  have hf0m : (0 : Fin 3) - 1 = 2 := by decide
  have hf1m : (1 : Fin 3) - 1 = 0 := by decide
  have hf2m : (2 : Fin 3) - 1 = 1 := by decide
  rw [hf01, hf0m] at hS0; rw [hf11, hf1m] at hS1; rw [hf21, hf2m] at hS2
  unfold schurDiag Moff at hS0 hS1 hS2 hM0 hM1 hM2
  rw [hf0m] at hS0; rw [hf1m] at hS1; rw [hf2m] at hS2
  have h10 : ((1 : Fin 3) = 0) = False := by decide
  have h20 : ((2 : Fin 3) = 0) = False := by decide
  have h21 : ((2 : Fin 3) = 1) = False := by decide
  funext ⟨j, k⟩
  cases k with
  | true =>
    rcases fin3_cases j with rfl | rfl | rfl
    · simp only [cyclic, forward, back, ↓reduceIte, linFormVec, linForm, linFormPos, hf01, h10, Pi.zero_apply]
      field_simp [hd0]; ring
    · simp only [cyclic, forward, back, ↓reduceIte, linFormVec, linForm, linFormPos, hf11, h10, h20, h21, Pi.zero_apply]
      unfold Moff; field_simp [hd1, hM1, hM2]; ring
    · simp only [cyclic, forward, back, ↓reduceIte, linFormVec, linForm, linFormPos, hf21, h20, h21, Pi.zero_apply]
      unfold Moff; field_simp [hd2, hM1, hM2]; ring
  | false =>
    rcases fin3_cases j with rfl | rfl | rfl
    · simp only [cyclic, forward, back, Bool.false_eq_true, ↓reduceIte, linFormVec, linForm, linFormPos,
        hf01, hf0m, hf21, h10, h20, h21, Pi.zero_apply]
      unfold Moff
      have hdv : d_v (0, false) = e_v (0, false) ^ 2 / d_v (0, true) + e_v (2, true) ^ 2 / d_v (2, true) +
          (-e_v (0, false) * e_v (0, true) / d_v (0, true)) * (-e_v (2, false) * e_v (2, true) / d_v (2, true)) /
          (-e_v (1, false) * e_v (1, true) / d_v (1, true)) := by linarith
      rw [hdv]; field_simp [hd0, hd1, hd2, he0f, he0t, he1f, he1t, he2f, he2t]; ring
    · simp only [cyclic, forward, back, Bool.false_eq_true, ↓reduceIte, linFormVec, linForm, linFormPos,
        hf01, hf11, hf1m, h10, h20, h21, Pi.zero_apply]
      unfold Moff
      have hdv : d_v (1, false) = e_v (1, false) ^ 2 / d_v (1, true) + e_v (0, true) ^ 2 / d_v (0, true) +
          (-e_v (1, false) * e_v (1, true) / d_v (1, true)) * (-e_v (0, false) * e_v (0, true) / d_v (0, true)) /
          (-e_v (2, false) * e_v (2, true) / d_v (2, true)) := by linarith
      rw [hdv]; field_simp [hd0, hd1, hd2, he0f, he0t, he1f, he1t, he2f, he2t]; ring
    · simp only [cyclic, forward, back, Bool.false_eq_true, ↓reduceIte, linFormVec, linForm, linFormPos,
        hf11, hf21, hf2m, h10, h20, h21, Pi.zero_apply]
      unfold Moff
      have hdv : d_v (2, false) = e_v (2, false) ^ 2 / d_v (2, true) + e_v (1, true) ^ 2 / d_v (1, true) +
          (-e_v (2, false) * e_v (2, true) / d_v (2, true)) * (-e_v (1, false) * e_v (1, true) / d_v (1, true)) /
          (-e_v (0, false) * e_v (0, true) / d_v (0, true)) := by linarith
      rw [hdv]; field_simp [hd0, hd1, hd2, he0f, he0t, he1f, he1t, he2f, he2t]; ring

/-- Explicit solver for the invertible `4 × 4` block of `cyclic d_v e_v` on
`{(2, false), (0, true), (1, true), (2, true)}` with `a (0, false) = a (1, false) = 0`. -/
def solveBlock4 (d_v e_v rhs : Six) : Six :=
  let a2f := (rhs (2, false) - e_v (2, false) * (rhs (2, true) / d_v (2, true)) -
    e_v (1, true) * (rhs (1, true) / d_v (1, true))) / schurDiag d_v e_v 2
  fun i => match i with
    | (j, false) => if j = 0 then 0 else if j = 1 then 0 else a2f
    | (j, true) =>
      if j = 0 then rhs (0, true) / d_v (0, true)
      else if j = 1 then (rhs (1, true) - e_v (1, true) * a2f) / d_v (1, true)
      else (rhs (2, true) - e_v (2, false) * a2f) / d_v (2, true)

theorem solveBlock4_spec {d_v e_v rhs : Six} (hd : ∀ j : Fin 3, d_v (j, true) ≠ 0)
    (hS2 : schurDiag d_v e_v 2 ≠ 0) :
    let a := solveBlock4 d_v e_v rhs
    a (0, false) = 0 ∧ a (1, false) = 0 ∧
    cyclic d_v e_v a (2, false) = rhs (2, false) ∧
    (∀ j : Fin 3, cyclic d_v e_v a (j, true) = rhs (j, true)) := by
  have hd0 := hd 0; have hd1 := hd 1; have hd2 := hd 2
  have hf01 : (0 : Fin 3) + 1 = 1 := by decide
  have hf11 : (1 : Fin 3) + 1 = 2 := by decide
  have hf21 : (2 : Fin 3) + 1 = 0 := by decide
  have hf2m : (2 : Fin 3) - 1 = 1 := by decide
  have h10 : ((1 : Fin 3) = 0) = False := by decide
  have h20 : ((2 : Fin 3) = 0) = False := by decide
  have h21 : ((2 : Fin 3) = 1) = False := by decide
  refine ⟨by simp [solveBlock4], by simp [solveBlock4], ?_, fun j => ?_⟩
  · simp only [solveBlock4, cyclic, forward, back, Bool.false_eq_true, ↓reduceIte, hf2m, h10, h20, h21]
    have hS2_eq : schurDiag d_v e_v 2 = d_v (2, false) - e_v (2, false) ^ 2 / d_v (2, true) -
        e_v (1, true) ^ 2 / d_v (1, true) := by unfold schurDiag; rw [hf2m]
    have hnum : d_v (2, false) * (d_v (2, true) * d_v (1, true)) - e_v (2, false) ^ 2 * d_v (1, true) -
        e_v (1, true) ^ 2 * d_v (2, true) ≠ 0 := by
      intro h0; apply hS2; rw [hS2_eq]; field_simp [hd1, hd2]; linarith
    have hS2_rew : d_v (2, false) * ((rhs (2, false) - e_v (2, false) * (rhs (2, true) / d_v (2, true)) -
        e_v (1, true) * (rhs (1, true) / d_v (1, true))) / schurDiag d_v e_v 2) +
        e_v (2, false) * ((rhs (2, true) - e_v (2, false) * ((rhs (2, false) - e_v (2, false) *
          (rhs (2, true) / d_v (2, true)) - e_v (1, true) * (rhs (1, true) / d_v (1, true))) /
          schurDiag d_v e_v 2)) / d_v (2, true)) +
        e_v (1, true) * ((rhs (1, true) - e_v (1, true) * ((rhs (2, false) - e_v (2, false) *
          (rhs (2, true) / d_v (2, true)) - e_v (1, true) * (rhs (1, true) / d_v (1, true))) /
          schurDiag d_v e_v 2)) / d_v (1, true)) = rhs (2, false) := by
      set A := (rhs (2, false) - e_v (2, false) * (rhs (2, true) / d_v (2, true)) -
        e_v (1, true) * (rhs (1, true) / d_v (1, true)))
      have h1 : d_v (2, false) * (A / schurDiag d_v e_v 2) +
          e_v (2, false) * ((rhs (2, true) - e_v (2, false) * (A / schurDiag d_v e_v 2)) / d_v (2, true)) +
          e_v (1, true) * ((rhs (1, true) - e_v (1, true) * (A / schurDiag d_v e_v 2)) / d_v (1, true)) =
          schurDiag d_v e_v 2 * (A / schurDiag d_v e_v 2) +
          e_v (2, false) * (rhs (2, true) / d_v (2, true)) +
          e_v (1, true) * (rhs (1, true) / d_v (1, true)) := by
        rw [hS2_eq]; field_simp [hd1, hd2]; ring
      rw [h1, mul_div_cancel₀ _ hS2]; dsimp only [A]; ring
    exact hS2_rew
  · rcases fin3_cases j with rfl | rfl | rfl
    · simp only [solveBlock4, cyclic, forward, back, ↓reduceIte, hf01, h10]
      field_simp [hd0]; ring
    · simp only [solveBlock4, cyclic, forward, back, ↓reduceIte, hf11, h10, h20, h21]
      field_simp [hd1]; ring
    · simp only [solveBlock4, cyclic, forward, back, ↓reduceIte, hf21, h20, h21]
      field_simp [hd2]; ring

theorem solveBlock4_unique {d_v e_v rhs a : Six} (hd : ∀ j : Fin 3, d_v (j, true) ≠ 0)
    (hS2 : schurDiag d_v e_v 2 ≠ 0)
    (ha0 : a (0, false) = 0) (ha1 : a (1, false) = 0)
    (h2f : cyclic d_v e_v a (2, false) = rhs (2, false))
    (ht : ∀ j : Fin 3, cyclic d_v e_v a (j, true) = rhs (j, true)) :
    a = solveBlock4 d_v e_v rhs := by
  have hd0 := hd 0; have hd1 := hd 1; have hd2 := hd 2
  have hf01 : (0 : Fin 3) + 1 = 1 := by decide
  have hf11 : (1 : Fin 3) + 1 = 2 := by decide
  have hf21 : (2 : Fin 3) + 1 = 0 := by decide
  have hf2m : (2 : Fin 3) - 1 = 1 := by decide
  have ht0 := ht 0; have ht1 := ht 1; have ht2 := ht 2
  simp only [cyclic, forward, back, ↓reduceIte, hf01, hf11, hf21, ha0, ha1, mul_zero, add_zero] at ht0 ht1 ht2
  simp only [cyclic, forward, back, Bool.false_eq_true, ↓reduceIte, hf2m] at h2f
  have ha0t : a (0, true) = rhs (0, true) / d_v (0, true) := by field_simp [hd0]; linarith
  have ha1t : a (1, true) = (rhs (1, true) - e_v (1, true) * a (2, false)) / d_v (1, true) := by
    field_simp [hd1]; linarith
  have ha2t : a (2, true) = (rhs (2, true) - e_v (2, false) * a (2, false)) / d_v (2, true) := by
    field_simp [hd2]; linarith
  have ha2f : a (2, false) = (rhs (2, false) - e_v (2, false) * (rhs (2, true) / d_v (2, true)) -
      e_v (1, true) * (rhs (1, true) / d_v (1, true))) / schurDiag d_v e_v 2 := by
    rw [eq_div_iff hS2]
    rw [ha1t, ha2t] at h2f
    unfold schurDiag
    rw [hf2m]
    field_simp [hd1, hd2] at h2f ⊢
    linarith
  funext ⟨j, k⟩
  cases k with
  | false =>
    rcases fin3_cases j with rfl | rfl | rfl
    · simpa [solveBlock4] using ha0
    · simpa [solveBlock4] using ha1
    · simpa [solveBlock4] using ha2f
  | true =>
    rcases fin3_cases j with rfl | rfl | rfl
    · simpa [solveBlock4] using ha0t
    · simpa [solveBlock4, ha2f] using ha1t
    · simpa [solveBlock4, ha2f] using ha2t

/-! ### Part 2: Explicit 1D Taylor derivatives through order 5 for `rows` and `cyclicAction` -/

private theorem contDiffAt_iteratedDeriv' {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {x : ℝ} (hf : ContDiffAt ℝ ∞ f x) (m : ℕ) :
    ContDiffAt ℝ ∞ (iteratedDeriv m f) x := by
  induction m with
  | zero => simpa using hf
  | succ m ih =>
    rw [iteratedDeriv_succ]
    exact (ih.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const

/-- Exact 1D Faà di Bruno formulas through order 5 at `0` for `f ∘ q` with `q 0 = 0`. -/
theorem iteratedDeriv_comp_le5 {f q : ℝ → ℝ} (hf : ContDiffAt ℝ ∞ f 0)
    (hq : ContDiffAt ℝ ∞ q 0) (hq0 : q 0 = 0) :
    let d1 := iteratedDeriv 1 f 0; let d2 := iteratedDeriv 2 f 0
    let d3 := iteratedDeriv 3 f 0; let d4 := iteratedDeriv 4 f 0; let d5 := iteratedDeriv 5 f 0
    let x1 := iteratedDeriv 1 q 0; let x2 := iteratedDeriv 2 q 0
    let x3 := iteratedDeriv 3 q 0; let x4 := iteratedDeriv 4 q 0; let x5 := iteratedDeriv 5 q 0
    iteratedDeriv 1 (f ∘ q) 0 = d1 * x1 ∧
    iteratedDeriv 2 (f ∘ q) 0 = d1 * x2 + d2 * x1 ^ 2 ∧
    iteratedDeriv 3 (f ∘ q) 0 = d1 * x3 + 3 * d2 * x1 * x2 + d3 * x1 ^ 3 ∧
    iteratedDeriv 4 (f ∘ q) 0 =
      d1 * x4 + d2 * (4 * x1 * x3 + 3 * x2 ^ 2) + 6 * d3 * x1 ^ 2 * x2 + d4 * x1 ^ 4 ∧
    iteratedDeriv 5 (f ∘ q) 0 =
      d1 * x5 + d2 * (5 * x1 * x4 + 10 * x2 * x3) +
      d3 * (10 * x1 ^ 2 * x3 + 15 * x1 * x2 ^ 2) + 10 * d4 * x1 ^ 3 * x2 + d5 * x1 ^ 5 := by
  have hq_c (m : ℕ) : ∀ᶠ t in 𝓝 (0 : ℝ), DifferentiableAt ℝ (iteratedDeriv m q) t :=
    (((contDiffAt_iteratedDeriv' hq m).of_le (show (1 : ℕ∞ω) ≤ ∞ by simp)).eventually (by simp)).mono
      fun _ ht => ht.differentiableAt (by simp)
  have hf_c (m : ℕ) : ∀ᶠ t in 𝓝 (0 : ℝ), DifferentiableAt ℝ (iteratedDeriv m f) (q t) :=
    (hq.continuousAt.tendsto.mono_right (by rw [hq0]) |>.eventually
      (((contDiffAt_iteratedDeriv' hf m).of_le (show (1 : ℕ∞ω) ≤ ∞ by simp)).eventually (by simp))).mono
      fun _ ht => ht.differentiableAt (by simp)
  have h1_ev : iteratedDeriv 1 (f ∘ q) =ᶠ[𝓝 (0 : ℝ)]
      fun t => iteratedDeriv 1 f (q t) * iteratedDeriv 1 q t := by
    filter_upwards [hf_c 0, hq_c 0] with t hft hqt
    simp only [iteratedDeriv_one]
    exact deriv_comp t (by simpa using hft) (by simpa using hqt)
  have hdq (m : ℕ) : ∀ᶠ t in 𝓝 (0 : ℝ),
      HasDerivAt (iteratedDeriv m q) (iteratedDeriv (m + 1) q t) t :=
    (hq_c m).mono fun t ht => by rw [iteratedDeriv_succ (n := m)]; exact ht.hasDerivAt
  have hdf (m : ℕ) : ∀ᶠ t in 𝓝 (0 : ℝ),
      HasDerivAt (fun r => iteratedDeriv m f (q r))
        (iteratedDeriv (m + 1) f (q t) * iteratedDeriv 1 q t) t := by
    filter_upwards [hf_c m, hdq 0] with t hft hq0t
    have hcomp : HasDerivAt (iteratedDeriv m f) (iteratedDeriv (m + 1) f (q t)) (q t) := by
      rw [iteratedDeriv_succ (n := m)]; exact hft.hasDerivAt
    exact hcomp.comp t (by simpa using hq0t)
  have h2_ev : iteratedDeriv 2 (f ∘ q) =ᶠ[𝓝 (0 : ℝ)] fun t =>
      iteratedDeriv 1 f (q t) * iteratedDeriv 2 q t +
      iteratedDeriv 2 f (q t) * iteratedDeriv 1 q t ^ 2 := by
    filter_upwards [h1_ev.eventuallyEq_nhds, hdf 1, hdq 1] with t heq df1 dq1
    rw [iteratedDeriv_succ (n := 1), heq.deriv_eq, (df1.fun_mul dq1).deriv]; ring
  have h3_ev : iteratedDeriv 3 (f ∘ q) =ᶠ[𝓝 (0 : ℝ)] fun t =>
      iteratedDeriv 1 f (q t) * iteratedDeriv 3 q t +
      3 * iteratedDeriv 2 f (q t) * iteratedDeriv 1 q t * iteratedDeriv 2 q t +
      iteratedDeriv 3 f (q t) * iteratedDeriv 1 q t ^ 3 := by
    filter_upwards [h2_ev.eventuallyEq_nhds, hdf 1, hdf 2, hdq 1, hdq 2] with t heq df1 df2 dq1 dq2
    rw [iteratedDeriv_succ (n := 2), heq.deriv_eq]
    have h := (df1.fun_mul dq2).fun_add (df2.fun_mul (dq1.fun_pow 2))
    rw [h.deriv]; ring
  have h4_ev : iteratedDeriv 4 (f ∘ q) =ᶠ[𝓝 (0 : ℝ)] fun t =>
      iteratedDeriv 1 f (q t) * iteratedDeriv 4 q t +
      iteratedDeriv 2 f (q t) * (4 * iteratedDeriv 1 q t * iteratedDeriv 3 q t + 3 * iteratedDeriv 2 q t ^ 2) +
      6 * iteratedDeriv 3 f (q t) * iteratedDeriv 1 q t ^ 2 * iteratedDeriv 2 q t +
      iteratedDeriv 4 f (q t) * iteratedDeriv 1 q t ^ 4 := by
    filter_upwards [h3_ev.eventuallyEq_nhds, hdf 1, hdf 2, hdf 3, hdq 1, hdq 2, hdq 3] with
      t heq df1 df2 df3 dq1 dq2 dq3
    rw [iteratedDeriv_succ (n := 3), heq.deriv_eq]
    have ht1 := df1.fun_mul dq3
    have ht2 := ((df2.const_mul 3).fun_mul dq1).fun_mul dq2
    have ht3 := df3.fun_mul (dq1.fun_pow 3)
    rw [((ht1.fun_add ht2).fun_add ht3).deriv]; ring
  have h5_0 : iteratedDeriv 5 (f ∘ q) 0 =
      iteratedDeriv 1 f 0 * iteratedDeriv 5 q 0 +
      iteratedDeriv 2 f 0 * (5 * iteratedDeriv 1 q 0 * iteratedDeriv 4 q 0 +
        10 * iteratedDeriv 2 q 0 * iteratedDeriv 3 q 0) +
      iteratedDeriv 3 f 0 * (10 * iteratedDeriv 1 q 0 ^ 2 * iteratedDeriv 3 q 0 +
        15 * iteratedDeriv 1 q 0 * iteratedDeriv 2 q 0 ^ 2) +
      10 * iteratedDeriv 4 f 0 * iteratedDeriv 1 q 0 ^ 3 * iteratedDeriv 2 q 0 +
      iteratedDeriv 5 f 0 * iteratedDeriv 1 q 0 ^ 5 := by
    rw [iteratedDeriv_succ (n := 4), h4_ev.deriv_eq]
    have df1 := (hdf 1).self_of_nhds; have df2 := (hdf 2).self_of_nhds
    have df3 := (hdf 3).self_of_nhds; have df4 := (hdf 4).self_of_nhds
    have dq1 := (hdq 1).self_of_nhds; have dq2 := (hdq 2).self_of_nhds
    have dq3 := (hdq 3).self_of_nhds; have dq4 := (hdq 4).self_of_nhds
    have ht1 := df1.fun_mul dq4
    have ht2 := df2.fun_mul (((dq1.const_mul 4).fun_mul dq3).fun_add ((dq2.fun_pow 2).const_mul 3))
    have ht3 := ((df3.const_mul 6).fun_mul (dq1.fun_pow 2)).fun_mul dq2
    have ht4 := df4.fun_mul (dq1.fun_pow 4)
    rw [(((ht1.fun_add ht2).fun_add ht3).fun_add ht4).deriv, hq0]; ring
  refine ⟨?_, ?_, ?_, ?_, h5_0⟩
  · simpa [hq0] using h1_ev.self_of_nhds
  · simpa [hq0] using h2_ev.self_of_nhds
  · simpa [hq0] using h3_ev.self_of_nhds
  · simpa [hq0] using h4_ev.self_of_nhds

/-- Exact 1D Leibniz rule for `inner ℝ (A t) (B t)` at `0` for any `n : ℕ`. -/
theorem iteratedDeriv_inner_eq {A B : ℝ → P} (hA : ContDiffAt ℝ ∞ A 0) (hB : ContDiffAt ℝ ∞ B 0)
    (n : ℕ) :
    iteratedDeriv n (fun t => inner ℝ (A t) (B t)) 0 =
      ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) *
        inner ℝ (iteratedDeriv k A 0) (iteratedDeriv (n - k) B 0) := by
  have hcomp (k : Fin 2) (F : ℝ → P) (hF : ContDiffAt ℝ ∞ F 0) (m : ℕ) :
      iteratedDeriv m (fun t => F t k) 0 = (iteratedDeriv m F 0) k := by
    let pr : P →L[ℝ] ℝ := EuclideanSpace.proj k
    simp only [iteratedDeriv_eq_iteratedFDeriv]
    exact DFunLike.congr_fun (pr.iteratedFDeriv_comp_left hF (i := m) (by simp)) _
  have hfn : (fun t => inner ℝ (A t) (B t)) =
      fun t => (A t 0) * (B t 0) + (A t 1) * (B t 1) := by
    funext t; rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [mul_comm]
  rw [hfn]
  have hA0 : ContDiffAt ℝ ∞ (fun t => A t 0) 0 := (EuclideanSpace.proj (0 : Fin 2) : P →L[ℝ] ℝ).contDiff.contDiffAt.comp 0 hA
  have hA1 : ContDiffAt ℝ ∞ (fun t => A t 1) 0 := (EuclideanSpace.proj (1 : Fin 2) : P →L[ℝ] ℝ).contDiff.contDiffAt.comp 0 hA
  have hB0 : ContDiffAt ℝ ∞ (fun t => B t 0) 0 := (EuclideanSpace.proj (0 : Fin 2) : P →L[ℝ] ℝ).contDiff.contDiffAt.comp 0 hB
  have hB1 : ContDiffAt ℝ ∞ (fun t => B t 1) 0 := (EuclideanSpace.proj (1 : Fin 2) : P →L[ℝ] ℝ).contDiff.contDiffAt.comp 0 hB
  rw [iteratedDeriv_fun_add ((hA0.mul hB0).of_le (by simp)) ((hA1.mul hB1).of_le (by simp)),
    iteratedDeriv_fun_mul (hA0.of_le (by simp)) (hB0.of_le (by simp)),
    iteratedDeriv_fun_mul (hA1.of_le (by simp)) (hB1.of_le (by simp)), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [hcomp 0 A hA k, hcomp 0 B hB (n - k), hcomp 1 A hA k, hcomp 1 B hB (n - k),
    PiLp.inner_apply, Fin.sum_univ_two]
  simp only [RCLike.inner_apply, conj_trivial]; ring

/-! ### Part 3: Explicit algebraic formulas `rhs2`, `rhs3`, `R3`, `R4`, `R5` -/

/-- Taylor vector `γ_i^{(k)}(0)` (`k = 0..5`) with `x4 = x5 = 0`. -/
def γ1 (b : Axis) (d : Jet5) (x1 : Six) (i : Idx) : P := x1 i • Tvec b d i
def γ2 (b : Axis) (d : Jet5) (x1 x2 : Six) (i : Idx) : P :=
  x2 i • Tvec b d i + (d i 1 * x1 i ^ 2) • basisVec (!(b i))
def γ3 (b : Axis) (d : Jet5) (x1 x2 x3 : Six) (i : Idx) : P :=
  x3 i • Tvec b d i + (3 * d i 1 * x1 i * x2 i + d i 2 * x1 i ^ 3) • basisVec (!(b i))
def γ4Red (b : Axis) (d : Jet5) (x1 x2 x3 : Six) (i : Idx) : P :=
  (d i 1 * (4 * x1 i * x3 i + 3 * x2 i ^ 2) + 6 * d i 2 * x1 i ^ 2 * x2 i +
    d i 3 * x1 i ^ 4) • basisVec (!(b i))
def γ5Red (b : Axis) (d : Jet5) (x1 x2 x3 : Six) (i : Idx) : P :=
  (10 * d i 1 * x2 i * x3 i + d i 2 * (10 * x1 i ^ 2 * x3 i + 15 * x1 i * x2 i ^ 2) +
    10 * d i 3 * x1 i ^ 3 * x2 i + d i 4 * x1 i ^ 5) • basisVec (!(b i))

/-- Second-order stationary-row inhomogeneous term (`row_i''(0) = cyclic d e x2 i + rhs2 i`). -/
def rhs2 (X : Idx → P) (b : Axis) (d : Jet5) (x1 : Six) : Six := fun i =>
  normalCoeff X b i * d i 2 * x1 i ^ 2 +
  2 * sign i * (d i 1 * x1 i) * inner ℝ (basisVec (!(b i))) (γ1 b d x1 (forward i) - γ1 b d x1 (back i)) +
  sign i * inner ℝ (Tvec b d i)
    ((d (forward i) 1 * x1 (forward i) ^ 2) • basisVec (!(b (forward i))) -
     (d (back i) 1 * x1 (back i) ^ 2) • basisVec (!(b (back i))))

/-- Third-order stationary-row inhomogeneous term (`row_i'''(0) = cyclic d e x3 i + rhs3 i`). -/
def rhs3 (X : Idx → P) (b : Axis) (d : Jet5) (x1 x2 : Six) : Six := fun i =>
  normalCoeff X b i * (3 * d i 2 * x1 i * x2 i + d i 3 * x1 i ^ 3) +
  3 * sign i * (d i 1 * x2 i + d i 2 * x1 i ^ 2) *
    inner ℝ (basisVec (!(b i))) (γ1 b d x1 (forward i) - γ1 b d x1 (back i)) +
  3 * sign i * (d i 1 * x1 i) *
    inner ℝ (basisVec (!(b i))) (γ2 b d x1 x2 (forward i) - γ2 b d x1 x2 (back i)) +
  sign i * inner ℝ (Tvec b d i)
    ((3 * d (forward i) 1 * x1 (forward i) * x2 (forward i) + d (forward i) 2 * x1 (forward i) ^ 3) •
        basisVec (!(b (forward i))) -
     (3 * d (back i) 1 * x1 (back i) * x2 (back i) + d (back i) 2 * x1 (back i) ^ 3) •
        basisVec (!(b (back i))))

/-- Reduced cubic differential `R3` along ray `x1`. -/
def R3 (X : Idx → P) (b : Axis) (d : Jet5) (x1 : Six) : ℝ :=
  ∑ i : Idx, normalCoeff X b i * d i 2 * x1 i ^ 3 +
  3 * ∑ i : Idx, sign i * (d i 1 * x1 i ^ 2) *
    inner ℝ (basisVec (!(b i))) (γ1 b d x1 (forward i) - γ1 b d x1 (back i))

/-- Reduced quartic differential `R4` along ray `(x1, x2)`. -/
def R4 (X : Idx → P) (b : Axis) (d : Jet5) (x1 x2 : Six) : ℝ :=
  ∑ i : Idx, sign i * inner ℝ (γ4Red b d x1 x2 0 i) (X (forward i) - X (back i)) +
  4 * ∑ i : Idx, sign i * inner ℝ (γ3 b d x1 x2 0 i) (γ1 b d x1 (forward i) - γ1 b d x1 (back i)) +
  6 * ∑ j : Fin 3, inner ℝ (γ2 b d x1 x2 (j, true))
    (γ2 b d x1 x2 (j + 1, false) - γ2 b d x1 x2 (j, false))

/-- Reduced quintic differential `R5` along ray `(x1, x2, x3)`. -/
def R5 (X : Idx → P) (b : Axis) (d : Jet5) (x1 x2 x3 : Six) : ℝ :=
  ∑ i : Idx, sign i * inner ℝ (γ5Red b d x1 x2 x3 i) (X (forward i) - X (back i)) +
  5 * ∑ i : Idx, sign i * inner ℝ (γ4Red b d x1 x2 x3 i) (γ1 b d x1 (forward i) - γ1 b d x1 (back i)) +
  10 * ∑ j : Fin 3, (inner ℝ (γ3 b d x1 x2 x3 (j, true))
      (γ2 b d x1 x2 (j + 1, false) - γ2 b d x1 x2 (j, false)) +
    inner ℝ (γ2 b d x1 x2 (j, true))
      (γ3 b d x1 x2 x3 (j + 1, false) - γ3 b d x1 x2 x3 (j, false)))

/-- Linearity of `R3` in `d · 2` (`f'''(0)`). -/
theorem R3_split (X : Idx → P) (b : Axis) (d : Jet5) (x1 : Six) :
    R3 X b d x1 = (∑ i : Idx, normalCoeff X b i * d i 2 * x1 i ^ 3) +
      R3 X b (zeroJet 2 d) x1 := by
  have hT : Tvec b (zeroJet 2 d) = Tvec b d := by funext i; simp [Tvec, zeroJet]
  have hγ1 : γ1 b (zeroJet 2 d) x1 = γ1 b d x1 := by
    funext i; simp [γ1, hT]
  unfold R3
  have hz : ∑ i : Idx, normalCoeff X b i * zeroJet 2 d i 2 * x1 i ^ 3 = 0 := by
    simp [zeroJet]
  have h1 : ∀ i : Idx, zeroJet 2 d i 1 = d i 1 := fun i => by simp [zeroJet]
  simp only [hz, zero_add, h1, hγ1]

/-- Linearity of `R4` in `d · 3` (`f^{(4)}(0)`). -/
theorem R4_split (X : Idx → P) (b : Axis) (d : Jet5) (x1 x2 : Six) :
    R4 X b d x1 x2 = (∑ i : Idx, normalCoeff X b i * d i 3 * x1 i ^ 4) +
      R4 X b (zeroJet 3 d) x1 x2 := by
  have h0 (i : Idx) : zeroJet 3 d i 0 = d i 0 := by simp [zeroJet]
  have h1 (i : Idx) : zeroJet 3 d i 1 = d i 1 := by simp [zeroJet]
  have h2 (i : Idx) : zeroJet 3 d i 2 = d i 2 := by simp [zeroJet]
  have h3 (i : Idx) : zeroJet 3 d i 3 = 0 := by simp [zeroJet]
  have hT : Tvec b (zeroJet 3 d) = Tvec b d := by funext i; simp [Tvec, h0]
  have hγ1 : γ1 b (zeroJet 3 d) x1 = γ1 b d x1 := by funext i; simp [γ1, hT]
  have hγ2 : γ2 b (zeroJet 3 d) x1 x2 = γ2 b d x1 x2 := by funext i; simp [γ2, hT, h1]
  have hγ3 : γ3 b (zeroJet 3 d) x1 x2 0 = γ3 b d x1 x2 0 := by funext i; simp [γ3, hT, h1, h2]
  unfold R4
  rw [hγ1, hγ2, hγ3]
  have hsum : ∑ i : Idx, sign i * inner ℝ (γ4Red b d x1 x2 0 i) (X (forward i) - X (back i)) =
      (∑ i : Idx, normalCoeff X b i * d i 3 * x1 i ^ 4) +
      ∑ i : Idx, sign i * inner ℝ (γ4Red b (zeroJet 3 d) x1 x2 0 i) (X (forward i) - X (back i)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [γ4Red, h1, h2, h3, normalCoeff, real_inner_smul_left]; ring
  linarith

/-- Linearity of `R5` in `d · 4` (`f^{(5)}(0)`). -/
theorem R5_split (X : Idx → P) (b : Axis) (d : Jet5) (x1 x2 x3 : Six) :
    R5 X b d x1 x2 x3 = (∑ i : Idx, normalCoeff X b i * d i 4 * x1 i ^ 5) +
      R5 X b (zeroJet 4 d) x1 x2 x3 := by
  have h0 (i : Idx) : zeroJet 4 d i 0 = d i 0 := by simp [zeroJet]
  have h1 (i : Idx) : zeroJet 4 d i 1 = d i 1 := by simp [zeroJet]
  have h2 (i : Idx) : zeroJet 4 d i 2 = d i 2 := by simp [zeroJet]
  have h3 (i : Idx) : zeroJet 4 d i 3 = d i 3 := by simp [zeroJet]
  have h4 (i : Idx) : zeroJet 4 d i 4 = 0 := by simp [zeroJet]
  have hT : Tvec b (zeroJet 4 d) = Tvec b d := by funext i; simp [Tvec, h0]
  have hγ1 : γ1 b (zeroJet 4 d) x1 = γ1 b d x1 := by funext i; simp [γ1, hT]
  have hγ2 : γ2 b (zeroJet 4 d) x1 x2 = γ2 b d x1 x2 := by funext i; simp [γ2, hT, h1]
  have hγ3 : γ3 b (zeroJet 4 d) x1 x2 x3 = γ3 b d x1 x2 x3 := by funext i; simp [γ3, hT, h1, h2]
  have hγ4 : γ4Red b (zeroJet 4 d) x1 x2 x3 = γ4Red b d x1 x2 x3 := by
    funext i; simp [γ4Red, h1, h2, h3]
  unfold R5
  rw [hγ1, hγ2, hγ3, hγ4]
  have hsum : ∑ i : Idx, sign i * inner ℝ (γ5Red b d x1 x2 x3 i) (X (forward i) - X (back i)) =
      (∑ i : Idx, normalCoeff X b i * d i 4 * x1 i ^ 5) +
      ∑ i : Idx, sign i * inner ℝ (γ5Red b (zeroJet 4 d) x1 x2 x3 i) (X (forward i) - X (back i)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [γ5Red, h1, h2, h3, h4, normalCoeff, real_inner_smul_left]; ring
  linarith

/-! ### Part 4: Matching 1D rays of smooth curves `(X, b, f, q)` with `rhs2`, `rhs3`, `R3`, `R4`, `R5` -/

/-- One-dimensional curve `arc (X i) (b i) (f i) (q i s)`. -/
def curve1d (X : Idx → P) (b : Axis) (f : Arcs) (q : Idx → ℝ → ℝ) (i : Idx) (s : ℝ) : P :=
  arc (X i) (b i) (f i) (q i s)

/-- One-dimensional stationary row `i` along `q`. -/
def row1d (X : Idx → P) (b : Axis) (f : Arcs) (q : Idx → ℝ → ℝ) (i : Idx) (s : ℝ) : ℝ :=
  sign i * inner ℝ (velocity (b i) (deriv (f i) (q i s)))
    (curve1d X b f q (forward i) s - curve1d X b f q (back i) s)

/-- One-dimensional cyclic action along `q`. -/
def action1d (X : Idx → P) (b : Axis) (f : Arcs) (q : Idx → ℝ → ℝ) (s : ℝ) : ℝ :=
  ∑ j : Fin 3, inner ℝ (curve1d X b f q (j, true) s)
    (curve1d X b f q (j + 1, false) s - curve1d X b f q (j, false) s)

/-- Symmetric sum identity: pairing `A_i` with `B_{fwd} - B_{back}` with `sign i` equals the
3-edge cyclic sum `∑_j (⟨A_{jt}, B_{(j+1)f} - B_{jf}⟩ + ⟨B_{jt}, A_{(j+1)f} - A_{jf}⟩)`. -/
theorem cyclic_pair_sum (A B : Idx → P) :
    ∑ j : Fin 3, (inner ℝ (A (j, true)) (B (j + 1, false) - B (j, false)) +
        inner ℝ (B (j, true)) (A (j + 1, false) - A (j, false))) =
      ∑ i : Idx, sign i * inner ℝ (A i) (B (forward i) - B (back i)) := by
  have hf01 : (0 : Fin 3) + 1 = 1 := by decide
  have hf11 : (1 : Fin 3) + 1 = 2 := by decide
  have hf21 : (2 : Fin 3) + 1 = 0 := by decide
  have hf0m : (0 : Fin 3) - 1 = 2 := by decide
  have hf1m : (1 : Fin 3) - 1 = 0 := by decide
  have hf2m : (2 : Fin 3) - 1 = 1 := by decide
  rw [Fintype.sum_prod_type]
  simp only [Fin.sum_univ_three, Fintype.sum_bool, forward, back, sign, ↓reduceIte,
    Bool.false_eq_true, one_mul, neg_one_mul, hf01, hf11, hf21, hf0m, hf1m, hf2m]
  simp only [inner_sub_right, real_inner_comm (B (0, true)), real_inner_comm (B (1, true)),
    real_inner_comm (B (2, true))]
  ring

theorem deriv_action1d {X : Idx → P} {b : Axis} {f : Arcs} {q : Idx → ℝ → ℝ}
    (hf : ∀ i, ContDiffAt ℝ ∞ (f i) 0) (hq : ∀ i, ContDiffAt ℝ ∞ (q i) 0) (hq0 : ∀ i, q i 0 = 0) :
    deriv (action1d X b f q) =ᶠ[𝓝 (0 : ℝ)]
      fun s => ∑ i : Idx, row1d X b f q i s * deriv (q i) s := by
  have hfq (i : Idx) : ∀ᶠ s in 𝓝 (0 : ℝ), ContDiffAt ℝ 2 (f i) (q i s) ∧ ContDiffAt ℝ 2 (q i) s := by
    have h1 := ((hq i).continuousAt.tendsto.mono_right (by rw [hq0 i])).eventually
      (((hf i).of_le (show (2 : ℕ∞ω) ≤ ∞ by simp)).eventually (by simp))
    have h2 := ((hq i).of_le (show (2 : ℕ∞ω) ≤ ∞ by simp)).eventually (by simp)
    exact h1.and h2
  filter_upwards [eventually_all.mpr hfq] with s hs
  have hd_c (i : Idx) : HasDerivAt (curve1d X b f q i) (deriv (q i) s • velocity (b i) (deriv (f i) (q i s))) s := by
    have hq_d : HasDerivAt (q i) (deriv (q i) s) s := ((hs i).2.differentiableAt (by simp)).hasDerivAt
    have hf_d : HasDerivAt (f i) (deriv (f i) (q i s)) (q i s) := ((hs i).1.differentiableAt (by simp)).hasDerivAt
    have hcomp := hf_d.comp s hq_d
    have h1 := ((hq_d.smul_const (basisVec (b i))).fun_add (hcomp.smul_const (basisVec (!(b i))))).const_add (X i)
    exact h1.congr_deriv (by rw [velocity, smul_add, smul_smul, mul_comm])
  have hsum_d : HasDerivAt (action1d X b f q)
      (∑ j : Fin 3, (inner ℝ (curve1d X b f q (j, true) s)
          (deriv (q (j + 1, false)) s • velocity (b (j + 1, false)) (deriv (f (j + 1, false)) (q (j + 1, false) s)) -
           deriv (q (j, false)) s • velocity (b (j, false)) (deriv (f (j, false)) (q (j, false) s))) +
        inner ℝ (deriv (q (j, true)) s • velocity (b (j, true)) (deriv (f (j, true)) (q (j, true) s)))
          (curve1d X b f q (j + 1, false) s - curve1d X b f q (j, false) s))) s :=
    HasDerivAt.fun_sum fun j _ => (hd_c (j, true)).inner ℝ ((hd_c (j + 1, false)).fun_sub (hd_c (j, false)))
  rw [hsum_d.deriv]
  have hpair := cyclic_pair_sum
    (fun i => deriv (q i) s • velocity (b i) (deriv (f i) (q i s)))
    (fun i => curve1d X b f q i s)
  have heq_lhs : ∑ j : Fin 3, (inner ℝ (curve1d X b f q (j, true) s)
        (deriv (q (j + 1, false)) s • velocity (b (j + 1, false)) (deriv (f (j + 1, false)) (q (j + 1, false) s)) -
         deriv (q (j, false)) s • velocity (b (j, false)) (deriv (f (j, false)) (q (j, false) s))) +
      inner ℝ (deriv (q (j, true)) s • velocity (b (j, true)) (deriv (f (j, true)) (q (j, true) s)))
        (curve1d X b f q (j + 1, false) s - curve1d X b f q (j, false) s)) =
      ∑ j : Fin 3, (inner ℝ (deriv (q (j, true)) s • velocity (b (j, true)) (deriv (f (j, true)) (q (j, true) s)))
          (curve1d X b f q (j + 1, false) s - curve1d X b f q (j, false) s) +
        inner ℝ (curve1d X b f q (j, true) s)
          (deriv (q (j + 1, false)) s • velocity (b (j + 1, false)) (deriv (f (j + 1, false)) (q (j + 1, false) s)) -
           deriv (q (j, false)) s • velocity (b (j, false)) (deriv (f (j, false)) (q (j, false) s)))) :=
    Finset.sum_congr rfl fun j _ => add_comm _ _
  rw [heq_lhs, hpair]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [row1d, real_inner_smul_left]; ring

/-- Helper: `iteratedDeriv n` of `curve1d X b f q i` at `0` for `n = 0..5`. -/
theorem curve1d_derivs {X : Idx → P} {b : Axis} {f : Arcs} {q : Idx → ℝ → ℝ} (i : Idx)
    (hf0 : f i 0 = 0) (hf : ContDiffAt ℝ ∞ (f i) 0) (hq : ContDiffAt ℝ ∞ (q i) 0) (hq0 : q i 0 = 0) :
    let d : Jet5 := fun j k => iteratedDeriv (k.val + 1) (f j) 0
    let x1 : Six := fun j => iteratedDeriv 1 (q j) 0
    let x2 : Six := fun j => iteratedDeriv 2 (q j) 0
    let x3 : Six := fun j => iteratedDeriv 3 (q j) 0
    let x4 : Six := fun j => iteratedDeriv 4 (q j) 0
    let x5 : Six := fun j => iteratedDeriv 5 (q j) 0
    ContDiffAt ℝ ∞ (curve1d X b f q i) 0 ∧
    iteratedDeriv 0 (curve1d X b f q i) 0 = X i ∧
    iteratedDeriv 1 (curve1d X b f q i) 0 = γ1 b d x1 i ∧
    iteratedDeriv 2 (curve1d X b f q i) 0 = γ2 b d x1 x2 i ∧
    iteratedDeriv 3 (curve1d X b f q i) 0 = γ3 b d x1 x2 x3 i ∧
    iteratedDeriv 4 (curve1d X b f q i) 0 = x4 i • Tvec b d i + γ4Red b d x1 x2 x3 i ∧
    iteratedDeriv 5 (curve1d X b f q i) 0 =
      x5 i • Tvec b d i + (5 * d i 1 * x1 i * x4 i) • basisVec (!(b i)) + γ5Red b d x1 x2 x3 i := by
  intro d x1 x2 x3 x4 x5
  have hcomp_sm : ContDiffAt ℝ ∞ (f i ∘ q i) 0 := (hq0.symm ▸ hf).comp 0 hq
  have hsm : ContDiffAt ℝ ∞ (curve1d X b f q i) 0 :=
    contDiffAt_const.add ((hq.smul contDiffAt_const).add (hcomp_sm.smul contDiffAt_const))
  have hder_n (n : ℕ) (hn : 1 ≤ n) :
      iteratedDeriv n (curve1d X b f q i) 0 =
        iteratedDeriv n (q i) 0 • basisVec (b i) +
        iteratedDeriv n (f i ∘ q i) 0 • basisVec (!(b i)) := by
    have hsm1 : ContDiffAt ℝ ∞ (fun s => q i s • basisVec (b i)) 0 := hq.smul contDiffAt_const
    have hsm2 : ContDiffAt ℝ ∞ (fun s => (f i ∘ q i) s • basisVec (!(b i))) 0 := hcomp_sm.smul contDiffAt_const
    have heq : curve1d X b f q i = fun s => X i + (q i s • basisVec (b i) + (f i ∘ q i) s • basisVec (!(b i))) := rfl
    rw [heq, iteratedDeriv_fun_add contDiffAt_const ((hsm1.add hsm2).of_le (by simp)),
      iteratedDeriv_const, ite_eq_right (by omega : n ≠ 0), zero_add,
      iteratedDeriv_fun_add (hsm1.of_le (by simp)) (hsm2.of_le (by simp))]
    have hlin (g : ℝ → ℝ) (hg : ContDiffAt ℝ ∞ g 0) (v : P) :
        iteratedDeriv n (fun s => g s • v) 0 = iteratedDeriv n g 0 • v := by
      let L : ℝ →L[ℝ] P := ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) v
      simp only [iteratedDeriv_eq_iteratedFDeriv]
      exact DFunLike.congr_fun (L.iteratedFDeriv_comp_left hg (i := n) (by simp)) _
    rw [hlin _ hq, hlin _ hcomp_sm]
  obtain ⟨hc1, hc2, hc3, hc4, hc5⟩ := iteratedDeriv_comp_le5 hf hq hq0
  have hd0 : d i 0 = iteratedDeriv 1 (f i) 0 := rfl
  have hd1 : d i 1 = iteratedDeriv 2 (f i) 0 := rfl
  have hd2 : d i 2 = iteratedDeriv 3 (f i) 0 := rfl
  have hd3 : d i 3 = iteratedDeriv 4 (f i) 0 := rfl
  have hd4 : d i 4 = iteratedDeriv 5 (f i) 0 := rfl
  refine ⟨hsm, by simp [curve1d, arc, hq0, hf0], ?_, ?_, ?_, ?_, ?_⟩
  · rw [hder_n 1 (by decide), hc1]; simp only [γ1, Tvec, velocity, hd0, x1]; module
  · rw [hder_n 2 (by decide), hc2]; simp only [γ2, Tvec, velocity, hd0, hd1, x1, x2]; module
  · rw [hder_n 3 (by decide), hc3]; simp only [γ3, Tvec, velocity, hd0, hd1, hd2, x1, x2, x3]; module
  · rw [hder_n 4 (by decide), hc4]; simp only [γ4Red, Tvec, velocity, hd0, hd1, hd2, hd3, x1, x2, x3, x4]; module
  · rw [hder_n 5 (by decide), hc5]; simp only [γ5Red, Tvec, velocity, hd0, hd1, hd2, hd3, hd4, x1, x2, x3, x4, x5]; module

/-- Derivatives 1, 2, 3 of `row1d X b f q i` at `0` (assuming `row0 = 0`). -/
theorem row1d_derivs {X : Idx → P} {b : Axis} {f : Arcs} {q : Idx → ℝ → ℝ}
    (hf0 : ∀ i, f i 0 = 0) (hf : ∀ i, ContDiffAt ℝ ∞ (f i) 0)
    (hq : ∀ i, ContDiffAt ℝ ∞ (q i) 0) (hq0 : ∀ i, q i 0 = 0)
    (_hrow0 : ∀ i, row0 X b (fun j k => iteratedDeriv (k.val + 1) (f j) 0) i = 0) (i : Idx) :
    let d : Jet5 := fun j k => iteratedDeriv (k.val + 1) (f j) 0
    let x1 : Six := fun j => iteratedDeriv 1 (q j) 0
    let x2 : Six := fun j => iteratedDeriv 2 (q j) 0
    let x3 : Six := fun j => iteratedDeriv 3 (q j) 0
    iteratedDeriv 1 (row1d X b f q i) 0 = cyclic (dDiag X b d) (eEdge b d) x1 i ∧
    iteratedDeriv 2 (row1d X b f q i) 0 = cyclic (dDiag X b d) (eEdge b d) x2 i + rhs2 X b d x1 i ∧
    iteratedDeriv 3 (row1d X b f q i) 0 = cyclic (dDiag X b d) (eEdge b d) x3 i + rhs3 X b d x1 x2 i := by
  intro d x1 x2 x3
  let V : ℝ → P := fun s => velocity (b i) (deriv (f i) (q i s))
  let D : ℝ → P := fun s => curve1d X b f q (forward i) s - curve1d X b f q (back i) s
  have hdf_sm : ContDiffAt ℝ ∞ (deriv (f i)) 0 := by
    simpa [iteratedDeriv_one] using contDiffAt_iteratedDeriv' (hf i) 1
  have hV_sm : ContDiffAt ℝ ∞ V 0 :=
    contDiffAt_const.add (((hq0 i ▸ hdf_sm).comp 0 (hq i)).smul contDiffAt_const)
  have hcf := curve1d_derivs (X := X) (b := b) (forward i) (hf0 _) (hf _) (hq _) (hq0 _)
  have hcb := curve1d_derivs (X := X) (b := b) (back i) (hf0 _) (hf _) (hq _) (hq0 _)
  have hD_sm : ContDiffAt ℝ ∞ D 0 := hcf.1.sub hcb.1
  have hD_der (n : ℕ) : iteratedDeriv n D 0 =
      iteratedDeriv n (curve1d X b f q (forward i)) 0 - iteratedDeriv n (curve1d X b f q (back i)) 0 := by
    have := iteratedDeriv_fun_sub (hcf.1.of_le (by simp : (n : ℕ∞ω) ≤ ∞)) (hcb.1.of_le (by simp : (n : ℕ∞ω) ≤ ∞))
    exact this
  have hV_der (n : ℕ) (hn : 1 ≤ n) :
      iteratedDeriv n V 0 = iteratedDeriv n (deriv (f i) ∘ q i) 0 • basisVec (!(b i)) := by
    have heq : V = fun s => basisVec (b i) + (deriv (f i) ∘ q i) s • basisVec (!(b i)) := rfl
    rw [heq, iteratedDeriv_const_add (by omega : 0 < n)]
    let L : ℝ →L[ℝ] P := ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (basisVec (!(b i)))
    simp only [iteratedDeriv_eq_iteratedFDeriv]
    exact DFunLike.congr_fun (L.iteratedFDeriv_comp_left ((hq0 i ▸ hdf_sm).comp 0 (hq i)) (i := n) (by simp)) _
  obtain ⟨hvd1, hvd2, hvd3, _, _⟩ := iteratedDeriv_comp_le5 hdf_sm (hq i) (hq0 i)
  have hdf_j (k : ℕ) : iteratedDeriv k (deriv (f i)) 0 = iteratedDeriv (k + 1) (f i) 0 := by
    rw [iteratedDeriv_succ']
  have hV0 : V 0 = Tvec b d i := by simp [V, Tvec, hq0 i, d, iteratedDeriv_one]
  have hV1 : iteratedDeriv 1 V 0 = (d i 1 * x1 i) • basisVec (!(b i)) := by
    rw [hV_der 1 (by decide), hvd1, hdf_j 1]; rfl
  have hV2 : iteratedDeriv 2 V 0 = (d i 1 * x2 i + d i 2 * x1 i ^ 2) • basisVec (!(b i)) := by
    rw [hV_der 2 (by decide), hvd2, hdf_j 1, hdf_j 2]; rfl
  have hV3 : iteratedDeriv 3 V 0 = (d i 1 * x3 i + 3 * d i 2 * x1 i * x2 i + d i 3 * x1 i ^ 3) • basisVec (!(b i)) := by
    rw [hV_der 3 (by decide), hvd3, hdf_j 1, hdf_j 2, hdf_j 3]; rfl
  have hrow_n (n : ℕ) : iteratedDeriv n (row1d X b f q i) 0 =
      sign i * ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) *
        inner ℝ (iteratedDeriv k V 0) (iteratedDeriv (n - k) D 0) := by
    have heq : row1d X b f q i = fun s => sign i * inner ℝ (V s) (D s) := rfl
    rw [heq, iteratedDeriv_const_mul _ ((hV_sm.inner ℝ hD_sm).of_le (by simp)),
      iteratedDeriv_inner_eq hV_sm hD_sm n]
  have he_back : sign i * inner ℝ (Tvec b d i) (Tvec b d (back i)) = -eEdge b d (back i) := by
    rw [eEdge, forward_back, sign_back, real_inner_comm]; ring
  have he_fwd : sign i * inner ℝ (Tvec b d i) (Tvec b d (forward i)) = eEdge b d i := rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [hrow_n 1, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
    simp only [Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, one_mul, zero_add,
      Nat.sub_zero, Nat.sub_self, iteratedDeriv_zero, hV0, hV1, hD_der 0, hD_der 1,
      iteratedDeriv_zero, hcf.2.1, hcb.2.1, hcf.2.2.1, hcb.2.2.1]
    simp only [cyclic, dDiag, normalCoeff, γ1, inner_sub_right, real_inner_smul_left,
      real_inner_smul_right]
    rw [mul_add, mul_sub, mul_left_comm (sign i) (x1 (forward i)), he_fwd,
      mul_left_comm (sign i) (x1 (back i)), he_back]
    ring
  · rw [hrow_n 2, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
    simp only [Nat.choose_zero_right, Nat.choose_one_right, Nat.choose_self, Nat.cast_one,
      Nat.cast_ofNat, one_mul, zero_add, Nat.sub_zero, Nat.sub_self, show 2 - 1 = 1 from rfl,
      iteratedDeriv_zero, hV0, hV1, hV2, hD_der 0, hD_der 1, hD_der 2,
      iteratedDeriv_zero, hcf.2.1, hcb.2.1, hcf.2.2.1, hcb.2.2.1, hcf.2.2.2.1, hcb.2.2.2.1]
    simp only [cyclic, dDiag, rhs2, normalCoeff, γ2, inner_sub_right, inner_add_right,
      real_inner_smul_left, real_inner_smul_right]
    have hf1 : sign i * inner ℝ (Tvec b d i) (Tvec b d (forward i)) = eEdge b d i := he_fwd
    have hb1 : sign i * inner ℝ (Tvec b d i) (Tvec b d (back i)) = -eEdge b d (back i) := he_back
    linear_combination x2 (forward i) * hf1 - x2 (back i) * hb1
  · rw [hrow_n 3, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_zero]
    simp only [Nat.choose_zero_right, Nat.choose_one_right, Nat.choose_self,
      show (3 : ℕ).choose 2 = 3 from rfl, Nat.cast_one, Nat.cast_ofNat, one_mul, zero_add,
      Nat.sub_zero, Nat.sub_self, show 3 - 1 = 2 from rfl, show 3 - 2 = 1 from rfl,
      iteratedDeriv_zero, hV0, hV1, hV2, hV3, hD_der 0, hD_der 1, hD_der 2, hD_der 3,
      iteratedDeriv_zero, hcf.2.1, hcb.2.1, hcf.2.2.1, hcb.2.2.1, hcf.2.2.2.1, hcb.2.2.2.1,
      hcf.2.2.2.2.1, hcb.2.2.2.2.1]
    simp only [cyclic, dDiag, rhs3, normalCoeff, γ3, inner_sub_right, inner_add_right,
      real_inner_smul_left, real_inner_smul_right]
    have hf1 : sign i * inner ℝ (Tvec b d i) (Tvec b d (forward i)) = eEdge b d i := he_fwd
    have hb1 : sign i * inner ℝ (Tvec b d i) (Tvec b d (back i)) = -eEdge b d (back i) := he_back
    linear_combination x3 (forward i) * hf1 - x3 (back i) * hb1

/-- Derivatives 3, 4, 5 of `action1d X b f q` at `0` equal `R3`, `R4`, `R5` when `row0 = 0` and
`cyclic (dDiag X b d) (eEdge b d) x1 = 0`. -/
theorem action1d_derivs {X : Idx → P} {b : Axis} {f : Arcs} {q : Idx → ℝ → ℝ}
    (hf0 : ∀ i, f i 0 = 0) (hf : ∀ i, ContDiffAt ℝ ∞ (f i) 0)
    (hq : ∀ i, ContDiffAt ℝ ∞ (q i) 0) (hq0 : ∀ i, q i 0 = 0)
    (hrow0 : ∀ i, row0 X b (fun j k => iteratedDeriv (k.val + 1) (f j) 0) i = 0)
    (hcyc : cyclic (dDiag X b (fun j k => iteratedDeriv (k.val + 1) (f j) 0))
      (eEdge b (fun j k => iteratedDeriv (k.val + 1) (f j) 0))
      (fun j => iteratedDeriv 1 (q j) 0) = 0) :
    let d : Jet5 := fun j k => iteratedDeriv (k.val + 1) (f j) 0
    let x1 : Six := fun j => iteratedDeriv 1 (q j) 0
    let x2 : Six := fun j => iteratedDeriv 2 (q j) 0
    let x3 : Six := fun j => iteratedDeriv 3 (q j) 0
    iteratedDeriv 3 (action1d X b f q) 0 = R3 X b d x1 ∧
    iteratedDeriv 4 (action1d X b f q) 0 = R4 X b d x1 x2 ∧
    iteratedDeriv 5 (action1d X b f q) 0 = R5 X b d x1 x2 x3 := by
  intro d x1 x2 x3
  let x4 : Six := fun j => iteratedDeriv 4 (q j) 0
  let x5 : Six := fun j => iteratedDeriv 5 (q j) 0
  have hc (i : Idx) := curve1d_derivs (X := X) (b := b) i (hf0 i) (hf i) (hq i) (hq0 i)
  have hact_n (n : ℕ) : iteratedDeriv n (action1d X b f q) 0 =
      ∑ j : Fin 3, ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) *
        inner ℝ (iteratedDeriv k (curve1d X b f q (j, true)) 0)
          (iteratedDeriv (n - k) (curve1d X b f q (j + 1, false)) 0 -
           iteratedDeriv (n - k) (curve1d X b f q (j, false)) 0) := by
    unfold action1d
    rw [iteratedDeriv_fun_sum (fun j _ => (((hc (j, true)).1.inner ℝ
      ((hc (j + 1, false)).1.sub (hc (j, false)).1)).of_le (by simp)))]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [iteratedDeriv_inner_eq (hc (j, true)).1 ((hc (j + 1, false)).1.sub (hc (j, false)).1) n]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [iteratedDeriv_fun_sub ((hc (j + 1, false)).1.of_le (by simp)) ((hc (j, false)).1.of_le (by simp))]
  -- Key cancellation helper: `∑ i, w i * (sign i * ⟨T_i, X_{fwd} - X_{back}⟩) = 0`
  have hcancel_row0 (w : Six) :
      ∑ i : Idx, sign i * inner ℝ (w i • Tvec b d i) (X (forward i) - X (back i)) = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [real_inner_smul_left, mul_left_comm]
    have h0 := hrow0 i; unfold row0 at h0; rw [h0, mul_zero]
  -- Key cancellation helper: `∑ i, w i * (d_i x1_i + e_i x1_{fwd} + e_{back} x1_{back}) = 0`
  have hcancel_cyc (w : Six) :
      ∑ i : Idx, (sign i * inner ℝ ((d i 1 * x1 i * w i) • basisVec (!(b i))) (X (forward i) - X (back i)) +
        sign i * inner ℝ (w i • Tvec b d i) (γ1 b d x1 (forward i) - γ1 b d x1 (back i))) = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    have he_back : sign i * inner ℝ (Tvec b d i) (Tvec b d (back i)) = -eEdge b d (back i) := by
      rw [eEdge, forward_back, sign_back, real_inner_comm]; ring
    have he_fwd : sign i * inner ℝ (Tvec b d i) (Tvec b d (forward i)) = eEdge b d i := rfl
    have hc_i := congrFun hcyc i
    simp only [cyclic, dDiag, normalCoeff, inner_sub_right, Pi.zero_apply] at hc_i
    simp only [γ1, inner_sub_right, real_inner_smul_left, real_inner_smul_right]
    linear_combination w i * hc_i + w i * x1 (forward i) * he_fwd - w i * x1 (back i) * he_back
  refine ⟨?_, ?_, ?_⟩
  · -- Order 3
    rw [hact_n 3]
    have hsplit : ∑ j : Fin 3, ∑ k ∈ Finset.range 4, ((3 : ℕ).choose k : ℝ) *
        inner ℝ (iteratedDeriv k (curve1d X b f q (j, true)) 0)
          (iteratedDeriv (3 - k) (curve1d X b f q (j + 1, false)) 0 -
           iteratedDeriv (3 - k) (curve1d X b f q (j, false)) 0) =
        ∑ i : Idx, sign i * inner ℝ (iteratedDeriv 3 (curve1d X b f q i) 0) (X (forward i) - X (back i)) +
        3 * ∑ i : Idx, sign i * inner ℝ (iteratedDeriv 2 (curve1d X b f q i) 0)
          (γ1 b d x1 (forward i) - γ1 b d x1 (back i)) := by
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.choose_zero_right,
        Nat.choose_one_right, show (3 : ℕ).choose 2 = 3 from rfl, Nat.choose_self,
        Nat.cast_one, Nat.cast_ofNat, one_mul, Nat.sub_zero, Nat.sub_self,
        show 3 - 1 = 2 from rfl, show 3 - 2 = 1 from rfl,
        fun i => (hc i).2.1, fun i => (hc i).2.2.1]
      have hp3 := cyclic_pair_sum (fun i => iteratedDeriv 3 (curve1d X b f q i) 0) X
      have hp2 := cyclic_pair_sum (fun i => iteratedDeriv 2 (curve1d X b f q i) 0) (γ1 b d x1)
      rw [← hp3, ← hp2, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_; ring
    rw [hsplit]
    have hr0 := hcancel_row0 x3
    have hrc := hcancel_cyc x2
    have hgoal : (∑ i : Idx, sign i * inner ℝ (iteratedDeriv 3 (curve1d X b f q i) 0) (X (forward i) - X (back i)) +
        3 * ∑ i : Idx, sign i * inner ℝ (iteratedDeriv 2 (curve1d X b f q i) 0)
          (γ1 b d x1 (forward i) - γ1 b d x1 (back i))) - R3 X b d x1 =
        (∑ i : Idx, sign i * inner ℝ (x3 i • Tvec b d i) (X (forward i) - X (back i))) +
        3 * ∑ i : Idx, (sign i * inner ℝ ((d i 1 * x1 i * x2 i) • basisVec (!(b i))) (X (forward i) - X (back i)) +
          sign i * inner ℝ (x2 i • Tvec b d i) (γ1 b d x1 (forward i) - γ1 b d x1 (back i))) := by
      unfold R3
      simp only [fun i => (hc i).2.2.2.1, fun i => (hc i).2.2.2.2.1, γ2, γ3, normalCoeff,
        inner_add_left, real_inner_smul_left, Finset.mul_sum, ← Finset.sum_add_distrib,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp only [d, x1, x2, x3]; ring
    linarith
  · -- Order 4
    rw [hact_n 4]
    have hsplit : ∑ j : Fin 3, ∑ k ∈ Finset.range 5, ((4 : ℕ).choose k : ℝ) *
        inner ℝ (iteratedDeriv k (curve1d X b f q (j, true)) 0)
          (iteratedDeriv (4 - k) (curve1d X b f q (j + 1, false)) 0 -
           iteratedDeriv (4 - k) (curve1d X b f q (j, false)) 0) =
        ∑ i : Idx, sign i * inner ℝ (iteratedDeriv 4 (curve1d X b f q i) 0) (X (forward i) - X (back i)) +
        4 * ∑ i : Idx, sign i * inner ℝ (iteratedDeriv 3 (curve1d X b f q i) 0)
          (γ1 b d x1 (forward i) - γ1 b d x1 (back i)) +
        6 * ∑ j : Fin 3, inner ℝ (γ2 b d x1 x2 (j, true))
          (γ2 b d x1 x2 (j + 1, false) - γ2 b d x1 x2 (j, false)) := by
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.choose_zero_right,
        Nat.choose_one_right, show (4 : ℕ).choose 2 = 6 from rfl, show (4 : ℕ).choose 3 = 4 from rfl,
        Nat.choose_self, Nat.cast_one, Nat.cast_ofNat, one_mul, Nat.sub_zero, Nat.sub_self,
        show 4 - 1 = 3 from rfl, show 4 - 2 = 2 from rfl, show 4 - 3 = 1 from rfl,
        fun i => (hc i).2.1, fun i => (hc i).2.2.1, fun i => (hc i).2.2.2.1]
      have hp4 := cyclic_pair_sum (fun i => iteratedDeriv 4 (curve1d X b f q i) 0) X
      have hp3 := cyclic_pair_sum (fun i => iteratedDeriv 3 (curve1d X b f q i) 0) (γ1 b d x1)
      rw [← hp4, ← hp3, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_; ring
    rw [hsplit]
    have hr0 := hcancel_row0 x4
    have hrc := hcancel_cyc x3
    have hgoal : (∑ i : Idx, sign i * inner ℝ (iteratedDeriv 4 (curve1d X b f q i) 0) (X (forward i) - X (back i)) +
        4 * ∑ i : Idx, sign i * inner ℝ (iteratedDeriv 3 (curve1d X b f q i) 0)
          (γ1 b d x1 (forward i) - γ1 b d x1 (back i)) +
        6 * ∑ j : Fin 3, inner ℝ (γ2 b d x1 x2 (j, true))
          (γ2 b d x1 x2 (j + 1, false) - γ2 b d x1 x2 (j, false))) - R4 X b d x1 x2 =
        (∑ i : Idx, sign i * inner ℝ (x4 i • Tvec b d i) (X (forward i) - X (back i))) +
        4 * ∑ i : Idx, (sign i * inner ℝ ((d i 1 * x1 i * x3 i) • basisVec (!(b i))) (X (forward i) - X (back i)) +
          sign i * inner ℝ (x3 i • Tvec b d i) (γ1 b d x1 (forward i) - γ1 b d x1 (back i))) := by
      unfold R4
      simp only [fun i => (hc i).2.2.2.2.1, fun i => (hc i).2.2.2.2.2.1, γ3, γ4Red,
        inner_add_left, real_inner_smul_left, Pi.zero_apply, zero_smul, zero_add, mul_zero,
        Finset.mul_sum, ← Finset.sum_add_distrib]
      rw [add_sub_add_right_eq_sub, sub_eq_iff_eq_add, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_; ring
    linarith
  · -- Order 5
    rw [hact_n 5]
    have hsplit : ∑ j : Fin 3, ∑ k ∈ Finset.range 6, ((5 : ℕ).choose k : ℝ) *
        inner ℝ (iteratedDeriv k (curve1d X b f q (j, true)) 0)
          (iteratedDeriv (5 - k) (curve1d X b f q (j + 1, false)) 0 -
           iteratedDeriv (5 - k) (curve1d X b f q (j, false)) 0) =
        ∑ i : Idx, sign i * inner ℝ (iteratedDeriv 5 (curve1d X b f q i) 0) (X (forward i) - X (back i)) +
        5 * ∑ i : Idx, sign i * inner ℝ (iteratedDeriv 4 (curve1d X b f q i) 0)
          (γ1 b d x1 (forward i) - γ1 b d x1 (back i)) +
        10 * ∑ j : Fin 3, (inner ℝ (γ3 b d x1 x2 x3 (j, true))
            (γ2 b d x1 x2 (j + 1, false) - γ2 b d x1 x2 (j, false)) +
          inner ℝ (γ2 b d x1 x2 (j, true))
            (γ3 b d x1 x2 x3 (j + 1, false) - γ3 b d x1 x2 x3 (j, false))) := by
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.choose_zero_right,
        Nat.choose_one_right, show (5 : ℕ).choose 2 = 10 from rfl, show (5 : ℕ).choose 3 = 10 from rfl,
        show (5 : ℕ).choose 4 = 5 from rfl, Nat.choose_self, Nat.cast_one, Nat.cast_ofNat, one_mul,
        Nat.sub_zero, Nat.sub_self, show 5 - 1 = 4 from rfl, show 5 - 2 = 3 from rfl,
        show 5 - 3 = 2 from rfl, show 5 - 4 = 1 from rfl,
        fun i => (hc i).2.1, fun i => (hc i).2.2.1, fun i => (hc i).2.2.2.1, fun i => (hc i).2.2.2.2.1]
      have hp5 := cyclic_pair_sum (fun i => iteratedDeriv 5 (curve1d X b f q i) 0) X
      have hp4 := cyclic_pair_sum (fun i => iteratedDeriv 4 (curve1d X b f q i) 0) (γ1 b d x1)
      rw [← hp5, ← hp4, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_; ring
    rw [hsplit]
    have hr0 := hcancel_row0 x5
    have hrc := hcancel_cyc x4
    have hgoal : (∑ i : Idx, sign i * inner ℝ (iteratedDeriv 5 (curve1d X b f q i) 0) (X (forward i) - X (back i)) +
        5 * ∑ i : Idx, sign i * inner ℝ (iteratedDeriv 4 (curve1d X b f q i) 0)
          (γ1 b d x1 (forward i) - γ1 b d x1 (back i)) +
        10 * ∑ j : Fin 3, (inner ℝ (γ3 b d x1 x2 x3 (j, true))
            (γ2 b d x1 x2 (j + 1, false) - γ2 b d x1 x2 (j, false)) +
          inner ℝ (γ2 b d x1 x2 (j, true))
            (γ3 b d x1 x2 x3 (j + 1, false) - γ3 b d x1 x2 x3 (j, false)))) - R5 X b d x1 x2 x3 =
        (∑ i : Idx, sign i * inner ℝ (x5 i • Tvec b d i) (X (forward i) - X (back i))) +
        5 * ∑ i : Idx, (sign i * inner ℝ ((d i 1 * x1 i * x4 i) • basisVec (!(b i))) (X (forward i) - X (back i)) +
          sign i * inner ℝ (x4 i • Tvec b d i) (γ1 b d x1 (forward i) - γ1 b d x1 (back i))) := by
      unfold R5
      simp only [fun i => (hc i).2.2.2.2.2.1, fun i => (hc i).2.2.2.2.2.2,
        inner_add_left, real_inner_smul_left, Finset.mul_sum, ← Finset.sum_add_distrib]
      rw [add_sub_add_right_eq_sub, sub_eq_iff_eq_add, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_; ring
    linarith

/-! ### Part 5: From `VanishThrough (rows X b ∘ contact f u) 0 4` to all algebraic equations -/

theorem ray_action_vanish {X : Idx → P} {b : Axis} {f : Arcs} {u : P → Six}
    (hf0 : ∀ i, f i 0 = 0) (hf : ∀ i, ContDiffAt ℝ ∞ (f i) 0)
    (hu0 : u 0 = 0) (hu : ContDiffAt ℝ ∞ u 0)
    (hfree : ∀ t : P, u t (0, false) = t 0 ∧ u t (1, false) = t 1)
    (hstat : V3.VanishThrough (rows X b ∘ contact f (fun i t => u t i)) 0 4)
    (hd_t : ∀ j : Fin 3, dDiag X b (fun i k => iteratedDeriv (k.val + 1) (f i) 0) (j, true) ≠ 0)
    (he_ne : ∀ i : Idx, eEdge b (fun i k => iteratedDeriv (k.val + 1) (f i) 0) i ≠ 0) :
    let d : Jet5 := fun i k => iteratedDeriv (k.val + 1) (f i) 0
    let dv := dDiag X b d
    let ev := eEdge b d
    (∀ i, row0 X b d i = 0) ∧
    (∀ j : Fin 3, schurDiag dv ev j = Moff dv ev j * Moff dv ev (j - 1) / Moff dv ev (j + 1)) ∧
    (∀ v : P,
      let x1 := linFormVec dv ev v
      let x2 := solveBlock4 dv ev (-rhs2 X b d x1)
      let x3 := solveBlock4 dv ev (-rhs3 X b d x1 x2)
      R3 X b d x1 = 0 ∧ R4 X b d x1 x2 = 0 ∧ R5 X b d x1 x2 x3 = 0) := by
  intro d dv ev
  have hrow_eq (v : P) (i : Idx) :
      row1d X b f (fun j s => u (s • v) j) i = fun s => (rows X b ∘ contact f (fun j t => u t j)) (s • v) i := by
    funext s; rfl
  have hrow_van (v : P) (i : Idx) (m : ℕ) (hm : m ≤ 4) :
      iteratedDeriv m (row1d X b f (fun j s => u (s • v) j) i) 0 = 0 := by
    rw [hrow_eq v i]
    have hsm_c : ContDiffAt ℝ ∞ (rows X b ∘ contact f (fun j t => u t j)) 0 := by
      refine (rows_smooth X b).contDiffAt.comp 0 ?_
      apply contDiffAt_pi.mpr; rintro ⟨j, l⟩
      have huj : ContDiffAt ℝ ∞ (fun t => u t j) 0 :=
        (ContinuousLinearMap.proj j : Six →L[ℝ] ℝ).contDiff.contDiffAt.comp 0 hu
      have h0j : u 0 j = 0 := congrFun hu0 j
      rcases fin3_cases l with rfl | rfl | rfl
      · exact huj
      · change ContDiffAt ℝ ∞ (fun t => f j (u t j)) 0
        exact (show ContDiffAt ℝ ∞ (f j) (u 0 j) by rw [h0j]; exact hf j).comp 0 huj
      · change ContDiffAt ℝ ∞ (fun t => deriv (f j) (u t j)) 0
        have hdfj : ContDiffAt ℝ ∞ (deriv (f j)) (u 0 j) := by
          rw [h0j]; simpa [iteratedDeriv_one] using contDiffAt_iteratedDeriv' (hf j) 1
        exact hdfj.comp 0 huj
    have hray : ContDiffAt ℝ ∞ (fun s : ℝ => s • v) 0 := contDiffAt_id.smul contDiffAt_const
    have hv0 : (0 : ℝ) • v = 0 := zero_smul ℝ v
    have hsm_v : ContDiffAt ℝ ∞ (rows X b ∘ contact f (fun j t => u t j)) ((0 : ℝ) • v) := by
      rwa [hv0]
    have hstat_v : VanishThrough (rows X b ∘ contact f (fun j t => u t j)) ((0 : ℝ) • v) 4 := by
      rwa [hv0]
    have hcomp := hstat_v.comp (τ := fun s : ℝ => s • v) hsm_v hray
    have h0 := hcomp m hm
    let pr : Six →L[ℝ] ℝ := ContinuousLinearMap.proj i
    have hπ := pr.iteratedFDeriv_comp_left (hsm_v.comp 0 hray) (i := m) (by simp)
    rw [iteratedDeriv_eq_iteratedFDeriv]
    have h1 := DFunLike.congr_fun hπ (fun _ => (1 : ℝ))
    rw [h0] at h1
    exact h1.trans (by change pr (0 : Six) = 0; exact map_zero pr)
  have hrow0 : ∀ i, row0 X b d i = 0 := fun i => by
    have h0 := hrow_van 0 i 0 (by decide)
    simpa [row1d, row0, Tvec, curve1d, arc, hu0, hf0, d, iteratedDeriv_one] using h0
  have hq_sm (v : P) (i : Idx) : ContDiffAt ℝ ∞ (fun s : ℝ => u (s • v) i) 0 := by
    have h1 : ContDiffAt ℝ ∞ (fun t : P => u t i) ((0 : ℝ) • v) := by
      rw [zero_smul]
      exact (ContinuousLinearMap.proj i : Six →L[ℝ] ℝ).contDiff.contDiffAt.comp 0 hu
    have hray : ContDiffAt ℝ ∞ (fun s : ℝ => s • v) 0 := contDiffAt_id.smul contDiffAt_const
    exact h1.comp 0 hray
  have hq0 (v : P) (i : Idx) : u ((0 : ℝ) • v) i = 0 := by simp [hu0]
  have hcyc_v (v : P) : cyclic dv ev (fun j => iteratedDeriv 1 (fun s : ℝ => u (s • v) j) 0) = 0 := by
    funext i
    rw [← (row1d_derivs hf0 hf (hq_sm v) (hq0 v) hrow0 i).1]
    exact hrow_van v i 1 (by decide)
  have hfree_d (v : P) (n : ℕ) :
      iteratedDeriv n (fun s : ℝ => u (s • v) (0, false)) 0 = iteratedDeriv n (fun s : ℝ => s * v 0) 0 ∧
      iteratedDeriv n (fun s : ℝ => u (s • v) (1, false)) 0 = iteratedDeriv n (fun s : ℝ => s * v 1) 0 := by
    constructor <;> congr 1 <;> funext s
    · rw [(hfree (s • v)).1]; simp
    · rw [(hfree (s • v)).2]; simp
  let e0 : P := !₂[1, 0]; let e1 : P := !₂[0, 1]
  have h01_e0 : iteratedDeriv 1 (fun s : ℝ => u (s • e0) (0, false)) 0 = 1 ∧
      iteratedDeriv 1 (fun s : ℝ => u (s • e0) (1, false)) 0 = 0 := by
    rw [(hfree_d e0 1).1, (hfree_d e0 1).2]
    simp [e0, iteratedDeriv_one]
  have h01_e1 : iteratedDeriv 1 (fun s : ℝ => u (s • e1) (0, false)) 0 = 0 ∧
      iteratedDeriv 1 (fun s : ℝ => u (s • e1) (1, false)) 0 = 1 := by
    rw [(hfree_d e1 1).1, (hfree_d e1 1).2]
    simp [e1, iteratedDeriv_one]
  obtain ⟨hrank, hlin⟩ := rank1_of_two_dim_ker hd_t he_ne (hcyc_v e0) (hcyc_v e1) h01_e0 h01_e1
  have hm_ne (j : Fin 3) : Moff dv ev j ≠ 0 := by
    unfold Moff; exact div_ne_zero (mul_ne_zero (neg_ne_zero.mpr (he_ne _)) (he_ne _)) (hd_t j)
  have hS2_ne : schurDiag dv ev 2 ≠ 0 := by
    rw [hrank 2]; exact div_ne_zero (mul_ne_zero (hm_ne _) (hm_ne _)) (hm_ne _)
  refine ⟨hrow0, hrank, ?_⟩
  intro v
  let q : Idx → ℝ → ℝ := fun j s => u (s • v) j
  have hx1_eq : (fun j => iteratedDeriv 1 (q j) 0) = linFormVec dv ev v := by
    funext i
    have hdiff : HasFDerivAt (fun t : P => u t i) (fderiv ℝ (fun t : P => u t i) 0) 0 :=
      (((ContinuousLinearMap.proj i : Six →L[ℝ] ℝ).contDiff.contDiffAt.comp 0 hu).differentiableAt (by simp)).hasFDerivAt
    have hder (w : P) : iteratedDeriv 1 (fun s : ℝ => u (s • w) i) 0 = fderiv ℝ (fun t : P => u t i) 0 w := by
      rw [iteratedDeriv_one]
      have hl : HasDerivAt (fun s : ℝ => s • w) w 0 := by simpa using (hasDerivAt_id' (0 : ℝ)).smul_const w
      exact ((show HasFDerivAt (fun t : P => u t i) (fderiv ℝ (fun t : P => u t i) 0) ((0 : ℝ) • w) by rw [zero_smul]; exact hdiff).comp_hasDerivAt 0 hl).deriv
    have hv_decomp : v = v 0 • e0 + v 1 • e1 := by ext k; fin_cases k <;> simp [e0, e1]
    calc iteratedDeriv 1 (q i) 0 = fderiv ℝ (fun t : P => u t i) 0 v := hder v
      _ = fderiv ℝ (fun t : P => u t i) 0 (v 0 • e0 + v 1 • e1) := by rw [← hv_decomp]
      _ = v 0 * iteratedDeriv 1 (fun s : ℝ => u (s • e0) i) 0 +
          v 1 * iteratedDeriv 1 (fun s : ℝ => u (s • e1) i) 0 := by
        rw [map_add, map_smul, map_smul, ← hder e0, ← hder e1]; simp
      _ = linFormVec dv ev v i := by
        rw [(hlin i).1, (hlin i).2]; simp [linFormVec, dv, ev, d, mul_comm]
  have hx2_eq : (fun j => iteratedDeriv 2 (q j) 0) = solveBlock4 dv ev (-rhs2 X b d (linFormVec dv ev v)) := by
    apply solveBlock4_unique hd_t hS2_ne
    · rw [(hfree_d v 2).1, iteratedDeriv_succ, iteratedDeriv_one]; simp
    · rw [(hfree_d v 2).2, iteratedDeriv_succ, iteratedDeriv_one]; simp
    · have h2 := (row1d_derivs hf0 hf (hq_sm v) (hq0 v) hrow0 (2, false)).2.1
      rw [hrow_van v (2, false) 2 (by decide), hx1_eq] at h2; simp only [Pi.neg_apply]; linarith
    · intro j
      have h2 := (row1d_derivs hf0 hf (hq_sm v) (hq0 v) hrow0 (j, true)).2.1
      rw [hrow_van v (j, true) 2 (by decide), hx1_eq] at h2; simp only [Pi.neg_apply]; linarith
  have hx3_eq : (fun j => iteratedDeriv 3 (q j) 0) =
      solveBlock4 dv ev (-rhs3 X b d (linFormVec dv ev v) (solveBlock4 dv ev (-rhs2 X b d (linFormVec dv ev v)))) := by
    apply solveBlock4_unique hd_t hS2_ne
    · rw [(hfree_d v 3).1, iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one]; simp
    · rw [(hfree_d v 3).2, iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one]; simp
    · have h3 := (row1d_derivs hf0 hf (hq_sm v) (hq0 v) hrow0 (2, false)).2.2
      rw [hrow_van v (2, false) 3 (by decide), hx1_eq, hx2_eq] at h3; simp only [Pi.neg_apply]; linarith
    · intro j
      have h3 := (row1d_derivs hf0 hf (hq_sm v) (hq0 v) hrow0 (j, true)).2.2
      rw [hrow_van v (j, true) 3 (by decide), hx1_eq, hx2_eq] at h3; simp only [Pi.neg_apply]; linarith
  have hact_van (m : ℕ) (hm : m ≤ 4) : iteratedDeriv (m + 1) (action1d X b f q) 0 = 0 := by
    rw [iteratedDeriv_succ', (deriv_action1d hf (hq_sm v) (hq0 v)).iteratedDeriv_eq m]
    have hsm_r (i : Idx) : ContDiffAt ℝ ∞ (row1d X b f q i) 0 := by
      have hc1 := curve1d_derivs (X := X) (b := b) (q := q) (forward i) (hf0 _) (hf _) (hq_sm v _) (hq0 v _)
      have hc2 := curve1d_derivs (X := X) (b := b) (q := q) (back i) (hf0 _) (hf _) (hq_sm v _) (hq0 v _)
      have hdf_sm : ContDiffAt ℝ ∞ (deriv (f i)) (q i 0) := by
        rw [show q i 0 = 0 from hq0 v i]
        simpa [iteratedDeriv_one] using contDiffAt_iteratedDeriv' (hf i) 1
      have hV : ContDiffAt ℝ ∞ (fun s => velocity (b i) (deriv (f i) (q i s))) 0 :=
        contDiffAt_const.add ((hdf_sm.comp 0 (hq_sm v i)).smul contDiffAt_const)
      exact contDiffAt_const.mul (hV.inner ℝ (hc1.1.sub hc2.1))
    have hsm_dq (i : Idx) : ContDiffAt ℝ ∞ (deriv (q i)) 0 := by
      simpa [iteratedDeriv_one] using contDiffAt_iteratedDeriv' (hq_sm v i) 1
    rw [iteratedDeriv_fun_sum (fun i _ => ((hsm_r i).mul (hsm_dq i)).of_le (by simp))]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [iteratedDeriv_fun_mul ((hsm_r i).of_le (by simp)) ((hsm_dq i).of_le (by simp))]
    refine Finset.sum_eq_zero fun k hk => ?_
    have hk_le : k ≤ 4 := by have := Finset.mem_range.mp hk; omega
    rw [hrow_van v i k hk_le]; ring
  obtain ⟨hR3, hR4, hR5⟩ := action1d_derivs hf0 hf (hq_sm v) (hq0 v) hrow0 (hcyc_v v)
  rw [hx1_eq] at hR3; rw [hx1_eq, hx2_eq] at hR4; rw [hx1_eq, hx2_eq, hx3_eq] at hR5
  exact ⟨hR3.symm.trans (hact_van 2 (by decide)),
    hR4.symm.trans (hact_van 3 (by decide)),
    hR5.symm.trans (hact_van 4 (by decide))⟩

/-! ### Part 6: Binary-form Vandermonde column independence and invertible minor selection -/

/-- Fixed evaluation rays `rayVal m = !₂[1, m]` for `m : Fin (n + 1)`. -/
def rayVal (m : ℕ) : P := !₂[(1 : ℝ), (m : ℝ)]

open Polynomial in
theorem binary_powers_linearIndependent {n : ℕ} {S : Finset Idx} (hcard : S.card ≤ n + 1)
    {α β : Idx → ℝ} (hnz : ∀ i ∈ S, α i ≠ 0 ∨ β i ≠ 0)
    (hsep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → α i * β j - β i * α j ≠ 0) :
    LinearIndependent ℝ (fun i : S => fun m : Fin (n + 1) => (α i.1 + (m.val : ℝ) * β i.1) ^ n) := by
  -- First prove linear independence of the polynomials `(C (α i) + C (β i) * X)^n` in `ℝ[X]`!
  have hpoly_ind : ∀ (n : ℕ) (S : Finset Idx) (_ : S.card ≤ n + 1)
      (α β : Idx → ℝ) (_ : ∀ i ∈ S, α i ≠ 0 ∨ β i ≠ 0)
      (_ : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → α i * β j - β i * α j ≠ 0) (c : S → ℝ),
      (∑ i : S, C (c i) * (C (α i.1) + C (β i.1) * X) ^ n) = 0 → ∀ i : S, c i = 0 := by
    intro n
    induction n with
    | zero =>
      intro S hcard α β _ _ c hsum i
      have h1 : S.card = 1 := le_antisymm hcard (Finset.card_pos.mpr ⟨i.1, i.2⟩)
      have huniq : ∀ j : S, j = i := fun j => by
        obtain ⟨a, ha⟩ := Finset.card_eq_one.mp h1
        have hi : i.1 = a := Finset.mem_singleton.mp (ha ▸ i.2)
        have hj : j.1 = a := Finset.mem_singleton.mp (ha ▸ j.2)
        exact Subtype.ext (hj.trans hi.symm)
      rw [Finset.sum_eq_single i (fun j _ hj => (hj (huniq j)).elim) (by simp)] at hsum
      simp only [pow_zero, mul_one, C_eq_zero] at hsum; exact hsum
    | succ n ih =>
      intro S hcard α β hnz hsep c hsum
      by_cases hβ0 : ∃ i₀ : S, β i₀.1 = 0
      · obtain ⟨i₀, hi₀⟩ := hβ0
        have hα0 : α i₀.1 ≠ 0 := (hnz i₀.1 i₀.2).resolve_right (not_not.mpr hi₀)
        -- Differentiate `hsum`: kills the constant `i₀` term and lowers degree to `n` on `S.erase i₀.1`!
        have hd := congrArg Polynomial.derivative hsum
        rw [map_zero, map_sum] at hd
        have hterm (j : S) : Polynomial.derivative (C (c j) * (C (α j.1) + C (β j.1) * X) ^ (n + 1)) =
            C ((n + 1 : ℝ) * c j * β j.1) * (C (α j.1) + C (β j.1) * X) ^ n := by
          rw [derivative_C_mul, derivative_pow, derivative_add, derivative_C, zero_add,
            derivative_C_mul, derivative_X, mul_one]
          simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, map_mul, map_add, map_natCast, map_one]; ring
        simp_rw [hterm] at hd
        let S' : Finset Idx := S.erase i₀.1
        have hS'_card : S'.card ≤ n + 1 := by
          have h1 : S'.card = S.card - 1 := Finset.card_erase_of_mem i₀.2
          have h2 : 0 < S.card := Finset.card_pos.mpr ⟨i₀.1, i₀.2⟩
          omega
        have hsub : ∀ j ∈ S', j ∈ S := fun j hj => Finset.mem_of_mem_erase hj
        let c' : S' → ℝ := fun j => (n + 1 : ℝ) * c ⟨j.1, hsub j.1 j.2⟩ * β j.1
        have hsum' : (∑ j : S', C (c' j) * (C (α j.1) + C (β j.1) * X) ^ n) = 0 := by
          rw [← hd]
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
          have hz0 : C ((n + 1 : ℝ) * c i₀ * β i₀.1) * (C (α i₀.1) + C (β i₀.1) * X) ^ n = 0 := by
            simp [hi₀]
          rw [hz0, zero_add]
          refine Finset.sum_bij (fun (j : S') _ => (⟨j.1, hsub j.1 j.2⟩ : S))
            (fun j _ => Finset.mem_erase.mpr ⟨fun h => (Finset.mem_erase.mp j.2).1 (congrArg Subtype.val h), Finset.mem_univ _⟩)
            (fun a _ b _ h => Subtype.ext (congrArg (Subtype.val : S → Idx) h))
            (fun j hj => ⟨⟨j.1, Finset.mem_erase.mpr ⟨fun h => (Finset.mem_erase.mp hj).1 (Subtype.ext h), j.2⟩⟩,
              Finset.mem_univ _, rfl⟩)
            (fun _ _ => rfl)
        have hc'0 := ih S' hS'_card α β (fun j hj => hnz j (hsub j hj))
          (fun j hj k hk hjk => hsep j (hsub j hj) k (hsub k hk) hjk) c' hsum'
        have hc_ne : ∀ j : S, j ≠ i₀ → c j = 0 := by
          intro j hji
          have hj' : j.1 ∈ S' := Finset.mem_erase.mpr ⟨fun h => hji (Subtype.ext h), j.2⟩
          have h0 := hc'0 ⟨j.1, hj'⟩
          dsimp only [c'] at h0
          have hβj : β j.1 ≠ 0 := fun hb => by
            have := hsep i₀.1 i₀.2 j.1 j.2 (fun h => hji (Subtype.ext h.symm))
            rw [hi₀, hb] at this; simp at this
          have hn1 : (n + 1 : ℝ) ≠ 0 := by positivity
          exact (mul_eq_zero.mp ((mul_eq_zero.mp h0).resolve_right hβj)).resolve_left hn1
        intro j
        by_cases hji : j = i₀
        · subst hji
          rw [Finset.sum_eq_single j (fun k _ hk => by rw [hc_ne k hk]; simp) (by simp)] at hsum
          rw [hi₀, map_zero, zero_mul, add_zero, ← map_pow, ← map_mul, C_eq_zero] at hsum
          exact (mul_eq_zero.mp hsum).resolve_right (pow_ne_zero _ hα0)
        · exact hc_ne j hji
      · push Not at hβ0
        -- All `β i ≠ 0`! Extract Vandermonde coefficients of `t_i = α i / β i`!
        let e : Fin S.card ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
        let t : Fin S.card → ℝ := fun k => α (e k).1 / β (e k).1
        let w : Fin S.card → ℝ := fun k => c (e k) * β (e k).1 ^ (n + 1)
        have ht_inj : Function.Injective t := by
          intro a b hab
          by_contra hne
          have hne' : (e a).1 ≠ (e b).1 := fun h => hne (e.injective (Subtype.ext h))
          have hba := hβ0 (e a); have hbb := hβ0 (e b)
          have hsep' := hsep _ (e a).2 _ (e b).2 hne'
          dsimp only [t] at hab
          rw [div_eq_div_iff hba hbb] at hab
          exact hsep' (by linarith)
        have hvm_col : ∀ r : Fin S.card, ∑ k : Fin S.card, w k * t k ^ r.val = 0 := by
          intro r
          have hr_le : r.val ≤ n + 1 := by omega
          have hcoeff := congrArg (fun p : ℝ[X] => p.coeff (n + 1 - r.val)) hsum
          rw [coeff_zero, finsetSum_coeff] at hcoeff
          have hterm (j : S) : (C (c j) * (C (α j.1) + C (β j.1) * X) ^ (n + 1)).coeff (n + 1 - r.val) =
              ((n + 1).choose r.val : ℝ) * (c j * β j.1 ^ (n + 1)) * (α j.1 / β j.1) ^ r.val := by
            rw [coeff_C_mul, add_comm (C (α j.1)), add_pow, finsetSum_coeff]
            have h1 : ∀ m ∈ Finset.range (n + 2),
                ((C (β j.1) * X) ^ m * C (α j.1) ^ (n + 1 - m) * ((n + 1).choose m : ℝ[X])).coeff (n + 1 - r.val) =
                if m = n + 1 - r.val then β j.1 ^ m * α j.1 ^ (n + 1 - m) * ((n + 1).choose m : ℝ) else 0 := by
              intro m _
              have heqp : (C (β j.1) * X) ^ m * C (α j.1) ^ (n + 1 - m) * ((n + 1).choose m : ℝ[X]) =
                  C (β j.1 ^ m * α j.1 ^ (n + 1 - m) * ((n + 1).choose m : ℝ)) * X ^ m := by
                rw [mul_pow, ← C_pow, ← C_pow, show ((n + 1).choose m : ℝ[X]) = C ((n + 1).choose m : ℝ) by simp,
                  map_mul, map_mul]; ring
              rw [heqp, coeff_C_mul, coeff_X_pow]
              by_cases hm : m = n + 1 - r.val <;> simp [hm, eq_comm]
            rw [Finset.sum_congr rfl h1, Finset.sum_ite_eq' (Finset.range (n + 2)) (n + 1 - r.val),
              ite_eq_left (Finset.mem_range.mpr (by omega))]
            have hchoose : (n + 1).choose (n + 1 - r.val) = (n + 1).choose r.val :=
              Nat.choose_symm hr_le
            have hsub2 : n + 1 - (n + 1 - r.val) = r.val := Nat.sub_sub_self hr_le
            have hβj := hβ0 j
            rw [hchoose, hsub2, div_pow]
            have hpow : β j.1 ^ (n + 1 - r.val) * β j.1 ^ r.val = β j.1 ^ (n + 1) := by
              rw [← pow_add, Nat.sub_add_cancel hr_le]
            field_simp [hβj]
            rw [← hpow]; ring
          simp_rw [hterm] at hcoeff
          rw [← e.sum_comp] at hcoeff
          have hch_ne : ((n + 1).choose r.val : ℝ) ≠ 0 := by
            exact Nat.cast_ne_zero.mpr (Nat.choose_pos hr_le).ne'
          have hfac : ((n + 1).choose r.val : ℝ) * ∑ k : Fin S.card, w k * t k ^ r.val = 0 := by
            rw [Finset.mul_sum]; convert hcoeff using 2 with k; dsimp only [w, t]; ring
          exact (mul_eq_zero.mp hfac).resolve_left hch_ne
        have hdet_ne : (Matrix.vandermonde t).transpose.det ≠ 0 := by
          rw [Matrix.det_transpose, Matrix.det_vandermonde]
          refine Finset.prod_ne_zero_iff.mpr fun a _ => Finset.prod_ne_zero_iff.mpr fun b hb => ?_
          have hne : a ≠ b := (Finset.mem_Ioi.mp hb).ne
          exact sub_ne_zero.mpr fun h => hne (ht_inj h.symm)
        have hmul0 : (Matrix.vandermonde t).transpose.mulVec w = 0 := by
          funext r; simpa [Matrix.mulVec, dotProduct, Matrix.vandermonde, mul_comm] using hvm_col r
        have hw0 : w = 0 := Matrix.eq_zero_of_mulVec_eq_zero hdet_ne hmul0
        intro j
        have hk := congrFun hw0 (e.symm j)
        simp only [w, Equiv.apply_symm_apply, Pi.zero_apply] at hk
        exact (mul_eq_zero.mp hk).resolve_right (pow_ne_zero _ (hβ0 j))
  -- Now pass from evaluation at `m = 0..n` to polynomial identity!
  rw [Fintype.linearIndependent_iff]
  intro c hsum
  let P : ℝ[X] := ∑ i : S, C (c i) * (C (α i.1) + C (β i.1) * X) ^ n
  have hdeg : P.natDegree < (Finset.image (fun m : Fin (n + 1) => (m.val : ℝ)) Finset.univ).card := by
    have hcard_img : (Finset.image (fun m : Fin (n + 1) => (m.val : ℝ)) Finset.univ).card = n + 1 := by
      rw [Finset.card_image_of_injective _ (fun a b h => Fin.ext (Nat.cast_injective h)), Finset.card_univ, Fintype.card_fin]
    rw [hcard_img]
    refine lt_of_le_of_lt (Polynomial.natDegree_sum_le _ _) ?_
    rw [Finset.fold_max_lt]
    refine ⟨Nat.zero_lt_succ n, fun i _ => ?_⟩
    have h1 : (C (c i) * (C (α i.1) + C (β i.1) * X) ^ n).natDegree ≤ ((C (α i.1) + C (β i.1) * X) ^ n).natDegree :=
      Polynomial.natDegree_C_mul_le _ _
    have h2 : ((C (α i.1) + C (β i.1) * X) ^ n).natDegree ≤ n * (C (α i.1) + C (β i.1) * X).natDegree :=
      Polynomial.natDegree_pow_le
    have h3 : (C (α i.1) + C (β i.1) * X).natDegree ≤ 1 := by
      refine (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) ?_)
      exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
    have h4 : n * (C (α i.1) + C (β i.1) * X).natDegree ≤ n := by nlinarith
    exact lt_of_le_of_lt (h1.trans (h2.trans h4)) (Nat.lt_succ_self n)
  have hP0 : P = 0 := by
    apply Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' P
      (Finset.image (fun m : Fin (n + 1) => (m.val : ℝ)) Finset.univ)
    · intro x hx
      obtain ⟨m, _, rfl⟩ := Finset.mem_image.mp hx
      have hm := congrFun hsum m
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hm
      dsimp only [P]
      rw [eval_finsetSum]
      convert hm using 2 with i
      simp only [eval_mul, eval_pow, eval_add, eval_C, eval_X]; ring
    · exact hdeg
  exact hpoly_ind n S hcard α β hnz hsep c hP0

/-- Selection of an invertible `S.card × S.card` minor from the `(n + 1)` fixed evaluation rays! -/
theorem vandermonde_exists_minor {n : ℕ} {S : Finset Idx} (hcard : S.card ≤ n + 1)
    {α β : Idx → ℝ} (hnz : ∀ i ∈ S, α i ≠ 0 ∨ β i ≠ 0)
    (hsep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → α i * β j - β i * α j ≠ 0) :
    ∃ r : S → Fin (n + 1),
      (Matrix.of fun (a b : S) => (α b.1 + ((r a).val : ℝ) * β b.1) ^ n).det ≠ 0 := by
  let M : Matrix (Fin (n + 1)) S ℝ := Matrix.of fun m i => (α i.1 + (m.val : ℝ) * β i.1) ^ n
  have hcol : LinearIndependent ℝ (fun i : S => fun m : Fin (n + 1) => M m i) :=
    binary_powers_linearIndependent hcard hnz hsep
  -- Row rank = column rank = `S.card`, so `span` of rows has `finrank = S.card`!
  have hspan_rows : Submodule.span ℝ (Set.range (fun m : Fin (n + 1) => M m)) = ⊤ := by
    by_contra hne
    obtain ⟨φ, hφ_ne, hφ_ker⟩ :=
      Submodule.exists_le_ker_of_lt_top (Submodule.span ℝ (Set.range (fun m : Fin (n + 1) => M m)))
        (lt_top_iff_ne_top.mpr hne)
    let v : S → ℝ := fun i => φ (Pi.single i 1)
    have hv_ne : v ≠ 0 := fun h0 => hφ_ne (LinearMap.ext fun w => by
      have hw : w = ∑ i : S, w i • Pi.single i (1 : ℝ) := by
        funext j; simp [Finset.sum_apply, Pi.single_apply]
      rw [hw, map_sum]; refine Finset.sum_eq_zero fun i _ => ?_
      rw [map_smul, show φ (Pi.single i 1) = v i from rfl, h0, Pi.zero_apply, smul_zero])
    have hmv : ∀ m : Fin (n + 1), ∑ i : S, v i * M m i = 0 := by
      intro m
      have hmem : M m ∈ LinearMap.ker φ := hφ_ker (Submodule.subset_span ⟨m, rfl⟩)
      have hm_eq : M m = ∑ i : S, M m i • Pi.single i (1 : ℝ) := by
        funext j; simp [Finset.sum_apply, Pi.single_apply]
      rw [LinearMap.mem_ker, hm_eq, map_sum] at hmem
      simpa [v, smul_eq_mul, mul_comm] using hmem
    have hv0 : ∀ i : S, v i = 0 := (Fintype.linearIndependent_iff.mp hcol) v (by
      funext m; simpa [Finset.sum_apply, smul_eq_mul] using hmv m)
    exact hv_ne (funext hv0)
  -- Extract a basis of `S → ℝ` from the spanning family `{M m : m ∈ Fin (n + 1)}`!
  obtain ⟨t, ht_sub, ht_span, ht_ind⟩ := exists_linearIndependent ℝ (Set.range (fun m : Fin (n + 1) => M m))
  have ht_fin : t.Finite := (Set.finite_range _).subset ht_sub
  have : Fintype t := ht_fin.fintype
  let tF : Finset (S → ℝ) := ht_fin.toFinset
  have htF_card : tF.card = Fintype.card S := by
    have hfin := finrank_span_eq_card (R := ℝ) ht_ind
    have hspan_top : Submodule.span ℝ t = ⊤ := by
      rw [ht_span, hspan_rows]
    rw [show Set.range (fun x : t => (x : S → ℝ)) = t by ext x; simp, hspan_top, finrank_top,
      Module.finrank_pi] at hfin
    have hcard_eq : tF.card = Fintype.card t := Set.Finite.card_toFinset ht_fin
    exact hcard_eq.trans hfin.symm
  have he : S ≃ tF := Fintype.equivOfCardEq (by simp [htF_card])
  have hmem_rng (a : S) : (he a : S → ℝ) ∈ Set.range (fun m : Fin (n + 1) => M m) :=
    ht_sub (ht_fin.mem_toFinset.mp (he a).2)
  choose r hr using hmem_rng
  refine ⟨r, ?_⟩
  let A : Matrix S S ℝ := Matrix.of fun a b => M (r a) b
  change A.det ≠ 0
  have hrows_ind : LinearIndependent ℝ (fun a : S => A a) := by
    have heq : (fun a : S => A a) = (fun x : t => (x : S → ℝ)) ∘ fun a => ⟨(he a).1, ht_fin.mem_toFinset.mp (he a).2⟩ := by
      funext a; exact hr a
    rw [heq]
    exact ht_ind.comp _ fun a₁ a₂ h => he.injective (Subtype.ext (congrArg (Subtype.val : t → S → ℝ) h))
  intro hdet0
  obtain ⟨w, hw_ne, hwm⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr (show A.transpose.det = 0 by rwa [Matrix.det_transpose])
  have hlin0 : ∑ a : S, w a • A a = 0 := by
    funext b
    have := congrFun hwm b
    simpa [Matrix.mulVec, dotProduct, Finset.sum_apply, smul_eq_mul, mul_comm] using this
  have hw0 := Fintype.linearIndependent_iff.mp hrows_ind w hlin0
  exact hw_ne (funext hw0)

end MinkowskiBilliard.V4
