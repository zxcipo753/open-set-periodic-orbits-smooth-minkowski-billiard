module

public import MinkowskiBilliardLean.V4.ActionJet5

/-! Explicit algebraic higher-jet reconstruction (`solveJetSlice`, `reconstructJet5`),
smoothness of matrix inverses and 5-jet solvers, and the projective line-coincidence
trichotomy (`h ≥ 5`, `h = 4`, `h = 3`) for `Order4Config`. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff
namespace MinkowskiBilliard.V4

open V3 V3.Planar

theorem fin2_cases' (k : Fin 2) : k = 0 ∨ k = 1 := by
  rcases k with ⟨k, hk⟩
  interval_cases k <;> [left; right] <;> rfl

theorem fin3_cases' (j : Fin 3) : j = 0 ∨ j = 1 ∨ j = 2 := by
  rcases j with ⟨j, hj⟩
  interval_cases j <;> [left; (right; left); (right; right)] <;> rfl

theorem fin5_cases' (k : Fin 5) : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by
  rcases k with ⟨k, hk⟩
  interval_cases k
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))

/-- 2D determinant `u₀ v₁ - u₁ v₀` and 90°-rotation `J(x, y) = (-y, x)`. -/
def det2 (u v : P) : ℝ := u 0 * v 1 - u 1 * v 0

def rotJ (u : P) : P := !₂[-u 1, u 0]

theorem inner_rotJ_eq_det2 (u v : P) : inner ℝ u (rotJ v) = det2 v u := by
  simp [det2, rotJ, PiLp.inner_apply, Fin.sum_univ_two]; ring

theorem inner_rotJ_self (u : P) : inner ℝ u (rotJ u) = 0 := by
  simp [rotJ, PiLp.inner_apply, Fin.sum_univ_two]; ring

theorem det2_antisymm (u v : P) : det2 u v = -det2 v u := by
  unfold det2; ring

theorem det2_self (u : P) : det2 u u = 0 := by
  unfold det2; ring

theorem det2_add_left (u v w : P) : det2 (u + v) w = det2 u w + det2 v w := by
  simp [det2]; ring

theorem det2_add_right (u v w : P) : det2 u (v + w) = det2 u v + det2 u w := by
  simp [det2]; ring

theorem det2_smul_left (c : ℝ) (u v : P) : det2 (c • u) v = c * det2 u v := by
  simp [det2]; ring

theorem det2_smul_right (c : ℝ) (u v : P) : det2 u (c • v) = c * det2 u v := by
  simp [det2]; ring

theorem det2_rotJ_right (u v : P) : det2 u (rotJ v) = inner ℝ u v := by
  simp [det2, rotJ, PiLp.inner_apply, Fin.sum_univ_two]; ring

theorem rotJ_smooth : ContDiff ℝ ∞ rotJ := by
  apply contDiff_euclidean.mpr; intro i; fin_cases i
  · exact (EuclideanSpace.proj (1 : Fin 2) : P →L[ℝ] ℝ).contDiff.neg
  · exact (EuclideanSpace.proj (0 : Fin 2) : P →L[ℝ] ℝ).contDiff

theorem det2_smooth {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u v : E → P} (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) :
    ContDiff ℝ ∞ (fun x => det2 (u x) (v x)) := by
  have hu0 := (EuclideanSpace.proj (0 : Fin 2) : P →L[ℝ] ℝ).contDiff.comp hu
  have hu1 := (EuclideanSpace.proj (1 : Fin 2) : P →L[ℝ] ℝ).contDiff.comp hu
  have hv0 := (EuclideanSpace.proj (0 : Fin 2) : P →L[ℝ] ℝ).contDiff.comp hv
  have hv1 := (EuclideanSpace.proj (1 : Fin 2) : P →L[ℝ] ℝ).contDiff.comp hv
  exact (hu0.mul hv1).sub (hu1.mul hv0)

/-- Cramér identity in `ℝ²`: if `det2 v w ≠ 0`, any `u` expands uniquely in `v, w`. -/
theorem planar_cramer {u v w : P} (h : det2 v w ≠ 0) :
    u = (det2 u w / det2 v w) • v + (det2 v u / det2 v w) • w := by
  have h' : w 1 * v 0 - w 0 * v 1 ≠ 0 := by intro e; apply h; unfold det2; linarith
  ext k
  rcases fin2_cases' k with rfl | rfl <;>
    (simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; unfold det2 at h ⊢; field_simp [h, h']; ring)

/-- If `⟨u, w⟩ = 0` and `w ≠ 0`, then `u` is a multiple of `rotJ w`. -/
theorem eq_smul_rotJ_of_inner_zero {u w : P} (h : inner ℝ u w = 0) (hw : w ≠ 0) :
    ∃ c : ℝ, u = c • rotJ w := by
  have hw2 : w 0 ^ 2 + w 1 ^ 2 ≠ 0 := by
    intro h0
    have h0' : w 0 = 0 ∧ w 1 = 0 := by
      constructor <;> nlinarith [sq_nonneg (w 0), sq_nonneg (w 1)]
    exact hw (by ext k; rcases fin2_cases' k with rfl | rfl <;> simp [h0'.1, h0'.2])
  refine ⟨det2 w u / (w 0 ^ 2 + w 1 ^ 2), ?_⟩
  rw [PiLp.inner_apply, Fin.sum_univ_two] at h
  simp only [RCLike.inner_apply, conj_trivial] at h
  ext k
  rcases fin2_cases' k with rfl | rfl
  · simp only [PiLp.smul_apply, smul_eq_mul, rotJ, Matrix.cons_val_zero, det2]
    field_simp [hw2]; linear_combination w 0 * h
  · simp only [PiLp.smul_apply, smul_eq_mul, rotJ, Matrix.cons_val_one, Matrix.cons_val_zero, det2]
    field_simp [hw2]; linear_combination w 1 * h

/-! ### Part 1: Abstract `Order4Config` capturing fifth-order order-4 obstructions -/

/-- Normalized 5th-order planar configuration whose `true` side carries the target
support jets (with all three `dDiag (j, true) < 0` and `X (0, false) = 0, ‖X (1, false)‖ = 1`).
Both norms (`dualBody F` on `true`) and positively curved tables (`-Ω` on `true`)
reduce to `Order4Config`! -/
structure Order4Config (b : Axis) (σ : Fin 3 → Bool) where
  X : Idx → P
  d : Jet5
  pos0 : X (0, false) = 0
  pos1 : ‖X (1, false)‖ = 1
  side_nondeg : det2 (X (1, false) - X (0, false)) (X (2, false) - X (1, false)) ≠ 0
  mom_nondeg : det2 (X (2, true) - X (0, true)) (X (0, true) - X (1, true)) ≠ 0
  signs : ∀ j : Fin 3,
    inner ℝ (X (j + 1, false) - X (j, false)) (X (j - 1, true) - X (j, true)) < 0 ∧
    0 < inner ℝ (X (j + 1, false) - X (j, false)) (X (j, true) - X (j + 1, true))
  normal_ne : ∀ i : Idx, normalCoeff X b i ≠ 0
  edge_ne : ∀ i : Idx, eEdge b d i ≠ 0
  curv_true : ∀ j : Fin 3, dDiag X b d (j, true) < 0
  curv_false : ∀ j : Fin 3, dDiag X b d (j, false) ≤ 0
  row0_eq : ∀ i : Idx, row0 X b d i = 0
  rank1 : ∀ j : Fin 3,
    schurDiag (dDiag X b d) (eEdge b d) j =
      Moff (dDiag X b d) (eEdge b d) j * Moff (dDiag X b d) (eEdge b d) (j - 1) /
      Moff (dDiag X b d) (eEdge b d) (j + 1)
  vanish : ∀ v : P,
    let dv := dDiag X b d
    let ev := eEdge b d
    let x1 := linFormVec dv ev v
    let x2 := solveBlock4 dv ev (-rhs2 X b d x1)
    let x3 := solveBlock4 dv ev (-rhs3 X b d x1 x2)
    R3 X b d x1 = 0 ∧ R4 X b d x1 x2 = 0 ∧ R5 X b d x1 x2 x3 = 0
  sep : Pairwise fun j₁ j₂ : Fin 3 =>
    direction (graphToAngle (b (j₁, true)) (σ j₁) (d (j₁, true))) ≠
      direction (graphToAngle (b (j₂, true)) (σ j₂) (d (j₂, true))) ∧
    direction (graphToAngle (b (j₁, true)) (σ j₁) (d (j₁, true))) ≠
      -direction (graphToAngle (b (j₂, true)) (σ j₂) (d (j₂, true)))

/-- Projective coincidence determinant of two linear forms `ℓ_i, ℓ_j`. -/
def lineDet (dv ev : Six) (i j : Idx) : ℝ :=
  (linForm dv ev i).1 * (linForm dv ev j).2 - (linForm dv ev i).2 * (linForm dv ev j).1

namespace Order4Config

variable {b : Axis} {σ : Fin 3 → Bool} (C : Order4Config b σ)

theorem d_true_ne (j : Fin 3) : C.d (j, true) 1 ≠ 0 := by
  have h := (C.curv_true j).ne
  unfold dDiag at h
  exact right_ne_zero_of_mul h

theorem dDiag_true_ne (j : Fin 3) : dDiag C.X b C.d (j, true) ≠ 0 := (C.curv_true j).ne

theorem Moff_ne (j : Fin 3) : Moff (dDiag C.X b C.d) (eEdge b C.d) j ≠ 0 := by
  unfold Moff
  exact div_ne_zero (mul_ne_zero (neg_ne_zero.mpr (C.edge_ne _)) (C.edge_ne _)) (C.dDiag_true_ne j)

theorem schurDiag2_ne : schurDiag (dDiag C.X b C.d) (eEdge b C.d) 2 ≠ 0 := by
  rw [C.rank1 2]
  exact div_ne_zero (mul_ne_zero (C.Moff_ne _) (C.Moff_ne _)) (C.Moff_ne _)

theorem slope_eq (i : Idx) :
    C.d i 0 = -inner ℝ (basisVec (b i)) (C.X (forward i) - C.X (back i)) /
      inner ℝ (basisVec (!(b i))) (C.X (forward i) - C.X (back i)) := by
  have hr := C.row0_eq i
  have hsign : sign i ≠ 0 := by unfold sign; split <;> norm_num
  have hnc := C.normal_ne i
  unfold normalCoeff at hnc
  have hden : inner ℝ (basisVec (!(b i))) (C.X (forward i) - C.X (back i)) ≠ 0 :=
    right_ne_zero_of_mul hnc
  unfold row0 Tvec velocity at hr
  rw [inner_add_left, real_inner_smul_left] at hr
  have hr' : inner ℝ (basisVec (b i)) (C.X (forward i) - C.X (back i)) +
      C.d i 0 * inner ℝ (basisVec (!(b i))) (C.X (forward i) - C.X (back i)) = 0 :=
    (mul_eq_zero.mp hr).resolve_left hsign
  field_simp [hden]; linarith

/-- Explicit formula for `d (j, false) 1` from `rank1`. -/
theorem d_false1_eq (j : Fin 3) :
    let dv := dDiag C.X b C.d
    let ev := eEdge b C.d
    C.d (j, false) 1 = (ev (j, false) ^ 2 / dv (j, true) + ev (j - 1, true) ^ 2 / dv (j - 1, true) +
      Moff dv ev j * Moff dv ev (j - 1) / Moff dv ev (j + 1)) / normalCoeff C.X b (j, false) := by
  have hr := C.rank1 j
  unfold schurDiag at hr
  have hnc := C.normal_ne (j, false)
  have hdv : dDiag C.X b C.d (j, false) = normalCoeff C.X b (j, false) * C.d (j, false) 1 := rfl
  rw [hdv] at hr
  field_simp [hnc]; linarith

theorem linForm_ne_zero (i : Idx) :
    (linForm (dDiag C.X b C.d) (eEdge b C.d) i).1 ≠ 0 ∨
    (linForm (dDiag C.X b C.d) (eEdge b C.d) i).2 ≠ 0 := by
  have hM0 := C.Moff_ne 0; have hM1 := C.Moff_ne 1; have hM2 := C.Moff_ne 2
  have hd0 := C.dDiag_true_ne 0; have hd1 := C.dDiag_true_ne 1; have hd2 := C.dDiag_true_ne 2
  have he := C.edge_ne
  have h10 : ((1 : Fin 3) = 0) = False := by decide
  have h20 : ((2 : Fin 3) = 0) = False := by decide
  have h21 : ((2 : Fin 3) = 1) = False := by decide
  rcases i with ⟨j, k⟩
  cases k with
  | false =>
    rcases fin3_cases' j with rfl | rfl | rfl
    · left; simp [linForm, linFormPos]
    · right; simp [linForm, linFormPos, h10]
    · left; simp only [linForm, linFormPos, h20, h21, ↓reduceIte]
      exact div_ne_zero (neg_ne_zero.mpr hM0) hM1
  | true =>
    rcases fin3_cases' j with rfl | rfl | rfl
    · left
      simp only [linForm, linFormPos, show (0 : Fin 3) + 1 = 1 by decide, h10, ↓reduceIte,
        mul_one, mul_zero, add_zero]
      exact div_ne_zero (neg_ne_zero.mpr (he (0, false))) hd0
    · left
      simp only [linForm, linFormPos, show (1 : Fin 3) + 1 = 2 by decide, h10, h20, h21, ↓reduceIte,
        mul_zero, zero_add]
      have hnum : -(eEdge b C.d (1, true) * (-Moff (dDiag C.X b C.d) (eEdge b C.d) 0 /
          Moff (dDiag C.X b C.d) (eEdge b C.d) 1)) ≠ 0 :=
        neg_ne_zero.mpr (mul_ne_zero (he (1, true)) (div_ne_zero (neg_ne_zero.mpr hM0) hM1))
      exact div_ne_zero hnum hd1
    · right
      simp only [linForm, linFormPos, show (2 : Fin 3) + 1 = 0 by decide, h20, h21, ↓reduceIte,
        mul_zero, add_zero]
      have hnum : -(eEdge b C.d (2, false) * (-Moff (dDiag C.X b C.d) (eEdge b C.d) 0 /
          Moff (dDiag C.X b C.d) (eEdge b C.d) 2)) ≠ 0 :=
        neg_ne_zero.mpr (mul_ne_zero (he (2, false)) (div_ne_zero (neg_ne_zero.mpr hM0) hM2))
      exact div_ne_zero hnum hd2

theorem lineDet_pos_ne {j₁ j₂ : Fin 3} (hj : j₁ ≠ j₂) :
    lineDet (dDiag C.X b C.d) (eEdge b C.d) (j₁, false) (j₂, false) ≠ 0 := by
  have hM0 := C.Moff_ne 0; have hM1 := C.Moff_ne 1; have hM2 := C.Moff_ne 2
  have h10 : ((1 : Fin 3) = 0) = False := by decide
  have h20 : ((2 : Fin 3) = 0) = False := by decide
  have h21 : ((2 : Fin 3) = 1) = False := by decide
  rcases fin3_cases' j₁ with rfl | rfl | rfl <;> rcases fin3_cases' j₂ with rfl | rfl | rfl
  · exact (hj rfl).elim
  · simp [lineDet, linForm, linFormPos, h10]
  · simp only [lineDet, linForm, linFormPos, h20, h21, ↓reduceIte, one_mul, zero_mul, sub_zero]
    exact div_ne_zero (neg_ne_zero.mpr hM0) hM2
  · simp [lineDet, linForm, linFormPos, h10]
  · exact (hj rfl).elim
  · simp only [lineDet, linForm, linFormPos, h10, h20, h21, ↓reduceIte, zero_mul, one_mul, zero_sub]
    exact neg_ne_zero.mpr (div_ne_zero (neg_ne_zero.mpr hM0) hM1)
  · simp only [lineDet, linForm, linFormPos, h20, h21, ↓reduceIte, mul_zero, mul_one, zero_sub]
    exact neg_ne_zero.mpr (div_ne_zero (neg_ne_zero.mpr hM0) hM2)
  · simp only [lineDet, linForm, linFormPos, h10, h20, h21, ↓reduceIte, mul_one, mul_zero, sub_zero]
    exact div_ne_zero (neg_ne_zero.mpr hM0) hM1
  · exact (hj rfl).elim

theorem lineDet_incident_ne (j : Fin 3) :
    lineDet (dDiag C.X b C.d) (eEdge b C.d) (j, true) (j, false) ≠ 0 ∧
    lineDet (dDiag C.X b C.d) (eEdge b C.d) (j, true) (j + 1, false) ≠ 0 := by
  let dv := dDiag C.X b C.d; let ev := eEdge b C.d
  have hM0 := C.Moff_ne 0; have hM1 := C.Moff_ne 1; have hM2 := C.Moff_ne 2
  have hd0 := C.dDiag_true_ne 0; have hd1 := C.dDiag_true_ne 1; have hd2 := C.dDiag_true_ne 2
  have he := C.edge_ne
  have h10 : ((1 : Fin 3) = 0) = False := by decide
  have h20 : ((2 : Fin 3) = 0) = False := by decide
  have h21 : ((2 : Fin 3) = 1) = False := by decide
  rcases fin3_cases' j with rfl | rfl | rfl
  · constructor
    · simp only [lineDet, linForm, linFormPos, show (0 : Fin 3) + 1 = 1 by decide, h10, ↓reduceIte,
        mul_zero, mul_one, zero_add, add_zero, zero_sub, neg_div, neg_neg]
      exact div_ne_zero (he (0, true)) hd0
    · simp only [lineDet, linForm, linFormPos, show (0 : Fin 3) + 1 = 1 by decide, h10, ↓reduceIte,
        mul_one, mul_zero, add_zero, sub_zero]
      exact div_ne_zero (neg_ne_zero.mpr (he (0, false))) hd0
  · constructor
    · simp only [lineDet, linForm, linFormPos, show (1 : Fin 3) + 1 = 2 by decide, h10, h20, h21, ↓reduceIte,
        mul_zero, mul_one, zero_add, sub_zero]
      exact div_ne_zero (neg_ne_zero.mpr (mul_ne_zero (he (1, true)) (div_ne_zero (neg_ne_zero.mpr hM0) hM1))) hd1
    · change lineDet dv ev (1, true) (2, false) ≠ 0
      have h1 : lineDet dv ev (1, true) (2, false) =
          -(ev (1, false) / dv (1, true)) * (Moff dv ev 0 / Moff dv ev 1) := by
        simp only [lineDet, linForm, linFormPos, show (1 : Fin 3) + 1 = 2 by decide, h10, h20, h21, ↓reduceIte]
        field_simp [hd1, hM1, hM2]; ring
      rw [h1]; exact mul_ne_zero (neg_ne_zero.mpr (div_ne_zero (he (1, false)) hd1)) (div_ne_zero hM0 hM1)
  · constructor
    · change lineDet dv ev (2, true) (2, false) ≠ 0
      have h1 : lineDet dv ev (2, true) (2, false) =
          (ev (2, true) / dv (2, true)) * (Moff dv ev 0 / Moff dv ev 2) := by
        simp only [lineDet, linForm, linFormPos, show (2 : Fin 3) + 1 = 0 by decide, h20, h21, ↓reduceIte]
        field_simp [hd2, hM1, hM2]; ring
      rw [h1]; exact mul_ne_zero (div_ne_zero (he (2, true)) hd2) (div_ne_zero hM0 hM2)
    · simp only [lineDet, linForm, linFormPos, show (2 : Fin 3) + 1 = 0 by decide, h20, h21, ↓reduceIte,
        mul_zero, mul_one, add_zero, zero_sub, neg_div, neg_neg]
      exact div_ne_zero (mul_ne_zero (he (2, false)) (neg_ne_zero.mpr (div_ne_zero hM0 hM2))) hd2

/-- Opposite-coincidence ratio identity: `lineDet (j, true) (j - 1, false) = 0` solves
`dDiag (j + 2, true)` rationally from `dDiag (j + 1, true)`! -/
theorem opposite_coincide_iff (j : Fin 3) :
    lineDet (dDiag C.X b C.d) (eEdge b C.d) (j, true) (j - 1, false) = 0 ↔
    dDiag C.X b C.d (j + 2, true) =
      (eEdge b C.d (j, true) * eEdge b C.d (j + 2, false) * eEdge b C.d (j + 2, true)) /
      (eEdge b C.d (j, false) * eEdge b C.d (j + 1, false) * eEdge b C.d (j + 1, true)) *
      dDiag C.X b C.d (j + 1, true) := by
  let dv := dDiag C.X b C.d; let ev := eEdge b C.d
  have hd0 := C.dDiag_true_ne 0; have hd1 := C.dDiag_true_ne 1; have hd2 := C.dDiag_true_ne 2
  have he0f := C.edge_ne (0, false); have he0t := C.edge_ne (0, true)
  have he1f := C.edge_ne (1, false); have he1t := C.edge_ne (1, true)
  have he2f := C.edge_ne (2, false); have he2t := C.edge_ne (2, true)
  have h10 : ((1 : Fin 3) = 0) = False := by decide
  have h20 : ((2 : Fin 3) = 0) = False := by decide
  have h21 : ((2 : Fin 3) = 1) = False := by decide
  rcases fin3_cases' j with rfl | rfl | rfl
  · simp only [lineDet, linForm, linFormPos, show (0 : Fin 3) + 1 = 1 by decide,
      show (0 : Fin 3) - 1 = 2 by decide, show (0 : Fin 3) + 2 = 2 by decide, h10, h20, h21, ↓reduceIte]
    unfold Moff
    constructor <;> intro h <;> field_simp [hd0, hd1, hd2, he0f, he0t, he1f, he1t, he2f, he2t] at h ⊢
    · have hfac : ev (0, false) * ev (0, true) * (dv (2, true) * (ev (0, false) * ev (1, false) * ev (1, true)) -
          ev (0, true) * ev (2, false) * ev (2, true) * dv (1, true)) = 0 := by linarith
      linarith [(mul_eq_zero.mp hfac).resolve_left (mul_ne_zero he0f he0t)]
    · linear_combination ev (0, false) * ev (0, true) * h
  · simp only [lineDet, linForm, linFormPos, show (1 : Fin 3) + 1 = 2 by decide,
      show (1 : Fin 3) - 1 = 0 by decide, show (1 : Fin 3) + 2 = 0 by decide, h10, h20, h21, ↓reduceIte]
    unfold Moff
    constructor <;> intro h <;> field_simp [hd0, hd1, hd2, he0f, he0t, he1f, he1t, he2f, he2t] at h ⊢
    · have hfac : ev (1, false) * (dv (0, true) * ev (1, false) * ev (2, false) * ev (2, true) -
          ev (1, true) * ev (0, false) * ev (0, true) * dv (2, true)) = 0 := by linarith
      linarith [(mul_eq_zero.mp hfac).resolve_left he1f]
    · linear_combination ev (1, false) * h
  · simp only [lineDet, linForm, linFormPos, show (2 : Fin 3) + 1 = 0 by decide,
      show (2 : Fin 3) - 1 = 1 by decide, show (2 : Fin 3) + 2 = 1 by decide, h10, h20, h21, ↓reduceIte]
    unfold Moff
    constructor <;> intro h <;> field_simp [hd0, hd1, hd2, he0f, he0t, he1f, he1t, he2f, he2t] at h ⊢
    · have hfac : ev (2, true) * (dv (1, true) * ev (2, false) * ev (0, false) * ev (0, true) -
          ev (2, true) * ev (1, false) * ev (1, true) * dv (0, true)) = 0 := by linarith
      linarith [(mul_eq_zero.mp hfac).resolve_left he2t]
    · linear_combination ev (2, true) * h

/-- Crucial impossibility lemma: all three momentum lines CANNOT coincide! -/
theorem not_all_mom_coincide :
    ¬ (lineDet (dDiag C.X b C.d) (eEdge b C.d) (0, true) (1, true) = 0 ∧
       lineDet (dDiag C.X b C.d) (eEdge b C.d) (0, true) (2, true) = 0) := by
  rintro ⟨h01, h02⟩
  let dv := dDiag C.X b C.d; let ev := eEdge b C.d
  let a := (linForm dv ev (0, true)).1
  let c := (linForm dv ev (0, true)).2
  have hac : a ≠ 0 ∨ c ≠ 0 := C.linForm_ne_zero (0, true)
  let v0 : P := !₂[-c, a]
  have hv0_ne : v0 ≠ 0 := by
    intro h0
    have h00 : -c = 0 := by simpa [v0] using congrArg (fun w : P => w 0) h0
    have h01' : a = 0 := by simpa [v0] using congrArg (fun w : P => w 1) h0
    rcases hac with ha | hc
    · exact ha h01'
    · exact hc (neg_eq_zero.mp h00)
  have hmom0 (j : Fin 3) : linFormVec dv ev v0 (j, true) = 0 := by
    rcases fin3_cases' j with rfl | rfl | rfl
    · simp only [linFormVec, v0, Matrix.cons_val_zero, Matrix.cons_val_one, a, c]; ring
    · unfold lineDet at h01
      simp only [linFormVec, v0, Matrix.cons_val_zero, Matrix.cons_val_one]
      rcases hac with ha | hc
      · have : a * ((linForm dv ev (1, true)).1 * -c + (linForm dv ev (1, true)).2 * a) = 0 := by
          dsimp only [a, c] at h01 ⊢; linear_combination a * h01
        exact (mul_eq_zero.mp this).resolve_left ha
      · have : c * ((linForm dv ev (1, true)).1 * -c + (linForm dv ev (1, true)).2 * a) = 0 := by
          dsimp only [a, c] at h01 ⊢; linear_combination c * h01
        exact (mul_eq_zero.mp this).resolve_left hc
    · unfold lineDet at h02
      simp only [linFormVec, v0, Matrix.cons_val_zero, Matrix.cons_val_one]
      rcases hac with ha | hc
      · have : a * ((linForm dv ev (2, true)).1 * -c + (linForm dv ev (2, true)).2 * a) = 0 := by
          dsimp only [a, c] at h02 ⊢; linear_combination a * h02
        exact (mul_eq_zero.mp this).resolve_left ha
      · have : c * ((linForm dv ev (2, true)).1 * -c + (linForm dv ev (2, true)).2 * a) = 0 := by
          dsimp only [a, c] at h02 ⊢; linear_combination c * h02
        exact (mul_eq_zero.mp this).resolve_left hc
  have hquad (v : P) :
      (∑ j : Fin 3, dv (j, false) * (linFormVec dv ev v (j, false)) ^ 2) +
      (∑ j : Fin 3, (-dv (j, true)) * (linFormVec dv ev v (j, true)) ^ 2) = 0 := by
    have hcyc := linFormVec_cyclic C.dDiag_true_ne C.Moff_ne C.rank1 v
    have hsum : ∑ i : Idx, linFormVec dv ev v i * cyclic dv ev (linFormVec dv ev v) i = 0 :=
      Finset.sum_eq_zero fun i _ => by rw [congrFun hcyc i, Pi.zero_apply, mul_zero]
    have hrow_t (j : Fin 3) :
        dv (j, true) * linFormVec dv ev v (j, true) +
        ev (j, false) * linFormVec dv ev v (j, false) +
        ev (j, true) * linFormVec dv ev v (j + 1, false) = 0 := by
      have := congrFun hcyc (j, true)
      simp only [cyclic, forward, back, ↓reduceIte, Pi.zero_apply] at this
      linarith
    rw [Fintype.sum_prod_type] at hsum
    simp only [Fin.sum_univ_three, Fintype.sum_bool, cyclic, forward, back, ↓reduceIte,
      Bool.false_eq_true, show (0 : Fin 3) + 1 = 1 by decide, show (1 : Fin 3) + 1 = 2 by decide,
      show (2 : Fin 3) + 1 = 0 by decide, show (0 : Fin 3) - 1 = 2 by decide,
      show (1 : Fin 3) - 1 = 0 by decide, show (2 : Fin 3) - 1 = 1 by decide] at hsum ⊢
    have ht0 := hrow_t 0; have ht1 := hrow_t 1; have ht2 := hrow_t 2
    simp only [show (0 : Fin 3) + 1 = 1 by decide, show (1 : Fin 3) + 1 = 2 by decide,
      show (2 : Fin 3) + 1 = 0 by decide] at ht0 ht1 ht2
    linear_combination hsum - 2 * linFormVec dv ev v (0, true) * ht0 -
      2 * linFormVec dv ev v (1, true) * ht1 - 2 * linFormVec dv ev v (2, true) * ht2
  have hpos_ne (j : Fin 3) : linFormVec dv ev v0 (j, false) ≠ 0 := by
    have hcyc0 := linFormVec_cyclic C.dDiag_true_ne C.Moff_ne C.rank1 v0
    have hrel (m : Fin 3) : ev (m, false) * linFormVec dv ev v0 (m, false) +
        ev (m, true) * linFormVec dv ev v0 (m + 1, false) = 0 := by
      have h1 : dv (m, true) * linFormVec dv ev v0 (m, true) +
          ev (m, true) * linFormVec dv ev v0 (m + 1, false) +
          ev (m, false) * linFormVec dv ev v0 (m, false) = 0 := by
        simpa [cyclic, forward, back, dv, ev] using congrFun hcyc0 (m, true)
      rw [hmom0 m, mul_zero, zero_add] at h1; linarith
    have hall0 : (∃ m : Fin 3, linFormVec dv ev v0 (m, false) = 0) →
        ∀ m : Fin 3, linFormVec dv ev v0 (m, false) = 0 := by
      rintro ⟨m, hm⟩
      have hstep (k : Fin 3) (hk : linFormVec dv ev v0 (k, false) = 0) :
          linFormVec dv ev v0 (k + 1, false) = 0 := by
        have hr := hrel k; rw [hk, mul_zero, zero_add] at hr
        exact (mul_eq_zero.mp hr).resolve_left (C.edge_ne (k, true))
      have hm1 := hstep m hm
      have hm2 := hstep (m + 1) hm1
      intro k
      rcases fin3_cases' m with rfl | rfl | rfl <;> rcases fin3_cases' k with rfl | rfl | rfl <;>
        simpa [show (0 : Fin 3) + 1 = 1 by decide, show (1 : Fin 3) + 1 = 2 by decide,
          show (2 : Fin 3) + 1 = 0 by decide] using (by first | exact hm | exact hm1 | exact hm2)
    intro hj0
    have h0 := hall0 ⟨j, hj0⟩ 0
    have h1 := hall0 ⟨j, hj0⟩ 1
    simp only [linFormVec, linForm, linFormPos, show ((1 : Fin 3) = 0) = False by decide,
      ↓reduceIte, v0, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul, zero_mul, add_zero, zero_add] at h0 h1
    exact hv0_ne (by ext k; rcases fin2_cases' k with rfl | rfl <;> simp [v0, h0, h1])
  have hdv_f0 (j : Fin 3) : dv (j, false) = 0 := by
    have hq0 := hquad v0
    simp only [hmom0, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      Finset.sum_const_zero, add_zero, Fin.sum_univ_three] at hq0
    have h0 : dv (0, false) * linFormVec dv ev v0 (0, false) ^ 2 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (C.curv_false 0) (sq_nonneg _)
    have h1 : dv (1, false) * linFormVec dv ev v0 (1, false) ^ 2 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (C.curv_false 1) (sq_nonneg _)
    have h2 : dv (2, false) * linFormVec dv ev v0 (2, false) ^ 2 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (C.curv_false 2) (sq_nonneg _)
    rcases fin3_cases' j with rfl | rfl | rfl
    · exact (mul_eq_zero.mp (by linarith)).resolve_right (pow_ne_zero 2 (hpos_ne 0))
    · exact (mul_eq_zero.mp (by linarith)).resolve_right (pow_ne_zero 2 (hpos_ne 1))
    · exact (mul_eq_zero.mp (by linarith)).resolve_right (pow_ne_zero 2 (hpos_ne 2))
  let v1 : P := !₂[a, c]
  have hq1 := hquad v1
  simp only [hdv_f0, zero_mul, Finset.sum_const_zero, zero_add, Fin.sum_univ_three] at hq1
  have ht0_pos : 0 < (-dv (0, true)) * (linFormVec dv ev v1 (0, true)) ^ 2 := by
    have hlv0 : linFormVec dv ev v1 (0, true) = a ^ 2 + c ^ 2 := by
      simp only [linFormVec, v1, Matrix.cons_val_zero, Matrix.cons_val_one, a, c]; ring
    have ha2c2 : 0 < a ^ 2 + c ^ 2 := by
      rcases hac with ha | hc
      · linarith [sq_pos_of_ne_zero ha, sq_nonneg c]
      · linarith [sq_pos_of_ne_zero hc, sq_nonneg a]
    rw [hlv0]
    exact mul_pos (neg_pos.mpr (C.curv_true 0)) (sq_pos_of_pos ha2c2)
  have ht1_nn : 0 ≤ (-dv (1, true)) * (linFormVec dv ev v1 (1, true)) ^ 2 :=
    mul_nonneg (neg_nonneg.mpr (C.curv_true 1).le) (sq_nonneg _)
  have ht2_nn : 0 ≤ (-dv (2, true)) * (linFormVec dv ev v1 (2, true)) ^ 2 :=
    mul_nonneg (neg_nonneg.mpr (C.curv_true 2).le) (sq_nonneg _)
  linarith

/-- Trichotomy on `Order4Config`:
1. `h ≥ 5`: 5 pairwise non-proportional lines, OR
2. `h = 4`: 4 pairwise non-proportional lines + some opposite coincidence `j₀`, OR
3. `h = 3`: ALL THREE opposite coincidences hold. -/
theorem line_trichotomy :
    (∃ S : Finset Idx, S.card = 5 ∧
      ∀ i ∈ S, ∀ j ∈ S, i ≠ j → lineDet (dDiag C.X b C.d) (eEdge b C.d) i j ≠ 0) ∨
    ((∃ S : Finset Idx, S.card = 4 ∧
      ∀ i ∈ S, ∀ j ∈ S, i ≠ j → lineDet (dDiag C.X b C.d) (eEdge b C.d) i j ≠ 0) ∧
      ∃ j₀ : Fin 3, lineDet (dDiag C.X b C.d) (eEdge b C.d) (j₀, true) (j₀ - 1, false) = 0) ∨
    (∀ j : Fin 3, lineDet (dDiag C.X b C.d) (eEdge b C.d) (j, true) (j - 1, false) = 0) := by
  let dv := dDiag C.X b C.d; let ev := eEdge b C.d
  have hmem_pos (j : Fin 3) (hopp : lineDet dv ev (j, true) (j - 1, false) ≠ 0) :
      ∀ k : Fin 3, lineDet dv ev (j, true) (k, false) ≠ 0 := by
    intro k
    have hinc := C.lineDet_incident_ne j
    rcases fin3_cases' j with rfl | rfl | rfl <;> rcases fin3_cases' k with rfl | rfl | rfl
    · exact hinc.1
    · exact hinc.2
    · exact hopp
    · exact hopp
    · exact hinc.1
    · exact hinc.2
    · exact hinc.2
    · exact hopp
    · exact hinc.1
  have hsymm (i j : Idx) : lineDet dv ev i j ≠ 0 → lineDet dv ev j i ≠ 0 := by
    intro h h0; apply h; unfold lineDet at h0 ⊢; linarith
  by_cases hall : ∀ j : Fin 3, lineDet dv ev (j, true) (j - 1, false) = 0
  · exact Or.inr (Or.inr hall)
  push Not at hall
  obtain ⟨j1, hj1⟩ := hall
  let S4 : Finset Idx := {(0, false), (1, false), (2, false), (j1, true)}
  have hS4_card : S4.card = 4 := by
    dsimp only [S4]
    rw [Finset.card_insert_of_notMem (by simp), Finset.card_insert_of_notMem (by simp),
      Finset.card_insert_of_notMem (by simp), Finset.card_singleton]
  have hS4_sep : ∀ i ∈ S4, ∀ j ∈ S4, i ≠ j → lineDet dv ev i j ≠ 0 := by
    intro i hi j hj hij
    simp only [S4, Finset.mem_insert, Finset.mem_singleton] at hi hj
    rcases hi with rfl | rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl | rfl
    · exact (hij rfl).elim
    · exact C.lineDet_pos_ne (by decide)
    · exact C.lineDet_pos_ne (by decide)
    · exact hsymm _ _ (hmem_pos j1 hj1 0)
    · exact C.lineDet_pos_ne (by decide)
    · exact (hij rfl).elim
    · exact C.lineDet_pos_ne (by decide)
    · exact hsymm _ _ (hmem_pos j1 hj1 1)
    · exact C.lineDet_pos_ne (by decide)
    · exact C.lineDet_pos_ne (by decide)
    · exact (hij rfl).elim
    · exact hsymm _ _ (hmem_pos j1 hj1 2)
    · exact hmem_pos j1 hj1 0
    · exact hmem_pos j1 hj1 1
    · exact hmem_pos j1 hj1 2
    · exact (hij rfl).elim
  by_cases h5 : ∃ j2 : Fin 3, lineDet dv ev (j2, true) (j2 - 1, false) ≠ 0 ∧
      lineDet dv ev (j2, true) (j1, true) ≠ 0
  · obtain ⟨j2, hj2, hj21⟩ := h5
    have hj2_ne : j2 ≠ j1 := fun h => hj21 (by rw [h]; unfold lineDet; ring)
    left
    refine ⟨insert (j2, true) S4, ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem, hS4_card]
      simp [S4, hj2_ne]
    · intro i hi j hj hij
      rcases Finset.mem_insert.mp hi with rfl | hi' <;> rcases Finset.mem_insert.mp hj with rfl | hj'
      · exact (hij rfl).elim
      · simp only [S4, Finset.mem_insert, Finset.mem_singleton] at hj'
        rcases hj' with rfl | rfl | rfl | rfl
        · exact hmem_pos j2 hj2 0
        · exact hmem_pos j2 hj2 1
        · exact hmem_pos j2 hj2 2
        · exact hj21
      · simp only [S4, Finset.mem_insert, Finset.mem_singleton] at hi'
        rcases hi' with rfl | rfl | rfl | rfl
        · exact hsymm _ _ (hmem_pos j2 hj2 0)
        · exact hsymm _ _ (hmem_pos j2 hj2 1)
        · exact hsymm _ _ (hmem_pos j2 hj2 2)
        · exact hsymm _ _ hj21
      · exact hS4_sep i hi' j hj' hij
  · push Not at h5
    right; left
    refine ⟨⟨S4, hS4_card, hS4_sep⟩, ?_⟩
    by_contra hno_opp
    push Not at hno_opp
    have hcoinc (j : Fin 3) : lineDet dv ev (j, true) (j1, true) = 0 := h5 j (hno_opp j)
    have htrans (a b' c : Idx) (hb : (linForm dv ev b').1 ≠ 0 ∨ (linForm dv ev b').2 ≠ 0)
        (hab : lineDet dv ev a b' = 0) (hcb : lineDet dv ev c b' = 0) : lineDet dv ev a c = 0 := by
      unfold lineDet at hab hcb ⊢
      rcases hb with hb1 | hb2
      · have : (linForm dv ev b').1 * ((linForm dv ev a).1 * (linForm dv ev c).2 -
            (linForm dv ev a).2 * (linForm dv ev c).1) = 0 := by
          linear_combination (linForm dv ev c).1 * hab - (linForm dv ev a).1 * hcb
        exact (mul_eq_zero.mp this).resolve_left hb1
      · have : (linForm dv ev b').2 * ((linForm dv ev a).1 * (linForm dv ev c).2 -
            (linForm dv ev a).2 * (linForm dv ev c).1) = 0 := by
          linear_combination (linForm dv ev c).2 * hab - (linForm dv ev a).2 * hcb
        exact (mul_eq_zero.mp this).resolve_left hb2
    exact C.not_all_mom_coincide
      ⟨htrans (0, true) (j1, true) (1, true) (C.linForm_ne_zero (j1, true)) (hcoinc 0) (hcoinc 1),
       htrans (0, true) (j1, true) (2, true) (C.linForm_ne_zero (j1, true)) (hcoinc 0) (hcoinc 2)⟩

end Order4Config

/-! ### Part 2: Common higher-jet solver (`solveJetSlice`, `reconstructJet5`) -/

/-- Exact Vandermonde matrix at rays `v_a = !₂[1, r a]` for `n`-th powers of `linForm`. -/
def vanderMat (n : ℕ) (S : Finset Idx) (r : S → Fin (n + 1)) (dv ev : Six) : Matrix S S ℝ :=
  Matrix.of fun a i => ((linForm dv ev i.1).1 + ((r a).val : ℝ) * (linForm dv ev i.1).2) ^ n

/-- Solve for the `k`-th jet (`k = 2, 3, 4`, corresponding to `n = 3, 4, 5`) on `S`
from the remaining free entries and the residual functional `rem : P → ℝ` evaluated at `r`. -/
def solveJetSlice (n : ℕ) (S : Finset Idx) (r : S → Fin (n + 1))
    (X : Idx → P) (b : Axis) (dv ev : Six) (free : Idx → ℝ) (rem : P → ℝ) : Idx → ℝ :=
  let A := vanderMat n S r dv ev
  let rhs : S → ℝ := fun a =>
    let v : P := !₂[1, ((r a).val : ℝ)];
    -(rem v + ∑ i ∈ (Finset.univ : Finset Idx) \ S,
      normalCoeff X b i * free i * (linFormVec dv ev v i) ^ n)
  let sol : S → ℝ := A⁻¹.mulVec rhs
  fun i => if hi : i ∈ S then sol ⟨i, hi⟩ / normalCoeff X b i else free i

theorem solveJetSlice_eq {n : ℕ} {S : Finset Idx} {r : S → Fin (n + 1)}
    {X : Idx → P} {b : Axis} {dv ev : Six} {w free : Idx → ℝ} {rem : P → ℝ}
    (hdet : (vanderMat n S r dv ev).det ≠ 0)
    (hnc : ∀ i : Idx, normalCoeff X b i ≠ 0)
    (hfree : ∀ i, i ∉ S → w i = free i)
    (heq : ∀ a : S,
      let v : P := !₂[1, ((r a).val : ℝ)]
      (∑ i : Idx, normalCoeff X b i * w i * (linFormVec dv ev v i) ^ n) + rem v = 0) :
    solveJetSlice n S r X b dv ev free rem = w := by
  let A := vanderMat n S r dv ev
  let rhs : S → ℝ := fun a =>
    let v : P := !₂[1, ((r a).val : ℝ)];
    -(rem v + ∑ i ∈ (Finset.univ : Finset Idx) \ S,
      normalCoeff X b i * free i * (linFormVec dv ev v i) ^ n)
  let u : S → ℝ := fun i => normalCoeff X b i.1 * w i.1
  have hAu : A.mulVec u = rhs := by
    funext a
    let v : P := !₂[1, ((r a).val : ℝ)]
    have ha := heq a
    dsimp only at ha
    have hsplit : (∑ i : Idx, normalCoeff X b i * w i * (linFormVec dv ev v i) ^ n) =
        (∑ i ∈ S, normalCoeff X b i * w i * (linFormVec dv ev v i) ^ n) +
        (∑ i ∈ (Finset.univ : Finset Idx) \ S,
          normalCoeff X b i * w i * (linFormVec dv ev v i) ^ n) := by
      rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset (Finset.subset_univ S)]
    have hfree_sum : (∑ i ∈ (Finset.univ : Finset Idx) \ S,
          normalCoeff X b i * w i * (linFormVec dv ev v i) ^ n) =
        (∑ i ∈ (Finset.univ : Finset Idx) \ S,
          normalCoeff X b i * free i * (linFormVec dv ev v i) ^ n) := by
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [hfree i (Finset.mem_sdiff.mp hi).2]
    have hA_sum : A.mulVec u a = ∑ i ∈ S, normalCoeff X b i * w i * (linFormVec dv ev v i) ^ n := by
      rw [Matrix.mulVec, dotProduct, ← Finset.sum_attach S]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [A, vanderMat, Matrix.of_apply, u, linFormVec, v, Matrix.cons_val_zero,
        Matrix.cons_val_one, mul_one]; ring
    rw [hsplit, hfree_sum, ← hA_sum] at ha
    dsimp only [rhs, v]; linarith
  have hinv_u : A⁻¹.mulVec rhs = u := by
    rw [← hAu, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet),
      Matrix.one_mulVec]
  funext i
  by_cases hi : i ∈ S
  · simp only [solveJetSlice, hi, ↓reduceDIte]
    change (A⁻¹.mulVec rhs) ⟨i, hi⟩ / normalCoeff X b i = w i
    rw [hinv_u]; dsimp only [u]
    exact mul_div_cancel_left₀ _ (hnc i)
  · simp only [solveJetSlice, hi, ↓reduceDIte]
    exact (hfree i hi).symm

/-- Reconstruct the full `Jet5` from 2-jet `(X, d0, d1)`, minor choices `(S3, S4, S5, r3, r4, r5)`,
and free higher-jet values `f3, f4, f5 : Idx → ℝ`. -/
def reconstructJet5 (b : Axis) (S3 S4 S5 : Finset Idx)
    (r3 : S3 → Fin 4) (r4 : S4 → Fin 5) (r5 : S5 → Fin 6)
    (X : Idx → P) (d0 d1 f3 f4 f5 : Idx → ℝ) : Jet5 :=
  let dBase : Jet5 := fun i k =>
    if k = 0 then d0 i else if k = 1 then d1 i else 0
  let dv := dDiag X b dBase
  let ev := eEdge b dBase
  let d2 := solveJetSlice 3 S3 r3 X b dv ev f3 (fun v => R3 X b dBase (linFormVec dv ev v))
  let dWith2 : Jet5 := fun i k =>
    if k = 0 then d0 i else if k = 1 then d1 i else if k = 2 then d2 i else 0
  let d3 := solveJetSlice 4 S4 r4 X b dv ev f4 (fun v =>
    let x1 := linFormVec dv ev v
    let x2 := solveBlock4 dv ev (-rhs2 X b dWith2 x1)
    R4 X b dWith2 x1 x2)
  let dWith3 : Jet5 := fun i k =>
    if k = 0 then d0 i else if k = 1 then d1 i else if k = 2 then d2 i else if k = 3 then d3 i else 0
  let d4 := solveJetSlice 5 S5 r5 X b dv ev f5 (fun v =>
    let x1 := linFormVec dv ev v
    let x2 := solveBlock4 dv ev (-rhs2 X b dWith3 x1)
    let x3 := solveBlock4 dv ev (-rhs3 X b dWith3 x1 x2)
    R5 X b dWith3 x1 x2 x3)
  fun i k =>
    if k = 0 then d0 i else if k = 1 then d1 i else if k = 2 then d2 i
    else if k = 3 then d3 i else d4 i

theorem reconstructJet5_eq {b : Axis} {σ : Fin 3 → Bool} (C : Order4Config b σ)
    {S3 S4 S5 : Finset Idx} {r3 : S3 → Fin 4} {r4 : S4 → Fin 5} {r5 : S5 → Fin 6}
    (hdet3 : (vanderMat 3 S3 r3 (dDiag C.X b C.d) (eEdge b C.d)).det ≠ 0)
    (hdet4 : (vanderMat 4 S4 r4 (dDiag C.X b C.d) (eEdge b C.d)).det ≠ 0)
    (hdet5 : (vanderMat 5 S5 r5 (dDiag C.X b C.d) (eEdge b C.d)).det ≠ 0)
    {f3 f4 f5 : Idx → ℝ}
    (hf3 : ∀ i, i ∉ S3 → C.d i 2 = f3 i)
    (hf4 : ∀ i, i ∉ S4 → C.d i 3 = f4 i)
    (hf5 : ∀ i, i ∉ S5 → C.d i 4 = f5 i) :
    reconstructJet5 b S3 S4 S5 r3 r4 r5 C.X (fun i => C.d i 0) (fun i => C.d i 1) f3 f4 f5 = C.d := by
  let dBase : Jet5 := fun i k => if k = 0 then C.d i 0 else if k = 1 then C.d i 1 else 0
  have hdBase_dv : dDiag C.X b dBase = dDiag C.X b C.d := by funext i; simp [dDiag, dBase]
  have hdBase_ev : eEdge b dBase = eEdge b C.d := by funext i; simp [eEdge, Tvec, dBase]
  have hdBase_R3 (v : P) : R3 C.X b dBase (linFormVec (dDiag C.X b C.d) (eEdge b C.d) v) =
      R3 C.X b (zeroJet 2 C.d) (linFormVec (dDiag C.X b C.d) (eEdge b C.d) v) := by
    have hT : Tvec b dBase = Tvec b (zeroJet 2 C.d) := by funext i; simp [Tvec, dBase, zeroJet]
    have h1 : ∀ i, dBase i 1 = zeroJet 2 C.d i 1 := fun i => by simp [dBase, zeroJet]
    have h2 : ∀ i, dBase i 2 = zeroJet 2 C.d i 2 := fun i => by simp [dBase, zeroJet]
    unfold R3 γ1; simp only [hT, h1, h2]
  have hd2_eq : solveJetSlice 3 S3 r3 C.X b (dDiag C.X b dBase) (eEdge b dBase) f3
      (fun v => R3 C.X b dBase (linFormVec (dDiag C.X b dBase) (eEdge b dBase) v)) =
      fun i => C.d i 2 := by
    rw [hdBase_dv, hdBase_ev]
    apply solveJetSlice_eq hdet3 C.normal_ne hf3
    intro a; dsimp only
    rw [hdBase_R3, ← R3_split]
    exact (C.vanish !₂[1, ((r3 a).val : ℝ)]).1
  let dWith2 : Jet5 := fun i k =>
    if k = 0 then C.d i 0 else if k = 1 then C.d i 1 else if k = 2 then C.d i 2 else 0
  have hdWith2_rhs2 (v : P) : rhs2 C.X b dWith2 (linFormVec (dDiag C.X b C.d) (eEdge b C.d) v) =
      rhs2 C.X b C.d (linFormVec (dDiag C.X b C.d) (eEdge b C.d) v) := by
    have hT : Tvec b dWith2 = Tvec b C.d := by funext i; simp [Tvec, dWith2]
    have h1 : ∀ i, dWith2 i 1 = C.d i 1 := fun i => by simp [dWith2]
    have h2 : ∀ i, dWith2 i 2 = C.d i 2 := fun i => by simp [dWith2]
    unfold rhs2 γ1; simp only [hT, h1, h2]
  have hdWith2_R4 (v : P) (x2 : Six) :
      R4 C.X b dWith2 (linFormVec (dDiag C.X b C.d) (eEdge b C.d) v) x2 =
      R4 C.X b (zeroJet 3 C.d) (linFormVec (dDiag C.X b C.d) (eEdge b C.d) v) x2 := by
    have hT : Tvec b dWith2 = Tvec b (zeroJet 3 C.d) := by funext i; simp [Tvec, dWith2, zeroJet]
    have h1 : ∀ i, dWith2 i 1 = zeroJet 3 C.d i 1 := fun i => by simp [dWith2, zeroJet]
    have h2 : ∀ i, dWith2 i 2 = zeroJet 3 C.d i 2 := fun i => by simp [dWith2, zeroJet]
    have h3 : ∀ i, dWith2 i 3 = zeroJet 3 C.d i 3 := fun i => by simp [dWith2, zeroJet]
    unfold R4 γ1 γ2 γ3 γ4Red; simp only [hT, h1, h2, h3]
  have hd3_eq : solveJetSlice 4 S4 r4 C.X b (dDiag C.X b dBase) (eEdge b dBase) f4
      (fun v =>
        let x1 := linFormVec (dDiag C.X b dBase) (eEdge b dBase) v
        let x2 := solveBlock4 (dDiag C.X b dBase) (eEdge b dBase) (-rhs2 C.X b dWith2 x1)
        R4 C.X b dWith2 x1 x2) =
      fun i => C.d i 3 := by
    rw [hdBase_dv, hdBase_ev]
    apply solveJetSlice_eq hdet4 C.normal_ne hf4
    intro a; dsimp only
    rw [hdWith2_rhs2, hdWith2_R4, ← R4_split]
    exact (C.vanish !₂[1, ((r4 a).val : ℝ)]).2.1
  let dWith3 : Jet5 := fun i k =>
    if k = 0 then C.d i 0 else if k = 1 then C.d i 1 else if k = 2 then C.d i 2
    else if k = 3 then C.d i 3 else 0
  have hdWith3_rhs2 (v : P) : rhs2 C.X b dWith3 (linFormVec (dDiag C.X b C.d) (eEdge b C.d) v) =
      rhs2 C.X b C.d (linFormVec (dDiag C.X b C.d) (eEdge b C.d) v) := by
    have hT : Tvec b dWith3 = Tvec b C.d := by funext i; simp [Tvec, dWith3]
    have h1 : ∀ i, dWith3 i 1 = C.d i 1 := fun i => by simp [dWith3]
    have h2 : ∀ i, dWith3 i 2 = C.d i 2 := fun i => by simp [dWith3]
    unfold rhs2 γ1; simp only [hT, h1, h2]
  have hdWith3_rhs3 (v : P) (x2 : Six) :
      rhs3 C.X b dWith3 (linFormVec (dDiag C.X b C.d) (eEdge b C.d) v) x2 =
      rhs3 C.X b C.d (linFormVec (dDiag C.X b C.d) (eEdge b C.d) v) x2 := by
    have hT : Tvec b dWith3 = Tvec b C.d := by funext i; simp [Tvec, dWith3]
    have h1 : ∀ i, dWith3 i 1 = C.d i 1 := fun i => by simp [dWith3]
    have h2 : ∀ i, dWith3 i 2 = C.d i 2 := fun i => by simp [dWith3]
    have h3 : ∀ i, dWith3 i 3 = C.d i 3 := fun i => by simp [dWith3]
    unfold rhs3 γ1 γ2; simp only [hT, h1, h2, h3]
  have hdWith3_R5 (v : P) (x2 x3 : Six) :
      R5 C.X b dWith3 (linFormVec (dDiag C.X b C.d) (eEdge b C.d) v) x2 x3 =
      R5 C.X b (zeroJet 4 C.d) (linFormVec (dDiag C.X b C.d) (eEdge b C.d) v) x2 x3 := by
    have hT : Tvec b dWith3 = Tvec b (zeroJet 4 C.d) := by funext i; simp [Tvec, dWith3, zeroJet]
    have h1 : ∀ i, dWith3 i 1 = zeroJet 4 C.d i 1 := fun i => by simp [dWith3, zeroJet]
    have h2 : ∀ i, dWith3 i 2 = zeroJet 4 C.d i 2 := fun i => by simp [dWith3, zeroJet]
    have h3 : ∀ i, dWith3 i 3 = zeroJet 4 C.d i 3 := fun i => by simp [dWith3, zeroJet]
    have h4 : ∀ i, dWith3 i 4 = zeroJet 4 C.d i 4 := fun i => by simp [dWith3, zeroJet]
    unfold R5 γ1 γ2 γ3 γ4Red γ5Red; simp only [hT, h1, h2, h3, h4]
  have hd4_eq : solveJetSlice 5 S5 r5 C.X b (dDiag C.X b dBase) (eEdge b dBase) f5
      (fun v =>
        let x1 := linFormVec (dDiag C.X b dBase) (eEdge b dBase) v
        let x2 := solveBlock4 (dDiag C.X b dBase) (eEdge b dBase) (-rhs2 C.X b dWith3 x1)
        let x3 := solveBlock4 (dDiag C.X b dBase) (eEdge b dBase) (-rhs3 C.X b dWith3 x1 x2)
        R5 C.X b dWith3 x1 x2 x3) =
      fun i => C.d i 4 := by
    rw [hdBase_dv, hdBase_ev]
    apply solveJetSlice_eq hdet5 C.normal_ne hf5
    intro a; dsimp only
    rw [hdWith3_rhs2, hdWith3_rhs3, hdWith3_R5, ← R5_split]
    exact (C.vanish !₂[1, ((r5 a).val : ℝ)]).2.2
  funext i k
  dsimp only [reconstructJet5]
  rw [show solveJetSlice 3 S3 r3 C.X b (dDiag C.X b dBase) (eEdge b dBase) f3
      (fun v => R3 C.X b dBase (linFormVec (dDiag C.X b dBase) (eEdge b dBase) v)) = fun i => C.d i 2 from hd2_eq]
  rw [show solveJetSlice 4 S4 r4 C.X b (dDiag C.X b dBase) (eEdge b dBase) f4
      (fun v => R4 C.X b dWith2 (linFormVec (dDiag C.X b dBase) (eEdge b dBase) v)
        (solveBlock4 (dDiag C.X b dBase) (eEdge b dBase)
          (-rhs2 C.X b dWith2 (linFormVec (dDiag C.X b dBase) (eEdge b dBase) v)))) = fun i => C.d i 3 from hd3_eq]
  rw [show solveJetSlice 5 S5 r5 C.X b (dDiag C.X b dBase) (eEdge b dBase) f5
      (fun v => R5 C.X b dWith3 (linFormVec (dDiag C.X b dBase) (eEdge b dBase) v)
        (solveBlock4 (dDiag C.X b dBase) (eEdge b dBase)
          (-rhs2 C.X b dWith3 (linFormVec (dDiag C.X b dBase) (eEdge b dBase) v)))
        (solveBlock4 (dDiag C.X b dBase) (eEdge b dBase)
          (-rhs3 C.X b dWith3 (linFormVec (dDiag C.X b dBase) (eEdge b dBase) v)
            (solveBlock4 (dDiag C.X b dBase) (eEdge b dBase)
              (-rhs2 C.X b dWith3 (linFormVec (dDiag C.X b dBase) (eEdge b dBase) v)))))) = fun i => C.d i 4 from hd4_eq]
  rcases fin5_cases' k with rfl | rfl | rfl | rfl | rfl <;> rfl

/-! ### Part 3: Smoothness of matrix determinants, inverses, and `reconstructJet5` -/

theorem matrix_det_contDiffAt {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype ι] [DecidableEq ι] {A : E → Matrix ι ι ℝ} {x : E}
    (hA : ∀ i j, ContDiffAt ℝ ∞ (fun y => A y i j) x) :
    ContDiffAt ℝ ∞ (fun y => (A y).det) x := by
  have heq : (fun y => (A y).det) = fun y => ∑ σ : Equiv.Perm ι, (Equiv.Perm.sign σ : ℝ) * ∏ i : ι, A y (σ i) i := by
    funext y; simp [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
  rw [heq]
  have hprod (σ : Equiv.Perm ι) (s : Finset ι) :
      ContDiffAt ℝ ∞ (fun y => ∏ i ∈ s, A y (σ i) i) x := by
    classical
    induction s using Finset.induction_on with
    | empty => simpa using (contDiffAt_const (c := (1 : ℝ)))
    | @insert a s ha ih =>
      have : (fun y => ∏ i ∈ insert a s, A y (σ i) i) = fun y => A y (σ a) a * ∏ i ∈ s, A y (σ i) i := by
        funext y; exact Finset.prod_insert ha
      rw [this]; exact (hA (σ a) a).mul ih
  exact ContDiffAt.sum fun σ _ => contDiffAt_const.mul (hprod σ Finset.univ)

theorem matrix_inv_mulVec_contDiffAt {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype ι] [DecidableEq ι] {A : E → Matrix ι ι ℝ} {rhs : E → ι → ℝ} {x : E}
    (hA : ∀ i j, ContDiffAt ℝ ∞ (fun y => A y i j) x)
    (hrhs : ∀ i, ContDiffAt ℝ ∞ (fun y => rhs y i) x)
    (hdet : (A x).det ≠ 0) (i : ι) :
    ContDiffAt ℝ ∞ (fun y => ((A y)⁻¹.mulVec (rhs y)) i) x := by
  have hdet_sm : ContDiffAt ℝ ∞ (fun y => (A y).det) x := matrix_det_contDiffAt hA
  have hadj_sm (a b' : ι) : ContDiffAt ℝ ∞ (fun y => (A y).adjugate a b') x := by
    have heq : (fun y => (A y).adjugate a b') = fun y => (Matrix.updateRow (A y) b' (Pi.single a (1 : ℝ))).det := by
      funext y; exact Matrix.adjugate_apply (A y) a b'
    rw [heq]
    apply matrix_det_contDiffAt
    intro r c
    by_cases hrb : r = b'
    · subst hrb; simp only [Matrix.updateRow_self]; exact contDiffAt_const
    · simp only [Matrix.updateRow_ne hrb]; exact hA r c
  have hinv_sm (j : ι) : ContDiffAt ℝ ∞ (fun y => (A y)⁻¹ i j) x := by
    have heq : (fun y => (A y)⁻¹ i j) = fun y => (A y).adjugate i j / (A y).det := by
      funext y
      rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv', div_eq_inv_mul]
    rw [heq]
    exact (hadj_sm i j).div hdet_sm hdet
  have heq : (fun y => ((A y)⁻¹.mulVec (rhs y)) i) = fun y => ∑ j : ι, (A y)⁻¹ i j * rhs y j := by
    funext y; simp [Matrix.mulVec, dotProduct]
  rw [heq]
  exact ContDiffAt.sum fun j _ => (hinv_sm j).mul (hrhs j)

theorem linForm_contDiffAt {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {dv ev : E → Six} {x : E}
    (hdv : ∀ i, ContDiffAt ℝ ∞ (fun y => dv y i) x)
    (hev : ∀ i, ContDiffAt ℝ ∞ (fun y => ev y i) x)
    (hdt : ∀ j : Fin 3, dv x (j, true) ≠ 0)
    (hm : ∀ j : Fin 3, Moff (dv x) (ev x) j ≠ 0) (i : Idx) :
    ContDiffAt ℝ ∞ (fun y => (linForm (dv y) (ev y) i).1) x ∧
    ContDiffAt ℝ ∞ (fun y => (linForm (dv y) (ev y) i).2) x := by
  have hM (j : Fin 3) : ContDiffAt ℝ ∞ (fun y => Moff (dv y) (ev y) j) x :=
    ((hev (j, false)).neg.mul (hev (j, true))).div (hdv (j, true)) (hdt j)
  have hpos (j : Fin 3) :
      ContDiffAt ℝ ∞ (fun y => (linFormPos (dv y) (ev y) j).1) x ∧
      ContDiffAt ℝ ∞ (fun y => (linFormPos (dv y) (ev y) j).2) x := by
    rcases fin3_cases' j with rfl | rfl | rfl
    · exact ⟨contDiffAt_const, contDiffAt_const⟩
    · exact ⟨contDiffAt_const, contDiffAt_const⟩
    · exact ⟨(hM 0).neg.div (hM 1) (hm 1), (hM 0).neg.div (hM 2) (hm 2)⟩
  rcases i with ⟨j, k⟩
  cases k with
  | false => exact hpos j
  | true =>
    exact ⟨(((hev (j, false)).mul (hpos j).1).add ((hev (j, true)).mul (hpos (j + 1)).1)).neg.div
        (hdv (j, true)) (hdt j),
      (((hev (j, false)).mul (hpos j).2).add ((hev (j, true)).mul (hpos (j + 1)).2)).neg.div
        (hdv (j, true)) (hdt j)⟩

theorem solveBlock4_contDiffAt {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {dv ev rhs : E → Six} {x : E}
    (hdv : ∀ i, ContDiffAt ℝ ∞ (fun y => dv y i) x)
    (hev : ∀ i, ContDiffAt ℝ ∞ (fun y => ev y i) x)
    (hrhs : ∀ i, ContDiffAt ℝ ∞ (fun y => rhs y i) x)
    (hdt : ∀ j : Fin 3, dv x (j, true) ≠ 0)
    (hS2 : schurDiag (dv x) (ev x) 2 ≠ 0) (i : Idx) :
    ContDiffAt ℝ ∞ (fun y => solveBlock4 (dv y) (ev y) (rhs y) i) x := by
  have hS2_sm : ContDiffAt ℝ ∞ (fun y => schurDiag (dv y) (ev y) 2) x := by
    unfold schurDiag
    exact ((hdv (2, false)).sub (((hev (2, false)).pow 2).div (hdv (2, true)) (hdt 2))).sub
      (((hev (2 - 1, true)).pow 2).div (hdv (2 - 1, true)) (hdt (2 - 1)))
  have ha2f : ContDiffAt ℝ ∞ (fun y =>
      (rhs y (2, false) - ev y (2, false) * (rhs y (2, true) / dv y (2, true)) -
        ev y (1, true) * (rhs y (1, true) / dv y (1, true))) / schurDiag (dv y) (ev y) 2) x :=
    (((hrhs (2, false)).sub ((hev (2, false)).mul ((hrhs (2, true)).div (hdv (2, true)) (hdt 2)))).sub
      ((hev (1, true)).mul ((hrhs (1, true)).div (hdv (1, true)) (hdt 1)))).div hS2_sm hS2
  rcases i with ⟨j, k⟩
  cases k with
  | false =>
    rcases fin3_cases' j with rfl | rfl | rfl
    · exact contDiffAt_const
    · exact contDiffAt_const
    · exact ha2f
  | true =>
    rcases fin3_cases' j with rfl | rfl | rfl
    · exact (hrhs (0, true)).div (hdv (0, true)) (hdt 0)
    · exact ((hrhs (1, true)).sub ((hev (1, true)).mul ha2f)).div (hdv (1, true)) (hdt 1)
    · exact ((hrhs (2, true)).sub ((hev (2, false)).mul ha2f)).div (hdv (2, true)) (hdt 2)

theorem reconstructJet5_contDiffAt {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (b : Axis) (S3 S4 S5 : Finset Idx) (r3 : S3 → Fin 4) (r4 : S4 → Fin 5) (r5 : S5 → Fin 6)
    {X : E → Idx → P} {d0 d1 f3 f4 f5 : E → Idx → ℝ} {x : E}
    (hX : ∀ i, ContDiffAt ℝ ∞ (fun y => X y i) x)
    (hd0 : ∀ i, ContDiffAt ℝ ∞ (fun y => d0 y i) x)
    (hd1 : ∀ i, ContDiffAt ℝ ∞ (fun y => d1 y i) x)
    (hf3 : ∀ i, ContDiffAt ℝ ∞ (fun y => f3 y i) x)
    (hf4 : ∀ i, ContDiffAt ℝ ∞ (fun y => f4 y i) x)
    (hf5 : ∀ i, ContDiffAt ℝ ∞ (fun y => f5 y i) x)
    (hnc : ∀ i, normalCoeff (X x) b i ≠ 0)
    (hdt : ∀ j : Fin 3,
      dDiag (X x) b (fun i k => if k = 0 then d0 x i else if k = 1 then d1 x i else 0) (j, true) ≠ 0)
    (hm : ∀ j : Fin 3,
      Moff (dDiag (X x) b (fun i k => if k = 0 then d0 x i else if k = 1 then d1 x i else 0))
        (eEdge b (fun i k => if k = 0 then d0 x i else if k = 1 then d1 x i else 0)) j ≠ 0)
    (hS2 : schurDiag (dDiag (X x) b (fun i k => if k = 0 then d0 x i else if k = 1 then d1 x i else 0))
      (eEdge b (fun i k => if k = 0 then d0 x i else if k = 1 then d1 x i else 0)) 2 ≠ 0)
    (hdet3 : (vanderMat 3 S3 r3
      (dDiag (X x) b (fun i k => if k = 0 then d0 x i else if k = 1 then d1 x i else 0))
      (eEdge b (fun i k => if k = 0 then d0 x i else if k = 1 then d1 x i else 0))).det ≠ 0)
    (hdet4 : (vanderMat 4 S4 r4
      (dDiag (X x) b (fun i k => if k = 0 then d0 x i else if k = 1 then d1 x i else 0))
      (eEdge b (fun i k => if k = 0 then d0 x i else if k = 1 then d1 x i else 0))).det ≠ 0)
    (hdet5 : (vanderMat 5 S5 r5
      (dDiag (X x) b (fun i k => if k = 0 then d0 x i else if k = 1 then d1 x i else 0))
      (eEdge b (fun i k => if k = 0 then d0 x i else if k = 1 then d1 x i else 0))).det ≠ 0)
    (i : Idx) (k : Fin 5) :
    ContDiffAt ℝ ∞ (fun y => reconstructJet5 b S3 S4 S5 r3 r4 r5 (X y) (d0 y) (d1 y) (f3 y) (f4 y) (f5 y) i k) x := by
  let dBase : E → Jet5 := fun y i k => if k = 0 then d0 y i else if k = 1 then d1 y i else 0
  let dv : E → Six := fun y => dDiag (X y) b (dBase y)
  let ev : E → Six := fun y => eEdge b (dBase y)
  have hnc_sm (j : Idx) : ContDiffAt ℝ ∞ (fun y => normalCoeff (X y) b j) x :=
    contDiffAt_const.mul (contDiffAt_const.inner ℝ ((hX (forward j)).sub (hX (back j))))
  have hT_sm (j : Idx) : ContDiffAt ℝ ∞ (fun y => Tvec b (dBase y) j) x :=
    contDiffAt_const.add ((hd0 j).smul contDiffAt_const)
  have hdv_sm (j : Idx) : ContDiffAt ℝ ∞ (fun y => dv y j) x := (hnc_sm j).mul (hd1 j)
  have hev_sm (j : Idx) : ContDiffAt ℝ ∞ (fun y => ev y j) x :=
    contDiffAt_const.mul ((hT_sm j).inner ℝ (hT_sm (forward j)))
  have hlf (j : Idx) := linForm_contDiffAt hdv_sm hev_sm hdt hm j
  have hlv (v : P) (j : Idx) : ContDiffAt ℝ ∞ (fun y => linFormVec (dv y) (ev y) v j) x :=
    ((hlf j).1.mul contDiffAt_const).add ((hlf j).2.mul contDiffAt_const)
  have hslice {n : ℕ} (S : Finset Idx) (r : S → Fin (n + 1)) (fr : E → Idx → ℝ) (rem : E → P → ℝ)
      (hfr : ∀ j, ContDiffAt ℝ ∞ (fun y => fr y j) x)
      (hrem : ∀ v, ContDiffAt ℝ ∞ (fun y => rem y v) x)
      (hdet : (vanderMat n S r (dv x) (ev x)).det ≠ 0) (j : Idx) :
      ContDiffAt ℝ ∞ (fun y => solveJetSlice n S r (X y) b (dv y) (ev y) (fr y) (rem y) j) x := by
    by_cases hj : j ∈ S
    · simp only [solveJetSlice, hj, ↓reduceDIte]
      refine (matrix_inv_mulVec_contDiffAt
        (A := fun y => vanderMat n S r (dv y) (ev y))
        (fun a c => (((hlf c.1).1.add (contDiffAt_const.mul (hlf c.1).2)).pow n))
        (fun a => ((hrem !₂[1, ((r a).val : ℝ)]).add
          (ContDiffAt.sum fun c _ =>
            ((hnc_sm c).mul (hfr c)).mul ((hlv !₂[1, ((r a).val : ℝ)] c).pow n))).neg)
        hdet ⟨j, hj⟩).div (hnc_sm j) (hnc j)
    · simp only [solveJetSlice, hj, ↓reduceDIte]
      exact hfr j
  have hγ1_sm {d : E → Jet5} {x1 : E → Six} (hd0' : ∀ j, ContDiffAt ℝ ∞ (fun y => d y j 0) x)
      (hx1 : ∀ j, ContDiffAt ℝ ∞ (fun y => x1 y j) x) (j : Idx) :
      ContDiffAt ℝ ∞ (fun y => γ1 b (d y) (x1 y) j) x :=
    (hx1 j).smul (contDiffAt_const.add ((hd0' j).smul contDiffAt_const))
  have hγ2_sm {d : E → Jet5} {x1 x2 : E → Six}
      (hd0' : ∀ j, ContDiffAt ℝ ∞ (fun y => d y j 0) x)
      (hd1' : ∀ j, ContDiffAt ℝ ∞ (fun y => d y j 1) x)
      (hx1 : ∀ j, ContDiffAt ℝ ∞ (fun y => x1 y j) x)
      (hx2 : ∀ j, ContDiffAt ℝ ∞ (fun y => x2 y j) x) (j : Idx) :
      ContDiffAt ℝ ∞ (fun y => γ2 b (d y) (x1 y) (x2 y) j) x :=
    ((hx2 j).smul (contDiffAt_const.add ((hd0' j).smul contDiffAt_const))).add
      (((hd1' j).mul ((hx1 j).pow 2)).smul contDiffAt_const)
  have hγ3_sm {d : E → Jet5} {x1 x2 x3 : E → Six}
      (hd0' : ∀ j, ContDiffAt ℝ ∞ (fun y => d y j 0) x)
      (hd1' : ∀ j, ContDiffAt ℝ ∞ (fun y => d y j 1) x)
      (hd2' : ∀ j, ContDiffAt ℝ ∞ (fun y => d y j 2) x)
      (hx1 : ∀ j, ContDiffAt ℝ ∞ (fun y => x1 y j) x)
      (hx2 : ∀ j, ContDiffAt ℝ ∞ (fun y => x2 y j) x)
      (hx3 : ∀ j, ContDiffAt ℝ ∞ (fun y => x3 y j) x) (j : Idx) :
      ContDiffAt ℝ ∞ (fun y => γ3 b (d y) (x1 y) (x2 y) (x3 y) j) x :=
    ((hx3 j).smul (contDiffAt_const.add ((hd0' j).smul contDiffAt_const))).add
      (((((contDiffAt_const.mul (hd1' j)).mul (hx1 j)).mul (hx2 j)).add
        ((hd2' j).mul ((hx1 j).pow 3))).smul contDiffAt_const)
  have hdBase_sm (m : Fin 5) (j : Idx) : ContDiffAt ℝ ∞ (fun y => dBase y j m) x := by
    rcases fin5_cases' m with rfl | rfl | rfl | rfl | rfl <;> dsimp only [dBase]
    · simpa using hd0 j
    · simpa using hd1 j
    · exact contDiffAt_const
    · exact contDiffAt_const
    · exact contDiffAt_const
  let d2 : E → Idx → ℝ := fun y =>
    solveJetSlice 3 S3 r3 (X y) b (dv y) (ev y) (f3 y) (fun v => R3 (X y) b (dBase y) (linFormVec (dv y) (ev y) v))
  have hd2_sm (j : Idx) : ContDiffAt ℝ ∞ (fun y => d2 y j) x := by
    apply hslice S3 r3 f3 (fun y v => R3 (X y) b (dBase y) (linFormVec (dv y) (ev y) v)) hf3 _ hdet3 j
    intro v; unfold R3
    refine (ContDiffAt.sum fun c _ => ((hnc_sm c).mul (hdBase_sm 2 c)).mul ((hlv v c).pow 3)).add
      (contDiffAt_const.mul (ContDiffAt.sum fun c _ =>
        ((contDiffAt_const.mul ((hdBase_sm 1 c).mul ((hlv v c).pow 2))).mul
          (contDiffAt_const.inner ℝ ((hγ1_sm (hdBase_sm 0) (hlv v) (forward c)).sub
            (hγ1_sm (hdBase_sm 0) (hlv v) (back c)))))))
  let dWith2 : E → Jet5 := fun y j m =>
    if m = 0 then d0 y j else if m = 1 then d1 y j else if m = 2 then d2 y j else 0
  have hdWith2_sm (m : Fin 5) (j : Idx) : ContDiffAt ℝ ∞ (fun y => dWith2 y j m) x := by
    rcases fin5_cases' m with rfl | rfl | rfl | rfl | rfl <;> dsimp only [dWith2]
    · simpa using hd0 j
    · simpa using hd1 j
    · simpa using hd2_sm j
    · exact contDiffAt_const
    · exact contDiffAt_const
  have hγ4Red_sm {d : E → Jet5} {x1 x2 x3 : E → Six}
      (hd1' : ∀ j, ContDiffAt ℝ ∞ (fun y => d y j 1) x)
      (hd2' : ∀ j, ContDiffAt ℝ ∞ (fun y => d y j 2) x)
      (hd3' : ∀ j, ContDiffAt ℝ ∞ (fun y => d y j 3) x)
      (hx1 : ∀ j, ContDiffAt ℝ ∞ (fun y => x1 y j) x)
      (hx2 : ∀ j, ContDiffAt ℝ ∞ (fun y => x2 y j) x)
      (hx3 : ∀ j, ContDiffAt ℝ ∞ (fun y => x3 y j) x) (j : Idx) :
      ContDiffAt ℝ ∞ (fun y => γ4Red b (d y) (x1 y) (x2 y) (x3 y) j) x :=
    ((((hd1' j).mul (((contDiffAt_const.mul (hx1 j)).mul (hx3 j)).add
      (contDiffAt_const.mul ((hx2 j).pow 2)))).add
      (((contDiffAt_const.mul (hd2' j)).mul ((hx1 j).pow 2)).mul (hx2 j))).add
      ((hd3' j).mul ((hx1 j).pow 4))).smul contDiffAt_const
  have hγ5Red_sm {d : E → Jet5} {x1 x2 x3 : E → Six}
      (hd1' : ∀ j, ContDiffAt ℝ ∞ (fun y => d y j 1) x)
      (hd2' : ∀ j, ContDiffAt ℝ ∞ (fun y => d y j 2) x)
      (hd3' : ∀ j, ContDiffAt ℝ ∞ (fun y => d y j 3) x)
      (hd4' : ∀ j, ContDiffAt ℝ ∞ (fun y => d y j 4) x)
      (hx1 : ∀ j, ContDiffAt ℝ ∞ (fun y => x1 y j) x)
      (hx2 : ∀ j, ContDiffAt ℝ ∞ (fun y => x2 y j) x)
      (hx3 : ∀ j, ContDiffAt ℝ ∞ (fun y => x3 y j) x) (j : Idx) :
      ContDiffAt ℝ ∞ (fun y => γ5Red b (d y) (x1 y) (x2 y) (x3 y) j) x :=
    ((((((contDiffAt_const.mul (hd1' j)).mul (hx2 j)).mul (hx3 j)).add
      ((hd2' j).mul (((contDiffAt_const.mul ((hx1 j).pow 2)).mul (hx3 j)).add
        ((contDiffAt_const.mul (hx1 j)).mul ((hx2 j).pow 2))))).add
      (((contDiffAt_const.mul (hd3' j)).mul ((hx1 j).pow 3)).mul (hx2 j))).add
      ((hd4' j).mul ((hx1 j).pow 5))).smul contDiffAt_const
  have hrhs2_sm {d : E → Jet5} (hd0' : ∀ j, ContDiffAt ℝ ∞ (fun y => d y j 0) x)
      (hd1' : ∀ j, ContDiffAt ℝ ∞ (fun y => d y j 1) x) (hd2' : ∀ j, ContDiffAt ℝ ∞ (fun y => d y j 2) x)
      (v : P) (j : Idx) : ContDiffAt ℝ ∞ (fun y => rhs2 (X y) b (d y) (linFormVec (dv y) (ev y) v) j) x := by
    unfold rhs2
    refine ((((hnc_sm j).mul (hd2' j)).mul ((hlv v j).pow 2)).add
      ((contDiffAt_const.mul ((hd1' j).mul (hlv v j))).mul
        (contDiffAt_const.inner ℝ ((hγ1_sm hd0' (hlv v) (forward j)).sub (hγ1_sm hd0' (hlv v) (back j)))))).add
      (contDiffAt_const.mul ((contDiffAt_const.add ((hd0' j).smul contDiffAt_const)).inner ℝ
        ((((hd1' (forward j)).mul ((hlv v (forward j)).pow 2)).smul contDiffAt_const).sub
          (((hd1' (back j)).mul ((hlv v (back j)).pow 2)).smul contDiffAt_const))))
  let x2f : E → P → Six := fun y v => solveBlock4 (dv y) (ev y) (-rhs2 (X y) b (dWith2 y) (linFormVec (dv y) (ev y) v))
  have hx2f_sm (v : P) (j : Idx) : ContDiffAt ℝ ∞ (fun y => x2f y v j) x :=
    solveBlock4_contDiffAt hdv_sm hev_sm
      (fun c => (hrhs2_sm (hdWith2_sm 0) (hdWith2_sm 1) (hdWith2_sm 2) v c).neg) hdt hS2 j
  let d3 : E → Idx → ℝ := fun y =>
    solveJetSlice 4 S4 r4 (X y) b (dv y) (ev y) (f4 y)
      (fun v => R4 (X y) b (dWith2 y) (linFormVec (dv y) (ev y) v) (x2f y v))
  have hd3_sm (j : Idx) : ContDiffAt ℝ ∞ (fun y => d3 y j) x := by
    apply hslice S4 r4 f4 (fun y v => R4 (X y) b (dWith2 y) (linFormVec (dv y) (ev y) v) (x2f y v)) hf4 _ hdet4 j
    intro v; unfold R4
    have h0x : ∀ c, ContDiffAt ℝ ∞ (fun _ : E => (0 : Six) c) x := fun _ => contDiffAt_const
    refine ((ContDiffAt.sum fun c _ => contDiffAt_const.mul
        ((hγ4Red_sm (x3 := fun _ => (0 : Six)) (hdWith2_sm 1) (hdWith2_sm 2) (hdWith2_sm 3)
          (hlv v) (hx2f_sm v) h0x c).inner ℝ ((hX (forward c)).sub (hX (back c))))).add
      (contDiffAt_const.mul (ContDiffAt.sum fun c _ => contDiffAt_const.mul
        ((hγ3_sm (x3 := fun _ => (0 : Six)) (hdWith2_sm 0) (hdWith2_sm 1) (hdWith2_sm 2)
          (hlv v) (hx2f_sm v) h0x c).inner ℝ
          ((hγ1_sm (hdWith2_sm 0) (hlv v) (forward c)).sub (hγ1_sm (hdWith2_sm 0) (hlv v) (back c))))))).add
      (contDiffAt_const.mul (ContDiffAt.sum fun m _ =>
        (hγ2_sm (hdWith2_sm 0) (hdWith2_sm 1) (hlv v) (hx2f_sm v) (m, true)).inner ℝ
          ((hγ2_sm (hdWith2_sm 0) (hdWith2_sm 1) (hlv v) (hx2f_sm v) (m + 1, false)).sub
            (hγ2_sm (hdWith2_sm 0) (hdWith2_sm 1) (hlv v) (hx2f_sm v) (m, false)))))
  let dWith3 : E → Jet5 := fun y j m =>
    if m = 0 then d0 y j else if m = 1 then d1 y j else if m = 2 then d2 y j
    else if m = 3 then d3 y j else 0
  have hdWith3_sm (m : Fin 5) (j : Idx) : ContDiffAt ℝ ∞ (fun y => dWith3 y j m) x := by
    rcases fin5_cases' m with rfl | rfl | rfl | rfl | rfl <;> dsimp only [dWith3]
    · simpa using hd0 j
    · simpa using hd1 j
    · simpa using hd2_sm j
    · simpa using hd3_sm j
    · exact contDiffAt_const
  let x2g : E → P → Six := fun y v => solveBlock4 (dv y) (ev y) (-rhs2 (X y) b (dWith3 y) (linFormVec (dv y) (ev y) v))
  have hx2g_sm (v : P) (j : Idx) : ContDiffAt ℝ ∞ (fun y => x2g y v j) x :=
    solveBlock4_contDiffAt hdv_sm hev_sm
      (fun c => (hrhs2_sm (hdWith3_sm 0) (hdWith3_sm 1) (hdWith3_sm 2) v c).neg) hdt hS2 j
  have hrhs3_sm (v : P) (j : Idx) :
      ContDiffAt ℝ ∞ (fun y => rhs3 (X y) b (dWith3 y) (linFormVec (dv y) (ev y) v) (x2g y v) j) x := by
    unfold rhs3
    refine ((((hnc_sm j).mul ((((contDiffAt_const.mul (hdWith3_sm 2 j)).mul (hlv v j)).mul (hx2g_sm v j)).add
      ((hdWith3_sm 3 j).mul ((hlv v j).pow 3)))).add
      ((contDiffAt_const.mul (((hdWith3_sm 1 j).mul (hx2g_sm v j)).add
        ((hdWith3_sm 2 j).mul ((hlv v j).pow 2)))).mul
        (contDiffAt_const.inner ℝ ((hγ1_sm (hdWith3_sm 0) (hlv v) (forward j)).sub
          (hγ1_sm (hdWith3_sm 0) (hlv v) (back j)))))).add
      ((contDiffAt_const.mul ((hdWith3_sm 1 j).mul (hlv v j))).mul
        (contDiffAt_const.inner ℝ ((hγ2_sm (hdWith3_sm 0) (hdWith3_sm 1) (hlv v) (hx2g_sm v) (forward j)).sub
          (hγ2_sm (hdWith3_sm 0) (hdWith3_sm 1) (hlv v) (hx2g_sm v) (back j)))))).add
      (contDiffAt_const.mul ((contDiffAt_const.add ((hdWith3_sm 0 j).smul contDiffAt_const)).inner ℝ
        ((((((contDiffAt_const.mul (hdWith3_sm 1 (forward j))).mul (hlv v (forward j))).mul (hx2g_sm v (forward j))).add
          ((hdWith3_sm 2 (forward j)).mul ((hlv v (forward j)).pow 3))).smul contDiffAt_const).sub
         (((((contDiffAt_const.mul (hdWith3_sm 1 (back j))).mul (hlv v (back j))).mul (hx2g_sm v (back j))).add
          ((hdWith3_sm 2 (back j)).mul ((hlv v (back j)).pow 3))).smul contDiffAt_const))))
  let x3g : E → P → Six := fun y v =>
    solveBlock4 (dv y) (ev y) (-rhs3 (X y) b (dWith3 y) (linFormVec (dv y) (ev y) v) (x2g y v))
  have hx3g_sm (v : P) (j : Idx) : ContDiffAt ℝ ∞ (fun y => x3g y v j) x :=
    solveBlock4_contDiffAt hdv_sm hev_sm (fun c => (hrhs3_sm v c).neg) hdt hS2 j
  let d4 : E → Idx → ℝ := fun y =>
    solveJetSlice 5 S5 r5 (X y) b (dv y) (ev y) (f5 y)
      (fun v => R5 (X y) b (dWith3 y) (linFormVec (dv y) (ev y) v) (x2g y v) (x3g y v))
  have hd4_sm (j : Idx) : ContDiffAt ℝ ∞ (fun y => d4 y j) x := by
    apply hslice S5 r5 f5 (fun y v => R5 (X y) b (dWith3 y) (linFormVec (dv y) (ev y) v) (x2g y v) (x3g y v))
      hf5 _ hdet5 j
    intro v; unfold R5
    refine ((ContDiffAt.sum fun c _ => contDiffAt_const.mul
        ((hγ5Red_sm (hdWith3_sm 1) (hdWith3_sm 2) (hdWith3_sm 3) (hdWith3_sm 4)
          (hlv v) (hx2g_sm v) (hx3g_sm v) c).inner ℝ ((hX (forward c)).sub (hX (back c))))).add
      (contDiffAt_const.mul (ContDiffAt.sum fun c _ => contDiffAt_const.mul
        ((hγ4Red_sm (hdWith3_sm 1) (hdWith3_sm 2) (hdWith3_sm 3)
          (hlv v) (hx2g_sm v) (hx3g_sm v) c).inner ℝ
          ((hγ1_sm (hdWith3_sm 0) (hlv v) (forward c)).sub (hγ1_sm (hdWith3_sm 0) (hlv v) (back c))))))).add
      (contDiffAt_const.mul (ContDiffAt.sum fun m _ =>
        ((hγ3_sm (hdWith3_sm 0) (hdWith3_sm 1) (hdWith3_sm 2) (hlv v) (hx2g_sm v) (hx3g_sm v) (m, true)).inner ℝ
          ((hγ2_sm (hdWith3_sm 0) (hdWith3_sm 1) (hlv v) (hx2g_sm v) (m + 1, false)).sub
            (hγ2_sm (hdWith3_sm 0) (hdWith3_sm 1) (hlv v) (hx2g_sm v) (m, false)))).add
        ((hγ2_sm (hdWith3_sm 0) (hdWith3_sm 1) (hlv v) (hx2g_sm v) (m, true)).inner ℝ
          ((hγ3_sm (hdWith3_sm 0) (hdWith3_sm 1) (hdWith3_sm 2) (hlv v) (hx2g_sm v) (hx3g_sm v) (m + 1, false)).sub
            (hγ3_sm (hdWith3_sm 0) (hdWith3_sm 1) (hdWith3_sm 2) (hlv v) (hx2g_sm v) (hx3g_sm v) (m, false))))))
  rcases fin5_cases' k with rfl | rfl | rfl | rfl | rfl <;> dsimp only [reconstructJet5]
  · simpa using hd0 i
  · simpa using hd1 i
  · simpa using hd2_sm i
  · simpa using hd3_sm i
  · simpa using hd4_sm i

end MinkowskiBilliard.V4
