module

public import MinkowskiBilliardLean.V4.Prop1PlanarAux
public import MinkowskiBilliardLean.V4.OvalCompletion
public import MinkowskiBilliardLean.V4.OrderCriteria
public import MinkowskiBilliardLean.V3.ThinFit

/-! Proof of **Proposition 1 (`v4.0.0`)** in the planar case `d = 2`:
For every `0 < α < 1` and `ε > 0`, constructs a smooth reversible strongly convex norm
`F : Gauge 2` within `ε` of Euclidean in `C^{3,α}(S^1)` and a smooth positively curved
table `Ω` admitting a regular triangular orbit `s ∈ triangles F Ω` with
`OrderGE F Ω s 5 ∧ ¬ OrderLE F Ω s 3`. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function Real
open scoped ContDiff RealInnerProductSpace
namespace MinkowskiBilliard.V4.Prop1P

open V3 V3.Planar V4 V3.Triangle.Isosceles

/-! ### Part 1: Explicit 1-parameter 2-jet family around the thin isosceles triangle -/

private def isoX (s : ℝ) : Idx → P
  | (0, false) => !₂[-1 / 2, -s]
  | (1, false) => !₂[1 / 2, 0]
  | (2, false) => !₂[-1 / 2, s]
  | (0, true)  => !₂[1 - s ^ 2, s]
  | (1, true)  => !₂[-(1 - s ^ 2), s]
  | (2, true)  => !₂[0, -1]

private def isoB : Axis
  | (2, true) => false
  | _         => true

private def isoPhi (s : ℝ) : Fin 3 → ℝ
  | 0 => Real.arctan s
  | 1 => Real.pi - Real.arctan s
  | 2 => -(Real.pi / 2)

private def isoN (s : ℝ) : Fin 3 → P
  | 0 => (Real.sqrt ((1 - s) ^ 2 + 1))⁻¹ • !₂[-(1 - s), -1]
  | 1 => !₂[1, 0]
  | 2 => (Real.sqrt ((1 - s) ^ 2 + 1))⁻¹ • !₂[-(1 - s), 1]

private def isoD1 (s : ℝ) : Idx → ℝ
  | (0, false) => 1 / (s - 1)
  | (1, false) => 0
  | (2, false) => -1 / (s - 1)
  | (0, true)  => -s
  | (1, true)  => s
  | (2, true)  => 0

private def isoNc (s : ℝ) : Six
  | (0, false) => s ^ 2 - 1
  | (1, false) => 2 - 2 * s ^ 2
  | (2, false) => s ^ 2 - 1
  | (0, true)  => 1
  | (1, true)  => -1
  | (2, true)  => -2 * s

private def isoEv (s : ℝ) : Six
  | (0, false) => 1 / (s - 1)
  | (1, false) => -1
  | (2, false) => 1 / (s - 1)
  | (0, true)  => 1
  | (1, true)  => -1 / (s - 1)
  | (2, true)  => 1 / (s - 1)

private def isoDvTrue (s t : ℝ) : Fin 3 → ℝ
  | 0 => (1 + t) / (s ^ 2 - 1)
  | 1 => 1 / (s ^ 2 - 1)
  | 2 => 2 * s * (2 * s - 1) / (3 * s ^ 4 - s ^ 3 - 4 * s ^ 2 + s + 1)

private def isoMoff (s t : ℝ) (j : Fin 3) : ℝ :=
  -(isoEv s (j, false) * isoEv s (j, true)) / isoDvTrue s t j

private def isoDv (s t : ℝ) : Six
  | (j, true)  => isoDvTrue s t j
  | (j, false) =>
      isoMoff s t j * isoMoff s t (j - 1) / isoMoff s t (j + 1) +
      isoEv s (j, false) ^ 2 / isoDvTrue s t j +
      isoEv s (j - 1, true) ^ 2 / isoDvTrue s t (j - 1)

private def isoD2 (s t : ℝ) (i : Idx) : ℝ := isoDv s t i / isoNc s i

private def isoD3_0 (s : ℝ) : Idx → ℝ
  | (0, false) => 3 / (s - 1) ^ 3
  | (1, false) => 0
  | (2, false) => -3 / (s - 1) ^ 3
  | (0, true)  => -3 * s / (s ^ 2 - 1) ^ 2
  | (1, true)  => 3 * s / (s ^ 2 - 1) ^ 2
  | (2, true)  => 0

private def isoD0 (s : ℝ) : Jet5 := fun i k =>
  match k with
  | 0 => isoD1 s i
  | 1 => isoD2 s 0 i
  | 2 => isoD3_0 s i
  | _ => 0

private lemma small_denoms {s : ℝ} (hs : Small s) :
    s ≠ 0 ∧ s - 1 ≠ 0 ∧ s + 1 ≠ 0 ∧ s ^ 2 - 1 ≠ 0 ∧ 2 * s - 1 ≠ 0 ∧
    3 * s ^ 2 - s - 1 ≠ 0 ∧ 3 * s ^ 4 - s ^ 3 - 4 * s ^ 2 + s + 1 ≠ 0 := by
  have h0 : 0 < s := hs.1
  have h1 : s < 1 / 8 := hs.2
  have hfac : 3 * s ^ 4 - s ^ 3 - 4 * s ^ 2 + s + 1 = (s - 1) * (s + 1) * (3 * s ^ 2 - s - 1) := by ring
  refine ⟨by linarith, by linarith, by linarith, by nlinarith, by linarith, by nlinarith, ?_⟩
  rw [hfac]
  exact mul_ne_zero (mul_ne_zero (by linarith) (by linarith)) (by nlinarith)

private lemma small_denoms_nf {s : ℝ} (hs : Small s) :
    (s * 2 - 1 ≠ 0) ∧ (1 - s * 2 ≠ 0) ∧ (1 - 2 * s ≠ 0) ∧ (1 - s ^ 2 ≠ 0) ∧
    (s * (s * 3 - 1) - 1 ≠ 0) ∧ (s * (s * (s * (s * 3 - 1) - 4) + 1) + 1 ≠ 0) ∧
    (s * (s * (s * (s * (s * 6 - 5) - 7) + 6) + 1) - 1 ≠ 0) := by
  obtain ⟨_, _, _, hs2m1, h2sm1, h3s, h3s4⟩ := small_denoms hs
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro h
  · exact h2sm1 (by linear_combination h)
  · exact h2sm1 (by linear_combination -h)
  · exact h2sm1 (by linear_combination -h)
  · exact hs2m1 (by linear_combination -h)
  · exact h3s (by linear_combination h)
  · exact h3s4 (by linear_combination h)
  · exact mul_ne_zero h2sm1 h3s4 (by linear_combination h)

private lemma iso_nc_eq (s : ℝ) (i : Idx) : normalCoeff (isoX s) isoB i = isoNc s i := by
  rcases i with ⟨j, sg⟩
  cases sg <;> rcases fin3_cases' j with rfl | rfl | rfl <;>
    simp only [normalCoeff, sign, forward, back, isoX, isoB, isoNc, basisVec,
      Bool.false_eq_true, Bool.not_true, Bool.not_false, ↓reduceIte,
      show (0 : Fin 3) + 1 = 1 by decide, show (1 : Fin 3) + 1 = 2 by decide, show (2 : Fin 3) + 1 = 0 by decide,
      show (0 : Fin 3) - 1 = 2 by decide, show (1 : Fin 3) - 1 = 0 by decide, show (2 : Fin 3) - 1 = 1 by decide,
      EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, star_trivial,
      PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one] <;> ring

private lemma iso_nc_ne {s : ℝ} (hs : Small s) (i : Idx) : isoNc s i ≠ 0 := by
  have hd := small_denoms hs
  rcases i with ⟨j, sg⟩
  cases sg <;> rcases fin3_cases' j with rfl | rfl | rfl <;> dsimp only [isoNc]
  · exact hd.2.2.2.1
  · nlinarith [hs.1, hs.2]
  · exact hd.2.2.2.1
  · norm_num
  · norm_num
  · linarith [hs.1]

private lemma iso_ev_eq {s : ℝ} (hs : Small s) {d : Jet5} (hd0 : ∀ i, d i 0 = isoD1 s i) (i : Idx) :
    eEdge isoB d i = isoEv s i := by
  obtain ⟨_, hsm1, _, _, _, _, _⟩ := small_denoms hs
  rcases i with ⟨j, sg⟩
  cases sg <;> rcases fin3_cases' j with rfl | rfl | rfl <;>
    (simp only [eEdge, Tvec, velocity, sign, forward, isoB, isoEv, basisVec, hd0, isoD1,
      Bool.false_eq_true, Bool.not_true, Bool.not_false, ↓reduceIte,
      show (0 : Fin 3) + 1 = 1 by decide, show (1 : Fin 3) + 1 = 2 by decide, show (2 : Fin 3) + 1 = 0 by decide,
      EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, star_trivial,
      PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one];
     field_simp; ring)

private lemma iso_dv_eq {s t : ℝ} (hs : Small s) {d : Jet5} (hd1 : ∀ i, d i 1 = isoD2 s t i) (i : Idx) :
    dDiag (isoX s) isoB d i = isoDv s t i := by
  unfold dDiag
  rw [iso_nc_eq, hd1, isoD2, mul_div_cancel₀ _ (iso_nc_ne hs i)]

private lemma iso_rank1 (s t : ℝ) (j : Fin 3) :
    schurDiag (isoDv s t) (isoEv s) j =
      Moff (isoDv s t) (isoEv s) j * Moff (isoDv s t) (isoEv s) (j - 1) /
      Moff (isoDv s t) (isoEv s) (j + 1) := by
  have hM (k : Fin 3) : Moff (isoDv s t) (isoEv s) k = isoMoff s t k := by
    simp only [Moff, isoMoff, isoDv]; ring
  simp only [schurDiag, isoDv, hM]; ring

private lemma iso_dv_false_formulas {s t : ℝ} (hs : Small s) (ht0 : 0 ≤ t) :
    isoDv s t (0, false) = (s + 1) * (3 * s ^ 2 * t + 4 * s ^ 2 - s * t - 2 * s - t) /
      (2 * s * (s - 1) * (2 * s - 1) * (t + 1)) ∧
    isoDv s t (1, false) = (s - 1) * (s + 1) * (3 * s ^ 2 * t + 2 * s ^ 2 - s * t - t - 2) /
      ((t + 1) * (3 * s ^ 2 - s - 1)) ∧
    isoDv s t (2, false) = -(s + 1) * (3 * s ^ 2 * t - 4 * s ^ 2 - s * t + 2 * s - t) /
      (2 * s * (s - 1) * (2 * s - 1)) := by
  obtain ⟨hs0, hsm1, hsp1, hs2m1, h2sm1, h3s, h3s4⟩ := small_denoms hs
  obtain ⟨hn1, hn2, hn3, hn4, hn5, hn6, hn7⟩ := small_denoms_nf hs
  have ht1 : t + 1 ≠ 0 := by linarith
  have h1t : 1 + t ≠ 0 := by linarith
  refine ⟨?_, ?_, ?_⟩
  · simp only [isoDv, isoMoff, isoEv, isoDvTrue, show (0 : Fin 3) - 1 = 2 by decide, show (0 : Fin 3) + 1 = 1 by decide]
    field
  · simp only [isoDv, isoMoff, isoEv, isoDvTrue, show (1 : Fin 3) - 1 = 0 by decide, show (1 : Fin 3) + 1 = 2 by decide]
    field
  · simp only [isoDv, isoMoff, isoEv, isoDvTrue, show (2 : Fin 3) - 1 = 1 by decide, show (2 : Fin 3) + 1 = 0 by decide]
    field

private lemma iso_dv_neg {s t : ℝ} (hs : Small s) (ht0 : 0 ≤ t) (hts : t < s) (i : Idx) :
    isoDv s t i < 0 := by
  have h0 := hs.1; have h1 := hs.2
  have h3s : 3 * s ^ 2 - s - 1 < 0 := by nlinarith
  have hf := iso_dv_false_formulas hs ht0
  rcases i with ⟨j, sg⟩
  cases sg
  have h1ms : 0 < 1 - s := by linarith
  have h1m2s : 0 < 1 - 2 * s := by linarith
  have h1ms2 : 0 < 1 - s ^ 2 := by nlinarith
  · rcases fin3_cases' j with rfl | rfl | rfl
    · rw [hf.1]
      apply div_neg_of_neg_of_pos
      · have hfac : 3 * s ^ 2 * t + 4 * s ^ 2 - s * t - 2 * s - t < 0 := by
          have : 3 * s ^ 2 * t + 4 * s ^ 2 - s * t - 2 * s - t = t * (3 * s ^ 2 - s - 1) + 2 * s * (2 * s - 1) := by ring
          rw [this]; nlinarith
        exact mul_neg_of_pos_of_neg (by linarith) hfac
      · have : 2 * s * (s - 1) * (2 * s - 1) * (t + 1) = 2 * s * ((1 - s) * (1 - 2 * s)) * (t + 1) := by ring
        rw [this]; positivity
    · rw [hf.2.1]
      apply div_neg_of_pos_of_neg
      · have hfac : 0 < t * (1 + s - 3 * s ^ 2) + 2 * (1 - s ^ 2) := by nlinarith
        have : (s - 1) * (s + 1) * (3 * s ^ 2 * t + 2 * s ^ 2 - s * t - t - 2) =
            (1 - s ^ 2) * (t * (1 + s - 3 * s ^ 2) + 2 * (1 - s ^ 2)) := by ring
        rw [this]; exact mul_pos h1ms2 hfac
      · nlinarith
    · rw [hf.2.2]
      apply div_neg_of_neg_of_pos
      · have hfac : 0 < 2 * s * (1 - 2 * s) - t * (1 + s - 3 * s ^ 2) := by nlinarith
        have : -(s + 1) * (3 * s ^ 2 * t - 4 * s ^ 2 - s * t + 2 * s - t) =
            -(s + 1) * (2 * s * (1 - 2 * s) - t * (1 + s - 3 * s ^ 2)) := by ring
        rw [this]; exact mul_neg_of_neg_of_pos (by linarith) hfac
      · have : 2 * s * (s - 1) * (2 * s - 1) = 2 * s * ((1 - s) * (1 - 2 * s)) := by ring
        rw [this]; positivity
  · rcases fin3_cases' j with rfl | rfl | rfl <;> dsimp only [isoDv, isoDvTrue]
    · exact div_neg_of_pos_of_neg (by linarith) (by nlinarith)
    · exact div_neg_of_pos_of_neg one_pos (by nlinarith)
    · apply div_neg_of_neg_of_pos (by nlinarith)
      have : 3 * s ^ 4 - s ^ 3 - 4 * s ^ 2 + s + 1 = (1 - s ^ 2) * (1 + s - 3 * s ^ 2) := by ring
      rw [this]; nlinarith

private lemma iso_linForm_ne_zero {s t : ℝ} (hs : Small s) (ht0 : 0 ≤ t) (i : Idx) :
    (linForm (isoDv s t) (isoEv s) i).1 ≠ 0 ∨ (linForm (isoDv s t) (isoEv s) i).2 ≠ 0 := by
  obtain ⟨hs0, hsm1, hsp1, hs2m1, h2sm1, h3s, h3s4⟩ := small_denoms hs
  obtain ⟨hn1, hn2, hn3, hn4, hn5, hn6, hn7⟩ := small_denoms_nf hs
  have hd := small_denoms hs
  have ht1 : 1 + t ≠ 0 := by linarith
  have ht1' : t + 1 ≠ 0 := by linarith
  have h10 : ((1 : Fin 3) = 0) = False := by decide
  have h20 : ((2 : Fin 3) = 0) = False := by decide
  have h21 : ((2 : Fin 3) = 1) = False := by decide
  rcases i with ⟨j, sg⟩
  cases sg
  · rcases fin3_cases' j with rfl | rfl | rfl
    · left; simp [linForm, linFormPos]
    · right; simp [linForm, linFormPos, h10]
    · left
      have hval : (linForm (isoDv s t) (isoEv s) (2, false)).1 = -1 / (t + 1) := by
        simp only [linForm, linFormPos, Moff, isoDv, isoDvTrue, isoEv, h20, h21, ↓reduceIte]
        field
      rw [hval]; exact div_ne_zero (by norm_num) (by linarith)
  · rcases fin3_cases' j with rfl | rfl | rfl
    · right
      have hval : (linForm (isoDv s t) (isoEv s) (0, true)).2 = -(s ^ 2 - 1) / (1 + t) := by
        simp only [linForm, linFormPos, isoDv, isoDvTrue, isoEv, show (0 : Fin 3) + 1 = 1 by decide, h10, ↓reduceIte]
        field
      rw [hval]; exact div_ne_zero (neg_ne_zero.mpr hd.2.2.2.1) ht1
    · left
      have hval : (linForm (isoDv s t) (isoEv s) (1, true)).1 = -(s + 1) / (t + 1) := by
        simp only [linForm, linFormPos, Moff, isoDv, isoDvTrue, isoEv, show (1 : Fin 3) + 1 = 2 by decide,
          h10, h20, h21, ↓reduceIte]
        field
      rw [hval]; exact div_ne_zero (neg_ne_zero.mpr hd.2.2.1) (by linarith)
    · right
      have hval : (linForm (isoDv s t) (isoEv s) (2, true)).2 = (s ^ 2 - 1) / (t + 1) := by
        simp only [linForm, linFormPos, Moff, isoDv, isoDvTrue, isoEv, show (2 : Fin 3) + 1 = 0 by decide,
          h20, h21, ↓reduceIte]
        field
      rw [hval]; exact div_ne_zero hd.2.2.2.1 (by linarith)

private lemma iso_lineDet_antisymm (dv ev : Six) (i j : Idx) :
    lineDet dv ev j i = -lineDet dv ev i j := by unfold lineDet; ring

set_option maxHeartbeats 600000 in
/-- All 15 pairwise `lineDet`s of `(isoDv s t, isoEv s)` are nonzero for `0 < t < s`,
and all 6 pairwise `lineDet`s within `S3 = {(0,F),(1,F),(2,F),(0,T)}` are already nonzero at `t = 0`! -/
private lemma iso_lineDet_ne {s t : ℝ} (hs : Small s) (ht0 : 0 ≤ t) (hts : t < s) {i j : Idx} (hij : i ≠ j)
    (h12 : (i = (1, false) ∧ j = (2, true)) ∨ (i = (2, true) ∧ j = (1, false)) → 0 < t) :
    lineDet (isoDv s t) (isoEv s) i j ≠ 0 := by
  obtain ⟨hs0, hsm1, hsp1, hs2m1, h2sm1, h3s, h3s4⟩ := small_denoms hs
  obtain ⟨hn1, hn2, hn3, hn4, hn5, hn6, hn7⟩ := small_denoms_nf hs
  have hd := small_denoms hs
  have h0 := hs.1; have h1 := hs.2
  have ht1 : t + 1 ≠ 0 := by linarith
  have h1t : 1 + t ≠ 0 := by linarith
  have h10 : ((1 : Fin 3) = 0) = False := by decide
  have h20 : ((2 : Fin 3) = 0) = False := by decide
  have h21 : ((2 : Fin 3) = 1) = False := by decide
  -- Helper proving `lineDet dv ev a b ≠ 0` from its factored form
  have hne_0f_1f : lineDet (isoDv s t) (isoEv s) (0, false) (1, false) ≠ 0 := by
    simp [lineDet, linForm, linFormPos, h10]
  have hne_0f_2f : lineDet (isoDv s t) (isoEv s) (0, false) (2, false) ≠ 0 := by
    have hv : lineDet (isoDv s t) (isoEv s) (0, false) (2, false) =
        -2 * s * (s - 1) * (2 * s - 1) / ((t + 1) * (3 * s ^ 2 - s - 1)) := by
      simp only [lineDet, linForm, linFormPos, Moff, isoDv, isoDvTrue, isoEv, h20, h21, ↓reduceIte]
      field
    rw [hv]; exact div_ne_zero (by nlinarith) (mul_ne_zero ht1 hd.2.2.2.2.2.1)
  have hne_0f_0t : lineDet (isoDv s t) (isoEv s) (0, false) (0, true) ≠ 0 := by
    have hv : lineDet (isoDv s t) (isoEv s) (0, false) (0, true) = -(s - 1) * (s + 1) / (t + 1) := by
      simp only [lineDet, linForm, linFormPos, isoDv, isoDvTrue, isoEv, show (0 : Fin 3) + 1 = 1 by decide, h10, ↓reduceIte]
      field_simp [hd.2.1, hd.2.2.2.1, ht1, h1t]; ring
    rw [hv]; exact div_ne_zero (by nlinarith) ht1
  have hne_0f_1t : lineDet (isoDv s t) (isoEv s) (0, false) (1, true) ≠ 0 := by
    have hv : lineDet (isoDv s t) (isoEv s) (0, false) (1, true) =
        (s - 1) * (s + 1) * (3 * s ^ 2 * t - s ^ 2 - s * t + s - t - 1) / ((t + 1) * (3 * s ^ 2 - s - 1)) := by
      simp only [lineDet, linForm, linFormPos, Moff, isoDv, isoDvTrue, isoEv, show (1 : Fin 3) + 1 = 2 by decide,
        h10, h20, h21, ↓reduceIte]
      field
    rw [hv]
    have hnum : 3 * s ^ 2 * t - s ^ 2 - s * t + s - t - 1 < 0 := by
      have : 3 * s ^ 2 * t - s ^ 2 - s * t + s - t - 1 = t * (3 * s ^ 2 - s - 1) - (s ^ 2 - s + 1) := by ring
      rw [this]; nlinarith
    exact div_ne_zero (mul_ne_zero (mul_ne_zero hd.2.1 hd.2.2.1) hnum.ne) (mul_ne_zero ht1 hd.2.2.2.2.2.1)
  have hne_0f_2t : lineDet (isoDv s t) (isoEv s) (0, false) (2, true) ≠ 0 := by
    have hv : lineDet (isoDv s t) (isoEv s) (0, false) (2, true) = (s - 1) * (s + 1) / (t + 1) := by
      simp only [lineDet, linForm, linFormPos, Moff, isoDv, isoDvTrue, isoEv, show (2 : Fin 3) + 1 = 0 by decide,
        h20, h21, ↓reduceIte]
      field
    rw [hv]; exact div_ne_zero (mul_ne_zero hd.2.1 hd.2.2.1) ht1
  have hne_1f_2f : lineDet (isoDv s t) (isoEv s) (1, false) (2, false) ≠ 0 := by
    have hv : lineDet (isoDv s t) (isoEv s) (1, false) (2, false) = 1 / (t + 1) := by
      simp only [lineDet, linForm, linFormPos, Moff, isoDv, isoDvTrue, isoEv, h10, h20, h21, ↓reduceIte]
      field
    rw [hv]; exact div_ne_zero one_ne_zero ht1
  have hne_1f_0t : lineDet (isoDv s t) (isoEv s) (1, false) (0, true) ≠ 0 := by
    have hv : lineDet (isoDv s t) (isoEv s) (1, false) (0, true) = (s + 1) / (t + 1) := by
      simp only [lineDet, linForm, linFormPos, isoDv, isoDvTrue, isoEv, show (0 : Fin 3) + 1 = 1 by decide, h10, ↓reduceIte]
      field_simp [hd.2.1, hd.2.2.1, hd.2.2.2.1, ht1, h1t]; ring
    rw [hv]; exact div_ne_zero hd.2.2.1 ht1
  have hne_1f_1t : lineDet (isoDv s t) (isoEv s) (1, false) (1, true) ≠ 0 := by
    have hv : lineDet (isoDv s t) (isoEv s) (1, false) (1, true) = (s + 1) / (t + 1) := by
      simp only [lineDet, linForm, linFormPos, Moff, isoDv, isoDvTrue, isoEv, show (1 : Fin 3) + 1 = 2 by decide,
        h10, h20, h21, ↓reduceIte]
      field
    rw [hv]; exact div_ne_zero hd.2.2.1 ht1
  have hne_2f_0t : lineDet (isoDv s t) (isoEv s) (2, false) (0, true) ≠ 0 := by
    have hv : lineDet (isoDv s t) (isoEv s) (2, false) (0, true) =
        -(s - 1) * (s + 1) * (s ^ 2 - s + 1) / ((t + 1) ^ 2 * (3 * s ^ 2 - s - 1)) := by
      simp only [lineDet, linForm, linFormPos, Moff, isoDv, isoDvTrue, isoEv, show (0 : Fin 3) + 1 = 1 by decide,
        h10, h20, h21, ↓reduceIte]
      field
    rw [hv]
    exact div_ne_zero (mul_ne_zero (by nlinarith) (by nlinarith : s ^ 2 - s + 1 ≠ 0))
      (mul_ne_zero (pow_ne_zero 2 ht1) hd.2.2.2.2.2.1)
  have hne_2f_1t : lineDet (isoDv s t) (isoEv s) (2, false) (1, true) ≠ 0 := by
    have hv : lineDet (isoDv s t) (isoEv s) (2, false) (1, true) = -(s - 1) * (s + 1) / (t + 1) := by
      simp only [lineDet, linForm, linFormPos, Moff, isoDv, isoDvTrue, isoEv, show (1 : Fin 3) + 1 = 2 by decide,
        h10, h20, h21, ↓reduceIte]
      field
    rw [hv]; exact div_ne_zero (by nlinarith) ht1
  have hne_2f_2t : lineDet (isoDv s t) (isoEv s) (2, false) (2, true) ≠ 0 := by
    have hv : lineDet (isoDv s t) (isoEv s) (2, false) (2, true) = -(s - 1) * (s + 1) / (t + 1) := by
      simp only [lineDet, linForm, linFormPos, Moff, isoDv, isoDvTrue, isoEv, show (2 : Fin 3) + 1 = 0 by decide,
        h20, h21, ↓reduceIte]
      field
    rw [hv]; exact div_ne_zero (by nlinarith) ht1
  have hne_0t_1t : lineDet (isoDv s t) (isoEv s) (0, true) (1, true) ≠ 0 := by
    have hv : lineDet (isoDv s t) (isoEv s) (0, true) (1, true) =
        -(s - 1) * (s + 1) ^ 2 * (3 * s ^ 2 * t + 2 * s ^ 2 - s * t - t - 2) / ((t + 1) ^ 2 * (3 * s ^ 2 - s - 1)) := by
      simp only [lineDet, linForm, linFormPos, Moff, isoDv, isoDvTrue, isoEv, show (0 : Fin 3) + 1 = 1 by decide,
        show (1 : Fin 3) + 1 = 2 by decide, h10, h20, h21, ↓reduceIte]
      field
    rw [hv]
    have hnum : 3 * s ^ 2 * t + 2 * s ^ 2 - s * t - t - 2 < 0 := by
      have : 3 * s ^ 2 * t + 2 * s ^ 2 - s * t - t - 2 = t * (3 * s ^ 2 - s - 1) - 2 * (1 - s ^ 2) := by ring
      rw [this]; nlinarith
    exact div_ne_zero (mul_ne_zero (by nlinarith) hnum.ne) (mul_ne_zero (pow_ne_zero 2 ht1) hd.2.2.2.2.2.1)
  have hne_0t_2t : lineDet (isoDv s t) (isoEv s) (0, true) (2, true) ≠ 0 := by
    have hv : lineDet (isoDv s t) (isoEv s) (0, true) (2, true) =
        -(s - 1) * (s + 1) ^ 2 * (3 * s ^ 2 * t + 4 * s ^ 2 - s * t - 2 * s - t) / (2 * s * (2 * s - 1) * (t + 1) ^ 2) := by
      simp only [lineDet, linForm, linFormPos, Moff, isoDv, isoDvTrue, isoEv, show (0 : Fin 3) + 1 = 1 by decide,
        show (2 : Fin 3) + 1 = 0 by decide, h10, h20, h21, ↓reduceIte]
      field
    rw [hv]
    have hnum : 3 * s ^ 2 * t + 4 * s ^ 2 - s * t - 2 * s - t < 0 := by
      have : 3 * s ^ 2 * t + 4 * s ^ 2 - s * t - 2 * s - t = t * (3 * s ^ 2 - s - 1) + 2 * s * (2 * s - 1) := by ring
      rw [this]; nlinarith
    exact div_ne_zero (mul_ne_zero (by nlinarith) hnum.ne) (mul_ne_zero (by nlinarith) (pow_ne_zero 2 ht1))
  have hne_1t_2t : lineDet (isoDv s t) (isoEv s) (1, true) (2, true) ≠ 0 := by
    have hv : lineDet (isoDv s t) (isoEv s) (1, true) (2, true) =
        (s - 1) * (s + 1) ^ 2 * (3 * s ^ 2 * t - 4 * s ^ 2 - s * t + 2 * s - t) / (2 * s * (2 * s - 1) * (t + 1)) := by
      simp only [lineDet, linForm, linFormPos, Moff, isoDv, isoDvTrue, isoEv, show (1 : Fin 3) + 1 = 2 by decide,
        show (2 : Fin 3) + 1 = 0 by decide, h10, h20, h21, ↓reduceIte]
      field
    rw [hv]
    have hnum : 0 < 3 * s ^ 2 * t - 4 * s ^ 2 - s * t + 2 * s - t := by
      have : 3 * s ^ 2 * t - 4 * s ^ 2 - s * t + 2 * s - t = 2 * s * (1 - 2 * s) - t * (1 + s - 3 * s ^ 2) := by ring
      rw [this]; nlinarith
    exact div_ne_zero (mul_ne_zero (by nlinarith) hnum.ne') (mul_ne_zero (by nlinarith) ht1)
  have hne_1f_2t (htp : 0 < t) : lineDet (isoDv s t) (isoEv s) (1, false) (2, true) ≠ 0 := by
    have hv : lineDet (isoDv s t) (isoEv s) (1, false) (2, true) =
        t * (s + 1) * (3 * s ^ 2 - s - 1) / (2 * s * (2 * s - 1) * (t + 1)) := by
      simp only [lineDet, linForm, linFormPos, Moff, isoDv, isoDvTrue, isoEv, show (2 : Fin 3) + 1 = 0 by decide,
        h10, h20, h21, ↓reduceIte]
      field
    rw [hv]; exact div_ne_zero (mul_ne_zero (mul_ne_zero htp.ne' hd.2.2.1) hd.2.2.2.2.2.1) (mul_ne_zero (by nlinarith) ht1)
  rcases i with ⟨i1, i2⟩; rcases j with ⟨j1, j2⟩
  cases i2 <;> cases j2 <;> rcases fin3_cases' i1 with rfl | rfl | rfl <;> rcases fin3_cases' j1 with rfl | rfl | rfl
  all_goals try exact absurd rfl hij
  all_goals try exact hne_0f_1f
  all_goals try exact hne_0f_2f
  all_goals try exact hne_0f_0t
  all_goals try exact hne_0f_1t
  all_goals try exact hne_0f_2t
  all_goals try exact hne_1f_2f
  all_goals try exact hne_1f_0t
  all_goals try exact hne_1f_1t
  all_goals try exact hne_2f_0t
  all_goals try exact hne_2f_1t
  all_goals try exact hne_2f_2t
  all_goals try exact hne_0t_1t
  all_goals try exact hne_0t_2t
  all_goals try exact hne_1t_2t
  all_goals try (rw [iso_lineDet_antisymm]; exact neg_ne_zero.mpr hne_0f_1f)
  all_goals try (rw [iso_lineDet_antisymm]; exact neg_ne_zero.mpr hne_0f_2f)
  all_goals try (rw [iso_lineDet_antisymm]; exact neg_ne_zero.mpr hne_0f_0t)
  all_goals try (rw [iso_lineDet_antisymm]; exact neg_ne_zero.mpr hne_0f_1t)
  all_goals try (rw [iso_lineDet_antisymm]; exact neg_ne_zero.mpr hne_0f_2t)
  all_goals try (rw [iso_lineDet_antisymm]; exact neg_ne_zero.mpr hne_1f_2f)
  all_goals try (rw [iso_lineDet_antisymm]; exact neg_ne_zero.mpr hne_1f_0t)
  all_goals try (rw [iso_lineDet_antisymm]; exact neg_ne_zero.mpr hne_1f_1t)
  all_goals try (rw [iso_lineDet_antisymm]; exact neg_ne_zero.mpr hne_2f_0t)
  all_goals try (rw [iso_lineDet_antisymm]; exact neg_ne_zero.mpr hne_2f_1t)
  all_goals try (rw [iso_lineDet_antisymm]; exact neg_ne_zero.mpr hne_2f_2t)
  all_goals try (rw [iso_lineDet_antisymm]; exact neg_ne_zero.mpr hne_0t_1t)
  all_goals try (rw [iso_lineDet_antisymm]; exact neg_ne_zero.mpr hne_0t_2t)
  all_goals try (rw [iso_lineDet_antisymm]; exact neg_ne_zero.mpr hne_1t_2t)
  · exact hne_1f_2t (h12 (Or.inl ⟨rfl, rfl⟩))
  · rw [iso_lineDet_antisymm]; exact neg_ne_zero.mpr (hne_1f_2t (h12 (Or.inr ⟨rfl, rfl⟩)))

set_option maxHeartbeats 400000 in
set_option maxRecDepth 2000 in
/-- At `t = 0`, the cubic residual `R3` vanishes identically on all `v : P`! -/
private lemma iso_R3_zero {s : ℝ} (hs : Small s) (v : P) :
    R3 (isoX s) isoB (isoD0 s) (linFormVec (isoDv s 0) (isoEv s) v) = 0 := by
  refine (R3_homog (isoX s) isoB (isoD0 s) (isoDv s 0) (isoEv s)).eq_zero_of_eval ?_ v
  obtain ⟨hs0, hsm1, hsp1, hs2m1, h2sm1, h3s, h3s4⟩ := small_denoms hs
  obtain ⟨hn1, hn2, hn3, hn4, hn5, hn6, hn7⟩ := small_denoms_nf hs
  have hf0 := iso_dv_false_formulas hs le_rfl
  have hdv0f : isoDv s 0 (0, false) = (s + 1) / (s - 1) := by rw [hf0.1]; field
  have hdv1f : isoDv s 0 (1, false) = 2 * (s ^ 2 - 1) ^ 2 / (3 * s ^ 2 - s - 1) := by rw [hf0.2.1]; field
  have hdv2f : isoDv s 0 (2, false) = (s + 1) / (s - 1) := by rw [hf0.2.2]; field
  have h10 : ((1 : Fin 3) = 0) = False := by decide
  have h20 : ((2 : Fin 3) = 0) = False := by decide
  have h21 : ((2 : Fin 3) = 1) = False := by decide
  have hlf0f : linForm (isoDv s 0) (isoEv s) (0, false) = (1, 0) := by simp [linForm, linFormPos]
  have hlf1f : linForm (isoDv s 0) (isoEv s) (1, false) = (0, 1) := by simp [linForm, linFormPos, h10]
  have hlf2f : linForm (isoDv s 0) (isoEv s) (2, false) =
      (-1, -2 * s * (s - 1) * (2 * s - 1) / (3 * s ^ 2 - s - 1)) := by
    apply Prod.ext <;> (simp only [linForm, linFormPos, Moff, isoDv, isoDvTrue, isoEv, h20, h21, ↓reduceIte]; field)
  have hlf0t : linForm (isoDv s 0) (isoEv s) (0, true) = (-s - 1, -(s ^ 2 - 1)) := by
    apply Prod.ext <;> (simp only [linForm, linFormPos, isoDv, isoDvTrue, isoEv,
      show (0 : Fin 3) + 1 = 1 by decide, h10, ↓reduceIte]; field)
  have hlf1t : linForm (isoDv s 0) (isoEv s) (1, true) =
      (-s - 1, -(s ^ 2 - 1) * (s ^ 2 - s + 1) / (3 * s ^ 2 - s - 1)) := by
    apply Prod.ext <;> (simp only [linForm, linFormPos, Moff, isoDv, isoDvTrue, isoEv,
      show (1 : Fin 3) + 1 = 2 by decide, h10, h20, h21, ↓reduceIte]; field)
  have hlf2t : linForm (isoDv s 0) (isoEv s) (2, true) = (0, s ^ 2 - 1) := by
    apply Prod.ext <;> (simp only [linForm, linFormPos, Moff, isoDv, isoDvTrue, isoEv,
      show (2 : Fin 3) + 1 = 0 by decide, h20, h21, ↓reduceIte]; field)
  have hd2_0f : isoD2 s 0 (0, false) = 1 / (s - 1) ^ 2 := by unfold isoD2 isoNc; rw [hdv0f]; field
  have hd2_1f : isoD2 s 0 (1, false) = (1 - s ^ 2) / (3 * s ^ 2 - s - 1) := by unfold isoD2 isoNc; rw [hdv1f]; field
  have hd2_2f : isoD2 s 0 (2, false) = 1 / (s - 1) ^ 2 := by unfold isoD2 isoNc; rw [hdv2f]; field
  have hd2_0t : isoD2 s 0 (0, true) = 1 / (s ^ 2 - 1) := by unfold isoD2 isoNc isoDv isoDvTrue; field
  have hd2_1t : isoD2 s 0 (1, true) = -1 / (s ^ 2 - 1) := by unfold isoD2 isoNc isoDv isoDvTrue; field
  have hd2_2t : isoD2 s 0 (2, true) = -(2 * s - 1) / (3 * s ^ 4 - s ^ 3 - 4 * s ^ 2 + s + 1) := by
    unfold isoD2 isoNc isoDv isoDvTrue; field
  have hn5' : s * (3 * s - 1) - 1 ≠ 0 := by intro h; exact h3s (by linear_combination h)
  have hn6' : s * (s * (s * (3 * s - 1) - 4) + 1) + 1 ≠ 0 := by intro h; exact h3s4 (by linear_combination h)
  intro m
  fin_cases m <;> (
    unfold R3
    simp_rw [iso_nc_eq]
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    simp only [Fin.sum_univ_three, Fintype.sum_bool, γ1, Tvec, velocity, sign, forward, back,
      isoD0, isoD1, isoD3_0, isoB, isoNc, linFormVec,
      Bool.false_eq_true, Bool.not_true, Bool.not_false, ↓reduceIte,
      show (0 : Fin 3) + 1 = 1 by decide, show (1 : Fin 3) + 1 = 2 by decide, show (2 : Fin 3) + 1 = 0 by decide,
      show (0 : Fin 3) - 1 = 2 by decide, show (1 : Fin 3) - 1 = 0 by decide, show (2 : Fin 3) - 1 = 1 by decide,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [hlf0f, hlf1f, hlf2f, hlf0t, hlf1t, hlf2t, hd2_0f, hd2_1f, hd2_2f, hd2_0t, hd2_1t, hd2_2t]
    simp only [basisVec, Bool.false_eq_true, ↓reduceIte,
      EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, star_trivial,
      PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one,
      zero_add, add_zero, mul_zero, zero_mul, one_mul, mul_one]
    push_cast
    field)

/-! ### Part 2: Matching `F₀` angular support jets at `isoPhi s 0, 1, 2` -/

private lemma isoPhi_cos_sin {s : ℝ} :
    (Real.cos (isoPhi s 0) = 1 / Real.sqrt (1 + s ^ 2) ∧ Real.sin (isoPhi s 0) = s / Real.sqrt (1 + s ^ 2)) ∧
    (Real.cos (isoPhi s 1) = -(1 / Real.sqrt (1 + s ^ 2)) ∧ Real.sin (isoPhi s 1) = s / Real.sqrt (1 + s ^ 2)) ∧
    (Real.cos (isoPhi s 2) = 0 ∧ Real.sin (isoPhi s 2) = -1) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · dsimp only [isoPhi]; rw [Real.cos_arctan]
  · dsimp only [isoPhi]; rw [Real.sin_arctan]
  · dsimp only [isoPhi]; rw [Real.cos_pi_sub, Real.cos_arctan]
  · dsimp only [isoPhi]; rw [Real.sin_pi_sub, Real.sin_arctan]
  · dsimp only [isoPhi]; rw [Real.cos_neg, Real.cos_pi_div_two]
  · dsimp only [isoPhi]; rw [Real.sin_neg, Real.sin_pi_div_two]

private lemma isoPhi_sep {s : ℝ} (hs : Small s) {i j : Fin 3} (hij : i ≠ j) :
    s < ‖direction (isoPhi s j) - ⟪direction (isoPhi s i), direction (isoPhi s j)⟫ • direction (isoPhi s i)‖ := by
  have hcs := isoPhi_cos_sin (s := s)
  have hsq : Real.sqrt (1 + s ^ 2) ^ 2 = 1 + s ^ 2 := Real.sq_sqrt (by positivity)
  have hsp : (0 : ℝ) < Real.sqrt (1 + s ^ 2) := by positivity
  have h0 := hs.1; have h1 := hs.2
  have hnorm_formula (a b : Fin 3) :
      ‖direction (isoPhi s b) - ⟪direction (isoPhi s a), direction (isoPhi s b)⟫ • direction (isoPhi s a)‖ ^ 2 =
      1 - ⟪direction (isoPhi s a), direction (isoPhi s b)⟫ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
      real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_comm (direction (isoPhi s a)) (direction (isoPhi s b)),
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, direction_norm, direction_norm]; ring
  have hgt_sq : s ^ 2 < 1 - ⟪direction (isoPhi s i), direction (isoPhi s j)⟫ ^ 2 := by
    have hdot_eq (a b : Fin 3) : ⟪direction (isoPhi s a), direction (isoPhi s b)⟫ =
        Real.cos (isoPhi s a) * Real.cos (isoPhi s b) + Real.sin (isoPhi s a) * Real.sin (isoPhi s b) := by
      simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, direction]; ring
    rw [hdot_eq]
    rcases fin3_cases' i with rfl | rfl | rfl <;> rcases fin3_cases' j with rfl | rfl | rfl
    all_goals try exact absurd rfl hij
    all_goals simp only [hcs.1.1, hcs.1.2, hcs.2.1.1, hcs.2.1.2, hcs.2.2.1, hcs.2.2.2]
    all_goals (
      have hsq4 : Real.sqrt (1 + s ^ 2) ^ 4 = (1 + s ^ 2) ^ 2 := by
        calc _ = (Real.sqrt (1 + s ^ 2) ^ 2) ^ 2 := by ring
          _ = (1 + s ^ 2) ^ 2 := by rw [hsq]
      field_simp
      try rw [hsq4]
      try rw [hsq]
      have h1s : 1 + s ^ 2 < 2 := by nlinarith
      have h4 : (1 + s ^ 2) ^ 2 < 4 := by nlinarith
      nlinarith [sq_pos_of_pos h0])
  rw [← hnorm_formula i j] at hgt_sq
  nlinarith [norm_nonneg (direction (isoPhi s j) - ⟪direction (isoPhi s i), direction (isoPhi s j)⟫ • direction (isoPhi s i))]

private lemma iso_F0_local_quad {s : ℝ} (_hs : Small s) {F₀ : Gauge 2} (hfit : Fits F₀ s) :
    ((F₀ : P → ℝ) ∘ direction =ᶠ[𝓝 (isoPhi s 0)] fun u => Real.sqrt (k s * Real.cos u ^ 2 + Real.sin u ^ 2)) ∧
    ((F₀ : P → ℝ) ∘ direction =ᶠ[𝓝 (isoPhi s 1)] fun u => Real.sqrt (k s * Real.cos u ^ 2 + Real.sin u ^ 2)) ∧
    ((F₀ : P → ℝ) ∘ direction =ᶠ[𝓝 (isoPhi s 2)] fun u => Real.sqrt (Hs s * Real.cos u ^ 2 + Real.sin u ^ 2)) := by
  have hcs := isoPhi_cos_sin (s := s)
  have hsp : (0 : ℝ) < Real.sqrt (1 + s ^ 2) := by positivity
  have hscale (r : ℝ) (hr : 0 < r) (l : ℝ) (θ : ℝ) (u0 : P)
      (heq_u : r • direction θ = u0)
      (hloc : ∀ᶠ x in 𝓝 u0, F₀ x ^ 2 = quad l x) :
      ((F₀ : P → ℝ) ∘ direction) =ᶠ[𝓝 θ] fun u => Real.sqrt (l * Real.cos u ^ 2 + Real.sin u ^ 2) := by
    have htend : Tendsto (fun u => r • direction u) (𝓝 θ) (𝓝 u0) := by
      have hc : ContinuousAt (fun u => r • direction u) θ :=
        ContinuousAt.smul (f := fun _ => r) (g := direction) continuousAt_const direction_smooth.continuous.continuousAt
      have ht := hc.tendsto
      rwa [heq_u] at ht
    filter_upwards [htend.eventually hloc] with u hu
    change F₀ (r • direction u) ^ 2 = quad l (r • direction u) at hu
    simp only [map_smul_eq_mul, Real.norm_of_nonneg hr.le, quad, map_smul, smul_eq_mul, mul_pow] at hu
    have hsq : F₀ (direction u) ^ 2 = l * Real.cos u ^ 2 + Real.sin u ^ 2 := by
      have hX : V3.Triangle.Isosceles.X (direction u) = Real.cos u := rfl
      have hY : V3.Triangle.Isosceles.Y (direction u) = Real.sin u := rfl
      rw [hX, hY] at hu
      have hr2 : r ^ 2 ≠ 0 := pow_ne_zero 2 hr.ne'
      have hmul : r ^ 2 * F₀ (direction u) ^ 2 = r ^ 2 * (l * Real.cos u ^ 2 + Real.sin u ^ 2) := by linarith
      exact mul_left_cancel₀ hr2 hmul
    rw [Function.comp_apply, ← hsq, Real.sqrt_sq (apply_nonneg F₀ (direction u))]
  refine ⟨?_, ?_, ?_⟩
  · apply hscale (Real.sqrt (1 + s ^ 2)) hsp (k s) (isoPhi s 0) (v s) _ hfit.1
    ext c; fin_cases c
    · simp [direction, v, pt, hcs.1.1]; field_simp [hsp.ne']
    · simp [direction, v, pt, hcs.1.2]; field_simp [hsp.ne']
  · apply hscale (Real.sqrt (1 + s ^ 2)) hsp (k s) (isoPhi s 1) (w s) _ hfit.2.1
    ext c; fin_cases c
    · simp [direction, w, pt, hcs.2.1.1]; field_simp [hsp.ne']
    · simp [direction, w, pt, hcs.2.1.2]; field_simp [hsp.ne']
  · apply hscale 1 one_pos (Hs s) (isoPhi s 2) z _ hfit.2.2
    ext c; fin_cases c <;> simp [direction, z, pt, hcs.2.2.1, hcs.2.2.2]

set_option maxHeartbeats 400000 in
private lemma iso_F0_jets {s : ℝ} (hs : Small s) {F₀ : Gauge 2} (hfit : Fits F₀ s) (hh₀ : StrongGauge (F₀ : P → ℝ)) :
    ∀ j : Fin 3,
      let h₀ := ((F₀ : P → ℝ) ∘ direction) (isoPhi s j)
      let h₁ := deriv ((F₀ : P → ℝ) ∘ direction) (isoPhi s j)
      supportPt (F₀ : P → ℝ) (isoPhi s j) = isoX s (j, true) ∧
      ∀ k : Fin 4,
        iteratedDeriv k.val ((F₀ : P → ℝ) ∘ direction) (isoPhi s j) =
          supportJet5OfGraph (isoB (j, true)) (isoPhi s j) h₀ h₁ (isoD0 s (j, true)) ⟨k.val, by omega⟩ := by
  have hloc := iso_F0_local_quad hs hfit
  have hcs := isoPhi_cos_sin (s := s)
  have hsq : Real.sqrt (1 + s ^ 2) ^ 2 = 1 + s ^ 2 := Real.sq_sqrt (by positivity)
  have hsp : (0 : ℝ) < Real.sqrt (1 + s ^ 2) := by positivity
  obtain ⟨hs0, hsm1, hsp1, hs2m1, h2sm1, h3s, h3s4⟩ := small_denoms hs
  obtain ⟨hn1, hn2, hn3, hn4, hn5, hn6, hn7⟩ := small_denoms_nf hs
  intro j
  rcases fin3_cases' j with rfl | rfl | rfl
  · have hq := quad_support_derivs hs.kp (isoPhi s 0)
    have hf0 : Real.sqrt (k s * Real.cos (isoPhi s 0) ^ 2 + Real.sin (isoPhi s 0) ^ 2) = 1 / Real.sqrt (1 + s ^ 2) := by
      rw [hcs.1.1, hcs.1.2, k]
      have h2 : (1 - s ^ 2) * (1 / Real.sqrt (1 + s ^ 2)) ^ 2 + (s / Real.sqrt (1 + s ^ 2)) ^ 2 =
          (1 / Real.sqrt (1 + s ^ 2)) ^ 2 := by
        field_simp; ring
      rw [h2, Real.sqrt_sq (by positivity)]
    have h0e : ((F₀ : P → ℝ) ∘ direction) (isoPhi s 0) = 1 / Real.sqrt (1 + s ^ 2) := by
      rw [hloc.1.eq_of_nhds]; exact hf0
    have h1e : deriv ((F₀ : P → ℝ) ∘ direction) (isoPhi s 0) = s ^ 3 / Real.sqrt (1 + s ^ 2) := by
      rw [hloc.1.deriv_eq, hq.2.2.1]; dsimp only; rw [hf0, hcs.1.1, hcs.1.2, k]
      field_simp; ring
    have h2e : iteratedDeriv 2 ((F₀ : P → ℝ) ∘ direction) (isoPhi s 0) =
        (-s ^ 6 - s ^ 4 + s ^ 2) / Real.sqrt (1 + s ^ 2) := by
      rw [hloc.1.iteratedDeriv_eq 2, hq.2.2.2.1, ← hloc.1.deriv_eq]; dsimp only; rw [h1e, hf0, hcs.1.1, hcs.1.2, k]
      field_simp; ring
    have h3e : iteratedDeriv 3 ((F₀ : P → ℝ) ∘ direction) (isoPhi s 0) =
        s ^ 3 * (3 * s ^ 6 + 3 * s ^ 4 - 3 * s ^ 2 - 4) / Real.sqrt (1 + s ^ 2) := by
      rw [hloc.1.iteratedDeriv_eq 3, hq.2.2.2.2, ← hloc.1.deriv_eq, ← hloc.1.iteratedDeriv_eq 2]; dsimp only; rw [h1e, h2e, hf0,
        hcs.1.1, hcs.1.2, k]
      field_simp; ring
    refine ⟨?_, fun m => ?_⟩
    · rw [supportPt_eq hh₀, show (F₀ : P → ℝ) (direction (isoPhi s 0)) = 1 / Real.sqrt (1 + s ^ 2) from h0e, h1e]
      ext c; fin_cases c
      · simp [direction, rot90_apply, isoX, hcs.1.1, hcs.1.2]
        field_simp; rw [hsq]; ring
      · simp [direction, rot90_apply, isoX, hcs.1.1, hcs.1.2]
        field_simp; exact hsq.symm
    · fin_cases m
      · rfl
      · simp [supportJet5OfGraph, iteratedDeriv_one]
      · change iteratedDeriv 2 ((F₀ : P → ℝ) ∘ direction) (isoPhi s 0) =
            supportJet5OfGraph (isoB (0, true)) (isoPhi s 0) (((F₀ : P → ℝ) ∘ direction) (isoPhi s 0))
              (deriv ((F₀ : P → ℝ) ∘ direction) (isoPhi s 0)) (isoD0 s (0, true)) 2
        rw [h2e, h0e, h1e]
        simp only [supportJet5OfGraph, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
        simp only [axisCos, isoB, isoD0, isoD2, isoDv, isoDvTrue, isoNc,
          ↓reduceIte, hcs.1.1]
        field_simp
        rw [show Real.sqrt (1 + s ^ 2) ^ 4 = (1 + s ^ 2) ^ 2 by
          calc _ = (Real.sqrt (1 + s ^ 2) ^ 2) ^ 2 := by ring
            _ = _ := by rw [hsq]]
        ring
      · change iteratedDeriv 3 ((F₀ : P → ℝ) ∘ direction) (isoPhi s 0) =
            supportJet5OfGraph (isoB (0, true)) (isoPhi s 0) (((F₀ : P → ℝ) ∘ direction) (isoPhi s 0))
              (deriv ((F₀ : P → ℝ) ∘ direction) (isoPhi s 0)) (isoD0 s (0, true)) 3
        rw [h3e, h0e, h1e]
        simp only [supportJet5OfGraph, Matrix.cons_val_three, Matrix.tail_cons, Matrix.head_cons]
        simp only [axisCos, axisSin, axisSign, isoB, isoD0, isoD2, isoD3_0, isoDv, isoDvTrue, isoNc,
          ↓reduceIte, hcs.1.1, hcs.1.2]
        field_simp
        have hsq4 : Real.sqrt (1 + s ^ 2) ^ 4 = (1 + s ^ 2) ^ 2 := by
          calc _ = (Real.sqrt (1 + s ^ 2) ^ 2) ^ 2 := by ring
            _ = _ := by rw [hsq]
        rw [hsq4, hsq]
        ring
  · have hq := quad_support_derivs hs.kp (isoPhi s 1)
    have hf0 : Real.sqrt (k s * Real.cos (isoPhi s 1) ^ 2 + Real.sin (isoPhi s 1) ^ 2) = 1 / Real.sqrt (1 + s ^ 2) := by
      rw [hcs.2.1.1, hcs.2.1.2, k]
      have h2 : (1 - s ^ 2) * (-(1 / Real.sqrt (1 + s ^ 2))) ^ 2 + (s / Real.sqrt (1 + s ^ 2)) ^ 2 =
          (1 / Real.sqrt (1 + s ^ 2)) ^ 2 := by
        field_simp; ring
      rw [h2, Real.sqrt_sq (by positivity)]
    have h0e : ((F₀ : P → ℝ) ∘ direction) (isoPhi s 1) = 1 / Real.sqrt (1 + s ^ 2) := by
      rw [hloc.2.1.eq_of_nhds]; exact hf0
    have h1e : deriv ((F₀ : P → ℝ) ∘ direction) (isoPhi s 1) = -(s ^ 3 / Real.sqrt (1 + s ^ 2)) := by
      rw [hloc.2.1.deriv_eq, hq.2.2.1]; dsimp only; rw [hf0, hcs.2.1.1, hcs.2.1.2, k]
      field_simp; ring
    have h2e : iteratedDeriv 2 ((F₀ : P → ℝ) ∘ direction) (isoPhi s 1) =
        (-s ^ 6 - s ^ 4 + s ^ 2) / Real.sqrt (1 + s ^ 2) := by
      rw [hloc.2.1.iteratedDeriv_eq 2, hq.2.2.2.1, ← hloc.2.1.deriv_eq]; dsimp only; rw [h1e, hf0, hcs.2.1.1, hcs.2.1.2, k]
      field_simp; ring
    have h3e : iteratedDeriv 3 ((F₀ : P → ℝ) ∘ direction) (isoPhi s 1) =
        -(s ^ 3 * (3 * s ^ 6 + 3 * s ^ 4 - 3 * s ^ 2 - 4) / Real.sqrt (1 + s ^ 2)) := by
      rw [hloc.2.1.iteratedDeriv_eq 3, hq.2.2.2.2, ← hloc.2.1.deriv_eq, ← hloc.2.1.iteratedDeriv_eq 2]; dsimp only; rw [h1e, h2e, hf0,
        hcs.2.1.1, hcs.2.1.2, k]
      field_simp; ring
    refine ⟨?_, fun m => ?_⟩
    · rw [supportPt_eq hh₀, show (F₀ : P → ℝ) (direction (isoPhi s 1)) = 1 / Real.sqrt (1 + s ^ 2) from h0e, h1e]
      ext c; fin_cases c
      · simp [direction, rot90_apply, isoX, hcs.2.1.1, hcs.2.1.2]
        field_simp; rw [hsq]; ring
      · simp [direction, rot90_apply, isoX, hcs.2.1.1, hcs.2.1.2]
        field_simp; exact hsq.symm
    · fin_cases m
      · rfl
      · simp [supportJet5OfGraph, iteratedDeriv_one]
      · change iteratedDeriv 2 ((F₀ : P → ℝ) ∘ direction) (isoPhi s 1) =
            supportJet5OfGraph (isoB (1, true)) (isoPhi s 1) (((F₀ : P → ℝ) ∘ direction) (isoPhi s 1))
              (deriv ((F₀ : P → ℝ) ∘ direction) (isoPhi s 1)) (isoD0 s (1, true)) 2
        rw [h2e, h0e, h1e]
        simp only [supportJet5OfGraph, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
        simp only [axisCos, isoB, isoD0, isoD2, isoDv, isoDvTrue, isoNc,
          ↓reduceIte, hcs.2.1.1]
        field_simp
        rw [show Real.sqrt (1 + s ^ 2) ^ 4 = (1 + s ^ 2) ^ 2 by
          calc _ = (Real.sqrt (1 + s ^ 2) ^ 2) ^ 2 := by ring
            _ = _ := by rw [hsq]]
        ring
      · change iteratedDeriv 3 ((F₀ : P → ℝ) ∘ direction) (isoPhi s 1) =
            supportJet5OfGraph (isoB (1, true)) (isoPhi s 1) (((F₀ : P → ℝ) ∘ direction) (isoPhi s 1))
              (deriv ((F₀ : P → ℝ) ∘ direction) (isoPhi s 1)) (isoD0 s (1, true)) 3
        rw [h3e, h0e, h1e]
        simp only [supportJet5OfGraph, Matrix.cons_val_three, Matrix.tail_cons, Matrix.head_cons]
        simp only [axisCos, axisSin, axisSign, isoB, isoD0, isoD2, isoD3_0, isoDv, isoDvTrue, isoNc,
          ↓reduceIte, hcs.2.1.1, hcs.2.1.2]
        field_simp
        have hsq4 : Real.sqrt (1 + s ^ 2) ^ 4 = (1 + s ^ 2) ^ 2 := by
          calc _ = (Real.sqrt (1 + s ^ 2) ^ 2) ^ 2 := by ring
            _ = _ := by rw [hsq]
        rw [hsq4, hsq]
        ring
  · have hq := quad_support_derivs hs.hp (isoPhi s 2)
    have hf0 : Real.sqrt (Hs s * Real.cos (isoPhi s 2) ^ 2 + Real.sin (isoPhi s 2) ^ 2) = 1 := by
      simp [hcs.2.2.1, hcs.2.2.2]
    have h0e : ((F₀ : P → ℝ) ∘ direction) (isoPhi s 2) = 1 := by
      rw [hloc.2.2.eq_of_nhds]; exact hf0
    have h1e : deriv ((F₀ : P → ℝ) ∘ direction) (isoPhi s 2) = 0 := by
      rw [hloc.2.2.deriv_eq, hq.2.2.1, hcs.2.2.1, hcs.2.2.2]; simp
    have h2e : iteratedDeriv 2 ((F₀ : P → ℝ) ∘ direction) (isoPhi s 2) = Hs s - 1 := by
      rw [hloc.2.2.iteratedDeriv_eq 2, hq.2.2.2.1, ← hloc.2.2.deriv_eq]; dsimp only; rw [h1e, hf0, hcs.2.2.1, hcs.2.2.2]; ring
    have h3e : iteratedDeriv 3 ((F₀ : P → ℝ) ∘ direction) (isoPhi s 2) = 0 := by
      rw [hloc.2.2.iteratedDeriv_eq 3, hq.2.2.2.2, ← hloc.2.2.deriv_eq, h1e, hcs.2.2.1, hcs.2.2.2]; simp
    refine ⟨?_, fun m => ?_⟩
    · rw [supportPt_eq hh₀, show (F₀ : P → ℝ) (direction (isoPhi s 2)) = 1 from h0e, h1e]
      ext c; fin_cases c <;> simp [direction, rot90_apply, isoX, hcs.2.2.1, hcs.2.2.2]
    · fin_cases m
      · rfl
      · simp [supportJet5OfGraph, iteratedDeriv_one]
      · change iteratedDeriv 2 ((F₀ : P → ℝ) ∘ direction) (isoPhi s 2) =
            supportJet5OfGraph (isoB (2, true)) (isoPhi s 2) (((F₀ : P → ℝ) ∘ direction) (isoPhi s 2))
              (deriv ((F₀ : P → ℝ) ∘ direction) (isoPhi s 2)) (isoD0 s (2, true)) 2
        rw [h2e, h0e, h1e]
        simp only [supportJet5OfGraph, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
        simp only [axisCos, isoB, isoD0, isoD2, isoDv, isoDvTrue, isoNc,
          Bool.false_eq_true, ↓reduceIte, hcs.2.2.2, Hs, k]
        field
      · change iteratedDeriv 3 ((F₀ : P → ℝ) ∘ direction) (isoPhi s 2) =
            supportJet5OfGraph (isoB (2, true)) (isoPhi s 2) (((F₀ : P → ℝ) ∘ direction) (isoPhi s 2))
              (deriv ((F₀ : P → ℝ) ∘ direction) (isoPhi s 2)) (isoD0 s (2, true)) 3
        rw [h3e, h0e, h1e]
        simp only [supportJet5OfGraph, Matrix.cons_val_three, Matrix.tail_cons, Matrix.head_cons]
        simp only [axisCos, axisSin, axisSign, isoB, isoD0, isoD2, isoD3_0, isoDv, isoDvTrue, isoNc,
          Bool.false_eq_true, ↓reduceIte, hcs.2.2.1, hcs.2.2.2]
        ring

/-! ### Part 3: Continuous 1-parameter `R3 = 0` resolution + `R4 = R5 = 0` + Global Realization -/

private lemma poly5_derivs (a : Fin 5 → ℝ) :
    let f : ℝ → ℝ := fun u => ∑ k : Fin 5, a k / ((k.val + 1).factorial : ℝ) * u ^ (k.val + 1)
    f 0 = 0 ∧ ContDiff ℝ ∞ f ∧ ∀ k : Fin 5, iteratedDeriv (k.val + 1) f 0 = a k := by
  intro f
  have hsm : ContDiff ℝ ∞ f :=
    ContDiff.sum fun k _ => contDiff_const.mul (contDiff_id.pow (k.val + 1))
  refine ⟨by simp [f], hsm, fun m => ?_⟩
  have hsum_d (n : ℕ) : iteratedDeriv n f 0 =
      ∑ k : Fin 5, iteratedDeriv n (fun u : ℝ => a k / ((k.val + 1).factorial : ℝ) * u ^ (k.val + 1)) 0 := by
    have hrec (S : Finset (Fin 5)) :
        iteratedDeriv n (fun u : ℝ => ∑ k ∈ S, a k / ((k.val + 1).factorial : ℝ) * u ^ (k.val + 1)) 0 =
        ∑ k ∈ S, iteratedDeriv n (fun u : ℝ => a k / ((k.val + 1).factorial : ℝ) * u ^ (k.val + 1)) 0 := by
      classical
      induction S using Finset.induction_on with
      | empty => simp
      | @insert x S hx ih =>
        have hfun : (fun u : ℝ => ∑ k ∈ insert x S, a k / ((k.val + 1).factorial : ℝ) * u ^ (k.val + 1)) =
            (fun u : ℝ => a x / ((x.val + 1).factorial : ℝ) * u ^ (x.val + 1)) +
            (fun u : ℝ => ∑ k ∈ S, a k / ((k.val + 1).factorial : ℝ) * u ^ (k.val + 1)) := by
          funext u; simp [Finset.sum_insert hx]
        rw [hfun, iteratedDeriv_add
          ((contDiff_const.mul (contDiff_id.pow _)).contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top))
          ((ContDiff.sum fun k _ => contDiff_const.mul (contDiff_id.pow _)).contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)),
          Finset.sum_insert hx, ih]
    exact hrec Finset.univ
  rw [hsum_d (m.val + 1)]
  rw [Finset.sum_eq_single m]
  · simp only [iteratedDeriv_const_mul_field, iteratedDeriv_fun_pow_zero, ↓reduceIte]
    exact div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m.val + 1)))
  · intro k _ hkm
    have hne : m.val + 1 ≠ k.val + 1 := fun h => hkm (Fin.ext (by omega))
    rw [iteratedDeriv_const_mul_field, iteratedDeriv_fun_pow_zero]
    simp only [hne, ↓reduceIte, Nat.cast_zero, mul_zero]
  · intro h; exact absurd (Finset.mem_univ m) h

set_option maxHeartbeats 800000 in
/-- **Proposition 1 in dimension `d = 2`**: `HolderClose 3 α ε F` + `OrderGE F Ω s 5 ∧ ¬ OrderLE F Ω s 3`. -/
theorem proposition_1_planar {α ε : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hε : 0 < ε) :
    ∃ F : Gauge 2, SmoothNorm F ∧ HolderClose 3 α ε F ∧
      ∃ Ω : Set P, Domain Ω ∧ Positive Ω ∧
        ∃ s ∈ triangles F Ω, OrderGE F Ω s 5 ∧ ¬ OrderLE F Ω s 3 := by
  -- Step 1: Start from `V3.Triangle.Isosceles.select 4 (ε / 128)` so `HolderClose 3 α (ε / 4) F₀`!
  obtain ⟨s, hs, F₀, hF₀, hF₀_cl, hF₀_fit⟩ := select 4 (by positivity : (0 : ℝ) < ε / 128)
  have hh₀ : StrongGauge (F₀ : P → ℝ) :=
    ⟨fun a ha x => by simpa [Real.norm_of_nonneg ha] using map_smul_eq_mul F₀ a x,
     fun x hx => (hF₀.2.2 x hx).1, fun x hx => hF₀.pos hx, fun x hx => (hF₀.2.2 x hx).2⟩
  have hF₀_holder : HolderClose 3 α (ε / 4) F₀ :=
    holderClose_of_close_succ hF₀ hα0 hα1 (by positivity) hF₀_cl (by norm_num; linarith)
  have hF₀_jets := iso_F0_jets hs hF₀_fit hh₀
  -- Step 2: Set up `S3 = {(0,F), (1,F), (2,F), (0,T)}` and the continuous 1-parameter `R3 = 0` family `d3_t`!
  let S3 : Finset Idx := {(0, false), (1, false), (2, false), (0, true)}
  have hS3_card : S3.card = 4 := by decide
  obtain ⟨r3, hr3⟩ := vandermonde_exists_minor (n := 3) (S := S3) (by rw [hS3_card])
    (fun i _ => iso_linForm_ne_zero hs le_rfl i)
    (fun i hi j hj hij => iso_lineDet_ne hs le_rfl hs.1 hij (by
      rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp [S3] at hi hj))
  have hdet3_0 : (vanderMat 3 S3 r3 (isoDv s 0) (isoEv s)).det ≠ 0 := hr3
  let dBase2 (t : ℝ) : Jet5 := fun i k =>
    match k with
    | 0 => isoD1 s i
    | 1 => isoD2 s t i
    | _ => 0
  let rem3 (t : ℝ) (v : P) : ℝ := R3 (isoX s) isoB (dBase2 t) (linFormVec (isoDv s t) (isoEv s) v)
  let d3_t (t : ℝ) : Idx → ℝ :=
    solveJetSlice 3 S3 r3 (isoX s) isoB (isoDv s t) (isoEv s) (fun i => isoD0 s i 2) (rem3 t)
  have hd3_at0 : d3_t 0 = fun i => isoD0 s i 2 := by
    apply solveJetSlice_eq hdet3_0 (fun i => by rw [iso_nc_eq]; exact iso_nc_ne hs i) (fun _ _ => rfl)
    intro a
    let v : P := !₂[1, ((r3 a).val : ℝ)]
    have hsplit := R3_split (isoX s) isoB (isoD0 s) (linFormVec (isoDv s 0) (isoEv s) v)
    have hzero : zeroJet 2 (isoD0 s) = dBase2 0 := by
      funext i k; fin_cases k <;> simp [zeroJet, isoD0, dBase2]
    rw [hzero] at hsplit
    have hR0 := iso_R3_zero hs v
    rw [hsplit] at hR0
    exact hR0
  -- Continuity of `t ↦ isoDv s t i`, `t ↦ isoD2 s t i`, `t ↦ d3_t t i`, and `t ↦ det(vanderMat 3 ...)` at `t = 0`!
  have hd := small_denoms hs
  have hdv_sm (i : Idx) : ContDiffAt ℝ ∞ (fun t => isoDv s t i) 0 := by
    have hdvT (j : Fin 3) : ContDiffAt ℝ ∞ (fun t => isoDvTrue s t j) 0 := by
      rcases fin3_cases' j with rfl | rfl | rfl
      · exact (contDiffAt_const.add contDiffAt_id).div_const _
      · exact contDiffAt_const
      · exact contDiffAt_const
    have hdvT_ne (j : Fin 3) : isoDvTrue s 0 j ≠ 0 := (iso_dv_neg hs le_rfl hs.1 (j, true)).ne
    have hM_sm (j : Fin 3) : ContDiffAt ℝ ∞ (fun t => isoMoff s t j) 0 :=
      contDiffAt_const.div (hdvT j) (hdvT_ne j)
    have hM_ne (j : Fin 3) : isoMoff s 0 j ≠ 0 := by
      have hev_ne (k : Idx) : isoEv s k ≠ 0 := by
        rcases k with ⟨m, sg⟩; cases sg <;> rcases fin3_cases' m with rfl | rfl | rfl <;>
          simp [isoEv, hd.2.1]
      exact div_ne_zero (neg_ne_zero.mpr (mul_ne_zero (hev_ne _) (hev_ne _))) (hdvT_ne j)
    rcases i with ⟨j, sg⟩
    cases sg
    · exact (((hM_sm j).mul (hM_sm (j - 1))).div (hM_sm (j + 1)) (hM_ne (j + 1))).add
        (contDiffAt_const.div (hdvT j) (hdvT_ne j)) |>.add
        (contDiffAt_const.div (hdvT (j - 1)) (hdvT_ne (j - 1)))
    · exact hdvT j
  have hd2_sm (i : Idx) : ContDiffAt ℝ ∞ (fun t => isoD2 s t i) 0 := (hdv_sm i).div_const _
  have hlf_sm (i : Idx) :
      ContDiffAt ℝ ∞ (fun t => (linForm (isoDv s t) (isoEv s) i).1) 0 ∧
      ContDiffAt ℝ ∞ (fun t => (linForm (isoDv s t) (isoEv s) i).2) 0 := by
    have hlf := linForm_contDiffAt (E := ℝ) (dv := fun t => isoDv s t) (ev := fun _ => isoEv s) (x := 0)
      hdv_sm (fun _ => contDiffAt_const) (fun j => (iso_dv_neg hs le_rfl hs.1 (j, true)).ne)
      (fun j => by
        have hM_eq : Moff (isoDv s 0) (isoEv s) j = isoMoff s 0 j := by simp [Moff, isoMoff, isoDv]
        rw [hM_eq]
        have hev_ne (k : Idx) : isoEv s k ≠ 0 := by
          rcases k with ⟨m, sg⟩; cases sg <;> rcases fin3_cases' m with rfl | rfl | rfl <;> simp [isoEv, hd.2.1]
        exact div_ne_zero (neg_ne_zero.mpr (mul_ne_zero (hev_ne _) (hev_ne _))) (iso_dv_neg hs le_rfl hs.1 (j, true)).ne)
      i
    exact hlf
  have hA3_sm (a b' : S3) : ContDiffAt ℝ ∞ (fun t => vanderMat 3 S3 r3 (isoDv s t) (isoEv s) a b') 0 :=
    ((hlf_sm b'.1).1.add (contDiffAt_const.mul (hlf_sm b'.1).2)).pow 3
  have hdet3_sm : ContDiffAt ℝ ∞ (fun t => (vanderMat 3 S3 r3 (isoDv s t) (isoEv s)).det) 0 :=
    matrix_det_contDiffAt hA3_sm
  have hrem3_sm (v : P) : ContDiffAt ℝ ∞ (fun t => rem3 t v) 0 := by
    have hx1_sm (i : Idx) : ContDiffAt ℝ ∞ (fun t => linFormVec (isoDv s t) (isoEv s) v i) 0 :=
      ((hlf_sm i).1.mul contDiffAt_const).add ((hlf_sm i).2.mul contDiffAt_const)
    dsimp only [rem3, R3]
    refine (ContDiffAt.sum fun i _ => by
      simp only [dBase2, mul_zero, zero_mul]; exact contDiffAt_const).add
      (contDiffAt_const.mul (ContDiffAt.sum fun i _ => ?_))
    have hγ1_sm (k : Idx) : ContDiffAt ℝ ∞ (fun t => γ1 isoB (dBase2 t) (linFormVec (isoDv s t) (isoEv s) v) k) 0 := by
      have hγ : (fun t => γ1 isoB (dBase2 t) (linFormVec (isoDv s t) (isoEv s) v) k) =
          fun t => linFormVec (isoDv s t) (isoEv s) v k • Tvec isoB (isoD0 s) k := by
        funext t; simp [γ1, Tvec, velocity, dBase2, isoD0]
      rw [hγ]
      exact (hx1_sm k).smul contDiffAt_const
    exact ((contDiffAt_const.mul ((hd2_sm i).mul ((hx1_sm i).pow 2))).mul
      (contDiffAt_const.inner ℝ ((hγ1_sm (forward i)).sub (hγ1_sm (back i)))))
  have hd3_sm (i : Idx) : ContDiffAt ℝ ∞ (fun t => d3_t t i) 0 := by
    by_cases hi : i ∈ S3
    · have hrhs_sm (a : S3) : ContDiffAt ℝ ∞ (fun t =>
          -(rem3 t (!₂[1, ((r3 a).val : ℝ)]) + ∑ k ∈ (Finset.univ : Finset Idx) \ S3,
            normalCoeff (isoX s) isoB k * isoD0 s k 2 * (linFormVec (isoDv s t) (isoEv s) (!₂[1, ((r3 a).val : ℝ)]) k) ^ 3)) 0 :=
        ((hrem3_sm _).add (ContDiffAt.sum fun k _ =>
          contDiffAt_const.mul ((((hlf_sm k).1.mul contDiffAt_const).add ((hlf_sm k).2.mul contDiffAt_const)).pow 3))).neg
      have hsol := matrix_inv_mulVec_contDiffAt hA3_sm hrhs_sm hdet3_0 ⟨i, hi⟩
      have heq : (fun t => d3_t t i) = fun t => ((vanderMat 3 S3 r3 (isoDv s t) (isoEv s))⁻¹.mulVec
          (fun a =>
            -(rem3 t (!₂[1, ((r3 a).val : ℝ)]) + ∑ k ∈ (Finset.univ : Finset Idx) \ S3,
              normalCoeff (isoX s) isoB k * isoD0 s k 2 * (linFormVec (isoDv s t) (isoEv s) (!₂[1, ((r3 a).val : ℝ)]) k) ^ 3))) ⟨i, hi⟩ /
          normalCoeff (isoX s) isoB i := by
        funext t; simp [d3_t, solveJetSlice, hi]
      rw [heq]; exact hsol.div_const _
    · have heq : (fun t => d3_t t i) = fun _ => isoD0 s i 2 := by funext t; simp [d3_t, solveJetSlice, hi]
      rw [heq]; exact contDiffAt_const
  -- Step 3: Low-order perturbation `g_lo` on the single cap `φ 0` at fixed radius `δ_lo = s / 4`!
  let δ_lo : ℝ := s / 4
  have hδlo0 : 0 < δ_lo := by dsimp only [δ_lo]; linarith [hs.1]
  let h₀_0 : ℝ := ((F₀ : P → ℝ) ∘ direction) (isoPhi s 0)
  let h₁_0 : ℝ := deriv ((F₀ : P → ℝ) ∘ direction) (isoPhi s 0)
  let h₂_0 : ℝ := iteratedDeriv 2 ((F₀ : P → ℝ) ∘ direction) (isoPhi s 0)
  let h₃_0 : ℝ := iteratedDeriv 3 ((F₀ : P → ℝ) ∘ direction) (isoPhi s 0)
  let d0t_vec (t : ℝ) : Fin 5 → ℝ := ![isoD1 s (0, true), isoD2 s t (0, true), d3_t t (0, true), 0, 0]
  let c2 (t : ℝ) : ℝ := supportJet5OfGraph (isoB (0, true)) (isoPhi s 0) h₀_0 h₁_0 (d0t_vec t) 2 - h₂_0
  let c3 (t : ℝ) : ℝ := supportJet5OfGraph (isoB (0, true)) (isoPhi s 0) h₀_0 h₁_0 (d0t_vec t) 3 - h₃_0
  have hc2_0 : c2 0 = 0 := by
    dsimp only [c2, h₂_0]
    have hmatch : h₂_0 = supportJet5OfGraph (isoB (0, true)) (isoPhi s 0) h₀_0 h₁_0 (isoD0 s (0, true)) 2 :=
      (hF₀_jets 0).2 ⟨2, by decide⟩
    have hsub : supportJet5OfGraph (isoB (0, true)) (isoPhi s 0) h₀_0 h₁_0 (d0t_vec 0) 2 =
        supportJet5OfGraph (isoB (0, true)) (isoPhi s 0) h₀_0 h₁_0 (isoD0 s (0, true)) 2 := by
      simp [supportJet5OfGraph, d0t_vec, isoD0]
    rw [hsub, ← hmatch]; ring
  have hc3_0 : c3 0 = 0 := by
    dsimp only [c3, h₃_0]
    have hmatch : h₃_0 = supportJet5OfGraph (isoB (0, true)) (isoPhi s 0) h₀_0 h₁_0 (isoD0 s (0, true)) 3 :=
      (hF₀_jets 0).2 ⟨3, by decide⟩
    have hsub : supportJet5OfGraph (isoB (0, true)) (isoPhi s 0) h₀_0 h₁_0 (d0t_vec 0) 3 =
        supportJet5OfGraph (isoB (0, true)) (isoPhi s 0) h₀_0 h₁_0 (isoD0 s (0, true)) 3 := by
      have hd30 : d3_t 0 (0, true) = isoD0 s (0, true) 2 := congrFun hd3_at0 (0, true)
      simp [supportJet5OfGraph, d0t_vec, isoD0, hd30]
    rw [hsub, ← hmatch]; ring
  have hc2_cont : ContinuousAt c2 0 := by
    have hcs := isoPhi_cos_sin (s := s)
    have hac : axisCos (isoB (0, true)) (isoPhi s 0) ≠ 0 := by
      simp only [axisCos, isoB, ↓reduceIte, hcs.1.1]; positivity
    have hd1_0 : isoD2 s 0 (0, true) ≠ 0 := div_ne_zero (iso_dv_neg hs le_rfl hs.1 (0, true)).ne (iso_nc_ne hs (0, true))
    dsimp only [c2, supportJet5OfGraph, d0t_vec]
    simp only [Matrix.cons_val_two, Matrix.cons_val_one, Matrix.cons_val_zero]
    exact (((contDiffAt_const.div (contDiffAt_const.mul (hd2_sm (0, true)))
      (mul_ne_zero (pow_ne_zero 3 hac) hd1_0)).sub contDiffAt_const).sub contDiffAt_const).continuousAt
  have hc3_cont : ContinuousAt c3 0 := by
    have hcs := isoPhi_cos_sin (s := s)
    have hac : axisCos (isoB (0, true)) (isoPhi s 0) ≠ 0 := by
      simp only [axisCos, isoB, ↓reduceIte, hcs.1.1]; positivity
    have hd1_0 : isoD2 s 0 (0, true) ≠ 0 := div_ne_zero (iso_dv_neg hs le_rfl hs.1 (0, true)).ne (iso_nc_ne hs (0, true))
    have hr0_sm : ContDiffAt ℝ ∞ (fun t => -1 / (axisCos (isoB (0, true)) (isoPhi s 0) ^ 3 * isoD2 s t (0, true))) 0 :=
      contDiffAt_const.div (contDiffAt_const.mul (hd2_sm (0, true))) (mul_ne_zero (pow_ne_zero 3 hac) hd1_0)
    have hr0_ne : -1 / (axisCos (isoB (0, true)) (isoPhi s 0) ^ 3 * isoD2 s 0 (0, true)) ≠ 0 :=
      div_ne_zero (by norm_num) (mul_ne_zero (pow_ne_zero 3 hac) hd1_0)
    dsimp only [c3, supportJet5OfGraph, d0t_vec]
    simp only [Matrix.cons_val_three, Matrix.cons_val_two, Matrix.cons_val_one, Matrix.cons_val_zero]
    exact (((((hd3_sm (0, true)).sub (contDiffAt_const.div (contDiffAt_const.mul (hr0_sm.pow 2))
      (mul_ne_zero (pow_ne_zero 5 hac) (pow_ne_zero 2 hr0_ne)))).mul
      (contDiffAt_const.mul (hr0_sm.pow 3))).sub contDiffAt_const).sub contDiffAt_const).continuousAt
  -- Bound `C^4` derivatives of the two fixed-radius low-order bumps `b2`, `b3` on `S^1`!
  let b2 : P → ℝ := capBumpEven (direction (isoPhi s 0)) (angMono (isoPhi s 0) 2) 2 δ_lo
  let b3 : P → ℝ := capBumpEven (direction (isoPhi s 0)) (angMono (isoPhi s 0) 3) 3 δ_lo
  have hb2_sm : ∀ x : P, x ≠ 0 → ContDiffAt ℝ ∞ b2 x := fun x hx =>
    capBumpEven_smooth (direction_norm _) (angMono_smooth _ 2) 2 hδlo0.ne' hx
  have hb3_sm : ∀ x : P, x ≠ 0 → ContDiffAt ℝ ∞ b3 x := fun x hx =>
    capBumpEven_smooth (direction_norm _) (angMono_smooth _ 3) 3 hδlo0.ne' hx
  have hb2_hom : Homogeneous b2 := capBumpEven_hom _ _ 2 δ_lo
  have hb3_hom : Homogeneous b3 := capBumpEven_hom _ _ 3 δ_lo
  have hb_bd (m : ℕ) (k : Fin 5) : ∃ C > 0, ∀ x ∈ Metric.sphere (0 : P) 1,
      ‖iteratedFDeriv ℝ k.val (capBumpEven (direction (isoPhi s 0)) (angMono (isoPhi s 0) m) m δ_lo) x‖ ≤ C := by
    have hcont : ContinuousOn (fun x => iteratedFDeriv ℝ k.val
        (capBumpEven (direction (isoPhi s 0)) (angMono (isoPhi s 0) m) m δ_lo) x) (Metric.sphere (0 : P) 1) := by
      intro x hx
      have hxne : x ≠ 0 := by intro h0; simp [h0] at hx
      exact ((capBumpEven_smooth (direction_norm _) (angMono_smooth _ m) m hδlo0.ne' hxne).continuousAt_iteratedFDeriv
        (by simp : (k.val : ℕ∞ω) ≤ ∞)).continuousWithinAt
    obtain ⟨C, hC⟩ := (isCompact_sphere (0 : P) 1).exists_bound_of_continuousOn hcont
    exact ⟨max C 1, by positivity, fun x hx => (hC x hx).trans (le_max_left _ _)⟩
  choose Cb2 hCb2_pos hCb2 using hb_bd 2
  choose Cb3 hCb3_pos hCb3 using hb_bd 3
  let Mlo : ℝ := max (Finset.univ.sup' Finset.univ_nonempty Cb2) (Finset.univ.sup' Finset.univ_nonempty Cb3)
  have hMlo_pos : 0 < Mlo := (hCb2_pos 0).trans_le ((Finset.le_sup' Cb2 (Finset.mem_univ 0)).trans (le_max_left _ _))
  obtain ⟨η_sg0, hη_sg0, hsg0⟩ := strongGauge_add_of_c2_small hh₀
  let η_lo : ℝ := min (η_sg0 / (4 * Mlo)) (ε / (256 * Mlo))
  have hη_lo : 0 < η_lo := lt_min (by positivity) (by positivity)
  have hev_t : ∀ᶠ t in 𝓝 (0 : ℝ),
      (vanderMat 3 S3 r3 (isoDv s t) (isoEv s)).det ≠ 0 ∧ |c2 t| < η_lo ∧ |c3 t| < η_lo := by
    have h1 : ∀ᶠ t in 𝓝 (0 : ℝ), (vanderMat 3 S3 r3 (isoDv s t) (isoEv s)).det ≠ 0 :=
      hdet3_sm.continuousAt.eventually_ne hdet3_0
    have h2 : ∀ᶠ t in 𝓝 (0 : ℝ), |c2 t| < η_lo := by
      have := hc2_cont.abs.eventually (gt_mem_nhds (by rwa [hc2_0, abs_zero] : |c2 0| < η_lo))
      exact this
    have h3 : ∀ᶠ t in 𝓝 (0 : ℝ), |c3 t| < η_lo := by
      have := hc3_cont.abs.eventually (gt_mem_nhds (by rwa [hc3_0, abs_zero] : |c3 0| < η_lo))
      exact this
    exact h1.and (h2.and h3)
  obtain ⟨ρ_t, hρ_t, hball_t⟩ := Metric.eventually_nhds_iff.mp hev_t
  let t : ℝ := min (ρ_t / 2) (s / 2)
  have ht0 : 0 < t := lt_min (by positivity) (by linarith [hs.1])
  have hts : t < s := (min_le_right _ _).trans_lt (by linarith [hs.1])
  have ht_prop : (vanderMat 3 S3 r3 (isoDv s t) (isoEv s)).det ≠ 0 ∧ |c2 t| < η_lo ∧ |c3 t| < η_lo :=
    hball_t (by rw [Real.dist_eq, sub_zero, abs_of_pos ht0]; exact (min_le_left _ _).trans_lt (half_lt_self hρ_t))
  -- Build intermediate norm `F₁ = F₀ + g_lo`!
  let g_lo : P → ℝ := fun x => c2 t * b2 x + c3 t * b3 x
  have hglo_hom : Homogeneous g_lo := fun r x => by
    dsimp only [g_lo]; rw [hb2_hom r x, hb3_hom r x]; ring
  have hglo_sm (x : P) (hx : x ≠ 0) : ContDiffAt ℝ ∞ g_lo x :=
    (contDiffAt_const.mul (hb2_sm x hx)).add (contDiffAt_const.mul (hb3_sm x hx))
  have hglo_bd (x : P) (hx : x ∈ Metric.sphere (0 : P) 1) (k : ℕ) (hk : k ≤ 4) :
      ‖iteratedFDeriv ℝ k g_lo x‖ ≤ 2 * η_lo * Mlo := by
    have hx_ne : x ≠ 0 := by intro h0; simp [h0] at hx
    have hadd : iteratedFDeriv ℝ k g_lo x =
        c2 t • iteratedFDeriv ℝ k b2 x + c3 t • iteratedFDeriv ℝ k b3 x := by
      have hsm2 : ContDiffAt ℝ k (c2 t • b2) x :=
        ((contDiffAt_const (c := c2 t)).smul (hb2_sm x hx_ne)).of_le (WithTop.coe_le_coe.mpr le_top)
      have hsm3 : ContDiffAt ℝ k (c3 t • b3) x :=
        ((contDiffAt_const (c := c3 t)).smul (hb3_sm x hx_ne)).of_le (WithTop.coe_le_coe.mpr le_top)
      have hfun : g_lo = (c2 t • b2) + (c3 t • b3) := by funext z; rfl
      rw [hfun, iteratedFDeriv_add_apply hsm2 hsm3,
        iteratedFDeriv_const_smul_apply ((hb2_sm x hx_ne).of_le (WithTop.coe_le_coe.mpr le_top)),
        iteratedFDeriv_const_smul_apply ((hb3_sm x hx_ne).of_le (WithTop.coe_le_coe.mpr le_top))]
    rw [hadd]
    have h1 : ‖iteratedFDeriv ℝ k b2 x‖ ≤ Mlo :=
      (hCb2 ⟨k, by omega⟩ x hx).trans ((Finset.le_sup' Cb2 (Finset.mem_univ ⟨k, by omega⟩)).trans (le_max_left _ _))
    have h2 : ‖iteratedFDeriv ℝ k b3 x‖ ≤ Mlo :=
      (hCb3 ⟨k, by omega⟩ x hx).trans ((Finset.le_sup' Cb3 (Finset.mem_univ ⟨k, by omega⟩)).trans (le_max_right _ _))
    calc ‖c2 t • iteratedFDeriv ℝ k b2 x + c3 t • iteratedFDeriv ℝ k b3 x‖
        ≤ ‖c2 t • iteratedFDeriv ℝ k b2 x‖ + ‖c3 t • iteratedFDeriv ℝ k b3 x‖ := norm_add_le _ _
      _ = |c2 t| * ‖iteratedFDeriv ℝ k b2 x‖ + |c3 t| * ‖iteratedFDeriv ℝ k b3 x‖ := by
          simp only [norm_smul, Real.norm_eq_abs]
      _ ≤ η_lo * Mlo + η_lo * Mlo := add_le_add
          (mul_le_mul ht_prop.2.1.le h1 (norm_nonneg _) hη_lo.le)
          (mul_le_mul ht_prop.2.2.le h2 (norm_nonneg _) hη_lo.le)
      _ = 2 * η_lo * Mlo := by ring
  have h2η_sg0 : 2 * η_lo * Mlo < η_sg0 := by
    have h1 : η_lo ≤ η_sg0 / (4 * Mlo) := min_le_left _ _
    have h2 : η_lo * (4 * Mlo) ≤ η_sg0 := (le_div_iff₀ (by positivity)).mp h1
    linarith
  have hh₁ : StrongGauge (fun x => F₀ x + g_lo x) :=
    hsg0 g_lo hglo_hom.posHom hglo_sm (fun x hx j hj => (hglo_bd x hx j (by omega)).trans_lt h2η_sg0)
  have hh₁_hom : Homogeneous (fun x => F₀ x + g_lo x) := fun r x => by
    simp only [map_smul_eq_mul, hglo_hom r x]; ring
  obtain ⟨F₁, hF₁, hF₁_eq⟩ := hh₁.norm hh₁_hom
  have hF₁_holder : HolderClose 3 α (ε / 2) F₁ := by
    have hlo_c4 : ∀ x ∈ Metric.sphere (0 : P) 1, ∀ j ≤ 4, ‖iteratedFDeriv ℝ j g_lo x‖ ≤ ε / 128 := by
      intro x hx j hj
      have h1 : η_lo ≤ ε / (256 * Mlo) := min_le_right _ _
      have h2 : η_lo * (256 * Mlo) ≤ ε := (le_div_iff₀ (by positivity)).mp h1
      exact (hglo_bd x hx j hj).trans (by linarith)
    have hadd_hold := holderClose_add_of_bounds (F₁ := F₀) (F := F₁) (g := g_lo)
      hF₀ (fun z => congrFun hF₁_eq z) hglo_hom.posHom hglo_sm (m := 3) (ε₁ := ε / 4) (ε₂ := ε / 4)
      (δ := 1) (M₀ := ε / 128) (M₁ := ε / 128)
      hα0 hα1 one_pos le_rfl (by positivity) (by positivity) hF₀_holder
      (fun u hu j hj => hlo_c4 u hu j (by omega)) (fun u hu => hlo_c4 u hu 4 le_rfl)
      (by linarith) (by simp only [Real.one_rpow, mul_one]; exact max_lt (by linarith) (by linarith))
    have hhalf : ε / 4 + ε / 4 = ε / 2 := by ring
    rwa [hhalf] at hadd_hold
  -- Verify `F₁`'s 0..3 angular support jets at `isoPhi s 0, 1, 2` match `dBase2 t` + `d3_t t`!
  have hF₁_jets3 : ∀ j : Fin 3,
      ((F₁ : P → ℝ) ∘ direction) (isoPhi s j) = ((F₀ : P → ℝ) ∘ direction) (isoPhi s j) ∧
      deriv ((F₁ : P → ℝ) ∘ direction) (isoPhi s j) = deriv ((F₀ : P → ℝ) ∘ direction) (isoPhi s j) ∧
      ∀ k : Fin 4,
        iteratedDeriv k.val ((F₁ : P → ℝ) ∘ direction) (isoPhi s j) =
          supportJet5OfGraph (isoB (j, true)) (isoPhi s j)
            (((F₀ : P → ℝ) ∘ direction) (isoPhi s j)) (deriv ((F₀ : P → ℝ) ∘ direction) (isoPhi s j))
            ![isoD1 s (j, true), isoD2 s t (j, true), d3_t t (j, true), 0, 0] ⟨k.val, by omega⟩ := by
    intro j
    have hglo_d (k : ℕ) (hk : k ≤ 3) :
        iteratedDeriv k (g_lo ∘ direction) (isoPhi s j) =
          if j = 0 then (if k = 2 then c2 t else if k = 3 then c3 t else 0) else 0 := by
      have hfun : g_lo ∘ direction = (fun u => c2 t * (b2 ∘ direction) u) + (fun u => c3 t * (b3 ∘ direction) u) := rfl
      have hsm2 : ContDiffAt ℝ ∞ (b2 ∘ direction) (isoPhi s j) :=
        (hb2_sm _ (direction_ne _)).comp _ direction_smooth.contDiffAt
      have hsm3 : ContDiffAt ℝ ∞ (b3 ∘ direction) (isoPhi s j) :=
        (hb3_sm _ (direction_ne _)).comp _ direction_smooth.contDiffAt
      rw [hfun, iteratedDeriv_add ((contDiffAt_const.mul hsm2).of_le (WithTop.coe_le_coe.mpr le_top))
        ((contDiffAt_const.mul hsm3).of_le (WithTop.coe_le_coe.mpr le_top)),
        iteratedDeriv_const_mul_field, iteratedDeriv_const_mul_field]
      rcases fin3_cases' j with rfl | rfl | rfl
      · simp only [↓reduceIte]
        rw [capBumpEven_ang_deriv_self (isoPhi s 0) 2 hδlo0 k, capBumpEven_ang_deriv_self (isoPhi s 0) 3 hδlo0 k]
        interval_cases k
        · rw [tanBumpVal_iteratedDeriv_le 2 (by decide) 0 (by decide), tanBumpVal_iteratedDeriv_le 3 (by decide) 0 (by decide)]; simp
        · rw [tanBumpVal_iteratedDeriv_le 2 (by decide) 1 (by decide), tanBumpVal_iteratedDeriv_le 3 (by decide) 1 (by decide)]; simp
        · rw [tanBumpVal_iteratedDeriv_le 2 (by decide) 2 (by decide), tanBumpVal_iteratedDeriv_le 3 (by decide) 2 (by decide)]; simp
        · rw [tanBumpVal_iteratedDeriv_succ (m := 2) (by decide), tanBumpVal_iteratedDeriv_le 3 (by decide) 3 (by decide)]; simp
      · have hsep : 2 * δ_lo < ‖direction (isoPhi s 1) - ⟪direction (isoPhi s 0), direction (isoPhi s 1)⟫ • direction (isoPhi s 0)‖ :=
          (by dsimp only [δ_lo]; linarith [hs.1] : 2 * δ_lo < s).trans (isoPhi_sep hs (by decide))
        rw [(capBumpEven_ang_zero_near 2 hδlo0 hsep).iteratedDeriv_eq k,
          (capBumpEven_ang_zero_near 3 hδlo0 hsep).iteratedDeriv_eq k]; simp
      · have hsep : 2 * δ_lo < ‖direction (isoPhi s 2) - ⟪direction (isoPhi s 0), direction (isoPhi s 2)⟫ • direction (isoPhi s 0)‖ :=
          (by dsimp only [δ_lo]; linarith [hs.1] : 2 * δ_lo < s).trans (isoPhi_sep hs (by decide))
        rw [(capBumpEven_ang_zero_near 2 hδlo0 hsep).iteratedDeriv_eq k,
          (capBumpEven_ang_zero_near 3 hδlo0 hsep).iteratedDeriv_eq k]; simp
    have hF1_sum (k : ℕ) (hk : k ≤ 3) :
        iteratedDeriv k ((F₁ : P → ℝ) ∘ direction) (isoPhi s j) =
          iteratedDeriv k ((F₀ : P → ℝ) ∘ direction) (isoPhi s j) + iteratedDeriv k (g_lo ∘ direction) (isoPhi s j) := by
      have hfun : (F₁ : P → ℝ) ∘ direction = ((F₀ : P → ℝ) ∘ direction) + (g_lo ∘ direction) := by
        funext u; simp [hF₁_eq]
      rw [hfun]
      exact iteratedDeriv_add
        (((hh₀.smooth _ (direction_ne _)).comp _ direction_smooth.contDiffAt).of_le (WithTop.coe_le_coe.mpr le_top))
        (((hglo_sm _ (direction_ne _)).comp _ direction_smooth.contDiffAt).of_le (WithTop.coe_le_coe.mpr le_top))
    refine ⟨by simpa [iteratedDeriv_zero, hglo_d 0 (by decide)] using hF1_sum 0 (by decide),
      by simpa [iteratedDeriv_one, hglo_d 1 (by decide)] using hF1_sum 1 (by decide), fun m => ?_⟩
    rw [hF1_sum m.val (by omega), hglo_d m.val (by omega)]
    rcases fin3_cases' j with rfl | rfl | rfl
    · fin_cases m
      · simp [iteratedDeriv_zero, supportJet5OfGraph]
      · simp [iteratedDeriv_one, supportJet5OfGraph]
      · change iteratedDeriv 2 ((F₀ : P → ℝ) ∘ direction) (isoPhi s 0) + (if (0 : Fin 3) = 0 then if (2 : ℕ) = 2 then c2 t else if 2 = 3 then c3 t else 0 else 0) =
            supportJet5OfGraph (isoB (0, true)) (isoPhi s 0) h₀_0 h₁_0 (d0t_vec t) 2
        simp only [↓reduceIte, c2, h₂_0]; ring
      · change iteratedDeriv 3 ((F₀ : P → ℝ) ∘ direction) (isoPhi s 0) + (if (0 : Fin 3) = 0 then if (3 : ℕ) = 2 then c2 t else if 3 = 3 then c3 t else 0 else 0) =
            supportJet5OfGraph (isoB (0, true)) (isoPhi s 0) h₀_0 h₁_0 (d0t_vec t) 3
        simp only [show (3 : ℕ) ≠ 2 by decide, ↓reduceIte, c3, h₃_0]; ring
    · simp only [show (1 : Fin 3) ≠ 0 by decide, ↓reduceIte, add_zero]
      rw [(hF₀_jets 1).2 m]
      have hd2_1 : isoD2 s t (1, true) = isoD0 s (1, true) 1 := rfl
      have hd3_1 : d3_t t (1, true) = isoD0 s (1, true) 2 := by simp [d3_t, solveJetSlice, S3]
      fin_cases m <;> simp [supportJet5OfGraph, hd2_1, hd3_1, isoD0]
    · simp only [show (2 : Fin 3) ≠ 0 by decide, ↓reduceIte, add_zero]
      rw [(hF₀_jets 2).2 m]
      have hd2_2 : isoD2 s t (2, true) = isoD0 s (2, true) 1 := rfl
      have hd3_2 : d3_t t (2, true) = isoD0 s (2, true) 2 := by simp [d3_t, solveJetSlice, S3]
      fin_cases m <;> simp [supportJet5OfGraph, hd2_2, hd3_2, isoD0]
  -- Step 4: Fix `t > 0`! All 6 lines are pairwise distinct -> solve `R4 = 0` and `R5 = 0`!
  let dWith3 : Jet5 := fun i k =>
    match k with
    | 0 => isoD1 s i
    | 1 => isoD2 s t i
    | 2 => d3_t t i
    | _ => 0
  have hR3_all (v : P) : R3 (isoX s) isoB dWith3 (linFormVec (isoDv s t) (isoEv s) v) = 0 := by
    have hsplit := R3_split (isoX s) isoB dWith3 (linFormVec (isoDv s t) (isoEv s) v)
    have hzero : zeroJet 2 dWith3 = dBase2 t := by funext i k; fin_cases k <;> simp [zeroJet, dWith3, dBase2]
    rw [hsplit, hzero]
    exact solveJetSlice_vanish_all hS3_card ht_prop.1 (fun i => by rw [iso_nc_eq]; exact iso_nc_ne hs i)
      (R3_homog (isoX s) isoB (dBase2 t) (isoDv s t) (isoEv s)) v
  let S4 : Finset Idx := Finset.univ.erase (2, true)
  have hS4_card : S4.card = 5 := by decide
  obtain ⟨r4, hr4⟩ := vandermonde_exists_minor (n := 4) (S := S4) (by rw [hS4_card])
    (fun i _ => iso_linForm_ne_zero hs ht0.le i)
    (fun i _ j _ hij => iso_lineDet_ne hs ht0.le hts hij (fun _ => ht0))
  let rem4 (v : P) : ℝ :=
    let x1 := linFormVec (isoDv s t) (isoEv s) v
    let x2 := solveBlock4 (isoDv s t) (isoEv s) (-rhs2 (isoX s) isoB dWith3 x1)
    R4 (isoX s) isoB dWith3 x1 x2
  let d4_sol : Idx → ℝ := solveJetSlice 4 S4 r4 (isoX s) isoB (isoDv s t) (isoEv s) (fun _ => 0) rem4
  let dWith4 : Jet5 := fun i k =>
    match k with
    | 0 => isoD1 s i
    | 1 => isoD2 s t i
    | 2 => d3_t t i
    | 3 => d4_sol i
    | 4 => 0
  have hR4_all (v : P) :
      let x1 := linFormVec (isoDv s t) (isoEv s) v
      let x2 := solveBlock4 (isoDv s t) (isoEv s) (-rhs2 (isoX s) isoB dWith4 x1)
      R4 (isoX s) isoB dWith4 x1 x2 = 0 := by
    intro x1 x2
    have hrhs_eq : rhs2 (isoX s) isoB dWith4 x1 = rhs2 (isoX s) isoB dWith3 x1 := by
      funext i; simp [rhs2, γ1, Tvec, dWith4, dWith3]
    have hx2_eq : x2 = solveBlock4 (isoDv s t) (isoEv s) (-rhs2 (isoX s) isoB dWith3 x1) := by
      dsimp only [x2]; rw [hrhs_eq]
    have hsplit := R4_split (isoX s) isoB dWith4 x1 x2
    have hzero : zeroJet 3 dWith4 = dWith3 := by funext i k; fin_cases k <;> simp [zeroJet, dWith4, dWith3]
    rw [hsplit, hzero, hx2_eq]
    exact solveJetSlice_vanish_all hS4_card hr4 (fun i => by rw [iso_nc_eq]; exact iso_nc_ne hs i)
      (R4_homog (isoX s) isoB dWith3 (isoDv s t) (isoEv s)) v
  let S5 : Finset Idx := Finset.univ
  have hS5_card : S5.card = 6 := by decide
  obtain ⟨r5, hr5⟩ := vandermonde_exists_minor (n := 5) (S := S5) (by rw [hS5_card])
    (fun i _ => iso_linForm_ne_zero hs ht0.le i)
    (fun i _ j _ hij => iso_lineDet_ne hs ht0.le hts hij (fun _ => ht0))
  let rem5 (v : P) : ℝ :=
    let x1 := linFormVec (isoDv s t) (isoEv s) v
    let x2 := solveBlock4 (isoDv s t) (isoEv s) (-rhs2 (isoX s) isoB dWith4 x1)
    let x3 := solveBlock4 (isoDv s t) (isoEv s) (-rhs3 (isoX s) isoB dWith4 x1 x2)
    R5 (isoX s) isoB dWith4 x1 x2 x3
  let d5_sol : Idx → ℝ := solveJetSlice 5 S5 r5 (isoX s) isoB (isoDv s t) (isoEv s) (fun _ => 0) rem5
  let dFin : Jet5 := fun i k =>
    match k with
    | 0 => isoD1 s i
    | 1 => isoD2 s t i
    | 2 => d3_t t i
    | 3 => d4_sol i
    | 4 => d5_sol i
  have hR345_all (v : P) :
      let x1 := linFormVec (isoDv s t) (isoEv s) v
      let x2 := solveBlock4 (isoDv s t) (isoEv s) (-rhs2 (isoX s) isoB dFin x1)
      let x3 := solveBlock4 (isoDv s t) (isoEv s) (-rhs3 (isoX s) isoB dFin x1 x2)
      R3 (isoX s) isoB dFin x1 = 0 ∧ R4 (isoX s) isoB dFin x1 x2 = 0 ∧ R5 (isoX s) isoB dFin x1 x2 x3 = 0 := by
    intro x1 x2 x3
    have hR3_eq : R3 (isoX s) isoB dFin x1 = R3 (isoX s) isoB dWith3 x1 := by
      simp [R3, γ1, Tvec, dFin, dWith3]
    have hrhs2_eq : rhs2 (isoX s) isoB dFin x1 = rhs2 (isoX s) isoB dWith4 x1 := by
      funext i; simp [rhs2, γ1, Tvec, dFin, dWith4]
    have hx2_eq : x2 = solveBlock4 (isoDv s t) (isoEv s) (-rhs2 (isoX s) isoB dWith4 x1) := by
      dsimp only [x2]; rw [hrhs2_eq]
    have hR4_eq : R4 (isoX s) isoB dFin x1 x2 = R4 (isoX s) isoB dWith4 x1 x2 := by
      simp [R4, γ4Red, γ3, γ2, γ1, Tvec, dFin, dWith4]
    have hrhs3_eq : rhs3 (isoX s) isoB dFin x1 x2 = rhs3 (isoX s) isoB dWith4 x1 x2 := by
      funext i; simp [rhs3, γ2, γ1, Tvec, dFin, dWith4]
    have hx3_eq : x3 = solveBlock4 (isoDv s t) (isoEv s) (-rhs3 (isoX s) isoB dWith4 x1
        (solveBlock4 (isoDv s t) (isoEv s) (-rhs2 (isoX s) isoB dWith4 x1))) := by
      dsimp only [x3]; rw [hrhs3_eq, hx2_eq]
    refine ⟨hR3_eq.trans (hR3_all v), by rw [hR4_eq, hx2_eq]; exact hR4_all v, ?_⟩
    have hsplit := R5_split (isoX s) isoB dFin x1 x2 x3
    have hzero : zeroJet 4 dFin = dWith4 := by funext i k; fin_cases k <;> simp [zeroJet, dFin, dWith4]
    rw [hsplit, hzero, hx2_eq, hx3_eq]
    exact solveJetSlice_vanish_all hS5_card hr5 (fun i => by rw [iso_nc_eq]; exact iso_nc_ne hs i)
      (R5_homog (isoX s) isoB dWith4 (isoDv s t) (isoEv s)) v
  -- Step 5: High-order cap perturbation `g_hi` (`m = 4, 5` on all 3 caps at tiny `δ_hi > 0`)!
  let hTarget (j : Fin 3) : Fin 6 → ℝ :=
    supportJet5OfGraph (isoB (j, true)) (isoPhi s j)
      (((F₀ : P → ℝ) ∘ direction) (isoPhi s j)) (deriv ((F₀ : P → ℝ) ∘ direction) (isoPhi s j))
      (dFin (j, true))
  let Δ4 (j : Fin 3) : ℝ := hTarget j 4 - iteratedDeriv 4 ((F₁ : P → ℝ) ∘ direction) (isoPhi s j)
  let Δ5 (j : Fin 3) : ℝ := hTarget j 5 - iteratedDeriv 5 ((F₁ : P → ℝ) ∘ direction) (isoPhi s j)
  let P4 (j : Fin 3) (w : P) : ℝ := Δ4 j * angMono (isoPhi s j) 4 w
  let P5 (j : Fin 3) (w : P) : ℝ := Δ5 j * angMono (isoPhi s j) 5 w
  have hP4_sm (j : Fin 3) : ContDiff ℝ ∞ (P4 j) := contDiff_const.mul (angMono_smooth _ 4)
  have hP5_sm (j : Fin 3) : ContDiff ℝ ∞ (P5 j) := contDiff_const.mul (angMono_smooth _ 5)
  have hP4_hom (j : Fin 3) (r : ℝ) (w : P) : P4 j (r • w) = r ^ 4 * P4 j w := by
    simp only [P4, angMono_hom]; ring
  have hP5_hom (j : Fin 3) (r : ℝ) (w : P) : P5 j (r • w) = r ^ 5 * P5 j w := by
    simp only [P5, angMono_hom]; ring
  obtain ⟨η_sg1, hη_sg1, hsg1⟩ := strongGauge_add_of_c2_small hh₁
  let eps_hi : ℝ := min (η_sg1 / 12) (ε / 24)
  have heps_hi : 0 < eps_hi := lt_min (by positivity) (by positivity)
  have hsmall4 (j : Fin 3) := capBumpEven_holder_small (direction_norm (isoPhi s j)) (hP4_sm j)
    (m := 3) (j := 4) (by omega) hα0 hα1 heps_hi
  have hsmall5 (j : Fin 3) := capBumpEven_holder_small (direction_norm (isoPhi s j)) (hP5_sm j)
    (m := 3) (j := 5) (by omega) hα0 hα1 heps_hi
  choose δ4 hδ4_pos hδ4_bd using hsmall4
  choose δ5 hδ5_pos hδ5_bd using hsmall5
  let δ_raw : ℝ := min (δ_lo / 2)
    (min (Finset.univ.inf' Finset.univ_nonempty δ4) (Finset.univ.inf' Finset.univ_nonempty δ5))
  have hδraw_pos : 0 < δ_raw := by
    refine lt_min (by positivity) (lt_min ?_ ?_)
    · rw [Finset.lt_inf'_iff]; intro j _; exact hδ4_pos j
    · rw [Finset.lt_inf'_iff]; intro j _; exact hδ5_pos j
  let δ_hi : ℝ := δ_raw / 2
  have hδhi0 : 0 < δ_hi := half_pos hδraw_pos
  have hδhi_lo : δ_hi < δ_lo := ((half_lt_self hδraw_pos).trans_le (min_le_left _ _)).trans (half_lt_self hδlo0)
  have hδhi_4 (j : Fin 3) : δ_hi < δ4 j :=
    (half_lt_self hδraw_pos).trans_le ((min_le_right _ _).trans ((min_le_left _ _).trans (Finset.inf'_le δ4 (Finset.mem_univ j))))
  have hδhi_5 (j : Fin 3) : δ_hi < δ5 j :=
    (half_lt_self hδraw_pos).trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (Finset.inf'_le δ5 (Finset.mem_univ j))))
  let g_hi : P → ℝ := fun x => ∑ j : Fin 3,
    (capBumpEven (direction (isoPhi s j)) (P4 j) 4 δ_hi x +
     capBumpEven (direction (isoPhi s j)) (P5 j) 5 δ_hi x)
  have hghi_hom : Homogeneous g_hi := fun r x => by
    dsimp only [g_hi]; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [capBumpEven_hom _ _ 4 δ_hi r x, capBumpEven_hom _ _ 5 δ_hi r x]; ring
  have hghi_sm (x : P) (hx : x ≠ 0) : ContDiffAt ℝ ∞ g_hi x :=
    ContDiffAt.sum fun j _ => (capBumpEven_smooth (direction_norm _) (hP4_sm j) 4 hδhi0.ne' hx).add
      (capBumpEven_smooth (direction_norm _) (hP5_sm j) 5 hδhi0.ne' hx)
  have hghi_iter (k : ℕ) (x : P) (hx : x ≠ 0) :
      iteratedFDeriv ℝ k g_hi x = ∑ j : Fin 3,
        (iteratedFDeriv ℝ k (capBumpEven (direction (isoPhi s j)) (P4 j) 4 δ_hi) x +
         iteratedFDeriv ℝ k (capBumpEven (direction (isoPhi s j)) (P5 j) 5 δ_hi) x) := by
    have hsm4 (j : Fin 3) : ContDiffAt ℝ k (capBumpEven (direction (isoPhi s j)) (P4 j) 4 δ_hi) x :=
      (capBumpEven_smooth (direction_norm _) (hP4_sm j) 4 hδhi0.ne' hx).of_le (WithTop.coe_le_coe.mpr le_top)
    have hsm5 (j : Fin 3) : ContDiffAt ℝ k (capBumpEven (direction (isoPhi s j)) (P5 j) 5 δ_hi) x :=
      (capBumpEven_smooth (direction_norm _) (hP5_sm j) 5 hδhi0.ne' hx).of_le (WithTop.coe_le_coe.mpr le_top)
    let f4 (j : Fin 3) : P → ℝ := capBumpEven (direction (isoPhi s j)) (P4 j) 4 δ_hi
    let f5 (j : Fin 3) : P → ℝ := capBumpEven (direction (isoPhi s j)) (P5 j) 5 δ_hi
    have hf (j : Fin 3) : ContDiffAt ℝ k (f4 j + f5 j) x := (hsm4 j).add (hsm5 j)
    have hf01 : ContDiffAt ℝ k ((f4 0 + f5 0) + (f4 1 + f5 1)) x := (hf 0).add (hf 1)
    have hfun : g_hi = ((f4 0 + f5 0) + (f4 1 + f5 1)) + (f4 2 + f5 2) := by
      funext z; dsimp only [g_hi, f4, f5]; rw [Fin.sum_univ_three]; rfl
    rw [hfun, Fin.sum_univ_three,
      iteratedFDeriv_add_apply (f := (f4 0 + f5 0) + (f4 1 + f5 1)) (g := f4 2 + f5 2) hf01 (hf 2),
      iteratedFDeriv_add_apply (f := f4 0 + f5 0) (g := f4 1 + f5 1) (hf 0) (hf 1),
      iteratedFDeriv_add_apply (f := f4 0) (g := f5 0) (hsm4 0) (hsm5 0),
      iteratedFDeriv_add_apply (f := f4 1) (g := f5 1) (hsm4 1) (hsm5 1),
      iteratedFDeriv_add_apply (f := f4 2) (g := f5 2) (hsm4 2) (hsm5 2)]
  have hghi_c3 (x : P) (hx : x ∈ Metric.sphere (0 : P) 1) (k : ℕ) (hk : k ≤ 3) :
      ‖iteratedFDeriv ℝ k g_hi x‖ < 6 * eps_hi := by
    have hx_ne : x ≠ 0 := by intro h0; simp [h0] at hx
    rw [hghi_iter k x hx_ne]
    calc ‖∑ j : Fin 3, (iteratedFDeriv ℝ k (capBumpEven (direction (isoPhi s j)) (P4 j) 4 δ_hi) x +
            iteratedFDeriv ℝ k (capBumpEven (direction (isoPhi s j)) (P5 j) 5 δ_hi) x)‖
        ≤ ∑ j : Fin 3, ‖iteratedFDeriv ℝ k (capBumpEven (direction (isoPhi s j)) (P4 j) 4 δ_hi) x +
            iteratedFDeriv ℝ k (capBumpEven (direction (isoPhi s j)) (P5 j) 5 δ_hi) x‖ := norm_sum_le _ _
      _ < ∑ _j : Fin 3, (eps_hi + eps_hi) := by
          refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun j _ => ?_
          exact (norm_add_le _ _).trans_lt (add_lt_add
            (((hδ4_bd j).2 δ_hi hδhi0 (hδhi_4 j)).1 x hx k hk)
            (((hδ5_bd j).2 δ_hi hδhi0 (hδhi_5 j)).1 x hx k hk))
      _ = 6 * eps_hi := by simp; ring
  have hghi_hold (x : P) (hx : x ∈ Metric.sphere (0 : P) 1) (y : P) (hy : y ∈ Metric.sphere (0 : P) 1) (hxy : x ≠ y) :
      ‖iteratedFDeriv ℝ 3 g_hi x - iteratedFDeriv ℝ 3 g_hi y‖ / dist x y ^ α < 6 * eps_hi := by
    have hx_ne : x ≠ 0 := by intro h0; simp [h0] at hx
    have hy_ne : y ≠ 0 := by intro h0; simp [h0] at hy
    have hd_pos : 0 < dist x y ^ α := Real.rpow_pos_of_pos (dist_pos.mpr hxy) α
    rw [hghi_iter 3 x hx_ne, hghi_iter 3 y hy_ne, ← Finset.sum_sub_distrib, div_lt_iff₀ hd_pos]
    calc ‖∑ j : Fin 3, ((iteratedFDeriv ℝ 3 (capBumpEven (direction (isoPhi s j)) (P4 j) 4 δ_hi) x +
              iteratedFDeriv ℝ 3 (capBumpEven (direction (isoPhi s j)) (P5 j) 5 δ_hi) x) -
            (iteratedFDeriv ℝ 3 (capBumpEven (direction (isoPhi s j)) (P4 j) 4 δ_hi) y +
              iteratedFDeriv ℝ 3 (capBumpEven (direction (isoPhi s j)) (P5 j) 5 δ_hi) y))‖
        ≤ ∑ j : Fin 3, ‖(iteratedFDeriv ℝ 3 (capBumpEven (direction (isoPhi s j)) (P4 j) 4 δ_hi) x -
              iteratedFDeriv ℝ 3 (capBumpEven (direction (isoPhi s j)) (P4 j) 4 δ_hi) y) +
            (iteratedFDeriv ℝ 3 (capBumpEven (direction (isoPhi s j)) (P5 j) 5 δ_hi) x -
              iteratedFDeriv ℝ 3 (capBumpEven (direction (isoPhi s j)) (P5 j) 5 δ_hi) y)‖ := by
          refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun j _ => ?_))
          congr 1; abel
      _ < ∑ _j : Fin 3, (eps_hi * dist x y ^ α + eps_hi * dist x y ^ α) := by
          refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun j _ => ?_
          exact (norm_add_le _ _).trans_lt (add_lt_add
            ((div_lt_iff₀ hd_pos).mp (((hδ4_bd j).2 δ_hi hδhi0 (hδhi_4 j)).2 x hx y hy hxy))
            ((div_lt_iff₀ hd_pos).mp (((hδ5_bd j).2 δ_hi hδhi0 (hδhi_5 j)).2 x hx y hy hxy)))
      _ = 6 * eps_hi * dist x y ^ α := by simp; ring
  have h6eps_sg1 : 6 * eps_hi ≤ η_sg1 := by
    have : eps_hi ≤ η_sg1 / 12 := min_le_left _ _; linarith
  have h6eps_e2 : 6 * eps_hi < ε / 2 := by
    have : eps_hi ≤ ε / 24 := min_le_right _ _; linarith
  have hhF : StrongGauge (fun x => (F₁ x) + g_hi x) := by
    have heq : (fun x => F₁ x + g_hi x) = fun x => (F₀ x + g_lo x) + g_hi x := by funext x; rw [hF₁_eq]
    rw [heq]
    exact hsg1 g_hi hghi_hom.posHom hghi_sm (fun x hx j hj => (hghi_c3 x hx j (by omega)).trans_le h6eps_sg1)
  have hhF_hom : Homogeneous (fun x => F₁ x + g_hi x) := fun r x => by
    simp only [map_smul_eq_mul, hghi_hom r x]; ring
  obtain ⟨F, hF, hF_eq⟩ := hhF.norm hhF_hom
  have hF_holder : HolderClose 3 α ε F := by
    have hadd_F (k : ℕ) (z : P) (hz : z ≠ 0) :
        iteratedFDeriv ℝ k (F : P → ℝ) z = iteratedFDeriv ℝ k (F₁ : P → ℝ) z + iteratedFDeriv ℝ k g_hi z := by
      have hfun : (F : P → ℝ) = (F₁ : P → ℝ) + g_hi := hF_eq
      rw [hfun]
      exact iteratedFDeriv_add_apply ((hF₁.2.2 z hz).1.of_le (by simp)) ((hghi_sm z hz).of_le (by simp))
    constructor
    · intro x hx j hj
      have hxne : x ≠ 0 := by intro h0; simp [h0] at hx
      rw [hadd_F j x hxne, dist_eq_norm]
      have h1 : iteratedFDeriv ℝ j (F₁ : P → ℝ) x + iteratedFDeriv ℝ j g_hi x -
          iteratedFDeriv ℝ j (fun y : P => ‖y‖) x =
          (iteratedFDeriv ℝ j (F₁ : P → ℝ) x - iteratedFDeriv ℝ j (fun y : P => ‖y‖) x) +
          iteratedFDeriv ℝ j g_hi x := by abel
      rw [h1]
      have h1' : ‖iteratedFDeriv ℝ j (F₁ : P → ℝ) x - iteratedFDeriv ℝ j (fun y : P => ‖y‖) x‖ < ε / 2 := by
        simpa [dist_eq_norm] using hF₁_holder.1 x hx j hj
      have h2' : ‖iteratedFDeriv ℝ j g_hi x‖ < ε / 2 := (hghi_c3 x hx j hj).trans h6eps_e2
      exact (norm_add_le _ _).trans_lt (by linarith)
    · intro x hx y hy hxy
      have hxne : x ≠ 0 := by intro h0; simp [h0] at hx
      have hyne : y ≠ 0 := by intro h0; simp [h0] at hy
      have hd_pos : 0 < dist x y ^ α := Real.rpow_pos_of_pos (dist_pos.mpr hxy) α
      rw [hadd_F 3 x hxne, hadd_F 3 y hyne]
      have h1 : (iteratedFDeriv ℝ 3 (F₁ : P → ℝ) x + iteratedFDeriv ℝ 3 g_hi x -
            iteratedFDeriv ℝ 3 (fun z : P => ‖z‖) x) -
          (iteratedFDeriv ℝ 3 (F₁ : P → ℝ) y + iteratedFDeriv ℝ 3 g_hi y -
            iteratedFDeriv ℝ 3 (fun z : P => ‖z‖) y) =
          ((iteratedFDeriv ℝ 3 (F₁ : P → ℝ) x - iteratedFDeriv ℝ 3 (fun z : P => ‖z‖) x) -
            (iteratedFDeriv ℝ 3 (F₁ : P → ℝ) y - iteratedFDeriv ℝ 3 (fun z : P => ‖z‖) y)) +
          (iteratedFDeriv ℝ 3 g_hi x - iteratedFDeriv ℝ 3 g_hi y) := by abel
      rw [h1]
      calc ‖((iteratedFDeriv ℝ 3 (F₁ : P → ℝ) x - iteratedFDeriv ℝ 3 (fun z : P => ‖z‖) x) -
              (iteratedFDeriv ℝ 3 (F₁ : P → ℝ) y - iteratedFDeriv ℝ 3 (fun z : P => ‖z‖) y)) +
            (iteratedFDeriv ℝ 3 g_hi x - iteratedFDeriv ℝ 3 g_hi y)‖ / dist x y ^ α
          ≤ (‖(iteratedFDeriv ℝ 3 (F₁ : P → ℝ) x - iteratedFDeriv ℝ 3 (fun z : P => ‖z‖) x) -
              (iteratedFDeriv ℝ 3 (F₁ : P → ℝ) y - iteratedFDeriv ℝ 3 (fun z : P => ‖z‖) y)‖ +
            ‖iteratedFDeriv ℝ 3 g_hi x - iteratedFDeriv ℝ 3 g_hi y‖) / dist x y ^ α :=
            div_le_div_of_nonneg_right (norm_add_le _ _) hd_pos.le
        _ = ‖(iteratedFDeriv ℝ 3 (F₁ : P → ℝ) x - iteratedFDeriv ℝ 3 (fun z : P => ‖z‖) x) -
              (iteratedFDeriv ℝ 3 (F₁ : P → ℝ) y - iteratedFDeriv ℝ 3 (fun z : P => ‖z‖) y)‖ / dist x y ^ α +
            ‖iteratedFDeriv ℝ 3 g_hi x - iteratedFDeriv ℝ 3 g_hi y‖ / dist x y ^ α := add_div _ _ _
        _ < ε / 2 + ε / 2 := add_lt_add (hF₁_holder.2 x hx y hy hxy) ((hghi_hold x hx y hy hxy).trans h6eps_e2)
        _ = ε := by ring
  -- Verify `F`'s exact 0..5 angular support jets at `isoPhi s 0, 1, 2` equal `hTarget j`!
  have hF_jets5 (j : Fin 3) (k : Fin 6) :
      iteratedDeriv k.val ((F : P → ℝ) ∘ direction) (isoPhi s j) = hTarget j k := by
    have hcb_scale (m : ℕ) (c : ℝ) (a : ℝ) (x : P) :
        capBumpEven (direction a) (fun w => c * angMono a m w) m δ_hi x =
          c * capBumpEven (direction a) (angMono a m) m δ_hi x := by
      unfold capBumpEven capBump capProto; split_ifs <;> ring
    have hghi_ev : (g_hi ∘ direction) =ᶠ[𝓝 (isoPhi s j)]
        fun u => Δ4 j * (capBumpEven (direction (isoPhi s j)) (angMono (isoPhi s j) 4) 4 δ_hi ∘ direction) u +
          Δ5 j * (capBumpEven (direction (isoPhi s j)) (angMono (isoPhi s j) 5) 5 δ_hi ∘ direction) u := by
      have hoth (i : Fin 3) (hij : i ≠ j) :
          (fun u => capBumpEven (direction (isoPhi s i)) (P4 i) 4 δ_hi (direction u) +
            capBumpEven (direction (isoPhi s i)) (P5 i) 5 δ_hi (direction u)) =ᶠ[𝓝 (isoPhi s j)] fun _ => 0 := by
        have hsep : 2 * δ_hi < ‖direction (isoPhi s j) - ⟪direction (isoPhi s i), direction (isoPhi s j)⟫ • direction (isoPhi s i)‖ :=
          (by dsimp only [δ_lo] at hδhi_lo; linarith [hs.1] : 2 * δ_hi < s).trans (isoPhi_sep hs hij)
        filter_upwards [capBumpEven_ang_zero_near 4 hδhi0 hsep, capBumpEven_ang_zero_near 5 hδhi0 hsep] with u hu4 hu5
        dsimp only [P4, P5]; rw [hcb_scale, hcb_scale]
        simp only [Function.comp_apply] at hu4 hu5
        rw [hu4, hu5]; ring
      have hall : ∀ᶠ u in 𝓝 (isoPhi s j), ∀ i : Fin 3, i ≠ j →
          capBumpEven (direction (isoPhi s i)) (P4 i) 4 δ_hi (direction u) +
          capBumpEven (direction (isoPhi s i)) (P5 i) 5 δ_hi (direction u) = 0 :=
        Filter.eventually_all.mpr fun i => if h : i = j then Eventually.of_forall (fun _ hn => absurd h hn)
          else (hoth i h).mono fun _ hu _ => hu
      filter_upwards [hall] with u hu
      change ∑ i : Fin 3, _ = _
      rw [Finset.sum_eq_single j (fun i _ hij => hu i hij) (fun h => absurd (Finset.mem_univ j) h)]
      dsimp only [P4, P5]; rw [hcb_scale, hcb_scale]; rfl
    have hghi_d : iteratedDeriv k.val (g_hi ∘ direction) (isoPhi s j) =
        if k.val = 4 then Δ4 j else if k.val = 5 then Δ5 j else 0 := by
      rw [hghi_ev.iteratedDeriv_eq k.val]
      have hsm4 : ContDiffAt ℝ ∞ (capBumpEven (direction (isoPhi s j)) (angMono (isoPhi s j) 4) 4 δ_hi ∘ direction) (isoPhi s j) :=
        (capBumpEven_smooth (direction_norm _) (angMono_smooth _ 4) 4 hδhi0.ne' (direction_ne _)).comp _ direction_smooth.contDiffAt
      have hsm5 : ContDiffAt ℝ ∞ (capBumpEven (direction (isoPhi s j)) (angMono (isoPhi s j) 5) 5 δ_hi ∘ direction) (isoPhi s j) :=
        (capBumpEven_smooth (direction_norm _) (angMono_smooth _ 5) 5 hδhi0.ne' (direction_ne _)).comp _ direction_smooth.contDiffAt
      change iteratedDeriv k.val ((fun u => Δ4 j * (capBumpEven (direction (isoPhi s j)) (angMono (isoPhi s j) 4) 4 δ_hi ∘ direction) u) +
        (fun u => Δ5 j * (capBumpEven (direction (isoPhi s j)) (angMono (isoPhi s j) 5) 5 δ_hi ∘ direction) u)) (isoPhi s j) = _
      rw [iteratedDeriv_add (((contDiffAt_const (c := Δ4 j)).mul hsm4).of_le (WithTop.coe_le_coe.mpr le_top))
        (((contDiffAt_const (c := Δ5 j)).mul hsm5).of_le (WithTop.coe_le_coe.mpr le_top)),
        iteratedDeriv_const_mul_field, iteratedDeriv_const_mul_field,
        capBumpEven_ang_deriv_self (isoPhi s j) 4 hδhi0 k.val,
        capBumpEven_ang_deriv_self (isoPhi s j) 5 hδhi0 k.val]
      fin_cases k
      · rw [tanBumpVal_iteratedDeriv_le 4 (by decide) 0 (by decide), tanBumpVal_iteratedDeriv_le 5 (by decide) 0 (by decide)]; simp
      · rw [tanBumpVal_iteratedDeriv_le 4 (by decide) 1 (by decide), tanBumpVal_iteratedDeriv_le 5 (by decide) 1 (by decide)]; simp
      · rw [tanBumpVal_iteratedDeriv_le 4 (by decide) 2 (by decide), tanBumpVal_iteratedDeriv_le 5 (by decide) 2 (by decide)]; simp
      · rw [tanBumpVal_iteratedDeriv_le 4 (by decide) 3 (by decide), tanBumpVal_iteratedDeriv_le 5 (by decide) 3 (by decide)]; simp
      · rw [tanBumpVal_iteratedDeriv_le 4 (by decide) 4 (by decide), tanBumpVal_iteratedDeriv_le 5 (by decide) 4 (by decide)]; simp
      · rw [tanBumpVal_iteratedDeriv_succ (m := 4) (by decide), tanBumpVal_iteratedDeriv_le 5 (by decide) 5 (by decide)]; simp
    have hF_sum : iteratedDeriv k.val ((F : P → ℝ) ∘ direction) (isoPhi s j) =
        iteratedDeriv k.val ((F₁ : P → ℝ) ∘ direction) (isoPhi s j) + iteratedDeriv k.val (g_hi ∘ direction) (isoPhi s j) := by
      have hfun : (F : P → ℝ) ∘ direction = ((F₁ : P → ℝ) ∘ direction) + (g_hi ∘ direction) := by
        funext u; simp [hF_eq]
      rw [hfun]
      exact iteratedDeriv_add
        ((((hF₁.2.2 _ (direction_ne _)).1).comp _ direction_smooth.contDiffAt).of_le (WithTop.coe_le_coe.mpr le_top))
        (((hghi_sm _ (direction_ne _)).comp _ direction_smooth.contDiffAt).of_le (WithTop.coe_le_coe.mpr le_top))
    rw [hF_sum, hghi_d]
    fin_cases k
    · simpa [hTarget, supportJet5OfGraph] using (hF₁_jets3 j).2.2 0
    · simpa [hTarget, supportJet5OfGraph] using (hF₁_jets3 j).2.2 1
    · have h2 := (hF₁_jets3 j).2.2 2
      have hsub : hTarget j 2 = supportJet5OfGraph (isoB (j, true)) (isoPhi s j)
          (((F₀ : P → ℝ) ∘ direction) (isoPhi s j)) (deriv ((F₀ : P → ℝ) ∘ direction) (isoPhi s j))
          ![isoD1 s (j, true), isoD2 s t (j, true), d3_t t (j, true), 0, 0] 2 := by
        simp [hTarget, supportJet5OfGraph, dFin]
      simpa [hsub] using h2
    · have h3 := (hF₁_jets3 j).2.2 3
      have hsub : hTarget j 3 = supportJet5OfGraph (isoB (j, true)) (isoPhi s j)
          (((F₀ : P → ℝ) ∘ direction) (isoPhi s j)) (deriv ((F₀ : P → ℝ) ∘ direction) (isoPhi s j))
          ![isoD1 s (j, true), isoD2 s t (j, true), d3_t t (j, true), 0, 0] 3 := by
        simp [hTarget, supportJet5OfGraph, dFin]
      simpa [hsub] using h3
    · change iteratedDeriv 4 ((F₁ : P → ℝ) ∘ direction) (isoPhi s j) + (if (4 : ℕ) = 4 then Δ4 j else if 4 = 5 then Δ5 j else 0) = hTarget j 4
      simp only [↓reduceIte, Δ4]; ring
    · change iteratedDeriv 5 ((F₁ : P → ℝ) ∘ direction) (isoPhi s j) + (if (5 : ℕ) = 4 then Δ4 j else if 5 = 5 then Δ5 j else 0) = hTarget j 5
      simp only [show (5 : ℕ) ≠ 4 by decide, ↓reduceIte, Δ5]; ring
  -- Step 6: Build the smooth positively curved table `Ω` via `complete_support_of_arcs`!
  let fTab (j : Fin 3) (u : ℝ) : ℝ :=
    ∑ k : Fin 5, dFin (j, false) k / ((k.val + 1).factorial : ℝ) * u ^ (k.val + 1)
  have hfTab (j : Fin 3) := poly5_derivs (dFin (j, false))
  have hN_sq : (0 : ℝ) < (1 - s) ^ 2 + 1 := by positivity
  have hN_norm (j : Fin 3) : ‖isoN s j‖ = 1 := by
    rcases fin3_cases' j with rfl | rfl | rfl
    · simp only [isoN, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs, neg_sq, one_pow]
      exact inv_mul_cancel₀ (Real.sqrt_pos.mpr hN_sq).ne'
    · rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp [isoN]
    · simp only [isoN, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs, neg_sq, one_pow]
      exact inv_mul_cancel₀ (Real.sqrt_pos.mpr hN_sq).ne'
  have hN_pos (j : Fin 3) : 0 < inner ℝ (isoN s j) (isoX s (j, false)) := by
    have hsp : 0 < (Real.sqrt ((1 - s) ^ 2 + 1))⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr hN_sq)
    rcases fin3_cases' j with rfl | rfl | rfl
    · simp only [isoN, isoX, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
        Fin.sum_univ_two, star_trivial, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one]
      nlinarith [hs.1, hs.2, hsp]
    · simp only [isoN, isoX, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
        Fin.sum_univ_two, star_trivial, Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num
    · simp only [isoN, isoX, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
        Fin.sum_univ_two, star_trivial, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one]
      nlinarith [hs.1, hs.2, hsp]
  have hN_gap (a c : Fin 3) (hca : c ≠ a) : inner ℝ (isoN s a) (isoX s (c, false)) < inner ℝ (isoN s a) (isoX s (a, false)) := by
    have hsp : 0 < (Real.sqrt ((1 - s) ^ 2 + 1))⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr hN_sq)
    rcases fin3_cases' a with rfl | rfl | rfl <;> rcases fin3_cases' c with rfl | rfl | rfl
    all_goals try exact absurd rfl hca
    all_goals simp only [isoN, isoX, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
      Fin.sum_univ_two, star_trivial, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one]
    all_goals nlinarith [hs.1, hs.2, hsp]
  have hN_disj : Pairwise fun a c : Fin 3 => isoN s a ≠ isoN s c := by
    intro a c hac heq
    have h1 := hN_gap a c hac.symm
    have h2 := hN_gap c a hac
    rw [heq] at h1; linarith
  have hN_tan (j : Fin 3) :
      inner ℝ (isoN s j) (basisVec (isoB (j, false)) + deriv (fTab j) 0 • basisVec (!(isoB (j, false)))) = 0 := by
    have hd1 : deriv (fTab j) 0 = isoD1 s (j, false) := by
      rw [← iteratedDeriv_one]; exact (hfTab j).2.2 0
    rw [hd1]
    have hsm1 : s - 1 ≠ 0 := hd.2.1
    rcases fin3_cases' j with rfl | rfl | rfl <;>
      simp only [isoN, isoB, isoD1, basisVec, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, star_trivial,
        PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one]
    · field_simp; ring
    · ring
    · field_simp; ring
  have hN_curv (j : Fin 3) :
      inner ℝ (isoN s j) (iteratedDeriv 2 (fTab j) 0 • basisVec (!(isoB (j, false)))) < 0 := by
    have hd2 : iteratedDeriv 2 (fTab j) 0 = isoD2 s t (j, false) := (hfTab j).2.2 1
    rw [hd2]
    have hdv_j : isoDv s t (j, false) < 0 := iso_dv_neg hs ht0.le hts (j, false)
    have hsp : 0 < (Real.sqrt ((1 - s) ^ 2 + 1))⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr hN_sq)
    rcases fin3_cases' j with rfl | rfl | rfl <;>
      simp only [isoN, isoB, isoD2, isoNc, basisVec, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, star_trivial,
        PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one]
    · have hd2_pos : 0 < isoDv s t (0, false) / (s ^ 2 - 1) := div_pos_of_neg_of_neg hdv_j (by nlinarith [hs.1, hs.2])
      have h1ms : 0 < 1 - s := by linarith [hs.2]
      nlinarith [mul_pos hsp h1ms]
    · have hd2_neg : isoDv s t (1, false) / (2 - 2 * s ^ 2) < 0 := div_neg_of_neg_of_pos hdv_j (by nlinarith [hs.1, hs.2])
      linarith
    · have hd2_pos : 0 < isoDv s t (2, false) / (s ^ 2 - 1) := div_pos_of_neg_of_neg hdv_j (by nlinarith [hs.1, hs.2])
      have h1ms : 0 < 1 - s := by linarith [hs.2]
      nlinarith [mul_pos hsp h1ms]
  obtain ⟨h_tab, hh_tab, _, htab_arcs⟩ := complete_support_of_arcs (m := 3) (by decide)
    (fun j => isoX s (j, false)) (isoN s) (fun j => isoB (j, false)) fTab
    hN_norm hN_disj (fun j => (hfTab j).1) (fun j => Eventually.of_forall fun _ => (hfTab j).2.1.contDiffAt)
    hN_tan hN_pos hN_gap hN_curv
  choose θ_tab hθ_tab_0 _ hθ_tab_sup _ htab_gr using htab_arcs
  let μ_tab := StrongGauge.dual h_tab
  let Ω : Set P := StrongGauge.body μ_tab 0
  have hμ_tab : StrongGauge μ_tab := hh_tab.strong_dual le_rfl
  have hΩ_dom : Domain Ω := hμ_tab.body_domain le_rfl 0
  have hΩ_pos : Positive Ω := hμ_tab.body_positive 0
  have h0_Ω : (0 : P) ∈ Ω := hμ_tab.body_mem 0
  have hsup_Ω : support Ω = h_tab := support_body_dual_eq hh_tab
  -- Step 7: Apply `triangle_of_support_pair` + `orderGE_of_action_jets (r := 4)` + `not_orderLE_of_orderGE`!
  let ψ : Fin 3 → ℝ := fun j => θ_tab j 0
  have hψ_dir (j : Fin 3) : direction (ψ j) = isoN s j := hθ_tab_0 j
  have hsup_tab_pt (j : Fin 3) : supportPt (support Ω) (ψ j) = isoX s (j, false) := by
    rw [hsup_Ω]
    have h0 := (hθ_tab_sup j).self_of_nhds
    have hf0 : fTab j 0 = 0 := (hfTab j).1
    simpa [ψ, arc, hf0] using h0
  have hsup_F_pt (j : Fin 3) : supportPt (F : P → ℝ) (isoPhi s j) = isoX s (j, true) := by
    have h0 : ((F : P → ℝ) ∘ direction) (isoPhi s j) = ((F₀ : P → ℝ) ∘ direction) (isoPhi s j) := by
      have h := hF_jets5 j 0
      simpa [iteratedDeriv_zero, hTarget, supportJet5OfGraph] using h
    have h1 : deriv ((F : P → ℝ) ∘ direction) (isoPhi s j) = deriv ((F₀ : P → ℝ) ∘ direction) (isoPhi s j) := by
      have h := hF_jets5 j 1
      simpa [iteratedDeriv_one, hTarget, supportJet5OfGraph] using h
    have hhF' : StrongGauge (F : P → ℝ) := by rwa [hF_eq]
    rw [supportPt_eq hhF', show (F : P → ℝ) (direction (isoPhi s j)) = ((F : P → ℝ) ∘ direction) (isoPhi s j) from rfl,
      h0, h1, show ((F₀ : P → ℝ) ∘ direction) (isoPhi s j) = (F₀ : P → ℝ) (direction (isoPhi s j)) from rfl,
      ← supportPt_eq hh₀]
    exact (hF₀_jets j).1
  let ℓ : Fin 3 → ℝ := fun j => match j with | 0 => Real.sqrt (1 + s ^ 2) | 1 => Real.sqrt (1 + s ^ 2) | 2 => 2 * s
  let lam : Fin 3 → ℝ := fun j => match j with
    | 0 => (1 + s) * Real.sqrt ((1 - s) ^ 2 + 1)
    | 1 => 2 * (1 - s ^ 2)
    | 2 => (1 + s) * Real.sqrt ((1 - s) ^ 2 + 1)
  have hcs := isoPhi_cos_sin (s := s)
  have hsp : (0 : ℝ) < Real.sqrt (1 + s ^ 2) := by positivity
  have hNsp : (0 : ℝ) < Real.sqrt ((1 - s) ^ 2 + 1) := Real.sqrt_pos.mpr hN_sq
  have hℓ_pos (j : Fin 3) : 0 < ℓ j := by
    rcases fin3_cases' j with rfl | rfl | rfl <;> dsimp only [ℓ]
    · exact hsp
    · exact hsp
    · linarith [hs.1]
  have hchord (j : Fin 3) : supportPt (support Ω) (ψ (j + 1)) - supportPt (support Ω) (ψ j) =
      ℓ j • direction (isoPhi s j) := by
    rw [hsup_tab_pt, hsup_tab_pt]
    rcases fin3_cases' j with rfl | rfl | rfl <;> ext c <;> fin_cases c <;>
      simp only [isoX, ℓ, direction, hcs.1.1, hcs.1.2, hcs.2.1.1, hcs.2.1.2, hcs.2.2.1, hcs.2.2.2,
        show (0 : Fin 3) + 1 = 1 by decide, show (1 : Fin 3) + 1 = 2 by decide, show (2 : Fin 3) + 1 = 0 by decide,
        PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.mk_one,
        Matrix.cons_val_zero, Matrix.cons_val_one]
    all_goals (field_simp [hsp.ne']; ring)
  have hjump (j : Fin 3) : supportPt (F : P → ℝ) (isoPhi s (j - 1)) - supportPt (F : P → ℝ) (isoPhi s j) =
      lam j • direction (ψ j) := by
    rw [hsup_F_pt, hsup_F_pt, hψ_dir]
    rcases fin3_cases' j with rfl | rfl | rfl <;> ext c <;> fin_cases c <;>
      simp only [isoX, lam, isoN,
        show (0 : Fin 3) - 1 = 2 by decide, show (1 : Fin 3) - 1 = 0 by decide, show (2 : Fin 3) - 1 = 1 by decide,
        PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.mk_one,
        Matrix.cons_val_zero, Matrix.cons_val_one]
    all_goals (field_simp [hNsp.ne']; ring)
  have hin (j : Fin 3) : inner ℝ (direction (ψ j)) (direction (isoPhi s j)) < 0 := by
    rw [hψ_dir]
    rcases fin3_cases' j with rfl | rfl | rfl <;>
      simp only [isoN, direction, hcs.1.1, hcs.1.2, hcs.2.1.1, hcs.2.1.2, hcs.2.2.1, hcs.2.2.2,
        EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, star_trivial,
        PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one]
    · have : 1 / Real.sqrt (1 + s ^ 2) * ((Real.sqrt ((1 - s) ^ 2 + 1))⁻¹ * -(1 - s)) +
          s / Real.sqrt (1 + s ^ 2) * ((Real.sqrt ((1 - s) ^ 2 + 1))⁻¹ * -1) =
          -((Real.sqrt ((1 - s) ^ 2 + 1))⁻¹ * (1 / Real.sqrt (1 + s ^ 2))) := by ring
      rw [this]; exact neg_lt_zero.mpr (by positivity)
    · have : -(1 / Real.sqrt (1 + s ^ 2)) * 1 + s / Real.sqrt (1 + s ^ 2) * 0 = -(1 / Real.sqrt (1 + s ^ 2)) := by ring
      rw [this]; exact neg_lt_zero.mpr (by positivity)
    · have : 0 * ((Real.sqrt ((1 - s) ^ 2 + 1))⁻¹ * -(1 - s)) + -1 * ((Real.sqrt ((1 - s) ^ 2 + 1))⁻¹ * 1) =
          -(Real.sqrt ((1 - s) ^ 2 + 1))⁻¹ := by ring
      rw [this]; exact neg_lt_zero.mpr (by positivity)
  have hout (j : Fin 3) : 0 < inner ℝ (direction (ψ (j + 1))) (direction (isoPhi s j)) := by
    rw [hψ_dir]
    rcases fin3_cases' j with rfl | rfl | rfl <;>
      simp only [isoN, direction, hcs.1.1, hcs.1.2, hcs.2.1.1, hcs.2.1.2, hcs.2.2.1, hcs.2.2.2,
        show (0 : Fin 3) + 1 = 1 by decide, show (1 : Fin 3) + 1 = 2 by decide, show (2 : Fin 3) + 1 = 0 by decide,
        EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, star_trivial,
        PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one]
    · have : 1 / Real.sqrt (1 + s ^ 2) * 1 + s / Real.sqrt (1 + s ^ 2) * 0 = 1 / Real.sqrt (1 + s ^ 2) := by ring
      rw [this]; positivity
    · have : -(1 / Real.sqrt (1 + s ^ 2)) * ((Real.sqrt ((1 - s) ^ 2 + 1))⁻¹ * -(1 - s)) +
          s / Real.sqrt (1 + s ^ 2) * ((Real.sqrt ((1 - s) ^ 2 + 1))⁻¹ * 1) =
          (Real.sqrt ((1 - s) ^ 2 + 1))⁻¹ * (1 / Real.sqrt (1 + s ^ 2)) := by ring
      rw [this]; positivity
    · have : 0 * ((Real.sqrt ((1 - s) ^ 2 + 1))⁻¹ * -(1 - s)) + -1 * ((Real.sqrt ((1 - s) ^ 2 + 1))⁻¹ * -1) =
          (Real.sqrt ((1 - s) ^ 2 + 1))⁻¹ := by ring
      rw [this]; positivity
  have hc_f (j : Fin 3) : axisCos (isoB (j, false)) (ψ j) ≠ 0 := by
    have hcos_eq : Real.cos (ψ j) = (isoN s j) 0 := by
      have := congrArg (fun w : P => w 0) (hψ_dir j); simpa [direction] using this
    rcases fin3_cases' j with rfl | rfl | rfl <;> simp only [axisCos, isoB, ↓reduceIte, hcos_eq, isoN,
      PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero]
    · exact mul_ne_zero (inv_ne_zero hNsp.ne') (by linarith [hs.2])
    · norm_num
    · exact mul_ne_zero (inv_ne_zero hNsp.ne') (by linarith [hs.2])
  have hc_t (j : Fin 3) : axisCos (isoB (j, true)) (isoPhi s j) ≠ 0 := by
    rcases fin3_cases' j with rfl | rfl | rfl <;>
      simp only [axisCos, isoB, Bool.false_eq_true, ↓reduceIte, hcs.1.1, hcs.2.1.1, hcs.2.2.2]
    · positivity
    · exact neg_ne_zero.mpr (by positivity)
    · norm_num
  obtain ⟨hstri, hat_all, f, hlg, hjets⟩ := triangle_of_support_pair hF hΩ_dom hΩ_pos h0_Ω
    hℓ_pos hchord hjump hin hout hc_f hc_t
  let s_tri : State 2 := (supportPt (support Ω) (ψ 0), normalized F (direction (isoPhi s 0)))
  have hat_eq : atContact F Ω s_tri = isoX s := by
    funext i; rcases i with ⟨j, sg⟩; cases sg
    · exact (hat_all j).1.trans (hsup_tab_pt j)
    · exact (hat_all j).2.trans (hsup_F_pt j)
  have hf_jets (i : Idx) (k : Fin 5) : iteratedDeriv (k.val + 1) (f i) 0 = dFin i k := by
    rcases i with ⟨j, sg⟩
    cases sg
    · have hgr_f : GraphAt (frontier Ω) (isoX s (j, false)) (isoB (j, false)) (f (j, false)) := by
        have h1 := hlg (j, false); rwa [hat_eq] at h1
      have hev := graphAt_eventuallyEq hgr_f (htab_gr j)
      rw [hev.iteratedDeriv_eq (k.val + 1)]
      exact (hfTab j).2.2 k
    · rw [(hjets j k).2]
      have harg : (fun m : Fin 6 => iteratedDeriv m.val ((F : P → ℝ) ∘ direction) (isoPhi s j)) = hTarget j :=
        funext fun m => hF_jets5 j m
      rw [harg]
      have hd1_ne : dFin (j, true) 1 ≠ 0 := div_ne_zero (iso_dv_neg hs ht0.le hts (j, true)).ne (iso_nc_ne hs (j, true))
      have hd0_eq : dFin (j, true) 0 = axisSin (isoB (j, true)) (isoPhi s j) / axisCos (isoB (j, true)) (isoPhi s j) := by
        rcases fin3_cases' j with rfl | rfl | rfl <;>
          simp only [dFin, isoD1, axisSin, axisCos, isoB, Bool.false_eq_true, ↓reduceIte,
            hcs.1.1, hcs.1.2, hcs.2.1.1, hcs.2.1.2, hcs.2.2.1, hcs.2.2.2]
        · field_simp [hsp.ne']
        · field_simp [hsp.ne']
        · norm_num
      exact congrFun (graphJet5_of_supportJet5 (hc_t j) hd1_ne hd0_eq) k
  have hge5 : OrderGE F Ω s_tri 5 := by
    have h4 := orderGE_of_action_jets hF hΩ_dom hstri hlg
      (by
        intro j
        have hd_eq : (fun i k => iteratedDeriv (k.val + 1) (f i) 0) = dFin := funext fun i => funext fun k => hf_jets i k
        rw [hd_eq, hat_eq]; dsimp only
        have hdv_eq : dDiag (isoX s) isoB dFin = isoDv s t := funext fun i => iso_dv_eq hs (fun _ => rfl) i
        have hev_eq : eEdge isoB dFin = isoEv s := funext fun i => iso_ev_eq hs (fun _ => rfl) i
        rw [hdv_eq, hev_eq]; exact iso_rank1 s t j)
      4 (Or.inr rfl)
      (by
        intro v
        have hd_eq : (fun i k => iteratedDeriv (k.val + 1) (f i) 0) = dFin := funext fun i => funext fun k => hf_jets i k
        rw [hd_eq, hat_eq]; dsimp only
        have hdv_eq : dDiag (isoX s) isoB dFin = isoDv s t := funext fun i => iso_dv_eq hs (fun _ => rfl) i
        have hev_eq : eEdge isoB dFin = isoEv s := funext fun i => iso_ev_eq hs (fun _ => rfl) i
        rw [hdv_eq, hev_eq]
        have h := hR345_all v
        exact ⟨h.1, h.2.1, fun _ => h.2.2⟩)
    exact h4
  have hnot3 : ¬ OrderLE F Ω s_tri 3 := not_orderLE_of_orderGE (by decide) hge5
  exact ⟨F, hF, hF_holder, Ω, hΩ_dom, hΩ_pos, s_tri, hstri, hge5, hnot3⟩

end MinkowskiBilliard.V4.Prop1P
