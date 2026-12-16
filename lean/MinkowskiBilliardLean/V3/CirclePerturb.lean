module

public import MinkowskiBilliardLean.V3.CircleGrid

/-! Support margins, cleared gaps, non-antipodal perturbation of lap vertices,
    and unit-circle polygon geometry for `GridParams` (Section 7.2). -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
namespace MinkowskiBilliard.V3

open Real

namespace GridParams

variable (g : GridParams)

def mainNext (i : Fin g.P) : Fin g.P :=
  ⟨(i.val + 1) % g.P, Nat.mod_lt _ (by have := g.P_ge; omega)⟩

def mainPrev (i : Fin g.P) : Fin g.P :=
  ⟨(i.val + g.P - 1) % g.P, Nat.mod_lt _ (by have := g.P_ge; omega)⟩

def lapNext (l : Fin g.K) : Fin g.K :=
  ⟨(l.val + 1) % g.K, Nat.mod_lt _ (by have := g.K_ge; omega)⟩

def lapPrev (l : Fin g.K) : Fin g.K :=
  ⟨(l.val + g.K - 1) % g.K, Nat.mod_lt _ (by have := g.K_ge; omega)⟩

theorem site_lt_P (s : Fin g.B) : s.val * g.M < g.P := by
  have h1 : s.val * g.M < g.B * g.M := Nat.mul_lt_mul_of_pos_right s.isLt g.M_pos
  exact h1.trans g.BM_lt_P

theorem gapJ_add_one_lt_P (s : Fin g.B) : g.gapJ s + 1 < g.P := by
  have hM := g.M_eq
  have hL := g.L_ge
  have h1 : g.gapJ s + 1 < (s.val + 1) * g.M := by
    unfold gapJ
    have : (s.val + 1) * g.M = s.val * g.M + 8 * g.L := by rw [add_mul, one_mul, hM]
    omega
  have h2 : (s.val + 1) * g.M ≤ g.B * g.M := Nat.mul_le_mul_right g.M s.isLt
  exact (h1.trans_le h2).trans g.BM_lt_P

def siteIdx (s : Fin g.B) : Fin g.P := ⟨s.val * g.M, g.site_lt_P s⟩
def gapLeft (s : Fin g.B) : Fin g.P := ⟨g.gapJ s, by have := g.gapJ_add_one_lt_P s; omega⟩
def gapRight (s : Fin g.B) : Fin g.P := ⟨g.gapJ s + 1, g.gapJ_add_one_lt_P s⟩

theorem P_sub_two_ge_BM : g.B * g.M + 2 ≤ g.P := by
  have h1 : ((g.B * g.M + 2 : ℕ) : ℝ) < (g.P : ℝ) := by
    push_cast
    have := g.P_gt
    have := g.H_gt_BM
    have hB2 : (2 : ℝ) ≤ g.B := by exact_mod_cast g.hB
    have hM : (4096 : ℝ) ≤ g.M := by exact_mod_cast g.M_ge
    nlinarith
  have : g.B * g.M + 2 < g.P := by exact_mod_cast h1
  omega

theorem mainOff_zero_at_zero : g.mainOff 0 = 0 := by
  have h := (g.mainOff_zero_at_site ⟨0, g.B_pos⟩).1
  simpa using h

theorem mainOff_zero_at_one : g.mainOff 1 = 0 := by
  have h := (g.mainOff_zero_at_site ⟨0, g.B_pos⟩).2.1
  simpa using h

theorem mainOff_zero_at_P_sub_one : g.mainOff (g.P - 1) = 0 := by
  apply g.mainOff_zero_of_ge
  have := g.P_sub_two_ge_BM; omega

theorem mainOff_zero_at_P : g.mainOff g.P = 0 := by
  apply g.mainOff_zero_of_ge
  have := g.BM_lt_P; omega

theorem mainNext_val_lt {i : Fin g.P} (hi : i.val + 1 < g.P) :
    (g.mainNext i).val = i.val + 1 := Nat.mod_eq_of_lt hi

theorem mainNext_val_last {i : Fin g.P} (hi : i.val + 1 = g.P) :
    (g.mainNext i).val = 0 := by
  change (i.val + 1) % g.P = 0
  rw [hi, Nat.mod_self]

theorem mainPrev_val_pos {i : Fin g.P} (hi : 0 < i.val) :
    (g.mainPrev i).val = i.val - 1 := by
  change (i.val + g.P - 1) % g.P = i.val - 1
  have h1 : i.val + g.P - 1 = (i.val - 1) + g.P := by omega
  rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

theorem mainPrev_val_zero {i : Fin g.P} (hi : i.val = 0) :
    (g.mainPrev i).val = g.P - 1 := by
  change (i.val + g.P - 1) % g.P = g.P - 1
  have hP := g.P_ge
  rw [hi, zero_add, Nat.mod_eq_of_lt (by omega)]

theorem mainOff_mainNext (i : Fin g.P) : g.mainOff (g.mainNext i).val = g.mainOff (i.val + 1) := by
  by_cases hi : i.val + 1 < g.P
  · rw [g.mainNext_val_lt hi]
  · have heq : i.val + 1 = g.P := by omega
    rw [g.mainNext_val_last heq, heq, g.mainOff_zero_at_zero, g.mainOff_zero_at_P]

/-- Angular step (in `unit`s) from `mainRaw i` to `mainRaw (mainNext i)` modulo PK. -/
def mainArc (i : Fin g.P) : ℝ := (g.K : ℝ) + g.mainOff (g.mainNext i).val - g.mainOff i.val

/-- Reflection normal bias (in `unit`s) at main vertex `i`. -/
def mainBias (i : Fin g.P) : ℝ :=
  (g.mainArc i - g.mainArc (g.mainPrev i)) / 4

theorem mainBias_eq (i : Fin g.P) :
    g.mainBias i = (g.mainOff (g.mainNext i).val - 2 * g.mainOff i.val +
      g.mainOff (g.mainPrev i).val) / 4 := by
  unfold mainBias mainArc
  have hmn : g.mainNext (g.mainPrev i) = i := by
    apply Fin.ext
    by_cases hi : i.val = 0
    · have hp : (g.mainPrev i).val = g.P - 1 := g.mainPrev_val_zero hi
      rw [g.mainNext_val_last (by have := g.P_ge; omega), hi]
    · have hpos : 0 < i.val := by omega
      have hp : (g.mainPrev i).val = i.val - 1 := g.mainPrev_val_pos hpos
      rw [g.mainNext_val_lt (by omega), hp]
      omega
  rw [hmn]
  ring

theorem mainBias_zero_of_ge {i : Fin g.P} (hi : g.B * g.M ≤ i.val) : g.mainBias i = 0 := by
  rw [g.mainBias_eq]
  have h1 : g.mainOff i.val = 0 := g.mainOff_zero_of_ge hi
  have h2 : g.mainOff (g.mainNext i).val = 0 := by
    rw [g.mainOff_mainNext]
    exact g.mainOff_zero_of_ge (by omega)
  have h3 : g.mainOff (g.mainPrev i).val = 0 := by
    have hpos : 0 < i.val := by have := g.B_pos; have := g.M_pos; nlinarith
    rw [g.mainPrev_val_pos hpos]
    by_cases hgt : g.B * g.M ≤ i.val - 1
    · exact g.mainOff_zero_of_ge hgt
    · have heq : i.val - 1 = (g.B - 1) * g.M + (g.M - 1) := by
        have hB := g.B_pos
        have hMp := g.M_pos
        have : (g.B - 1 + 1) * g.M = g.B * g.M := by rw [Nat.sub_add_cancel hB]
        rw [add_mul, one_mul] at this
        omega
      let s : Fin g.B := ⟨g.B - 1, by have := g.B_pos; omega⟩
      have hM := g.M_eq
      have hL := g.L_ge
      have hlo : s.val * g.M ≤ i.val - 1 := by dsimp only [s]; omega
      have hhi : i.val - 1 < (s.val + 1) * g.M := by
        dsimp only [s]; rw [add_mul, one_mul]; omega
      rw [g.mainOff_eq_single s hlo hhi]
      by_contra hne
      have hsup := g.rampOff_support hne
      have : (s.val + 1) * g.M = s.val * g.M + 8 * g.L := by rw [add_mul, one_mul, hM]
      dsimp only [s] at hsup this
      omega
  rw [h1, h2, h3]; ring

theorem mainBias_zero_of_zero {i : Fin g.P} (hi : i.val = 0) : g.mainBias i = 0 := by
  rw [g.mainBias_eq, hi, g.mainOff_zero_at_zero, g.mainPrev_val_zero hi,
    g.mainOff_zero_at_P_sub_one]
  have h1 : g.mainOff (g.mainNext i).val = 0 := by
    rw [g.mainOff_mainNext, hi, zero_add, g.mainOff_zero_at_one]
  rw [h1]; ring

theorem d0_pos : 0 < g.d0 := by
  unfold d0
  have : (0 : ℝ) < (g.M : ℝ) + 1 := by positivity
  positivity

theorem H_minus_8BM_gt : (10000 : ℝ) < g.H - 8 * ((g.B : ℝ) * (g.M : ℝ)) := by
  unfold H
  have h1 : (g.L : ℝ) < g.lam := g.lam_bounds.1
  have hL : (g.L : ℝ) = 128 * ((g.B : ℝ) + 2) := by exact_mod_cast g.L_eq
  have hM : (g.M : ℝ) = 1024 * ((g.B : ℝ) + 2) := by
    have : g.M = 1024 * (g.B + 2) := rfl
    exact_mod_cast this
  have hB2 : (2 : ℝ) ≤ g.B := by exact_mod_cast g.hB
  nlinarith

theorem four_d0_lt_one : 4 * g.d0 < 1 := by
  unfold d0
  have hM : (4096 : ℝ) ≤ g.M := by exact_mod_cast g.M_ge
  have hpos : (0 : ℝ) < (g.M : ℝ) + 1 := by linarith
  rw [show 4 * (1 / (4 * ((g.M : ℝ) + 1))) = 1 / ((g.M : ℝ) + 1) by field_simp [hpos.ne']]
  rw [div_lt_one hpos]
  linarith

theorem int_sub_frac_ge {Z : ℤ} {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1 / 2) :
    x ≤ |(Z : ℝ) - x| ∧ x ≤ |(Z : ℝ) + x| := by
  constructor
  · by_cases hZ : Z = 0
    · rw [hZ, Int.cast_zero, zero_sub, abs_neg, abs_of_pos hx0]
    · have h1 : (1 : ℝ) ≤ |(Z : ℝ)| := by exact_mod_cast Int.one_le_abs hZ
      have htri := abs_sub_abs_le_abs_sub (Z : ℝ) x
      rw [abs_of_pos hx0] at htri
      linarith
  · by_cases hZ : Z = 0
    · rw [hZ, Int.cast_zero, zero_add, abs_of_pos hx0]
    · have h1 : (1 : ℝ) ≤ |(Z : ℝ)| := by exact_mod_cast Int.one_le_abs hZ
      have htri := abs_sub_abs_le_abs_add (Z : ℝ) x
      rw [abs_of_pos hx0] at htri
      linarith

/-- Lower bound on `|(s*M - i) - c + q*P|` when `|s*M - i| ≤ B*M` and `c` is bounded by `H`. -/
theorem mod_P_ge_of_shift {s : Fin g.B} {i : Fin g.P} (hi : i.val < g.B * g.M)
    {c r : ℝ} (hc : |c| ≤ g.H)
    (h0 : r ≤ |(((s.val * g.M : ℕ) : ℤ) - (i.val : ℤ) : ℝ) - c|)
    (hr : r ≤ (g.P : ℝ) - (g.B : ℝ) * (g.M : ℝ) - g.H)
    (q : ℤ) :
    r ≤ |(((s.val * g.M : ℕ) : ℤ) - (i.val : ℤ) : ℝ) - c + (q : ℝ) * (g.P : ℝ)| := by
  by_cases hq : q = 0
  · rw [hq, Int.cast_zero, zero_mul, add_zero]; exact h0
  · have hq1 : (1 : ℝ) ≤ |(q : ℝ)| := by exact_mod_cast Int.one_le_abs hq
    have hP0 : (0 : ℝ) ≤ g.P := Nat.cast_nonneg _
    have hqP : (g.P : ℝ) ≤ |(q : ℝ) * (g.P : ℝ)| := by
      rw [abs_mul, abs_of_nonneg hP0]; nlinarith
    have hsi : |(((s.val * g.M : ℕ) : ℤ) - (i.val : ℤ) : ℝ)| ≤ (g.B : ℝ) * (g.M : ℝ) := by
      have hs : s.val * g.M < g.B * g.M := Nat.mul_lt_mul_of_pos_right s.isLt g.M_pos
      rw [abs_le]
      have hhs : ((s.val * g.M : ℕ) : ℝ) ≤ (g.B : ℝ) * (g.M : ℝ) := by exact_mod_cast hs.le
      have hhi : (i.val : ℝ) ≤ (g.B : ℝ) * (g.M : ℝ) := by exact_mod_cast hi.le
      have h0s : (0 : ℝ) ≤ ((s.val * g.M : ℕ) : ℝ) := Nat.cast_nonneg _
      have h0i : (0 : ℝ) ≤ (i.val : ℝ) := Nat.cast_nonneg _
      push_cast at hhs h0s ⊢; constructor <;> linarith
    have htri := abs_sub_abs_le_abs_add ((q : ℝ) * (g.P : ℝ))
      ((((s.val * g.M : ℕ) : ℤ) - (i.val : ℤ) : ℝ) - c)
    have hsum : |(((s.val * g.M : ℕ) : ℤ) - (i.val : ℤ) : ℝ) - c| ≤ (g.B : ℝ) * (g.M : ℝ) + g.H := by
      linarith [abs_sub ((((s.val * g.M : ℕ) : ℤ) - (i.val : ℤ) : ℝ)) c]
    rw [add_comm]
    linarith

/-- Helper evaluating `rampOff` explicitly at the key indices around `j = gapJ s`. -/
theorem rampOff_eval (s : Fin g.B) (k : ℕ) :
    let j := g.gapJ s
    (k < j - (g.L + 1) → g.rampOff j k = 0) ∧
    (k = j - (g.L + 1) → g.rampOff j k = 0) ∧
    (j - g.L ≤ k ∧ k < j → g.rampOff j k = ((g.L + 1 - (j - k) : ℕ) : ℝ) * g.lam) ∧
    (k = j → g.rampOff j k = g.H / 4) ∧
    (k = j + 1 → g.rampOff j k = -(g.H / 4)) ∧
    (j + 1 < k ∧ k ≤ j + 1 + g.L → g.rampOff j k = -(((g.L + 1 - (k - (j + 1)) : ℕ) : ℝ) * g.lam)) ∧
    (k = j + 1 + (g.L + 1) → g.rampOff j k = 0) ∧
    (j + 1 + (g.L + 1) < k → g.rampOff j k = 0) := by
  intro j
  have hM := g.M_eq
  have hL := g.L_ge
  have hj : j = s.val * g.M + 4 * g.L := by dsimp only [j]; unfold gapJ; omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hk; unfold rampOff; split_ifs; omega; omega; omega; omega; rfl
  · intro hk; unfold rampOff; split_ifs
    · omega
    · omega
    · have h0 : g.L + 1 - (j - k) = 0 := by omega
      simp [h0]
    · omega
    · omega
  · intro ⟨h1, h2⟩; unfold rampOff; split_ifs; omega; omega; rfl; omega; omega
  · intro hk; unfold rampOff; rw [ite_eq_left hk]
  · intro hk; unfold rampOff; rw [ite_eq_right (by omega), ite_eq_left hk]
  · intro ⟨h1, h2⟩; unfold rampOff; split_ifs; omega; omega; omega; rfl; omega
  · intro hk; unfold rampOff; split_ifs
    · omega
    · omega
    · omega
    · have h0 : g.L + 1 - (k - (j + 1)) = 0 := by omega
      simp [h0]
    · omega
  · intro hk; unfold rampOff; split_ifs; omega; omega; omega; omega; rfl

/-- Explicit values of `mainOff` and `mainBias` inside block `s` (for `s*M ≤ i < (s+1)*M`). -/
theorem block_bias_and_off (s : Fin g.B) (i : Fin g.P)
    (hlo : s.val * g.M ≤ i.val) (hhi : i.val < (s.val + 1) * g.M) :
    let j := g.gapJ s
    (i.val = j - (g.L + 1) → g.mainOff i.val = 0 ∧ g.mainBias i = g.lam / 4) ∧
    (i.val = j - 1 → g.mainOff i.val = g.H ∧ g.mainBias i = -(3 * g.H / 4 + g.lam) / 4) ∧
    (i.val = j → g.mainOff i.val = g.H / 4 ∧ g.mainBias i = g.H / 16) ∧
    (i.val = j + 1 → g.mainOff i.val = -(g.H / 4) ∧ g.mainBias i = -(g.H / 16)) ∧
    (i.val = j + 2 → g.mainOff i.val = -g.H ∧ g.mainBias i = (3 * g.H / 4 + g.lam) / 4) ∧
    (i.val = j + 1 + (g.L + 1) → g.mainOff i.val = 0 ∧ g.mainBias i = -(g.lam / 4)) ∧
    ((i.val ≠ j - (g.L + 1) ∧ i.val ≠ j - 1 ∧ i.val ≠ j ∧
      i.val ≠ j + 1 ∧ i.val ≠ j + 2 ∧ i.val ≠ j + 1 + (g.L + 1)) → g.mainBias i = 0) := by
  intro j
  have hM := g.M_eq
  have hL := g.L_ge
  have hsM : (s.val + 1) * g.M = s.val * g.M + 8 * g.L := by rw [add_mul, one_mul, hM]
  have hj : j = s.val * g.M + 4 * g.L := by dsimp only [j]; unfold gapJ; omega
  have hBM := g.BM_lt_P
  have hsupB : (s.val + 1) * g.M ≤ g.B * g.M := Nat.mul_le_mul_right g.M s.isLt
  -- For any i inside `[s*M + 1, (s+1)*M - 2]`, i-1, i, i+1 all lie in `[s*M, (s+1)*M)`
  have heq_bias (hk1 : s.val * g.M + 1 ≤ i.val) (hk2 : i.val + 1 < (s.val + 1) * g.M) :
      g.mainBias i = (g.rampOff j (i.val + 1) - 2 * g.rampOff j i.val + g.rampOff j (i.val - 1)) / 4 := by
    rw [g.mainBias_eq, g.mainOff_mainNext, g.mainPrev_val_pos (by omega)]
    rw [g.mainOff_eq_single s (by omega) hk2,
        g.mainOff_eq_single s hlo hhi,
        g.mainOff_eq_single s (by omega) (by omega)]
  have hH : g.H = (g.L : ℝ) * g.lam := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro heq
    have h0 := (g.rampOff_eval s i.val).2.1 heq
    have hm := (g.rampOff_eval s (i.val - 1)).1 (by omega)
    have hp := (g.rampOff_eval s (i.val + 1)).2.2.1 ⟨by omega, by omega⟩
    have hp1 : g.L + 1 - (j - (i.val + 1)) = 1 := by omega
    rw [hp1, Nat.cast_one, one_mul] at hp
    refine ⟨by rw [g.mainOff_eq_single s hlo hhi]; exact h0, ?_⟩
    rw [heq_bias (by omega) (by omega), h0, hm, hp]; ring
  · intro heq
    have h0 := (g.rampOff_eval s i.val).2.2.1 ⟨by omega, by omega⟩
    have hm := (g.rampOff_eval s (i.val - 1)).2.2.1 ⟨by omega, by omega⟩
    have hp := (g.rampOff_eval s (i.val + 1)).2.2.2.1 (by omega)
    have h0' : g.L + 1 - (j - i.val) = g.L := by omega
    have hm' : g.L + 1 - (j - (i.val - 1)) = g.L - 1 := by omega
    rw [h0', ← hH] at h0
    rw [hm', Nat.cast_sub (by omega), Nat.cast_one] at hm
    refine ⟨by rw [g.mainOff_eq_single s hlo hhi]; exact h0, ?_⟩
    rw [heq_bias (by omega) (by omega), h0, hm, hp, hH]; ring
  · intro heq
    have h0 := (g.rampOff_eval s i.val).2.2.2.1 heq
    have hm := (g.rampOff_eval s (i.val - 1)).2.2.1 ⟨by omega, by omega⟩
    have hp := (g.rampOff_eval s (i.val + 1)).2.2.2.2.1 (by omega)
    have hm' : g.L + 1 - (j - (i.val - 1)) = g.L := by omega
    rw [hm', ← hH] at hm
    refine ⟨by rw [g.mainOff_eq_single s hlo hhi]; exact h0, ?_⟩
    rw [heq_bias (by omega) (by omega), h0, hm, hp]; ring
  · intro heq
    have h0 := (g.rampOff_eval s i.val).2.2.2.2.1 heq
    have hm := (g.rampOff_eval s (i.val - 1)).2.2.2.1 (by omega)
    have hp := (g.rampOff_eval s (i.val + 1)).2.2.2.2.2.1 ⟨by omega, by omega⟩
    have hp' : g.L + 1 - (i.val + 1 - (j + 1)) = g.L := by omega
    rw [hp', ← hH] at hp
    refine ⟨by rw [g.mainOff_eq_single s hlo hhi]; exact h0, ?_⟩
    rw [heq_bias (by omega) (by omega), h0, hm, hp]; ring
  · intro heq
    have h0 := (g.rampOff_eval s i.val).2.2.2.2.2.1 ⟨by omega, by omega⟩
    have hm := (g.rampOff_eval s (i.val - 1)).2.2.2.2.1 (by omega)
    have hp := (g.rampOff_eval s (i.val + 1)).2.2.2.2.2.1 ⟨by omega, by omega⟩
    have h0' : g.L + 1 - (i.val - (j + 1)) = g.L := by omega
    have hp' : g.L + 1 - (i.val + 1 - (j + 1)) = g.L - 1 := by omega
    rw [h0', ← hH] at h0
    rw [hp', Nat.cast_sub (by omega), Nat.cast_one] at hp
    refine ⟨by rw [g.mainOff_eq_single s hlo hhi]; exact h0, ?_⟩
    rw [heq_bias (by omega) (by omega), h0, hm, hp, hH]; ring
  · intro heq
    have h0 := (g.rampOff_eval s i.val).2.2.2.2.2.2.1 heq
    have hm := (g.rampOff_eval s (i.val - 1)).2.2.2.2.2.1 ⟨by omega, by omega⟩
    have hp := (g.rampOff_eval s (i.val + 1)).2.2.2.2.2.2.2 (by omega)
    have hm' : g.L + 1 - (i.val - 1 - (j + 1)) = 1 := by omega
    rw [hm', Nat.cast_one, one_mul] at hm
    refine ⟨by rw [g.mainOff_eq_single s hlo hhi]; exact h0, ?_⟩
    rw [heq_bias (by omega) (by omega), h0, hm, hp]; ring
  · intro ⟨h1, h2, h3, h4, h5, h6⟩
    by_cases hmid : s.val * g.M + 1 ≤ i.val ∧ i.val + 1 < (s.val + 1) * g.M
    · rw [heq_bias hmid.1 hmid.2]
      by_cases ha : i.val < j - (g.L + 1)
      · rw [(g.rampOff_eval s i.val).1 ha,
            (g.rampOff_eval s (i.val - 1)).1 (by omega)]
        have hp : g.rampOff j (i.val + 1) = 0 := by
          by_cases hpe : i.val + 1 = j - (g.L + 1)
          · exact (g.rampOff_eval s (i.val + 1)).2.1 hpe
          · exact (g.rampOff_eval s (i.val + 1)).1 (by omega)
        rw [hp]; ring
      · by_cases hb : i.val < j
        · -- j - L ≤ i.val < j - 1
          have h0 := (g.rampOff_eval s i.val).2.2.1 ⟨by omega, hb⟩
          have hp := (g.rampOff_eval s (i.val + 1)).2.2.1 ⟨by omega, by omega⟩
          have hm : g.rampOff j (i.val - 1) = (((g.L + 1 - (j - i.val) : ℕ) : ℝ) - 1) * g.lam := by
            by_cases hme : i.val - 1 = j - (g.L + 1)
            · rw [(g.rampOff_eval s (i.val - 1)).2.1 hme]
              have : g.L + 1 - (j - i.val) = 1 := by omega
              rw [this]; simp
            · rw [(g.rampOff_eval s (i.val - 1)).2.2.1 ⟨by omega, by omega⟩]
              have : g.L + 1 - (j - (i.val - 1)) = (g.L + 1 - (j - i.val)) - 1 := by omega
              rw [this, Nat.cast_sub (by omega), Nat.cast_one]
          have hp' : g.L + 1 - (j - (i.val + 1)) = (g.L + 1 - (j - i.val)) + 1 := by omega
          rw [hp', Nat.cast_add, Nat.cast_one] at hp
          rw [h0, hp, hm]; ring
        · by_cases hc : i.val ≤ j + 1 + g.L
          · -- j + 3 ≤ i.val ≤ j + 1 + L
            have h0 := (g.rampOff_eval s i.val).2.2.2.2.2.1 ⟨by omega, hc⟩
            have hm := (g.rampOff_eval s (i.val - 1)).2.2.2.2.2.1 ⟨by omega, by omega⟩
            have hp : g.rampOff j (i.val + 1) = -((((g.L + 1 - (i.val - (j + 1)) : ℕ) : ℝ) - 1) * g.lam) := by
              by_cases hpe : i.val + 1 = j + 1 + (g.L + 1)
              · rw [(g.rampOff_eval s (i.val + 1)).2.2.2.2.2.2.1 hpe]
                have : g.L + 1 - (i.val - (j + 1)) = 1 := by omega
                rw [this]; simp
              · rw [(g.rampOff_eval s (i.val + 1)).2.2.2.2.2.1 ⟨by omega, by omega⟩]
                have : g.L + 1 - (i.val + 1 - (j + 1)) = (g.L + 1 - (i.val - (j + 1))) - 1 := by omega
                rw [this, Nat.cast_sub (by omega), Nat.cast_one]
            have hm' : g.L + 1 - (i.val - 1 - (j + 1)) = (g.L + 1 - (i.val - (j + 1))) + 1 := by omega
            rw [hm', Nat.cast_add, Nat.cast_one] at hm
            rw [h0, hp, hm]; ring
          · -- i.val > j + 1 + (L + 1)
            rw [(g.rampOff_eval s i.val).2.2.2.2.2.2.2 (by omega),
                (g.rampOff_eval s (i.val + 1)).2.2.2.2.2.2.2 (by omega)]
            have hm : g.rampOff j (i.val - 1) = 0 := by
              by_cases hme : i.val - 1 = j + 1 + (g.L + 1)
              · exact (g.rampOff_eval s (i.val - 1)).2.2.2.2.2.2.1 hme
              · exact (g.rampOff_eval s (i.val - 1)).2.2.2.2.2.2.2 (by omega)
            rw [hm]; ring
    · -- i.val = s*M or i.val = (s+1)*M - 1
      by_cases hiz : i.val = 0
      · exact g.mainBias_zero_of_zero hiz
      · rw [g.mainBias_eq, g.mainOff_mainNext, g.mainPrev_val_pos (by omega)]
        rcases (show i.val = s.val * g.M ∨ i.val = (s.val + 1) * g.M - 1 by omega) with he | he
        · have hspos : 0 < s.val := by
            by_contra hs0
            have : s.val = 0 := by omega
            rw [this, zero_mul] at he; exact hiz he
          rw [he, (g.mainOff_zero_at_site s).1, (g.mainOff_zero_at_site s).2.1,
              (g.mainOff_zero_at_site s).2.2 hspos]; ring
        · have h1' : g.mainOff ((s.val + 1) * g.M - 1) = 0 := by
            rw [g.mainOff_eq_single s (by omega) (by omega)]
            exact (g.rampOff_eval s _).2.2.2.2.2.2.2 (by omega)
          have h2' : g.mainOff ((s.val + 1) * g.M - 2) = 0 := by
            rw [g.mainOff_eq_single s (by omega) (by omega)]
            exact (g.rampOff_eval s _).2.2.2.2.2.2.2 (by omega)
          have h3' : g.mainOff ((s.val + 1) * g.M) = 0 := by
            by_cases hlt : s.val + 1 < g.B
            · exact (g.mainOff_zero_at_site ⟨s.val + 1, hlt⟩).1
            · apply g.mainOff_zero_of_ge
              have : s.val + 1 = g.B := by omega
              rw [this]
          rw [he, show (s.val + 1) * g.M - 1 + 1 = (s.val + 1) * g.M by omega,
              show (s.val + 1) * g.M - 1 - 1 = (s.val + 1) * g.M - 2 by omega, h1', h2', h3']; ring

theorem mainBias_abs_le (i : Fin g.P) : |g.mainBias i| ≤ g.H := by
  by_cases hi : g.B * g.M ≤ i.val
  · rw [g.mainBias_zero_of_ge hi, abs_zero]; exact g.H_pos.le
  · push Not at hi
    let s : Fin g.B := ⟨i.val / g.M, Nat.div_lt_of_lt_mul (by rwa [mul_comm])⟩
    have hlo : s.val * g.M ≤ i.val := by
      dsimp only [s]; rw [mul_comm]; exact Nat.mul_div_le i.val g.M
    have hhi : i.val < (s.val + 1) * g.M := by
      dsimp only [s]; rw [add_mul, one_mul, mul_comm]
      have := Nat.div_add_mod i.val g.M
      have := Nat.mod_lt i.val g.M_pos
      omega
    have hbb := g.block_bias_and_off s i hlo hhi
    have hH := g.H_pos
    have hlam : 0 < g.lam := by linarith [g.lam_bounds.1, Nat.cast_nonneg (α := ℝ) g.L]
    have hlamH : g.lam ≤ g.H := by linarith [g.H_gt_Llam]
    by_cases h1 : i.val = g.gapJ s - (g.L + 1)
    · rw [(hbb.1 h1).2, abs_of_pos (by linarith)]; linarith
    by_cases h2 : i.val = g.gapJ s - 1
    · rw [(hbb.2.1 h2).2, neg_div, abs_neg, abs_of_pos (by linarith)]; linarith
    by_cases h3 : i.val = g.gapJ s
    · rw [(hbb.2.2.1 h3).2, abs_of_pos (by linarith)]; linarith
    by_cases h4 : i.val = g.gapJ s + 1
    · rw [(hbb.2.2.2.1 h4).2, abs_neg, abs_of_pos (by linarith)]; linarith
    by_cases h5 : i.val = g.gapJ s + 2
    · rw [(hbb.2.2.2.2.1 h5).2, abs_of_pos (by linarith)]; linarith
    by_cases h6 : i.val = g.gapJ s + 1 + (g.L + 1)
    · rw [(hbb.2.2.2.2.2.1 h6).2, abs_neg, abs_of_pos (by linarith)]; linarith
    rw [hbb.2.2.2.2.2.2 ⟨h1, h2, h3, h4, h5, h6⟩, abs_zero]; exact hH.le

/-- Every main-vs-main pair satisfies the two-sided strict support margin with `4 * d0` room. -/
theorem dist_main_main_support {i j : Fin g.P} (hij : i ≠ j) :
    2 * |g.mainBias i| + 4 * g.d0 ≤ g.distMod (g.mainRaw i) (g.mainRaw j) := by
  have hd := g.dist_main_main hij
  have hb := g.mainBias_abs_le i
  have hP := g.P_gt
  have hK : (g.K : ℝ) = (g.P : ℝ) + 1 := by unfold K; push_cast; ring
  have h4 := g.four_d0_lt_one
  have hH := g.H_pos
  have hBM : 0 ≤ (g.B : ℝ) * (g.M : ℝ) := by positivity
  linarith

/-- Every lap-vs-main non-coinciding pair satisfies `2*|mainBias i| + 4*d0 ≤ distMod`. -/
theorem dist_lap_main_support (s : Fin g.B) (l : Fin g.K) (i : Fin g.P)
    (hne : l.val ≠ 0 ∨ i.val ≠ s.val * g.M) :
    2 * |g.mainBias i| + 4 * g.d0 ≤ g.distMod (g.lapRaw s l) (g.mainRaw i) := by
  unfold distMod
  set k : ℤ := round ((g.lapRaw s l - g.mainRaw i) / ((g.P : ℝ) * (g.K : ℝ)))
  obtain ⟨q, hq⟩ := g.lap_minus_main_decomp s l i k
  rw [hq]
  have h4 := g.four_d0_lt_one
  have hP := g.P_gt
  have hH := g.H_pos
  have hHBM := g.H_minus_8BM_gt
  have hBM : 0 ≤ (g.B : ℝ) * (g.M : ℝ) := by positivity
  -- Case 1: i ≥ B*M
  by_cases hi : g.B * g.M ≤ i.val
  · rw [g.mainBias_zero_of_ge hi, abs_zero, mul_zero, zero_add, g.mainOff_zero_of_ge hi, sub_zero]
    have hsi : (s.val * g.M : ℕ) < i.val := by
      have : s.val * g.M < g.B * g.M := Nat.mul_lt_mul_of_pos_right s.isLt g.M_pos
      omega
    have hnz : ((s.val * g.M : ℕ) : ℤ) - (i.val : ℤ) + q * (g.P : ℤ) ≠ 0 := by
      intro h0
      have h1 : -(g.P : ℤ) < ((s.val * g.M : ℕ) : ℤ) - (i.val : ℤ) := by
        have := i.isLt; omega
      have h2 : ((s.val * g.M : ℕ) : ℤ) - (i.val : ℤ) < 0 := by omega
      have hq0 : q = 0 := by
        have : q * (g.P : ℤ) = (i.val : ℤ) - ((s.val * g.M : ℕ) : ℤ) := by omega
        nlinarith [i.isLt]
      rw [hq0, zero_mul, add_zero] at h0
      omega
    have h1 : (1 : ℝ) ≤ |((((s.val * g.M : ℕ) : ℤ) - (i.val : ℤ) + q * (g.P : ℤ) : ℤ) : ℝ)| := by
      rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hnz
    have hcast : (((s.val * g.M : ℕ) : ℤ) - (i.val : ℤ) : ℝ) + (q : ℝ) * (g.P : ℝ) =
        ((((s.val * g.M : ℕ) : ℤ) - (i.val : ℤ) + q * (g.P : ℤ) : ℤ) : ℝ) := by push_cast; ring
    rw [hcast]
    linarith
  -- Case 2: i < B*M, inside some block t
  push Not at hi
  let t : Fin g.B := ⟨i.val / g.M, Nat.div_lt_of_lt_mul (by rwa [mul_comm])⟩
  have hlo : t.val * g.M ≤ i.val := by
    dsimp only [t]; rw [mul_comm]; exact Nat.mul_div_le i.val g.M
  have hhi : i.val < (t.val + 1) * g.M := by
    dsimp only [t]; rw [add_mul, one_mul, mul_comm]
    have := Nat.div_add_mod i.val g.M
    have := Nat.mod_lt i.val g.M_pos
    omega
  have hbb := g.block_bias_and_off t i hlo hhi
  have hM := g.M_eq
  have hL := g.L_ge
  have htM : (t.val + 1) * g.M = t.val * g.M + 8 * g.L := by rw [add_mul, one_mul, hM]
  have hj : g.gapJ t = t.val * g.M + 4 * g.L := by unfold gapJ; omega
  have hlam : 0 < g.lam := by linarith [g.lam_bounds.1, Nat.cast_nonneg (α := ℝ) g.L]
  have hlamU : g.lam < (g.L : ℝ) + 1 / 4 := g.lam_bounds.2
  have hLreal : (512 : ℝ) ≤ g.L := by exact_mod_cast hL
  have hsi_le : |(((s.val * g.M : ℕ) : ℤ) - (i.val : ℤ) : ℝ)| ≤ (g.B : ℝ) * (g.M : ℝ) := by
    have hs : s.val * g.M < g.B * g.M := Nat.mul_lt_mul_of_pos_right s.isLt g.M_pos
    rw [abs_le]
    have hhs : ((s.val * g.M : ℕ) : ℝ) ≤ (g.B : ℝ) * (g.M : ℝ) := by exact_mod_cast hs.le
    have hhi' : (i.val : ℝ) ≤ (g.B : ℝ) * (g.M : ℝ) := by exact_mod_cast hi.le
    have h0s : (0 : ℝ) ≤ ((s.val * g.M : ℕ) : ℝ) := Nat.cast_nonneg _
    have h0i : (0 : ℝ) ≤ (i.val : ℝ) := Nat.cast_nonneg _
    push_cast at hhs h0s ⊢; constructor <;> linarith
  -- Subcase 2a: ramp start i = j - (L + 1)
  by_cases h1 : i.val = g.gapJ t - (g.L + 1)
  · obtain ⟨hoff, hbi⟩ := hbb.1 h1
    rw [hoff, hbi, abs_of_pos (by linarith)]
    apply g.mod_P_ge_of_shift hi (by rw [abs_zero]; exact hH.le) _ (by linarith [g.H_gt_Llam]) q
    rw [sub_zero]
    have hdist : 3 * g.L - 1 ≤ Int.natAbs (((s.val * g.M : ℕ) : ℤ) - (i.val : ℤ)) := by
      have hs_cases : s.val < t.val ∨ s.val = t.val ∨ t.val < s.val := lt_trichotomy s.val t.val
      rcases hs_cases with hlt | heq | hgt
      · have : (s.val + 1) * g.M ≤ t.val * g.M := Nat.mul_le_mul_right g.M hlt
        have : (s.val + 1) * g.M = s.val * g.M + 8 * g.L := by rw [add_mul, one_mul, hM]
        omega
      · rw [heq]; omega
      · have : (t.val + 1) * g.M ≤ s.val * g.M := Nat.mul_le_mul_right g.M hgt
        omega
    have hdist' : (3 * (g.L : ℝ) - 1) ≤ |(((s.val * g.M : ℕ) : ℤ) - (i.val : ℤ) : ℝ)| := by
      have : ((3 * g.L - 1 : ℕ) : ℝ) ≤ (Int.natAbs (((s.val * g.M : ℕ) : ℤ) - (i.val : ℤ)) : ℝ) := by
        exact_mod_cast hdist
      rw [Nat.cast_sub (by omega)] at this
      have habs : (Int.natAbs (((s.val * g.M : ℕ) : ℤ) - (i.val : ℤ)) : ℝ) =
          |(((s.val * g.M : ℕ) : ℤ) - (i.val : ℤ) : ℝ)| := by
        rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]; push_cast; rfl
      rw [habs] at this; rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] at this; linarith
    linarith
  -- Subcase 2b: left peak i = j - 1
  by_cases h2 : i.val = g.gapJ t - 1
  · obtain ⟨hoff, hbi⟩ := hbb.2.1 h2
    rw [hoff, hbi, neg_div, abs_neg, abs_of_pos (by linarith)]
    apply g.mod_P_ge_of_shift hi (by rw [abs_of_pos hH]) _ (by linarith [g.H_gt_Llam]) q
    have htri := abs_sub_abs_le_abs_sub g.H ((((s.val * g.M : ℕ) : ℤ) - (i.val : ℤ) : ℝ))
    rw [abs_of_pos hH, abs_sub_comm g.H] at htri
    linarith [g.H_gt_Llam]
  -- Subcase 2c: left gap endpoint i = j
  by_cases h3 : i.val = g.gapJ t
  · obtain ⟨hoff, hbi⟩ := hbb.2.2.1 h3
    rw [hoff, hbi, abs_of_pos (by linarith)]
    apply g.mod_P_ge_of_shift hi (by rw [abs_of_pos (by linarith)]; linarith) _ (by linarith) q
    have htri := abs_sub_abs_le_abs_sub (g.H / 4) ((((s.val * g.M : ℕ) : ℤ) - (i.val : ℤ) : ℝ))
    rw [abs_of_pos (by linarith), abs_sub_comm (g.H / 4)] at htri
    linarith
  -- Subcase 2d: right gap endpoint i = j + 1
  by_cases h4 : i.val = g.gapJ t + 1
  · obtain ⟨hoff, hbi⟩ := hbb.2.2.2.1 h4
    rw [hoff, hbi, abs_neg, abs_of_pos (by linarith)]
    apply g.mod_P_ge_of_shift hi (by rw [abs_neg, abs_of_pos (by linarith)]; linarith) _ (by linarith) q
    have htri := abs_sub_abs_le_abs_add (g.H / 4) ((((s.val * g.M : ℕ) : ℤ) - (i.val : ℤ) : ℝ))
    rw [abs_of_pos (by linarith), add_comm (g.H / 4)] at htri
    rw [sub_neg_eq_add]
    linarith
  -- Subcase 2e: right peak i = j + 2
  by_cases h5 : i.val = g.gapJ t + 2
  · obtain ⟨hoff, hbi⟩ := hbb.2.2.2.2.1 h5
    rw [hoff, hbi, abs_of_pos (by linarith)]
    apply g.mod_P_ge_of_shift hi (by rw [abs_neg, abs_of_pos hH]) _ (by linarith [g.H_gt_Llam]) q
    have htri := abs_sub_abs_le_abs_add g.H ((((s.val * g.M : ℕ) : ℤ) - (i.val : ℤ) : ℝ))
    rw [abs_of_pos hH, add_comm g.H] at htri
    rw [sub_neg_eq_add]
    linarith [g.H_gt_Llam]
  -- Subcase 2f: right ramp end i = j + 1 + (L + 1)
  by_cases h6 : i.val = g.gapJ t + 1 + (g.L + 1)
  · obtain ⟨hoff, hbi⟩ := hbb.2.2.2.2.2.1 h6
    rw [hoff, hbi, abs_neg, abs_of_pos (by linarith)]
    apply g.mod_P_ge_of_shift hi (by rw [abs_zero]; exact hH.le) _ (by linarith [g.H_gt_Llam]) q
    rw [sub_zero]
    have hdist : 3 * g.L - 2 ≤ Int.natAbs (((s.val * g.M : ℕ) : ℤ) - (i.val : ℤ)) := by
      have hs_cases : s.val < t.val ∨ s.val = t.val ∨ t.val < s.val := lt_trichotomy s.val t.val
      rcases hs_cases with hlt | heq | hgt
      · have : (s.val + 1) * g.M ≤ t.val * g.M := Nat.mul_le_mul_right g.M hlt
        have : (s.val + 1) * g.M = s.val * g.M + 8 * g.L := by rw [add_mul, one_mul, hM]
        omega
      · rw [heq]; omega
      · have : (t.val + 1) * g.M ≤ s.val * g.M := Nat.mul_le_mul_right g.M hgt
        omega
    have hdist' : (3 * (g.L : ℝ) - 2) ≤ |(((s.val * g.M : ℕ) : ℤ) - (i.val : ℤ) : ℝ)| := by
      have : ((3 * g.L - 2 : ℕ) : ℝ) ≤ (Int.natAbs (((s.val * g.M : ℕ) : ℤ) - (i.val : ℤ)) : ℝ) := by
        exact_mod_cast hdist
      rw [Nat.cast_sub (by omega)] at this
      have habs : (Int.natAbs (((s.val * g.M : ℕ) : ℤ) - (i.val : ℤ)) : ℝ) =
          |(((s.val * g.M : ℕ) : ℤ) - (i.val : ℤ) : ℝ)| := by
        rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]; push_cast; rfl
      rw [habs] at this; rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_ofNat] at this; linarith
    linarith
  -- Subcase 2g: mainBias i = 0
  rw [hbb.2.2.2.2.2.2 ⟨h1, h2, h3, h4, h5, h6⟩, abs_zero, mul_zero, zero_add]
  by_cases hoff0 : g.mainOff i.val = 0
  · rw [hoff0, sub_zero]
    -- Must be nonzero integer: either s*M ≠ i or (s*M = i and l ≠ 0, so lapRaw - mainRaw = l*P - PK*k ≠ 0)
    have hnz : ((s.val * g.M : ℕ) : ℤ) - (i.val : ℤ) + q * (g.P : ℤ) ≠ 0 := by
      intro h0
      by_cases hsi : i.val = s.val * g.M
      · have hl0 : l.val ≠ 0 := hne.resolve_right (not_not.mpr hsi)
        rw [hsi, sub_self, zero_add] at h0
        have hq0 : q = 0 := by
          have hP0 : (g.P : ℤ) ≠ 0 := by have := g.P_ge; omega
          exact (mul_eq_zero.mp h0).resolve_right hP0
        -- Directly from lapRaw - mainRaw - PK*k = l*P - PK*k = (l - K*k)*P
        have hval : g.lapRaw s l - g.mainRaw i - (g.P : ℝ) * (g.K : ℝ) * (k : ℝ) = 0 := by
          rw [hq, hoff0, hsi, hq0]; push_cast; ring
        have hval2 : g.lapRaw s l - g.mainRaw i - (g.P : ℝ) * (g.K : ℝ) * (k : ℝ) =
            (((l.val : ℤ) - (g.K : ℤ) * k : ℤ) : ℝ) * (g.P : ℝ) := by
          unfold lapRaw mainRaw; rw [hoff0, hsi]; push_cast; ring
        rw [hval2] at hval
        have hPpos : (g.P : ℝ) ≠ 0 := by exact_mod_cast (by have := g.P_ge; omega : g.P ≠ 0)
        have hlK : ((l.val : ℤ) - (g.K : ℤ) * k : ℤ) = 0 := by
          exact_mod_cast (mul_eq_zero.mp hval).resolve_right hPpos
        have hk0 : k = 0 := by
          have : (g.K : ℤ) * k = (l.val : ℤ) := by omega
          nlinarith [l.isLt]
        rw [hk0, mul_zero, sub_zero] at hlK
        exact hl0 (by omega)
      · have hq0 : q = 0 := by
          have : q * (g.P : ℤ) = (i.val : ℤ) - ((s.val * g.M : ℕ) : ℤ) := by omega
          have h1' : (i.val : ℤ) < (g.P : ℤ) := by exact_mod_cast i.isLt
          have h2' : ((s.val * g.M : ℕ) : ℤ) < (g.P : ℤ) := by exact_mod_cast g.site_lt_P s
          have h3' : (0 : ℤ) ≤ (i.val : ℤ) := Int.natCast_nonneg _
          have h4' : (0 : ℤ) ≤ ((s.val * g.M : ℕ) : ℤ) := Int.natCast_nonneg _
          nlinarith
        rw [hq0, zero_mul, add_zero] at h0
        exact hsi (by omega)
    have h1' : (1 : ℝ) ≤ |((((s.val * g.M : ℕ) : ℤ) - (i.val : ℤ) + q * (g.P : ℤ) : ℤ) : ℝ)| := by
      rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hnz
    have hcast : (((s.val * g.M : ℕ) : ℤ) - (i.val : ℤ) : ℝ) + (q : ℝ) * (g.P : ℝ) =
        ((((s.val * g.M : ℕ) : ℤ) - (i.val : ℤ) + q * (g.P : ℤ) : ℤ) : ℝ) := by push_cast; ring
    rw [hcast]
    linarith
  · -- Nonzero mainOff on linear ramp: mainOff = ± r * lam with 1 ≤ r ≤ L
    rw [g.mainOff_eq_single t hlo hhi] at hoff0 ⊢
    have hsup := g.rampOff_support hoff0
    have hMpos : (0 : ℝ) < (g.M : ℝ) + 1 := by positivity
    have h4d0 : 4 * g.d0 = 1 / ((g.M : ℝ) + 1) := by
      unfold d0; field_simp [hMpos.ne']
    rw [h4d0]
    by_cases hlt : i.val < g.gapJ t
    · have hge : g.gapJ t - g.L ≤ i.val := by
        by_contra hlt'
        push Not at hlt'
        rcases (show i.val < g.gapJ t - (g.L + 1) ∨ i.val = g.gapJ t - (g.L + 1) by omega) with hlt'' | heq
        · exact hoff0 ((g.rampOff_eval t i.val).1 hlt'')
        · exact h1 heq
      rw [(g.rampOff_eval t i.val).2.2.1 ⟨hge, hlt⟩]
      set r : ℕ := g.L + 1 - (g.gapJ t - i.val)
      have hr1 : 1 ≤ r := by dsimp only [r]; omega
      have hrL : r ≤ g.L := by dsimp only [r]; omega
      have hx0 : 0 < (r : ℝ) / ((g.M : ℝ) + 1) := div_pos (by exact_mod_cast (by omega : 0 < r)) hMpos
      have hx1 : (r : ℝ) / ((g.M : ℝ) + 1) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ hMpos (by norm_num : (0 : ℝ) < 2)]
        have : (r : ℝ) ≤ g.L := by exact_mod_cast hrL
        have : (g.M : ℝ) = 8 * (g.L : ℝ) := by exact_mod_cast hM
        linarith
      let Z : ℤ := ((s.val * g.M : ℕ) : ℤ) - (i.val : ℤ) + q * (g.P : ℤ) - (r : ℤ) * (g.L : ℤ)
      have hdecomp : (((s.val * g.M : ℕ) : ℤ) - (i.val : ℤ) : ℝ) - (r : ℝ) * g.lam + (q : ℝ) * (g.P : ℝ) =
          (Z : ℝ) - (r : ℝ) / ((g.M : ℝ) + 1) := by
        dsimp only [Z]; unfold lam; push_cast; ring
      rw [hdecomp]
      have hge1 : 1 / ((g.M : ℝ) + 1) ≤ (r : ℝ) / ((g.M : ℝ) + 1) :=
        div_le_div_of_nonneg_right (by exact_mod_cast hr1) hMpos.le
      exact hge1.trans (int_sub_frac_ge hx0 hx1).1
    · have hgt : g.gapJ t + 1 < i.val := by omega
      have hle : i.val ≤ g.gapJ t + 1 + g.L := by
        by_contra hgt'
        push Not at hgt'
        rcases (show i.val = g.gapJ t + 1 + (g.L + 1) ∨ g.gapJ t + 1 + (g.L + 1) < i.val by omega) with heq | hgt''
        · exact h6 heq
        · exact hoff0 ((g.rampOff_eval t i.val).2.2.2.2.2.2.2 hgt'')
      rw [(g.rampOff_eval t i.val).2.2.2.2.2.1 ⟨hgt, hle⟩]
      set r : ℕ := g.L + 1 - (i.val - (g.gapJ t + 1))
      have hr1 : 1 ≤ r := by dsimp only [r]; omega
      have hrL : r ≤ g.L := by dsimp only [r]; omega
      have hx0 : 0 < (r : ℝ) / ((g.M : ℝ) + 1) := div_pos (by exact_mod_cast (by omega : 0 < r)) hMpos
      have hx1 : (r : ℝ) / ((g.M : ℝ) + 1) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ hMpos (by norm_num : (0 : ℝ) < 2)]
        have : (r : ℝ) ≤ g.L := by exact_mod_cast hrL
        have : (g.M : ℝ) = 8 * (g.L : ℝ) := by exact_mod_cast hM
        linarith
      let Z : ℤ := ((s.val * g.M : ℕ) : ℤ) - (i.val : ℤ) + q * (g.P : ℤ) + (r : ℤ) * (g.L : ℤ)
      have hdecomp : (((s.val * g.M : ℕ) : ℤ) - (i.val : ℤ) : ℝ) - -((r : ℝ) * g.lam) + (q : ℝ) * (g.P : ℝ) =
          (Z : ℝ) + (r : ℝ) / ((g.M : ℝ) + 1) := by
        dsimp only [Z]; unfold lam; push_cast; ring
      rw [hdecomp]
      have hge1 : 1 / ((g.M : ℝ) + 1) ≤ (r : ℝ) / ((g.M : ℝ) + 1) :=
        div_le_div_of_nonneg_right (by exact_mod_cast hr1) hMpos.le
      exact hge1.trans (int_sub_frac_ge hx0 hx1).2

theorem dist_lap_main_ge_4d0 (s : Fin g.B) (l : Fin g.K) (i : Fin g.P)
    (hne : l.val ≠ 0 ∨ i.val ≠ s.val * g.M) :
    4 * g.d0 ≤ g.distMod (g.lapRaw s l) (g.mainRaw i) := by
  have h := g.dist_lap_main_support s l i hne
  linarith [abs_nonneg (g.mainBias i)]

/-- No lap vertex falls within 1 unit of the cleared gap `[mainRaw (gapLeft s), mainRaw (gapRight s)]`. -/
theorem gap_clear_lap (s t : Fin g.B) (l : Fin g.K) (k : ℤ) :
    g.lapRaw t l - (g.P : ℝ) * (g.K : ℝ) * (k : ℝ) ∉
      Icc (g.mainRaw (g.gapLeft s) - 1) (g.mainRaw (g.gapRight s) + 1) := by
  intro ⟨h1, h2⟩
  have hM := g.M_eq
  have hL := g.L_ge
  have hsM : (s.val + 1) * g.M = s.val * g.M + 8 * g.L := by rw [add_mul, one_mul, hM]
  have hj : g.gapJ s = s.val * g.M + 4 * g.L := by unfold gapJ; omega
  have hlo1 : s.val * g.M ≤ (g.gapLeft s).val := by change s.val * g.M ≤ g.gapJ s; omega
  have hhi1 : (g.gapLeft s).val < (s.val + 1) * g.M := by change g.gapJ s < _; omega
  have hlo2 : s.val * g.M ≤ (g.gapRight s).val := by change s.val * g.M ≤ g.gapJ s + 1; omega
  have hhi2 : (g.gapRight s).val < (s.val + 1) * g.M := by change g.gapJ s + 1 < _; omega
  have hoff1 : g.mainOff (g.gapLeft s).val = g.H / 4 :=
    ((g.block_bias_and_off s (g.gapLeft s) hlo1 hhi1).2.2.1 rfl).1
  have hoff2 : g.mainOff (g.gapRight s).val = -(g.H / 4) :=
    ((g.block_bias_and_off s (g.gapRight s) hlo2 hhi2).2.2.2.1 rfl).1
  obtain ⟨q, hq⟩ := g.lap_minus_main_decomp t l (g.gapLeft s) k
  have hK : (g.K : ℝ) = (g.P : ℝ) + 1 := by unfold K; push_cast; ring
  have hgapW : g.mainRaw (g.gapRight s) - g.mainRaw (g.gapLeft s) = (g.P : ℝ) + 1 - g.H / 2 := by
    unfold mainRaw
    rw [hoff1, hoff2]
    change ((g.gapJ s + 1 : ℕ) : ℝ) * (g.K : ℝ) + -(g.H / 4) -
        (((g.gapJ s : ℕ) : ℝ) * (g.K : ℝ) + g.H / 4) = _
    push_cast; rw [hK]; ring
  set x : ℝ := (((t.val * g.M : ℕ) : ℤ) - ((g.gapLeft s).val : ℤ) : ℝ) + (q : ℝ) * (g.P : ℝ)
  have hx_eq : g.lapRaw t l - (g.P : ℝ) * (g.K : ℝ) * (k : ℝ) - g.mainRaw (g.gapLeft s) =
      x - g.H / 4 := by
    dsimp only [x]
    rw [show g.lapRaw t l - (g.P : ℝ) * (g.K : ℝ) * (k : ℝ) - g.mainRaw (g.gapLeft s) =
        g.lapRaw t l - g.mainRaw (g.gapLeft s) - (g.P : ℝ) * (g.K : ℝ) * (k : ℝ) by ring,
      hq, hoff1]
    ring
  have hx1 : g.H / 4 - 1 ≤ x := by linarith
  have hx2 : x ≤ (g.P : ℝ) + 2 - g.H / 4 := by linarith
  have hts : |(((t.val * g.M : ℕ) : ℤ) - ((g.gapLeft s).val : ℤ) : ℝ)| ≤ (g.B : ℝ) * (g.M : ℝ) := by
    have ht : t.val * g.M < g.B * g.M := Nat.mul_lt_mul_of_pos_right t.isLt g.M_pos
    have hgj : (g.gapLeft s).val < g.B * g.M := by
      have : (s.val + 1) * g.M ≤ g.B * g.M := Nat.mul_le_mul_right g.M s.isLt
      omega
    rw [abs_le]
    have h1' : ((t.val * g.M : ℕ) : ℝ) ≤ (g.B : ℝ) * (g.M : ℝ) := by exact_mod_cast ht.le
    have h2' : ((g.gapLeft s).val : ℝ) ≤ (g.B : ℝ) * (g.M : ℝ) := by exact_mod_cast hgj.le
    have h01 : (0 : ℝ) ≤ ((t.val * g.M : ℕ) : ℝ) := Nat.cast_nonneg _
    have h02 : (0 : ℝ) ≤ ((g.gapLeft s).val : ℝ) := Nat.cast_nonneg _
    push_cast at h1' h01 ⊢; constructor <;> linarith
  have hHBM := g.H_minus_8BM_gt
  have hP0 : (0 : ℝ) < g.P := by exact_mod_cast (by have := g.P_ge; omega : 0 < g.P)
  have hts' := abs_le.mp hts
  rcases le_or_gt q 0 with hq0 | hq1
  · have hqR : (q : ℝ) ≤ 0 := by exact_mod_cast hq0
    have : (q : ℝ) * (g.P : ℝ) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hqR hP0.le
    linarith
  · have hqR : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
    have : (g.P : ℝ) ≤ (q : ℝ) * (g.P : ℝ) := by nlinarith
    linarith

/-- No other main vertex falls within 1 unit of the cleared gap `[mainRaw (gapLeft s), mainRaw (gapRight s)]`. -/
theorem gap_clear_main (s : Fin g.B) (i : Fin g.P)
    (hi1 : i ≠ g.gapLeft s) (hi2 : i ≠ g.gapRight s) (k : ℤ) :
    g.mainRaw i - (g.P : ℝ) * (g.K : ℝ) * (k : ℝ) ∉
      Icc (g.mainRaw (g.gapLeft s) - 1) (g.mainRaw (g.gapRight s) + 1) := by
  intro ⟨h1, h2⟩
  have hK : (g.K : ℝ) = (g.P : ℝ) + 1 := by unfold K; push_cast; ring
  have hP := g.P_gt
  have hH := g.H_pos
  have hBM : 0 ≤ (g.B : ℝ) * (g.M : ℝ) := by positivity
  have hM := g.M_eq
  have hL := g.L_ge
  have hsM : (s.val + 1) * g.M = s.val * g.M + 8 * g.L := by rw [add_mul, one_mul, hM]
  have hj : g.gapJ s = s.val * g.M + 4 * g.L := by unfold gapJ; omega
  have hlo1 : s.val * g.M ≤ (g.gapLeft s).val := by change s.val * g.M ≤ g.gapJ s; omega
  have hhi1 : (g.gapLeft s).val < (s.val + 1) * g.M := by change g.gapJ s < _; omega
  have hlo2 : s.val * g.M ≤ (g.gapRight s).val := by change s.val * g.M ≤ g.gapJ s + 1; omega
  have hhi2 : (g.gapRight s).val < (s.val + 1) * g.M := by change g.gapJ s + 1 < _; omega
  have hoff1 : g.mainOff (g.gapLeft s).val = g.H / 4 :=
    ((g.block_bias_and_off s (g.gapLeft s) hlo1 hhi1).2.2.1 rfl).1
  have hoff2 : g.mainOff (g.gapRight s).val = -(g.H / 4) :=
    ((g.block_bias_and_off s (g.gapRight s) hlo2 hhi2).2.2.2.1 rfl).1
  set D : ℤ := (i.val : ℤ) - ((g.gapLeft s).val : ℤ) - (g.P : ℤ) * k
  have hdiff : g.mainRaw i - (g.P : ℝ) * (g.K : ℝ) * (k : ℝ) - g.mainRaw (g.gapLeft s) =
      (D : ℝ) * (g.K : ℝ) + (g.mainOff i.val - g.H / 4) := by
    dsimp only [D]; unfold mainRaw; rw [hoff1]; push_cast; ring
  have hgapW : g.mainRaw (g.gapRight s) - g.mainRaw (g.gapLeft s) = (g.K : ℝ) - g.H / 2 := by
    unfold mainRaw; rw [hoff1, hoff2]
    change ((g.gapJ s + 1 : ℕ) : ℝ) * (g.K : ℝ) + -(g.H / 4) -
        (((g.gapJ s : ℕ) : ℝ) * (g.K : ℝ) + g.H / 4) = _
    push_cast; ring
  have hoff_le := abs_le.mp (g.mainOff_abs_le i.val)
  have hD_ne0 : D ≠ 0 := by
    intro h0
    have hk0 : k = 0 := by
      have : (g.P : ℤ) * k = (i.val : ℤ) - ((g.gapLeft s).val : ℤ) := by omega
      have h1' : (i.val : ℤ) < (g.P : ℤ) := by exact_mod_cast i.isLt
      have h2' : ((g.gapLeft s).val : ℤ) < (g.P : ℤ) := by exact_mod_cast (g.gapLeft s).isLt
      nlinarith
    dsimp only [D] at h0
    rw [hk0, mul_zero, sub_zero] at h0
    exact hi1 (Fin.ext (by omega))
  have hD_ne1 : D ≠ 1 := by
    intro h0
    have hgr : ((g.gapRight s).val : ℤ) = ((g.gapLeft s).val : ℤ) + 1 := by
      change ((g.gapJ s + 1 : ℕ) : ℤ) = ((g.gapJ s : ℕ) : ℤ) + 1; omega
    have hk0 : k = 0 := by
      have : (g.P : ℤ) * k = (i.val : ℤ) - ((g.gapRight s).val : ℤ) := by omega
      have h1' : (i.val : ℤ) < (g.P : ℤ) := by exact_mod_cast i.isLt
      have h2' : ((g.gapRight s).val : ℤ) < (g.P : ℤ) := by exact_mod_cast (g.gapRight s).isLt
      nlinarith
    dsimp only [D] at h0
    rw [hk0, mul_zero, sub_zero] at h0
    exact hi2 (Fin.ext (by omega))
  have hKpos : (0 : ℝ) < g.K := by linarith
  rcases (show D ≤ -1 ∨ 2 ≤ D by omega) with hneg | hge2
  · have hDR : (D : ℝ) ≤ -1 := by exact_mod_cast hneg
    have : (D : ℝ) * (g.K : ℝ) ≤ -(g.K : ℝ) := by nlinarith
    linarith
  · have hDR : (2 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hge2
    have : 2 * (g.K : ℝ) ≤ (D : ℝ) * (g.K : ℝ) := by nlinarith
    linarith

/-- No two distinct main edges are parallel modulo sign (endpoint angle sums distinct mod PK). -/
theorem main_edge_sum_sep {i j : Fin g.P} (hij : i ≠ j) (k : ℤ) :
    (g.mainRaw i + g.mainRaw (g.mainNext i)) - (g.mainRaw j + g.mainRaw (g.mainNext j)) ≠
      (g.P : ℝ) * (g.K : ℝ) * (k : ℝ) := by
  intro heq
  have hwrap (u : Fin g.P) :
      ∃ c : ℤ, g.mainRaw u + g.mainRaw (g.mainNext u) =
        ((2 * (u.val : ℤ) + 1 : ℤ) : ℝ) * (g.K : ℝ) + g.mainOff u.val +
          g.mainOff (g.mainNext u).val + (c : ℝ) * ((g.P : ℝ) * (g.K : ℝ)) := by
    unfold mainRaw
    by_cases hu : u.val + 1 < g.P
    · refine ⟨0, ?_⟩
      rw [g.mainNext_val_lt hu]; push_cast; ring
    · have hlast : u.val + 1 = g.P := by omega
      refine ⟨-1, ?_⟩
      rw [g.mainNext_val_last hlast]
      have : (u.val : ℝ) = (g.P : ℝ) - 1 := by
        have : (u.val : ℝ) + 1 = (g.P : ℝ) := by exact_mod_cast hlast
        linarith
      push_cast; rw [this]; ring
  obtain ⟨ci, hci⟩ := hwrap i
  obtain ⟨cj, hcj⟩ := hwrap j
  set q : ℤ := k - ci + cj
  have hdiff : ((2 * ((i.val : ℤ) - (j.val : ℤ)) - (g.P : ℤ) * q : ℤ) : ℝ) * (g.K : ℝ) =
      -(g.mainOff i.val + g.mainOff (g.mainNext i).val -
        g.mainOff j.val - g.mainOff (g.mainNext j).val) := by
    push_cast at hci hcj ⊢
    have hq : (q : ℝ) = (k : ℝ) - (ci : ℝ) + (cj : ℝ) := by dsimp only [q]; push_cast; ring
    rw [hq]
    linarith
  have hP_odd : g.P % 2 = 1 := by unfold P; omega
  have hnz : 2 * ((i.val : ℤ) - (j.val : ℤ)) - (g.P : ℤ) * q ≠ 0 := by
    intro h0
    have hmul : (g.P : ℤ) * q = 2 * ((i.val : ℤ) - (j.val : ℤ)) := by omega
    have hiP : (i.val : ℤ) < (g.P : ℤ) := by exact_mod_cast i.isLt
    have hjP : (j.val : ℤ) < (g.P : ℤ) := by exact_mod_cast j.isLt
    have hq_range : -1 ≤ q ∧ q ≤ 1 := by
      constructor <;> nlinarith
    rcases (show q = -1 ∨ q = 0 ∨ q = 1 by omega) with hq1 | hq0 | hq2
    · rw [hq1] at hmul; omega
    · rw [hq0] at hmul; exact hij (Fin.ext (by omega))
    · rw [hq2] at hmul; omega
  have h1 : (1 : ℝ) ≤ |((2 * ((i.val : ℤ) - (j.val : ℤ)) - (g.P : ℤ) * q : ℤ) : ℝ)| := by
    exact_mod_cast Int.one_le_abs hnz
  have hKpos : (0 : ℝ) ≤ g.K := Nat.cast_nonneg _
  have hL : (g.K : ℝ) ≤ |((2 * ((i.val : ℤ) - (j.val : ℤ)) - (g.P : ℤ) * q : ℤ) : ℝ) * (g.K : ℝ)| := by
    rw [abs_mul, abs_of_nonneg hKpos]; nlinarith
  rw [hdiff, abs_neg] at hL
  have hR : |g.mainOff i.val + g.mainOff (g.mainNext i).val -
      g.mainOff j.val - g.mainOff (g.mainNext j).val| ≤ 4 * g.H := by
    have h1' := abs_le.mp (g.mainOff_abs_le i.val)
    have h2' := abs_le.mp (g.mainOff_abs_le (g.mainNext i).val)
    have h3' := abs_le.mp (g.mainOff_abs_le j.val)
    have h4' := abs_le.mp (g.mainOff_abs_le (g.mainNext j).val)
    rw [abs_le]; constructor <;> linarith
  have hP := g.P_gt
  have hK : (g.K : ℝ) = (g.P : ℝ) + 1 := by unfold K; push_cast; ring
  have hH := g.H_pos
  have hBM : 0 ≤ (g.B : ℝ) * (g.M : ℝ) := by positivity
  linarith

end GridParams

section Perturbation

/-- Non-antipodal perturbation of non-base lap vertices for `g : GridParams`. -/
structure PerturbedGrid (g : GridParams) where
  pert : Fin g.B → Fin g.K → ℝ
  pert_zero : ∀ s, pert s ⟨0, by have := g.K_ge; omega⟩ = 0
  pert_bounds : ∀ s l, l.val ≠ 0 → 0 < pert s l ∧ pert s l < g.d0 / 4
  lap_main_sum_sep : ∀ s l i (k : ℤ),
    (g.lapRaw s l + pert s l + (g.lapRaw s (g.lapNext l) + pert s (g.lapNext l))) -
      (g.mainRaw i + g.mainRaw (g.mainNext i)) ≠ (g.P : ℝ) * (g.K : ℝ) * (k : ℝ)
  lap_lap_sum_sep : ∀ s l t r, (s, l) ≠ (t, r) → ∀ (k : ℤ),
    (g.lapRaw s l + pert s l + (g.lapRaw s (g.lapNext l) + pert s (g.lapNext l))) -
      (g.lapRaw t r + pert t r + (g.lapRaw t (g.lapNext r) + pert t (g.lapNext r))) ≠
      (g.P : ℝ) * (g.K : ℝ) * (k : ℝ)

private theorem finite_mod_avoid (a b c : ℝ) (PK : ℝ) (hPK : 0 < PK) (hab : a < b)
    (hb : b - a < PK) (S : Finset ℝ) :
    ∃ x ∈ Ioo a b, ∀ s ∈ S, ∀ k : ℤ, c + x - s ≠ PK * (k : ℝ) := by
  have hfin (s : ℝ) : ({x ∈ Ioo a b | ∃ k : ℤ, c + x - s = PK * (k : ℝ)}).Finite := by
    refine Set.Subsingleton.finite fun x hx y hy => ?_
    obtain ⟨hxI, kx, hkx⟩ := hx
    obtain ⟨hyI, ky, hky⟩ := hy
    have hdiff : x - y = PK * ((kx - ky : ℤ) : ℝ) := by push_cast; linarith
    have habs : |x - y| < PK := by
      rw [abs_lt]; constructor <;> linarith [hxI.1, hxI.2, hyI.1, hyI.2]
    have hkeq : kx = ky := by
      by_contra hne
      have h1 : (1 : ℝ) ≤ |((kx - ky : ℤ) : ℝ)| := by
        exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hne)
      rw [hdiff, abs_mul, abs_of_pos hPK] at habs
      nlinarith
    rw [hkeq, sub_self, Int.cast_zero, mul_zero] at hdiff
    linarith
  have hunion : (⋃ s ∈ (S : Set ℝ), {x ∈ Ioo a b | ∃ k : ℤ, c + x - s = PK * (k : ℝ)}).Finite :=
    S.finite_toSet.biUnion fun s _ => hfin s
  have hinf : (Ioo a b).Infinite := Set.Ioo_infinite hab
  obtain ⟨x, hxI, hxnot⟩ := (hinf.sdiff hunion).nonempty
  refine ⟨x, hxI, fun s hs k hk => hxnot ?_⟩
  exact Set.mem_biUnion hs ⟨hxI, k, hk⟩

/-- Step index (in `0 .. B*(K-1) - 1`) of a non-base lap vertex `(s, l)` with `1 ≤ l < K`. -/
private def nbIdx (g : GridParams) (s : Fin g.B) (l : Fin g.K) : ℕ :=
  s.val * (g.K - 1) + (l.val - 1)

/-- Step index at which lap edge `(s, l) → (s, lapNext l)` is finalized. -/
private def edgeStep (g : GridParams) (s : Fin g.B) (l : Fin g.K) : ℕ :=
  if l.val + 1 < g.K then s.val * (g.K - 1) + l.val
  else s.val * (g.K - 1) + (g.K - 2)

/-- Existence of a non-antipodal perturbation for any `g : GridParams`. -/
theorem PerturbedGrid.exists (g : GridParams) : Nonempty (PerturbedGrid g) := by
  have hKge := g.K_ge
  have hPge := g.P_ge
  have hPK : (0 : ℝ) < (g.P : ℝ) * (g.K : ℝ) := by positivity
  have hd0 := g.d0_pos
  have hd0PK : g.d0 / 4 < (g.P : ℝ) * (g.K : ℝ) := by
    have h4 := g.four_d0_lt_one
    have hP1 : (101 : ℝ) ≤ g.P := by exact_mod_cast hPge
    have hK1 : (102 : ℝ) ≤ g.K := by exact_mod_cast hKge
    nlinarith
  let edgeSum (p : Fin g.B → Fin g.K → ℝ) (s : Fin g.B) (l : Fin g.K) : ℝ :=
    g.lapRaw s l + p s l + (g.lapRaw s (g.lapNext l) + p s (g.lapNext l))
  let mainSum (i : Fin g.P) : ℝ := g.mainRaw i + g.mainRaw (g.mainNext i)
  -- Induction on n ≤ B * (K - 1) assigning pert to all non-base vertices with nbIdx < n
  have hind : ∀ n ≤ g.B * (g.K - 1),
      ∃ p : Fin g.B → Fin g.K → ℝ,
        (∀ s, p s ⟨0, by omega⟩ = 0) ∧
        (∀ s l, l.val ≠ 0 → nbIdx g s l < n → 0 < p s l ∧ p s l < g.d0 / 4) ∧
        (∀ s l, edgeStep g s l < n → ∀ i (k : ℤ),
          edgeSum p s l - mainSum i ≠ (g.P : ℝ) * (g.K : ℝ) * (k : ℝ)) ∧
        (∀ s l t r, edgeStep g s l < n → edgeStep g t r < n → (s, l) ≠ (t, r) → ∀ (k : ℤ),
          edgeSum p s l - edgeSum p t r ≠ (g.P : ℝ) * (g.K : ℝ) * (k : ℝ)) := by
    intro n hn
    induction n with
    | zero =>
      refine ⟨fun _ _ => 0, fun _ => rfl, ?_, ?_, ?_⟩
      · intro _ _ _ h; omega
      · intro _ _ h; omega
      · intro _ _ _ _ h; omega
    | succ m ih =>
      obtain ⟨p, hp0, hpb, hpm, hpl⟩ := ih (by omega)
      -- Current vertex (s0, l0) with nbIdx g s0 l0 = m
      let s0 : Fin g.B := ⟨m / (g.K - 1), Nat.div_lt_of_lt_mul (by
        rw [mul_comm]; exact Nat.lt_of_lt_of_le (Nat.lt_succ_self m) hn)⟩
      let l0 : Fin g.K := ⟨m % (g.K - 1) + 1, by
        have := Nat.mod_lt m (show 0 < g.K - 1 by omega); omega⟩
      have hm_eq : nbIdx g s0 l0 = m := by
        unfold nbIdx; dsimp only [s0, l0]
        rw [Nat.add_sub_cancel, mul_comm]
        exact Nat.div_add_mod m (g.K - 1)
      have hl0_ne : l0.val ≠ 0 := by dsimp only [l0]; omega
      let l0_prev : Fin g.K := ⟨l0.val - 1, by omega⟩
      have hl0_prev_next : g.lapNext l0_prev = l0 := by
        apply Fin.ext; unfold GridParams.lapNext; dsimp only [l0_prev]
        rw [Nat.sub_add_cancel (by omega), Nat.mod_eq_of_lt l0.isLt]
      have hnb_prev : l0_prev.val ≠ 0 → nbIdx g s0 l0_prev < m := by
        intro hpos; unfold nbIdx; dsimp only [l0_prev] at hpos ⊢; unfold nbIdx at hm_eq; omega
      have h_prev_step : edgeStep g s0 l0_prev = m := by
        unfold edgeStep; dsimp only [l0_prev]
        rw [ite_eq_left (by omega)]
        unfold nbIdx at hm_eq; exact hm_eq
      -- Finite set of forbidden values for x = p' s0 l0
      let prevEdges : Finset (Fin g.B × Fin g.K) :=
        Finset.univ.filter fun q => edgeStep g q.1 q.2 < m
      let S_main : Finset ℝ := Finset.univ.image mainSum
      let S_prev : Finset ℝ := prevEdges.image fun q => edgeSum p q.1 q.2
      let S_all : Finset ℝ := S_main ∪ S_prev
      let c1 : ℝ := g.lapRaw s0 l0_prev + p s0 l0_prev + g.lapRaw s0 l0
      let c2 : ℝ := g.lapRaw s0 l0 + g.lapRaw s0 ⟨0, by omega⟩
      -- Avoid BOTH c1 + x ≡ S_all and c2 + x ≡ S_all mod PK
      let S_forbid : Finset ℝ := S_all ∪ S_all.image (fun v => v + (c1 - c2))
      obtain ⟨x, hxI, hx_avoid⟩ := finite_mod_avoid 0 (g.d0 / 4) c1 ((g.P : ℝ) * (g.K : ℝ))
        hPK (by linarith) (by linarith) S_forbid
      let p' : Fin g.B → Fin g.K → ℝ := fun s l => if s = s0 ∧ l = l0 then x else p s l
      have hp'_eq_old (s : Fin g.B) (l : Fin g.K) (h : ¬(s = s0 ∧ l = l0)) : p' s l = p s l :=
        ite_eq_right h
      have hp'_new : p' s0 l0 = x := ite_eq_left ⟨rfl, rfl⟩
      have h_nb_eq (s : Fin g.B) (l : Fin g.K) (hl : l.val ≠ 0) :
          (s = s0 ∧ l = l0) ↔ nbIdx g s l = m := by
        constructor
        · rintro ⟨rfl, rfl⟩; exact hm_eq
        · intro heq
          unfold nbIdx at heq
          have h1 : s.val = m / (g.K - 1) := by
            have := Nat.div_eq_of_lt_le (by omega : s.val * (g.K - 1) ≤ m)
              (by rw [add_mul, one_mul]; omega : m < (s.val + 1) * (g.K - 1))
            omega
          have h2 : l.val - 1 = m % (g.K - 1) := by
            have := Nat.div_add_mod m (g.K - 1)
            rw [mul_comm, ← h1] at this
            omega
          exact ⟨Fin.ext h1, Fin.ext (by dsimp only [l0]; omega)⟩
      have h_edge_unchanged (s : Fin g.B) (l : Fin g.K) (hs : edgeStep g s l < m) :
          edgeSum p' s l = edgeSum p s l := by
        have hne1 : ¬(s = s0 ∧ l = l0) := by
          rintro ⟨rfl, rfl⟩
          unfold edgeStep at hs; unfold nbIdx at hm_eq
          split_ifs at hs <;> omega
        have hne2 : ¬(s = s0 ∧ g.lapNext l = l0) := by
          rintro ⟨rfl, hln⟩
          unfold edgeStep at hs; unfold nbIdx at hm_eq
          by_cases hlt : l.val + 1 < g.K
          · have : (g.lapNext l).val = l.val + 1 := Nat.mod_eq_of_lt hlt
            rw [hln] at this
            rw [ite_eq_left hlt] at hs; omega
          · have hlast : l.val + 1 = g.K := by omega
            have : (g.lapNext l).val = 0 := by change (l.val + 1) % g.K = 0; rw [hlast, Nat.mod_self]
            rw [hln] at this; exact hl0_ne this
        dsimp only [edgeSum]
        rw [hp'_eq_old s l hne1, hp'_eq_old s (g.lapNext l) hne2]
      have h_edge_at_m (s : Fin g.B) (l : Fin g.K) (hs : edgeStep g s l = m) :
          s = s0 ∧ (l = l0_prev ∨ (l0.val = g.K - 1 ∧ l = l0)) := by
        unfold edgeStep at hs; unfold nbIdx at hm_eq
        split_ifs at hs with hlt
        · have hs_eq : s.val = s0.val := by
            have h1 : s.val * (g.K - 1) ≤ m := by omega
            have h2 : m < (s.val + 1) * (g.K - 1) := by rw [add_mul, one_mul]; omega
            have := Nat.div_eq_of_lt_le h1 h2
            dsimp only [s0]; omega
          have hl_eq : l.val = l0_prev.val := by
            dsimp only [l0_prev]; rw [hs_eq] at hs; omega
          exact ⟨Fin.ext hs_eq, Or.inl (Fin.ext hl_eq)⟩
        · have hs_eq : s.val = s0.val := by
            have h1 : s.val * (g.K - 1) ≤ m := by omega
            have h2 : m < (s.val + 1) * (g.K - 1) := by rw [add_mul, one_mul]; omega
            have := Nat.div_eq_of_lt_le h1 h2
            dsimp only [s0]; omega
          have hl0_eq : l0.val = g.K - 1 := by rw [hs_eq] at hs; omega
          have hl_eq : l.val = l0.val := by omega
          exact ⟨Fin.ext hs_eq, Or.inr ⟨hl0_eq, Fin.ext hl_eq⟩⟩
      have h_sum_c1 : edgeSum p' s0 l0_prev = c1 + x := by
        dsimp only [edgeSum, c1]
        rw [hl0_prev_next, hp'_new, hp'_eq_old s0 l0_prev (by rintro ⟨_, h⟩; have := congrArg Fin.val h; dsimp only [l0_prev] at this; omega)]
        ring
      have h_sum_c2 (hlast : l0.val = g.K - 1) : edgeSum p' s0 l0 = c2 + x := by
        have hnxt : g.lapNext l0 = ⟨0, by omega⟩ := by
          apply Fin.ext; change (l0.val + 1) % g.K = 0
          rw [show l0.val + 1 = g.K by omega, Nat.mod_self]
        dsimp only [edgeSum, c2]
        rw [hnxt, hp'_new, hp'_eq_old s0 ⟨0, by omega⟩ (by rintro ⟨_, h⟩; have := congrArg Fin.val h; exact hl0_ne this.symm), hp0 s0]
        ring
      have h_avoid_c1 (v : ℝ) (hv : v ∈ S_all) (k : ℤ) : (c1 + x) - v ≠ (g.P : ℝ) * (g.K : ℝ) * (k : ℝ) :=
        hx_avoid v (Finset.mem_union_left _ hv) k
      have h_avoid_c2 (v : ℝ) (hv : v ∈ S_all) (k : ℤ) : (c2 + x) - v ≠ (g.P : ℝ) * (g.K : ℝ) * (k : ℝ) := by
        intro heq
        have hmem : v + (c1 - c2) ∈ S_forbid :=
          Finset.mem_union_right _ (Finset.mem_image.mpr ⟨v, hv, rfl⟩)
        exact hx_avoid (v + (c1 - c2)) hmem k (by linarith)
      -- Also c1 and c2 are never congruent mod PK (when l0.val = K - 1)
      have h_c1_ne_c2 (hlast : l0.val = g.K - 1) (k : ℤ) :
          (c1 + x) - (c2 + x) ≠ (g.P : ℝ) * (g.K : ℝ) * (k : ℝ) := by
        intro heq
        have hdiff : (c1 + x) - (c2 + x) = g.lapRaw s0 l0_prev + p s0 l0_prev - g.lapRaw s0 ⟨0, by omega⟩ := by
          dsimp only [c1, c2]; ring
        rw [hdiff] at heq
        have hraw : g.lapRaw s0 l0_prev - g.lapRaw s0 ⟨0, by omega⟩ =
            ((g.K - 2 : ℕ) : ℝ) * (g.P : ℝ) := by
          unfold GridParams.lapRaw; dsimp only [l0_prev]; rw [hlast]; simp; left; omega
        have hprev_bd : 0 < p s0 l0_prev ∧ p s0 l0_prev < g.d0 / 4 :=
          hpb s0 l0_prev (by dsimp only [l0_prev]; omega) (hnb_prev (by dsimp only [l0_prev]; omega))
        have hcast : ((g.K - 2 : ℕ) : ℝ) = (g.K : ℝ) - 2 := by rw [Nat.cast_sub (by omega)]; norm_num
        have hval : ((g.K : ℝ) - 2) * (g.P : ℝ) + p s0 l0_prev = (g.P : ℝ) * (g.K : ℝ) * (k : ℝ) := by
          have h1 : g.lapRaw s0 l0_prev - g.lapRaw s0 ⟨0, by omega⟩ + p s0 l0_prev =
              (g.P : ℝ) * (g.K : ℝ) * (k : ℝ) := by linarith
          rw [hraw, hcast] at h1; exact h1
        have h4 := g.four_d0_lt_one
        have hP1 : (101 : ℝ) ≤ g.P := by exact_mod_cast hPge
        have hK1 : (102 : ℝ) ≤ g.K := by exact_mod_cast hKge
        rcases le_or_gt k 0 with hk0 | hk1
        · have hkR : (k : ℝ) ≤ 0 := by exact_mod_cast hk0
          have : (g.P : ℝ) * (g.K : ℝ) * (k : ℝ) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hPK.le hkR
          nlinarith
        · have hkR : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
          have : (g.P : ℝ) * (g.K : ℝ) ≤ (g.P : ℝ) * (g.K : ℝ) * (k : ℝ) := by nlinarith
          nlinarith
      refine ⟨p', ?_, ?_, ?_, ?_⟩
      · intro s
        rw [hp'_eq_old s ⟨0, by omega⟩ (by rintro ⟨_, h⟩; exact hl0_ne (congrArg Fin.val h).symm)]
        exact hp0 s
      · intro s l hl hlt
        by_cases heq : nbIdx g s l = m
        · obtain ⟨rfl, rfl⟩ := (h_nb_eq s l hl).mpr heq
          rw [hp'_new]; exact hxI
        · have hlt' : nbIdx g s l < m := by omega
          rw [hp'_eq_old s l (fun h => heq ((h_nb_eq s l hl).mp h))]
          exact hpb s l hl hlt'
      · intro s l hlt i k
        by_cases hsm : edgeStep g s l < m
        · rw [h_edge_unchanged s l hsm]; exact hpm s l hsm i k
        · have heq : edgeStep g s l = m := by omega
          obtain ⟨rfl, hcases⟩ := h_edge_at_m s l heq
          have hi_mem : mainSum i ∈ S_all :=
            Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
          rcases hcases with rfl | ⟨hlast, rfl⟩
          · rw [h_sum_c1]; exact h_avoid_c1 _ hi_mem k
          · rw [h_sum_c2 hlast]; exact h_avoid_c2 _ hi_mem k
      · intro s l t r hsl htr hne k
        by_cases h1 : edgeStep g s l < m
        · by_cases h2 : edgeStep g t r < m
          · rw [h_edge_unchanged s l h1, h_edge_unchanged t r h2]
            exact hpl s l t r h1 h2 hne k
          · have h2eq : edgeStep g t r = m := by omega
            obtain ⟨rfl, hcases⟩ := h_edge_at_m t r h2eq
            rw [h_edge_unchanged s l h1]
            have hmem : edgeSum p s l ∈ S_all := Finset.mem_union_right _
              (Finset.mem_image.mpr ⟨(s, l), Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩, rfl⟩)
            intro heq
            rcases hcases with rfl | ⟨hlast, rfl⟩
            · rw [h_sum_c1] at heq
              exact h_avoid_c1 _ hmem (-k) (by push_cast; linarith)
            · rw [h_sum_c2 hlast] at heq
              exact h_avoid_c2 _ hmem (-k) (by push_cast; linarith)
        · have h1eq : edgeStep g s l = m := by omega
          obtain ⟨rfl, hcases1⟩ := h_edge_at_m s l h1eq
          by_cases h2 : edgeStep g t r < m
          · rw [h_edge_unchanged t r h2]
            have hmem : edgeSum p t r ∈ S_all := Finset.mem_union_right _
              (Finset.mem_image.mpr ⟨(t, r), Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩, rfl⟩)
            rcases hcases1 with rfl | ⟨hlast, rfl⟩
            · rw [h_sum_c1]; exact h_avoid_c1 _ hmem k
            · rw [h_sum_c2 hlast]; exact h_avoid_c2 _ hmem k
          · have h2eq : edgeStep g t r = m := by omega
            obtain ⟨rfl, hcases2⟩ := h_edge_at_m t r h2eq
            rcases hcases1 with rfl | ⟨hlast1, rfl⟩ <;> rcases hcases2 with rfl | ⟨hlast2, rfl⟩
            · exact (hne rfl).elim
            · rw [h_sum_c1, h_sum_c2 hlast2]; exact h_c1_ne_c2 hlast2 k
            · rw [h_sum_c2 hlast1, h_sum_c1]
              intro heq; exact h_c1_ne_c2 hlast1 (-k) (by push_cast; linarith)
            · exact (hne rfl).elim
  obtain ⟨p, hp0, hpb, hpm, hpl⟩ := hind (g.B * (g.K - 1)) le_rfl
  have hall_nb (s : Fin g.B) (l : Fin g.K) (hl : l.val ≠ 0) : nbIdx g s l < g.B * (g.K - 1) := by
    unfold nbIdx
    have h1 : (s.val + 1) * (g.K - 1) ≤ g.B * (g.K - 1) := Nat.mul_le_mul_right _ s.isLt
    rw [add_mul, one_mul] at h1
    omega
  have hall_edge (s : Fin g.B) (l : Fin g.K) : edgeStep g s l < g.B * (g.K - 1) := by
    unfold edgeStep
    have h1 : (s.val + 1) * (g.K - 1) ≤ g.B * (g.K - 1) := Nat.mul_le_mul_right _ s.isLt
    rw [add_mul, one_mul] at h1
    split_ifs <;> omega
  exact ⟨{
    pert := p
    pert_zero := hp0
    pert_bounds := fun s l hl => hpb s l hl (hall_nb s l hl)
    lap_main_sum_sep := fun s l i k => hpm s l (hall_edge s l) i k
    lap_lap_sum_sep := fun s l t r hne k => hpl s l t r (hall_edge s l) (hall_edge t r) hne k
  }⟩

end Perturbation

section PerturbedGeometry

variable {g : GridParams} (pg : PerturbedGrid g)

def PerturbedGrid.mainAng (_ : PerturbedGrid g) (i : Fin g.P) : ℝ := g.mainRaw i * g.unit
def PerturbedGrid.lapRawPert (s : Fin g.B) (l : Fin g.K) : ℝ := g.lapRaw s l + pg.pert s l
def PerturbedGrid.lapAng (s : Fin g.B) (l : Fin g.K) : ℝ := pg.lapRawPert s l * g.unit

theorem PerturbedGrid.pert_abs_lt (s : Fin g.B) (l : Fin g.K) : |pg.pert s l| < g.d0 / 4 := by
  by_cases hl : l.val = 0
  · have : l = ⟨0, by have := g.K_ge; omega⟩ := Fin.ext hl
    rw [this, pg.pert_zero, abs_zero]
    linarith [g.d0_pos]
  · obtain ⟨h1, h2⟩ := pg.pert_bounds s l hl
    rwa [abs_of_pos h1]

theorem PerturbedGrid.lapRawPert_zero (s : Fin g.B) :
    pg.lapRawPert s ⟨0, by have := g.K_ge; omega⟩ = g.mainRaw (g.siteIdx s) := by
  unfold PerturbedGrid.lapRawPert GridParams.lapRaw GridParams.mainRaw GridParams.siteIdx
  rw [pg.pert_zero s, (g.mainOff_zero_at_site s).1]
  simp

theorem PerturbedGrid.lapAng_zero (s : Fin g.B) :
    pg.lapAng s ⟨0, by have := g.K_ge; omega⟩ = pg.mainAng (g.siteIdx s) := by
  unfold PerturbedGrid.lapAng PerturbedGrid.mainAng
  rw [pg.lapRawPert_zero s]

/-- Perturbed lap arc length (in `unit`s) from `l` to `lapNext l`. -/
def PerturbedGrid.lapArc (s : Fin g.B) (l : Fin g.K) : ℝ :=
  (g.P : ℝ) + pg.pert s (g.lapNext l) - pg.pert s l

/-- Perturbed lap normal bias (in `unit`s) at non-base vertex `(s, l)`. -/
def PerturbedGrid.lapBias (s : Fin g.B) (l : Fin g.K) : ℝ :=
  (pg.lapArc s l - pg.lapArc s (g.lapPrev l)) / 4

/-- Three base biases (entry, ordinary, exit) in `unit`s at site `s`. -/
def PerturbedGrid.entryBias (s : Fin g.B) : ℝ :=
  (pg.lapArc s ⟨0, by have := g.K_ge; omega⟩ - (g.K : ℝ)) / 4

def PerturbedGrid.ordBias (s : Fin g.B) : ℝ :=
  pg.lapBias s ⟨0, by have := g.K_ge; omega⟩

def PerturbedGrid.exitBias (s : Fin g.B) : ℝ :=
  ((g.K : ℝ) - pg.lapArc s ⟨g.K - 1, by have := g.K_ge; omega⟩) / 4

theorem PerturbedGrid.lapBias_abs_lt (s : Fin g.B) (l : Fin g.K) :
    |pg.lapBias s l| < g.d0 / 4 := by
  unfold PerturbedGrid.lapBias PerturbedGrid.lapArc
  have hln : g.lapNext (g.lapPrev l) = l := by
    apply Fin.ext
    have hK := g.K_ge
    by_cases hl : l.val = 0
    · change ((l.val + g.K - 1) % g.K + 1) % g.K = l.val
      have h1 : (g.K - 1) % g.K = g.K - 1 := Nat.mod_eq_of_lt (by omega)
      rw [hl, zero_add, h1, show g.K - 1 + 1 = g.K by omega, Nat.mod_self]
    · change ((l.val + g.K - 1) % g.K + 1) % g.K = l.val
      have h1 : l.val + g.K - 1 = (l.val - 1) + g.K := by omega
      have hlt : l.val - 1 < g.K := by omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hlt, Nat.sub_add_cancel (by omega),
          Nat.mod_eq_of_lt l.isLt]
  rw [hln]
  have h1 := abs_lt.mp (pg.pert_abs_lt s (g.lapNext l))
  have h2 := abs_lt.mp (pg.pert_abs_lt s l)
  have h3 := abs_lt.mp (pg.pert_abs_lt s (g.lapPrev l))
  rw [abs_lt]; constructor <;> linarith

theorem PerturbedGrid.base_biases_order (s : Fin g.B) :
    -1 / 4 < pg.entryBias s ∧ pg.entryBias s < -1 / 8 ∧
    0 < pg.ordBias s ∧ pg.ordBias s < 1 / 8 ∧
    1 / 4 < pg.exitBias s ∧ pg.exitBias s < 3 / 8 := by
  have hK := g.K_ge
  have hKe : (g.K : ℝ) = (g.P : ℝ) + 1 := by unfold GridParams.K; push_cast; ring
  have h01 : g.lapNext ⟨0, by omega⟩ = ⟨1, by omega⟩ := by
    apply Fin.ext; change (0 + 1) % g.K = 1; exact Nat.mod_eq_of_lt (by omega)
  have h0p : g.lapPrev ⟨0, by omega⟩ = ⟨g.K - 1, by omega⟩ := by
    apply Fin.ext; change (0 + g.K - 1) % g.K = g.K - 1
    rw [zero_add]; exact Nat.mod_eq_of_lt (by omega)
  have hlast : g.lapNext ⟨g.K - 1, by omega⟩ = ⟨0, by omega⟩ := by
    apply Fin.ext; change (g.K - 1 + 1) % g.K = 0
    rw [Nat.sub_add_cancel (by omega), Nat.mod_self]
  have hp1 := pg.pert_bounds s ⟨1, by omega⟩ (by simp)
  have hpL := pg.pert_bounds s ⟨g.K - 1, by omega⟩ (by simp; omega)
  have h4 := g.four_d0_lt_one
  have he : pg.entryBias s = (-1 + pg.pert s ⟨1, by omega⟩) / 4 := by
    unfold PerturbedGrid.entryBias PerturbedGrid.lapArc
    rw [h01, pg.pert_zero s, hKe]; ring
  have ho : pg.ordBias s = (pg.pert s ⟨1, by omega⟩ + pg.pert s ⟨g.K - 1, by omega⟩) / 4 := by
    unfold PerturbedGrid.ordBias PerturbedGrid.lapBias PerturbedGrid.lapArc
    rw [h01, h0p, hlast, pg.pert_zero s]; ring
  have hx : pg.exitBias s = (1 + pg.pert s ⟨g.K - 1, by omega⟩) / 4 := by
    unfold PerturbedGrid.exitBias PerturbedGrid.lapArc
    rw [hlast, pg.pert_zero s, hKe]; ring
  rw [he, ho, hx]
  refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩

/-- Perturbed angular distance separation for all vertex pairs. -/
theorem GridParams.distMod_perturb (g : GridParams) {x y dx dy r : ℝ}
    (hr : r + |dx| + |dy| < g.distMod x y) :
    r < g.distMod (x + dx) (y + dy) := by
  unfold GridParams.distMod at hr ⊢
  set PK : ℝ := (g.P : ℝ) * (g.K : ℝ)
  set k : ℤ := round ((x + dx - (y + dy)) / PK)
  have hle : g.distMod x y ≤ |x - y - PK * (k : ℝ)| := g.distMod_le_shift x y k
  unfold GridParams.distMod at hle
  have htri : |x - y - PK * (k : ℝ)| ≤ |x + dx - (y + dy) - PK * (k : ℝ)| + |dx| + |dy| := by
    have h1 : x - y - PK * (k : ℝ) = (x + dx - (y + dy) - PK * (k : ℝ)) + (dy - dx) := by ring
    rw [h1]
    linarith [abs_add_le (x + dx - (y + dy) - PK * (k : ℝ)) (dy - dx), abs_sub dy dx]
  linarith

section Vectors

variable {m : ℕ} [NeZero m]

def PerturbedGrid.mainPt (pg : PerturbedGrid g) (i : Fin g.P) : E m := dir2 (pg.mainAng i)
def PerturbedGrid.lapPt (pg : PerturbedGrid g) (s : Fin g.B) (l : Fin g.K) : E m := dir2 (pg.lapAng s l)

def PerturbedGrid.mainNormal (_ : PerturbedGrid g) (i : Fin g.P) : E m :=
  dir2 ((g.mainRaw i + g.mainBias i) * g.unit)

def PerturbedGrid.lapNormal (pg : PerturbedGrid g) (s : Fin g.B) (l : Fin g.K) : E m :=
  dir2 ((pg.lapRawPert s l + pg.lapBias s l) * g.unit)

def PerturbedGrid.entryNormal (pg : PerturbedGrid g) (s : Fin g.B) : E m :=
  dir2 ((g.mainRaw (g.siteIdx s) + pg.entryBias s) * g.unit)

def PerturbedGrid.ordNormal (pg : PerturbedGrid g) (s : Fin g.B) : E m :=
  dir2 ((g.mainRaw (g.siteIdx s) + pg.ordBias s) * g.unit)

def PerturbedGrid.exitNormal (pg : PerturbedGrid g) (s : Fin g.B) : E m :=
  dir2 ((g.mainRaw (g.siteIdx s) + pg.exitBias s) * g.unit)

def PerturbedGrid.gapNormal (pg : PerturbedGrid g) (s : Fin g.B) : E m :=
  dir2 ((pg.mainAng (g.gapLeft s) + pg.mainAng (g.gapRight s)) / 2)

def PerturbedGrid.mainDir (pg : PerturbedGrid g) (i : Fin g.P) : E m :=
  left2 ((pg.mainAng i + (if i.val + 1 < g.P then pg.mainAng (g.mainNext i)
    else pg.mainAng (g.mainNext i) + 2 * π)) / 2)

def PerturbedGrid.lapDir (pg : PerturbedGrid g) (s : Fin g.B) (l : Fin g.K) : E m :=
  left2 ((pg.lapAng s l + (if l.val + 1 < g.K then pg.lapAng s (g.lapNext l)
    else pg.lapAng s (g.lapNext l) + 2 * π)) / 2)

theorem PerturbedGrid.main_support_main {i j : Fin g.P} (hij : i ≠ j) :
    inner ℝ (pg.mainNormal (m := m) i) (pg.mainPt j - pg.mainPt i) < 0 := by
  unfold PerturbedGrid.mainNormal PerturbedGrid.mainPt PerturbedGrid.mainAng
  rw [add_mul]
  apply circle_support_two_sided
  intro k
  rw [abs_mul, abs_of_pos g.unit_pos, ← mul_assoc]
  have h1 : 2 * |g.mainBias i| < g.distMod (g.mainRaw j) (g.mainRaw i) := by
    have hd := g.dist_main_main_support hij
    have hsym : g.distMod (g.mainRaw j) (g.mainRaw i) = g.distMod (g.mainRaw i) (g.mainRaw j) := by
      unfold GridParams.distMod
      have h1' := g.distMod_le_shift (g.mainRaw j) (g.mainRaw i)
        (-round ((g.mainRaw i - g.mainRaw j) / ((g.P : ℝ) * (g.K : ℝ))))
      have h2' := g.distMod_le_shift (g.mainRaw i) (g.mainRaw j)
        (-round ((g.mainRaw j - g.mainRaw i) / ((g.P : ℝ) * (g.K : ℝ))))
      have ha (x y : ℝ) (r : ℤ) : |x - y - (g.P : ℝ) * (g.K : ℝ) * ((-r : ℤ) : ℝ)| =
          |y - x - (g.P : ℝ) * (g.K : ℝ) * (r : ℝ)| := by
        rw [← abs_neg]; congr 1; push_cast; ring
      rw [ha] at h1' h2'
      unfold GridParams.distMod at h1' h2'
      linarith
    rw [hsym]; linarith [g.d0_pos]
  exact g.unit_shift_bound h1 k

theorem PerturbedGrid.main_support_lap (i : Fin g.P) (s : Fin g.B) (l : Fin g.K)
    (hne : l.val ≠ 0 ∨ i.val ≠ s.val * g.M) :
    inner ℝ (pg.mainNormal (m := m) i) (pg.lapPt s l - pg.mainPt i) < 0 := by
  unfold PerturbedGrid.mainNormal PerturbedGrid.lapPt PerturbedGrid.mainPt
    PerturbedGrid.lapAng PerturbedGrid.mainAng
  rw [add_mul]
  apply circle_support_two_sided
  intro k
  rw [abs_mul, abs_of_pos g.unit_pos, ← mul_assoc]
  have h1 : 2 * |g.mainBias i| < g.distMod (pg.lapRawPert s l) (g.mainRaw i) := by
    have hd := g.dist_lap_main_support s l i hne
    have hp := pg.pert_abs_lt s l
    have h2 : 2 * |g.mainBias i| + |pg.pert s l| + |(0 : ℝ)| < g.distMod (g.lapRaw s l) (g.mainRaw i) := by
      rw [abs_zero]; linarith [g.d0_pos]
    simpa [PerturbedGrid.lapRawPert] using g.distMod_perturb h2
  exact g.unit_shift_bound h1 k

theorem PerturbedGrid.main_support_zero (i : Fin g.P) :
    inner ℝ (pg.mainNormal (m := m) i) (0 - pg.mainPt i) < 0 := by
  unfold PerturbedGrid.mainNormal PerturbedGrid.mainPt PerturbedGrid.mainAng
  rw [add_mul]
  apply circle_origin_support
  rw [abs_mul, abs_of_pos g.unit_pos]
  unfold GridParams.unit
  have hb := g.mainBias_abs_le i
  have hP := g.P_gt
  have hK : (g.K : ℝ) = (g.P : ℝ) + 1 := by unfold GridParams.K; push_cast; ring
  have hH := g.H_pos
  have hBM : 0 ≤ (g.B : ℝ) * (g.M : ℝ) := by positivity
  have hP1 : (101 : ℝ) ≤ g.P := by exact_mod_cast g.P_ge
  have hK1 : (102 : ℝ) ≤ g.K := by exact_mod_cast g.K_ge
  have hPK : (0 : ℝ) < (g.P : ℝ) * (g.K : ℝ) := by nlinarith
  have hlt8 : 8 * |g.mainBias i| < (g.P : ℝ) * (g.K : ℝ) := by nlinarith
  rw [mul_div_assoc', div_lt_div_iff₀ hPK (by norm_num : (0 : ℝ) < 4)]
  nlinarith [pi_pos]

theorem PerturbedGrid.lap_support_main (s : Fin g.B) (l : Fin g.K) (hl : l.val ≠ 0) (i : Fin g.P) :
    inner ℝ (pg.lapNormal (m := m) s l) (pg.mainPt i - pg.lapPt s l) < 0 := by
  unfold PerturbedGrid.lapNormal PerturbedGrid.mainPt PerturbedGrid.lapPt
    PerturbedGrid.mainAng PerturbedGrid.lapAng
  rw [add_mul]
  apply circle_support_two_sided
  intro k
  rw [abs_mul, abs_of_pos g.unit_pos, ← mul_assoc]
  have h1 : 2 * |pg.lapBias s l| < g.distMod (g.mainRaw i) (pg.lapRawPert s l) := by
    have hd := g.dist_lap_main_ge_4d0 s l i (Or.inl hl)
    have hsym : g.distMod (g.mainRaw i) (g.lapRaw s l) = g.distMod (g.lapRaw s l) (g.mainRaw i) := by
      unfold GridParams.distMod
      have h1' := g.distMod_le_shift (g.mainRaw i) (g.lapRaw s l)
        (-round ((g.lapRaw s l - g.mainRaw i) / ((g.P : ℝ) * (g.K : ℝ))))
      have h2' := g.distMod_le_shift (g.lapRaw s l) (g.mainRaw i)
        (-round ((g.mainRaw i - g.lapRaw s l) / ((g.P : ℝ) * (g.K : ℝ))))
      have ha (x y : ℝ) (r : ℤ) : |x - y - (g.P : ℝ) * (g.K : ℝ) * ((-r : ℤ) : ℝ)| =
          |y - x - (g.P : ℝ) * (g.K : ℝ) * (r : ℝ)| := by
        rw [← abs_neg]; congr 1; push_cast; ring
      rw [ha] at h1' h2'
      unfold GridParams.distMod at h1' h2'
      linarith
    have hb := pg.lapBias_abs_lt s l
    have hp := pg.pert_abs_lt s l
    have h2 : 2 * |pg.lapBias s l| + |(0 : ℝ)| + |pg.pert s l| <
        g.distMod (g.mainRaw i) (g.lapRaw s l) := by
      rw [hsym, abs_zero]; linarith [g.d0_pos]
    simpa [PerturbedGrid.lapRawPert] using g.distMod_perturb h2
  exact g.unit_shift_bound h1 k

theorem PerturbedGrid.lap_support_lap (s : Fin g.B) (l : Fin g.K) (t : Fin g.B) (r : Fin g.K)
    (hne : (s, l) ≠ (t, r)) :
    inner ℝ (pg.lapNormal (m := m) s l) (pg.lapPt t r - pg.lapPt s l) < 0 := by
  unfold PerturbedGrid.lapNormal PerturbedGrid.lapPt PerturbedGrid.lapAng
  rw [add_mul]
  apply circle_support_two_sided
  intro k
  rw [abs_mul, abs_of_pos g.unit_pos, ← mul_assoc]
  have h1 : 2 * |pg.lapBias s l| < g.distMod (pg.lapRawPert t r) (pg.lapRawPert s l) := by
    have hd := g.dist_lap_lap (Ne.symm hne)
    have hb := pg.lapBias_abs_lt s l
    have hp1 := pg.pert_abs_lt t r
    have hp2 := pg.pert_abs_lt s l
    have h4 := g.four_d0_lt_one
    have hM : (4096 : ℝ) ≤ g.M := by exact_mod_cast g.M_ge
    have h2 : 2 * |pg.lapBias s l| + |pg.pert t r| + |pg.pert s l| <
        g.distMod (g.lapRaw t r) (g.lapRaw s l) := by linarith [g.d0_pos]
    exact g.distMod_perturb h2
  exact g.unit_shift_bound h1 k

theorem PerturbedGrid.lap_support_zero (s : Fin g.B) (l : Fin g.K) :
    inner ℝ (pg.lapNormal (m := m) s l) (0 - pg.lapPt s l) < 0 := by
  unfold PerturbedGrid.lapNormal PerturbedGrid.lapPt PerturbedGrid.lapAng
  rw [add_mul]
  apply circle_origin_support
  rw [abs_mul, abs_of_pos g.unit_pos]
  unfold GridParams.unit
  have hb := pg.lapBias_abs_lt s l
  have h4 := g.four_d0_lt_one
  have hP1 : (101 : ℝ) ≤ g.P := by exact_mod_cast g.P_ge
  have hK1 : (102 : ℝ) ≤ g.K := by exact_mod_cast g.K_ge
  have hPK : (0 : ℝ) < (g.P : ℝ) * (g.K : ℝ) := by nlinarith
  have hlt8 : 8 * |pg.lapBias s l| < (g.P : ℝ) * (g.K : ℝ) := by nlinarith [g.d0_pos]
  rw [mul_div_assoc', div_lt_div_iff₀ hPK (by norm_num : (0 : ℝ) < 4)]
  nlinarith [pi_pos]

/-- Generic support for any base normal with `|bias| < 1/2` at site `s`. -/
theorem PerturbedGrid.base_bias_support (s : Fin g.B) {b : ℝ} (hb : |b| < 1 / 2) :
    let n : E m := dir2 ((g.mainRaw (g.siteIdx s) + b) * g.unit)
    (∀ i : Fin g.P, i ≠ g.siteIdx s → inner ℝ n (pg.mainPt i - pg.mainPt (g.siteIdx s)) < 0) ∧
    (∀ t : Fin g.B, ∀ l : Fin g.K, (t, l) ≠ (s, ⟨0, by have := g.K_ge; omega⟩) →
      inner ℝ n (pg.lapPt t l - pg.mainPt (g.siteIdx s)) < 0) ∧
    inner ℝ n (0 - pg.mainPt (g.siteIdx s)) < 0 := by
  intro n
  have hP := g.P_gt
  have hK : (g.K : ℝ) = (g.P : ℝ) + 1 := by unfold GridParams.K; push_cast; ring
  have hH := g.H_pos
  have hBM : 0 ≤ (g.B : ℝ) * (g.M : ℝ) := by positivity
  have h4 := g.four_d0_lt_one
  have hM : (4096 : ℝ) ≤ g.M := by exact_mod_cast g.M_ge
  refine ⟨?_, ?_, ?_⟩
  · intro i hi
    unfold PerturbedGrid.mainPt PerturbedGrid.mainAng
    dsimp only [n]; rw [add_mul]
    apply circle_support_two_sided
    intro k
    rw [abs_mul, abs_of_pos g.unit_pos, ← mul_assoc]
    have hd := g.dist_main_main hi
    have hlt : 2 * |b| < g.distMod (g.mainRaw i) (g.mainRaw (g.siteIdx s)) := by
      have hH1 : (10000 : ℝ) < g.H := by linarith [g.H_minus_8BM_gt]
      linarith
    exact g.unit_shift_bound hlt k
  · intro t l hne
    unfold PerturbedGrid.lapPt PerturbedGrid.mainPt PerturbedGrid.lapAng PerturbedGrid.mainAng
    dsimp only [n]; rw [add_mul]
    apply circle_support_two_sided
    intro k
    rw [abs_mul, abs_of_pos g.unit_pos, ← mul_assoc]
    have hd := g.dist_lap_lap hne
    have h0 : g.mainRaw (g.siteIdx s) = g.lapRaw s ⟨0, by have := g.K_ge; omega⟩ := by
      rw [← pg.lapRawPert_zero s, PerturbedGrid.lapRawPert, pg.pert_zero s, add_zero]
    have hp := pg.pert_abs_lt t l
    have hlt : 2 * |b| < g.distMod (pg.lapRawPert t l) (g.mainRaw (g.siteIdx s)) := by
      rw [h0]
      have h2 : 2 * |b| + |pg.pert t l| + |(0 : ℝ)| <
          g.distMod (g.lapRaw t l) (g.lapRaw s ⟨0, by have := g.K_ge; omega⟩) := by
        rw [abs_zero]; linarith
      simpa [PerturbedGrid.lapRawPert] using g.distMod_perturb h2
    exact g.unit_shift_bound hlt k
  · unfold PerturbedGrid.mainPt PerturbedGrid.mainAng
    dsimp only [n]; rw [add_mul]
    apply circle_origin_support
    rw [abs_mul, abs_of_pos g.unit_pos]
    unfold GridParams.unit
    have hP1 : (101 : ℝ) ≤ g.P := by exact_mod_cast g.P_ge
    have hK1 : (102 : ℝ) ≤ g.K := by exact_mod_cast g.K_ge
    have hPK : (0 : ℝ) < (g.P : ℝ) * (g.K : ℝ) := by nlinarith
    have hlt8 : 8 * |b| < (g.P : ℝ) * (g.K : ℝ) := by nlinarith
    rw [mul_div_assoc', div_lt_div_iff₀ hPK (by norm_num : (0 : ℝ) < 4)]
    nlinarith [pi_pos]

/-- Cleared gap chord normal strictly supports all other main vertices, all lap vertices, and `0`. -/
theorem PerturbedGrid.gap_support (s : Fin g.B) :
    (∀ i : Fin g.P, i ≠ g.gapLeft s → i ≠ g.gapRight s →
      inner ℝ (pg.gapNormal (m := m) s) (pg.mainPt i - pg.mainPt (g.gapLeft s)) < 0) ∧
    (∀ t : Fin g.B, ∀ l : Fin g.K,
      inner ℝ (pg.gapNormal (m := m) s) (pg.lapPt t l - pg.mainPt (g.gapLeft s)) < 0) ∧
    inner ℝ (pg.gapNormal (m := m) s) (0 - pg.mainPt (g.gapLeft s)) < 0 := by
  have hM := g.M_eq
  have hL := g.L_ge
  have hsM : (s.val + 1) * g.M = s.val * g.M + 8 * g.L := by rw [add_mul, one_mul, hM]
  have hj : g.gapJ s = s.val * g.M + 4 * g.L := by unfold GridParams.gapJ; omega
  have hlo1 : s.val * g.M ≤ (g.gapLeft s).val := by change s.val * g.M ≤ g.gapJ s; omega
  have hhi1 : (g.gapLeft s).val < (s.val + 1) * g.M := by change g.gapJ s < _; omega
  have hlo2 : s.val * g.M ≤ (g.gapRight s).val := by change s.val * g.M ≤ g.gapJ s + 1; omega
  have hhi2 : (g.gapRight s).val < (s.val + 1) * g.M := by change g.gapJ s + 1 < _; omega
  have hoff1 : g.mainOff (g.gapLeft s).val = g.H / 4 :=
    ((g.block_bias_and_off s (g.gapLeft s) hlo1 hhi1).2.2.1 rfl).1
  have hoff2 : g.mainOff (g.gapRight s).val = -(g.H / 4) :=
    ((g.block_bias_and_off s (g.gapRight s) hlo2 hhi2).2.2.2.1 rfl).1
  have hgapW : g.mainRaw (g.gapRight s) - g.mainRaw (g.gapLeft s) = (g.K : ℝ) - g.H / 2 := by
    unfold GridParams.mainRaw; rw [hoff1, hoff2]
    change ((g.gapJ s + 1 : ℕ) : ℝ) * (g.K : ℝ) + -(g.H / 4) -
        (((g.gapJ s : ℕ) : ℝ) * (g.K : ℝ) + g.H / 4) = _
    push_cast; ring
  have hPK : (g.P : ℝ) * (g.K : ℝ) * g.unit = 2 * π := by
    unfold GridParams.unit
    have hP0 : (g.P : ℝ) ≠ 0 := by exact_mod_cast (by have := g.P_ge; omega : g.P ≠ 0)
    have hK0 : (g.K : ℝ) ≠ 0 := by exact_mod_cast (by have := g.K_ge; omega : g.K ≠ 0)
    field_simp [hP0, hK0]
  have hP := g.P_gt
  have hK : (g.K : ℝ) = (g.P : ℝ) + 1 := by unfold GridParams.K; push_cast; ring
  have hH := g.H_pos
  have hBM : 0 ≤ (g.B : ℝ) * (g.M : ℝ) := by positivity
  have hW_pos : 0 < pg.mainAng (g.gapRight s) - pg.mainAng (g.gapLeft s) := by
    unfold PerturbedGrid.mainAng
    rw [← sub_mul, hgapW]
    exact mul_pos (by linarith) g.unit_pos
  have hW_lt : pg.mainAng (g.gapRight s) - pg.mainAng (g.gapLeft s) < π / 2 := by
    unfold PerturbedGrid.mainAng
    rw [← sub_mul, hgapW]
    have hP1 : (101 : ℝ) ≤ g.P := by exact_mod_cast g.P_ge
    have hKpos : (0 : ℝ) < g.K := by linarith
    have : ((g.K : ℝ) - g.H / 2) * g.unit < ((g.P : ℝ) * (g.K : ℝ) / 4) * g.unit := by
      apply mul_lt_mul_of_pos_right _ g.unit_pos
      nlinarith
    linarith [hPK]
  refine ⟨?_, ?_, ?_⟩
  · intro i hi1 hi2
    unfold PerturbedGrid.gapNormal PerturbedGrid.mainPt
    apply circle_chord_support hW_pos (by linarith [pi_pos])
    intro k hmem
    apply g.gap_clear_main s i hi1 hi2 k
    have hmul : (g.mainRaw i - (g.P : ℝ) * (g.K : ℝ) * (k : ℝ)) * g.unit =
        pg.mainAng i - 2 * π * (k : ℝ) := by
      unfold PerturbedGrid.mainAng
      calc (g.mainRaw i - (g.P : ℝ) * (g.K : ℝ) * (k : ℝ)) * g.unit
          = g.mainRaw i * g.unit - ((g.P : ℝ) * (g.K : ℝ) * g.unit) * (k : ℝ) := by ring
        _ = g.mainRaw i * g.unit - 2 * π * (k : ℝ) := by rw [hPK]
    have h1 : g.mainRaw (g.gapLeft s) ≤ g.mainRaw i - (g.P : ℝ) * (g.K : ℝ) * (k : ℝ) := by
      have := hmem.1; rw [← hmul] at this; unfold PerturbedGrid.mainAng at this
      exact le_of_mul_le_mul_right this g.unit_pos
    have h2 : g.mainRaw i - (g.P : ℝ) * (g.K : ℝ) * (k : ℝ) ≤ g.mainRaw (g.gapRight s) := by
      have := hmem.2; rw [← hmul] at this; unfold PerturbedGrid.mainAng at this
      exact le_of_mul_le_mul_right this g.unit_pos
    exact ⟨by linarith, by linarith⟩
  · intro t l
    unfold PerturbedGrid.gapNormal PerturbedGrid.lapPt PerturbedGrid.mainPt
    apply circle_chord_support hW_pos (by linarith [pi_pos])
    intro k hmem
    apply g.gap_clear_lap s t l k
    have hmul : (pg.lapRawPert t l - (g.P : ℝ) * (g.K : ℝ) * (k : ℝ)) * g.unit =
        pg.lapAng t l - 2 * π * (k : ℝ) := by
      unfold PerturbedGrid.lapAng
      calc (pg.lapRawPert t l - (g.P : ℝ) * (g.K : ℝ) * (k : ℝ)) * g.unit
          = pg.lapRawPert t l * g.unit - ((g.P : ℝ) * (g.K : ℝ) * g.unit) * (k : ℝ) := by ring
        _ = pg.lapRawPert t l * g.unit - 2 * π * (k : ℝ) := by rw [hPK]
    have h1 : g.mainRaw (g.gapLeft s) ≤ pg.lapRawPert t l - (g.P : ℝ) * (g.K : ℝ) * (k : ℝ) := by
      have := hmem.1; unfold PerturbedGrid.mainAng at this; rw [← hmul] at this
      exact le_of_mul_le_mul_right this g.unit_pos
    have h2 : pg.lapRawPert t l - (g.P : ℝ) * (g.K : ℝ) * (k : ℝ) ≤ g.mainRaw (g.gapRight s) := by
      have := hmem.2; unfold PerturbedGrid.mainAng at this; rw [← hmul] at this
      exact le_of_mul_le_mul_right this g.unit_pos
    have hp := abs_lt.mp (pg.pert_abs_lt t l)
    have h4 := g.four_d0_lt_one
    unfold PerturbedGrid.lapRawPert at h1 h2
    exact ⟨by linarith, by linarith⟩
  · unfold PerturbedGrid.gapNormal PerturbedGrid.mainPt
    rw [show (pg.mainAng (g.gapLeft s) + pg.mainAng (g.gapRight s)) / 2 =
        pg.mainAng (g.gapLeft s) + (pg.mainAng (g.gapRight s) - pg.mainAng (g.gapLeft s)) / 2 by ring]
    apply circle_origin_support
    rw [abs_of_pos (by linarith)]
    linarith

theorem left2_inner (α β : ℝ) :
    inner ℝ (left2 (m := m) α) (left2 β) = cos (α - β) := by
  unfold left2
  rw [inner_add_left, inner_add_right, inner_add_right,
    real_inner_smul_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left,
    inner_smul_right, inner_smul_right, inner_smul_right, inner_smul_right,
    e0_e0, e1_e1, e0_e1, e1_e0, cos_sub]
  ring

private theorem cos_eq_one_exists_int {x : ℝ} (h : cos x = 1) : ∃ k : ℤ, x = 2 * π * (k : ℝ) := by
  obtain ⟨k, hk⟩ := exists_int_shift_pi x
  refine ⟨k, ?_⟩
  set Δ := x - 2 * π * (k : ℝ)
  have hc : cos |Δ| = 1 := by
    rw [cos_abs]
    have hx : x = Δ + (k : ℤ) * (2 * π) := by dsimp only [Δ]; ring
    rw [hx, cos_add_int_mul_two_pi] at h
    exact h
  have h0 : |Δ| = 0 := by
    by_contra hne
    have hpos : 0 < |Δ| := lt_of_le_of_ne (abs_nonneg Δ) (Ne.symm hne)
    have hlt := strictAntiOn_cos (left_mem_Icc.mpr pi_pos.le) ⟨hpos.le, hk⟩ hpos
    rw [cos_zero, hc] at hlt
    exact lt_irrefl _ hlt
  have hΔ0 : Δ = 0 := abs_eq_zero.mp h0
  dsimp only [Δ] at hΔ0; linarith

private theorem left2_ne_pm_of_sum_sep {a b : ℝ}
    (hsep : ∀ k : ℤ, a - b ≠ 2 * π * (k : ℝ)) :
    left2 (m := m) (a / 2) ≠ left2 (b / 2) ∧ left2 (m := m) (a / 2) ≠ -left2 (b / 2) := by
  have hcos_ne (c : ℝ) (h1 : left2 (m := m) (a / 2) = c • left2 (b / 2)) (hc : c = 1 ∨ c = -1) : False := by
    have hin := congrArg (inner ℝ (left2 (m := m) (a / 2))) h1
    rw [left2_norm_sq, inner_smul_right, left2_inner] at hin
    have hcos : cos ((a - b) / 2) = c := by
      rw [show a / 2 - b / 2 = (a - b) / 2 by ring] at hin
      rcases hc with rfl | rfl <;> linarith
    rcases hc with rfl | rfl
    · obtain ⟨k, hk⟩ := cos_eq_one_exists_int hcos
      exact hsep (2 * k) (by push_cast; linarith)
    · have h2 : cos ((a - b) / 2 - π) = 1 := by rw [cos_sub_pi, hcos]; ring
      obtain ⟨k, hk⟩ := cos_eq_one_exists_int h2
      exact hsep (2 * k + 1) (by push_cast; linarith)
  refine ⟨fun h => hcos_ne 1 (by simpa using h) (Or.inl rfl),
          fun h => hcos_ne (-1) (by simpa using h) (Or.inr rfl)⟩

theorem PerturbedGrid.nonparallel_all :
    (∀ i j : Fin g.P, i ≠ j →
      pg.mainDir (m := m) i ≠ pg.mainDir j ∧ pg.mainDir (m := m) i ≠ -pg.mainDir j) ∧
    (∀ s l i,
      pg.lapDir (m := m) s l ≠ pg.mainDir i ∧ pg.lapDir (m := m) s l ≠ -pg.mainDir i) ∧
    (∀ s l t r, (s, l) ≠ (t, r) →
      pg.lapDir (m := m) s l ≠ pg.lapDir t r ∧ pg.lapDir (m := m) s l ≠ -pg.lapDir t r) := by
  have hPK : (g.P : ℝ) * (g.K : ℝ) * g.unit = 2 * π := by
    unfold GridParams.unit
    have hP0 : (g.P : ℝ) ≠ 0 := by exact_mod_cast (by have := g.P_ge; omega : g.P ≠ 0)
    have hK0 : (g.K : ℝ) ≠ 0 := by exact_mod_cast (by have := g.K_ge; omega : g.K ≠ 0)
    field_simp [hP0, hK0]
  have hscale (u v : ℝ) (h : ∀ k : ℤ, u - v ≠ (g.P : ℝ) * (g.K : ℝ) * (k : ℝ))
      (c1 c2 : ℤ) (k : ℤ) :
      (u * g.unit + 2 * π * (c1 : ℝ)) - (v * g.unit + 2 * π * (c2 : ℝ)) ≠ 2 * π * (k : ℝ) := by
    intro heq
    apply h (k - c1 + c2)
    have h1 : (u - v) * g.unit = 2 * π * ((k - c1 + c2 : ℤ) : ℝ) := by push_cast; linarith
    rw [← hPK] at h1
    have h2 : (u - v - (g.P : ℝ) * (g.K : ℝ) * ((k - c1 + c2 : ℤ) : ℝ)) * g.unit = 0 := by linarith
    have := (mul_eq_zero.mp h2).resolve_right g.unit_pos.ne'
    linarith
  have hm_form (i : Fin g.P) : ∃ c : ℤ,
      pg.mainAng i + (if i.val + 1 < g.P then pg.mainAng (g.mainNext i)
        else pg.mainAng (g.mainNext i) + 2 * π) =
      (g.mainRaw i + g.mainRaw (g.mainNext i)) * g.unit + 2 * π * (c : ℝ) := by
    unfold PerturbedGrid.mainAng
    split_ifs
    · exact ⟨0, by simp; ring⟩
    · exact ⟨1, by simp; ring⟩
  have hl_form (s : Fin g.B) (l : Fin g.K) : ∃ c : ℤ,
      pg.lapAng s l + (if l.val + 1 < g.K then pg.lapAng s (g.lapNext l)
        else pg.lapAng s (g.lapNext l) + 2 * π) =
      (pg.lapRawPert s l + pg.lapRawPert s (g.lapNext l)) * g.unit + 2 * π * (c : ℝ) := by
    unfold PerturbedGrid.lapAng
    split_ifs
    · exact ⟨0, by simp; ring⟩
    · exact ⟨1, by simp; ring⟩
  refine ⟨?_, ?_, ?_⟩
  · intro i j hij
    obtain ⟨ci, hci⟩ := hm_form i
    obtain ⟨cj, hcj⟩ := hm_form j
    unfold PerturbedGrid.mainDir
    rw [hci, hcj]
    exact left2_ne_pm_of_sum_sep (hscale _ _ (g.main_edge_sum_sep hij) ci cj)
  · intro s l i
    obtain ⟨cl, hcl⟩ := hl_form s l
    obtain ⟨ci, hci⟩ := hm_form i
    unfold PerturbedGrid.lapDir PerturbedGrid.mainDir
    rw [hcl, hci]
    exact left2_ne_pm_of_sum_sep (hscale _ _ (pg.lap_main_sum_sep s l i) cl ci)
  · intro s l t r hne
    obtain ⟨c1, hc1⟩ := hl_form s l
    obtain ⟨c2, hc2⟩ := hl_form t r
    unfold PerturbedGrid.lapDir
    rw [hc1, hc2]
    exact left2_ne_pm_of_sum_sep (hscale _ _ (pg.lap_lap_sum_sep s l t r hne) c1 c2)

/-- Every lap polygon has perimeter strictly greater than `1`. -/
theorem PerturbedGrid.lap_perim_gt_one (s : Fin g.B) :
    1 < ∑ l : Fin g.K, ‖pg.lapPt (m := m) s (g.lapNext l) - pg.lapPt s l‖ := by
  obtain ⟨h, hK2⟩ := g.K_even
  have hKge := g.K_ge
  have hpos : 0 < h := by omega
  have hhlt : h < g.K := by omega
  let p0 : Fin g.K := ⟨0, by omega⟩
  let ph : Fin g.K := ⟨h, hhlt⟩
  -- Telescoping bound on 0..h-1 and h..K-1
  have htel (a b : ℕ) (hab : a ≤ b) (hb : b ≤ g.K) :
      ‖pg.lapPt (m := m) s ⟨b % g.K, Nat.mod_lt _ (by omega)⟩ -
        pg.lapPt s ⟨a % g.K, Nat.mod_lt _ (by omega)⟩‖ ≤
      ∑ l ∈ (Finset.univ : Finset (Fin g.K)).filter (fun l => a ≤ l.val ∧ l.val < b),
        ‖pg.lapPt (m := m) s (g.lapNext l) - pg.lapPt s l‖ := by
    induction b with
    | zero =>
      have ha : a = 0 := by omega
      subst ha; simp
    | succ k ih =>
      by_cases hak : a ≤ k
      · have ih' := ih hak (by omega)
        let lk : Fin g.K := ⟨k, by omega⟩
        have hsplit : (Finset.univ : Finset (Fin g.K)).filter (fun l => a ≤ l.val ∧ l.val < k + 1) =
            insert lk ((Finset.univ : Finset (Fin g.K)).filter (fun l => a ≤ l.val ∧ l.val < k)) := by
          ext l; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Fin.ext_iff, lk]; omega
        have hnot : lk ∉ (Finset.univ : Finset (Fin g.K)).filter (fun l => a ≤ l.val ∧ l.val < k) := by
          simp [lk]
        rw [hsplit, Finset.sum_insert hnot]
        have h1 : (⟨(k + 1) % g.K, Nat.mod_lt _ (by omega)⟩ : Fin g.K) = g.lapNext lk := rfl
        have h2 : (⟨k % g.K, Nat.mod_lt _ (by omega)⟩ : Fin g.K) = lk :=
          Fin.ext (Nat.mod_eq_of_lt (by omega))
        rw [h2] at ih'
        have h1' : pg.lapPt (m := m) s ⟨(k + 1) % g.K, Nat.mod_lt _ (by omega)⟩ =
            pg.lapPt (m := m) s (g.lapNext lk) := congrArg (pg.lapPt s) h1
        rw [h1']
        calc ‖pg.lapPt (m := m) s (g.lapNext lk) - pg.lapPt s ⟨a % g.K, _⟩‖
            = ‖(pg.lapPt (m := m) s (g.lapNext lk) - pg.lapPt s lk) +
                (pg.lapPt s lk - pg.lapPt s ⟨a % g.K, _⟩)‖ := by abel_nf
          _ ≤ ‖pg.lapPt (m := m) s (g.lapNext lk) - pg.lapPt s lk‖ +
                ‖pg.lapPt s lk - pg.lapPt s ⟨a % g.K, _⟩‖ := norm_add_le _ _
          _ ≤ _ := by linarith
      · have ha : a = k + 1 := by omega
        subst ha; simp only [sub_self, norm_zero]
        exact Finset.sum_nonneg fun _ _ => norm_nonneg _
  have h1 := htel 0 h (Nat.zero_le h) hhlt.le
  have h2 := htel h g.K hhlt.le le_rfl
  have hmod0 : (⟨0 % g.K, Nat.mod_lt _ (by omega)⟩ : Fin g.K) = p0 := Fin.ext (Nat.zero_mod _)
  have hmodK : (⟨g.K % g.K, Nat.mod_lt _ (by omega)⟩ : Fin g.K) = p0 := Fin.ext (Nat.mod_self _)
  have hmodh : (⟨h % g.K, Nat.mod_lt _ (by omega)⟩ : Fin g.K) = ph := Fin.ext (Nat.mod_eq_of_lt hhlt)
  rw [hmod0, hmodh] at h1
  rw [hmodh, hmodK] at h2
  have hdisj : Disjoint
      ((Finset.univ : Finset (Fin g.K)).filter (fun l => 0 ≤ l.val ∧ l.val < h))
      ((Finset.univ : Finset (Fin g.K)).filter (fun l => h ≤ l.val ∧ l.val < g.K)) := by
    rw [Finset.disjoint_filter]; intro l _ hA hB; omega
  have hunion : ((Finset.univ : Finset (Fin g.K)).filter (fun l => 0 ≤ l.val ∧ l.val < h)) ∪
      ((Finset.univ : Finset (Fin g.K)).filter (fun l => h ≤ l.val ∧ l.val < g.K)) = Finset.univ := by
    ext l; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    have := l.isLt; omega
  have hsum : ‖pg.lapPt (m := m) s ph - pg.lapPt s p0‖ + ‖pg.lapPt (m := m) s p0 - pg.lapPt s ph‖ ≤
      ∑ l : Fin g.K, ‖pg.lapPt (m := m) s (g.lapNext l) - pg.lapPt s l‖ := by
    rw [← hunion, Finset.sum_union hdisj]; linarith
  -- Lower bound ‖lapPt s ph - lapPt s p0‖ > 1
  have hdist : 1 < ‖pg.lapPt (m := m) s ph - pg.lapPt s p0‖ := by
    have hsq : 1 < ‖pg.lapPt (m := m) s ph - pg.lapPt s p0‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right]
      unfold PerturbedGrid.lapPt
      rw [dir2_norm_sq, dir2_norm_sq, dir2_inner, dir2_inner,
          ← cos_neg (pg.lapAng s p0 - pg.lapAng s ph), neg_sub]
      have hdiff : pg.lapAng s ph - pg.lapAng s p0 = π + pg.pert s ph * g.unit := by
        unfold PerturbedGrid.lapAng PerturbedGrid.lapRawPert GridParams.lapRaw
        dsimp only [ph, p0]
        rw [pg.pert_zero s]
        have hPK : (g.P : ℝ) * (g.K : ℝ) * g.unit = 2 * π := by
          unfold GridParams.unit
          have hP0 : (g.P : ℝ) ≠ 0 := by exact_mod_cast (by have := g.P_ge; omega : g.P ≠ 0)
          have hK0 : (g.K : ℝ) ≠ 0 := by exact_mod_cast (by have := g.K_ge; omega : g.K ≠ 0)
          field_simp [hP0, hK0]
        have hK2R : (g.K : ℝ) = 2 * (h : ℝ) := by exact_mod_cast (show g.K = 2 * h by omega)
        have hhp : (h : ℝ) * (g.P : ℝ) * g.unit = π := by rw [hK2R] at hPK; linarith
        push_cast; linarith
      rw [hdiff, add_comm π, cos_add_pi]
      have hsmall : |pg.pert s ph * g.unit| < π / 4 := by
        rw [abs_mul, abs_of_pos g.unit_pos]
        unfold GridParams.unit
        have hp := pg.pert_abs_lt s ph
        have h4 := g.four_d0_lt_one
        have hP1 : (101 : ℝ) ≤ g.P := by exact_mod_cast g.P_ge
        have hK1 : (102 : ℝ) ≤ g.K := by exact_mod_cast g.K_ge
        have hPK : (0 : ℝ) < (g.P : ℝ) * (g.K : ℝ) := by nlinarith
        have hlt8 : 8 * |pg.pert s ph| < (g.P : ℝ) * (g.K : ℝ) := by nlinarith [g.d0_pos]
        rw [mul_div_assoc', div_lt_div_iff₀ hPK (by norm_num : (0 : ℝ) < 4)]
        nlinarith [pi_pos]
      have hcos : 0 < cos (pg.pert s ph * g.unit) :=
        cos_pos_of_mem_Ioo ⟨by linarith [pi_pos, (abs_lt.mp hsmall).1],
          by linarith [pi_pos, (abs_lt.mp hsmall).2]⟩
      linarith
    nlinarith [norm_nonneg (pg.lapPt (m := m) s ph - pg.lapPt s p0)]
  rw [norm_sub_rev (pg.lapPt (m := m) s p0) (pg.lapPt s ph)] at hsum
  linarith

/-- At every site `s`, the incoming and outgoing main angles have exact equal step `2π / P`. -/
theorem PerturbedGrid.site_equal_step (s : Fin g.B) :
    pg.mainAng (g.mainNext (g.siteIdx s)) - pg.mainAng (g.siteIdx s) = 2 * π / (g.P : ℝ) ∧
    (if 0 < s.val then pg.mainAng (g.siteIdx s) - pg.mainAng (g.mainPrev (g.siteIdx s))
      else pg.mainAng (g.siteIdx s) + 2 * π - pg.mainAng (g.mainPrev (g.siteIdx s))) =
      2 * π / (g.P : ℝ) := by
  have hKunit : (g.K : ℝ) * g.unit = 2 * π / (g.P : ℝ) := by
    unfold GridParams.unit
    have hK0 : (g.K : ℝ) ≠ 0 := by exact_mod_cast (by have := g.K_ge; omega : g.K ≠ 0)
    field_simp [hK0]
  have hPK : (g.P : ℝ) * (g.K : ℝ) * g.unit = 2 * π := by
    unfold GridParams.unit
    have hP0 : (g.P : ℝ) ≠ 0 := by exact_mod_cast (by have := g.P_ge; omega : g.P ≠ 0)
    have hK0 : (g.K : ℝ) ≠ 0 := by exact_mod_cast (by have := g.K_ge; omega : g.K ≠ 0)
    field_simp [hP0, hK0]
  have hsite := g.mainOff_zero_at_site s
  have hlt1 : (g.siteIdx s).val + 1 < g.P := by
    change s.val * g.M + 1 < g.P
    have : s.val * g.M < g.B * g.M := Nat.mul_lt_mul_of_pos_right s.isLt g.M_pos
    have := g.P_sub_two_ge_BM; omega
  constructor
  · unfold PerturbedGrid.mainAng GridParams.mainRaw
    rw [g.mainNext_val_lt hlt1]
    change (((s.val * g.M + 1 : ℕ) : ℝ) * (g.K : ℝ) + g.mainOff (s.val * g.M + 1)) * g.unit -
      (((s.val * g.M : ℕ) : ℝ) * (g.K : ℝ) + g.mainOff (s.val * g.M)) * g.unit = _
    rw [hsite.1, hsite.2.1]; push_cast; linarith
  · split_ifs with hs
    · have hpos : 0 < (g.siteIdx s).val := by
        change 0 < s.val * g.M; exact Nat.mul_pos hs g.M_pos
      unfold PerturbedGrid.mainAng GridParams.mainRaw
      rw [g.mainPrev_val_pos hpos]
      change (((s.val * g.M : ℕ) : ℝ) * (g.K : ℝ) + g.mainOff (s.val * g.M)) * g.unit -
        (((s.val * g.M - 1 : ℕ) : ℝ) * (g.K : ℝ) + g.mainOff (s.val * g.M - 1)) * g.unit = _
      rw [hsite.1, hsite.2.2 hs, Nat.cast_sub (show 1 ≤ s.val * g.M by exact Nat.mul_pos hs g.M_pos),
          Nat.cast_one]
      linarith
    · have hs0 : (g.siteIdx s).val = 0 := by
        change s.val * g.M = 0
        have hsz : s.val = 0 := by omega
        rw [hsz, zero_mul]
      unfold PerturbedGrid.mainAng GridParams.mainRaw
      rw [g.mainPrev_val_zero hs0, hs0, g.mainOff_zero_at_zero, g.mainOff_zero_at_P_sub_one,
          Nat.cast_sub (by have := g.P_ge; omega), Nat.cast_one]
      push_cast; linarith

end Vectors

end PerturbedGeometry

end MinkowskiBilliard.V3
