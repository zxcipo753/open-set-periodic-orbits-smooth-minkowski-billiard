module

public import MinkowskiBilliardLean.V3.SpatialBend
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Data.Int.Basic

/-! Circle support tests and the main P-gon + lap K-gon grid with cleared gaps (Sections 7.1–7.2). -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
namespace MinkowskiBilliard.V3

open Real

section CircleGeometry

variable {m : ℕ} [NeZero m]

theorem chord_dir (α β : ℝ) :
    dir2 (m := m) β - dir2 α = (2 * sin ((β - α) / 2)) • left2 ((α + β) / 2) := by
  unfold dir2 left2
  have h1 : cos β - cos α = 2 * sin ((β - α) / 2) * (-sin ((α + β) / 2)) := by
    have ha := cos_add ((α + β) / 2) ((β - α) / 2)
    have hb := cos_sub ((α + β) / 2) ((β - α) / 2)
    rw [show (α + β) / 2 + (β - α) / 2 = β by ring] at ha
    rw [show (α + β) / 2 - (β - α) / 2 = α by ring] at hb
    linarith
  have h2 : sin β - sin α = 2 * sin ((β - α) / 2) * cos ((α + β) / 2) := by
    have ha := sin_add ((α + β) / 2) ((β - α) / 2)
    have hb := sin_sub ((α + β) / 2) ((β - α) / 2)
    rw [show (α + β) / 2 + (β - α) / 2 = β by ring] at ha
    rw [show (α + β) / 2 - (β - α) / 2 = α by ring] at hb
    linarith
  rw [smul_add, smul_smul, smul_smul, ← h1, ← h2]
  module

theorem turn_normal (u d₁ d₂ : ℝ) :
    left2 (m := m) (u - d₁ / 2) - left2 (u + d₂ / 2) =
      (2 * sin ((d₁ + d₂) / 4)) • dir2 (u + (d₂ - d₁) / 4) := by
  unfold dir2 left2
  have h1 : -sin (u - d₁ / 2) - (-sin (u + d₂ / 2)) =
      2 * sin ((d₁ + d₂) / 4) * cos (u + (d₂ - d₁) / 4) := by
    have ha := sin_add (u + (d₂ - d₁) / 4) ((d₁ + d₂) / 4)
    have hb := sin_sub (u + (d₂ - d₁) / 4) ((d₁ + d₂) / 4)
    rw [show u + (d₂ - d₁) / 4 + (d₁ + d₂) / 4 = u + d₂ / 2 by ring] at ha
    rw [show u + (d₂ - d₁) / 4 - (d₁ + d₂) / 4 = u - d₁ / 2 by ring] at hb
    linarith
  have h2 : cos (u - d₁ / 2) - cos (u + d₂ / 2) =
      2 * sin ((d₁ + d₂) / 4) * sin (u + (d₂ - d₁) / 4) := by
    have ha := cos_add (u + (d₂ - d₁) / 4) ((d₁ + d₂) / 4)
    have hb := cos_sub (u + (d₂ - d₁) / 4) ((d₁ + d₂) / 4)
    rw [show u + (d₂ - d₁) / 4 + (d₁ + d₂) / 4 = u + d₂ / 2 by ring] at ha
    rw [show u + (d₂ - d₁) / 4 - (d₁ + d₂) / 4 = u - d₁ / 2 by ring] at hb
    linarith
  rw [smul_add, smul_smul, smul_smul, ← h1, ← h2]
  module

theorem exists_int_shift_pi (x : ℝ) : ∃ k : ℤ, |x - 2 * π * k| ≤ π := by
  let k : ℤ := round (x / (2 * π))
  refine ⟨k, ?_⟩
  have h : |x / (2 * π) - (k : ℝ)| ≤ 1 / 2 := abs_sub_round (x / (2 * π))
  have h2 : 0 < 2 * π := two_pi_pos
  have he : x - 2 * π * (k : ℝ) = (2 * π) * (x / (2 * π) - (k : ℝ)) := by
    field_simp [h2.ne']
  rw [he, abs_mul, abs_of_pos h2]
  nlinarith

theorem circle_support_two_sided {u w b : ℝ}
    (hsep : ∀ k : ℤ, 2 * |b| < |w - u - 2 * π * k|) :
    inner ℝ (dir2 (m := m) (u + b)) (dir2 w - dir2 u) < 0 := by
  obtain ⟨k, hk⟩ := exists_int_shift_pi (w - u)
  let Δ := w - u - 2 * π * (k : ℝ)
  have hΔ_le : |Δ| ≤ π := hk
  have hΔ_gt : 2 * |b| < |Δ| := hsep k
  have hinner : inner ℝ (dir2 (m := m) (u + b)) (dir2 w - dir2 u) = cos (Δ - b) - cos b := by
    rw [inner_sub_right, dir2_inner, dir2_inner]
    have h1 : u + b - w = -(Δ - b) - (k : ℤ) * (2 * π) := by dsimp only [Δ]; ring
    have h2 : u + b - u = b := by ring
    rw [h1, h2, cos_sub_int_mul_two_pi, cos_neg]
  rw [hinner]
  have hfac : cos (Δ - b) - cos b = -2 * sin (Δ / 2) * sin (Δ / 2 - b) := by
    have ha := cos_add (Δ / 2 - b) (Δ / 2)
    have hb' := cos_sub (Δ / 2 - b) (Δ / 2)
    rw [show (Δ / 2 - b) + Δ / 2 = Δ - b by ring] at ha
    rw [show (Δ / 2 - b) - Δ / 2 = -b by ring, cos_neg] at hb'
    linarith
  rw [hfac]
  have hb_le1 : b ≤ |b| := le_abs_self b
  have hb_le2 : -b ≤ |b| := neg_le_abs b
  rcases lt_or_gt_of_ne (show Δ ≠ 0 by intro h0; rw [h0, abs_zero] at hΔ_gt; linarith [abs_nonneg b]) with hneg | hpos
  · have hΔ_abs : |Δ| = -Δ := abs_of_neg hneg
    have h1 : sin (Δ / 2) < 0 := by
      rw [show Δ / 2 = -(-Δ / 2) by ring, sin_neg, neg_lt_zero]
      exact sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [pi_pos])
    have h2 : sin (Δ / 2 - b) < 0 := by
      rw [show Δ / 2 - b = -(b - Δ / 2) by ring, sin_neg, neg_lt_zero]
      exact sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [pi_pos])
    nlinarith
  · have hΔ_abs : |Δ| = Δ := abs_of_pos hpos
    have h1 : 0 < sin (Δ / 2) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [pi_pos])
    have h2 : 0 < sin (Δ / 2 - b) :=
      sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [pi_pos])
    nlinarith

theorem circle_chord_support {a b w : ℝ} (h0 : 0 < b - a) (h1 : b - a < π)
    (hout : ∀ k : ℤ, w - 2 * π * k ∉ Icc a b) :
    inner ℝ (dir2 (m := m) ((a + b) / 2)) (dir2 w - dir2 a) < 0 := by
  obtain ⟨k, hk⟩ := exists_int_shift_pi (w - (a + b) / 2)
  let Δ := w - (a + b) / 2 - 2 * π * (k : ℝ)
  have hinner : inner ℝ (dir2 (m := m) ((a + b) / 2)) (dir2 w - dir2 a) =
      cos |Δ| - cos ((b - a) / 2) := by
    rw [inner_sub_right, dir2_inner, dir2_inner]
    have h1' : (a + b) / 2 - w = -Δ - (k : ℤ) * (2 * π) := by dsimp only [Δ]; ring
    have h2' : (a + b) / 2 - a = (b - a) / 2 := by ring
    rw [h1', h2', cos_sub_int_mul_two_pi, cos_neg, cos_abs]
  rw [hinner, sub_neg]
  have hgt : (b - a) / 2 < |Δ| := by
    by_contra hle
    push Not at hle
    have hab := abs_le.mp hle
    exact hout k ⟨by dsimp only [Δ] at hab; linarith, by dsimp only [Δ] at hab; linarith⟩
  exact strictAntiOn_cos (by constructor <;> linarith) (by constructor <;> linarith [abs_nonneg Δ]) hgt

theorem circle_origin_support (u b : ℝ) (hb : |b| < π / 4) :
    inner ℝ (dir2 (m := m) (u + b)) (0 - dir2 u) < 0 := by
  rw [zero_sub, inner_neg_right, neg_lt_zero, dir2_inner, show u + b - u = b by ring]
  exact cos_pos_of_mem_Ioo
    ⟨by linarith [pi_pos, (abs_lt.mp hb).1], by linarith [pi_pos, (abs_lt.mp hb).2]⟩

end CircleGeometry

section Grid

/-- Parameters for the main P-gon and lap K-gons with B designated sites (B ≥ 2). -/
structure GridParams where
  B : ℕ
  hB : 2 ≤ B

namespace GridParams

variable (g : GridParams)

def M : ℕ := 1024 * (g.B + 2)
def L : ℕ := g.M / 8
def lam : ℝ := (g.L : ℝ) + 1 / ((g.M : ℝ) + 1)
def H : ℝ := (g.L : ℝ) * g.lam
def P : ℕ := 100 * (Nat.floor g.H + g.B * g.M + 1) + 1
def K : ℕ := g.P + 1
def unit : ℝ := 2 * π / ((g.P : ℝ) * (g.K : ℝ))
def d0 : ℝ := 1 / (4 * ((g.M : ℝ) + 1))

theorem M_eq : g.M = 8 * g.L := by unfold L M; omega
theorem L_eq : g.L = 128 * (g.B + 2) := by unfold L M; omega
theorem L_ge : 512 ≤ g.L := by rw [g.L_eq]; have := g.hB; omega
theorem M_ge : 4096 ≤ g.M := by unfold M; have := g.hB; omega
theorem B_pos : 0 < g.B := by have := g.hB; omega
theorem M_pos : 0 < g.M := by have := g.M_ge; omega
theorem L_pos : 0 < g.L := by have := g.L_ge; omega

theorem lam_bounds : (g.L : ℝ) < g.lam ∧ g.lam < (g.L : ℝ) + 1 / 4 := by
  unfold lam
  have hM : (4 : ℝ) < (g.M : ℝ) + 1 := by
    have : (4096 : ℝ) ≤ (g.M : ℝ) := by exact_mod_cast g.M_ge
    linarith
  constructor
  · linarith [div_pos (one_pos : (0 : ℝ) < 1) (by linarith : (0 : ℝ) < (g.M : ℝ) + 1)]
  · have hlt : 1 / ((g.M : ℝ) + 1) < 1 / 4 := one_div_lt_one_div_of_lt (by norm_num) hM
    linarith

theorem H_gt_BM : 8 * ((g.B : ℝ) * (g.M : ℝ)) < g.H := by
  unfold H
  have h1 : (g.L : ℝ) < g.lam := g.lam_bounds.1
  have hL : (g.L : ℝ) = 128 * ((g.B : ℝ) + 2) := by exact_mod_cast g.L_eq
  have hM : (g.M : ℝ) = 1024 * ((g.B : ℝ) + 2) := by
    have : g.M = 1024 * (g.B + 2) := rfl
    exact_mod_cast this
  have hB0 : (0 : ℝ) ≤ g.B := Nat.cast_nonneg _
  nlinarith

theorem H_pos : 0 < g.H := by
  have hBM : 0 ≤ (g.B : ℝ) * (g.M : ℝ) := by positivity
  linarith [g.H_gt_BM]

theorem H_gt_Llam : 512 * g.lam ≤ g.H := by
  unfold H
  have hL : (512 : ℝ) ≤ g.L := by exact_mod_cast g.L_ge
  have hlam : 0 < g.lam := by linarith [g.lam_bounds.1, Nat.cast_nonneg (α := ℝ) g.L]
  nlinarith

theorem P_gt : 100 * (g.H + (g.B : ℝ) * (g.M : ℝ)) < (g.P : ℝ) := by
  have hfl : g.H < (Nat.floor g.H : ℝ) + 1 := Nat.lt_floor_add_one g.H
  have hP : (g.P : ℝ) = 100 * ((Nat.floor g.H : ℝ) + (g.B : ℝ) * (g.M : ℝ) + 1) + 1 := by
    unfold P; push_cast; ring
  linarith

theorem BM_lt_P : g.B * g.M < g.P := by
  have h1 : ((g.B * g.M : ℕ) : ℝ) < (g.P : ℝ) := by
    push_cast
    linarith [g.P_gt, g.H_pos]
  exact_mod_cast h1

theorem K_even : Even g.K := by
  unfold K P
  exact ⟨50 * (Nat.floor g.H + g.B * g.M + 1) + 1, by ring⟩

theorem P_ge : 101 ≤ g.P := by unfold P; omega
theorem K_ge : 102 ≤ g.K := by unfold K; have := g.P_ge; omega
theorem unit_pos : 0 < g.unit := by
  unfold unit
  have hP : (0 : ℝ) < g.P := by exact_mod_cast (by have := g.P_ge; omega : 0 < g.P)
  have hK : (0 : ℝ) < g.K := by exact_mod_cast (by have := g.K_ge; omega : 0 < g.K)
  positivity

/-- Gap center index j_s = s*M + M/2 for site s : Fin B. -/
def gapJ (s : Fin g.B) : ℕ := s.val * g.M + g.M / 2

/-- Offset δ_i in angular units (Section 7.2). -/
def rampOff (j i : ℕ) : ℝ :=
  if i = j then g.H / 4
  else if i = j + 1 then -(g.H / 4)
  else if j - (g.L + 1) ≤ i ∧ i < j then ((g.L + 1 - (j - i) : ℕ) : ℝ) * g.lam
  else if j + 1 < i ∧ i ≤ j + 1 + (g.L + 1) then -(((g.L + 1 - (i - (j + 1)) : ℕ) : ℝ) * g.lam)
  else 0

def mainOff (i : ℕ) : ℝ := ∑ s : Fin g.B, g.rampOff (g.gapJ s) i

theorem rampOff_support {s : Fin g.B} {i : ℕ} (h : g.rampOff (g.gapJ s) i ≠ 0) :
    s.val * g.M + 2 * g.L < i ∧ i < (s.val + 1) * g.M - 2 * g.L := by
  unfold rampOff at h
  have hM := g.M_eq
  have hL := g.L_ge
  have hsM : (s.val + 1) * g.M = s.val * g.M + 8 * g.L := by rw [add_mul, one_mul, hM]
  have hgap : g.gapJ s = s.val * g.M + 4 * g.L := by unfold gapJ; omega
  split_ifs at h with h1 h2 h3 h4
  · omega
  · omega
  · omega
  · omega
  · exact (h rfl).elim

theorem mainOff_eq_single (s : Fin g.B) {i : ℕ}
    (hlo : s.val * g.M ≤ i) (hhi : i < (s.val + 1) * g.M) :
    g.mainOff i = g.rampOff (g.gapJ s) i := by
  unfold mainOff
  rw [Finset.sum_eq_single s]
  · intro t _ hts
    by_contra hne
    have hsup := g.rampOff_support hne
    have hts' : t.val ≠ s.val := fun e => hts (Fin.ext e)
    rcases lt_or_gt_of_ne hts' with hlt | hgt
    · have : (t.val + 1) * g.M ≤ s.val * g.M := Nat.mul_le_mul_right g.M hlt
      omega
    · have : (s.val + 1) * g.M ≤ t.val * g.M := Nat.mul_le_mul_right g.M hgt
      omega
  · simp

theorem mainOff_zero_of_ge {i : ℕ} (hi : g.B * g.M ≤ i) : g.mainOff i = 0 := by
  unfold mainOff
  apply Finset.sum_eq_zero
  intro s _
  by_contra hne
  have hsup := g.rampOff_support hne
  have : (s.val + 1) * g.M ≤ g.B * g.M := Nat.mul_le_mul_right g.M s.isLt
  omega

theorem mainOff_zero_at_site (s : Fin g.B) :
    g.mainOff (s.val * g.M) = 0 ∧
    g.mainOff (s.val * g.M + 1) = 0 ∧
    (0 < s.val → g.mainOff (s.val * g.M - 1) = 0) := by
  have hM := g.M_eq
  have hL := g.L_ge
  have hsM : (s.val + 1) * g.M = s.val * g.M + 8 * g.L := by rw [add_mul, one_mul, hM]
  have h0 : g.mainOff (s.val * g.M) = 0 := by
    by_contra hne
    rw [g.mainOff_eq_single s le_rfl (by omega)] at hne
    have := g.rampOff_support hne; omega
  have h1 : g.mainOff (s.val * g.M + 1) = 0 := by
    by_contra hne
    rw [g.mainOff_eq_single s (by omega) (by omega)] at hne
    have := g.rampOff_support hne; omega
  refine ⟨h0, h1, fun hs => ?_⟩
  by_contra hne
  let s' : Fin g.B := ⟨s.val - 1, by omega⟩
  have hs' : (s'.val + 1) * g.M = s.val * g.M := by
    dsimp only [s']; rw [Nat.sub_add_cancel hs]
  have hs'2 : s'.val * g.M + g.M = s.val * g.M := by
    rw [← hs', add_mul, one_mul]
  have hle : s'.val * g.M ≤ s.val * g.M - 1 := by omega
  have hlt : s.val * g.M - 1 < (s'.val + 1) * g.M := by omega
  rw [g.mainOff_eq_single s' hle hlt] at hne
  have := g.rampOff_support hne
  omega

theorem mainOff_abs_le (i : ℕ) : |g.mainOff i| ≤ g.H := by
  by_cases hi : g.B * g.M ≤ i
  · rw [g.mainOff_zero_of_ge hi, abs_zero]; exact g.H_pos.le
  · push Not at hi
    let s : Fin g.B := ⟨i / g.M, Nat.div_lt_of_lt_mul (by rwa [mul_comm])⟩
    have hlo : s.val * g.M ≤ i := by
      dsimp only [s]; rw [mul_comm]; exact Nat.mul_div_le i g.M
    have hhi : i < (s.val + 1) * g.M := by
      dsimp only [s]; rw [add_mul, one_mul, mul_comm]
      have := Nat.div_add_mod i g.M
      have := Nat.mod_lt i g.M_pos
      omega
    rw [g.mainOff_eq_single s hlo hhi]
    unfold rampOff
    have hlam : 0 ≤ g.lam := by linarith [g.lam_bounds.1, Nat.cast_nonneg (α := ℝ) g.L]
    split_ifs with h1 h2 h3 h4
    · rw [abs_of_pos (by linarith [g.H_pos])]; linarith [g.H_pos]
    · rw [abs_neg, abs_of_pos (by linarith [g.H_pos])]; linarith [g.H_pos]
    · rw [abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) hlam)]
      have hle : g.L + 1 - (g.gapJ s - i) ≤ g.L := by omega
      have hle' : ((g.L + 1 - (g.gapJ s - i) : ℕ) : ℝ) ≤ (g.L : ℝ) := by exact_mod_cast hle
      unfold H; nlinarith
    · rw [abs_neg, abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) hlam)]
      have hle : g.L + 1 - (i - (g.gapJ s + 1)) ≤ g.L := by omega
      have hle' : ((g.L + 1 - (i - (g.gapJ s + 1)) : ℕ) : ℝ) ≤ (g.L : ℝ) := by exact_mod_cast hle
      unfold H; nlinarith
    · rw [abs_zero]; exact g.H_pos.le

/-- Raw angle in units of `unit` for main vertex i : Fin P. -/
def mainRaw (i : Fin g.P) : ℝ := (i.val : ℝ) * (g.K : ℝ) + g.mainOff i.val

/-- Raw angle in units of `unit` for lap vertex (s, l). -/
def lapRaw (s : Fin g.B) (l : Fin g.K) : ℝ :=
  ((s.val * g.M : ℕ) : ℝ) * (g.K : ℝ) + (l.val : ℝ) * (g.P : ℝ)

/-- Circular distance modulo PK (in angular units). -/
def distMod (x y : ℝ) : ℝ :=
  |x - y - ((g.P : ℝ) * (g.K : ℝ)) * (round ((x - y) / ((g.P : ℝ) * (g.K : ℝ))) : ℝ)|

theorem distMod_le_shift (x y : ℝ) (k : ℤ) :
    g.distMod x y ≤ |x - y - ((g.P : ℝ) * (g.K : ℝ)) * (k : ℝ)| := by
  unfold distMod
  set PK : ℝ := (g.P : ℝ) * (g.K : ℝ)
  have hPK : 0 < PK := by
    dsimp only [PK]
    have hP : (0 : ℝ) < g.P := by exact_mod_cast (by have := g.P_ge; omega : 0 < g.P)
    have hK : (0 : ℝ) < g.K := by exact_mod_cast (by have := g.K_ge; omega : 0 < g.K)
    positivity
  have h1 : ∀ z : ℝ, |z - (round z : ℝ)| ≤ |z - (k : ℝ)| := by
    intro z
    have hle := abs_sub_round z
    by_contra hgt
    push Not at hgt
    have hlt : |z - (k : ℝ)| < 1 / 2 := hgt.trans_le hle
    have hdiff : |(round z : ℝ) - (k : ℝ)| < 1 := by
      have : (round z : ℝ) - (k : ℝ) = (z - (k : ℝ)) - (z - (round z : ℝ)) := by ring
      rw [this]
      linarith [abs_sub (z - (k : ℝ)) (z - (round z : ℝ))]
    have hint : |round z - k| < 1 := by
      have : ((|round z - k| : ℤ) : ℝ) = |(round z : ℝ) - (k : ℝ)| := by push_cast; rfl
      exact_mod_cast this.symm ▸ hdiff
    have heq : round z = k := by
      have := abs_lt.mp hint
      omega
    rw [heq] at hgt
    exact lt_irrefl _ hgt
  have hmul := mul_le_mul_of_nonneg_left (h1 ((x - y) / PK)) hPK.le
  have hL : PK * |(x - y) / PK - (round ((x - y) / PK) : ℝ)| =
      |x - y - PK * (round ((x - y) / PK) : ℝ)| := by
    rw [← abs_of_pos hPK, ← abs_mul, abs_of_pos hPK]
    congr 1; field_simp [hPK.ne']
  have hR : PK * |(x - y) / PK - (k : ℝ)| = |x - y - PK * (k : ℝ)| := by
    rw [← abs_of_pos hPK, ← abs_mul, abs_of_pos hPK]
    congr 1; field_simp [hPK.ne']
  rwa [hL, hR] at hmul

theorem unit_shift_bound {x y r : ℝ} (hr : r < g.distMod x y) (k : ℤ) :
    r * g.unit < |x * g.unit - y * g.unit - 2 * π * (k : ℝ)| := by
  have hPK : (g.P : ℝ) * (g.K : ℝ) * g.unit = 2 * π := by
    unfold unit
    have hP : (g.P : ℝ) ≠ 0 := by exact_mod_cast (by have := g.P_ge; omega : g.P ≠ 0)
    have hK : (g.K : ℝ) ≠ 0 := by exact_mod_cast (by have := g.K_ge; omega : g.K ≠ 0)
    field_simp [hP, hK]
  have hle := g.distMod_le_shift x y k
  have hlt : r < |x - y - (g.P : ℝ) * (g.K : ℝ) * (k : ℝ)| := lt_of_lt_of_le hr hle
  have hmul := mul_lt_mul_of_pos_right hlt g.unit_pos
  have hR : |x - y - (g.P : ℝ) * (g.K : ℝ) * (k : ℝ)| * g.unit =
      |x * g.unit - y * g.unit - 2 * π * (k : ℝ)| := by
    rw [← abs_of_pos g.unit_pos, ← abs_mul, abs_of_pos g.unit_pos]
    congr 1
    calc (x - y - (g.P : ℝ) * (g.K : ℝ) * (k : ℝ)) * g.unit
        = x * g.unit - y * g.unit - ((g.P : ℝ) * (g.K : ℝ) * g.unit) * (k : ℝ) := by ring
      _ = x * g.unit - y * g.unit - 2 * π * (k : ℝ) := by rw [hPK]
  rwa [hR] at hmul

/-- Every main-vs-main pair (i ≠ j) has distance ≥ K - 2H > 98H. -/
theorem dist_main_main {i j : Fin g.P} (hij : i ≠ j) :
    (g.K : ℝ) - 2 * g.H ≤ g.distMod (g.mainRaw i) (g.mainRaw j) := by
  unfold distMod mainRaw
  set k : ℤ := round (((i.val : ℝ) * (g.K : ℝ) + g.mainOff i.val -
    ((j.val : ℝ) * (g.K : ℝ) + g.mainOff j.val)) / ((g.P : ℝ) * (g.K : ℝ)))
  have hdiff : ((i.val : ℝ) * (g.K : ℝ) + g.mainOff i.val) -
      ((j.val : ℝ) * (g.K : ℝ) + g.mainOff j.val) - (g.P : ℝ) * (g.K : ℝ) * (k : ℝ) =
      (((i.val : ℤ) - (j.val : ℤ) - (g.P : ℤ) * k : ℤ) : ℝ) * (g.K : ℝ) +
      (g.mainOff i.val - g.mainOff j.val) := by
    push_cast; ring
  rw [hdiff]
  have hnz : (i.val : ℤ) - (j.val : ℤ) - (g.P : ℤ) * k ≠ 0 := by
    intro h0
    have hlt1 : -(g.P : ℤ) < (i.val : ℤ) - (j.val : ℤ) := by omega
    have hlt2 : (i.val : ℤ) - (j.val : ℤ) < (g.P : ℤ) := by omega
    have hk0 : k = 0 := by
      have : (g.P : ℤ) * k = (i.val : ℤ) - (j.val : ℤ) := by omega
      nlinarith
    rw [hk0, mul_zero, sub_zero] at h0
    exact hij (Fin.ext (by omega))
  have hge1 : (1 : ℝ) ≤ |(((i.val : ℤ) - (j.val : ℤ) - (g.P : ℤ) * k : ℤ) : ℝ)| := by
    have : (1 : ℤ) ≤ |(i.val : ℤ) - (j.val : ℤ) - (g.P : ℤ) * k| := Int.one_le_abs hnz
    exact_mod_cast this
  have hKpos : (0 : ℝ) ≤ g.K := Nat.cast_nonneg _
  have h1 : (g.K : ℝ) ≤ |(((i.val : ℤ) - (j.val : ℤ) - (g.P : ℤ) * k : ℤ) : ℝ) * (g.K : ℝ)| := by
    rw [abs_mul, abs_of_nonneg hKpos]; nlinarith
  have h2 : |g.mainOff i.val - g.mainOff j.val| ≤ 2 * g.H := by
    linarith [abs_sub (g.mainOff i.val) (g.mainOff j.val), g.mainOff_abs_le i.val,
      g.mainOff_abs_le j.val]
  have htri := abs_sub_abs_le_abs_add
    ((((i.val : ℤ) - (j.val : ℤ) - (g.P : ℤ) * k : ℤ) : ℝ) * (g.K : ℝ))
    (g.mainOff i.val - g.mainOff j.val)
  linarith

/-- Modular distance between distinct lap vertices is ≥ M. -/
theorem dist_lap_lap {s t : Fin g.B} {l r : Fin g.K} (hne : (s, l) ≠ (t, r)) :
    (g.M : ℝ) ≤ g.distMod (g.lapRaw s l) (g.lapRaw t r) := by
  unfold distMod lapRaw
  set k : ℤ := round ((((s.val * g.M : ℕ) : ℝ) * (g.K : ℝ) + (l.val : ℝ) * (g.P : ℝ) -
    (((t.val * g.M : ℕ) : ℝ) * (g.K : ℝ) + (r.val : ℝ) * (g.P : ℝ))) / ((g.P : ℝ) * (g.K : ℝ)))
  have hKeq : (g.K : ℤ) = (g.P : ℤ) + 1 := by unfold K; omega
  set D : ℤ := ((s.val * g.M : ℕ) : ℤ) * (g.K : ℤ) + (l.val : ℤ) * (g.P : ℤ) -
    (((t.val * g.M : ℕ) : ℤ) * (g.K : ℤ) + (r.val : ℤ) * (g.P : ℤ)) - (g.P : ℤ) * (g.K : ℤ) * k
  have hcast : ((s.val * g.M : ℕ) : ℝ) * (g.K : ℝ) + (l.val : ℝ) * (g.P : ℝ) -
      (((t.val * g.M : ℕ) : ℝ) * (g.K : ℝ) + (r.val : ℝ) * (g.P : ℝ)) -
      (g.P : ℝ) * (g.K : ℝ) * (k : ℝ) = (D : ℝ) := by
    dsimp only [D]; push_cast; ring
  rw [hcast]
  have hD_int : (g.M : ℤ) ≤ |D| := by
    by_cases hst : s = t
    · subst hst
      have hlr : l.val ≠ r.val := fun e => hne (Prod.ext rfl (Fin.ext e))
      have hD' : D = ((l.val : ℤ) - (r.val : ℤ) - (g.K : ℤ) * k) * (g.P : ℤ) := by
        dsimp only [D]; ring
      have hnz : (l.val : ℤ) - (r.val : ℤ) - (g.K : ℤ) * k ≠ 0 := by
        intro h0
        have hk0 : k = 0 := by
          have : (g.K : ℤ) * k = (l.val : ℤ) - (r.val : ℤ) := by omega
          nlinarith [l.isLt, r.isLt]
        rw [hk0, mul_zero, sub_zero] at h0
        exact hlr (by omega)
      have h1 : (1 : ℤ) ≤ |(l.val : ℤ) - (r.val : ℤ) - (g.K : ℤ) * k| := Int.one_le_abs hnz
      have hMP : (g.M : ℤ) ≤ (g.P : ℤ) := by
        have hlt := g.BM_lt_P
        have hle : g.M ≤ g.B * g.M := Nat.le_mul_of_pos_left g.M g.B_pos
        exact_mod_cast hle.trans hlt.le
      rw [hD', abs_mul, abs_of_nonneg (Int.natCast_nonneg g.P)]
      calc (g.M : ℤ) ≤ (g.P : ℤ) := hMP
        _ = 1 * (g.P : ℤ) := (one_mul _).symm
        _ ≤ |(l.val : ℤ) - (r.val : ℤ) - (g.K : ℤ) * k| * (g.P : ℤ) :=
          mul_le_mul_of_nonneg_right h1 (Int.natCast_nonneg g.P)
    · have hmod : D = ((s.val : ℤ) - (t.val : ℤ)) * (g.M : ℤ) +
          ((s.val : ℤ) * (g.M : ℤ) - (t.val : ℤ) * (g.M : ℤ) + (l.val : ℤ) - (r.val : ℤ) -
            (g.K : ℤ) * k) * (g.P : ℤ) := by
        dsimp only [D]; rw [hKeq]; push_cast; ring
      set q : ℤ := (s.val : ℤ) * (g.M : ℤ) - (t.val : ℤ) * (g.M : ℤ) + (l.val : ℤ) - (r.val : ℤ) -
        (g.K : ℤ) * k
      have hdiff_lo : (g.M : ℤ) ≤ |((s.val : ℤ) - (t.val : ℤ)) * (g.M : ℤ)| := by
        rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg g.M)]
        have hnz : (s.val : ℤ) - (t.val : ℤ) ≠ 0 := by
          intro h0; exact hst (Fin.ext (by omega))
        have h1 : (1 : ℤ) ≤ |(s.val : ℤ) - (t.val : ℤ)| := Int.one_le_abs hnz
        calc (g.M : ℤ) = 1 * (g.M : ℤ) := (one_mul _).symm
          _ ≤ |(s.val : ℤ) - (t.val : ℤ)| * (g.M : ℤ) :=
            mul_le_mul_of_nonneg_right h1 (Int.natCast_nonneg g.M)
      have hdiff_hi : |((s.val : ℤ) - (t.val : ℤ)) * (g.M : ℤ)| < (g.B : ℤ) * (g.M : ℤ) := by
        rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg g.M)]
        have hlt : |(s.val : ℤ) - (t.val : ℤ)| < (g.B : ℤ) := by
          rw [abs_lt]; have := s.isLt; have := t.isLt; omega
        have hMpos : (0 : ℤ) < (g.M : ℤ) := by exact_mod_cast g.M_pos
        exact mul_lt_mul_of_pos_right hlt hMpos
      by_cases hq : q = 0
      · rw [hmod, hq, zero_mul, add_zero]; exact hdiff_lo
      · have hq1 : (1 : ℤ) ≤ |q| := Int.one_le_abs hq
        have hqP : (g.P : ℤ) ≤ |q * (g.P : ℤ)| := by
          rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg g.P)]
          calc (g.P : ℤ) = 1 * (g.P : ℤ) := (one_mul _).symm
            _ ≤ |q| * (g.P : ℤ) := mul_le_mul_of_nonneg_right hq1 (Int.natCast_nonneg g.P)
        have htri := abs_sub_abs_le_abs_add (q * (g.P : ℤ)) (((s.val : ℤ) - (t.val : ℤ)) * (g.M : ℤ))
        have hBM' : (g.B : ℤ) * (g.M : ℤ) + (g.M : ℤ) ≤ (g.P : ℤ) := by
          have h1 : ((g.B * g.M + g.M : ℕ) : ℝ) < (g.P : ℝ) := by
            push_cast
            have := g.P_gt
            have := g.H_gt_BM
            have hB2 : (2 : ℝ) ≤ g.B := by exact_mod_cast g.hB
            have hM0 : (0 : ℝ) ≤ g.M := Nat.cast_nonneg _
            nlinarith
          have : g.B * g.M + g.M < g.P := by exact_mod_cast h1
          omega
        rw [hmod, add_comm]
        linarith
  exact_mod_cast hD_int

/-- Key residue formula: lapRaw s l - mainRaw i ≡ (s*M - i) - mainOff i (mod P). -/
theorem lap_minus_main_decomp (s : Fin g.B) (l : Fin g.K) (i : Fin g.P) (k : ℤ) :
    ∃ q : ℤ, g.lapRaw s l - g.mainRaw i - (g.P : ℝ) * (g.K : ℝ) * (k : ℝ) =
      (((s.val * g.M : ℕ) : ℤ) - (i.val : ℤ) : ℝ) - g.mainOff i.val + (q : ℝ) * (g.P : ℝ) := by
  refine ⟨((s.val * g.M : ℕ) : ℤ) - (i.val : ℤ) + (l.val : ℤ) - (g.K : ℤ) * k, ?_⟩
  unfold lapRaw mainRaw
  have hK : (g.K : ℝ) = (g.P : ℝ) + 1 := by unfold K; push_cast; ring
  push_cast
  rw [hK]
  ring

end GridParams

end Grid

end MinkowskiBilliard.V3
