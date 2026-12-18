module

public import MinkowskiBilliardLean.V4.SpecGate
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-! Section 5.3: Three-turn spatial exchange `S` (interchanging `Jv` and `E`),
1-turn + 3-turn exchange (`DS`), and symmetric planar turn chains of arbitrary length,
with exact displacement, limiting normals, strict pairwise acute normal products,
and full transverse span for the Section 6.1 coefficient matrix. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function Real
open scoped RealInnerProductSpace
namespace MinkowskiBilliard.V4.Exchange

abbrev R3 := Fin 3 → ℝ

def dot3 (u v : R3) : ℝ := u 0 * v 0 + u 1 * v 1 + u 2 * v 2

def refl3 (n w : R3) : R3 :=
  fun i => w i - (2 * dot3 n w / dot3 n n) * n i

theorem dot3_comm (u v : R3) : dot3 u v = dot3 v u := by unfold dot3; ring

theorem dot3_self_nonneg (u : R3) : 0 ≤ dot3 u u := by
  unfold dot3; nlinarith

theorem dot3_smul_left (c : ℝ) (u v : R3) : dot3 (fun i => c * u i) v = c * dot3 u v := by
  unfold dot3; ring

theorem dot3_smul_right (c : ℝ) (u v : R3) : dot3 u (fun i => c * v i) = c * dot3 u v := by
  unfold dot3; ring

theorem refl3_smul_normal {c : ℝ} (hc : c ≠ 0) (n w : R3) :
    refl3 (fun i => c * n i) w = refl3 n w := by
  funext i
  unfold refl3 dot3
  have h1 : (c * n 0) * w 0 + (c * n 1) * w 1 + (c * n 2) * w 2 =
      c * (n 0 * w 0 + n 1 * w 1 + n 2 * w 2) := by ring
  have h2 : (c * n 0) * (c * n 0) + (c * n 1) * (c * n 1) + (c * n 2) * (c * n 2) =
      c ^ 2 * (n 0 * n 0 + n 1 * n 1 + n 2 * n 2) := by ring
  rw [h1, h2]
  by_cases hnn : n 0 * n 0 + n 1 * n 1 + n 2 * n 2 = 0
  · simp [hnn]
  · field_simp [hc, hnn]

theorem refl3_dot (n u v : R3) (hn : dot3 n n ≠ 0) :
    dot3 (refl3 n u) (refl3 n v) = dot3 u v := by
  unfold refl3 dot3 at *
  set d := n 0 * n 0 + n 1 * n 1 + n 2 * n 2
  have hd : d ≠ 0 := hn
  field_simp [hd]
  dsimp only [d]
  ring

theorem refl3_exchange_dir {a b : R3} (ha : dot3 a a = 1) (hb : dot3 b b = 1)
    (hne : dot3 (fun i => b i - a i) (fun i => b i - a i) ≠ 0) :
    refl3 (fun i => b i - a i) a = b := by
  have hnn : dot3 (fun i => b i - a i) (fun i => b i - a i) = 2 - 2 * dot3 a b := by
    unfold dot3 at *; nlinarith
  have hna : dot3 (fun i => b i - a i) a = dot3 a b - 1 := by
    unfold dot3 at *; nlinarith
  funext i
  unfold refl3
  rw [hna, hnn]
  have h2 : 2 - 2 * dot3 a b ≠ 0 := by rwa [← hnn]
  have h1 : 1 - dot3 a b ≠ 0 := by intro h; apply h2; linarith
  have hfrac : 2 * (dot3 a b - 1) / (2 - 2 * dot3 a b) = -1 := by
    rw [div_eq_iff h2]; ring
  rw [hfrac]; ring

def det3 (a b c : R3) : ℝ :=
  a 0 * (b 1 * c 2 - b 2 * c 1) - a 1 * (b 0 * c 2 - b 2 * c 0) + a 2 * (b 0 * c 1 - b 1 * c 0)

theorem det3_refl3 (n a b c : R3) (hn : dot3 n n ≠ 0) :
    det3 (refl3 n a) (refl3 n b) (refl3 n c) = -det3 a b c := by
  unfold det3 refl3 dot3 at *
  set d := n 0 * n 0 + n 1 * n 1 + n 2 * n 2
  have hd : d ≠ 0 := hn
  field_simp [hd]
  dsimp only [d]
  ring

/-! ### Smoothly scaled three-turn exchange family for `(θ, t)` -/

def aVal (θ t : ℝ) : ℝ := √(1 - (1 + t ^ 2) * (sin θ) ^ 2 / 4)

theorem aVal_radicand_pos {θ t : ℝ} (hθ : |θ| ≤ 1 / 4) (ht : |t| ≤ 1 / 2) :
    1 / 2 < 1 - (1 + t ^ 2) * (sin θ) ^ 2 / 4 := by
  have hs : |sin θ| ≤ 1 / 4 := (Real.abs_sin_le_abs).trans hθ
  have hs2 : (sin θ) ^ 2 ≤ 1 / 16 := by
    nlinarith [abs_le.mp hs]
  have ht2 : t ^ 2 ≤ 1 / 4 := by
    nlinarith [abs_le.mp ht]
  nlinarith [sq_nonneg (sin θ), sq_nonneg t]

theorem aVal_pos {θ t : ℝ} (hθ : |θ| ≤ 1 / 4) (ht : |t| ≤ 1 / 2) : 0 < aVal θ t :=
  Real.sqrt_pos.mpr (by linarith [aVal_radicand_pos hθ ht])

theorem aVal_sq {θ t : ℝ} (hθ : |θ| ≤ 1 / 4) (ht : |t| ≤ 1 / 2) :
    (aVal θ t) ^ 2 = 1 - (1 + t ^ 2) * (sin θ) ^ 2 / 4 :=
  Real.sq_sqrt (by linarith [aVal_radicand_pos hθ ht])

theorem cos_pos_small {θ : ℝ} (hθ : |θ| ≤ 1 / 4) : 1 / 2 < cos θ := by
  have h1 : 1 - θ ^ 2 / 2 ≤ cos θ := Real.one_sub_sq_div_two_le_cos
  have h2 : θ ^ 2 ≤ 1 / 16 := by nlinarith [abs_le.mp hθ]
  linarith

def exDir (θ t : ℝ) : Fin 4 → R3
  | 0 => ![cos θ, -sin θ, 0]
  | 1 => ![aVal θ t, -sin θ / 2, t * sin θ / 2]
  | 2 => ![aVal θ t, sin θ / 2, -t * sin θ / 2]
  | 3 => ![cos θ, sin θ, 0]

theorem exDir_unit {θ t : ℝ} (hθ : |θ| ≤ 1 / 4) (ht : |t| ≤ 1 / 2) (k : Fin 4) :
    dot3 (exDir θ t k) (exDir θ t k) = 1 := by
  fin_cases k <;> simp only [exDir, dot3, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  · linear_combination cos_sq_add_sin_sq θ
  · have ha := aVal_sq hθ ht; nlinarith
  · have ha := aVal_sq hθ ht; nlinarith
  · linear_combination cos_sq_add_sin_sq θ

/-- Smoothly scaled normals for the 3 exchange turns (well-defined down to `θ = 0`!). -/
def nScal1 (θ t : ℝ) : R3 := ![sin θ * (3 - t ^ 2) / (2 * (aVal θ t + cos θ)), 1, t]
def nScal2 (t : ℝ) : R3 := ![0, 1, -t]
def nScal3 (θ t : ℝ) : R3 := ![-sin θ * (3 - t ^ 2) / (2 * (aVal θ t + cos θ)), 1, t]

theorem nScal1_eq {θ t : ℝ} (hθ : |θ| ≤ 1 / 4) (ht : |t| ≤ 1 / 2) :
    (fun i => exDir θ t 1 i - exDir θ t 0 i) = fun i => (sin θ / 2) * nScal1 θ t i := by
  have ha := aVal_sq hθ ht
  have hden : aVal θ t + cos θ ≠ 0 := by linarith [aVal_pos hθ ht, cos_pos_small hθ]
  have hdiff : aVal θ t - cos θ = (sin θ) ^ 2 * (3 - t ^ 2) / (4 * (aVal θ t + cos θ)) := by
    have hsq : (aVal θ t - cos θ) * (aVal θ t + cos θ) = (sin θ) ^ 2 * (3 - t ^ 2) / 4 := by
      have hsc := cos_sq_add_sin_sq θ
      nlinarith
    field_simp [hden]
    linarith
  funext i; fin_cases i <;> simp [exDir, nScal1]
  · rw [hdiff]; field_simp [hden]; ring
  · ring
  · ring

theorem nScal2_eq (θ t : ℝ) :
    (fun i => exDir θ t 2 i - exDir θ t 1 i) = fun i => sin θ * nScal2 t i := by
  funext i; fin_cases i <;> simp [exDir, nScal2] <;> ring

theorem nScal3_eq {θ t : ℝ} (hθ : |θ| ≤ 1 / 4) (ht : |t| ≤ 1 / 2) :
    (fun i => exDir θ t 3 i - exDir θ t 2 i) = fun i => (sin θ / 2) * nScal3 θ t i := by
  have ha := aVal_sq hθ ht
  have hden : aVal θ t + cos θ ≠ 0 := by linarith [aVal_pos hθ ht, cos_pos_small hθ]
  have hdiff : cos θ - aVal θ t = -(sin θ) ^ 2 * (3 - t ^ 2) / (4 * (aVal θ t + cos θ)) := by
    have hsq : (cos θ - aVal θ t) * (aVal θ t + cos θ) = -(sin θ) ^ 2 * (3 - t ^ 2) / 4 := by
      have hsc := cos_sq_add_sin_sq θ
      nlinarith
    field_simp [hden]
    linarith
  funext i; fin_cases i <;> simp [exDir, nScal3]
  · rw [hdiff]; field_simp [hden]; ring
  · ring
  · ring

theorem nScal1_dot_pos (θ t : ℝ) : 1 ≤ dot3 (nScal1 θ t) (nScal1 θ t) := by
  unfold dot3 nScal1; simp; nlinarith [sq_nonneg (sin θ * (3 - t ^ 2) / (2 * (aVal θ t + cos θ))), sq_nonneg t]

theorem nScal2_dot_pos (t : ℝ) : 1 ≤ dot3 (nScal2 t) (nScal2 t) := by
  unfold dot3 nScal2; simp; nlinarith

theorem nScal3_dot_pos (θ t : ℝ) : 1 ≤ dot3 (nScal3 θ t) (nScal3 θ t) := by
  unfold dot3 nScal3; simp; nlinarith [sq_nonneg (-sin θ * (3 - t ^ 2) / (2 * (aVal θ t + cos θ))), sq_nonneg t]

/-- The composite 3-turn reflection map (smooth down to `θ = 0` via scaled normals!). -/
def exMap (θ t : ℝ) (w : R3) : R3 :=
  refl3 (nScal3 θ t) (refl3 (nScal2 t) (refl3 (nScal1 θ t) w))

def Jv0 (θ : ℝ) : R3 := ![sin θ, cos θ, 0]
def Jv3 (θ : ℝ) : R3 := ![-sin θ, cos θ, 0]
def e3 : R3 := ![0, 0, 1]

theorem exMap_eq_actual {θ t : ℝ} (hθ0 : 0 < θ) (hθ : θ ≤ 1 / 4) (ht : |t| ≤ 1 / 2) (w : R3) :
    exMap θ t w =
      refl3 (fun i => exDir θ t 3 i - exDir θ t 2 i)
        (refl3 (fun i => exDir θ t 2 i - exDir θ t 1 i)
          (refl3 (fun i => exDir θ t 1 i - exDir θ t 0 i) w)) := by
  have hθa : |θ| ≤ 1 / 4 := by rwa [abs_of_pos hθ0]
  have hs : sin θ ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hθ0 (by linarith [Real.two_le_pi])).ne'
  have hs2 : sin θ / 2 ≠ 0 := div_ne_zero hs two_ne_zero
  unfold exMap
  rw [nScal1_eq hθa ht, nScal2_eq θ t, nScal3_eq hθa ht,
    refl3_smul_normal hs2, refl3_smul_normal hs, refl3_smul_normal hs2]

theorem exMap_dir {θ t : ℝ} (hθ0 : 0 < θ) (hθ : θ ≤ 1 / 4) (ht : |t| ≤ 1 / 2) :
    exMap θ t (exDir θ t 0) = exDir θ t 3 := by
  have hθa : |θ| ≤ 1 / 4 := by rwa [abs_of_pos hθ0]
  have hs : sin θ ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hθ0 (by linarith [Real.two_le_pi])).ne'
  have hs2 : sin θ / 2 ≠ 0 := div_ne_zero hs two_ne_zero
  rw [exMap_eq_actual hθ0 hθ ht]
  have hn1 : dot3 (fun i => exDir θ t 1 i - exDir θ t 0 i)
      (fun i => exDir θ t 1 i - exDir θ t 0 i) ≠ 0 := by
    rw [nScal1_eq hθa ht, dot3_smul_left, dot3_smul_right]
    have := nScal1_dot_pos θ t
    positivity
  have hn2 : dot3 (fun i => exDir θ t 2 i - exDir θ t 1 i)
      (fun i => exDir θ t 2 i - exDir θ t 1 i) ≠ 0 := by
    rw [nScal2_eq θ t, dot3_smul_left, dot3_smul_right]
    have := nScal2_dot_pos t
    positivity
  have hn3 : dot3 (fun i => exDir θ t 3 i - exDir θ t 2 i)
      (fun i => exDir θ t 3 i - exDir θ t 2 i) ≠ 0 := by
    rw [nScal3_eq hθa ht, dot3_smul_left, dot3_smul_right]
    have := nScal3_dot_pos θ t
    positivity
  rw [refl3_exchange_dir (exDir_unit hθa ht 0) (exDir_unit hθa ht 1) hn1,
    refl3_exchange_dir (exDir_unit hθa ht 1) (exDir_unit hθa ht 2) hn2,
    refl3_exchange_dir (exDir_unit hθa ht 2) (exDir_unit hθa ht 3) hn3]

theorem exMap_dot (θ t : ℝ) (u v : R3) : dot3 (exMap θ t u) (exMap θ t v) = dot3 u v := by
  unfold exMap
  rw [refl3_dot _ _ _ (by linarith [nScal3_dot_pos θ t]),
    refl3_dot _ _ _ (by linarith [nScal2_dot_pos t]),
    refl3_dot _ _ _ (by linarith [nScal1_dot_pos θ t])]

theorem exMap_det (θ t : ℝ) (a b c : R3) :
    det3 (exMap θ t a) (exMap θ t b) (exMap θ t c) = -det3 a b c := by
  unfold exMap
  rw [det3_refl3 _ _ _ _ (by linarith [nScal3_dot_pos θ t]),
    det3_refl3 _ _ _ _ (by linarith [nScal2_dot_pos t]),
    det3_refl3 _ _ _ _ (by linarith [nScal1_dot_pos θ t])]
  ring

/-- The `(1,1)` and `(2,1)` entries of the transverse matrix of `exMap θ t` from `(Jv0, e3)` to `(Jv3, e3)`. -/
def m11 (θ t : ℝ) : ℝ := dot3 (exMap θ t (Jv0 θ)) (Jv3 θ)
def m21 (θ t : ℝ) : ℝ := dot3 (exMap θ t (Jv0 θ)) e3

theorem m11_zero (t : ℝ) :
    m11 0 t = -((1 - t ^ 2) / (1 + t ^ 2)) * (4 * ((1 - t ^ 2) / (1 + t ^ 2)) ^ 2 - 3) := by
  have hp : 1 + t ^ 2 ≠ 0 := by positivity
  have h1 : dot3 (nScal1 0 t) (nScal1 0 t) = 1 + t ^ 2 := by
    unfold dot3 nScal1; simp; ring
  have h2 : dot3 (nScal2 t) (nScal2 t) = 1 + t ^ 2 := by
    unfold dot3 nScal2; simp; ring
  have h3 : dot3 (nScal3 0 t) (nScal3 0 t) = 1 + t ^ 2 := by
    unfold dot3 nScal3; simp; ring
  unfold m11 exMap refl3
  simp only [h1, h2, h3]
  unfold dot3 nScal1 nScal2 nScal3 Jv0 Jv3
  simp only [sin_zero, cos_zero, zero_mul, zero_div, neg_zero, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  field_simp [hp]
  ring

theorem m21_zero (t : ℝ) :
    m21 0 t = -(2 * t / (1 + t ^ 2)) * (3 - 4 * (2 * t / (1 + t ^ 2)) ^ 2) := by
  have hp : 1 + t ^ 2 ≠ 0 := by positivity
  have h1 : dot3 (nScal1 0 t) (nScal1 0 t) = 1 + t ^ 2 := by
    unfold dot3 nScal1; simp; ring
  have h2 : dot3 (nScal2 t) (nScal2 t) = 1 + t ^ 2 := by
    unfold dot3 nScal2; simp; ring
  have h3 : dot3 (nScal3 0 t) (nScal3 0 t) = 1 + t ^ 2 := by
    unfold dot3 nScal3; simp; ring
  unfold m21 exMap refl3
  simp only [h1, h2, h3]
  unfold dot3 nScal1 nScal2 nScal3 Jv0 e3
  simp only [sin_zero, cos_zero, zero_mul, zero_div, neg_zero, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  field_simp [hp]
  ring

theorem m11_zero_right : m11 0 (-(1 / 5 : ℝ)) < 0 := by
  rw [m11_zero]; norm_num

theorem m11_zero_left : 0 < m11 0 (-(2 / 5 : ℝ)) := by
  rw [m11_zero]; norm_num

theorem m21_zero_pos {t : ℝ} (ht1 : -(2 / 5 : ℝ) ≤ t) (ht2 : t ≤ -(1 / 5 : ℝ)) :
    1 / 3 < m21 0 t := by
  rw [m21_zero]
  have hp : 0 < 1 + t ^ 2 := by positivity
  have hq : 1 + t ^ 2 ≤ 29 / 25 := by nlinarith
  have hS1 : -(20 / 29 : ℝ) ≤ 2 * t / (1 + t ^ 2) := by
    rw [le_div_iff₀ hp]; nlinarith
  have hS2 : 2 * t / (1 + t ^ 2) ≤ -(5 / 13 : ℝ) := by
    rw [div_le_iff₀ hp]; nlinarith
  have hSsq : (2 * t / (1 + t ^ 2)) ^ 2 ≤ (20 / 29 : ℝ) ^ 2 := by nlinarith
  nlinarith

private theorem continuousOn_refl3_comp {α : Type} [TopologicalSpace α] {S : Set α}
    {n w : α → R3} (hn : ∀ i, ContinuousOn (fun p => n p i) S)
    (hw : ∀ i, ContinuousOn (fun p => w p i) S)
    (hpos : ∀ p ∈ S, dot3 (n p) (n p) ≠ 0) (i : Fin 3) :
    ContinuousOn (fun p => refl3 (n p) (w p) i) S := by
  unfold refl3 dot3
  have hnum : ContinuousOn (fun p => 2 * (n p 0 * w p 0 + n p 1 * w p 1 + n p 2 * w p 2)) S :=
    continuousOn_const.mul ((((hn 0).mul (hw 0)).add ((hn 1).mul (hw 1))).add ((hn 2).mul (hw 2)))
  have hden : ContinuousOn (fun p => n p 0 * n p 0 + n p 1 * n p 1 + n p 2 * n p 2) S :=
    (((hn 0).mul (hn 0)).add ((hn 1).mul (hn 1))).add ((hn 2).mul (hn 2))
  exact (hw i).sub ((hnum.div hden hpos).mul (hn i))

theorem m11_m21_continuousOn :
    ContinuousOn (fun p : ℝ × ℝ => m11 p.1 p.2) (Icc (-(1 / 4 : ℝ)) (1 / 4) ×ˢ Icc (-(1 / 2 : ℝ)) (1 / 2)) ∧
    ContinuousOn (fun p : ℝ × ℝ => m21 p.1 p.2) (Icc (-(1 / 4 : ℝ)) (1 / 4) ×ˢ Icc (-(1 / 2 : ℝ)) (1 / 2)) := by
  let S : Set (ℝ × ℝ) := Icc (-(1 / 4 : ℝ)) (1 / 4) ×ˢ Icc (-(1 / 2 : ℝ)) (1 / 2)
  have ha_cont : ContinuousOn (fun p : ℝ × ℝ => aVal p.1 p.2) S := by
    unfold aVal
    refine ContinuousOn.sqrt ?_
    fun_prop
  have hden_ne : ∀ p ∈ S, 2 * (aVal p.1 p.2 + cos p.1) ≠ 0 := by
    rintro ⟨θ, t⟩ ⟨hθ, ht⟩
    have hθa : |θ| ≤ 1 / 4 := abs_le.mpr hθ
    have hta : |t| ≤ 1 / 2 := abs_le.mpr ht
    linarith [aVal_pos hθa hta, cos_pos_small hθa]
  have hn1 : ∀ i : Fin 3, ContinuousOn (fun p : ℝ × ℝ => nScal1 p.1 p.2 i) S := by
    intro i; fin_cases i
    · simp only [nScal1]
      exact (Continuous.continuousOn (by fun_prop)).div
        (continuousOn_const.mul (ha_cont.add (Continuous.continuousOn (by fun_prop)))) hden_ne
    · simp only [nScal1]; exact continuousOn_const
    · simp only [nScal1]; exact continuous_snd.continuousOn
  have hn2 : ∀ i : Fin 3, ContinuousOn (fun p : ℝ × ℝ => nScal2 p.2 i) S := by
    intro i; fin_cases i
    · simp only [nScal2]; exact continuousOn_const
    · simp only [nScal2]; exact continuousOn_const
    · simp only [nScal2]; exact continuous_snd.neg.continuousOn
  have hn3 : ∀ i : Fin 3, ContinuousOn (fun p : ℝ × ℝ => nScal3 p.1 p.2 i) S := by
    intro i; fin_cases i
    · simp only [nScal3]
      exact (Continuous.continuousOn (by fun_prop)).div
        (continuousOn_const.mul (ha_cont.add (Continuous.continuousOn (by fun_prop)))) hden_ne
    · simp only [nScal3]; exact continuousOn_const
    · simp only [nScal3]; exact continuous_snd.continuousOn
  have hJv0 : ∀ i : Fin 3, ContinuousOn (fun p : ℝ × ℝ => Jv0 p.1 i) S := by
    intro i; fin_cases i
    · simp only [Jv0]; exact Continuous.continuousOn (by fun_prop)
    · simp only [Jv0]; exact Continuous.continuousOn (by fun_prop)
    · simp only [Jv0]; exact continuousOn_const
  have h1 : ∀ i : Fin 3, ContinuousOn (fun p : ℝ × ℝ => refl3 (nScal1 p.1 p.2) (Jv0 p.1) i) S :=
    continuousOn_refl3_comp hn1 hJv0 (fun p _ => by linarith [nScal1_dot_pos p.1 p.2])
  have h2 : ∀ i : Fin 3, ContinuousOn
      (fun p : ℝ × ℝ => refl3 (nScal2 p.2) (refl3 (nScal1 p.1 p.2) (Jv0 p.1)) i) S :=
    continuousOn_refl3_comp hn2 h1 (fun p _ => by linarith [nScal2_dot_pos p.2])
  have h3 : ∀ i : Fin 3, ContinuousOn (fun p : ℝ × ℝ => exMap p.1 p.2 (Jv0 p.1) i) S :=
    continuousOn_refl3_comp hn3 h2 (fun p _ => by linarith [nScal3_dot_pos p.1 p.2])
  constructor
  · unfold m11 dot3 Jv3
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, mul_zero, add_zero]
    exact ((h3 0).mul (Continuous.continuousOn (by fun_prop))).add
      ((h3 1).mul (Continuous.continuousOn (by fun_prop)))
  · unfold m21 dot3 e3
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, mul_zero, zero_add, mul_one]
    exact h3 2

/-- For every sufficiently small `θ > 0`, there exists `t ∈ [-2/5, -1/5]` such that the
3-turn reflection `exMap θ t` sends `(exDir 0, Jv0, e3)` to `(exDir 3, e3, Jv3)` —
realizing the EXACT transverse exchange `S = [[0, 1], [1, 0]]`! -/
theorem exists_exact_exchange :
    ∃ θ₀ : ℝ, 0 < θ₀ ∧ θ₀ ≤ 1 / 4 ∧
      ∀ θ ∈ Ioo (0 : ℝ) θ₀, ∃ t ∈ Icc (-(2 / 5 : ℝ)) (-(1 / 5 : ℝ)),
        exMap θ t (exDir θ t 0) = exDir θ t 3 ∧
        exMap θ t (Jv0 θ) = e3 ∧
        exMap θ t e3 = Jv3 θ := by
  obtain ⟨hc11, hc21⟩ := m11_m21_continuousOn
  let S : Set (ℝ × ℝ) := Icc (-(1 / 4 : ℝ)) (1 / 4) ×ˢ Icc (-(1 / 2 : ℝ)) (1 / 2)
  have hsub : Icc (-(1 / 8 : ℝ)) (1 / 8) ×ˢ Icc (-(2 / 5 : ℝ)) (-(1 / 5 : ℝ)) ⊆ S :=
    prod_mono (Icc_subset_Icc (by norm_num) (by norm_num))
      (Icc_subset_Icc (by norm_num) (by norm_num))
  -- Continuous at `(0, -1/5)` and `(0, -2/5)` and uniformly positive `m21` on `{0} × [-2/5, -1/5]`.
  have hopen : Ioo (-(1 / 4 : ℝ)) (1 / 4) ×ˢ Ioo (-(1 / 2 : ℝ)) (1 / 2) ⊆ S :=
    prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self
  have h11_at (t : ℝ) (ht : t ∈ Ioo (-(1 / 2 : ℝ)) (1 / 2)) :
      ContinuousAt (fun p : ℝ × ℝ => m11 p.1 p.2) (0, t) :=
    hc11.continuousAt (Filter.mem_of_superset
      ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds ⟨by norm_num, ht⟩) hopen)
  have h21_at (t : ℝ) (ht : t ∈ Ioo (-(1 / 2 : ℝ)) (1 / 2)) :
      ContinuousAt (fun p : ℝ × ℝ => m21 p.1 p.2) (0, t) :=
    hc21.continuousAt (Filter.mem_of_superset
      ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds ⟨by norm_num, ht⟩) hopen)
  have hev_r : ∀ᶠ θ in 𝓝 (0 : ℝ), m11 θ (-(1 / 5 : ℝ)) < 0 :=
    ((h11_at _ (by constructor <;> norm_num)).comp
      (f := fun θ : ℝ => (θ, -(1 / 5 : ℝ)))
      (continuousAt_id.prodMk continuousAt_const)).eventually (gt_mem_nhds m11_zero_right)
  have hev_l : ∀ᶠ θ in 𝓝 (0 : ℝ), 0 < m11 θ (-(2 / 5 : ℝ)) :=
    ((h11_at _ (by constructor <;> norm_num)).comp
      (f := fun θ : ℝ => (θ, -(2 / 5 : ℝ)))
      (continuousAt_id.prodMk continuousAt_const)).eventually (lt_mem_nhds m11_zero_left)
  have hev_21 : ∀ᶠ θ in 𝓝 (0 : ℝ), ∀ t ∈ Icc (-(2 / 5 : ℝ)) (-(1 / 5 : ℝ)), 0 < m21 θ t := by
    apply Circular.compact_uniform (a := (0 : ℝ)) (K := Icc (-(2 / 5 : ℝ)) (-(1 / 5 : ℝ)))
      (R := fun p : ℝ × ℝ => 0 < m21 p.1 p.2) isCompact_Icc
    intro t ht
    have hgt : 0 < m21 0 t := by linarith [m21_zero_pos ht.1 ht.2]
    exact (h21_at t ⟨by linarith [ht.1], by linarith [ht.2]⟩).eventually (lt_mem_nhds hgt)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (hev_r.and (hev_l.and hev_21))
  refine ⟨min δ (1 / 4), lt_min hδ (by norm_num), min_le_right _ _, fun θ hθ => ?_⟩
  have hmem : θ ∈ Metric.ball (0 : ℝ) δ := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hθ.1]
    exact lt_of_lt_of_le hθ.2 (min_le_left _ _)
  obtain ⟨hr, hl, h21⟩ := hball hmem
  have hθ_le : θ ≤ 1 / 4 := hθ.2.le.trans (min_le_right _ _)
  have hcont_t : ContinuousOn (fun t : ℝ => m11 θ t) (Icc (-(2 / 5 : ℝ)) (-(1 / 5 : ℝ))) := by
    have h1 : MapsTo (fun t : ℝ => (θ, t)) (Icc (-(2 / 5 : ℝ)) (-(1 / 5 : ℝ))) S := fun t ht =>
      ⟨⟨by linarith [hθ.1], hθ_le⟩, ⟨by linarith [ht.1], by linarith [ht.2]⟩⟩
    have hc := ContinuousOn.comp (g := fun p : ℝ × ℝ => m11 p.1 p.2) (f := fun t : ℝ => (θ, t))
      hc11 (continuousOn_const.prodMk continuousOn_id) h1
    exact hc
  have h0_mem : (0 : ℝ) ∈ Icc (m11 θ (-(1 / 5 : ℝ))) (m11 θ (-(2 / 5 : ℝ))) := ⟨hr.le, hl.le⟩
  obtain ⟨t, ht, hm11_0⟩ := intermediate_value_Icc' (f := fun t : ℝ => m11 θ t)
    (by norm_num : -(2 / 5 : ℝ) ≤ -(1 / 5 : ℝ)) hcont_t h0_mem
  have ht_abs : |t| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hdir := exMap_dir hθ.1 hθ_le ht_abs
  -- Deduce `exMap θ t (Jv0 θ) = e3` and `exMap θ t e3 = Jv3 θ` from orthogonality + `det = -1`!
  have hbasis_norm (v : R3) :
      v = fun i => dot3 v (exDir θ t 3) * exDir θ t 3 i +
        dot3 v (Jv3 θ) * Jv3 θ i + dot3 v e3 * e3 i := by
    have hsc := cos_sq_add_sin_sq θ
    funext i; fin_cases i <;> simp [exDir, Jv3, e3, dot3]
    · linear_combination -v 0 * hsc
    · linear_combination -v 1 * hsc
  have hd_u3 : dot3 (exMap θ t (Jv0 θ)) (exDir θ t 3) = 0 := by
    rw [← hdir, exMap_dot]
    unfold dot3 exDir Jv0; simp; ring
  have hJv0_unit : dot3 (Jv0 θ) (Jv0 θ) = 1 := by
    unfold dot3 Jv0; simp; linear_combination cos_sq_add_sin_sq θ
  have hm21_sq : (m21 θ t) ^ 2 = 1 := by
    set w := exMap θ t (Jv0 θ)
    have hnorm : dot3 w w = 1 := by rw [exMap_dot, hJv0_unit]
    have hexp : dot3 w w = (dot3 w (exDir θ t 3)) ^ 2 + (dot3 w (Jv3 θ)) ^ 2 + (dot3 w e3) ^ 2 := by
      unfold dot3 exDir Jv3 e3
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      have hsc := cos_sq_add_sin_sq θ
      nlinarith
    have hm11' : dot3 w (Jv3 θ) = 0 := hm11_0
    have hm21' : dot3 w e3 = m21 θ t := rfl
    rw [hnorm, hd_u3, hm11', hm21'] at hexp
    linarith
  have hm21_eq : m21 θ t = 1 := by
    have hpos := h21 t ht
    nlinarith
  have hm11_0' : m11 θ t = 0 := hm11_0
  have hJv0_eq : exMap θ t (Jv0 θ) = e3 := by
    conv_lhs => rw [hbasis_norm (exMap θ t (Jv0 θ))]
    rw [hd_u3]
    change (fun i => 0 * exDir θ t 3 i + m11 θ t * Jv3 θ i + m21 θ t * e3 i) = e3
    rw [hm11_0', hm21_eq]
    funext i; ring
  have he3_u3 : dot3 (exMap θ t e3) (exDir θ t 3) = 0 := by
    rw [← hdir, exMap_dot]; unfold dot3 e3 exDir; simp
  have he3_e3 : dot3 (exMap θ t e3) e3 = 0 := by
    have h : dot3 (exMap θ t e3) (exMap θ t (Jv0 θ)) = 0 := by
      rw [exMap_dot]; unfold dot3 e3 Jv0; simp
    rwa [hJv0_eq] at h
  have he3_eq_smul : exMap θ t e3 = fun i => dot3 (exMap θ t e3) (Jv3 θ) * Jv3 θ i := by
    conv_lhs => rw [hbasis_norm (exMap θ t e3)]
    rw [he3_u3, he3_e3]
    funext i; ring
  have hdet_eq : det3 (exMap θ t (exDir θ t 0)) (exMap θ t (Jv0 θ)) (exMap θ t e3) = -1 := by
    rw [exMap_det]
    unfold det3 exDir Jv0 e3
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have hsc := cos_sq_add_sin_sq θ
    linarith
  rw [hdir, hJv0_eq, he3_eq_smul] at hdet_eq
  have hcoeff : dot3 (exMap θ t e3) (Jv3 θ) = 1 := by
    set κ := dot3 (exMap θ t e3) (Jv3 θ)
    unfold det3 exDir e3 Jv3 at hdet_eq
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hdet_eq
    have hsc := cos_sq_add_sin_sq θ
    nlinarith
  have he3_eq : exMap θ t e3 = Jv3 θ := by
    rw [he3_eq_smul, hcoeff]; funext i; ring
  exact ⟨t, ht, hdir, hJv0_eq, he3_eq⟩

end MinkowskiBilliard.V4.Exchange
