module

public import MinkowskiBilliardLean.SpecGate
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! Elementary spatial frame-change bends (Section 5 of the paper):
1. Planar reflection R(a, b) and spherical frame transport.
2. Double-turn quarter-turn U_l^s via C = x_0 dir(α) + s z_0 E_l.
3. Symmetric 2-edge planar flip (D) and symmetric 7-edge quarter-turn (U_l^s)
   with exact displacement L • dir2 α, positive pairwise normal products,
   and strict support limits as θ → 0+. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
namespace MinkowskiBilliard.V3

open Real

abbrev E (m : ℕ) := V (m + 1)

section Frame

variable {m : ℕ}

def e0 : E m := EuclideanSpace.single 0 1
def e1 [NeZero m] : E m := EuclideanSpace.single ⟨1, by have := NeZero.pos m; omega⟩ 1

def perpAxis (l : Fin m) : E m :=
  if h : l.val = 0 then 0 else EuclideanSpace.single ⟨l.val + 1, by omega⟩ 1

theorem e0_e0 : inner ℝ (e0 (m := m)) e0 = 1 := by simp [e0]

theorem perp_norm {l : Fin m} (hl : l.val ≠ 0) : inner ℝ (perpAxis l) (perpAxis l) = 1 := by
  simp [perpAxis, hl]

theorem perp_e0 {l : Fin m} : inner ℝ (perpAxis l) (e0 (m := m)) = 0 := by
  by_cases hl : l.val = 0
  · simp [perpAxis, hl]
  · simp [perpAxis, hl, e0, EuclideanSpace.inner_single_left]

theorem perp_orth {l r : Fin m} (h : l ≠ r) : inner ℝ (perpAxis l) (perpAxis r) = 0 := by
  by_cases hl : l.val = 0
  · simp [perpAxis, hl]
  by_cases hr : r.val = 0
  · simp [perpAxis, hr]
  have hne : (⟨l.val + 1, by omega⟩ : Fin (m + 1)) ≠ ⟨r.val + 1, by omega⟩ := by
    intro he; apply h; apply Fin.ext
    have hv := congrArg Fin.val he; dsimp only at hv; omega
  simp [perpAxis, hl, hr, EuclideanSpace.inner_single_left, hne]

variable [NeZero m]

def dir2 (φ : ℝ) : E m := cos φ • e0 + sin φ • e1
def left2 (φ : ℝ) : E m := (-sin φ) • e0 + cos φ • e1

theorem e1_e1 : inner ℝ (e1 (m := m)) e1 = 1 := by simp [e1]
theorem e0_e1 : inner ℝ (e0 (m := m)) e1 = 0 := by
  simp [e0, e1, EuclideanSpace.inner_single_left]
theorem e1_e0 : inner ℝ (e1 (m := m)) e0 = 0 := by rw [real_inner_comm, e0_e1]

theorem perp_e1 {l : Fin m} : inner ℝ (perpAxis l) (e1 (m := m)) = 0 := by
  by_cases hl : l.val = 0
  · simp [perpAxis, hl]
  · have hne : (⟨l.val + 1, by omega⟩ : Fin (m + 1)) ≠ ⟨1, by have := NeZero.pos m; omega⟩ := by
      intro h; have hv := congrArg Fin.val h; dsimp only at hv; omega
    simp [perpAxis, hl, e1, EuclideanSpace.inner_single_left, hne]

theorem dir2_inner (α β : ℝ) : inner ℝ (dir2 (m := m) α) (dir2 β) = cos (α - β) := by
  simp only [dir2, inner_add_left, inner_add_right, real_inner_smul_left, inner_smul_right,
    e0_e0, e1_e1, e0_e1, e1_e0, mul_one, mul_zero, add_zero, zero_add, cos_sub]
  ring

theorem dir2_norm_sq (α : ℝ) : inner ℝ (dir2 (m := m) α) (dir2 α) = 1 := by
  rw [dir2_inner, sub_self, cos_zero]

theorem dir2_norm (α : ℝ) : ‖dir2 (m := m) α‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, ← real_inner_self_eq_norm_sq, dir2_norm_sq]

theorem left2_norm_sq (α : ℝ) : inner ℝ (left2 (m := m) α) (left2 α) = 1 := by
  simp only [left2, inner_add_left, inner_add_right, real_inner_smul_left, inner_smul_right,
    e0_e0, e1_e1, e0_e1, e1_e0, mul_one, mul_zero, add_zero, zero_add]
  linear_combination sin_sq_add_cos_sq α

theorem dir2_left2 (α β : ℝ) : inner ℝ (dir2 (m := m) α) (left2 β) = sin (α - β) := by
  simp only [dir2, left2, inner_add_left, inner_add_right, real_inner_smul_left, inner_smul_right,
    e0_e0, e1_e1, e0_e1, e1_e0, mul_one, mul_zero, add_zero, zero_add, sin_sub]
  ring

theorem left2_left2 (α β : ℝ) : inner ℝ (left2 (m := m) α) (left2 β) = cos (α - β) := by
  simp only [left2, inner_add_left, inner_add_right, real_inner_smul_left, inner_smul_right,
    e0_e0, e1_e1, e0_e1, e1_e0, mul_one, mul_zero, add_zero, zero_add, cos_sub]
  ring

theorem inner_dir2_of_orth {w : E m} (h0 : inner ℝ w e0 = 0) (h1 : inner ℝ w e1 = 0) (α : ℝ) :
    inner ℝ (dir2 α) w = 0 := by
  rw [real_inner_comm, dir2, inner_add_right, inner_smul_right, inner_smul_right, h0, h1]
  ring

theorem inner_left2_of_orth {w : E m} (h0 : inner ℝ w e0 = 0) (h1 : inner ℝ w e1 = 0) (α : ℝ) :
    inner ℝ (left2 α) w = 0 := by
  rw [real_inner_comm, left2, inner_add_right, inner_smul_right, inner_smul_right, h0, h1]
  ring

theorem dir2_perp (α : ℝ) (l : Fin m) : inner ℝ (dir2 α) (perpAxis l) = 0 :=
  inner_dir2_of_orth perp_e0 perp_e1 α

theorem left2_perp (α : ℝ) (l : Fin m) : inner ℝ (left2 α) (perpAxis l) = 0 :=
  inner_left2_of_orth perp_e0 perp_e1 α

theorem dir2_add (α θ : ℝ) :
    dir2 (m := m) (α + θ) = cos θ • dir2 α + sin θ • left2 α := by
  unfold dir2 left2
  rw [cos_add, sin_add]
  module

theorem dir2_sub (α θ : ℝ) :
    dir2 (m := m) (α - θ) = cos θ • dir2 α + (-sin θ) • left2 α := by
  unfold dir2 left2
  rw [cos_sub, sin_sub]
  module

theorem left2_add (α θ : ℝ) :
    left2 (m := m) (α + θ) = (-sin θ) • dir2 α + cos θ • left2 α := by
  unfold dir2 left2
  rw [cos_add, sin_add]
  module

theorem left2_sub (α θ : ℝ) :
    left2 (m := m) (α - θ) = sin θ • dir2 α + cos θ • left2 α := by
  unfold dir2 left2
  rw [cos_sub, sin_sub]
  module

end Frame

section Reflection

variable {d : ℕ}

def refl (a b x : V d) : V d :=
  x - (2 * inner ℝ (b - a) x / ‖b - a‖ ^ 2) • (b - a)

theorem refl_add (a b x y : V d) : refl a b (x + y) = refl a b x + refl a b y := by
  unfold refl
  rw [inner_add_right, mul_add, add_div, add_smul]
  abel

theorem refl_smul (a b : V d) (r : ℝ) (x : V d) : refl a b (r • x) = r • refl a b x := by
  unfold refl
  rw [inner_smul_right, show 2 * (r * inner ℝ (b - a) x) / ‖b - a‖ ^ 2 =
    r * (2 * inner ℝ (b - a) x / ‖b - a‖ ^ 2) by ring, mul_smul, ← smul_sub]

theorem refl_inner {a b : V d} (hne : a ≠ b) (x y : V d) :
    inner ℝ (refl a b x) (refl a b y) = inner ℝ x y := by
  let u := b - a
  have hn : ‖u‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne.symm)
  have hsq : inner ℝ u u = ‖u‖ ^ 2 := real_inner_self_eq_norm_sq u
  change inner ℝ (x - (2 * inner ℝ u x / ‖u‖ ^ 2) • u) (y - (2 * inner ℝ u y / ‖u‖ ^ 2) • u) = _
  simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, inner_smul_right, hsq]
  rw [real_inner_comm x u]
  field_simp [hn]
  ring

theorem refl_left {a b : V d} (ha : inner ℝ a a = 1) (hb : inner ℝ b b = 1) (hne : a ≠ b) :
    refl a b a = b := by
  have hn : ‖b - a‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne.symm))
  have hsq : ‖b - a‖ ^ 2 = 2 - 2 * inner ℝ b a := by
    rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
      ha, hb, real_inner_comm a b]
    ring
  have hin : 2 * inner ℝ (b - a) a = -‖b - a‖ ^ 2 := by
    rw [inner_sub_left, ha, hsq]; ring
  unfold refl
  rw [hin, neg_div, div_self hn, neg_one_smul, sub_neg_eq_add]
  abel

theorem refl_orth {a b x : V d} (ha : inner ℝ a x = 0) (hb : inner ℝ b x = 0) :
    refl a b x = x := by
  unfold refl
  rw [inner_sub_left, ha, hb, sub_self, mul_zero, zero_div, zero_smul, sub_zero]

theorem refl_planar {m : ℕ} [NeZero m] {α β : ℝ} (hne : dir2 (m := m) α ≠ dir2 β) :
    refl (dir2 (m := m) α) (dir2 β) (left2 α) = -left2 β := by
  have hnorm : ‖dir2 (m := m) β - dir2 α‖ ^ 2 = 2 * (1 - cos (β - α)) := by
    rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
      dir2_norm_sq, dir2_norm_sq, dir2_inner, dir2_inner, show α - β = -(β - α) by ring, cos_neg]
    ring
  have hden : 1 - cos (β - α) ≠ 0 := by
    have hn : ‖dir2 (m := m) β - dir2 α‖ ^ 2 ≠ 0 :=
      pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne.symm))
    rw [hnorm] at hn
    exact right_ne_zero_of_mul hn
  have hin : inner ℝ (dir2 (m := m) β - dir2 α) (left2 α) = sin (β - α) := by
    rw [inner_sub_left, dir2_left2, dir2_left2, sub_self, sin_zero, sub_zero]
  unfold refl
  rw [hin, hnorm, show 2 * sin (β - α) / (2 * (1 - cos (β - α))) = sin (β - α) / (1 - cos (β - α)) by
    field_simp]
  have h1 : (sin (β - α) / (1 - cos (β - α))) * (cos β - cos α) = -sin α - sin β := by
    rw [div_mul_eq_mul_div, div_eq_iff hden, sin_sub, cos_sub]
    linear_combination -sin α * sin_sq_add_cos_sq β - sin β * sin_sq_add_cos_sq α
  have h2 : (sin (β - α) / (1 - cos (β - α))) * (sin β - sin α) = cos α + cos β := by
    rw [div_mul_eq_mul_div, div_eq_iff hden, sin_sub, cos_sub]
    linear_combination cos α * sin_sq_add_cos_sq β + cos β * sin_sq_add_cos_sq α
  unfold dir2 left2
  have hsub : (cos β • e0 (m := m) + sin β • e1) - (cos α • e0 + sin α • e1) =
      (cos β - cos α) • e0 + (sin β - sin α) • e1 := by module
  rw [hsub, smul_add, smul_smul, smul_smul, h1, h2]
  module

end Reflection

section DoubleTurn

private theorem dbl_scalar_identities (c s0 r2 s : ℝ) (hcs : s0 ^ 2 + c ^ 2 = 1)
    (hr2 : r2 ^ 2 = 2) (hs : s ^ 2 = 1) :
    let k := (c - r2) / (1 + s0 ^ 2)
    let D := 1 + (1 + s0 ^ 2) * k ^ 2
    let r1a (a b z : ℝ) := a - 2 * (-s0 * k * a + b + s * k * z) / D * (-s0 * k)
    let r1b (a b z : ℝ) := b - 2 * (-s0 * k * a + b + s * k * z) / D
    let r1z (a b z : ℝ) := z - 2 * (-s0 * k * a + b + s * k * z) / D * (s * k)
    let r2a (a b z : ℝ) := a - 2 * (s0 * k * a + b - s * k * z) / D * (s0 * k)
    let r2b (a b z : ℝ) := b - 2 * (s0 * k * a + b - s * k * z) / D
    let r2z (a b z : ℝ) := z - 2 * (s0 * k * a + b - s * k * z) / D * (-s * k)
    r2a (r1a s0 c 0) (r1b s0 c 0) (r1z s0 c 0) = 0 ∧
    r2b (r1a s0 c 0) (r1b s0 c 0) (r1z s0 c 0) = 0 ∧
    r2z (r1a s0 c 0) (r1b s0 c 0) (r1z s0 c 0) = s ∧
    r2a (r1a 0 0 1) (r1b 0 0 1) (r1z 0 0 1) = s * s0 ∧
    r2b (r1a 0 0 1) (r1b 0 0 1) (r1z 0 0 1) = -s * c ∧
    r2z (r1a 0 0 1) (r1b 0 0 1) (r1z 0 0 1) = 0 := by
  intro k D r1a r1b r1z r2a r2b r2z
  have h1s : 1 + s0 ^ 2 ≠ 0 := by positivity
  have hD : D ≠ 0 := by dsimp only [D]; positivity
  have hDval : D = (4 - 2 * r2 * c) / (1 + s0 ^ 2) := by
    dsimp only [D, k]; field_simp [h1s]; grind
  have h4 : 4 - 2 * r2 * c ≠ 0 := by
    intro h0; rw [h0, zero_div] at hDval; exact hD hDval
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (dsimp only [r2a, r2b, r2z, r1a, r1b, r1z]; rw [hDval]; dsimp only [k];
      field_simp [h1s, h4]; grind)

variable {m : ℕ} [NeZero m]

def dblK (θ : ℝ) : ℝ := (cos θ - √2) / (1 + sin θ ^ 2)
def dblZ (θ : ℝ) : ℝ := sin θ * dblK θ
def dblX (θ : ℝ) : ℝ := cos θ - sin θ * dblZ θ

def dblC (α θ s : ℝ) (w : E m) : E m := dblX θ • dir2 α + (s * dblZ θ) • w

theorem dbl_unit (θ : ℝ) : dblX θ ^ 2 + dblZ θ ^ 2 = 1 := by
  have hp : 1 + sin θ ^ 2 ≠ 0 := by positivity
  unfold dblX dblZ dblK
  field_simp [hp]
  have h1 := sin_sq_add_cos_sq θ
  have h2 : (√2 : ℝ) ^ 2 = 2 := sq_sqrt (by norm_num)
  grind

theorem dblC_norm_sq {α θ s : ℝ} {w : E m} (hs : s ^ 2 = 1)
    (hw : inner ℝ w w = 1) (hwe0 : inner ℝ w e0 = 0) (hwe1 : inner ℝ w e1 = 0) :
    inner ℝ (dblC α θ s w) (dblC α θ s w) = 1 := by
  have hwd : inner ℝ (dir2 α) w = 0 := inner_dir2_of_orth hwe0 hwe1 α
  have hdw : inner ℝ w (dir2 α) = 0 := by rw [real_inner_comm, hwd]
  simp only [dblC, inner_add_left, inner_add_right, real_inner_smul_left, inner_smul_right,
    dir2_norm_sq, hw, hwd, hdw, mul_one, mul_zero, add_zero, zero_add]
  linear_combination dbl_unit θ + dblZ θ ^ 2 * hs

theorem dbl_turn_action {α θ s : ℝ} {w : E m} (hs0 : sin θ ≠ 0) (hs : s ^ 2 = 1)
    (hw : inner ℝ w w = 1) (hwe0 : inner ℝ w e0 = 0) (hwe1 : inner ℝ w e1 = 0) :
    let A := dir2 (m := m) (α - θ)
    let B := dir2 (m := m) (α + θ)
    let C := dblC α θ s w
    A ≠ C ∧ C ≠ B ∧
    refl C B (refl A C A) = B ∧
    refl C B (refl A C (left2 (α - θ))) = s • w ∧
    refl C B (refl A C w) = (-s) • left2 (α + θ) := by
  intro A B C
  let u := dir2 (m := m) α
  let v := left2 (m := m) α
  have huu : inner ℝ u u = 1 := dir2_norm_sq α
  have hvv : inner ℝ v v = 1 := left2_norm_sq α
  have huv : inner ℝ u v = 0 := by simp [u, v, dir2_left2]
  have hvu : inner ℝ v u = 0 := by rw [real_inner_comm, huv]
  have huw : inner ℝ u w = 0 := inner_dir2_of_orth hwe0 hwe1 α
  have hwu : inner ℝ w u = 0 := by rw [real_inner_comm, huw]
  have hvw : inner ℝ v w = 0 := inner_left2_of_orth hwe0 hwe1 α
  have hwv : inner ℝ w v = 0 := by rw [real_inner_comm, hvw]
  let k := dblK θ
  let D := 1 + (1 + sin θ ^ 2) * k ^ 2
  have hDpos : 0 < D := by positivity
  have hCA : C - A = sin θ • ((-sin θ * k) • u + (1 : ℝ) • v + (s * k) • w) := by
    change dblX θ • u + (s * dblZ θ) • w - dir2 (α - θ) = _
    rw [dir2_sub]
    unfold dblX dblZ
    change (cos θ - sin θ * (sin θ * k)) • u + (s * (sin θ * k)) • w -
      (cos θ • u + (-sin θ) • v) = _
    module
  have hBC : B - C = sin θ • ((sin θ * k) • u + (1 : ℝ) • v + (-s * k) • w) := by
    change dir2 (α + θ) - (dblX θ • u + (s * dblZ θ) • w) = _
    rw [dir2_add]
    unfold dblX dblZ
    change (cos θ • u + sin θ • v) -
      ((cos θ - sin θ * (sin θ * k)) • u + (s * (sin θ * k)) • w) = _
    module
  have hnorm1 : ‖C - A‖ ^ 2 = sin θ ^ 2 * D := by
    rw [← real_inner_self_eq_norm_sq, hCA, real_inner_smul_left, inner_smul_right]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, inner_smul_right,
      huu, hvv, hw, huv, hvu, huw, hwu, hvw, hwv, mul_one, mul_zero, add_zero, zero_add]
    dsimp only [D]
    linear_combination sin θ ^ 2 * k ^ 2 * hs
  have hnorm2 : ‖B - C‖ ^ 2 = sin θ ^ 2 * D := by
    rw [← real_inner_self_eq_norm_sq, hBC, real_inner_smul_left, inner_smul_right]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, inner_smul_right,
      huu, hvv, hw, huv, hvu, huw, hwu, hvw, hwv, mul_one, mul_zero, add_zero, zero_add]
    dsimp only [D]
    linear_combination sin θ ^ 2 * k ^ 2 * hs
  have hne1 : A ≠ C := by
    intro h
    have h0 : ‖C - A‖ ^ 2 = 0 := by rw [h, sub_self, norm_zero, zero_pow two_ne_zero]
    rw [hnorm1] at h0
    exact (mul_pos (sq_pos_of_ne_zero hs0) hDpos).ne' h0
  have hne2 : C ≠ B := by
    intro h
    have h0 : ‖B - C‖ ^ 2 = 0 := by rw [h, sub_self, norm_zero, zero_pow two_ne_zero]
    rw [hnorm2] at h0
    exact (mul_pos (sq_pos_of_ne_zero hs0) hDpos).ne' h0
  have href1 (a b c : ℝ) :
      refl A C (a • u + b • v + c • w) =
        (a - 2 * (-sin θ * k * a + b + s * k * c) / D * (-sin θ * k)) • u +
        (b - 2 * (-sin θ * k * a + b + s * k * c) / D) • v +
        (c - 2 * (-sin θ * k * a + b + s * k * c) / D * (s * k)) • w := by
    unfold refl
    rw [hnorm1, hCA, real_inner_smul_left]
    have hin : inner ℝ ((-sin θ * k) • u + (1 : ℝ) • v + (s * k) • w) (a • u + b • v + c • w) =
        -sin θ * k * a + b + s * k * c := by
      simp only [inner_add_left, inner_add_right, real_inner_smul_left, inner_smul_right,
        huu, hvv, hw, huv, hvu, huw, hwu, hvw, hwv, mul_one, mul_zero, add_zero, zero_add]
      ring
    rw [hin, smul_smul, show 2 * (sin θ * (-sin θ * k * a + b + s * k * c)) /
        (sin θ ^ 2 * D) * sin θ = 2 * (-sin θ * k * a + b + s * k * c) / D by
      field_simp [hs0, hDpos.ne']]
    module
  have href2 (a b c : ℝ) :
      refl C B (a • u + b • v + c • w) =
        (a - 2 * (sin θ * k * a + b - s * k * c) / D * (sin θ * k)) • u +
        (b - 2 * (sin θ * k * a + b - s * k * c) / D) • v +
        (c - 2 * (sin θ * k * a + b - s * k * c) / D * (-s * k)) • w := by
    unfold refl
    rw [hnorm2, hBC, real_inner_smul_left]
    have hin : inner ℝ ((sin θ * k) • u + (1 : ℝ) • v + (-s * k) • w) (a • u + b • v + c • w) =
        sin θ * k * a + b - s * k * c := by
      simp only [inner_add_left, inner_add_right, real_inner_smul_left, inner_smul_right,
        huu, hvv, hw, huv, hvu, huw, hwu, hvw, hwv, mul_one, mul_zero, add_zero, zero_add]
      ring
    rw [hin, smul_smul, show 2 * (sin θ * (sin θ * k * a + b - s * k * c)) /
        (sin θ ^ 2 * D) * sin θ = 2 * (sin θ * k * a + b - s * k * c) / D by
      field_simp [hs0, hDpos.ne']]
    module
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ :=
    dbl_scalar_identities (cos θ) (sin θ) (√2) s (sin_sq_add_cos_sq θ) (sq_sqrt (by norm_num)) hs
  refine ⟨hne1, hne2, ?_, ?_, ?_⟩
  · rw [refl_left (dir2_norm_sq _) (dblC_norm_sq hs hw hwe0 hwe1) hne1,
      refl_left (dblC_norm_sq hs hw hwe0 hwe1) (dir2_norm_sq _) hne2]
  · have hja : left2 (m := m) (α - θ) = sin θ • u + cos θ • v + (0 : ℝ) • w := by
      rw [left2_sub]; simp [u, v]
    rw [hja, href1, href2]
    dsimp only [D, k, dblK]
    dsimp only at h1 h2 h3
    rw [h1, h2, h3]; module
  · have hw0 : w = (0 : ℝ) • u + (0 : ℝ) • v + (1 : ℝ) • w := by module
    have hjb : (-s) • left2 (m := m) (α + θ) = (s * sin θ) • u + (-s * cos θ) • v + (0 : ℝ) • w := by
      rw [left2_add]; dsimp only [u, v]; module
    conv_lhs => rw [hw0]
    rw [href1, href2, hjb]
    dsimp only [D, k, dblK]
    dsimp only at h4 h5 h6
    rw [h4, h5, h6]

theorem dbl_turn_fix_orth {α θ s : ℝ} {w x : E m}
    (hxe0 : inner ℝ x e0 = 0) (hxe1 : inner ℝ x e1 = 0) (hxw : inner ℝ x w = 0) :
    let A := dir2 (m := m) (α - θ)
    let B := dir2 (m := m) (α + θ)
    let C := dblC α θ s w
    refl C B (refl A C x) = x := by
  intro A B C
  have hd (φ : ℝ) : inner ℝ (dir2 (m := m) φ) x = 0 := inner_dir2_of_orth hxe0 hxe1 φ
  have hc : inner ℝ C x = 0 := by
    rw [real_inner_comm]
    have hda : inner ℝ x (dir2 α) = 0 := by rw [real_inner_comm]; exact hd α
    simp [C, dblC, inner_add_right, inner_smul_right, hda, hxw]
  rw [refl_orth (hd _) hc, refl_orth hc (hd _)]

/-- The 7 unit directions of the symmetric quarter-turn chain realizing U_w^s on a side of angle α. -/
def qDir (α θ s : ℝ) (w : E m) : Fin 7 → E m
  | 0 => dir2 (α - 3 * θ)
  | 1 => dblC (α - 2 * θ) θ s w
  | 2 => dir2 (α - θ)
  | 3 => dblC α θ (-s) w
  | 4 => dir2 (α + θ)
  | 5 => dblC (α + 2 * θ) θ s w
  | 6 => dir2 (α + 3 * θ)

def qWeight : Fin 7 → ℝ := ![1, 1, 1, 2, 1, 1, 1]

def qScale (θ : ℝ) : ℝ := 2 * cos (3 * θ) + 2 * cos θ + 2 * dblX θ * cos (2 * θ) + 2 * dblX θ

theorem qSum (α θ s : ℝ) (w : E m) :
    ∑ i : Fin 7, qWeight i • qDir α θ s w i = qScale θ • dir2 α := by
  simp only [Fin.sum_univ_seven, qWeight, qDir, dblC, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  rw [dir2_sub α (3 * θ), dir2_sub α (2 * θ), dir2_sub α θ,
    dir2_add α θ, dir2_add α (2 * θ), dir2_add α (3 * θ)]
  unfold qScale
  module

theorem qScale_limit : Tendsto (qScale) (𝓝 0) (𝓝 8) := by
  have hX : Tendsto dblX (𝓝 0) (𝓝 1) := by
    unfold dblX dblZ dblK
    have hc : Continuous (fun θ : ℝ => cos θ - sin θ * (sin θ * ((cos θ - √2) / (1 + sin θ ^ 2)))) :=
      continuous_cos.sub (continuous_sin.mul (continuous_sin.mul
        ((continuous_cos.sub continuous_const).div (continuous_const.add (continuous_sin.pow 2))
          (fun θ => by positivity))))
    simpa using hc.tendsto 0
  have h1 : Tendsto (fun θ : ℝ => cos (3 * θ)) (𝓝 0) (𝓝 1) := by
    have hc : Continuous (fun θ : ℝ => cos (3 * θ)) :=
      continuous_cos.comp (continuous_const.mul continuous_id)
    simpa using hc.tendsto 0
  have h2 : Tendsto (fun θ : ℝ => cos (2 * θ)) (𝓝 0) (𝓝 1) := by
    have hc : Continuous (fun θ : ℝ => cos (2 * θ)) :=
      continuous_cos.comp (continuous_const.mul continuous_id)
    simpa using hc.tendsto 0
  have h3 : Tendsto (fun θ : ℝ => cos θ) (𝓝 0) (𝓝 1) := by simpa using continuous_cos.tendsto 0
  have htot := ((((h1.const_mul 2).add (h3.const_mul 2)).add
    ((hX.const_mul 2).mul h2)).add (hX.const_mul 2))
  have h8 : (2 * 1 + 2 * 1 + 2 * 1 * 1 + 2 * 1 : ℝ) = 8 := by norm_num
  rw [h8] at htot
  exact htot

theorem dblK_limit : Tendsto dblK (𝓝 0) (𝓝 (1 - √2)) := by
  have hc : Continuous dblK :=
    (continuous_cos.sub continuous_const).div (continuous_const.add (continuous_sin.pow 2))
      (fun θ => by positivity)
  simpa [dblK] using hc.tendsto 0

def qLimSign (s : ℝ) : Fin 6 → ℝ
  | 0 => s
  | 1 => -s
  | 2 => -s
  | 3 => s
  | 4 => s
  | 5 => -s

/-- Scaled interior outward normal (v_{j-1} - v_j) / sin θ limits as θ → 0+ to -left2 α ± (√2 - 1) w. -/
def qLimNormal (α s : ℝ) (w : E m) (j : Fin 6) : E m :=
  -left2 α + (qLimSign s j * (√2 - 1)) • w

theorem qNormal_limit {α s : ℝ} {w : E m} (j : Fin 6) :
    Tendsto (fun θ => (sin θ)⁻¹ • (qDir α θ s w j.castSucc - qDir α θ s w j.succ))
      (𝓝[>] 0) (𝓝 (qLimNormal α s w j)) := by
  have hsin_ne : ∀ᶠ θ in 𝓝[>] (0 : ℝ), sin θ ≠ 0 := by
    filter_upwards [Ioo_mem_nhdsGT pi_pos] with θ hθ
    exact (sin_pos_of_pos_of_lt_pi hθ.1 hθ.2).ne'
  have hK : Tendsto dblK (𝓝[>] 0) (𝓝 (1 - √2)) := dblK_limit.mono_left nhdsWithin_le_nhds
  have hS : Tendsto sin (𝓝[>] 0) (𝓝 0) := by
    simpa using continuous_sin.tendsto 0 |>.mono_left nhdsWithin_le_nhds
  have hdir (c : ℝ) : Tendsto (fun θ => dir2 (m := m) (α + c * θ)) (𝓝[>] 0) (𝓝 (dir2 α)) := by
    have hc : Continuous (fun θ => dir2 (m := m) (α + c * θ)) := by
      unfold dir2
      exact ((continuous_cos.comp (continuous_const.add (continuous_const.mul continuous_id))).smul
        continuous_const).add
        ((continuous_sin.comp (continuous_const.add (continuous_const.mul continuous_id))).smul
        continuous_const)
    simpa using hc.tendsto 0 |>.mono_left nhdsWithin_le_nhds
  have hleft (c : ℝ) : Tendsto (fun θ => left2 (m := m) (α + c * θ)) (𝓝[>] 0) (𝓝 (left2 α)) := by
    have hc : Continuous (fun θ => left2 (m := m) (α + c * θ)) := by
      unfold left2
      exact (((continuous_sin.comp (continuous_const.add (continuous_const.mul continuous_id))).neg).smul
        continuous_const).add
        ((continuous_cos.comp (continuous_const.add (continuous_const.mul continuous_id))).smul
        continuous_const)
    simpa using hc.tendsto 0 |>.mono_left nhdsWithin_le_nhds
  have hCA_lim (c t : ℝ) :
      Tendsto (fun θ => (sin θ)⁻¹ • (dir2 (m := m) (α + c * θ - θ) - dblC (α + c * θ) θ t w))
        (𝓝[>] 0) (𝓝 (-left2 α + (t * (√2 - 1)) • w)) := by
    have h1 : ∀ᶠ θ in 𝓝[>] (0 : ℝ),
        (sin θ)⁻¹ • (dir2 (m := m) (α + c * θ - θ) - dblC (α + c * θ) θ t w) =
          (sin θ * dblK θ) • dir2 (α + c * θ) + (-left2 (α + c * θ)) + (-(t * dblK θ)) • w := by
      filter_upwards [hsin_ne] with θ hne
      rw [dir2_sub, dblC]
      unfold dblX dblZ
      have he : (cos θ • dir2 (m := m) (α + c * θ) + (-sin θ) • left2 (α + c * θ)) -
          ((cos θ - sin θ * (sin θ * dblK θ)) • dir2 (α + c * θ) + (t * (sin θ * dblK θ)) • w) =
          sin θ • ((sin θ * dblK θ) • dir2 (α + c * θ) + (-left2 (α + c * θ)) + (-(t * dblK θ)) • w) := by
        module
      rw [he, smul_smul, inv_mul_cancel₀ hne, one_smul]
    apply Tendsto.congr' (h1.mono fun _ h => h.symm)
    have ht := (((hS.mul hK).smul (hdir c)).add (hleft c).neg).add
      ((hK.const_mul t).neg.smul (tendsto_const_nhds (x := w)))
    simpa [zero_mul, zero_smul, zero_add, show -(t * (1 - √2)) = t * (√2 - 1) by ring] using ht
  have hCB_lim (c t : ℝ) :
      Tendsto (fun θ => (sin θ)⁻¹ • (dblC (α + c * θ) θ t w - dir2 (m := m) (α + c * θ + θ)))
        (𝓝[>] 0) (𝓝 (-left2 α + (-t * (√2 - 1)) • w)) := by
    have h1 : ∀ᶠ θ in 𝓝[>] (0 : ℝ),
        (sin θ)⁻¹ • (dblC (α + c * θ) θ t w - dir2 (m := m) (α + c * θ + θ)) =
          (-(sin θ * dblK θ)) • dir2 (α + c * θ) + (-left2 (α + c * θ)) + (t * dblK θ) • w := by
      filter_upwards [hsin_ne] with θ hne
      rw [dir2_add, dblC]
      unfold dblX dblZ
      have he : ((cos θ - sin θ * (sin θ * dblK θ)) • dir2 (α + c * θ) +
            (t * (sin θ * dblK θ)) • w) -
          (cos θ • dir2 (α + c * θ) + sin θ • left2 (α + c * θ)) =
          sin θ • ((-(sin θ * dblK θ)) • dir2 (α + c * θ) + (-left2 (α + c * θ)) + (t * dblK θ) • w) := by
        module
      rw [he, smul_smul, inv_mul_cancel₀ hne, one_smul]
    apply Tendsto.congr' (h1.mono fun _ h => h.symm)
    have ht := ((((hS.mul hK).neg).smul (hdir c)).add (hleft c).neg).add
      ((hK.const_mul t).smul (tendsto_const_nhds (x := w)))
    simpa [zero_mul, neg_zero, zero_smul, zero_add, show t * (1 - √2) = -t * (√2 - 1) by ring] using ht
  fin_cases j
  · refine (hCA_lim (-2) s).congr fun θ => ?_
    change _ = (sin θ)⁻¹ • (dir2 (α - 3 * θ) - dblC (α - 2 * θ) θ s w)
    congr 2 <;> congr 1 <;> ring
  · refine (hCB_lim (-2) s).congr fun θ => ?_
    change _ = (sin θ)⁻¹ • (dblC (α - 2 * θ) θ s w - dir2 (α - θ))
    congr 2 <;> congr 1 <;> ring
  · refine (hCA_lim 0 (-s)).congr fun θ => ?_
    change _ = (sin θ)⁻¹ • (dir2 (α - θ) - dblC α θ (-s) w)
    congr 2 <;> congr 1 <;> ring
  · have h := hCB_lim 0 (-s)
    have hlim : -left2 (m := m) α + (- -s * (√2 - 1)) • w = qLimNormal α s w 3 := by
      simp [qLimNormal, qLimSign]
    rw [hlim] at h
    refine h.congr fun θ => ?_
    change _ = (sin θ)⁻¹ • (dblC α θ (-s) w - dir2 (α + θ))
    congr 2 <;> congr 1 <;> ring
  · refine (hCA_lim 2 s).congr fun θ => ?_
    change _ = (sin θ)⁻¹ • (dir2 (α + θ) - dblC (α + 2 * θ) θ s w)
    rw [show α + 2 * θ - θ = α + θ by ring]
  · refine (hCB_lim 2 s).congr fun θ => ?_
    change _ = (sin θ)⁻¹ • (dblC (α + 2 * θ) θ s w - dir2 (α + 3 * θ))
    rw [show α + 2 * θ + θ = α + 3 * θ by ring]

theorem qLimNormal_inner_pos {α s : ℝ} {w : E m} (hs : s ^ 2 = 1)
    (hw : inner ℝ w w = 1) (hwe0 : inner ℝ w e0 = 0) (hwe1 : inner ℝ w e1 = 0)
    (j k : Fin 6) : 0 < inner ℝ (qLimNormal α s w j) (qLimNormal α s w k) := by
  have hlw : inner ℝ (left2 (m := m) α) w = 0 := inner_left2_of_orth hwe0 hwe1 α
  have hwl : inner ℝ w (left2 (m := m) α) = 0 := by rw [real_inner_comm, hlw]
  have hsqrt : (√2 : ℝ) ^ 2 = 2 := sq_sqrt (by norm_num)
  have hgt : (1.4 : ℝ) < √2 := by nlinarith [sqrt_nonneg 2]
  have hlt : √2 < (1.5 : ℝ) := by nlinarith [sqrt_nonneg 2]
  fin_cases j <;> fin_cases k <;>
    simp only [qLimNormal, qLimSign, inner_add_left, inner_add_right, inner_neg_left, inner_neg_right,
      real_inner_smul_left, inner_smul_right, left2_norm_sq, hw, hlw, hwl,
      mul_one, mul_zero, add_zero, neg_neg] <;>
    nlinarith [hs, hsqrt, hgt, hlt]

end DoubleTurn

end MinkowskiBilliard.V3
