module

public import MinkowskiBilliardLean.V4.SharpOrder4Base

@[expose] public section

namespace MinkowskiBilliard.V4

open scoped Topology ContDiff
open Real Set Filter V3 V3.Planar

noncomputable section

/-! ## Equilateral base geometry & smooth 9-variable map `F_map` for `SharpOrder4` -/

/-- Base table outer-normal angles `ψ₀ j = 2πj/3`. -/
def ψ₀ (j : Fin 3) : ℝ := j.val * (2 * π / 3)

/-- Base norm support angles `φ₀ j = 5π/6 + 2πj/3`. -/
def φ₀ (j : Fin 3) : ℝ := 5 * π / 6 + j.val * (2 * π / 3)

/-- Fixed transverse chart axes: `true` (`y`-axis) on table arcs, `false` (`x`-axis) on norm arcs. -/
def b₀ : Axis := fun i => !i.2

def givenAng₀ (side : Bool) (j : Fin 3) : ℝ := if side then φ₀ j else ψ₀ j
def freeAng₀ (side : Bool) (j : Fin 3) : ℝ := if side then ψ₀ j else φ₀ j

/-- Base free even `StrongGauge` with exact equilateral radius of curvature `ρ = 4` (`h = 1, h' = 0, h'' = 3`). -/
def freeHexBase (side : Bool) : P → ℝ := if side then hexGauge (-π / 2) else hexGauge (π / 3)

/-- Base given even `StrongGauge`: Euclidean norm (`h = 1, h' = 0, h'' = 0`, `ρ = 1`). -/
def givenBase : P → ℝ := fun x => ‖x‖

theorem givenBase_strong : StrongGauge givenBase := by
  refine strongGauge_of_angular_pos (fun a ha x => by simp [givenBase, norm_smul, Real.norm_of_nonneg ha])
    (fun x hx => (contDiffAt_id.norm ℝ hx)) (fun t => by simp [givenBase, direction_norm]) fun t => ?_
  have hconst : givenBase ∘ direction = fun _ => (1 : ℝ) := funext fun u => by simp [givenBase, direction_norm]
  rw [hconst, iteratedDeriv_const]; simp [givenBase, direction_norm]

theorem givenBase_hom : Homogeneous givenBase := fun a x => by
  simp [givenBase, norm_smul]

theorem freeHexBase_strong (side : Bool) : StrongGauge (freeHexBase side) := by
  cases side <;> exact hexGauge_strong _

theorem freeHexBase_hom (side : Bool) : Homogeneous (freeHexBase side) := by
  cases side <;> exact hexGauge_hom _

theorem freeHexBase_jets (side : Bool) (j : Fin 3) :
    freeHexBase side (direction (freeAng₀ side j)) = 1 ∧
    deriv (freeHexBase side ∘ direction) (freeAng₀ side j) = 0 ∧
    iteratedDeriv 2 (freeHexBase side ∘ direction) (freeAng₀ side j) = 3 := by
  cases side
  · have hang : freeAng₀ false j = π / 3 + π / 2 + j.val * (2 * π / 3) := by
      simp [freeAng₀, φ₀]; ring
    rw [hang]; exact hexGauge_equilateral_jets (π / 3) j
  · have hang : freeAng₀ true j = -π / 2 + π / 2 + j.val * (2 * π / 3) := by
      simp [freeAng₀, ψ₀]; ring
    rw [hang]; exact hexGauge_equilateral_jets (-π / 2) j

/-! ### Exact trigonometric values at `ψ₀` and `φ₀` -/

theorem cos_ψ₀ :
    Real.cos (ψ₀ 0) = 1 ∧ Real.cos (ψ₀ 1) = -1 / 2 ∧ Real.cos (ψ₀ 2) = -1 / 2 := by
  refine ⟨by simp [ψ₀], ?_, ?_⟩
  · have h : ψ₀ 1 = π - π / 3 := by simp [ψ₀]; ring
    rw [h, Real.cos_pi_sub, Real.cos_pi_div_three]; ring
  · have h : ψ₀ 2 = π / 3 + π := by simp [ψ₀]; ring
    rw [h, Real.cos_add_pi, Real.cos_pi_div_three]; ring

theorem sin_ψ₀ :
    Real.sin (ψ₀ 0) = 0 ∧ Real.sin (ψ₀ 1) = √3 / 2 ∧ Real.sin (ψ₀ 2) = -√3 / 2 := by
  refine ⟨by simp [ψ₀], ?_, ?_⟩
  · have h : ψ₀ 1 = π - π / 3 := by simp [ψ₀]; ring
    rw [h, Real.sin_pi_sub, Real.sin_pi_div_three]
  · have h : ψ₀ 2 = π / 3 + π := by simp [ψ₀]; ring
    rw [h, Real.sin_add_pi, Real.sin_pi_div_three]; ring

theorem cos_φ₀ :
    Real.cos (φ₀ 0) = -√3 / 2 ∧ Real.cos (φ₀ 1) = 0 ∧ Real.cos (φ₀ 2) = √3 / 2 := by
  refine ⟨?_, ?_, ?_⟩
  · have h : φ₀ 0 = π - π / 6 := by simp [φ₀]; ring
    rw [h, Real.cos_pi_sub, Real.cos_pi_div_six]; ring
  · have h : φ₀ 1 = π / 2 + π := by simp [φ₀]; ring
    rw [h, Real.cos_add_pi, Real.cos_pi_div_two]; ring
  · have h : φ₀ 2 = π / 6 + 2 * π := by simp [φ₀]; ring
    rw [h, Real.cos_add_two_pi, Real.cos_pi_div_six]

theorem sin_φ₀ :
    Real.sin (φ₀ 0) = 1 / 2 ∧ Real.sin (φ₀ 1) = -1 ∧ Real.sin (φ₀ 2) = 1 / 2 := by
  refine ⟨?_, ?_, ?_⟩
  · have h : φ₀ 0 = π - π / 6 := by simp [φ₀]; ring
    rw [h, Real.sin_pi_sub, Real.sin_pi_div_six]
  · have h : φ₀ 1 = π / 2 + π := by simp [φ₀]; ring
    rw [h, Real.sin_add_pi, Real.sin_pi_div_two]
  · have h : φ₀ 2 = π / 6 + 2 * π := by simp [φ₀]; ring
    rw [h, Real.sin_add_two_pi, Real.sin_pi_div_six]

theorem eq_chord_base (j : Fin 3) :
    direction (ψ₀ (j + 1)) - direction (ψ₀ j) = √3 • direction (φ₀ j) := by
  have hsq : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  fin_cases j <;> (ext c; fin_cases c <;>
    simp [direction, cos_ψ₀.1, cos_ψ₀.2.1, cos_ψ₀.2.2, sin_ψ₀.1, sin_ψ₀.2.1, sin_ψ₀.2.2,
      cos_φ₀.1, cos_φ₀.2.1, cos_φ₀.2.2, sin_φ₀.1, sin_φ₀.2.1, sin_φ₀.2.2] <;>
    nlinarith [hsq])

theorem eq_jump_base (j : Fin 3) :
    direction (φ₀ (j - 1)) - direction (φ₀ j) = √3 • direction (ψ₀ j) := by
  have hsq : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hm1 : (-1 : Fin 3) = 2 := by decide
  fin_cases j <;> (ext c; fin_cases c <;>
    simp [hm1, direction, cos_ψ₀.1, cos_ψ₀.2.1, cos_ψ₀.2.2, sin_ψ₀.1, sin_ψ₀.2.1, sin_ψ₀.2.2,
      cos_φ₀.1, cos_φ₀.2.1, cos_φ₀.2.2, sin_φ₀.1, sin_φ₀.2.1, sin_φ₀.2.2] <;>
    nlinarith [hsq])

theorem eq_dir_sum_ψ₀ : direction (ψ₀ 0) + direction (ψ₀ 1) + direction (ψ₀ 2) = 0 := by
  ext c; fin_cases c <;>
    simp [direction, cos_ψ₀.1, cos_ψ₀.2.1, cos_ψ₀.2.2, sin_ψ₀.1, sin_ψ₀.2.1, sin_ψ₀.2.2] <;> ring

theorem eq_dir_sum_φ₀ : direction (φ₀ 0) + direction (φ₀ 1) + direction (φ₀ 2) = 0 := by
  ext c; fin_cases c <;>
    (simp [direction, cos_φ₀.1, cos_φ₀.2.1, cos_φ₀.2.2, sin_φ₀.1, sin_φ₀.2.1, sin_φ₀.2.2]; try ring)

theorem givenAng₀_sep (side : Bool) :
    ∀ i j : Fin 3, i ≠ j →
      1 ≤ ‖direction (givenAng₀ side i) - direction (givenAng₀ side j)‖ ∧
      1 ≤ ‖direction (givenAng₀ side i) + direction (givenAng₀ side j)‖ := by
  have hsq : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hnorm_ge (x : P) (h : 1 ≤ x 0 ^ 2 + x 1 ^ 2) : 1 ≤ ‖x‖ := by
    have h1 : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
    nlinarith [norm_nonneg x]
  intro i j hij
  cases side <;> fin_cases i <;> fin_cases j <;>
    try exact absurd rfl hij
  all_goals
    refine ⟨hnorm_ge _ ?_, hnorm_ge _ ?_⟩ <;>
      simp only [PiLp.sub_apply, PiLp.add_apply, givenAng₀, Bool.false_eq_true, ↓reduceIte,
        direction, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.zero_eta, Fin.mk_one,
        show (⟨2, by omega⟩ : Fin 3) = 2 from rfl,
        cos_ψ₀.1, cos_ψ₀.2.1, cos_ψ₀.2.2, sin_ψ₀.1, sin_ψ₀.2.1, sin_ψ₀.2.2,
        cos_φ₀.1, cos_φ₀.2.1, cos_φ₀.2.2, sin_φ₀.1, sin_φ₀.2.1, sin_φ₀.2.2] <;>
      nlinarith [hsq]

/-! ### Smooth local angle recovery `angleNear` -/

/-- Smooth local angle of a vector `v : P` near reference angle `t₀ : ℝ`. -/
def angleNear (t₀ : ℝ) (v : P) : ℝ :=
  t₀ + Real.arctan (inner ℝ (rot90 (direction t₀)) v / inner ℝ (direction t₀) v)

theorem direction_angleNear {t₀ : ℝ} {v : P} (hpos : 0 < inner ℝ (direction t₀) v) :
    ‖v‖ • direction (angleNear t₀ v) = v := by
  set x := inner ℝ (direction t₀) v
  set y := inner ℝ (rot90 (direction t₀)) v
  have hv_decomp : v = x • direction t₀ + y • rot90 (direction t₀) := direction_decomp t₀ v
  have hnorm_sq : ‖v‖ ^ 2 = x ^ 2 + y ^ 2 := by
    conv_lhs => rw [hv_decomp]
    rw [norm_add_sq_real, norm_smul, norm_smul, direction_norm,
      show ‖rot90 (direction t₀)‖ = 1 by
        rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
        simp [rot90_apply, direction, Real.norm_eq_abs, sq_abs, Real.sin_sq_add_cos_sq],
      mul_one, mul_one, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs,
      inner_smul_left, inner_smul_right,
      show inner ℝ (direction t₀) (rot90 (direction t₀)) = 0 by
        simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, rot90_apply, direction]; ring]
    ring
  have h1sq : 1 + (y / x) ^ 2 = ‖v‖ ^ 2 / x ^ 2 := by
    rw [hnorm_sq]; field_simp [hpos.ne']
  have hsqrt : √(1 + (y / x) ^ 2) = ‖v‖ / x := by
    rw [h1sq, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (norm_nonneg v), Real.sqrt_sq hpos.le]
  have hcos : Real.cos (Real.arctan (y / x)) = x / ‖v‖ := by
    rw [Real.cos_arctan, hsqrt, one_div, inv_div]
  have hsin : Real.sin (Real.arctan (y / x)) = y / ‖v‖ := by
    have hnorm_pos : 0 < ‖v‖ := by nlinarith [norm_nonneg v, sq_nonneg y]
    rw [Real.sin_arctan, hsqrt]; field_simp [hpos.ne', hnorm_pos.ne']
  have hdir_add (α β : ℝ) : direction (α + β) = Real.cos β • direction α + Real.sin β • rot90 (direction α) := by
    ext c; fin_cases c <;> simp [direction, rot90_apply, Real.cos_add, Real.sin_add] <;> ring
  have hnorm_pos : 0 < ‖v‖ := by nlinarith [norm_nonneg v, sq_nonneg y]
  rw [angleNear, hdir_add, hcos, hsin, smul_add, smul_smul, smul_smul,
    mul_div_cancel₀ _ hnorm_pos.ne', mul_div_cancel₀ _ hnorm_pos.ne', ← hv_decomp]

theorem angleNear_self (t₀ : ℝ) {c : ℝ} (_hc : 0 < c) : angleNear t₀ (c • direction t₀) = t₀ := by
  have h1 : inner ℝ (rot90 (direction t₀)) (c • direction t₀) = 0 := by
    rw [inner_smul_right]
    have : inner ℝ (rot90 (direction t₀)) (direction t₀) = 0 := by
      simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, rot90_apply, direction]; ring
    rw [this, mul_zero]
  simp [angleNear, h1]

theorem contDiffAt_angleNear {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {t₀ : ℝ} {f : E → P} {x : E} (hf : ContDiffAt ℝ ∞ f x)
    (hne : inner ℝ (direction t₀) (f x) ≠ 0) :
    ContDiffAt ℝ ∞ (fun z => angleNear t₀ (f z)) x := by
  have h1 : ContDiffAt ℝ ∞ (fun z => inner ℝ (rot90 (direction t₀)) (f z)) x :=
    (innerSL ℝ (rot90 (direction t₀))).contDiff.contDiffAt.comp x hf
  have h2 : ContDiffAt ℝ ∞ (fun z => inner ℝ (direction t₀) (f z)) x :=
    (innerSL ℝ (direction t₀)).contDiff.contDiffAt.comp x hf
  exact contDiffAt_const.add ((Real.contDiff_arctan.contDiffAt).comp x (h1.div h2 hne))

/-! ### Smooth 9-variable configuration & residual map `F_map` -/

/-- All geometric quantities built smoothly from `(J : Jet5Ang, u : Fin 9 → ℝ)` for a given `side`. -/
structure SharpData where
  θ : Fin 3 → ℝ
  α_f : Fin 3 → ℝ
  q_g : Fin 3 → P
  w_f : Fin 3 → P
  c_len : Fin 3 → ℝ
  X : Idx → P
  ang : Idx → ℝ
  d : Jet5
  dv : Six
  ev : Six

/-- Smooth construction of all geometric/jet data from `(J, u)`. -/
def dvFree (side : Bool) (dv_g : Fin 3 → ℝ) (ev : Six) (j : Fin 3) : ℝ :=
  if side then
    let mf (k : Fin 3) : ℝ := -ev (k, false) * ev (k, true) / dv_g k
    mf j * mf (j - 1) / mf (j + 1) + ev (j, false) ^ 2 / dv_g j + ev (j - 1, true) ^ 2 / dv_g (j - 1)
  else
    let nf (k : Fin 3) : ℝ := -ev (k, true) * ev (k + 1, false) / dv_g (k + 1)
    nf j * nf (j - 1) / nf (j + 1) + ev (j, false) ^ 2 / dv_g j + ev (j, true) ^ 2 / dv_g (j + 1)

def buildData (side : Bool) (J : Jet5Ang) (u : Fin 9 → ℝ) : SharpData :=
  let θ : Fin 3 → ℝ := fun j => u ⟨j.val, by omega⟩
  let q_g : Fin 3 → P := fun j => J j 0 • direction (θ j) + J j 1 • rot90 (direction (θ j))
  let diff_g : Fin 3 → P := fun j => if side then q_g (j - 1) - q_g j else q_g (j + 1) - q_g j
  let α_f : Fin 3 → ℝ := fun j => angleNear (freeAng₀ side j) (diff_g j)
  let e : Fin 3 → P := fun j => direction (θ j)
  let D : ℝ := det2 (e 1) (e 2)
  let c0 : ℝ := √3
  let c1 : ℝ := -√3 * det2 (e 0) (e 2) / D
  let c2 : ℝ := -√3 * det2 (e 1) (e 0) / D
  let c_len : Fin 3 → ℝ := ![c0, c1, c2]
  let w0 : P := if side then (-(1 / 3 : ℝ)) • ((2 * c0) • e 0 + c1 • e 1)
                else (1 / 3 : ℝ) • ((2 * c1) • e 1 + c2 • e 2)
  let w1 : P := if side then w0 + c0 • e 0 else w0 - c1 • e 1
  let w2 : P := if side then w1 + c1 • e 1 else w1 - c2 • e 2
  let w_f : Fin 3 → P := ![w0, w1, w2]
  let X : Idx → P := fun i => if i.2 = side then q_g i.1 else w_f i.1
  let ang : Idx → ℝ := fun i => if i.2 = side then θ i.1 else α_f i.1
  let d0 : Idx → ℝ := fun i => axisSin (b₀ i) (ang i) / axisCos (b₀ i) (ang i)
  let ev : Six := eEdge b₀ (fun i _ => d0 i)
  let nc : Six := normalCoeff X b₀
  let Jext (j : Fin 3) : Fin 6 → ℝ := fun k => if h : k.val < 5 then J j ⟨k.val, h⟩ else 0
  let dg (j : Fin 3) : Fin 5 → ℝ := graphJet5OfSupport (b₀ (j, side)) (θ j) (Jext j)
  let dv_g (j : Fin 3) : ℝ := nc (j, side) * dg j 1
  let dv_f (j : Fin 3) : ℝ := dvFree side dv_g ev j
  let df1 (j : Fin 3) : ℝ := dv_f j / nc (j, !side)
  let d : Jet5 := fun i =>
    if i.2 = side then dg i.1
    else ![d0 i, df1 i.1, u ⟨i.1.val + 3, by omega⟩, u ⟨i.1.val + 6, by omega⟩, 0]
  { θ := θ, α_f := α_f, q_g := q_g, w_f := w_f, c_len := c_len,
    X := X, ang := ang, d := d, dv := dDiag X b₀ d, ev := eEdge b₀ d }

/-- The 9-variable residual map `F_map side (J, u) = (R3(rayVal 0..3), R4(rayVal 0..4))`. -/
def F_map (side : Bool) (p : Jet5Ang × (Fin 9 → ℝ)) : Fin 9 → ℝ :=
  let D := buildData side p.1 p.2
  fun i =>
    if _h : i.val < 4 then
      R3 D.X b₀ D.d (linFormVec D.dv D.ev (rayVal i.val))
    else
      let x1 := linFormVec D.dv D.ev (rayVal (i.val - 4))
      let x2 := solveBlock4 D.dv D.ev (-rhs2 D.X b₀ D.d x1)
      R4 D.X b₀ D.d x1 x2

/-- Base jet array `baseJ η j3 j4`: equilateral 0..1 jets `(1, 0)`, curvature shifts `[0, η, 3η]`,
and arbitrary 3rd & 4th angular jets `j3, j4`. -/
def baseJ (η : ℝ) (j3 j4 : Fin 3 → ℝ) : Jet5Ang :=
  fun j k =>
    match k with
    | 0 => 1
    | 1 => 0
    | 2 => ![0, η, 3 * η] j
    | 3 => j3 j
    | 4 => j4 j

/-- Base 9-vector `baseU side d3 d4`: equilateral given angles `givenAng₀ side` and free 3rd/4th jets `d3, d4`. -/
def baseU (side : Bool) (d3 d4 : Fin 3 → ℝ) : Fin 9 → ℝ :=
  fun i =>
    if h0 : i.val < 3 then givenAng₀ side ⟨i.val, h0⟩
    else if h1 : i.val < 6 then d3 ⟨i.val - 3, by omega⟩
    else d4 ⟨i.val - 6, by omega⟩

/-! ### Exact algebraic identities for `buildData` -/

/-- `w_f` ALWAYS satisfies the exact linear chord/jump law whenever `det2 e_1 e_2 ≠ 0`! -/
theorem buildData_w_diff (side : Bool) (J : Jet5Ang) (u : Fin 9 → ℝ)
    (hD : det2 (direction (u 1)) (direction (u 2)) ≠ 0) :
    let B := buildData side J u
    (side = true → ∀ j : Fin 3, B.w_f (j + 1) - B.w_f j = B.c_len j • direction (B.θ j)) ∧
    (side = false → ∀ j : Fin 3, B.w_f (j - 1) - B.w_f j = B.c_len j • direction (B.θ j)) := by
  dsimp only [buildData]
  set e0 := direction (u 0)
  set e1 := direction (u 1)
  set e2 := direction (u 2)
  set D := det2 e1 e2
  have hsum : √3 • e0 + (-√3 * det2 e0 e2 / D) • e1 + (-√3 * det2 e1 e0 / D) • e2 = 0 := by
    ext c; fin_cases c <;>
      (simp only [Fin.zero_eta, Fin.mk_one, PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul];
       field_simp [hD]; dsimp only [D, det2]; ring)
  set c0 : ℝ := √3
  set c1 : ℝ := -√3 * det2 e0 e2 / D
  set c2 : ℝ := -√3 * det2 e1 e0 / D
  constructor
  · intro hs; subst hs; intro j
    fin_cases j
    · change (-(1 / 3 : ℝ) • ((2 * c0) • e0 + c1 • e1) + c0 • e0) - (-(1 / 3 : ℝ) • ((2 * c0) • e0 + c1 • e1)) = c0 • e0
      abel
    · change ((-(1 / 3 : ℝ) • ((2 * c0) • e0 + c1 • e1) + c0 • e0) + c1 • e1) - (-(1 / 3 : ℝ) • ((2 * c0) • e0 + c1 • e1) + c0 • e0) = c1 • e1
      abel
    · change (-(1 / 3 : ℝ) • ((2 * c0) • e0 + c1 • e1)) - ((-(1 / 3 : ℝ) • ((2 * c0) • e0 + c1 • e1) + c0 • e0) + c1 • e1) = c2 • e2
      ext c
      have hc := congrArg (fun v : P => v c) hsum
      simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul] at hc ⊢
      linarith
  · intro hs; subst hs; intro j
    fin_cases j
    · change (((1 / 3 : ℝ) • ((2 * c1) • e1 + c2 • e2) - c1 • e1) - c2 • e2) - ((1 / 3 : ℝ) • ((2 * c1) • e1 + c2 • e2)) = c0 • e0
      ext c
      have hc := congrArg (fun v : P => v c) hsum
      simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul] at hc ⊢
      linarith
    · change ((1 / 3 : ℝ) • ((2 * c1) • e1 + c2 • e2)) - ((1 / 3 : ℝ) • ((2 * c1) • e1 + c2 • e2) - c1 • e1) = c1 • e1
      abel
    · change ((1 / 3 : ℝ) • ((2 * c1) • e1 + c2 • e2) - c1 • e1) - (((1 / 3 : ℝ) • ((2 * c1) • e1 + c2 • e2) - c1 • e1) - c2 • e2) = c2 • e2
      abel

/-- Algebraic rank-1 identity: `buildData` ALWAYS satisfies `schurDiag dv ev j = Moff j * Moff (j-1) / Moff (j+1)`
whenever all denominators (`nc`, `ev`, `dv_g`, `dv_f`) are nonzero! -/
theorem buildData_rank1 (side : Bool) (J : Jet5Ang) (u : Fin 9 → ℝ)
    (hnc : ∀ i : Idx, normalCoeff (buildData side J u).X b₀ i ≠ 0)
    (hev : ∀ i : Idx, (buildData side J u).ev i ≠ 0)
    (hdv : ∀ i : Idx, (buildData side J u).dv i ≠ 0) :
    let B := buildData side J u
    ∀ j : Fin 3, schurDiag B.dv B.ev j = Moff B.dv B.ev j * Moff B.dv B.ev (j - 1) / Moff B.dv B.ev (j + 1) := by
  intro B
  have hdv_eq_f (j : Fin 3) : B.dv (j, !side) =
      (if side then
        let mf (k : Fin 3) : ℝ := -B.ev (k, false) * B.ev (k, true) / B.dv (k, true)
        mf j * mf (j - 1) / mf (j + 1) + B.ev (j, false) ^ 2 / B.dv (j, true) + B.ev (j - 1, true) ^ 2 / B.dv (j - 1, true)
      else
        let nf (k : Fin 3) : ℝ := -B.ev (k, true) * B.ev (k + 1, false) / B.dv (k + 1, false)
        nf j * nf (j - 1) / nf (j + 1) + B.ev (j, false) ^ 2 / B.dv (j, false) + B.ev (j, true) ^ 2 / B.dv (j + 1, false)) := by
    have h1 : B.d (j, !side) 1 = (if side then
        let mf (k : Fin 3) : ℝ := -B.ev (k, false) * B.ev (k, true) / B.dv (k, true)
        mf j * mf (j - 1) / mf (j + 1) + B.ev (j, false) ^ 2 / B.dv (j, true) + B.ev (j - 1, true) ^ 2 / B.dv (j - 1, true)
      else
        let nf (k : Fin 3) : ℝ := -B.ev (k, true) * B.ev (k + 1, false) / B.dv (k + 1, false)
        nf j * nf (j - 1) / nf (j + 1) + B.ev (j, false) ^ 2 / B.dv (j, false) + B.ev (j, true) ^ 2 / B.dv (j + 1, false)) /
        normalCoeff B.X b₀ (j, !side) := by
      have hev_eq : B.ev = eEdge b₀ (fun i _ => axisSin (b₀ i) (B.ang i) / axisCos (b₀ i) (B.ang i)) := by
        funext i; dsimp only [B, buildData, eEdge, Tvec]
        congr 2
        · cases side <;> rcases i with ⟨k, m⟩ <;> cases m <;> simp [graphJet5OfSupport]
        · cases side <;> rcases forward i with ⟨k, m⟩ <;> cases m <;> simp [graphJet5OfSupport]
      cases side <;>
      · simp only [B, buildData, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
          Matrix.cons_val_one, dDiag]
        congr 1
    change normalCoeff B.X b₀ (j, !side) * B.d (j, !side) 1 = _
    rw [h1, mul_div_cancel₀ _ (hnc (j, !side))]
  cases side
  · -- `side = false`: `dv (j, true)` is defined via dual Schur `nf` → verify primal Schur `Moff`!
    have hdt (j : Fin 3) := hdv_eq_f j
    simp only [Bool.not_false, Bool.false_eq_true, ↓reduceIte] at hdt
    have halg (d0f d1f d2f e0f e0t e1f e1t e2f e2t : ℝ)
        (hd0f : d0f ≠ 0) (hd1f : d1f ≠ 0) (hd2f : d2f ≠ 0)
        (he0f : e0f ≠ 0) (he0t : e0t ≠ 0) (he1f : e1f ≠ 0) (he1t : e1t ≠ 0) (he2f : e2f ≠ 0) (he2t : e2t ≠ 0)
        (d0t d1t d2t : ℝ) (hd0t : d0t ≠ 0) (hd1t : d1t ≠ 0) (hd2t : d2t ≠ 0)
        (ht0 : d0t = (-e0t * e1f / d1f) * (-e2t * e0f / d0f) / (-e1t * e2f / d2f) + e0f ^ 2 / d0f + e0t ^ 2 / d1f)
        (ht1 : d1t = (-e1t * e2f / d2f) * (-e0t * e1f / d1f) / (-e2t * e0f / d0f) + e1f ^ 2 / d1f + e1t ^ 2 / d2f)
        (ht2 : d2t = (-e2t * e0f / d0f) * (-e1t * e2f / d2f) / (-e0t * e1f / d1f) + e2f ^ 2 / d2f + e2t ^ 2 / d0f) :
        d0f - e0f ^ 2 / d0t - e2t ^ 2 / d2t =
          (-e0f * e0t / d0t) * (-e2f * e2t / d2t) / (-e1f * e1t / d1t) := by
      have p0 : d0t * (d0f * d1f * e1t * e2f) = -d2f * e0t * e1f * e2t * e0f + e0f ^ 2 * d1f * e1t * e2f + e0t ^ 2 * d0f * e1t * e2f := by
        rw [ht0]; field_simp [hd0f, hd1f, hd2f, he0f, he0t, he1f, he1t, he2f, he2t]
      have p1 : d1t * (d1f * d2f * e2t * e0f) = -d0f * e1t * e2f * e0t * e1f + e1f ^ 2 * d2f * e2t * e0f + e1t ^ 2 * d1f * e2t * e0f := by
        rw [ht1]; field_simp [hd0f, hd1f, hd2f, he0f, he0t, he1f, he1t, he2f, he2t]
      have p2 : d2t * (d2f * d0f * e0t * e1f) = -d1f * e2t * e0f * e1t * e2f + e2f ^ 2 * d0f * e0t * e1f + e2t ^ 2 * d2f * e0t * e1f := by
        rw [ht2]; field_simp [hd0f, hd1f, hd2f, he0f, he0t, he1f, he1t, he2f, he2t]
      field_simp [hd0t, hd1t, hd2t, he1f, he1t]
      have hkey : ((d0f * d0t * d2t - e0f ^ 2 * d2t - e2t ^ 2 * d0t) * (e1f * e1t) +
          e0f * e0t * e2f * e2t * d1t) * ((d0f * d1f * e1t * e2f) * (d2f * d0f * e0t * e1f)) = 0 := by
        linear_combination
          (d0f * d2f * e0t * e1f ^ 2 * e1t * (d0f * d2t - e2t ^ 2)) * p0 +
          (d0f ^ 2 * e0t ^ 2 * e1f * e1t * e2f ^ 2) * p1 +
          (d0f * e0t * e1f * e1t * (d0f * e0t * e1t * e2f - d2f * e0f * e1f * e2t)) * p2
      have hfac : (d0f * d1f * e1t * e2f) * (d2f * d0f * e0t * e1f) ≠ 0 :=
        mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hd0f hd1f) he1t) he2f)
          (mul_ne_zero (mul_ne_zero (mul_ne_zero hd2f hd0f) he0t) he1f)
      have hz := (mul_eq_zero.mp hkey).resolve_right hfac
      linarith
    have ht0 := hdt 0; have ht1 := hdt 1; have ht2 := hdt 2
    simp only [Fin.reduceAdd, Fin.reduceSub] at ht0 ht1 ht2
    intro j; fin_cases j
    · exact halg (B.dv (0, false)) (B.dv (1, false)) (B.dv (2, false))
        (B.ev (0, false)) (B.ev (0, true)) (B.ev (1, false)) (B.ev (1, true)) (B.ev (2, false)) (B.ev (2, true))
        (hdv (0, false)) (hdv (1, false)) (hdv (2, false))
        (hev (0, false)) (hev (0, true)) (hev (1, false)) (hev (1, true)) (hev (2, false)) (hev (2, true))
        (B.dv (0, true)) (B.dv (1, true)) (B.dv (2, true))
        (hdv (0, true)) (hdv (1, true)) (hdv (2, true)) ht0 ht1 ht2
    · exact halg (B.dv (1, false)) (B.dv (2, false)) (B.dv (0, false))
        (B.ev (1, false)) (B.ev (1, true)) (B.ev (2, false)) (B.ev (2, true)) (B.ev (0, false)) (B.ev (0, true))
        (hdv (1, false)) (hdv (2, false)) (hdv (0, false))
        (hev (1, false)) (hev (1, true)) (hev (2, false)) (hev (2, true)) (hev (0, false)) (hev (0, true))
        (B.dv (1, true)) (B.dv (2, true)) (B.dv (0, true))
        (hdv (1, true)) (hdv (2, true)) (hdv (0, true)) ht1 ht2 ht0
    · exact halg (B.dv (2, false)) (B.dv (0, false)) (B.dv (1, false))
        (B.ev (2, false)) (B.ev (2, true)) (B.ev (0, false)) (B.ev (0, true)) (B.ev (1, false)) (B.ev (1, true))
        (hdv (2, false)) (hdv (0, false)) (hdv (1, false))
        (hev (2, false)) (hev (2, true)) (hev (0, false)) (hev (0, true)) (hev (1, false)) (hev (1, true))
        (B.dv (2, true)) (B.dv (0, true)) (B.dv (1, true))
        (hdv (2, true)) (hdv (0, true)) (hdv (1, true)) ht2 ht0 ht1
  · -- `side = true`: `dv (j, false)` is literally `Moff j * Moff (j-1) / Moff (j+1) + e^2/d + e^2/d`!
    intro j
    have hdf := hdv_eq_f j
    simp only [Bool.not_true, ↓reduceIte] at hdf
    simp only [schurDiag, Moff, hdf]
    ring

/-! ### Exact values at the equilateral base point `(baseJ η j3 j4, baseU side d3 d4)` -/

/-- Part 1 of base evaluation: `X, ang, c_len, d0, ev, nc` (independent of `side` and `η`!). -/
theorem buildData_at_base_geom (side : Bool) (η : ℝ) (j3 j4 d3 d4 : Fin 3 → ℝ) :
    let B := buildData side (baseJ η j3 j4) (baseU side d3 d4)
    (∀ j : Fin 3, B.X (j, false) = direction (ψ₀ j) ∧ B.X (j, true) = direction (φ₀ j)) ∧
    (∀ j : Fin 3, B.ang (j, false) = ψ₀ j ∧ B.ang (j, true) = φ₀ j) ∧
    (∀ j : Fin 3, B.c_len j = √3) ∧
    (B.ev (0, false) = -√3 ∧ B.ev (0, true) = 2 * √3 ∧ B.ev (1, false) = -√3 ∧
     B.ev (1, true) = -√3 ∧ B.ev (2, false) = 2 * √3 ∧ B.ev (2, true) = -√3) ∧
    (normalCoeff B.X b₀ (0, false) = √3 ∧ normalCoeff B.X b₀ (0, true) = √3 / 2 ∧
     normalCoeff B.X b₀ (1, false) = -√3 / 2 ∧ normalCoeff B.X b₀ (1, true) = -√3 ∧
     normalCoeff B.X b₀ (2, false) = -√3 / 2 ∧ normalCoeff B.X b₀ (2, true) = √3 / 2) := by
  intro B
  have hsq : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hsq_pos : 0 < √3 := Real.sqrt_pos.mpr (by norm_num)
  have hsq_ne : √3 ≠ 0 := hsq_pos.ne'
  have hθ (j : Fin 3) : B.θ j = givenAng₀ side j := by
    fin_cases j <;> simp [B, buildData, baseU]
  have hqg (j : Fin 3) : B.q_g j = direction (givenAng₀ side j) := by
    have h1 : B.q_g j = (1 : ℝ) • direction (B.θ j) + (0 : ℝ) • rot90 (direction (B.θ j)) := rfl
    rw [h1, hθ j, one_smul, zero_smul, add_zero]
  have hαf (j : Fin 3) : B.α_f j = freeAng₀ side j := by
    cases side
    · change angleNear (φ₀ j) (B.q_g (j + 1) - B.q_g j) = φ₀ j
      rw [hqg (j + 1), hqg j]; simp only [givenAng₀, Bool.false_eq_true, ↓reduceIte]
      rw [eq_chord_base j, angleNear_self (φ₀ j) hsq_pos]
    · change angleNear (ψ₀ j) (B.q_g (j - 1) - B.q_g j) = ψ₀ j
      rw [hqg (j - 1), hqg j]; simp only [givenAng₀, ↓reduceIte]
      rw [eq_jump_base j, angleNear_self (ψ₀ j) hsq_pos]
  have hc_len (j : Fin 3) : B.c_len j = √3 := by
    have hdet12 : det2 (direction (givenAng₀ side 1)) (direction (givenAng₀ side 2)) = √3 / 2 := by
      cases side <;>
        simp [det2, givenAng₀, direction, cos_ψ₀.2.1, cos_ψ₀.2.2, sin_ψ₀.2.1, sin_ψ₀.2.2,
          cos_φ₀.2.1, cos_φ₀.2.2, sin_φ₀.2.1, sin_φ₀.2.2]; ring
    have hdet02 : det2 (direction (givenAng₀ side 0)) (direction (givenAng₀ side 2)) = -√3 / 2 := by
      cases side <;>
        simp [det2, givenAng₀, direction, cos_ψ₀.1, cos_ψ₀.2.2, sin_ψ₀.1, sin_ψ₀.2.2,
          cos_φ₀.1, cos_φ₀.2.2, sin_φ₀.1, sin_φ₀.2.2]; ring
    have hdet10 : det2 (direction (givenAng₀ side 1)) (direction (givenAng₀ side 0)) = -√3 / 2 := by
      cases side <;>
        simp [det2, givenAng₀, direction, cos_ψ₀.1, cos_ψ₀.2.1, sin_ψ₀.1, sin_ψ₀.2.1,
          cos_φ₀.1, cos_φ₀.2.1, sin_φ₀.1, sin_φ₀.2.1]; ring
    fin_cases j
    · rfl
    · change -√3 * det2 (direction (B.θ 0)) (direction (B.θ 2)) /
        det2 (direction (B.θ 1)) (direction (B.θ 2)) = √3
      rw [hθ 0, hθ 1, hθ 2, hdet02, hdet12]; field_simp [hsq_ne]
    · change -√3 * det2 (direction (B.θ 1)) (direction (B.θ 0)) /
        det2 (direction (B.θ 1)) (direction (B.θ 2)) = √3
      rw [hθ 0, hθ 1, hθ 2, hdet10, hdet12]; field_simp [hsq_ne]
  have hwf (j : Fin 3) : B.w_f j = direction (freeAng₀ side j) := by
    have hD : det2 (direction (baseU side d3 d4 1)) (direction (baseU side d3 d4 2)) ≠ 0 := by
      change det2 (direction (B.θ 1)) (direction (B.θ 2)) ≠ 0
      rw [hθ 1, hθ 2]
      cases side <;>
        simp [det2, givenAng₀, direction, cos_ψ₀.2.1, cos_ψ₀.2.2, sin_ψ₀.2.1, sin_ψ₀.2.2,
          cos_φ₀.2.1, cos_φ₀.2.2, sin_φ₀.2.1, sin_φ₀.2.2]; ring_nf; positivity
    have hwsum : B.w_f 0 + B.w_f 1 + B.w_f 2 = 0 := by
      cases side
      · change B.w_f 0 + (B.w_f 0 - B.c_len 1 • direction (B.θ 1)) +
          ((B.w_f 0 - B.c_len 1 • direction (B.θ 1)) - B.c_len 2 • direction (B.θ 2)) = 0
        have hw0 : B.w_f 0 = (1 / 3 : ℝ) • ((2 * B.c_len 1) • direction (B.θ 1) + B.c_len 2 • direction (B.θ 2)) := rfl
        rw [hw0]; ext c; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul]; ring
      · change B.w_f 0 + (B.w_f 0 + B.c_len 0 • direction (B.θ 0)) +
          ((B.w_f 0 + B.c_len 0 • direction (B.θ 0)) + B.c_len 1 • direction (B.θ 1)) = 0
        have hw0 : B.w_f 0 = (-(1 / 3 : ℝ)) • ((2 * B.c_len 0) • direction (B.θ 0) + B.c_len 1 • direction (B.θ 1)) := rfl
        rw [hw0]; ext c; simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul]; ring
    have hd := buildData_w_diff side (baseJ η j3 j4) (baseU side d3 d4) hD
    cases side
    · have hd1 : B.w_f 0 - B.w_f 1 = B.c_len 1 • direction (B.θ 1) := hd.2 rfl 1
      have hd2 : B.w_f 1 - B.w_f 2 = B.c_len 2 • direction (B.θ 2) := hd.2 rfl 2
      rw [hc_len 1, hθ 1] at hd1; rw [hc_len 2, hθ 2] at hd2
      have h1 : B.w_f 0 - B.w_f 1 = direction (φ₀ 0) - direction (φ₀ 1) := by
        rw [hd1]; exact (eq_jump_base 1).symm
      have h2 : B.w_f 1 - B.w_f 2 = direction (φ₀ 1) - direction (φ₀ 2) := by
        rw [hd2]; exact (eq_jump_base 2).symm
      have hall (k : Fin 3) : B.w_f k = direction (φ₀ k) := by
        ext c
        have hs1 := congrArg (fun v : P => v c) hwsum
        have hs2 := congrArg (fun v : P => v c) eq_dir_sum_φ₀
        have he1 := congrArg (fun v : P => v c) h1
        have he2 := congrArg (fun v : P => v c) h2
        simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.zero_apply] at hs1 hs2 he1 he2
        fin_cases k
        · change B.w_f 0 c = direction (φ₀ 0) c; linarith
        · change B.w_f 1 c = direction (φ₀ 1) c; linarith
        · change B.w_f 2 c = direction (φ₀ 2) c; linarith
      exact hall j
    · have hd0 : B.w_f 1 - B.w_f 0 = B.c_len 0 • direction (B.θ 0) := hd.1 rfl 0
      have hd1 : B.w_f 2 - B.w_f 1 = B.c_len 1 • direction (B.θ 1) := hd.1 rfl 1
      rw [hc_len 0, hθ 0] at hd0; rw [hc_len 1, hθ 1] at hd1
      have h0 : B.w_f 1 - B.w_f 0 = direction (ψ₀ 1) - direction (ψ₀ 0) := by
        rw [hd0]; exact (eq_chord_base 0).symm
      have h1 : B.w_f 2 - B.w_f 1 = direction (ψ₀ 2) - direction (ψ₀ 1) := by
        rw [hd1]; exact (eq_chord_base 1).symm
      have hall (k : Fin 3) : B.w_f k = direction (ψ₀ k) := by
        ext c
        have hs1 := congrArg (fun v : P => v c) hwsum
        have hs2 := congrArg (fun v : P => v c) eq_dir_sum_ψ₀
        have he0 := congrArg (fun v : P => v c) h0
        have he1 := congrArg (fun v : P => v c) h1
        simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.zero_apply] at hs1 hs2 he0 he1
        fin_cases k
        · change B.w_f 0 c = direction (ψ₀ 0) c; linarith
        · change B.w_f 1 c = direction (ψ₀ 1) c; linarith
        · change B.w_f 2 c = direction (ψ₀ 2) c; linarith
      exact hall j
  have hX (j : Fin 3) : B.X (j, false) = direction (ψ₀ j) ∧ B.X (j, true) = direction (φ₀ j) := by
    cases side
    · exact ⟨by simpa [B, buildData, givenAng₀] using hqg j, by simpa [B, buildData, freeAng₀] using hwf j⟩
    · exact ⟨by simpa [B, buildData, freeAng₀] using hwf j, by simpa [B, buildData, givenAng₀] using hqg j⟩
  have hang (j : Fin 3) : B.ang (j, false) = ψ₀ j ∧ B.ang (j, true) = φ₀ j := by
    cases side
    · exact ⟨by simpa [B, buildData, givenAng₀] using hθ j, by simpa [B, buildData, freeAng₀] using hαf j⟩
    · exact ⟨by simpa [B, buildData, freeAng₀] using hαf j, by simpa [B, buildData, givenAng₀] using hθ j⟩
  have hd0_val :
      B.d (0, false) 0 = 0 ∧ B.d (1, false) 0 = √3 ∧ B.d (2, false) 0 = -√3 ∧
      B.d (0, true) 0 = √3 ∧ B.d (1, true) 0 = 0 ∧ B.d (2, true) 0 = -√3 := by
    have h0 (i : Idx) : B.d i 0 = axisSin (b₀ i) (B.ang i) / axisCos (b₀ i) (B.ang i) := by
      cases side <;> rcases i with ⟨j, m⟩ <;> cases m <;>
        simp [B, buildData, graphJet5OfSupport]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [h0, (hang 0).1]; simp [b₀, axisSin, axisCos, cos_ψ₀.1, sin_ψ₀.1]
    · rw [h0, (hang 1).1]; simp [b₀, axisSin, axisCos, cos_ψ₀.2.1, sin_ψ₀.2.1]; ring
    · rw [h0, (hang 2).1]; simp [b₀, axisSin, axisCos, cos_ψ₀.2.2, sin_ψ₀.2.2]; ring
    · rw [h0, (hang 0).2]; simp [b₀, axisSin, axisCos, cos_φ₀.1, sin_φ₀.1]
    · rw [h0, (hang 1).2]; simp [b₀, axisSin, axisCos, cos_φ₀.2.1, sin_φ₀.2.1]
    · rw [h0, (hang 2).2]; simp [b₀, axisSin, axisCos, cos_φ₀.2.2, sin_φ₀.2.2]
  have hev_val :
      B.ev (0, false) = -√3 ∧ B.ev (0, true) = 2 * √3 ∧ B.ev (1, false) = -√3 ∧
      B.ev (1, true) = -√3 ∧ B.ev (2, false) = 2 * √3 ∧ B.ev (2, true) = -√3 := by
    have hinner_val (i : Idx) : B.ev i = sign i * inner ℝ (Tvec b₀ B.d i) (Tvec b₀ B.d (forward i)) := rfl
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    · rw [hinner_val]
      simp [sign, forward, Tvec, velocity, basisVec, b₀, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
        Fin.sum_univ_two, hd0_val.1, hd0_val.2.1, hd0_val.2.2.1, hd0_val.2.2.2.1,
        hd0_val.2.2.2.2.1, hd0_val.2.2.2.2.2]
      try ring
  have hnc_val :
      normalCoeff B.X b₀ (0, false) = √3 ∧ normalCoeff B.X b₀ (0, true) = √3 / 2 ∧
      normalCoeff B.X b₀ (1, false) = -√3 / 2 ∧ normalCoeff B.X b₀ (1, true) = -√3 ∧
      normalCoeff B.X b₀ (2, false) = -√3 / 2 ∧ normalCoeff B.X b₀ (2, true) = √3 / 2 := by
    have hm1 : (-1 : Fin 3) = 2 := by decide
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    · simp [normalCoeff, sign, forward, back, hm1, basisVec, b₀, (hX _).1, (hX _).2,
        EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, direction,
        cos_ψ₀.1, cos_ψ₀.2.1, cos_ψ₀.2.2, sin_ψ₀.1, sin_ψ₀.2.1, sin_ψ₀.2.2,
        cos_φ₀.1, cos_φ₀.2.1, cos_φ₀.2.2, sin_φ₀.1, sin_φ₀.2.1, sin_φ₀.2.2]
      try ring
  exact ⟨hX, hang, hc_len, hev_val, hnc_val⟩

private lemma rho_near_4 {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1 / 4) :
    (0 < 4 * (3 * η + 1) / (3 * η ^ 2 + 6 * η + 1) ∧
      |4 * (3 * η + 1) / (3 * η ^ 2 + 6 * η + 1) - 4| ≤ 15 * η) ∧
    (0 < 4 / (1 - 3 * η ^ 2) ∧ |4 / (1 - 3 * η ^ 2) - 4| ≤ 15 * η) ∧
    (0 < 4 * (η + 1) / (3 * η ^ 2 + 2 * η + 1) ∧
      |4 * (η + 1) / (3 * η ^ 2 + 2 * η + 1) - 4| ≤ 15 * η) := by
  have hp1 : 0 < η + 1 := by linarith
  have hp3 : 0 < 3 * η + 1 := by linarith
  have hp_m : 0 < 1 - 3 * η ^ 2 := by nlinarith
  have hp_q1 : 0 < 3 * η ^ 2 + 2 * η + 1 := by nlinarith
  have hp_q2 : 0 < 3 * η ^ 2 + 6 * η + 1 := by nlinarith
  refine ⟨⟨by positivity, ?_⟩, ⟨by positivity, ?_⟩, ⟨by positivity, ?_⟩⟩
  · rw [abs_le]; constructor
    · rw [le_sub_iff_add_le, le_div_iff₀ hp_q2]; nlinarith
    · rw [sub_le_iff_le_add, div_le_iff₀ hp_q2]; nlinarith
  · rw [abs_le]; constructor
    · rw [le_sub_iff_add_le, le_div_iff₀ hp_m]; nlinarith
    · rw [sub_le_iff_le_add, div_le_iff₀ hp_m]; nlinarith
  · rw [abs_le]; constructor
    · rw [le_sub_iff_add_le, le_div_iff₀ hp_q1]; nlinarith
    · rw [sub_le_iff_le_add, div_le_iff₀ hp_q1]; nlinarith

set_option maxHeartbeats 400000 in
private theorem buildData_at_base_false {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1 / 4)
    (j3 j4 d3 d4 : Fin 3 → ℝ) :
    let B := buildData false (baseJ η j3 j4) (baseU false d3 d4)
    (∀ i : Idx, B.ev i ≠ 0 ∧ normalCoeff B.X b₀ i ≠ 0 ∧ B.dv i ≠ 0) ∧
    (∀ j : Fin 3, Moff B.dv B.ev j ≠ 0) ∧
    schurDiag B.dv B.ev 2 ≠ 0 ∧
    (∀ i k : Idx, i ≠ k → (linForm B.dv B.ev i).1 * (linForm B.dv B.ev k).2 -
        (linForm B.dv B.ev i).2 * (linForm B.dv B.ev k).1 ≠ 0) ∧
    (∀ j : Fin 3,
      let ρ_f := -1 / (axisCos (b₀ (j, !false)) (freeAng₀ false j) ^ 3 * B.d (j, !false) 1)
      0 < ρ_f ∧ |ρ_f - 4| ≤ 15 * η) := by
  intro B
  obtain ⟨_, _, _, hev_val, hnc_val⟩ := buildData_at_base_geom false η j3 j4 d3 d4
  change B.ev (0, false) = -√3 ∧ B.ev (0, true) = 2 * √3 ∧ B.ev (1, false) = -√3 ∧
    B.ev (1, true) = -√3 ∧ B.ev (2, false) = 2 * √3 ∧ B.ev (2, true) = -√3 at hev_val
  change normalCoeff B.X b₀ (0, false) = √3 ∧ normalCoeff B.X b₀ (0, true) = √3 / 2 ∧
    normalCoeff B.X b₀ (1, false) = -√3 / 2 ∧ normalCoeff B.X b₀ (1, true) = -√3 ∧
    normalCoeff B.X b₀ (2, false) = -√3 / 2 ∧ normalCoeff B.X b₀ (2, true) = √3 / 2 at hnc_val
  have hsq_pos : 0 < √3 := Real.sqrt_pos.mpr (by norm_num)
  have hsq_ne : √3 ≠ 0 := hsq_pos.ne'
  have hp1 : 0 < η + 1 := by linarith
  have hp3 : 0 < 3 * η + 1 := by linarith
  have hp_m : 0 < 1 - 3 * η ^ 2 := by nlinarith
  have hp_q1 : 0 < 3 * η ^ 2 + 2 * η + 1 := by nlinarith
  have hp_q2 : 0 < 3 * η ^ 2 + 6 * η + 1 := by nlinarith
  have hθ (j : Fin 3) : B.θ j = givenAng₀ false j := by
    fin_cases j <;> simp [B, buildData, baseU]
  have hdv_g_eq (j : Fin 3) :
      B.dv (j, false) = normalCoeff B.X b₀ (j, false) *
        (-1 / (axisCos (b₀ (j, false)) (givenAng₀ false j) ^ 3 * (1 + ![0, η, 3 * η] j))) := by
    change normalCoeff B.X b₀ (j, false) * B.d (j, false) 1 = _
    congr 1
    have h1 : B.d (j, false) 1 = graphJet5OfSupport (b₀ (j, false)) (B.θ j)
        (fun k : Fin 6 => if h : k.val < 5 then baseJ η j3 j4 j ⟨k.val, h⟩ else 0) 1 := by
      simp [B, buildData]
    rw [h1, hθ j]; simp [graphJet5OfSupport, baseJ]
  have hev_eq_d0 : B.ev = eEdge b₀ (fun i _ => axisSin (b₀ i) (B.ang i) / axisCos (b₀ i) (B.ang i)) := by
    funext i; dsimp only [B, buildData, eEdge, Tvec]
    congr 2
    · rcases i with ⟨k, m⟩; cases m <;> simp [graphJet5OfSupport]
    · rcases forward i with ⟨k, m⟩; cases m <;> simp [graphJet5OfSupport]
  have hnc_ne : ∀ i : Idx, normalCoeff B.X b₀ i ≠ 0 := by
    rintro ⟨j, m⟩; fin_cases j <;> cases m <;>
      simp only [Fin.zero_eta, Fin.mk_one, show (⟨2, by omega⟩ : Fin 3) = 2 from rfl]
    · rw [hnc_val.1]; positivity
    · rw [hnc_val.2.1]; positivity
    · rw [hnc_val.2.2.1]; exact div_ne_zero (neg_ne_zero.mpr hsq_ne) two_ne_zero
    · rw [hnc_val.2.2.2.1]; exact neg_ne_zero.mpr hsq_ne
    · rw [hnc_val.2.2.2.2.1]; exact div_ne_zero (neg_ne_zero.mpr hsq_ne) two_ne_zero
    · rw [hnc_val.2.2.2.2.2]; positivity
  have hev_ne : ∀ i : Idx, B.ev i ≠ 0 := by
    rintro ⟨j, m⟩; fin_cases j <;> cases m <;>
      simp only [Fin.zero_eta, Fin.mk_one, show (⟨2, by omega⟩ : Fin 3) = 2 from rfl]
    · rw [hev_val.1]; exact neg_ne_zero.mpr hsq_ne
    · rw [hev_val.2.1]; positivity
    · rw [hev_val.2.2.1]; exact neg_ne_zero.mpr hsq_ne
    · rw [hev_val.2.2.2.1]; exact neg_ne_zero.mpr hsq_ne
    · rw [hev_val.2.2.2.2.1]; positivity
    · rw [hev_val.2.2.2.2.2]; exact neg_ne_zero.mpr hsq_ne
  have hd0f : B.dv (0, false) = -√3 := by
    rw [hdv_g_eq 0, hnc_val.1]; simp [b₀, axisCos, givenAng₀, cos_ψ₀.1]
  have hd1f : B.dv (1, false) = -4 * √3 / (η + 1) := by
    rw [hdv_g_eq 1, hnc_val.2.2.1]; simp [b₀, axisCos, givenAng₀, cos_ψ₀.2.1]; field_simp [hp1.ne']; ring
  have hd2f : B.dv (2, false) = -4 * √3 / (3 * η + 1) := by
    rw [hdv_g_eq 2, hnc_val.2.2.2.2.1]; simp [b₀, axisCos, givenAng₀, cos_ψ₀.2.2]; field_simp [hp3.ne']; ring
  have hdv_f_formula (j : Fin 3) : B.dv (j, true) =
      let nf (k : Fin 3) : ℝ := -B.ev (k, true) * B.ev (k + 1, false) / B.dv (k + 1, false)
      nf j * nf (j - 1) / nf (j + 1) + B.ev (j, false) ^ 2 / B.dv (j, false) +
        B.ev (j, true) ^ 2 / B.dv (j + 1, false) := by
    change normalCoeff B.X b₀ (j, true) * B.d (j, true) 1 = _
    have h1 : B.d (j, true) 1 = (let nf (k : Fin 3) : ℝ := -B.ev (k, true) * B.ev (k + 1, false) / B.dv (k + 1, false)
        nf j * nf (j - 1) / nf (j + 1) + B.ev (j, false) ^ 2 / B.dv (j, false) +
          B.ev (j, true) ^ 2 / B.dv (j + 1, false)) / normalCoeff B.X b₀ (j, true) := by
      change (let nf (k : Fin 3) : ℝ := -(eEdge b₀ (fun i _ => axisSin (b₀ i) (B.ang i) / axisCos (b₀ i) (B.ang i))) (k, true) *
          (eEdge b₀ (fun i _ => axisSin (b₀ i) (B.ang i) / axisCos (b₀ i) (B.ang i))) (k + 1, false) / B.dv (k + 1, false)
        nf j * nf (j - 1) / nf (j + 1) +
          (eEdge b₀ (fun i _ => axisSin (b₀ i) (B.ang i) / axisCos (b₀ i) (B.ang i))) (j, false) ^ 2 / B.dv (j, false) +
          (eEdge b₀ (fun i _ => axisSin (b₀ i) (B.ang i) / axisCos (b₀ i) (B.ang i))) (j, true) ^ 2 / B.dv (j + 1, false)) /
        normalCoeff B.X b₀ (j, true) = _
      rw [← hev_eq_d0]
    rw [h1, mul_div_cancel₀ _ (hnc_ne (j, true))]
  have hfin3 : (0 : Fin 3) - 1 = 2 ∧ (2 : Fin 3) + 1 = 0 ∧ (1 : Fin 3) + 1 = 2 ∧
      (0 : Fin 3) + 1 = 1 ∧ (1 : Fin 3) - 1 = 0 ∧ (2 : Fin 3) - 1 = 1 := by decide
  have hd0t : B.dv (0, true) = -√3 * (3 * η ^ 2 + 6 * η + 1) / (3 * η + 1) := by
    rw [hdv_f_formula 0]
    simp only [hfin3.1, hfin3.2.1, hfin3.2.2.1, hfin3.2.2.2.1, hev_val.1, hev_val.2.1, hev_val.2.2.1,
      hev_val.2.2.2.1, hev_val.2.2.2.2.1, hev_val.2.2.2.2.2, hd0f, hd1f, hd2f]
    field_simp [hsq_ne, hp1.ne', hp3.ne']; ring
  have hd1t : B.dv (1, true) = -√3 * (1 - 3 * η ^ 2) / 4 := by
    rw [hdv_f_formula 1]
    simp only [hfin3.2.1, hfin3.2.2.1, hfin3.2.2.2.1, hfin3.2.2.2.2.1, hev_val.1, hev_val.2.1, hev_val.2.2.1,
      hev_val.2.2.2.1, hev_val.2.2.2.2.1, hev_val.2.2.2.2.2, hd0f, hd1f, hd2f]
    field_simp [hsq_ne, hp1.ne', hp3.ne']; ring
  have hd2t : B.dv (2, true) = -√3 * (3 * η ^ 2 + 2 * η + 1) / (η + 1) := by
    rw [hdv_f_formula 2]
    simp only [hfin3.2.1, hfin3.2.2.1, hfin3.2.2.2.1, hfin3.2.2.2.2.2, hev_val.1, hev_val.2.1, hev_val.2.2.1,
      hev_val.2.2.2.1, hev_val.2.2.2.2.1, hev_val.2.2.2.2.2, hd0f, hd1f, hd2f]
    field_simp [hsq_ne, hp1.ne', hp3.ne']; ring
  have hm0 : Moff B.dv B.ev 0 = -2 * √3 * (3 * η + 1) / (3 * η ^ 2 + 6 * η + 1) := by
    rw [Moff, hev_val.1, hev_val.2.1, hd0t]; field_simp [hsq_ne, hp3.ne', hp_q2.ne']
  have hm1 : Moff B.dv B.ev 1 = 4 * √3 / (1 - 3 * η ^ 2) := by
    rw [Moff, hev_val.2.2.1, hev_val.2.2.2.1, hd1t]; field_simp [hsq_ne, hp_m.ne']
  have hm2 : Moff B.dv B.ev 2 = -2 * √3 * (η + 1) / (3 * η ^ 2 + 2 * η + 1) := by
    rw [Moff, hev_val.2.2.2.2.1, hev_val.2.2.2.2.2, hd2t]; field_simp [hsq_ne, hp1.ne', hp_q1.ne']
  have hdv_ne : ∀ i : Idx, B.dv i ≠ 0 := by
    rintro ⟨j, m⟩; fin_cases j <;> cases m <;>
      simp only [Fin.zero_eta, Fin.mk_one, show (⟨2, by omega⟩ : Fin 3) = 2 from rfl]
    · rw [hd0f]; exact neg_ne_zero.mpr hsq_ne
    · rw [hd0t]; exact div_ne_zero (mul_ne_zero (neg_ne_zero.mpr hsq_ne) hp_q2.ne') hp3.ne'
    · rw [hd1f]; exact div_ne_zero (mul_ne_zero (by norm_num) hsq_ne) hp1.ne'
    · rw [hd1t]; exact div_ne_zero (mul_ne_zero (neg_ne_zero.mpr hsq_ne) hp_m.ne') (by norm_num)
    · rw [hd2f]; exact div_ne_zero (mul_ne_zero (by norm_num) hsq_ne) hp3.ne'
    · rw [hd2t]; exact div_ne_zero (mul_ne_zero (neg_ne_zero.mpr hsq_ne) hp_q1.ne') hp1.ne'
  have hm_ne : ∀ j : Fin 3, Moff B.dv B.ev j ≠ 0 := by
    intro j; fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, show (⟨2, by omega⟩ : Fin 3) = 2 from rfl]
    · rw [hm0]; exact div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hsq_ne) hp3.ne') hp_q2.ne'
    · rw [hm1]; positivity
    · rw [hm2]; exact div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hsq_ne) hp1.ne') hp_q1.ne'
  have hs2_ne : schurDiag B.dv B.ev 2 ≠ 0 := by
    rw [buildData_rank1 false _ _ hnc_ne hev_ne hdv_ne 2]
    exact div_ne_zero (mul_ne_zero (hm_ne 2) (hm_ne 1)) (hm_ne 0)
  set Q := 3 * η ^ 2 + 6 * η + 1
  have hQ_ne : Q ≠ 0 := hp_q2.ne'
  have hL0f : linForm B.dv B.ev (0, false) = (1, 0) := by simp [linForm, linFormPos]
  have hL1f : linForm B.dv B.ev (1, false) = (0, 1) := by simp [linForm, linFormPos]
  have hL2f : linForm B.dv B.ev (2, false) =
      ((3 * η + 1) * (1 - 3 * η ^ 2) / (2 * Q), -(3 * η + 1) * (3 * η ^ 2 + 2 * η + 1) / ((η + 1) * Q)) := by
    simp only [linForm, linFormPos, Fin.reduceEq, ↓reduceIte, hm0, hm1, hm2, Prod.mk.injEq]
    constructor
    · field_simp [hsq_ne, hp1.ne', hp3.ne', hp_m.ne', hp_q1.ne', hQ_ne]; try ring
    · field_simp [hsq_ne, hp1.ne', hp3.ne', hp_m.ne', hp_q1.ne', hQ_ne]
  have hL0t : linForm B.dv B.ev (0, true) = (-(3 * η + 1) / Q, 2 * (3 * η + 1) / Q) := by
    change (-(B.ev (0, false) * (linForm B.dv B.ev (0, false)).1 + B.ev (0, true) * (linForm B.dv B.ev (1, false)).1) / B.dv (0, true),
      -(B.ev (0, false) * (linForm B.dv B.ev (0, false)).2 + B.ev (0, true) * (linForm B.dv B.ev (1, false)).2) / B.dv (0, true)) = _
    rw [hL0f, hL1f, hev_val.1, hev_val.2.1, hd0t]; ext <;> (dsimp only; field_simp [hsq_ne, hp3.ne', hQ_ne]; ring)
  have hL1t : linForm B.dv B.ev (1, true) = (-2 * (3 * η + 1) / Q, -8 * η / ((η + 1) * Q)) := by
    change (-(B.ev (1, false) * (linForm B.dv B.ev (1, false)).1 + B.ev (1, true) * (linForm B.dv B.ev (2, false)).1) / B.dv (1, true),
      -(B.ev (1, false) * (linForm B.dv B.ev (1, false)).2 + B.ev (1, true) * (linForm B.dv B.ev (2, false)).2) / B.dv (1, true)) = _
    rw [hL1f, hL2f, hev_val.2.2.1, hev_val.2.2.2.1, hd1t]; ext <;>
      (dsimp only; field_simp [hsq_ne, hp1.ne', hp3.ne', hp_m.ne', hQ_ne]; ring)
  have hL2t : linForm B.dv B.ev (2, true) = (-3 * η * (η + 1) / Q, -2 * (3 * η + 1) / Q) := by
    change (-(B.ev (2, false) * (linForm B.dv B.ev (2, false)).1 + B.ev (2, true) * (linForm B.dv B.ev (0, false)).1) / B.dv (2, true),
      -(B.ev (2, false) * (linForm B.dv B.ev (2, false)).2 + B.ev (2, true) * (linForm B.dv B.ev (0, false)).2) / B.dv (2, true)) = _
    rw [hL2f, hL0f, hev_val.2.2.2.2.1, hev_val.2.2.2.2.2, hd2t]; ext <;>
      (dsimp only; field_simp [hsq_ne, hp1.ne', hp3.ne', hp_m.ne', hp_q1.ne', hQ_ne]; ring)
  have hdet_all : ∀ i k : Idx, i ≠ k → (linForm B.dv B.ev i).1 * (linForm B.dv B.ev k).2 -
      (linForm B.dv B.ev i).2 * (linForm B.dv B.ev k).1 ≠ 0 := by
    have hsym {a b c d : ℝ} (h : a * d - b * c ≠ 0) : c * b - d * a ≠ 0 := fun h0 => h (by linarith)
    have d01 : (linForm B.dv B.ev (0, false)).1 * (linForm B.dv B.ev (0, true)).2 -
        (linForm B.dv B.ev (0, false)).2 * (linForm B.dv B.ev (0, true)).1 ≠ 0 := by
      rw [hL0f, hL0t]; dsimp only; simp only [one_mul, zero_mul, sub_zero]; positivity
    have d02 : (linForm B.dv B.ev (0, false)).1 * (linForm B.dv B.ev (1, false)).2 -
        (linForm B.dv B.ev (0, false)).2 * (linForm B.dv B.ev (1, false)).1 ≠ 0 := by
      rw [hL0f, hL1f]; norm_num
    have d03 : (linForm B.dv B.ev (0, false)).1 * (linForm B.dv B.ev (1, true)).2 -
        (linForm B.dv B.ev (0, false)).2 * (linForm B.dv B.ev (1, true)).1 ≠ 0 := by
      rw [hL0f, hL1t]; dsimp only; simp only [one_mul, zero_mul, sub_zero]
      exact div_ne_zero (mul_ne_zero (by norm_num) hη0.ne') (mul_ne_zero hp1.ne' hQ_ne)
    have d04 : (linForm B.dv B.ev (0, false)).1 * (linForm B.dv B.ev (2, false)).2 -
        (linForm B.dv B.ev (0, false)).2 * (linForm B.dv B.ev (2, false)).1 ≠ 0 := by
      rw [hL0f, hL2f]; dsimp only; simp only [one_mul, zero_mul, sub_zero]
      exact div_ne_zero (mul_ne_zero (neg_ne_zero.mpr hp3.ne') hp_q1.ne') (mul_ne_zero hp1.ne' hQ_ne)
    have d05 : (linForm B.dv B.ev (0, false)).1 * (linForm B.dv B.ev (2, true)).2 -
        (linForm B.dv B.ev (0, false)).2 * (linForm B.dv B.ev (2, true)).1 ≠ 0 := by
      rw [hL0f, hL2t]; dsimp only; simp only [one_mul, zero_mul, sub_zero]
      exact div_ne_zero (mul_ne_zero (by norm_num) hp3.ne') hQ_ne
    have d12 : (linForm B.dv B.ev (0, true)).1 * (linForm B.dv B.ev (1, false)).2 -
        (linForm B.dv B.ev (0, true)).2 * (linForm B.dv B.ev (1, false)).1 ≠ 0 := by
      rw [hL0t, hL1f]; dsimp only; simp only [mul_one, mul_zero, sub_zero]
      exact div_ne_zero (neg_ne_zero.mpr hp3.ne') hQ_ne
    have d13 : (linForm B.dv B.ev (0, true)).1 * (linForm B.dv B.ev (1, true)).2 -
        (linForm B.dv B.ev (0, true)).2 * (linForm B.dv B.ev (1, true)).1 ≠ 0 := by
      rw [hL0t, hL1t]; dsimp only
      have : -(3 * η + 1) / Q * (-8 * η / ((η + 1) * Q)) - 2 * (3 * η + 1) / Q * (-2 * (3 * η + 1) / Q) =
          4 * (3 * η + 1) / ((η + 1) * Q) := by field_simp [hp1.ne', hQ_ne]; ring
      rw [this]; positivity
    have d14 : (linForm B.dv B.ev (0, true)).1 * (linForm B.dv B.ev (2, false)).2 -
        (linForm B.dv B.ev (0, true)).2 * (linForm B.dv B.ev (2, false)).1 ≠ 0 := by
      rw [hL0t, hL2f]; dsimp only
      have : -(3 * η + 1) / Q * (-(3 * η + 1) * (3 * η ^ 2 + 2 * η + 1) / ((η + 1) * Q)) -
          2 * (3 * η + 1) / Q * ((3 * η + 1) * (1 - 3 * η ^ 2) / (2 * Q)) =
          η * (3 * η + 1) ^ 2 / ((η + 1) * Q) := by field_simp [hp1.ne', hQ_ne]; ring
      rw [this]; positivity
    have d15 : (linForm B.dv B.ev (0, true)).1 * (linForm B.dv B.ev (2, true)).2 -
        (linForm B.dv B.ev (0, true)).2 * (linForm B.dv B.ev (2, true)).1 ≠ 0 := by
      rw [hL0t, hL2t]; dsimp only
      have : -(3 * η + 1) / Q * (-2 * (3 * η + 1) / Q) - 2 * (3 * η + 1) / Q * (-3 * η * (η + 1) / Q) =
          2 * (3 * η + 1) / Q := by field_simp [hQ_ne]; ring
      rw [this]; positivity
    have d23 : (linForm B.dv B.ev (1, false)).1 * (linForm B.dv B.ev (1, true)).2 -
        (linForm B.dv B.ev (1, false)).2 * (linForm B.dv B.ev (1, true)).1 ≠ 0 := by
      rw [hL1f, hL1t]; dsimp only; simp only [zero_mul, one_mul, zero_sub]
      exact neg_ne_zero.mpr (div_ne_zero (mul_ne_zero (by norm_num) hp3.ne') hQ_ne)
    have d24 : (linForm B.dv B.ev (1, false)).1 * (linForm B.dv B.ev (2, false)).2 -
        (linForm B.dv B.ev (1, false)).2 * (linForm B.dv B.ev (2, false)).1 ≠ 0 := by
      rw [hL1f, hL2f]; dsimp only; simp only [zero_mul, one_mul, zero_sub]
      exact neg_ne_zero.mpr (div_ne_zero (mul_ne_zero hp3.ne' hp_m.ne') (mul_ne_zero two_ne_zero hQ_ne))
    have d25 : (linForm B.dv B.ev (1, false)).1 * (linForm B.dv B.ev (2, true)).2 -
        (linForm B.dv B.ev (1, false)).2 * (linForm B.dv B.ev (2, true)).1 ≠ 0 := by
      rw [hL1f, hL2t]; dsimp only; simp only [zero_mul, one_mul, zero_sub]
      exact neg_ne_zero.mpr (div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hη0.ne') hp1.ne') hQ_ne)
    have d34 : (linForm B.dv B.ev (1, true)).1 * (linForm B.dv B.ev (2, false)).2 -
        (linForm B.dv B.ev (1, true)).2 * (linForm B.dv B.ev (2, false)).1 ≠ 0 := by
      rw [hL1t, hL2f]; dsimp only
      have : -2 * (3 * η + 1) / Q * (-(3 * η + 1) * (3 * η ^ 2 + 2 * η + 1) / ((η + 1) * Q)) -
          -8 * η / ((η + 1) * Q) * ((3 * η + 1) * (1 - 3 * η ^ 2) / (2 * Q)) =
          2 * (3 * η + 1) / Q := by field_simp [hp1.ne', hQ_ne]; ring
      rw [this]; positivity
    have d35 : (linForm B.dv B.ev (1, true)).1 * (linForm B.dv B.ev (2, true)).2 -
        (linForm B.dv B.ev (1, true)).2 * (linForm B.dv B.ev (2, true)).1 ≠ 0 := by
      rw [hL1t, hL2t]; dsimp only
      have : -2 * (3 * η + 1) / Q * (-2 * (3 * η + 1) / Q) -
          -8 * η / ((η + 1) * Q) * (-3 * η * (η + 1) / Q) =
          4 / Q := by field_simp [hp1.ne', hQ_ne]; ring
      rw [this]; positivity
    have d45 : (linForm B.dv B.ev (2, false)).1 * (linForm B.dv B.ev (2, true)).2 -
        (linForm B.dv B.ev (2, false)).2 * (linForm B.dv B.ev (2, true)).1 ≠ 0 := by
      rw [hL2f, hL2t]; dsimp only
      have : (3 * η + 1) * (1 - 3 * η ^ 2) / (2 * Q) * (-2 * (3 * η + 1) / Q) -
          -(3 * η + 1) * (3 * η ^ 2 + 2 * η + 1) / ((η + 1) * Q) * (-3 * η * (η + 1) / Q) =
          -(3 * η + 1) / Q := by field_simp [hp1.ne', hQ_ne]; ring
      rw [this]; exact div_ne_zero (neg_ne_zero.mpr hp3.ne') hQ_ne
    rintro ⟨j1, m1⟩ ⟨j2, m2⟩ hne
    match j1, m1, j2, m2 with
    | 0, false, 0, false => exact absurd rfl hne
    | 0, false, 0, true => exact d01
    | 0, false, 1, false => exact d02
    | 0, false, 1, true => exact d03
    | 0, false, 2, false => exact d04
    | 0, false, 2, true => exact d05
    | 0, true, 0, false => exact hsym d01
    | 0, true, 0, true => exact absurd rfl hne
    | 0, true, 1, false => exact d12
    | 0, true, 1, true => exact d13
    | 0, true, 2, false => exact d14
    | 0, true, 2, true => exact d15
    | 1, false, 0, false => exact hsym d02
    | 1, false, 0, true => exact hsym d12
    | 1, false, 1, false => exact absurd rfl hne
    | 1, false, 1, true => exact d23
    | 1, false, 2, false => exact d24
    | 1, false, 2, true => exact d25
    | 1, true, 0, false => exact hsym d03
    | 1, true, 0, true => exact hsym d13
    | 1, true, 1, false => exact hsym d23
    | 1, true, 1, true => exact absurd rfl hne
    | 1, true, 2, false => exact d34
    | 1, true, 2, true => exact d35
    | 2, false, 0, false => exact hsym d04
    | 2, false, 0, true => exact hsym d14
    | 2, false, 1, false => exact hsym d24
    | 2, false, 1, true => exact hsym d34
    | 2, false, 2, false => exact absurd rfl hne
    | 2, false, 2, true => exact d45
    | 2, true, 0, false => exact hsym d05
    | 2, true, 0, true => exact hsym d15
    | 2, true, 1, false => exact hsym d25
    | 2, true, 1, true => exact hsym d35
    | 2, true, 2, false => exact hsym d45
    | 2, true, 2, true => exact absurd rfl hne
  refine ⟨fun i => ⟨hev_ne i, hnc_ne i, hdv_ne i⟩, hm_ne, hs2_ne, hdet_all, fun j => ?_⟩
  have hd1_eq : B.d (j, true) 1 = B.dv (j, true) / normalCoeff B.X b₀ (j, true) := by
    have : B.dv (j, true) = normalCoeff B.X b₀ (j, true) * B.d (j, true) 1 := rfl
    rw [this, mul_div_cancel_left₀ _ (hnc_ne (j, true))]
  simp only [Bool.not_false]
  rw [hd1_eq]
  fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, show (⟨2, by omega⟩ : Fin 3) = 2 from rfl]
  · rw [hd0t, hnc_val.2.1]; simp only [b₀, axisCos, freeAng₀, Bool.not_true, Bool.false_eq_true, ↓reduceIte, sin_φ₀.1, Q]
    have hval : -1 / ((1 / 2 : ℝ) ^ 3 * (-√3 * (3 * η ^ 2 + 6 * η + 1) / (3 * η + 1) / (√3 / 2))) =
        4 * (3 * η + 1) / (3 * η ^ 2 + 6 * η + 1) := by
      field_simp [hsq_ne, hp3.ne', hp_q2.ne']; ring
    rw [hval]; exact (rho_near_4 hη0 hη1).1
  · rw [hd1t, hnc_val.2.2.2.1]; simp only [b₀, axisCos, freeAng₀, Bool.not_true, Bool.false_eq_true, ↓reduceIte, sin_φ₀.2.1]
    have hval : -1 / ((-1 : ℝ) ^ 3 * (-√3 * (1 - 3 * η ^ 2) / 4 / -√3)) = 4 / (1 - 3 * η ^ 2) := by
      field_simp [hsq_ne, hp_m.ne']
    rw [hval]; exact (rho_near_4 hη0 hη1).2.1
  · rw [hd2t, hnc_val.2.2.2.2.2]; simp only [b₀, axisCos, freeAng₀, Bool.not_true, Bool.false_eq_true, ↓reduceIte, sin_φ₀.2.2]
    have hval : -1 / ((1 / 2 : ℝ) ^ 3 * (-√3 * (3 * η ^ 2 + 2 * η + 1) / (η + 1) / (√3 / 2))) =
        4 * (η + 1) / (3 * η ^ 2 + 2 * η + 1) := by
      field_simp [hsq_ne, hp1.ne', hp_q1.ne']; try ring
    rw [hval]; exact (rho_near_4 hη0 hη1).2.2

set_option maxHeartbeats 400000 in
private theorem buildData_at_base_true {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1 / 4)
    (j3 j4 d3 d4 : Fin 3 → ℝ) :
    let B := buildData true (baseJ η j3 j4) (baseU true d3 d4)
    (∀ i : Idx, B.ev i ≠ 0 ∧ normalCoeff B.X b₀ i ≠ 0 ∧ B.dv i ≠ 0) ∧
    (∀ j : Fin 3, Moff B.dv B.ev j ≠ 0) ∧
    schurDiag B.dv B.ev 2 ≠ 0 ∧
    (∀ i k : Idx, i ≠ k → (linForm B.dv B.ev i).1 * (linForm B.dv B.ev k).2 -
        (linForm B.dv B.ev i).2 * (linForm B.dv B.ev k).1 ≠ 0) ∧
    (∀ j : Fin 3,
      let ρ_f := -1 / (axisCos (b₀ (j, !true)) (freeAng₀ true j) ^ 3 * B.d (j, !true) 1)
      0 < ρ_f ∧ |ρ_f - 4| ≤ 15 * η) := by
  intro B
  obtain ⟨_, _, _, hev_val, hnc_val⟩ := buildData_at_base_geom true η j3 j4 d3 d4
  change B.ev (0, false) = -√3 ∧ B.ev (0, true) = 2 * √3 ∧ B.ev (1, false) = -√3 ∧
    B.ev (1, true) = -√3 ∧ B.ev (2, false) = 2 * √3 ∧ B.ev (2, true) = -√3 at hev_val
  change normalCoeff B.X b₀ (0, false) = √3 ∧ normalCoeff B.X b₀ (0, true) = √3 / 2 ∧
    normalCoeff B.X b₀ (1, false) = -√3 / 2 ∧ normalCoeff B.X b₀ (1, true) = -√3 ∧
    normalCoeff B.X b₀ (2, false) = -√3 / 2 ∧ normalCoeff B.X b₀ (2, true) = √3 / 2 at hnc_val
  have hsq_pos : 0 < √3 := Real.sqrt_pos.mpr (by norm_num)
  have hsq_ne : √3 ≠ 0 := hsq_pos.ne'
  have hp1 : 0 < η + 1 := by linarith
  have hp3 : 0 < 3 * η + 1 := by linarith
  have hp_m : 0 < 1 - 3 * η ^ 2 := by nlinarith
  have hp_q1 : 0 < 3 * η ^ 2 + 2 * η + 1 := by nlinarith
  have hp_q2 : 0 < 3 * η ^ 2 + 6 * η + 1 := by nlinarith
  have hθ (j : Fin 3) : B.θ j = givenAng₀ true j := by
    fin_cases j <;> simp [B, buildData, baseU]
  have hdv_g_eq (j : Fin 3) :
      B.dv (j, true) = normalCoeff B.X b₀ (j, true) *
        (-1 / (axisCos (b₀ (j, true)) (givenAng₀ true j) ^ 3 * (1 + ![0, η, 3 * η] j))) := by
    change normalCoeff B.X b₀ (j, true) * B.d (j, true) 1 = _
    congr 1
    have h1 : B.d (j, true) 1 = graphJet5OfSupport (b₀ (j, true)) (B.θ j)
        (fun k : Fin 6 => if h : k.val < 5 then baseJ η j3 j4 j ⟨k.val, h⟩ else 0) 1 := by
      simp [B, buildData]
    rw [h1, hθ j]; simp [graphJet5OfSupport, baseJ]
  have hev_eq_d0 : B.ev = eEdge b₀ (fun i _ => axisSin (b₀ i) (B.ang i) / axisCos (b₀ i) (B.ang i)) := by
    funext i; dsimp only [B, buildData, eEdge, Tvec]
    congr 2
    · rcases i with ⟨k, m⟩; cases m <;> simp [graphJet5OfSupport]
    · rcases forward i with ⟨k, m⟩; cases m <;> simp [graphJet5OfSupport]
  have hnc_ne : ∀ i : Idx, normalCoeff B.X b₀ i ≠ 0 := by
    rintro ⟨j, m⟩; fin_cases j <;> cases m <;>
      simp only [Fin.zero_eta, Fin.mk_one, show (⟨2, by omega⟩ : Fin 3) = 2 from rfl]
    · rw [hnc_val.1]; positivity
    · rw [hnc_val.2.1]; positivity
    · rw [hnc_val.2.2.1]; exact div_ne_zero (neg_ne_zero.mpr hsq_ne) two_ne_zero
    · rw [hnc_val.2.2.2.1]; exact neg_ne_zero.mpr hsq_ne
    · rw [hnc_val.2.2.2.2.1]; exact div_ne_zero (neg_ne_zero.mpr hsq_ne) two_ne_zero
    · rw [hnc_val.2.2.2.2.2]; positivity
  have hev_ne : ∀ i : Idx, B.ev i ≠ 0 := by
    rintro ⟨j, m⟩; fin_cases j <;> cases m <;>
      simp only [Fin.zero_eta, Fin.mk_one, show (⟨2, by omega⟩ : Fin 3) = 2 from rfl]
    · rw [hev_val.1]; exact neg_ne_zero.mpr hsq_ne
    · rw [hev_val.2.1]; positivity
    · rw [hev_val.2.2.1]; exact neg_ne_zero.mpr hsq_ne
    · rw [hev_val.2.2.2.1]; exact neg_ne_zero.mpr hsq_ne
    · rw [hev_val.2.2.2.2.1]; positivity
    · rw [hev_val.2.2.2.2.2]; exact neg_ne_zero.mpr hsq_ne
  have hd0t : B.dv (0, true) = -4 * √3 := by
    rw [hdv_g_eq 0, hnc_val.2.1]; simp [b₀, axisCos, givenAng₀, sin_φ₀.1]; ring
  have hd1t : B.dv (1, true) = -√3 / (η + 1) := by
    rw [hdv_g_eq 1, hnc_val.2.2.2.1]; simp [b₀, axisCos, givenAng₀, sin_φ₀.2.1]; field_simp [hp1.ne']; ring
  have hd2t : B.dv (2, true) = -4 * √3 / (3 * η + 1) := by
    rw [hdv_g_eq 2, hnc_val.2.2.2.2.2]; simp [b₀, axisCos, givenAng₀, sin_φ₀.2.2]; field_simp [hp3.ne']; ring
  have hm0 : Moff B.dv B.ev 0 = -√3 / 2 := by
    rw [Moff, hev_val.1, hev_val.2.1, hd0t]; field_simp [hsq_ne]; ring
  have hm1 : Moff B.dv B.ev 1 = √3 * (η + 1) := by
    rw [Moff, hev_val.2.2.1, hev_val.2.2.2.1, hd1t]; field_simp [hsq_ne, hp1.ne']
  have hm2 : Moff B.dv B.ev 2 = -√3 * (3 * η + 1) / 2 := by
    rw [Moff, hev_val.2.2.2.2.1, hev_val.2.2.2.2.2, hd2t]; field_simp [hsq_ne, hp3.ne']; ring
  have hdv_f_formula (j : Fin 3) : B.dv (j, false) =
      Moff B.dv B.ev j * Moff B.dv B.ev (j - 1) / Moff B.dv B.ev (j + 1) +
        B.ev (j, false) ^ 2 / B.dv (j, true) + B.ev (j - 1, true) ^ 2 / B.dv (j - 1, true) := by
    change normalCoeff B.X b₀ (j, false) * B.d (j, false) 1 = _
    have h1 : B.d (j, false) 1 = (Moff B.dv B.ev j * Moff B.dv B.ev (j - 1) / Moff B.dv B.ev (j + 1) +
        B.ev (j, false) ^ 2 / B.dv (j, true) + B.ev (j - 1, true) ^ 2 / B.dv (j - 1, true)) /
        normalCoeff B.X b₀ (j, false) := by
      change (let mf (k : Fin 3) : ℝ := -(eEdge b₀ (fun i _ => axisSin (b₀ i) (B.ang i) / axisCos (b₀ i) (B.ang i))) (k, false) *
          (eEdge b₀ (fun i _ => axisSin (b₀ i) (B.ang i) / axisCos (b₀ i) (B.ang i))) (k, true) / B.dv (k, true)
        mf j * mf (j - 1) / mf (j + 1) +
          (eEdge b₀ (fun i _ => axisSin (b₀ i) (B.ang i) / axisCos (b₀ i) (B.ang i))) (j, false) ^ 2 / B.dv (j, true) +
          (eEdge b₀ (fun i _ => axisSin (b₀ i) (B.ang i) / axisCos (b₀ i) (B.ang i))) (j - 1, true) ^ 2 / B.dv (j - 1, true)) /
        normalCoeff B.X b₀ (j, false) = _
      rw [← hev_eq_d0]; rfl
    rw [h1, mul_div_cancel₀ _ (hnc_ne (j, false))]
  have hd0f : B.dv (0, false) = -√3 * (3 * η ^ 2 + 2 * η + 1) / (4 * (η + 1)) := by
    rw [hdv_f_formula 0]; simp only [Fin.reduceAdd, Fin.reduceSub, hm0, hm1, hm2, hev_val.1,
      hev_val.2.2.2.2.2, hd0t, hd2t]
    field_simp [hsq_ne, hp1.ne', hp3.ne']; ring
  have hd1f : B.dv (1, false) = -√3 * (3 * η ^ 2 + 6 * η + 1) / (3 * η + 1) := by
    rw [hdv_f_formula 1]; simp only [Fin.reduceAdd, Fin.reduceSub, hm0, hm1, hm2, hev_val.2.1,
      hev_val.2.2.1, hd0t, hd1t]
    field_simp [hsq_ne, hp1.ne', hp3.ne']; ring
  have hd2f : B.dv (2, false) = -√3 * (1 - 3 * η ^ 2) := by
    rw [hdv_f_formula 2]; simp only [Fin.reduceAdd, Fin.reduceSub, hm0, hm1, hm2, hev_val.2.2.2.1,
      hev_val.2.2.2.2.1, hd1t, hd2t]
    field_simp [hsq_ne, hp1.ne', hp3.ne']; ring
  have hdv_ne : ∀ i : Idx, B.dv i ≠ 0 := by
    rintro ⟨j, m⟩; fin_cases j <;> cases m <;>
      simp only [Fin.zero_eta, Fin.mk_one, show (⟨2, by omega⟩ : Fin 3) = 2 from rfl]
    · rw [hd0f]; exact div_ne_zero (mul_ne_zero (neg_ne_zero.mpr hsq_ne) hp_q1.ne') (by positivity)
    · rw [hd0t]; exact mul_ne_zero (by norm_num) hsq_ne
    · rw [hd1f]; exact div_ne_zero (mul_ne_zero (neg_ne_zero.mpr hsq_ne) hp_q2.ne') hp3.ne'
    · rw [hd1t]; exact div_ne_zero (neg_ne_zero.mpr hsq_ne) hp1.ne'
    · rw [hd2f]; exact mul_ne_zero (neg_ne_zero.mpr hsq_ne) hp_m.ne'
    · rw [hd2t]; exact div_ne_zero (mul_ne_zero (by norm_num) hsq_ne) hp3.ne'
  have hm_ne : ∀ j : Fin 3, Moff B.dv B.ev j ≠ 0 := by
    intro j; fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, show (⟨2, by omega⟩ : Fin 3) = 2 from rfl]
    · rw [hm0]; exact div_ne_zero (neg_ne_zero.mpr hsq_ne) two_ne_zero
    · rw [hm1]; positivity
    · rw [hm2]; exact div_ne_zero (mul_ne_zero (neg_ne_zero.mpr hsq_ne) hp3.ne') two_ne_zero
  have hs2_ne : schurDiag B.dv B.ev 2 ≠ 0 := by
    rw [buildData_rank1 true _ _ hnc_ne hev_ne hdv_ne 2]
    exact div_ne_zero (mul_ne_zero (hm_ne 2) (hm_ne 1)) (hm_ne 0)
  have hL0f : linForm B.dv B.ev (0, false) = (1, 0) := by simp [linForm, linFormPos]
  have hL1f : linForm B.dv B.ev (1, false) = (0, 1) := by simp [linForm, linFormPos]
  have hL2f : linForm B.dv B.ev (2, false) = (1 / (2 * (η + 1)), -1 / (3 * η + 1)) := by
    simp only [linForm, linFormPos, Fin.reduceEq, ↓reduceIte, hm0, hm1, hm2, Prod.mk.injEq]
    constructor
    · field_simp [hsq_ne, hp1.ne', hp3.ne']
    · field_simp [hsq_ne, hp1.ne', hp3.ne']
  have hL0t : linForm B.dv B.ev (0, true) = (-1 / 4, 1 / 2) := by
    change (-(B.ev (0, false) * (linForm B.dv B.ev (0, false)).1 + B.ev (0, true) * (linForm B.dv B.ev (1, false)).1) / B.dv (0, true),
      -(B.ev (0, false) * (linForm B.dv B.ev (0, false)).2 + B.ev (0, true) * (linForm B.dv B.ev (1, false)).2) / B.dv (0, true)) = _
    rw [hL0f, hL1f, hev_val.1, hev_val.2.1, hd0t]; ext <;> (dsimp only; field_simp [hsq_ne]; ring)
  have hL1t : linForm B.dv B.ev (1, true) = (-1 / 2, -3 * η * (η + 1) / (3 * η + 1)) := by
    change (-(B.ev (1, false) * (linForm B.dv B.ev (1, false)).1 + B.ev (1, true) * (linForm B.dv B.ev (2, false)).1) / B.dv (1, true),
      -(B.ev (1, false) * (linForm B.dv B.ev (1, false)).2 + B.ev (1, true) * (linForm B.dv B.ev (2, false)).2) / B.dv (1, true)) = _
    rw [hL1f, hL2f, hev_val.2.2.1, hev_val.2.2.2.1, hd1t]; ext <;>
      (dsimp only; field_simp [hsq_ne, hp1.ne', hp3.ne']; ring)
  have hL2t : linForm B.dv B.ev (2, true) = (-η * (3 * η + 1) / (4 * (η + 1)), -1 / 2) := by
    change (-(B.ev (2, false) * (linForm B.dv B.ev (2, false)).1 + B.ev (2, true) * (linForm B.dv B.ev (0, false)).1) / B.dv (2, true),
      -(B.ev (2, false) * (linForm B.dv B.ev (2, false)).2 + B.ev (2, true) * (linForm B.dv B.ev (0, false)).2) / B.dv (2, true)) = _
    rw [hL2f, hL0f, hev_val.2.2.2.2.1, hev_val.2.2.2.2.2, hd2t]; ext <;>
      (dsimp only; field_simp [hsq_ne, hp1.ne', hp3.ne']; ring)
  have hdet_all : ∀ i k : Idx, i ≠ k → (linForm B.dv B.ev i).1 * (linForm B.dv B.ev k).2 -
      (linForm B.dv B.ev i).2 * (linForm B.dv B.ev k).1 ≠ 0 := by
    have hsym {a b c d : ℝ} (h : a * d - b * c ≠ 0) : c * b - d * a ≠ 0 := fun h0 => h (by linarith)
    have d01 : (linForm B.dv B.ev (0, false)).1 * (linForm B.dv B.ev (0, true)).2 -
        (linForm B.dv B.ev (0, false)).2 * (linForm B.dv B.ev (0, true)).1 ≠ 0 := by rw [hL0f, hL0t]; norm_num
    have d02 : (linForm B.dv B.ev (0, false)).1 * (linForm B.dv B.ev (1, false)).2 -
        (linForm B.dv B.ev (0, false)).2 * (linForm B.dv B.ev (1, false)).1 ≠ 0 := by rw [hL0f, hL1f]; norm_num
    have d03 : (linForm B.dv B.ev (0, false)).1 * (linForm B.dv B.ev (1, true)).2 -
        (linForm B.dv B.ev (0, false)).2 * (linForm B.dv B.ev (1, true)).1 ≠ 0 := by
      rw [hL0f, hL1t]; dsimp only; simp only [one_mul, zero_mul, sub_zero]
      exact div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hη0.ne') hp1.ne') hp3.ne'
    have d04 : (linForm B.dv B.ev (0, false)).1 * (linForm B.dv B.ev (2, false)).2 -
        (linForm B.dv B.ev (0, false)).2 * (linForm B.dv B.ev (2, false)).1 ≠ 0 := by
      rw [hL0f, hL2f]; dsimp only; simp only [one_mul, zero_mul, sub_zero]
      exact div_ne_zero (by norm_num) hp3.ne'
    have d05 : (linForm B.dv B.ev (0, false)).1 * (linForm B.dv B.ev (2, true)).2 -
        (linForm B.dv B.ev (0, false)).2 * (linForm B.dv B.ev (2, true)).1 ≠ 0 := by rw [hL0f, hL2t]; norm_num
    have d12 : (linForm B.dv B.ev (0, true)).1 * (linForm B.dv B.ev (1, false)).2 -
        (linForm B.dv B.ev (0, true)).2 * (linForm B.dv B.ev (1, false)).1 ≠ 0 := by rw [hL0t, hL1f]; norm_num
    have d13 : (linForm B.dv B.ev (0, true)).1 * (linForm B.dv B.ev (1, true)).2 -
        (linForm B.dv B.ev (0, true)).2 * (linForm B.dv B.ev (1, true)).1 ≠ 0 := by
      rw [hL0t, hL1t]; dsimp only
      have : -1 / 4 * (-3 * η * (η + 1) / (3 * η + 1)) - 1 / 2 * (-1 / 2) =
          (3 * η ^ 2 + 6 * η + 1) / (4 * (3 * η + 1)) := by field_simp [hp3.ne']; ring
      rw [this]; positivity
    have d14 : (linForm B.dv B.ev (0, true)).1 * (linForm B.dv B.ev (2, false)).2 -
        (linForm B.dv B.ev (0, true)).2 * (linForm B.dv B.ev (2, false)).1 ≠ 0 := by
      rw [hL0t, hL2f]; dsimp only
      have : -1 / 4 * (-1 / (3 * η + 1)) - 1 / 2 * (1 / (2 * (η + 1))) =
          -η / (2 * (η + 1) * (3 * η + 1)) := by field_simp [hp1.ne', hp3.ne']; ring
      rw [this]; exact div_ne_zero (neg_ne_zero.mpr hη0.ne') (by positivity)
    have d15 : (linForm B.dv B.ev (0, true)).1 * (linForm B.dv B.ev (2, true)).2 -
        (linForm B.dv B.ev (0, true)).2 * (linForm B.dv B.ev (2, true)).1 ≠ 0 := by
      rw [hL0t, hL2t]; dsimp only
      have : -1 / 4 * (-1 / 2) - 1 / 2 * (-η * (3 * η + 1) / (4 * (η + 1))) =
          (3 * η ^ 2 + 2 * η + 1) / (8 * (η + 1)) := by field_simp [hp1.ne']; ring
      rw [this]; positivity
    have d23 : (linForm B.dv B.ev (1, false)).1 * (linForm B.dv B.ev (1, true)).2 -
        (linForm B.dv B.ev (1, false)).2 * (linForm B.dv B.ev (1, true)).1 ≠ 0 := by rw [hL1f, hL1t]; norm_num
    have d24 : (linForm B.dv B.ev (1, false)).1 * (linForm B.dv B.ev (2, false)).2 -
        (linForm B.dv B.ev (1, false)).2 * (linForm B.dv B.ev (2, false)).1 ≠ 0 := by
      rw [hL1f, hL2f]; dsimp only; simp only [zero_mul, one_mul, zero_sub]
      exact neg_ne_zero.mpr (div_ne_zero one_ne_zero (by positivity))
    have d25 : (linForm B.dv B.ev (1, false)).1 * (linForm B.dv B.ev (2, true)).2 -
        (linForm B.dv B.ev (1, false)).2 * (linForm B.dv B.ev (2, true)).1 ≠ 0 := by
      rw [hL1f, hL2t]; dsimp only; simp only [zero_mul, one_mul, zero_sub]
      exact neg_ne_zero.mpr (div_ne_zero (mul_ne_zero (neg_ne_zero.mpr hη0.ne') hp3.ne') (by positivity))
    have d34 : (linForm B.dv B.ev (1, true)).1 * (linForm B.dv B.ev (2, false)).2 -
        (linForm B.dv B.ev (1, true)).2 * (linForm B.dv B.ev (2, false)).1 ≠ 0 := by
      rw [hL1t, hL2f]; dsimp only
      have : -1 / 2 * (-1 / (3 * η + 1)) - -3 * η * (η + 1) / (3 * η + 1) * (1 / (2 * (η + 1))) = 1 / 2 := by
        field_simp [hp1.ne', hp3.ne']; ring
      rw [this]; norm_num
    have d35 : (linForm B.dv B.ev (1, true)).1 * (linForm B.dv B.ev (2, true)).2 -
        (linForm B.dv B.ev (1, true)).2 * (linForm B.dv B.ev (2, true)).1 ≠ 0 := by
      rw [hL1t, hL2t]; dsimp only
      have : -1 / 2 * (-1 / 2) - -3 * η * (η + 1) / (3 * η + 1) * (-η * (3 * η + 1) / (4 * (η + 1))) =
          (1 - 3 * η ^ 2) / 4 := by field_simp [hp1.ne', hp3.ne']; ring
      rw [this]; positivity
    have d45 : (linForm B.dv B.ev (2, false)).1 * (linForm B.dv B.ev (2, true)).2 -
        (linForm B.dv B.ev (2, false)).2 * (linForm B.dv B.ev (2, true)).1 ≠ 0 := by
      rw [hL2f, hL2t]; dsimp only
      have : 1 / (2 * (η + 1)) * (-1 / 2) - -1 / (3 * η + 1) * (-η * (3 * η + 1) / (4 * (η + 1))) = -1 / 4 := by
        field_simp [hp1.ne', hp3.ne']; ring
      rw [this]; norm_num
    rintro ⟨j1, m1⟩ ⟨j2, m2⟩ hne
    match j1, m1, j2, m2 with
    | 0, false, 0, false => exact absurd rfl hne
    | 0, false, 0, true => exact d01
    | 0, false, 1, false => exact d02
    | 0, false, 1, true => exact d03
    | 0, false, 2, false => exact d04
    | 0, false, 2, true => exact d05
    | 0, true, 0, false => exact hsym d01
    | 0, true, 0, true => exact absurd rfl hne
    | 0, true, 1, false => exact d12
    | 0, true, 1, true => exact d13
    | 0, true, 2, false => exact d14
    | 0, true, 2, true => exact d15
    | 1, false, 0, false => exact hsym d02
    | 1, false, 0, true => exact hsym d12
    | 1, false, 1, false => exact absurd rfl hne
    | 1, false, 1, true => exact d23
    | 1, false, 2, false => exact d24
    | 1, false, 2, true => exact d25
    | 1, true, 0, false => exact hsym d03
    | 1, true, 0, true => exact hsym d13
    | 1, true, 1, false => exact hsym d23
    | 1, true, 1, true => exact absurd rfl hne
    | 1, true, 2, false => exact d34
    | 1, true, 2, true => exact d35
    | 2, false, 0, false => exact hsym d04
    | 2, false, 0, true => exact hsym d14
    | 2, false, 1, false => exact hsym d24
    | 2, false, 1, true => exact hsym d34
    | 2, false, 2, false => exact absurd rfl hne
    | 2, false, 2, true => exact d45
    | 2, true, 0, false => exact hsym d05
    | 2, true, 0, true => exact hsym d15
    | 2, true, 1, false => exact hsym d25
    | 2, true, 1, true => exact hsym d35
    | 2, true, 2, false => exact hsym d45
    | 2, true, 2, true => exact absurd rfl hne
  refine ⟨fun i => ⟨hev_ne i, hnc_ne i, hdv_ne i⟩, hm_ne, hs2_ne, hdet_all, fun j => ?_⟩
  have hd1_eq : B.d (j, false) 1 = B.dv (j, false) / normalCoeff B.X b₀ (j, false) := by
    have : B.dv (j, false) = normalCoeff B.X b₀ (j, false) * B.d (j, false) 1 := rfl
    rw [this, mul_div_cancel_left₀ _ (hnc_ne (j, false))]
  simp only [Bool.not_true]
  rw [hd1_eq]
  fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, show (⟨2, by omega⟩ : Fin 3) = 2 from rfl]
  · rw [hd0f, hnc_val.1]; simp only [b₀, axisCos, freeAng₀, Bool.not_false, ↓reduceIte, cos_ψ₀.1]
    have hval : -1 / ((1 : ℝ) ^ 3 * (-√3 * (3 * η ^ 2 + 2 * η + 1) / (4 * (η + 1)) / √3)) =
        4 * (η + 1) / (3 * η ^ 2 + 2 * η + 1) := by
      field_simp [hsq_ne, hp1.ne', hp_q1.ne']
    rw [hval]; exact (rho_near_4 hη0 hη1).2.2
  · rw [hd1f, hnc_val.2.2.1]; simp only [b₀, axisCos, freeAng₀, Bool.not_false, ↓reduceIte, cos_ψ₀.2.1]
    have hval : -1 / ((-1 / 2 : ℝ) ^ 3 * (-√3 * (3 * η ^ 2 + 6 * η + 1) / (3 * η + 1) / (-√3 / 2))) =
        4 * (3 * η + 1) / (3 * η ^ 2 + 6 * η + 1) := by
      field_simp [hsq_ne, hp3.ne', hp_q2.ne']; try ring
    rw [hval]; exact (rho_near_4 hη0 hη1).1
  · rw [hd2f, hnc_val.2.2.2.2.1]; simp only [b₀, axisCos, freeAng₀, Bool.not_false, ↓reduceIte, cos_ψ₀.2.2]
    have hval : -1 / ((-1 / 2 : ℝ) ^ 3 * (-√3 * (1 - 3 * η ^ 2) / (-√3 / 2))) = 4 / (1 - 3 * η ^ 2) := by
      field_simp [hsq_ne, hp_m.ne']; try ring
    rw [hval]; exact (rho_near_4 hη0 hη1).2.1


/-- Full base evaluation of `dv`, `Moff`, `schurDiag`, all 15 `linForm` determinants, and `ρ_free`! -/
theorem buildData_at_base (side : Bool) {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1 / 4)
    (j3 j4 d3 d4 : Fin 3 → ℝ) :
    let B := buildData side (baseJ η j3 j4) (baseU side d3 d4)
    (∀ j : Fin 3, B.X (j, false) = direction (ψ₀ j) ∧ B.X (j, true) = direction (φ₀ j)) ∧
    (∀ j : Fin 3, B.ang (j, false) = ψ₀ j ∧ B.ang (j, true) = φ₀ j) ∧
    (∀ j : Fin 3, B.c_len j = √3) ∧
    (∀ i : Idx, B.ev i ≠ 0 ∧ normalCoeff B.X b₀ i ≠ 0 ∧ B.dv i ≠ 0) ∧
    (∀ j : Fin 3, Moff B.dv B.ev j ≠ 0) ∧
    schurDiag B.dv B.ev 2 ≠ 0 ∧
    (∀ i k : Idx, i ≠ k → (linForm B.dv B.ev i).1 * (linForm B.dv B.ev k).2 -
        (linForm B.dv B.ev i).2 * (linForm B.dv B.ev k).1 ≠ 0) ∧
    (∀ j : Fin 3,
      let ρ_f := -1 / (axisCos (b₀ (j, !side)) (freeAng₀ side j) ^ 3 * B.d (j, !side) 1)
      0 < ρ_f ∧ |ρ_f - 4| ≤ 15 * η) := by
  obtain ⟨hX, hang, hc_len, _, _⟩ := buildData_at_base_geom side η j3 j4 d3 d4
  cases side
  · exact ⟨hX, hang, hc_len, buildData_at_base_false hη0 hη1 j3 j4 d3 d4⟩
  · exact ⟨hX, hang, hc_len, buildData_at_base_true hη0 hη1 j3 j4 d3 d4⟩

/-! ### Smoothness of `buildData` and `F_map` at the equilateral base point -/

private theorem contDiffAt_graphJet5OfSupport {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (b : Bool) {t : E → ℝ} {hj : Fin 6 → E → ℝ} {p₀ : E}
    (ht : ContDiffAt ℝ ∞ t p₀) (hhj : ∀ m : Fin 6, ContDiffAt ℝ ∞ (hj m) p₀)
    (hc : axisCos b (t p₀) ≠ 0) (hr0 : hj 0 p₀ + hj 2 p₀ ≠ 0) (k : Fin 5) :
    ContDiffAt ℝ ∞ (fun p => graphJet5OfSupport b (t p) (fun m => hj m p) k) p₀ := by
  have hcs : ContDiffAt ℝ ∞ (fun p => axisCos b (t p)) p₀ := by
    cases b
    · exact Real.contDiff_sin.contDiffAt.comp p₀ ht
    · exact Real.contDiff_cos.contDiffAt.comp p₀ ht
  have hss : ContDiffAt ℝ ∞ (fun p => axisSin b (t p)) p₀ := by
    cases b
    · exact (Real.contDiff_cos.contDiffAt.comp p₀ ht).neg
    · exact (Real.contDiff_sin.contDiffAt.comp p₀ ht).neg
  have hr0_s : ContDiffAt ℝ ∞ (fun p => hj 0 p + hj 2 p) p₀ := (hhj 0).add (hhj 2)
  have hr1_s : ContDiffAt ℝ ∞ (fun p => hj 1 p + hj 3 p) p₀ := (hhj 1).add (hhj 3)
  have hr2_s : ContDiffAt ℝ ∞ (fun p => hj 2 p + hj 4 p) p₀ := (hhj 2).add (hhj 4)
  have hr3_s : ContDiffAt ℝ ∞ (fun p => hj 3 p + hj 5 p) p₀ := (hhj 3).add (hhj 5)
  fin_cases k
  · change ContDiffAt ℝ ∞ (fun p => axisSin b (t p) / axisCos b (t p)) p₀
    exact hss.div hcs hc
  · change ContDiffAt ℝ ∞ (fun p => -1 / (axisCos b (t p) ^ 3 * (hj 0 p + hj 2 p))) p₀
    exact contDiffAt_const.div ((hcs.pow 3).mul hr0_s) (mul_ne_zero (pow_ne_zero 3 hc) hr0)
  · change ContDiffAt ℝ ∞ (fun p =>
      axisSign b * (hj 1 p + hj 3 p) / (axisCos b (t p) ^ 4 * (hj 0 p + hj 2 p) ^ 3) +
      3 * axisSin b (t p) / (axisCos b (t p) ^ 5 * (hj 0 p + hj 2 p) ^ 2)) p₀
    exact ((contDiffAt_const.mul hr1_s).div ((hcs.pow 4).mul (hr0_s.pow 3))
        (mul_ne_zero (pow_ne_zero 4 hc) (pow_ne_zero 3 hr0))).add
      ((contDiffAt_const.mul hss).div ((hcs.pow 5).mul (hr0_s.pow 2))
        (mul_ne_zero (pow_ne_zero 5 hc) (pow_ne_zero 2 hr0)))
  · change ContDiffAt ℝ ∞ (fun p =>
      (hj 2 p + hj 4 p) / (axisCos b (t p) ^ 5 * (hj 0 p + hj 2 p) ^ 4) +
      (12 * axisCos b (t p) ^ 2 * (hj 0 p + hj 2 p) ^ 2 -
        3 * axisCos b (t p) ^ 2 * (hj 1 p + hj 3 p) ^ 2 -
        10 * axisCos b (t p) * (hj 0 p + hj 2 p) * (hj 1 p + hj 3 p) * axisSin b (t p) * axisSign b -
        15 * (hj 0 p + hj 2 p) ^ 2) /
      (axisCos b (t p) ^ 7 * (hj 0 p + hj 2 p) ^ 5)) p₀
    exact (hr2_s.div ((hcs.pow 5).mul (hr0_s.pow 4))
        (mul_ne_zero (pow_ne_zero 5 hc) (pow_ne_zero 4 hr0))).add
      ((((((contDiffAt_const.mul (hcs.pow 2)).mul (hr0_s.pow 2)).sub
        ((contDiffAt_const.mul (hcs.pow 2)).mul (hr1_s.pow 2))).sub
        (((((contDiffAt_const.mul hcs).mul hr0_s).mul hr1_s).mul hss).mul contDiffAt_const)).sub
        (contDiffAt_const.mul (hr0_s.pow 2))).div ((hcs.pow 7).mul (hr0_s.pow 5))
        (mul_ne_zero (pow_ne_zero 7 hc) (pow_ne_zero 5 hr0)))
  · change ContDiffAt ℝ ∞ (fun p =>
      axisSign b * (hj 3 p + hj 5 p) / (axisCos b (t p) ^ 6 * (hj 0 p + hj 2 p) ^ 5) +
      axisSign b * (-86 * axisCos b (t p) ^ 3 * (hj 0 p + hj 2 p) ^ 2 * (hj 1 p + hj 3 p) -
        10 * axisCos b (t p) ^ 3 * (hj 0 p + hj 2 p) * (hj 1 p + hj 3 p) * (hj 2 p + hj 4 p) +
        15 * axisCos b (t p) ^ 3 * (hj 1 p + hj 3 p) ^ 3 -
        60 * axisCos b (t p) ^ 2 * (hj 0 p + hj 2 p) ^ 3 * axisSin b (t p) * axisSign b -
        15 * axisCos b (t p) ^ 2 * (hj 0 p + hj 2 p) ^ 2 * (hj 2 p + hj 4 p) * axisSin b (t p) * axisSign b +
        55 * axisCos b (t p) ^ 2 * (hj 0 p + hj 2 p) * (hj 1 p + hj 3 p) ^ 2 * axisSin b (t p) * axisSign b +
        105 * axisCos b (t p) * (hj 0 p + hj 2 p) ^ 2 * (hj 1 p + hj 3 p) +
        105 * (hj 0 p + hj 2 p) ^ 3 * axisSin b (t p) * axisSign b) /
      (axisCos b (t p) ^ 9 * (hj 0 p + hj 2 p) ^ 7)) p₀
    have hnum : ContDiffAt ℝ ∞ (fun p => axisSign b *
      (-86 * axisCos b (t p) ^ 3 * (hj 0 p + hj 2 p) ^ 2 * (hj 1 p + hj 3 p) -
        10 * axisCos b (t p) ^ 3 * (hj 0 p + hj 2 p) * (hj 1 p + hj 3 p) * (hj 2 p + hj 4 p) +
        15 * axisCos b (t p) ^ 3 * (hj 1 p + hj 3 p) ^ 3 -
        60 * axisCos b (t p) ^ 2 * (hj 0 p + hj 2 p) ^ 3 * axisSin b (t p) * axisSign b -
        15 * axisCos b (t p) ^ 2 * (hj 0 p + hj 2 p) ^ 2 * (hj 2 p + hj 4 p) * axisSin b (t p) * axisSign b +
        55 * axisCos b (t p) ^ 2 * (hj 0 p + hj 2 p) * (hj 1 p + hj 3 p) ^ 2 * axisSin b (t p) * axisSign b +
        105 * axisCos b (t p) * (hj 0 p + hj 2 p) ^ 2 * (hj 1 p + hj 3 p) +
        105 * (hj 0 p + hj 2 p) ^ 3 * axisSin b (t p) * axisSign b)) p₀ :=
      contDiffAt_const.mul
        ((((((((contDiffAt_const.mul (hcs.pow 3)).mul (hr0_s.pow 2)).mul hr1_s).sub
          ((((contDiffAt_const.mul (hcs.pow 3)).mul hr0_s).mul hr1_s).mul hr2_s)).add
          ((contDiffAt_const.mul (hcs.pow 3)).mul (hr1_s.pow 3))).sub
          ((((contDiffAt_const.mul (hcs.pow 2)).mul (hr0_s.pow 3)).mul hss).mul contDiffAt_const)).sub
          (((((contDiffAt_const.mul (hcs.pow 2)).mul (hr0_s.pow 2)).mul hr2_s).mul hss).mul contDiffAt_const)).add
          (((((contDiffAt_const.mul (hcs.pow 2)).mul hr0_s).mul (hr1_s.pow 2)).mul hss).mul contDiffAt_const) |>.add
          (((contDiffAt_const.mul hcs).mul (hr0_s.pow 2)).mul hr1_s) |>.add
          (((contDiffAt_const.mul (hr0_s.pow 3)).mul hss).mul contDiffAt_const))
    exact ((contDiffAt_const.mul hr3_s).div ((hcs.pow 6).mul (hr0_s.pow 5))
        (mul_ne_zero (pow_ne_zero 6 hc) (pow_ne_zero 5 hr0))).add
      (hnum.div ((hcs.pow 9).mul (hr0_s.pow 7)) (mul_ne_zero (pow_ne_zero 9 hc) (pow_ne_zero 7 hr0)))

/-- Smoothness of all geometric/jet fields of `buildData` at the equilateral base point! -/
theorem contDiffAt_buildData (side : Bool) {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1 / 4)
    (j3 j4 d3 d4 : Fin 3 → ℝ) :
    let p₀ : Jet5Ang × (Fin 9 → ℝ) := (baseJ η j3 j4, baseU side d3 d4)
    (∀ j : Fin 3, ContDiffAt ℝ ∞ (fun p : Jet5Ang × (Fin 9 → ℝ) => (buildData side p.1 p.2).α_f j) p₀) ∧
    (∀ j : Fin 3, ContDiffAt ℝ ∞ (fun p : Jet5Ang × (Fin 9 → ℝ) => (buildData side p.1 p.2).w_f j) p₀) ∧
    (∀ j : Fin 3, ContDiffAt ℝ ∞ (fun p : Jet5Ang × (Fin 9 → ℝ) => (buildData side p.1 p.2).q_g j) p₀) ∧
    (∀ j : Fin 3, ContDiffAt ℝ ∞ (fun p : Jet5Ang × (Fin 9 → ℝ) => (buildData side p.1 p.2).c_len j) p₀) ∧
    (∀ i : Idx, ContDiffAt ℝ ∞ (fun p : Jet5Ang × (Fin 9 → ℝ) => (buildData side p.1 p.2).X i) p₀) ∧
    (∀ i : Idx, ∀ k : Fin 5, ContDiffAt ℝ ∞ (fun p : Jet5Ang × (Fin 9 → ℝ) => (buildData side p.1 p.2).d i k) p₀) ∧
    (∀ i : Idx, ContDiffAt ℝ ∞ (fun p : Jet5Ang × (Fin 9 → ℝ) => (buildData side p.1 p.2).dv i) p₀) ∧
    (∀ i : Idx, ContDiffAt ℝ ∞ (fun p : Jet5Ang × (Fin 9 → ℝ) => (buildData side p.1 p.2).ev i) p₀) ∧
    (∀ i : Idx, ContDiffAt ℝ ∞ (fun p : Jet5Ang × (Fin 9 → ℝ) => normalCoeff (buildData side p.1 p.2).X b₀ i) p₀) := by
  intro p₀
  have hbase := buildData_at_base side hη0 hη1 j3 j4 d3 d4
  have hsq_pos : 0 < √3 := Real.sqrt_pos.mpr (by norm_num)
  have hJ_sm (j : Fin 3) (k : Fin 5) : ContDiffAt ℝ ∞ (fun p : Jet5Ang × (Fin 9 → ℝ) => p.1 j k) p₀ :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 => ℝ) k).comp
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => Fin 5 → ℝ) j).comp
        (ContinuousLinearMap.fst ℝ Jet5Ang (Fin 9 → ℝ)))).contDiff.contDiffAt
  have hu_sm (c : Fin 9) : ContDiffAt ℝ ∞ (fun p : Jet5Ang × (Fin 9 → ℝ) => p.2 c) p₀ :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 9 => ℝ) c).comp
      (ContinuousLinearMap.snd ℝ Jet5Ang (Fin 9 → ℝ))).contDiff.contDiffAt
  have hθ_sm (j : Fin 3) : ContDiffAt ℝ ∞ (fun p : Jet5Ang × (Fin 9 → ℝ) => (buildData side p.1 p.2).θ j) p₀ :=
    hu_sm ⟨j.val, by omega⟩
  have hdir_sm {f : Jet5Ang × (Fin 9 → ℝ) → ℝ} (hf : ContDiffAt ℝ ∞ f p₀) :
      ContDiffAt ℝ ∞ (fun p => direction (f p)) p₀ :=
    direction_smooth.contDiffAt.comp p₀ hf
  have hrot_sm {f : Jet5Ang × (Fin 9 → ℝ) → P} (hf : ContDiffAt ℝ ∞ f p₀) :
      ContDiffAt ℝ ∞ (fun p => rot90 (f p)) p₀ := by
    have hL : ContDiff ℝ ∞ rot90 := by
      have : rot90 = (LinearMap.toContinuousLinearMap
          { toFun := rot90
            map_add' := fun u v => by ext c; fin_cases c <;> (simp [rot90_apply]; try ring)
            map_smul' := fun a u => by ext c; fin_cases c <;> simp [rot90_apply] } : P →L[ℝ] P) := rfl
      rw [this]; exact ContinuousLinearMap.contDiff _
    exact hL.contDiffAt.comp p₀ hf
  have hqg_sm (j : Fin 3) : ContDiffAt ℝ ∞ (fun p : Jet5Ang × (Fin 9 → ℝ) => (buildData side p.1 p.2).q_g j) p₀ :=
    ((hJ_sm j 0).smul (hdir_sm (hθ_sm j))).add ((hJ_sm j 1).smul (hrot_sm (hdir_sm (hθ_sm j))))
  have hαf_sm (j : Fin 3) : ContDiffAt ℝ ∞ (fun p : Jet5Ang × (Fin 9 → ℝ) => (buildData side p.1 p.2).α_f j) p₀ := by
    have hdiff_sm : ContDiffAt ℝ ∞ (fun p : Jet5Ang × (Fin 9 → ℝ) =>
        if side then (buildData side p.1 p.2).q_g (j - 1) - (buildData side p.1 p.2).q_g j
        else (buildData side p.1 p.2).q_g (j + 1) - (buildData side p.1 p.2).q_g j) p₀ := by
      cases side
      · simpa using (hqg_sm (j + 1)).sub (hqg_sm j)
      · simpa using (hqg_sm (j - 1)).sub (hqg_sm j)
    have hinner_ne : inner ℝ (direction (freeAng₀ side j))
        (if side then (buildData side p₀.1 p₀.2).q_g (j - 1) - (buildData side p₀.1 p₀.2).q_g j
        else (buildData side p₀.1 p₀.2).q_g (j + 1) - (buildData side p₀.1 p₀.2).q_g j) ≠ 0 := by
      have hqg_b (k : Fin 3) : (buildData side p₀.1 p₀.2).q_g k = direction (givenAng₀ side k) := by
        have h1 := hbase.1 k; cases side
        · exact h1.1
        · exact h1.2
      cases side
      · simp only [Bool.false_eq_true, ↓reduceIte, hqg_b, givenAng₀, freeAng₀, eq_chord_base,
          inner_smul_right, real_inner_self_eq_norm_sq, direction_norm, one_pow, mul_one]
        exact hsq_pos.ne'
      · simp only [↓reduceIte, hqg_b, givenAng₀, freeAng₀, eq_jump_base,
          inner_smul_right, real_inner_self_eq_norm_sq, direction_norm, one_pow, mul_one]
        exact hsq_pos.ne'
    exact contDiffAt_angleNear hdiff_sm hinner_ne
  have hdet2_sm {f g : Jet5Ang × (Fin 9 → ℝ) → P} (hf : ContDiffAt ℝ ∞ f p₀) (hg : ContDiffAt ℝ ∞ g p₀) :
      ContDiffAt ℝ ∞ (fun p => det2 (f p) (g p)) p₀ := by
    have hc (v : Jet5Ang × (Fin 9 → ℝ) → P) (hv : ContDiffAt ℝ ∞ v p₀) (i : Fin 2) :
        ContDiffAt ℝ ∞ (fun p => v p i) p₀ :=
      ((EuclideanSpace.proj i : P →L[ℝ] ℝ).contDiff.contDiffAt).comp p₀ hv
    exact ((hc f hf 0).mul (hc g hg 1)).sub ((hc f hf 1).mul (hc g hg 0))
  have hD_ne : det2 (direction ((buildData side p₀.1 p₀.2).θ 1)) (direction ((buildData side p₀.1 p₀.2).θ 2)) ≠ 0 := by
    have h1 : (buildData side p₀.1 p₀.2).θ 1 = givenAng₀ side 1 := by simp [p₀, buildData, baseU]
    have h2 : (buildData side p₀.1 p₀.2).θ 2 = givenAng₀ side 2 := by simp [p₀, buildData, baseU]
    rw [h1, h2]
    cases side <;>
      simp [det2, givenAng₀, direction, cos_ψ₀.2.1, cos_ψ₀.2.2, sin_ψ₀.2.1, sin_ψ₀.2.2,
        cos_φ₀.2.1, cos_φ₀.2.2, sin_φ₀.2.1, sin_φ₀.2.2]; ring_nf; positivity
  have hclen_sm (j : Fin 3) : ContDiffAt ℝ ∞ (fun p : Jet5Ang × (Fin 9 → ℝ) => (buildData side p.1 p.2).c_len j) p₀ := by
    fin_cases j
    · exact contDiffAt_const
    · exact (contDiffAt_const.mul (hdet2_sm (hdir_sm (hθ_sm 0)) (hdir_sm (hθ_sm 2)))).div
        (hdet2_sm (hdir_sm (hθ_sm 1)) (hdir_sm (hθ_sm 2))) hD_ne
    · exact (contDiffAt_const.mul (hdet2_sm (hdir_sm (hθ_sm 1)) (hdir_sm (hθ_sm 0)))).div
        (hdet2_sm (hdir_sm (hθ_sm 1)) (hdir_sm (hθ_sm 2))) hD_ne
  have hwf_sm (j : Fin 3) : ContDiffAt ℝ ∞ (fun p : Jet5Ang × (Fin 9 → ℝ) => (buildData side p.1 p.2).w_f j) p₀ := by
    have hw0_sm : ContDiffAt ℝ ∞ (fun p : Jet5Ang × (Fin 9 → ℝ) => (buildData side p.1 p.2).w_f 0) p₀ := by
      cases side
      · change ContDiffAt ℝ ∞ (fun p : Jet5Ang × (Fin 9 → ℝ) =>
            (1 / 3 : ℝ) • ((2 * (buildData false p.1 p.2).c_len 1) • direction ((buildData false p.1 p.2).θ 1) +
              (buildData false p.1 p.2).c_len 2 • direction ((buildData false p.1 p.2).θ 2))) p₀
        exact (contDiffAt_const (c := (1 / 3 : ℝ))).smul (((contDiffAt_const (c := (2 : ℝ)).mul (hclen_sm 1)).smul (hdir_sm (hθ_sm 1))).add
          ((hclen_sm 2).smul (hdir_sm (hθ_sm 2))))
      · change ContDiffAt ℝ ∞ (fun p : Jet5Ang × (Fin 9 → ℝ) =>
            (-(1 / 3 : ℝ)) • ((2 * (buildData true p.1 p.2).c_len 0) • direction ((buildData true p.1 p.2).θ 0) +
              (buildData true p.1 p.2).c_len 1 • direction ((buildData true p.1 p.2).θ 1))) p₀
        exact (contDiffAt_const (c := (-(1 / 3 : ℝ)))).smul (((contDiffAt_const (c := (2 : ℝ)).mul (hclen_sm 0)).smul (hdir_sm (hθ_sm 0))).add
          ((hclen_sm 1).smul (hdir_sm (hθ_sm 1))))
    have hw1_sm : ContDiffAt ℝ ∞ (fun p : Jet5Ang × (Fin 9 → ℝ) => (buildData side p.1 p.2).w_f 1) p₀ := by
      cases side
      · change ContDiffAt ℝ ∞ (fun p : Jet5Ang × (Fin 9 → ℝ) =>
            (buildData false p.1 p.2).w_f 0 - (buildData false p.1 p.2).c_len 1 • direction ((buildData false p.1 p.2).θ 1)) p₀
        exact hw0_sm.sub ((hclen_sm 1).smul (hdir_sm (hθ_sm 1)))
      · change ContDiffAt ℝ ∞ (fun p : Jet5Ang × (Fin 9 → ℝ) =>
            (buildData true p.1 p.2).w_f 0 + (buildData true p.1 p.2).c_len 0 • direction ((buildData true p.1 p.2).θ 0)) p₀
        exact hw0_sm.add ((hclen_sm 0).smul (hdir_sm (hθ_sm 0)))
    fin_cases j
    · exact hw0_sm
    · exact hw1_sm
    · cases side
      · change ContDiffAt ℝ ∞ (fun p : Jet5Ang × (Fin 9 → ℝ) =>
            (buildData false p.1 p.2).w_f 1 - (buildData false p.1 p.2).c_len 2 • direction ((buildData false p.1 p.2).θ 2)) p₀
        exact hw1_sm.sub ((hclen_sm 2).smul (hdir_sm (hθ_sm 2)))
      · change ContDiffAt ℝ ∞ (fun p : Jet5Ang × (Fin 9 → ℝ) =>
            (buildData true p.1 p.2).w_f 1 + (buildData true p.1 p.2).c_len 1 • direction ((buildData true p.1 p.2).θ 1)) p₀
        exact hw1_sm.add ((hclen_sm 1).smul (hdir_sm (hθ_sm 1)))
  have hX_sm (i : Idx) : ContDiffAt ℝ ∞ (fun p : Jet5Ang × (Fin 9 → ℝ) => (buildData side p.1 p.2).X i) p₀ := by
    rcases i with ⟨j, m⟩
    by_cases hm : m = side
    · subst hm
      have heq : (fun p : Jet5Ang × (Fin 9 → ℝ) => (buildData m p.1 p.2).X (j, m)) =
          fun p => (buildData m p.1 p.2).q_g j := funext fun _ => by simp [buildData]
      rw [heq]; exact hqg_sm j
    · have heq : (fun p : Jet5Ang × (Fin 9 → ℝ) => (buildData side p.1 p.2).X (j, m)) =
          fun p => (buildData side p.1 p.2).w_f j := funext fun _ => by simp [buildData, hm]
      rw [heq]; exact hwf_sm j
  have hang_sm (i : Idx) : ContDiffAt ℝ ∞ (fun p : Jet5Ang × (Fin 9 → ℝ) => (buildData side p.1 p.2).ang i) p₀ := by
    rcases i with ⟨j, m⟩
    by_cases hm : m = side
    · subst hm
      have heq : (fun p : Jet5Ang × (Fin 9 → ℝ) => (buildData m p.1 p.2).ang (j, m)) =
          fun p => (buildData m p.1 p.2).θ j := funext fun _ => by simp [buildData]
      rw [heq]; exact hθ_sm j
    · have heq : (fun p : Jet5Ang × (Fin 9 → ℝ) => (buildData side p.1 p.2).ang (j, m)) =
          fun p => (buildData side p.1 p.2).α_f j := funext fun _ => by simp [buildData, hm]
      rw [heq]; exact hαf_sm j
  have haxisCos_sm (b : Bool) {f : Jet5Ang × (Fin 9 → ℝ) → ℝ} (hf : ContDiffAt ℝ ∞ f p₀) :
      ContDiffAt ℝ ∞ (fun p => axisCos b (f p)) p₀ := by
    cases b
    · exact Real.contDiff_sin.contDiffAt.comp p₀ hf
    · exact Real.contDiff_cos.contDiffAt.comp p₀ hf
  have haxisSin_sm (b : Bool) {f : Jet5Ang × (Fin 9 → ℝ) → ℝ} (hf : ContDiffAt ℝ ∞ f p₀) :
      ContDiffAt ℝ ∞ (fun p => axisSin b (f p)) p₀ := by
    cases b
    · exact (Real.contDiff_cos.contDiffAt.comp p₀ hf).neg
    · exact (Real.contDiff_sin.contDiffAt.comp p₀ hf).neg
  have hc_ne (i : Idx) : axisCos (b₀ i) ((buildData side p₀.1 p₀.2).ang i) ≠ 0 := by
    rcases i with ⟨j, m⟩; cases m
    · rw [(hbase.2.1 j).1]; fin_cases j <;> simp [b₀, axisCos, cos_ψ₀.1, cos_ψ₀.2.1, cos_ψ₀.2.2]
    · rw [(hbase.2.1 j).2]; fin_cases j <;> simp [b₀, axisCos, sin_φ₀.1, sin_φ₀.2.1, sin_φ₀.2.2]
  have hd0_sm (i : Idx) : ContDiffAt ℝ ∞ (fun p : Jet5Ang × (Fin 9 → ℝ) =>
      axisSin (b₀ i) ((buildData side p.1 p.2).ang i) / axisCos (b₀ i) ((buildData side p.1 p.2).ang i)) p₀ :=
    (haxisSin_sm (b₀ i) (hang_sm i)).div (haxisCos_sm (b₀ i) (hang_sm i)) (hc_ne i)
  have hnc_sm (i : Idx) : ContDiffAt ℝ ∞ (fun p : Jet5Ang × (Fin 9 → ℝ) =>
      normalCoeff (buildData side p.1 p.2).X b₀ i) p₀ :=
    contDiffAt_const.mul ((innerSL ℝ (basisVec (!(b₀ i)))).contDiff.contDiffAt.comp p₀
      ((hX_sm (forward i)).sub (hX_sm (back i))))
  have hev_sm (i : Idx) : ContDiffAt ℝ ∞ (fun p : Jet5Ang × (Fin 9 → ℝ) => (buildData side p.1 p.2).ev i) p₀ := by
    have hvel (k : Idx) : ContDiffAt ℝ ∞ (fun p : Jet5Ang × (Fin 9 → ℝ) =>
        Tvec b₀ (buildData side p.1 p.2).d k) p₀ := by
      have hd_eq : (fun p : Jet5Ang × (Fin 9 → ℝ) => (buildData side p.1 p.2).d k 0) =
          fun p => axisSin (b₀ k) ((buildData side p.1 p.2).ang k) / axisCos (b₀ k) ((buildData side p.1 p.2).ang k) := by
        funext p; cases side <;> rcases k with ⟨j, m⟩ <;> cases m <;> simp [buildData, graphJet5OfSupport]
      have hT : (fun p : Jet5Ang × (Fin 9 → ℝ) => Tvec b₀ (buildData side p.1 p.2).d k) =
          fun p => basisVec (b₀ k) +
            (axisSin (b₀ k) ((buildData side p.1 p.2).ang k) / axisCos (b₀ k) ((buildData side p.1 p.2).ang k)) •
              basisVec (!(b₀ k)) := by
        funext p; simp only [Tvec, velocity, ← congrFun hd_eq p]
      rw [hT]; exact contDiffAt_const.add ((hd0_sm k).smul contDiffAt_const)
    exact contDiffAt_const.mul ((hvel i).inner ℝ (hvel (forward i)))
  have hr0_ne (j : Fin 3) : p₀.1 j 0 + p₀.1 j 2 ≠ 0 := by
    fin_cases j <;> simp [p₀, baseJ] <;> linarith
  have hdg_sm (j : Fin 3) (k : Fin 5) :
      ContDiffAt ℝ ∞ (fun p : Jet5Ang × (Fin 9 → ℝ) => (buildData side p.1 p.2).d (j, side) k) p₀ := by
    let hj : Fin 6 → Jet5Ang × (Fin 9 → ℝ) → ℝ := fun m p =>
      if h : m.val < 5 then p.1 j ⟨m.val, h⟩ else 0
    have hhj (m : Fin 6) : ContDiffAt ℝ ∞ (hj m) p₀ := by
      by_cases hm : m.val < 5
      · simpa [hj, hm] using hJ_sm j ⟨m.val, hm⟩
      · simpa [hj, hm] using (contDiffAt_const : ContDiffAt ℝ ∞ (fun _ : Jet5Ang × (Fin 9 → ℝ) => (0 : ℝ)) p₀)
    have hcn : axisCos (b₀ (j, side)) ((buildData side p₀.1 p₀.2).θ j) ≠ 0 := by
      have := hc_ne (j, side); simpa [buildData] using this
    have hr0n : hj 0 p₀ + hj 2 p₀ ≠ 0 := hr0_ne j
    have heq : (fun p : Jet5Ang × (Fin 9 → ℝ) => (buildData side p.1 p.2).d (j, side) k) =
        fun p => graphJet5OfSupport (b₀ (j, side)) ((buildData side p.1 p.2).θ j) (fun m => hj m p) k := by
      funext p; dsimp only [buildData]; simp; rfl
    rw [heq]
    exact contDiffAt_graphJet5OfSupport (b₀ (j, side)) (hθ_sm j) hhj hcn hr0n k
  have hdv_g_sm (j : Fin 3) : ContDiffAt ℝ ∞ (fun p : Jet5Ang × (Fin 9 → ℝ) => (buildData side p.1 p.2).dv (j, side)) p₀ :=
    (hnc_sm (j, side)).mul (hdg_sm j 1)
  have hdv_f_sm (j : Fin 3) : ContDiffAt ℝ ∞ (fun p : Jet5Ang × (Fin 9 → ℝ) => (buildData side p.1 p.2).d (j, !side) 1) p₀ := by
    have hev_eq (p : Jet5Ang × (Fin 9 → ℝ)) :
        (buildData side p.1 p.2).ev = eEdge b₀ (fun i _ => axisSin (b₀ i) ((buildData side p.1 p.2).ang i) /
          axisCos (b₀ i) ((buildData side p.1 p.2).ang i)) := by
      funext i; dsimp only [buildData, eEdge, Tvec]
      congr 2
      · cases side <;> rcases i with ⟨k, m⟩ <;> cases m <;> simp [graphJet5OfSupport]
      · cases side <;> rcases forward i with ⟨k, m⟩ <;> cases m <;> simp [graphJet5OfSupport]
    have hd1_eq : (fun p : Jet5Ang × (Fin 9 → ℝ) => (buildData side p.1 p.2).d (j, !side) 1) =
        fun p => dvFree side (fun k => (buildData side p.1 p.2).dv (k, side)) (buildData side p.1 p.2).ev j /
          normalCoeff (buildData side p.1 p.2).X b₀ (j, !side) := by
      funext p
      have hne : (!side) ≠ side := Bool.not_ne_self side
      have h1 : (buildData side p.1 p.2).d (j, !side) 1 =
          dvFree side (fun k => normalCoeff (buildData side p.1 p.2).X b₀ (k, side) * (buildData side p.1 p.2).d (k, side) 1)
            (eEdge b₀ (fun i _ => axisSin (b₀ i) ((buildData side p.1 p.2).ang i) / axisCos (b₀ i) ((buildData side p.1 p.2).ang i))) j /
          normalCoeff (buildData side p.1 p.2).X b₀ (j, !side) := by
        cases side <;> rfl
      rw [h1, ← hev_eq p]; rfl
    rw [hd1_eq]
    have hdvFree_sm : ContDiffAt ℝ ∞ (fun p : Jet5Ang × (Fin 9 → ℝ) =>
        dvFree side (fun k => (buildData side p.1 p.2).dv (k, side)) (buildData side p.1 p.2).ev j) p₀ := by
      cases side
      · have hnf_sm (k : Fin 3) : ContDiffAt ℝ ∞ (fun p : Jet5Ang × (Fin 9 → ℝ) =>
            -(buildData false p.1 p.2).ev (k, true) * (buildData false p.1 p.2).ev (k + 1, false) /
              (buildData false p.1 p.2).dv (k + 1, false)) p₀ :=
          ((hev_sm (k, true)).neg.mul (hev_sm (k + 1, false))).div (hdv_g_sm (k + 1)) (hbase.2.2.2.1 (k + 1, false)).2.2
        have hnf_ne (k : Fin 3) : -(buildData false p₀.1 p₀.2).ev (k, true) *
            (buildData false p₀.1 p₀.2).ev (k + 1, false) / (buildData false p₀.1 p₀.2).dv (k + 1, false) ≠ 0 :=
          div_ne_zero (mul_ne_zero (neg_ne_zero.mpr (hbase.2.2.2.1 (k, true)).1) (hbase.2.2.2.1 (k + 1, false)).1)
            (hbase.2.2.2.1 (k + 1, false)).2.2
        exact ((((hnf_sm j).mul (hnf_sm (j - 1))).div (hnf_sm (j + 1)) (hnf_ne (j + 1))).add
          (((hev_sm (j, false)).pow 2).div (hdv_g_sm j) (hbase.2.2.2.1 (j, false)).2.2)).add
          (((hev_sm (j, true)).pow 2).div (hdv_g_sm (j + 1)) (hbase.2.2.2.1 (j + 1, false)).2.2)
      · have hmf_sm (k : Fin 3) : ContDiffAt ℝ ∞ (fun p : Jet5Ang × (Fin 9 → ℝ) =>
            -(buildData true p.1 p.2).ev (k, false) * (buildData true p.1 p.2).ev (k, true) /
              (buildData true p.1 p.2).dv (k, true)) p₀ :=
          ((hev_sm (k, false)).neg.mul (hev_sm (k, true))).div (hdv_g_sm k) (hbase.2.2.2.1 (k, true)).2.2
        have hmf_ne (k : Fin 3) : -(buildData true p₀.1 p₀.2).ev (k, false) *
            (buildData true p₀.1 p₀.2).ev (k, true) / (buildData true p₀.1 p₀.2).dv (k, true) ≠ 0 :=
          hbase.2.2.2.2.1 k
        exact ((((hmf_sm j).mul (hmf_sm (j - 1))).div (hmf_sm (j + 1)) (hmf_ne (j + 1))).add
          (((hev_sm (j, false)).pow 2).div (hdv_g_sm j) (hbase.2.2.2.1 (j, true)).2.2)).add
          (((hev_sm (j - 1, true)).pow 2).div (hdv_g_sm (j - 1)) (hbase.2.2.2.1 (j - 1, true)).2.2)
    exact hdvFree_sm.div (hnc_sm (j, !side)) (hbase.2.2.2.1 (j, !side)).2.1
  have hd_sm (i : Idx) (k : Fin 5) :
      ContDiffAt ℝ ∞ (fun p : Jet5Ang × (Fin 9 → ℝ) => (buildData side p.1 p.2).d i k) p₀ := by
    rcases i with ⟨j, m⟩
    by_cases hm : m = side
    · subst hm; exact hdg_sm j k
    · have hm' : m = !side := by cases side <;> cases m <;> simp_all
      subst hm'
      fin_cases k
      · change ContDiffAt ℝ ∞ (fun p : Jet5Ang × (Fin 9 → ℝ) => (buildData side p.1 p.2).d (j, !side) 0) p₀
        have : (fun p : Jet5Ang × (Fin 9 → ℝ) => (buildData side p.1 p.2).d (j, !side) 0) =
            fun p => axisSin (b₀ (j, !side)) ((buildData side p.1 p.2).ang (j, !side)) /
              axisCos (b₀ (j, !side)) ((buildData side p.1 p.2).ang (j, !side)) := by
          funext p; cases side <;> simp [buildData]
        rw [this]; exact hd0_sm (j, !side)
      · exact hdv_f_sm j
      · change ContDiffAt ℝ ∞ (fun p : Jet5Ang × (Fin 9 → ℝ) => (buildData side p.1 p.2).d (j, !side) 2) p₀
        have : (fun p : Jet5Ang × (Fin 9 → ℝ) => (buildData side p.1 p.2).d (j, !side) 2) =
            fun p => p.2 ⟨j.val + 3, by omega⟩ := by
          funext p; cases side <;> simp [buildData]
        rw [this]; exact hu_sm ⟨j.val + 3, by omega⟩
      · change ContDiffAt ℝ ∞ (fun p : Jet5Ang × (Fin 9 → ℝ) => (buildData side p.1 p.2).d (j, !side) 3) p₀
        have : (fun p : Jet5Ang × (Fin 9 → ℝ) => (buildData side p.1 p.2).d (j, !side) 3) =
            fun p => p.2 ⟨j.val + 6, by omega⟩ := by
          funext p; cases side <;> simp [buildData]
        rw [this]; exact hu_sm ⟨j.val + 6, by omega⟩
      · change ContDiffAt ℝ ∞ (fun p : Jet5Ang × (Fin 9 → ℝ) => (buildData side p.1 p.2).d (j, !side) 4) p₀
        have : (fun p : Jet5Ang × (Fin 9 → ℝ) => (buildData side p.1 p.2).d (j, !side) 4) = fun _ => 0 := by
          funext p; cases side <;> simp [buildData]
        rw [this]; exact contDiffAt_const
  have hdv_sm (i : Idx) : ContDiffAt ℝ ∞ (fun p : Jet5Ang × (Fin 9 → ℝ) => (buildData side p.1 p.2).dv i) p₀ :=
    (hnc_sm i).mul (hd_sm i 1)
  exact ⟨hαf_sm, hwf_sm, hqg_sm, hclen_sm, hX_sm, hd_sm, hdv_sm, hev_sm, hnc_sm⟩

/-- All components of `buildData` and `F_map` are `C^∞` at the equilateral base point! -/
theorem contDiffAt_F_map (side : Bool) {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1 / 4)
    (j3 j4 d3 d4 : Fin 3 → ℝ) :
    let p₀ : Jet5Ang × (Fin 9 → ℝ) := (baseJ η j3 j4, baseU side d3 d4)
    ContDiffAt ℝ ∞ (F_map side) p₀ ∧
    (∀ j : Fin 3, ContDiffAt ℝ ∞ (fun p : Jet5Ang × (Fin 9 → ℝ) => (buildData side p.1 p.2).α_f j) p₀) ∧
    (∀ j : Fin 3, ContDiffAt ℝ ∞ (fun p : Jet5Ang × (Fin 9 → ℝ) => (buildData side p.1 p.2).w_f j) p₀) ∧
    (∀ j : Fin 3, ContDiffAt ℝ ∞ (fun p : Jet5Ang × (Fin 9 → ℝ) => (buildData side p.1 p.2).q_g j) p₀) ∧
    (∀ j : Fin 3, ContDiffAt ℝ ∞ (fun p : Jet5Ang × (Fin 9 → ℝ) => (buildData side p.1 p.2).c_len j) p₀) ∧
    (∀ i : Idx, ∀ k : Fin 5, ContDiffAt ℝ ∞ (fun p : Jet5Ang × (Fin 9 → ℝ) => (buildData side p.1 p.2).d i k) p₀) ∧
    (∀ i : Idx, ContDiffAt ℝ ∞ (fun p : Jet5Ang × (Fin 9 → ℝ) => (buildData side p.1 p.2).dv i) p₀) ∧
    (∀ i : Idx, ContDiffAt ℝ ∞ (fun p : Jet5Ang × (Fin 9 → ℝ) => (buildData side p.1 p.2).ev i) p₀) ∧
    (∀ i : Idx, ContDiffAt ℝ ∞ (fun p : Jet5Ang × (Fin 9 → ℝ) => normalCoeff (buildData side p.1 p.2).X b₀ i) p₀) := by
  intro p₀
  have hbase := buildData_at_base side hη0 hη1 j3 j4 d3 d4
  obtain ⟨hαf_sm, hwf_sm, hqg_sm, hclen_sm, hX_sm, hd_sm, hdv_sm, hev_sm, hnc_sm⟩ :=
    contDiffAt_buildData side hη0 hη1 j3 j4 d3 d4
  have hMoff_sm (j : Fin 3) : ContDiffAt ℝ ∞ (fun p : Jet5Ang × (Fin 9 → ℝ) =>
      Moff (buildData side p.1 p.2).dv (buildData side p.1 p.2).ev j) p₀ :=
    ((hev_sm (j, false)).neg.mul (hev_sm (j, true))).div (hdv_sm (j, true)) (hbase.2.2.2.1 (j, true)).2.2
  have hschur2_sm : ContDiffAt ℝ ∞ (fun p : Jet5Ang × (Fin 9 → ℝ) =>
      schurDiag (buildData side p.1 p.2).dv (buildData side p.1 p.2).ev 2) p₀ :=
    ((hdv_sm (2, false)).sub (((hev_sm (2, false)).pow 2).div (hdv_sm (2, true)) (hbase.2.2.2.1 (2, true)).2.2)).sub
      (((hev_sm (1, true)).pow 2).div (hdv_sm (1, true)) (hbase.2.2.2.1 (1, true)).2.2)
  have hx1_sm (v : P) (i : Idx) : ContDiffAt ℝ ∞ (fun p : Jet5Ang × (Fin 9 → ℝ) =>
      linFormVec (buildData side p.1 p.2).dv (buildData side p.1 p.2).ev v i) p₀ := by
    have hLpos (j : Fin 3) :
        ContDiffAt ℝ ∞ (fun p : Jet5Ang × (Fin 9 → ℝ) => (linFormPos (buildData side p.1 p.2).dv (buildData side p.1 p.2).ev j).1) p₀ ∧
        ContDiffAt ℝ ∞ (fun p : Jet5Ang × (Fin 9 → ℝ) => (linFormPos (buildData side p.1 p.2).dv (buildData side p.1 p.2).ev j).2) p₀ := by
      fin_cases j
      · exact ⟨contDiffAt_const, contDiffAt_const⟩
      · exact ⟨contDiffAt_const, contDiffAt_const⟩
      · refine ⟨(hMoff_sm 0).neg.div (hMoff_sm 1) (hbase.2.2.2.2.1 1),
                (hMoff_sm 0).neg.div (hMoff_sm 2) (hbase.2.2.2.2.1 2)⟩
    have hL (k : Idx) :
        ContDiffAt ℝ ∞ (fun p : Jet5Ang × (Fin 9 → ℝ) => (linForm (buildData side p.1 p.2).dv (buildData side p.1 p.2).ev k).1) p₀ ∧
        ContDiffAt ℝ ∞ (fun p : Jet5Ang × (Fin 9 → ℝ) => (linForm (buildData side p.1 p.2).dv (buildData side p.1 p.2).ev k).2) p₀ := by
      rcases k with ⟨j, m⟩; cases m
      · exact hLpos j
      · exact ⟨(((hev_sm (j, false)).mul (hLpos j).1).add ((hev_sm (j, true)).mul (hLpos (j + 1)).1)).neg.div
                  (hdv_sm (j, true)) (hbase.2.2.2.1 (j, true)).2.2,
               (((hev_sm (j, false)).mul (hLpos j).2).add ((hev_sm (j, true)).mul (hLpos (j + 1)).2)).neg.div
                  (hdv_sm (j, true)) (hbase.2.2.2.1 (j, true)).2.2⟩
    exact ((hL i).1.mul contDiffAt_const).add ((hL i).2.mul contDiffAt_const)
  have hTvec_sm (i : Idx) : ContDiffAt ℝ ∞ (fun p : Jet5Ang × (Fin 9 → ℝ) =>
      Tvec b₀ (buildData side p.1 p.2).d i) p₀ := by
    have hT : (fun p : Jet5Ang × (Fin 9 → ℝ) => Tvec b₀ (buildData side p.1 p.2).d i) =
        fun p => basisVec (b₀ i) + (buildData side p.1 p.2).d i 0 • basisVec (!(b₀ i)) := by
      funext p; simp [Tvec, velocity]
    rw [hT]; exact contDiffAt_const.add ((hd_sm i 0).smul contDiffAt_const)
  have hγ1_sm (v : P) (i : Idx) : ContDiffAt ℝ ∞ (fun p : Jet5Ang × (Fin 9 → ℝ) =>
      γ1 b₀ (buildData side p.1 p.2).d (linFormVec (buildData side p.1 p.2).dv (buildData side p.1 p.2).ev v) i) p₀ :=
    (hx1_sm v i).smul (hTvec_sm i)
  have hrhs2_sm (v : P) (i : Idx) : ContDiffAt ℝ ∞ (fun p : Jet5Ang × (Fin 9 → ℝ) =>
      rhs2 (buildData side p.1 p.2).X b₀ (buildData side p.1 p.2).d
        (linFormVec (buildData side p.1 p.2).dv (buildData side p.1 p.2).ev v) i) p₀ :=
    ((((hnc_sm i).mul (hd_sm i 2)).mul ((hx1_sm v i).pow 2)).add
      (((contDiffAt_const.mul ((hd_sm i 1).mul (hx1_sm v i))).mul
        ((innerSL ℝ (basisVec (!(b₀ i)))).contDiff.contDiffAt.comp p₀
          ((hγ1_sm v (forward i)).sub (hγ1_sm v (back i))))))).add
      (contDiffAt_const.mul ((hTvec_sm i).inner ℝ
        ((((hd_sm (forward i) 1).mul ((hx1_sm v (forward i)).pow 2)).smul contDiffAt_const).sub
         (((hd_sm (back i) 1).mul ((hx1_sm v (back i)).pow 2)).smul contDiffAt_const))))
  have hx2_sm (v : P) (i : Idx) : ContDiffAt ℝ ∞ (fun p : Jet5Ang × (Fin 9 → ℝ) =>
      solveBlock4 (buildData side p.1 p.2).dv (buildData side p.1 p.2).ev
        (-rhs2 (buildData side p.1 p.2).X b₀ (buildData side p.1 p.2).d
          (linFormVec (buildData side p.1 p.2).dv (buildData side p.1 p.2).ev v)) i) p₀ := by
    have hnr (k : Idx) := (hrhs2_sm v k).neg
    have ha2f : ContDiffAt ℝ ∞ (fun p : Jet5Ang × (Fin 9 → ℝ) =>
        ((-rhs2 (buildData side p.1 p.2).X b₀ (buildData side p.1 p.2).d
            (linFormVec (buildData side p.1 p.2).dv (buildData side p.1 p.2).ev v)) (2, false) -
          (buildData side p.1 p.2).ev (2, false) *
            ((-rhs2 (buildData side p.1 p.2).X b₀ (buildData side p.1 p.2).d
              (linFormVec (buildData side p.1 p.2).dv (buildData side p.1 p.2).ev v)) (2, true) /
              (buildData side p.1 p.2).dv (2, true)) -
          (buildData side p.1 p.2).ev (1, true) *
            ((-rhs2 (buildData side p.1 p.2).X b₀ (buildData side p.1 p.2).d
              (linFormVec (buildData side p.1 p.2).dv (buildData side p.1 p.2).ev v)) (1, true) /
              (buildData side p.1 p.2).dv (1, true))) /
        schurDiag (buildData side p.1 p.2).dv (buildData side p.1 p.2).ev 2) p₀ :=
      (((hnr (2, false)).sub ((hev_sm (2, false)).mul ((hnr (2, true)).div (hdv_sm (2, true)) (hbase.2.2.2.1 (2, true)).2.2))).sub
        ((hev_sm (1, true)).mul ((hnr (1, true)).div (hdv_sm (1, true)) (hbase.2.2.2.1 (1, true)).2.2))).div
        hschur2_sm hbase.2.2.2.2.2.1
    rcases i with ⟨j, m⟩
    fin_cases j <;> cases m
    · exact contDiffAt_const
    · exact (hnr (0, true)).div (hdv_sm (0, true)) (hbase.2.2.2.1 (0, true)).2.2
    · exact contDiffAt_const
    · exact ((hnr (1, true)).sub ((hev_sm (1, true)).mul ha2f)).div (hdv_sm (1, true)) (hbase.2.2.2.1 (1, true)).2.2
    · exact ha2f
    · exact ((hnr (2, true)).sub ((hev_sm (2, false)).mul ha2f)).div (hdv_sm (2, true)) (hbase.2.2.2.1 (2, true)).2.2
  have hF_sm : ContDiffAt ℝ ∞ (F_map side) p₀ := by
    rw [contDiffAt_pi]; intro i
    by_cases hi : i.val < 4
    · simp only [F_map, hi, ↓reduceDIte]
      let v := rayVal i.val
      exact (ContDiffAt.sum fun k _ => ((hnc_sm k).mul (hd_sm k 2)).mul ((hx1_sm v k).pow 3)).add
        (contDiffAt_const.mul (ContDiffAt.sum fun k _ =>
          (contDiffAt_const.mul ((hd_sm k 1).mul ((hx1_sm v k).pow 2))).mul
            ((innerSL ℝ (basisVec (!(b₀ k)))).contDiff.contDiffAt.comp p₀
              ((hγ1_sm v (forward k)).sub (hγ1_sm v (back k))))))
    · simp only [F_map, hi, ↓reduceDIte]
      let v := rayVal (i.val - 4)
      have hγ2_sm (k : Idx) : ContDiffAt ℝ ∞ (fun p : Jet5Ang × (Fin 9 → ℝ) =>
          γ2 b₀ (buildData side p.1 p.2).d
            (linFormVec (buildData side p.1 p.2).dv (buildData side p.1 p.2).ev v)
            (solveBlock4 (buildData side p.1 p.2).dv (buildData side p.1 p.2).ev
              (-rhs2 (buildData side p.1 p.2).X b₀ (buildData side p.1 p.2).d
                (linFormVec (buildData side p.1 p.2).dv (buildData side p.1 p.2).ev v))) k) p₀ :=
        ((hx2_sm v k).smul (hTvec_sm k)).add (((hd_sm k 1).mul ((hx1_sm v k).pow 2)).smul contDiffAt_const)
      have hγ3_sm (k : Idx) : ContDiffAt ℝ ∞ (fun p : Jet5Ang × (Fin 9 → ℝ) =>
          γ3 b₀ (buildData side p.1 p.2).d
            (linFormVec (buildData side p.1 p.2).dv (buildData side p.1 p.2).ev v)
            (solveBlock4 (buildData side p.1 p.2).dv (buildData side p.1 p.2).ev
              (-rhs2 (buildData side p.1 p.2).X b₀ (buildData side p.1 p.2).d
                (linFormVec (buildData side p.1 p.2).dv (buildData side p.1 p.2).ev v))) 0 k) p₀ := by
        dsimp only [γ3, Pi.zero_apply]
        exact ((contDiffAt_const (c := (0 : ℝ))).smul (hTvec_sm k)).add
          (((((contDiffAt_const.mul (hd_sm k 1)).mul (hx1_sm v k)).mul (hx2_sm v k)).add
            ((hd_sm k 2).mul ((hx1_sm v k).pow 3))).smul contDiffAt_const)
      have hγ4_sm (k : Idx) : ContDiffAt ℝ ∞ (fun p : Jet5Ang × (Fin 9 → ℝ) =>
          γ4Red b₀ (buildData side p.1 p.2).d
            (linFormVec (buildData side p.1 p.2).dv (buildData side p.1 p.2).ev v)
            (solveBlock4 (buildData side p.1 p.2).dv (buildData side p.1 p.2).ev
              (-rhs2 (buildData side p.1 p.2).X b₀ (buildData side p.1 p.2).d
                (linFormVec (buildData side p.1 p.2).dv (buildData side p.1 p.2).ev v))) 0 k) p₀ := by
        dsimp only [γ4Red, Pi.zero_apply]
        exact ((((hd_sm k 1).mul (((contDiffAt_const.mul (hx1_sm v k)).mul (contDiffAt_const (c := (0 : ℝ)))).add
            (contDiffAt_const.mul ((hx2_sm v k).pow 2)))).add
          (((contDiffAt_const.mul (hd_sm k 2)).mul ((hx1_sm v k).pow 2)).mul (hx2_sm v k))).add
          ((hd_sm k 3).mul ((hx1_sm v k).pow 4))).smul contDiffAt_const
      exact ((ContDiffAt.sum fun k _ => contDiffAt_const.mul ((hγ4_sm k).inner ℝ ((hX_sm (forward k)).sub (hX_sm (back k))))).add
        (contDiffAt_const.mul (ContDiffAt.sum fun k _ =>
          contDiffAt_const.mul ((hγ3_sm k).inner ℝ ((hγ1_sm v (forward k)).sub (hγ1_sm v (back k))))))).add
        (contDiffAt_const.mul (ContDiffAt.sum fun j _ =>
          (hγ2_sm (j, true)).inner ℝ ((hγ2_sm (j + 1, false)).sub (hγ2_sm (j, false)))))
  exact ⟨hF_sm, hαf_sm, hwf_sm, hqg_sm, hclen_sm, hd_sm, hdv_sm, hev_sm, hnc_sm⟩

end

end MinkowskiBilliard.V4
