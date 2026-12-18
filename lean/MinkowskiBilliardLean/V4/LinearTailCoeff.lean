module

public import MinkowskiBilliardLean.V4.LinearTailSupport
public import MinkowskiBilliardLean.QuarticJet
public import MinkowskiBilliardLean.DualNormal

/-! Part 3 of Theorem 2(iii) (`V4.LinearPeriodTails`):
Unified exact 2×2 planar solver for BOTH the quadratic acceleration field `DVec` and the
quartic/cubic correction field `GVec` across all 4 block types (`up`, `down`, `sameAB`, `sameBA`)
and both `n₀ = 3` and `n₀ = 4`, plus `Caps.Dual` for the resulting quartic covector patches! -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff RealInnerProductSpace
namespace MinkowskiBilliard.V4.LinearTail

open Exchange

namespace Spec

variable (S : Spec)

/-! ### Section 1: Action Weights `AStar` and `aCoeff` -/

def AStar : ℝ := 5 * (S.nu : ℝ) * S.kVal

lemma AStar_pos : 0 < S.AStar := by
  unfold AStar; have := S.nu_pos; have := S.kVal_pos; positivity

/-- Block-level quadratic/quartic weight `a_l(b) = A_* / M_l(b)` for coordinate `l` in block `b`. -/
def aCoeff (b : S.Block) (l : Fin S.m) : ℝ :=
  S.AStar / (S.ivLen (S.ivBlock b l) : ℝ)

lemma aCoeff_pos (b : S.Block) (l : Fin S.m) : 0 < S.aCoeff b l := by
  unfold aCoeff
  have h1 := S.AStar_pos
  have h2 : (0 : ℝ) < (S.ivLen (S.ivBlock b l) : ℝ) := by exact_mod_cast S.ivLen_pos (S.ivBlock b l)
  positivity

/-- Uniform lower bound `2 a_l(b) > 5 k` (since `M_l(b) ≤ 2ν - 1 < 2ν` and `A_* = 5ν k`). -/
lemma two_aCoeff_gt_five_k (b : S.Block) (l : Fin S.m) :
    5 * S.kVal < 2 * S.aCoeff b l := by
  unfold aCoeff AStar
  have hlen_pos : (0 : ℝ) < (S.ivLen (S.ivBlock b l) : ℝ) := by
    exact_mod_cast S.ivLen_pos (S.ivBlock b l)
  have hlen_lt : (S.ivLen (S.ivBlock b l) : ℝ) < 2 * (S.nu : ℝ) := by
    have h1 := S.ivLen_lt_two_nu (S.ivBlock b l)
    have h2 := S.nu_pos
    exact_mod_cast (by omega : S.ivLen (S.ivBlock b l) < 2 * S.nu)
  rw [mul_div_assoc', lt_div_iff₀ hlen_pos]
  nlinarith [S.kVal_pos]

/-- Quartic/cubic scalar weight `H_b(u)` for block `b` in local block coordinates `u : Fin m → ℝ`. -/
def HWeight (b : S.Block) (u : Fin S.m → ℝ) : ℝ :=
  (1 / 3) * ∑ l : Fin S.m,
    if S.active b l then S.aCoeff b l * (u l) ^ 4
    else -(S.aCoeff b l * (4 * (u l) ^ 3 + (u l) ^ 4))

def HCubic (b : S.Block) (u : Fin S.m → ℝ) : ℝ :=
  (1 / 3) * ∑ l : Fin S.m,
    if S.active b l then 0 else -(4 * S.aCoeff b l * (u l) ^ 3)

def HQuartic (b : S.Block) (u : Fin S.m → ℝ) : ℝ :=
  (1 / 3) * ∑ l : Fin S.m,
    if S.active b l then S.aCoeff b l * (u l) ^ 4 else -(S.aCoeff b l * (u l) ^ 4)

lemma HWeight_scale (b : S.Block) (s : ℝ) (u : Fin S.m → ℝ) :
    S.HWeight b (s • u) = s ^ 3 * S.HCubic b u + s ^ 4 * S.HQuartic b u := by
  unfold HWeight HCubic HQuartic
  rw [show s ^ 3 * ((1 / 3) * ∑ l : Fin S.m, if S.active b l then 0 else -(4 * S.aCoeff b l * u l ^ 3)) +
      s ^ 4 * ((1 / 3) * ∑ l : Fin S.m, if S.active b l then S.aCoeff b l * u l ^ 4 else -(S.aCoeff b l * u l ^ 4)) =
      (1 / 3) * (∑ l : Fin S.m, (s ^ 3 * (if S.active b l then 0 else -(4 * S.aCoeff b l * u l ^ 3)) +
        s ^ 4 * (if S.active b l then S.aCoeff b l * u l ^ 4 else -(S.aCoeff b l * u l ^ 4)))) by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]; ring]
  congr 1
  apply Finset.sum_congr rfl; intro l _
  simp only [Pi.smul_apply, smul_eq_mul]
  split_ifs <;> ring

lemma HWeight_smooth (b : S.Block) : ContDiff ℝ ∞ (S.HWeight b) := by
  have hp (l : Fin S.m) : ContDiff ℝ ∞ (fun u : Fin S.m → ℝ => u l) :=
    contDiff_apply ℝ (fun _ : Fin S.m => ℝ) l
  unfold HWeight
  refine contDiff_const.mul (ContDiff.sum fun l _ => ?_)
  split_ifs
  · exact contDiff_const.mul ((hp l).pow 4)
  · exact (contDiff_const.mul ((contDiff_const.mul ((hp l).pow 3)).add
      ((hp l).pow 4))).neg

/-! ### Section 2: Base-Plane 2×2 Cramer Solver -/

lemma planeVec_decomp_uBase (j : ℕ) (x y : ℝ) :
    S.planeVec x y =
      ⟪S.planeVec x y, S.uBase j⟫ • S.uBase j + ⟪S.planeVec x y, S.JuBase j⟫ • S.JuBase j := by
  unfold uBase JuBase
  rw [S.planeVec_inner, S.planeVec_inner]
  unfold planeVec
  rw [smul_add, smul_add, smul_smul, smul_smul, smul_smul, smul_smul,
    add_add_add_comm, ← add_smul, ← add_smul]
  congr 1
  · congr 1; linear_combination -x * Real.cos_sq_add_sin_sq (2 * (j : ℝ) * S.β)
  · congr 1; linear_combination -y * Real.cos_sq_add_sin_sq (2 * (j : ℝ) * S.β)

/-- First replacement edge velocity `vel θ t ⟨b, 1⟩` (always in `span(e0, e1)`). -/
def vFirst (θ t : ℝ) (b : S.Block) : S.E :=
  S.vel θ t ⟨b, ⟨1, by have := S.countEdge_ge4 b; omega⟩⟩

/-- Last replacement edge velocity `vel θ t ⟨b, repCount b⟩` (always in `span(e0, e1)`). -/
def vLastRep (θ t : ℝ) (b : S.Block) : S.E :=
  S.vel θ t ⟨b, ⟨S.repCount b, by have := S.baseSides_ge3 b; unfold countEdge; omega⟩⟩

/-- Entry turn normal `n₁ = v₀ - v₁` (in `span(e0, e1)`). -/
def n1Vec (θ t : ℝ) (b : S.Block) : S.E :=
  S.uBase (S.baseStart b) - S.vFirst θ t b

/-- Exit turn normal `n₂ = v_r - v_{r+1}` (in `span(e0, e1)`). -/
def n2Vec (θ t : ℝ) (b : S.Block) : S.E :=
  S.vLastRep θ t b - S.uBase (S.baseStart b + 2)

/-- Telescoping replacement difference `v₁ - v_r` (in `span(e0, e1)`). -/
def wDiff (θ t : ℝ) (b : S.Block) : S.E :=
  S.vFirst θ t b - S.vLastRep θ t b

/-- Positive scale `-⟪wDiff, JuBase (s + 1)⟫` (`= 2 sin θ` on `up/sameAB/sameBA`, `sin(2θ) + sin θ` on `down`). -/
def sTheta (θ t : ℝ) (b : S.Block) : ℝ :=
  -⟪S.wDiff θ t b, S.JuBase (S.baseStart b + 1)⟫

lemma vFirst_in_plane (θ t : ℝ) (b : S.Block) :
    ∃ x y : ℝ, S.vFirst θ t b = S.planeVec x y := by
  have hrc := S.repCount_ge2 b
  have hv : S.vFirst θ t b = S.lift3 (S.baseStart b + 1) (S.blockAux b) (S.repLocalDir b θ t ⟨0, by omega⟩) := by
    unfold vFirst vel; dsimp only
    simp only [one_ne_zero, show 1 ≤ S.repCount b by omega, ↓reduceDIte, Nat.sub_self]
  rw [hv]
  have hw2 : S.repLocalDir b θ t ⟨0, by omega⟩ 2 = 0 := by
    cases hk : S.blockKind b with
    | up i hi => rw [S.repLocalDir_up hk]; rfl
    | down i hi => rw [S.repLocalDir_down hk]; rfl
    | sameAB => rw [S.repLocalDir_sameAB hk]; rfl
    | sameBA => rw [S.repLocalDir_sameBA hk]; rfl
  unfold lift3; rw [hw2, zero_smul, add_zero]
  unfold uBase JuBase planeVec
  rw [smul_add, smul_add, smul_smul, smul_smul, smul_smul, smul_smul, add_add_add_comm, ← add_smul, ← add_smul]
  exact ⟨_, _, rfl⟩

lemma vLastRep_in_plane (θ t : ℝ) (b : S.Block) :
    ∃ x y : ℝ, S.vLastRep θ t b = S.planeVec x y := by
  have hrc := S.repCount_ge2 b
  have hv : S.vLastRep θ t b = S.lift3 (S.baseStart b + 1) (S.blockAux b) (S.repLocalDir b θ t ⟨S.repCount b - 1, by omega⟩) := by
    unfold vLastRep vel; dsimp only
    simp only [show S.repCount b ≠ 0 by omega, le_rfl, ↓reduceDIte]
  rw [hv]
  have hw2 : S.repLocalDir b θ t ⟨S.repCount b - 1, by omega⟩ 2 = 0 := by
    cases hk : S.blockKind b with
    | up i hi =>
      rw [S.repLocalDir_up hk]
      have hrc4 : S.repCount b = 4 := by unfold repCount; rw [hk]
      have : S.repCount b - 1 = 3 := by omega
      simp [this, exDir]
    | down i hi =>
      rw [S.repLocalDir_down hk]
      have hrc5 : S.repCount b = 5 := by unfold repCount; rw [hk]
      have : S.repCount b - 1 = 4 := by omega
      simp [this, dsDir, exDir]
    | sameAB => rw [S.repLocalDir_sameAB hk]; rfl
    | sameBA => rw [S.repLocalDir_sameBA hk]; rfl
  unfold lift3; rw [hw2, zero_smul, add_zero]
  unfold uBase JuBase planeVec
  rw [smul_add, smul_add, smul_smul, smul_smul, smul_smul, smul_smul, add_add_add_comm, ← add_smul, ← add_smul]
  exact ⟨_, _, rfl⟩

lemma planeVec_sub (x₁ y₁ x₂ y₂ : ℝ) :
    S.planeVec x₁ y₁ - S.planeVec x₂ y₂ = S.planeVec (x₁ - x₂) (y₁ - y₂) := by
  unfold planeVec; rw [add_sub_add_comm, ← sub_smul, ← sub_smul]

lemma planeVec_smul (c x y : ℝ) :
    c • S.planeVec x y = S.planeVec (c * x) (c * y) := by
  unfold planeVec; rw [smul_add, smul_smul, smul_smul]

lemma n1Vec_in_plane (θ t : ℝ) (b : S.Block) : ∃ x y : ℝ, S.n1Vec θ t b = S.planeVec x y := by
  obtain ⟨x, y, h⟩ := S.vFirst_in_plane θ t b
  exact ⟨_, _, by unfold n1Vec uBase; rw [h, S.planeVec_sub]⟩

lemma n2Vec_in_plane (θ t : ℝ) (b : S.Block) : ∃ x y : ℝ, S.n2Vec θ t b = S.planeVec x y := by
  obtain ⟨x, y, h⟩ := S.vLastRep_in_plane θ t b
  exact ⟨_, _, by unfold n2Vec uBase; rw [h, S.planeVec_sub]⟩

lemma wDiff_in_plane (θ t : ℝ) (b : S.Block) : ∃ x y : ℝ, S.wDiff θ t b = S.planeVec x y := by
  obtain ⟨x1, y1, h1⟩ := S.vFirst_in_plane θ t b
  obtain ⟨x2, y2, h2⟩ := S.vLastRep_in_plane θ t b
  exact ⟨_, _, by unfold wDiff; rw [h1, h2, S.planeVec_sub]⟩

/-- 2×2 determinant of `(n1Vec, n2Vec)` in basis `(uBase (s + 1), JuBase (s + 1))`. -/
def det2 (θ t : ℝ) (b : S.Block) : ℝ :=
  ⟪S.n1Vec θ t b, S.uBase (S.baseStart b + 1)⟫ * ⟪S.n2Vec θ t b, S.JuBase (S.baseStart b + 1)⟫ -
  ⟪S.n1Vec θ t b, S.JuBase (S.baseStart b + 1)⟫ * ⟪S.n2Vec θ t b, S.uBase (S.baseStart b + 1)⟫

def c1Of (θ t : ℝ) (b : S.Block) (v : S.E) : ℝ :=
  (⟪v, S.uBase (S.baseStart b + 1)⟫ * ⟪S.n2Vec θ t b, S.JuBase (S.baseStart b + 1)⟫ -
   ⟪v, S.JuBase (S.baseStart b + 1)⟫ * ⟪S.n2Vec θ t b, S.uBase (S.baseStart b + 1)⟫) / S.det2 θ t b

def c2Of (θ t : ℝ) (b : S.Block) (v : S.E) : ℝ :=
  (⟪S.n1Vec θ t b, S.uBase (S.baseStart b + 1)⟫ * ⟪v, S.JuBase (S.baseStart b + 1)⟫ -
   ⟪S.n1Vec θ t b, S.JuBase (S.baseStart b + 1)⟫ * ⟪v, S.uBase (S.baseStart b + 1)⟫) / S.det2 θ t b

lemma cramer_solve {θ t : ℝ} {b : S.Block} (hd : S.det2 θ t b ≠ 0)
    {v : S.E} (hv : ∃ x y : ℝ, v = S.planeVec x y) :
    S.c1Of θ t b v • S.n1Vec θ t b + S.c2Of θ t b v • S.n2Vec θ t b = v := by
  obtain ⟨x1, y1, h1⟩ := S.n1Vec_in_plane θ t b
  obtain ⟨x2, y2, h2⟩ := S.n2Vec_in_plane θ t b
  obtain ⟨xv, yv, hvv⟩ := hv
  have hd1 := S.planeVec_decomp_uBase (S.baseStart b + 1) x1 y1
  have hd2 := S.planeVec_decomp_uBase (S.baseStart b + 1) x2 y2
  have hdv := S.planeVec_decomp_uBase (S.baseStart b + 1) xv yv
  rw [← h1] at hd1; rw [← h2] at hd2; rw [← hvv] at hdv
  conv_lhs => rw [hd1, hd2]
  conv_rhs => rw [hdv]
  rw [smul_add, smul_add, smul_smul, smul_smul, smul_smul, smul_smul,
    add_add_add_comm, ← add_smul, ← add_smul]
  congr 1
  · congr 1; unfold det2 at hd; unfold c1Of c2Of det2; rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hd]; ring
  · congr 1; unfold det2 at hd; unfold c1Of c2Of det2; rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hd]; ring

/-! ### Section 3: Exact `θ = 0` Limits and Uniform `O(θ)` Estimates -/

lemma base_turn_dots (s : ℕ) :
    ⟪S.uBase s - S.uBase (s + 1), S.uBase (s + 1)⟫ = -(2 * S.bVal ^ 2) ∧
    ⟪S.uBase s - S.uBase (s + 1), S.JuBase (s + 1)⟫ = -(2 * S.bVal * S.cVal) ∧
    ⟪S.uBase (s + 1) - S.uBase (s + 2), S.uBase (s + 1)⟫ = 2 * S.bVal ^ 2 ∧
    ⟪S.uBase (s + 1) - S.uBase (s + 2), S.JuBase (s + 1)⟫ = -(2 * S.bVal * S.cVal) := by
  have h2β_cos : Real.cos (2 * S.β) = 1 - 2 * S.bVal ^ 2 := by
    unfold bVal; rw [Real.cos_two_mul]; have := Real.cos_sq_add_sin_sq S.β; linarith
  have h2β_sin : Real.sin (2 * S.β) = 2 * S.bVal * S.cVal := by
    unfold bVal cVal; rw [Real.sin_two_mul]
  have h1 : ⟪S.uBase s, S.uBase (s + 1)⟫ = Real.cos (2 * S.β) := by
    rw [S.uBase_inner, ← Real.cos_neg]; congr 1; push_cast; ring
  have h2 : ⟪S.uBase (s + 2), S.uBase (s + 1)⟫ = Real.cos (2 * S.β) := by
    rw [S.uBase_inner]; congr 1; push_cast; ring
  have h3 : ⟪S.uBase s, S.JuBase (s + 1)⟫ = -Real.sin (2 * S.β) := by
    unfold uBase JuBase; rw [S.planeVec_inner]
    have hsub := Real.sin_sub (2 * (s : ℝ) * S.β) (2 * ((s + 1 : ℕ) : ℝ) * S.β)
    have hang : 2 * (s : ℝ) * S.β - 2 * ((s + 1 : ℕ) : ℝ) * S.β = -(2 * S.β) := by push_cast; ring
    rw [hang, Real.sin_neg] at hsub; linarith
  have h4 : ⟪S.uBase (s + 2), S.JuBase (s + 1)⟫ = Real.sin (2 * S.β) := by
    unfold uBase JuBase; rw [S.planeVec_inner]
    have hsub := Real.sin_sub (2 * ((s + 2 : ℕ) : ℝ) * S.β) (2 * ((s + 1 : ℕ) : ℝ) * S.β)
    have hang : 2 * ((s + 2 : ℕ) : ℝ) * S.β - 2 * ((s + 1 : ℕ) : ℝ) * S.β = 2 * S.β := by push_cast; ring
    rw [hang] at hsub; linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [inner_sub_left, h1, (S.uBase_ortho _).1, h2β_cos]; ring
  · rw [inner_sub_left, h3, (S.uBase_ortho _).2.2, h2β_sin]; ring
  · rw [inner_sub_left, (S.uBase_ortho _).1, h2, h2β_cos]; ring
  · rw [inner_sub_left, (S.uBase_ortho _).2.2, h4, h2β_sin]; ring

lemma eSw_dots (s : ℕ) :
    ⟪(-2 * S.hVal) • S.eSw s, S.uBase s⟫ = -S.kVal ∧
    ⟪(-2 * S.hVal) • S.eSw (s + 3), S.uBase (s + 2)⟫ = -S.kVal ∧
    ⟪(-2 * S.hVal) • S.eSw (s + 4), S.uBase (s + 3)⟫ = -S.kVal ∧
    ⟪(-2 * S.hVal) • S.eSw (s + 4), S.uBase (s + 2)⟫ = -2 * S.hVal * Real.cos (3 * S.β) ∧
    ⟪S.eSw s, S.uBase (s + 1)⟫ = Real.cos (3 * S.β) ∧
    ⟪S.eSw s, S.JuBase (s + 1)⟫ = -Real.sin (3 * S.β) ∧
    ⟪S.eSw (s + 3), S.uBase (s + 1)⟫ = Real.cos (3 * S.β) ∧
    ⟪S.eSw (s + 3), S.JuBase (s + 1)⟫ = Real.sin (3 * S.β) ∧
    ⟪S.eSw (s + 4), S.uBase (s + 1)⟫ = Real.cos (5 * S.β) ∧
    ⟪S.eSw (s + 4), S.JuBase (s + 1)⟫ = Real.sin (5 * S.β) := by
  have heu (i j : ℕ) : ⟪S.eSw i, S.uBase j⟫ = Real.cos ((2 * ((i : ℝ) - (j : ℝ)) - 1) * S.β) := by
    unfold eSw uBase; rw [S.planeVec_inner, ← Real.cos_sub]; congr 1; ring
  have heJ (i j : ℕ) : ⟪S.eSw i, S.JuBase j⟫ = Real.sin ((2 * ((i : ℝ) - (j : ℝ)) - 1) * S.β) := by
    unfold eSw JuBase; rw [S.planeVec_inner]
    have h := Real.sin_sub ((2 * (i : ℝ) - 1) * S.β) (2 * (j : ℝ) * S.β)
    rw [show (2 * (i : ℝ) - 1) * S.β - 2 * (j : ℝ) * S.β = (2 * ((i : ℝ) - (j : ℝ)) - 1) * S.β by ring] at h
    linarith
  have h2hc : 2 * S.hVal * S.cVal = S.kVal := by
    unfold hVal kVal; have hc := S.cVal_pos.ne'; field_simp; ring
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [real_inner_smul_left, heu, show (2 * ((s : ℝ) - (s : ℝ)) - 1) * S.β = -S.β by ring, Real.cos_neg]
    change (-2 * S.hVal) * S.cVal = -S.kVal; linarith
  · rw [real_inner_smul_left, heu, show (2 * (((s + 3 : ℕ) : ℝ) - ((s + 2 : ℕ) : ℝ)) - 1) * S.β = S.β by push_cast; ring]
    change (-2 * S.hVal) * S.cVal = -S.kVal; linarith
  · rw [real_inner_smul_left, heu, show (2 * (((s + 4 : ℕ) : ℝ) - ((s + 3 : ℕ) : ℝ)) - 1) * S.β = S.β by push_cast; ring]
    change (-2 * S.hVal) * S.cVal = -S.kVal; linarith
  · rw [real_inner_smul_left, heu, show (2 * (((s + 4 : ℕ) : ℝ) - ((s + 2 : ℕ) : ℝ)) - 1) * S.β = 3 * S.β by push_cast; ring]
  · rw [heu, show (2 * ((s : ℝ) - ((s + 1 : ℕ) : ℝ)) - 1) * S.β = -(3 * S.β) by push_cast; ring, Real.cos_neg]
  · rw [heJ, show (2 * ((s : ℝ) - ((s + 1 : ℕ) : ℝ)) - 1) * S.β = -(3 * S.β) by push_cast; ring, Real.sin_neg]
  · rw [heu, show (2 * (((s + 3 : ℕ) : ℝ) - ((s + 1 : ℕ) : ℝ)) - 1) * S.β = 3 * S.β by push_cast; ring]
  · rw [heJ, show (2 * (((s + 3 : ℕ) : ℝ) - ((s + 1 : ℕ) : ℝ)) - 1) * S.β = 3 * S.β by push_cast; ring]
  · rw [heu, show (2 * (((s + 4 : ℕ) : ℝ) - ((s + 1 : ℕ) : ℝ)) - 1) * S.β = 5 * S.β by push_cast; ring]
  · rw [heJ, show (2 * (((s + 4 : ℕ) : ℝ) - ((s + 1 : ℕ) : ℝ)) - 1) * S.β = 5 * S.β by push_cast; ring]

lemma cos_3β_bounds : 0 < Real.cos (3 * S.β) ∧ Real.cos (3 * S.β) < S.cVal := by
  have h3_pos : 0 < 3 * S.β := by linarith [S.β_pos]
  have h3_lt : 3 * S.β < Real.pi / 2 := by linarith [S.β_le, Real.pi_pos]
  refine ⟨Real.cos_pos_of_mem_Ioo ⟨by linarith, h3_lt⟩, ?_⟩
  unfold cVal
  exact Real.strictAntiOn_cos ⟨S.β_pos.le, by linarith [S.β_le, Real.pi_pos]⟩
    ⟨h3_pos.le, by linarith [Real.pi_pos]⟩ (by linarith [S.β_pos])

lemma cos_2β_bounds : 0 < Real.cos (2 * S.β) ∧ Real.cos (2 * S.β) / S.cVal ^ 2 < 1 := by
  have h2_pos : 0 < 2 * S.β := by linarith [S.β_pos]
  have h2_lt : 2 * S.β < Real.pi / 2 := by linarith [S.β_le, Real.pi_pos]
  refine ⟨Real.cos_pos_of_mem_Ioo ⟨by linarith, h2_lt⟩, ?_⟩
  rw [div_lt_one (sq_pos_of_pos S.cVal_pos)]
  unfold cVal; rw [Real.cos_two_mul]
  have hs := sq_pos_of_pos S.bVal_pos
  have hsc := Real.cos_sq_add_sin_sq S.β
  unfold bVal at hs; linarith

lemma sTheta_bounds {θ t : ℝ} (hθ0 : 0 < θ) (hθ : θ ≤ 1 / 16) (_ht : |t| ≤ 1 / 2) (b : S.Block) :
    θ ≤ S.sTheta θ t b ∧
    ‖(1 / S.sTheta θ t b) • S.wDiff θ t b - (-S.JuBase (S.baseStart b + 1))‖ ≤ 2 * θ := by
  have hrc := S.repCount_ge2 b
  have hv1 : S.vFirst θ t b = S.lift3 (S.baseStart b + 1) (S.blockAux b) (S.repLocalDir b θ t ⟨0, by omega⟩) := by
    unfold vFirst vel; dsimp only; simp only [one_ne_zero, show 1 ≤ S.repCount b by omega, ↓reduceDIte, Nat.sub_self]
  have hvr : S.vLastRep θ t b = S.lift3 (S.baseStart b + 1) (S.blockAux b) (S.repLocalDir b θ t ⟨S.repCount b - 1, by omega⟩) := by
    unfold vLastRep vel; dsimp only; simp only [show S.repCount b ≠ 0 by omega, le_rfl, ↓reduceDIte]
  have hsin_lo : θ / 2 ≤ Real.sin θ := by
    have hlt := Real.sin_gt_sub_cube hθ0
    have hsq : θ ^ 2 ≤ 1 / 256 := by nlinarith
    have hcb : θ ^ 3 ≤ θ / 256 := by nlinarith
    linarith
  have hsin2_lo : θ / 2 ≤ Real.sin (2 * θ) := by
    have hlt := Real.sin_gt_sub_cube (show 0 < 2 * θ by linarith)
    have hsq : (2 * θ) ^ 2 ≤ 1 / 64 := by nlinarith
    have hcb : (2 * θ) ^ 3 ≤ (2 * θ) / 64 := by nlinarith
    linarith
  have hwd_std (h0 : S.repLocalDir b θ t ⟨0, by omega⟩ = ![Real.cos θ, -Real.sin θ, 0])
      (hr : S.repLocalDir b θ t ⟨S.repCount b - 1, by omega⟩ = ![Real.cos θ, Real.sin θ, 0]) :
      θ ≤ S.sTheta θ t b ∧ ‖(1 / S.sTheta θ t b) • S.wDiff θ t b - (-S.JuBase (S.baseStart b + 1))‖ ≤ 2 * θ := by
    have hwd : S.wDiff θ t b = (-(2 * Real.sin θ)) • S.JuBase (S.baseStart b + 1) := by
      unfold wDiff; rw [hv1, hvr, h0, hr]; unfold lift3
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, zero_smul, add_zero]
      rw [add_sub_add_left_eq_sub, ← sub_smul]; congr 1; ring
    have hs : S.sTheta θ t b = 2 * Real.sin θ := by
      unfold sTheta; rw [hwd, real_inner_smul_left, (S.uBase_ortho _).2.1]; ring
    have hs_pos : 0 < S.sTheta θ t b := by linarith
    refine ⟨by linarith, ?_⟩
    rw [hwd, hs, smul_smul, show 1 / (2 * Real.sin θ) * -(2 * Real.sin θ) = -1 by field_simp [show Real.sin θ ≠ 0 by linarith],
      neg_one_smul, sub_self, norm_zero]
    linarith
  cases hk : S.blockKind b with
  | up i hi =>
    have hrc4 : S.repCount b = 4 := by unfold repCount; rw [hk]
    exact hwd_std
      (by rw [S.repLocalDir_up hk]; rfl)
      (by
        rw [S.repLocalDir_up hk]
        have h3 : (⟨S.repCount b - 1, by omega⟩ : Fin 4) = 3 := Fin.ext (by dsimp only; omega)
        change exDir θ t ⟨S.repCount b - 1, by omega⟩ = _
        rw [h3]; rfl)
  | sameAB =>
    have hr : ((S.repCount b - 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : S.repCount b - 1 ≠ 0)
    exact hwd_std
      (by
        rw [S.repLocalDir_sameAB hk]; unfold planarDir planarAng
        dsimp only
        rw [show (2 * ((0 : ℕ) : ℝ) - ((S.repCount b - 1 : ℕ) : ℝ)) / ((S.repCount b - 1 : ℕ) : ℝ) * θ = -θ by
          field_simp; ring, Real.cos_neg, Real.sin_neg])
      (by
        rw [S.repLocalDir_sameAB hk]; unfold planarDir planarAng
        dsimp only
        rw [show (2 * ((S.repCount b - 1 : ℕ) : ℝ) - ((S.repCount b - 1 : ℕ) : ℝ)) / ((S.repCount b - 1 : ℕ) : ℝ) * θ = θ by
          field_simp; ring])
  | sameBA =>
    have hr : ((S.repCount b - 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : S.repCount b - 1 ≠ 0)
    exact hwd_std
      (by
        rw [S.repLocalDir_sameBA hk]; unfold planarDir planarAng
        dsimp only
        rw [show (2 * ((0 : ℕ) : ℝ) - ((S.repCount b - 1 : ℕ) : ℝ)) / ((S.repCount b - 1 : ℕ) : ℝ) * θ = -θ by
          field_simp; ring, Real.cos_neg, Real.sin_neg])
      (by
        rw [S.repLocalDir_sameBA hk]; unfold planarDir planarAng
        dsimp only
        rw [show (2 * ((S.repCount b - 1 : ℕ) : ℝ) - ((S.repCount b - 1 : ℕ) : ℝ)) / ((S.repCount b - 1 : ℕ) : ℝ) * θ = θ by
          field_simp; ring])
  | down i hi =>
    have hrc5 : S.repCount b = 5 := by unfold repCount; rw [hk]
    have h0 : S.repLocalDir b θ t ⟨0, by omega⟩ = ![Real.cos (2 * θ), -Real.sin (2 * θ), 0] := by
      rw [S.repLocalDir_down hk]; rfl
    have hr : S.repLocalDir b θ t ⟨S.repCount b - 1, by omega⟩ = ![Real.cos θ, Real.sin θ, 0] := by
      rw [S.repLocalDir_down hk]
      have h4 : (⟨S.repCount b - 1, by omega⟩ : Fin 5) = 4 := Fin.ext (by dsimp only; omega)
      change dsDir θ t ⟨S.repCount b - 1, by omega⟩ = _
      rw [h4]; rfl
    have hwd : S.wDiff θ t b = (Real.cos (2 * θ) - Real.cos θ) • S.uBase (S.baseStart b + 1) +
        (-(Real.sin (2 * θ) + Real.sin θ)) • S.JuBase (S.baseStart b + 1) := by
      unfold wDiff; rw [hv1, hvr, h0, hr]; unfold lift3
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, zero_smul, add_zero]
      rw [add_sub_add_comm, ← sub_smul, ← sub_smul]; congr 2; ring
    have hs : S.sTheta θ t b = Real.sin (2 * θ) + Real.sin θ := by
      unfold sTheta; rw [hwd, inner_add_left, real_inner_smul_left, real_inner_smul_left,
        (S.uBase_ortho _).2.2, (S.uBase_ortho _).2.1]; ring
    have hs_ge : θ ≤ S.sTheta θ t b := by linarith
    have hs_pos : 0 < S.sTheta θ t b := by linarith
    refine ⟨hs_ge, ?_⟩
    have hdiff : (1 / S.sTheta θ t b) • S.wDiff θ t b - (-S.JuBase (S.baseStart b + 1)) =
        ((Real.cos (2 * θ) - Real.cos θ) / S.sTheta θ t b) • S.uBase (S.baseStart b + 1) := by
      rw [hwd, smul_add, smul_smul, smul_smul, hs,
        show 1 / (Real.sin (2 * θ) + Real.sin θ) * -(Real.sin (2 * θ) + Real.sin θ) = -1 by
          field_simp [show Real.sin (2 * θ) + Real.sin θ ≠ 0 by linarith],
        neg_one_smul, add_sub_cancel_right, one_div_mul_eq_div]
    rw [hdiff, norm_smul, S.uBase_norm, mul_one, Real.norm_eq_abs, abs_div, abs_of_pos hs_pos,
      div_le_iff₀ hs_pos]
    have hc_diff : |Real.cos (2 * θ) - Real.cos θ| ≤ 2 * θ ^ 2 := by
      have h1 : 1 - (2 * θ) ^ 2 / 2 ≤ Real.cos (2 * θ) := Real.one_sub_sq_div_two_le_cos
      have h2 : 1 - θ ^ 2 / 2 ≤ Real.cos θ := Real.one_sub_sq_div_two_le_cos
      have h3 : Real.cos (2 * θ) ≤ 1 := Real.cos_le_one _
      have h4 : Real.cos θ ≤ 1 := Real.cos_le_one _
      rw [abs_le]; constructor <;> nlinarith
    nlinarith

/-! ### Section 4: Explicit `slopeVec`, `baseVec`, `GVec`, `DVec` and Dual Patches -/

/-- Basis vector field for `α = 1`, `X₀ = X_end = 0`:
equals `0` on `k = 0` and `k > r`, and `-c1(wDiff/sTheta) • n1Vec + (1/sTheta) • (vFirst - vel)` on `1 ≤ k ≤ r`. -/
def slopeVec (θ t : ℝ) (a : S.Edge) : S.E :=
  let b := a.1
  let k := a.2.val
  if k = 0 then 0
  else if k ≤ S.repCount b then
    (-S.c1Of θ t b ((1 / S.sTheta θ t b) • S.wDiff θ t b)) • S.n1Vec θ t b +
      (1 / S.sTheta θ t b) • (S.vFirst θ t b - S.vel θ t a)
  else 0

/-- Base vector field for `α = 0`, `X₀ = (-2h) eSw(s)`, `X_end = (-2h) eSw(s + n₀)`. -/
def baseVec (θ t : ℝ) (a : S.Edge) : S.E :=
  let b := a.1
  let k := a.2.val
  let s := S.baseStart b
  let n0 := S.baseSides b
  let X0 := (-2 * S.hVal) • S.eSw s
  let Xe := (-2 * S.hVal) • S.eSw (s + n0)
  if k = 0 then X0
  else if k ≤ S.repCount b then X0 - S.c1Of θ t b (X0 - Xe) • S.n1Vec θ t b
  else Xe

def slopeInt (θ t : ℝ) (b : S.Block) : ℝ :=
  ∑ k : Fin (S.countEdge b), S.len θ t ⟨b, k⟩ * ⟪S.slopeVec θ t ⟨b, k⟩, S.vel θ t ⟨b, k⟩⟫

def baseInt (θ t : ℝ) (b : S.Block) : ℝ :=
  ∑ k : Fin (S.countEdge b), S.len θ t ⟨b, k⟩ * ⟪S.baseVec θ t ⟨b, k⟩, S.vel θ t ⟨b, k⟩⟫

/-- Quartic/cubic correction vector `G_a` (`G = 0` at switch ends, integral `= 1` on every block). -/
def GVec (θ t : ℝ) (a : S.Edge) : S.E :=
  (1 / S.slopeInt θ t a.1) • S.slopeVec θ t a

/-- Quadratic acceleration vector `D_{a, l}` (`D = (-2h) eSw` at switch ends, integral `= -2 a_l(b)` on every block). -/
def DVec (θ t : ℝ) (a : S.Edge) (l : Fin S.m) : S.E :=
  S.baseVec θ t a + ((-2 * S.aCoeff a.1 l - S.baseInt θ t a.1) / S.slopeInt θ t a.1) • S.slopeVec θ t a

/-! ### Section 5: Exact Algebraic Identities (Endpoints, Flat Jumps, Block Integrals) -/

lemma GVec_start (θ t : ℝ) (b : S.Block) : S.GVec θ t (S.start b) = 0 := by
  simp [GVec, slopeVec, start, Blocks.first]

lemma GVec_last (θ t : ℝ) (b : S.Block) : S.GVec θ t (S.lastEdge b) = 0 := by
  have hce : S.countEdge b = S.repCount b + S.baseSides b - 1 := rfl
  have hrc := S.repCount_ge2 b; have hbs := S.baseSides_ge3 b
  unfold GVec slopeVec lastEdge Blocks.last; dsimp only
  simp only [show S.countEdge b - 1 ≠ 0 by omega, show ¬ S.countEdge b - 1 ≤ S.repCount b by omega, ↓reduceIte, smul_zero]

lemma DVec_start (θ t : ℝ) (b : S.Block) (l : Fin S.m) :
    S.DVec θ t (S.start b) l = (-2 * S.hVal) • S.eSw (S.baseStart b) := by
  simp [DVec, baseVec, slopeVec, start, Blocks.first]

lemma DVec_last (θ t : ℝ) (b : S.Block) (l : Fin S.m) :
    S.DVec θ t (S.lastEdge b) l = (-2 * S.hVal) • S.eSw (S.baseStart (S.nextBlock b)) := by
  have hce : S.countEdge b = S.repCount b + S.baseSides b - 1 := rfl
  have hrc := S.repCount_ge2 b; have hbs := S.baseSides_ge3 b
  unfold DVec baseVec slopeVec lastEdge Blocks.last; dsimp only
  simp only [show S.countEdge b - 1 ≠ 0 by omega, show ¬ S.countEdge b - 1 ≤ S.repCount b by omega, ↓reduceIte,
    smul_zero, add_zero]
  congr 1
  -- `eSw (baseStart b + baseSides b) = eSw (baseStart (nextBlock b))` by periodicity mod `N`!
  have hper (j : ℕ) : S.eSw (j % S.N) = S.eSw j := by
    have hN : (S.N : ℝ) ≠ 0 := by have := S.N_ge7; positivity
    have hdiv : (j : ℝ) = ((j % S.N : ℕ) : ℝ) + ((j / S.N : ℕ) : ℝ) * (S.N : ℝ) := by
      have := Nat.mod_add_div j S.N
      have h' : (j : ℝ) = ((j % S.N + S.N * (j / S.N) : ℕ) : ℝ) := by exact_mod_cast this.symm
      push_cast at h'; linarith
    have hang : (2 * (j : ℝ) - 1) * S.β =
        (2 * ((j % S.N : ℕ) : ℝ) - 1) * S.β + ((j / S.N : ℕ) : ℝ) * (2 * Real.pi) := by
      rw [hdiv]; unfold β; field_simp; ring
    unfold eSw; rw [hang, Real.cos_add_nat_mul_two_pi, Real.sin_add_nat_mul_two_pi]
  rw [← hper (S.baseStart b + S.baseSides b), S.baseStart_step b]

lemma slopeVec_jump {θ t : ℝ} {b : S.Block} (hd : S.det2 θ t b ≠ 0) (_hs : S.sTheta θ t b ≠ 0)
    (k : ℕ) (hk : k + 1 < S.countEdge b) :
    ∃ c : ℝ, S.slopeVec θ t ⟨b, ⟨k, by omega⟩⟩ - S.slopeVec θ t ⟨b, ⟨k + 1, hk⟩⟩ =
      c • (S.vel θ t ⟨b, ⟨k, by omega⟩⟩ - S.vel θ t ⟨b, ⟨k + 1, hk⟩⟩) := by
  have hrc := S.repCount_ge2 b
  by_cases hk0 : k = 0
  · subst hk0
    refine ⟨S.c1Of θ t b ((1 / S.sTheta θ t b) • S.wDiff θ t b), ?_⟩
    unfold slopeVec; dsimp only
    simp only [↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false, show 0 + 1 ≤ S.repCount b by omega]
    have hv0 : S.vel θ t ⟨b, ⟨0, by omega⟩⟩ = S.uBase (S.baseStart b) := by simp [vel]
    have hv1 : S.vel θ t ⟨b, ⟨1, hk⟩⟩ = S.vFirst θ t b := rfl
    rw [hv0, hv1, sub_self, smul_zero, add_zero, zero_sub, neg_smul, neg_neg]; rfl
  · by_cases hkr : k < S.repCount b
    · refine ⟨-(1 / S.sTheta θ t b), ?_⟩
      unfold slopeVec; dsimp only
      simp only [hk0, show k + 1 ≠ 0 by omega, show k ≤ S.repCount b by omega, show k + 1 ≤ S.repCount b by omega, ↓reduceIte]
      rw [add_sub_add_left_eq_sub, ← smul_sub, neg_smul, ← smul_neg]
      congr 1; abel
    · by_cases hkeq : k = S.repCount b
      · subst hkeq
        refine ⟨S.c2Of θ t b ((1 / S.sTheta θ t b) • S.wDiff θ t b), ?_⟩
        unfold slopeVec; dsimp only
        simp only [show S.repCount b ≠ 0 by omega, show S.repCount b + 1 ≠ 0 by omega, le_rfl,
          show ¬ S.repCount b + 1 ≤ S.repCount b by omega, ↓reduceIte, sub_zero]
        have hcr := S.cramer_solve hd (v := (1 / S.sTheta θ t b) • S.wDiff θ t b) (by
          obtain ⟨x, y, h⟩ := S.wDiff_in_plane θ t b; exact ⟨_, _, by rw [h, S.planeVec_smul]⟩)
        have hv_r : S.vel θ t ⟨b, ⟨S.repCount b, by omega⟩⟩ = S.vLastRep θ t b := rfl
        have hv_r1 : S.vel θ t ⟨b, ⟨S.repCount b + 1, hk⟩⟩ = S.uBase (S.baseStart b + 2) := by
          unfold vel; dsimp only
          simp only [show S.repCount b + 1 ≠ 0 by omega, show ¬ S.repCount b + 1 ≤ S.repCount b by omega, ↓reduceDIte]
          congr 1; omega
        rw [hv_r, hv_r1]
        change (-S.c1Of θ t b ((1 / S.sTheta θ t b) • S.wDiff θ t b)) • S.n1Vec θ t b +
            (1 / S.sTheta θ t b) • S.wDiff θ t b =
            S.c2Of θ t b ((1 / S.sTheta θ t b) • S.wDiff θ t b) • S.n2Vec θ t b
        calc (-S.c1Of θ t b ((1 / S.sTheta θ t b) • S.wDiff θ t b)) • S.n1Vec θ t b +
              (1 / S.sTheta θ t b) • S.wDiff θ t b
            = (-S.c1Of θ t b ((1 / S.sTheta θ t b) • S.wDiff θ t b)) • S.n1Vec θ t b +
              (S.c1Of θ t b ((1 / S.sTheta θ t b) • S.wDiff θ t b) • S.n1Vec θ t b +
               S.c2Of θ t b ((1 / S.sTheta θ t b) • S.wDiff θ t b) • S.n2Vec θ t b) := by
              rw [hcr]
          _ = S.c2Of θ t b ((1 / S.sTheta θ t b) • S.wDiff θ t b) • S.n2Vec θ t b := by
              rw [neg_smul]; abel
      · refine ⟨0, ?_⟩
        unfold slopeVec; dsimp only
        simp only [hk0, show k + 1 ≠ 0 by omega, show ¬ k ≤ S.repCount b by omega,
          show ¬ k + 1 ≤ S.repCount b by omega, ↓reduceIte, sub_self, zero_smul]

lemma baseVec_jump {θ t : ℝ} {b : S.Block} (hd : S.det2 θ t b ≠ 0)
    (k : ℕ) (hk : k + 1 < S.countEdge b) :
    ∃ c : ℝ, S.baseVec θ t ⟨b, ⟨k, by omega⟩⟩ - S.baseVec θ t ⟨b, ⟨k + 1, hk⟩⟩ =
      c • (S.vel θ t ⟨b, ⟨k, by omega⟩⟩ - S.vel θ t ⟨b, ⟨k + 1, hk⟩⟩) := by
  have hrc := S.repCount_ge2 b
  let X0 := (-2 * S.hVal) • S.eSw (S.baseStart b)
  let Xe := (-2 * S.hVal) • S.eSw (S.baseStart b + S.baseSides b)
  by_cases hk0 : k = 0
  · subst hk0
    refine ⟨S.c1Of θ t b (X0 - Xe), ?_⟩
    unfold baseVec; dsimp only
    simp only [↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false, show 0 + 1 ≤ S.repCount b by omega]
    have hv0 : S.vel θ t ⟨b, ⟨0, by omega⟩⟩ = S.uBase (S.baseStart b) := by simp [vel]
    have hv1 : S.vel θ t ⟨b, ⟨1, hk⟩⟩ = S.vFirst θ t b := rfl
    rw [hv0, hv1]; change X0 - (X0 - S.c1Of θ t b (X0 - Xe) • S.n1Vec θ t b) = _; abel
  · by_cases hkr : k < S.repCount b
    · refine ⟨0, ?_⟩
      unfold baseVec; dsimp only
      simp only [hk0, show k + 1 ≠ 0 by omega, show k ≤ S.repCount b by omega, show k + 1 ≤ S.repCount b by omega,
        ↓reduceIte, sub_self, zero_smul]
    · by_cases hkeq : k = S.repCount b
      · subst hkeq
        refine ⟨S.c2Of θ t b (X0 - Xe), ?_⟩
        unfold baseVec; dsimp only
        simp only [show S.repCount b ≠ 0 by omega, show S.repCount b + 1 ≠ 0 by omega, le_rfl,
          show ¬ S.repCount b + 1 ≤ S.repCount b by omega, ↓reduceIte]
        have hcr := S.cramer_solve hd (v := X0 - Xe) (by
          unfold X0 Xe eSw; rw [S.planeVec_smul, S.planeVec_smul, S.planeVec_sub]; exact ⟨_, _, rfl⟩)
        have hv_r : S.vel θ t ⟨b, ⟨S.repCount b, by omega⟩⟩ = S.vLastRep θ t b := rfl
        have hv_r1 : S.vel θ t ⟨b, ⟨S.repCount b + 1, hk⟩⟩ = S.uBase (S.baseStart b + 2) := by
          unfold vel; dsimp only
          simp only [show S.repCount b + 1 ≠ 0 by omega, show ¬ S.repCount b + 1 ≤ S.repCount b by omega, ↓reduceDIte]
          congr 1; omega
        rw [hv_r, hv_r1]
        change (X0 - S.c1Of θ t b (X0 - Xe) • S.n1Vec θ t b) - Xe = S.c2Of θ t b (X0 - Xe) • S.n2Vec θ t b
        calc (X0 - S.c1Of θ t b (X0 - Xe) • S.n1Vec θ t b) - Xe
            = (X0 - Xe) - S.c1Of θ t b (X0 - Xe) • S.n1Vec θ t b := by abel
          _ = (S.c1Of θ t b (X0 - Xe) • S.n1Vec θ t b + S.c2Of θ t b (X0 - Xe) • S.n2Vec θ t b) -
              S.c1Of θ t b (X0 - Xe) • S.n1Vec θ t b := by rw [hcr]
          _ = S.c2Of θ t b (X0 - Xe) • S.n2Vec θ t b := by abel
      · refine ⟨0, ?_⟩
        unfold baseVec; dsimp only
        simp only [hk0, show k + 1 ≠ 0 by omega, show ¬ k ≤ S.repCount b by omega,
          show ¬ k + 1 ≤ S.repCount b by omega, ↓reduceIte, sub_self, zero_smul]

lemma GVec_jump {θ t : ℝ} {b : S.Block} (hd : S.det2 θ t b ≠ 0) (hs : S.sTheta θ t b ≠ 0)
    (k : ℕ) (hk : k + 1 < S.countEdge b) :
    ∃ c : ℝ, S.GVec θ t ⟨b, ⟨k, by omega⟩⟩ - S.GVec θ t ⟨b, ⟨k + 1, hk⟩⟩ =
      c • (S.vel θ t ⟨b, ⟨k, by omega⟩⟩ - S.vel θ t ⟨b, ⟨k + 1, hk⟩⟩) := by
  obtain ⟨c, hc⟩ := S.slopeVec_jump hd hs k hk
  refine ⟨(1 / S.slopeInt θ t b) * c, ?_⟩
  unfold GVec; dsimp only; rw [← smul_sub, hc, smul_smul]

lemma DVec_jump {θ t : ℝ} {b : S.Block} (hd : S.det2 θ t b ≠ 0) (hs : S.sTheta θ t b ≠ 0)
    (l : Fin S.m) (k : ℕ) (hk : k + 1 < S.countEdge b) :
    ∃ c : ℝ, S.DVec θ t ⟨b, ⟨k, by omega⟩⟩ l - S.DVec θ t ⟨b, ⟨k + 1, hk⟩⟩ l =
      c • (S.vel θ t ⟨b, ⟨k, by omega⟩⟩ - S.vel θ t ⟨b, ⟨k + 1, hk⟩⟩) := by
  obtain ⟨cb, hcb⟩ := S.baseVec_jump hd k hk
  obtain ⟨cs, hcs⟩ := S.slopeVec_jump hd hs k hk
  let α := (-2 * S.aCoeff b l - S.baseInt θ t b) / S.slopeInt θ t b
  refine ⟨cb + α * cs, ?_⟩
  unfold DVec; dsimp only
  change (S.baseVec θ t ⟨b, ⟨k, by omega⟩⟩ + α • S.slopeVec θ t ⟨b, ⟨k, by omega⟩⟩) -
      (S.baseVec θ t ⟨b, ⟨k + 1, hk⟩⟩ + α • S.slopeVec θ t ⟨b, ⟨k + 1, hk⟩⟩) = _
  rw [add_sub_add_comm, hcb, ← smul_sub, hcs, smul_smul, ← add_smul]

lemma GVec_integral {θ t : ℝ} {b : S.Block} (hsi : S.slopeInt θ t b ≠ 0) :
    (∑ k : Fin (S.countEdge b), S.len θ t ⟨b, k⟩ * ⟪S.GVec θ t ⟨b, k⟩, S.vel θ t ⟨b, k⟩⟫) = 1 := by
  unfold GVec; dsimp only
  simp_rw [real_inner_smul_left, ← mul_assoc, mul_comm _ (1 / S.slopeInt θ t b), mul_assoc, ← Finset.mul_sum]
  change (1 / S.slopeInt θ t b) * S.slopeInt θ t b = 1
  field_simp [hsi]

lemma DVec_integral {θ t : ℝ} {b : S.Block} (hsi : S.slopeInt θ t b ≠ 0) (l : Fin S.m) :
    (∑ k : Fin (S.countEdge b), S.len θ t ⟨b, k⟩ * ⟪S.DVec θ t ⟨b, k⟩ l, S.vel θ t ⟨b, k⟩⟫) =
      -2 * S.aCoeff b l := by
  unfold DVec; dsimp only
  simp_rw [inner_add_left, real_inner_smul_left, mul_add, Finset.sum_add_distrib]
  simp_rw [← mul_assoc, mul_comm _ (((-2 * S.aCoeff b l - S.baseInt θ t b) / S.slopeInt θ t b)), mul_assoc,
    ← Finset.mul_sum]
  change S.baseInt θ t b + ((-2 * S.aCoeff b l - S.baseInt θ t b) / S.slopeInt θ t b) * S.slopeInt θ t b =
    -2 * S.aCoeff b l
  field_simp [hsi]; ring

/-! ### Section 6: Small-`θ` Bounds Ensuring `det2 > 0`, `slopeInt > 0`, and `⟪DVec a l, vel a⟫ < 0` -/

private lemma eSw_norm (j : ℕ) : ‖S.eSw j‖ = 1 := by
  have h := (S.sw_ortho j).1
  rw [real_inner_self_eq_norm_sq] at h
  nlinarith [norm_nonneg (S.eSw j)]

private lemma repLocalLen_sum_le_eight_sevenths {θ t : ℝ} (hθ0 : 0 < θ) (hθ : θ ≤ 1 / 16)
    (ht : |t| ≤ 1 / 2) (b : S.Block) :
    (1 : ℝ) ≤ (∑ r : Fin (S.repCount b), S.repLocalLen b θ t r) ∧
    (∑ r : Fin (S.repCount b), S.repLocalLen b θ t r) ≤ 8 / 7 := by
  have hdisp := S.rep_sum_disp b hθ0 hθ ht
  have hdot := congrArg (fun x => ⟪S.uBase (S.baseStart b + 1), x⟫) hdisp
  rw [(S.uBase_ortho _).1, inner_sum] at hdot
  have hterm (r : Fin (S.repCount b)) :
      ⟪S.uBase (S.baseStart b + 1),
        S.repLocalLen b θ t r • S.lift3 (S.baseStart b + 1) (S.blockAux b) (S.repLocalDir b θ t r)⟫ =
      S.repLocalLen b θ t r * S.repLocalDir b θ t r 0 := by
    rw [real_inner_smul_right]; congr 1
    unfold lift3; simp only [inner_add_right, real_inner_smul_right, (S.uBase_ortho _).1, (S.uBase_ortho _).2.2]
    have haux0 : ⟪S.uBase (S.baseStart b + 1), S.blockAux b⟫ = 0 := by
      unfold blockAux; cases S.blockKind b <;> try simp
      · exact S.planeVec_extra_inner _ _ _ _
      · exact S.planeVec_extra_inner _ _ _ _
    rw [haux0]; ring
  simp_rw [hterm] at hdot
  have hlp (r : Fin (S.repCount b)) : 0 < S.repLocalLen b θ t r := by
    have hpos := S.len_pos hθ0 hθ ht ⟨b, ⟨r.val + 1, by have := r.isLt; have := S.baseSides_ge3 b; unfold countEdge; omega⟩⟩
    unfold len at hpos; dsimp only at hpos
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, show r.val + 1 ≤ S.repCount b by omega, ↓reduceDIte,
      Nat.add_sub_cancel] at hpos
    exact hpos
  constructor
  · have hle : ∑ r : Fin (S.repCount b), S.repLocalLen b θ t r * S.repLocalDir b θ t r 0 ≤
        ∑ r : Fin (S.repCount b), S.repLocalLen b θ t r := by
      apply Finset.sum_le_sum; intro r _
      have := (S.repLocalDir_approx hθ0 hθ ht b r).2.1
      nlinarith [hlp r]
    linarith
  · have hle : (7 / 8 : ℝ) * ∑ r : Fin (S.repCount b), S.repLocalLen b θ t r ≤
        ∑ r : Fin (S.repCount b), S.repLocalLen b θ t r * S.repLocalDir b θ t r 0 := by
      rw [Finset.mul_sum]; apply Finset.sum_le_sum; intro r _
      have h0 := (S.repLocalDir_approx hθ0 hθ ht b r).1
      have h78 : 7 / 8 ≤ S.repLocalDir b θ t r 0 := by nlinarith
      nlinarith [hlp r]
    linarith

private lemma exists_coeff_theta :
    ∃ θ₁ > 0, ∀ θ ∈ Ioo (0 : ℝ) θ₁, ∀ t : ℝ, |t| ≤ 1 / 2 →
      θ ≤ 1 / 16 ∧
      (∀ b : S.Block, 0 < S.det2 θ t b ∧ 0 < S.sTheta θ t b ∧ 0 < S.slopeInt θ t b) ∧
      (∀ a : S.Edge, ∀ l : Fin S.m, ⟪S.DVec θ t a l, S.vel θ t a⟫ < 0) := by
  have hb := S.bVal_pos; have hc := S.cVal_pos; have hk := S.kVal_pos; have hh := S.hVal_pos; have hr := S.rVal_pos
  let D0 : ℝ := 8 * S.bVal ^ 3 * S.cVal
  have hD0_pos : 0 < D0 := by positivity
  have ⟨hc3_pos, hc3_lt⟩ := S.cos_3β_bounds
  have ⟨hc2_pos, hc2_lt⟩ := S.cos_2β_bounds
  let m_rad : ℝ := min (S.kVal * (Real.cos (2 * S.β) / S.cVal ^ 2)) (2 * S.hVal * Real.cos (3 * S.β))
  have hm_rad_pos : 0 < m_rad := lt_min (by positivity) (by positivity)
  let C_s : ℝ := 48 / D0 + 512 / D0 ^ 2
  let C_b : ℝ := 64 * S.hVal / D0 + 1024 * S.hVal / D0 ^ 2
  let C_sl_tot : ℝ := 32 + 2 * C_s + 3 / (S.bVal * S.cVal)
  let C_rad_tot : ℝ := 8 * S.hVal + 2 * C_b + 24 / S.cVal ^ 2
  have hCs_pos : 0 < C_s := by positivity
  have hCb_pos : 0 < C_b := by positivity
  have hCsl_pos : 0 < C_sl_tot := by positivity
  have hCrad_pos : 0 < C_rad_tot := by positivity
  let θ_det : ℝ := D0 / 96
  let θ_sl : ℝ := S.rVal / (4 * C_sl_tot)
  let θ_rad : ℝ := min m_rad (S.kVal / 4) / (2 * C_rad_tot)
  let θ₁ : ℝ := min (1 / 16) (min θ_det (min θ_sl θ_rad))
  have hθ₁_pos : 0 < θ₁ := lt_min (by norm_num) (lt_min (by positivity) (lt_min (by positivity) (by positivity)))
  refine ⟨θ₁, hθ₁_pos, fun θ hθ t ht => ?_⟩
  have hθ0 : 0 < θ := hθ.1
  have hθ_lt : θ < θ₁ := hθ.2
  have hθ16 : θ ≤ 1 / 16 := (lt_of_lt_of_le hθ_lt (min_le_left _ _)).le
  have hθ_det : θ < θ_det := lt_of_lt_of_le hθ_lt (le_trans (min_le_right _ _) (min_le_left _ _))
  have hθ_sl : θ < θ_sl := lt_of_lt_of_le hθ_lt (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))
  have hθ_rad : θ < θ_rad := lt_of_lt_of_le hθ_lt (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _)))
  have hblock (b : S.Block) :
      0 < S.det2 θ t b ∧ 0 < S.sTheta θ t b ∧ 0 < S.slopeInt θ t b ∧
      (∀ k : Fin (S.countEdge b), 1 ≤ k.val → k.val ≤ S.repCount b →
        0 < ⟪S.slopeVec θ t ⟨b, k⟩, S.vel θ t ⟨b, k⟩⟫ ∧
        ⟪S.baseVec θ t ⟨b, k⟩, S.vel θ t ⟨b, k⟩⟫ < 0) ∧
      -(5 * S.kVal) ≤ S.baseInt θ t b := by
    let s := S.baseStart b
    let u₁ := S.uBase (s + 1)
    let J₁ := S.JuBase (s + 1)
    have hu₁ : ‖u₁‖ = 1 := S.uBase_norm (s + 1)
    have hJ₁ : ‖J₁‖ = 1 := by
      have h := (S.uBase_ortho (s + 1)).2.1; rw [real_inner_self_eq_norm_sq] at h; nlinarith [norm_nonneg J₁]
    have hrc := S.repCount_ge2 b; have hbs := S.baseSides_ge3 b; have hbs4 := S.baseSides_le4 b
    have hce : S.countEdge b = S.repCount b + S.baseSides b - 1 := rfl
    let n1₀ := S.uBase s - u₁
    let n2₀ := u₁ - S.uBase (s + 2)
    have hn1_err : ‖S.n1Vec θ t b - n1₀‖ ≤ 4 * θ := by
      rw [show S.n1Vec θ t b - n1₀ = -(S.vFirst θ t b - u₁) by unfold n1Vec n1₀; abel, norm_neg]
      have h := S.vel_approx hθ0 hθ16 ht ⟨b, ⟨1, by have := S.countEdge_ge4 b; omega⟩⟩
      unfold edgeSide at h; dsimp only at h
      simp only [one_ne_zero, show 1 ≤ S.repCount b by omega, ↓reduceIte] at h; exact h
    have hn2_err : ‖S.n2Vec θ t b - n2₀‖ ≤ 4 * θ := by
      rw [show S.n2Vec θ t b - n2₀ = S.vLastRep θ t b - u₁ by unfold n2Vec n2₀; abel]
      have h := S.vel_approx hθ0 hθ16 ht ⟨b, ⟨S.repCount b, by omega⟩⟩
      unfold edgeSide at h; dsimp only at h
      simp only [show S.repCount b ≠ 0 by omega, le_rfl, ↓reduceIte] at h; exact h
    have hn1₀_le : ‖n1₀‖ ≤ 2 := by
      calc ‖n1₀‖ ≤ ‖S.uBase s‖ + ‖u₁‖ := norm_sub_le _ _
      _ = 2 := by rw [S.uBase_norm, hu₁]; norm_num
    have hn2₀_le : ‖n2₀‖ ≤ 2 := by
      calc ‖n2₀‖ ≤ ‖u₁‖ + ‖S.uBase (s + 2)‖ := norm_sub_le _ _
      _ = 2 := by rw [hu₁, S.uBase_norm]; norm_num
    have hn1_le : ‖S.n1Vec θ t b‖ ≤ 2 := by
      calc ‖S.n1Vec θ t b‖ ≤ ‖S.uBase s‖ + ‖S.vFirst θ t b‖ := norm_sub_le _ _
      _ = 2 := by unfold vFirst; rw [S.uBase_norm, S.vel_unit hθ0 hθ16 ht]; norm_num
    have hdot_err (x x₀ y : S.E) (hx : ‖x - x₀‖ ≤ 4 * θ) (hy : ‖y‖ = 1) :
        |⟪x, y⟫ - ⟪x₀, y⟫| ≤ 4 * θ := by
      rw [← inner_sub_left]
      calc _ ≤ ‖x - x₀‖ * ‖y‖ := abs_real_inner_le_norm _ _
      _ = ‖x - x₀‖ := by rw [hy, mul_one]
      _ ≤ 4 * θ := hx
    have h1u := hdot_err _ _ _ hn1_err hu₁
    have h1J := hdot_err _ _ _ hn1_err hJ₁
    have h2u := hdot_err _ _ _ hn2_err hu₁
    have h2J := hdot_err _ _ _ hn2_err hJ₁
    have ⟨hd1u, hd1J, hd2u, hd2J⟩ := S.base_turn_dots s
    change ⟪n1₀, u₁⟫ = -(2 * S.bVal ^ 2) at hd1u
    change ⟪n1₀, J₁⟫ = -(2 * S.bVal * S.cVal) at hd1J
    change ⟪n2₀, u₁⟫ = 2 * S.bVal ^ 2 at hd2u
    change ⟪n2₀, J₁⟫ = -(2 * S.bVal * S.cVal) at hd2J
    have h1u_bd : |⟪S.n1Vec θ t b, u₁⟫| ≤ 2 := by
      calc _ ≤ ‖S.n1Vec θ t b‖ * ‖u₁‖ := abs_real_inner_le_norm _ _
      _ ≤ 2 * 1 := by rw [hu₁]; exact mul_le_mul_of_nonneg_right hn1_le zero_le_one
      _ = 2 := mul_one 2
    have h1J_bd : |⟪S.n1Vec θ t b, J₁⟫| ≤ 2 := by
      calc _ ≤ ‖S.n1Vec θ t b‖ * ‖J₁‖ := abs_real_inner_le_norm _ _
      _ ≤ 2 * 1 := by rw [hJ₁]; exact mul_le_mul_of_nonneg_right hn1_le zero_le_one
      _ = 2 := mul_one 2
    have h2u_bd : |⟪n2₀, u₁⟫| ≤ 2 := by
      calc _ ≤ ‖n2₀‖ * ‖u₁‖ := abs_real_inner_le_norm _ _
      _ ≤ 2 * 1 := by rw [hu₁]; exact mul_le_mul_of_nonneg_right hn2₀_le zero_le_one
      _ = 2 := mul_one 2
    have h2J_bd : |⟪n2₀, J₁⟫| ≤ 2 := by
      calc _ ≤ ‖n2₀‖ * ‖J₁‖ := abs_real_inner_le_norm _ _
      _ ≤ 2 * 1 := by rw [hJ₁]; exact mul_le_mul_of_nonneg_right hn2₀_le zero_le_one
      _ = 2 := mul_one 2
    have hdet_err : |S.det2 θ t b - D0| ≤ 32 * θ := by
      have hD0_eq : ⟪n1₀, u₁⟫ * ⟪n2₀, J₁⟫ - ⟪n1₀, J₁⟫ * ⟪n2₀, u₁⟫ = D0 := by
        rw [hd1u, hd1J, hd2u, hd2J]; unfold D0; ring
      have hsp : S.det2 θ t b - D0 =
          ((⟪S.n1Vec θ t b, u₁⟫ - ⟪n1₀, u₁⟫) * ⟪n2₀, J₁⟫ +
           ⟪S.n1Vec θ t b, u₁⟫ * (⟪S.n2Vec θ t b, J₁⟫ - ⟪n2₀, J₁⟫)) -
          ((⟪S.n1Vec θ t b, J₁⟫ - ⟪n1₀, J₁⟫) * ⟪n2₀, u₁⟫ +
           ⟪S.n1Vec θ t b, J₁⟫ * (⟪S.n2Vec θ t b, u₁⟫ - ⟪n2₀, u₁⟫)) := by
        rw [← hD0_eq]; unfold det2; ring
      rw [hsp]
      have ha1 : |(⟪S.n1Vec θ t b, u₁⟫ - ⟪n1₀, u₁⟫) * ⟪n2₀, J₁⟫| ≤ 8 * θ := by
        rw [abs_mul]; nlinarith only [h1u, h2J_bd, abs_nonneg (⟪S.n1Vec θ t b, u₁⟫ - ⟪n1₀, u₁⟫), abs_nonneg ⟪n2₀, J₁⟫]
      have ha2 : |⟪S.n1Vec θ t b, u₁⟫ * (⟪S.n2Vec θ t b, J₁⟫ - ⟪n2₀, J₁⟫)| ≤ 8 * θ := by
        rw [abs_mul]; nlinarith only [h1u_bd, h2J, abs_nonneg ⟪S.n1Vec θ t b, u₁⟫, abs_nonneg (⟪S.n2Vec θ t b, J₁⟫ - ⟪n2₀, J₁⟫)]
      have ha3 : |(⟪S.n1Vec θ t b, J₁⟫ - ⟪n1₀, J₁⟫) * ⟪n2₀, u₁⟫| ≤ 8 * θ := by
        rw [abs_mul]; nlinarith only [h1J, h2u_bd, abs_nonneg (⟪S.n1Vec θ t b, J₁⟫ - ⟪n1₀, J₁⟫), abs_nonneg ⟪n2₀, u₁⟫]
      have ha4 : |⟪S.n1Vec θ t b, J₁⟫ * (⟪S.n2Vec θ t b, u₁⟫ - ⟪n2₀, u₁⟫)| ≤ 8 * θ := by
        rw [abs_mul]; nlinarith only [h1J_bd, h2u, abs_nonneg ⟪S.n1Vec θ t b, J₁⟫, abs_nonneg (⟪S.n2Vec θ t b, u₁⟫ - ⟪n2₀, u₁⟫)]
      have h_ab := abs_sub ((⟪S.n1Vec θ t b, u₁⟫ - ⟪n1₀, u₁⟫) * ⟪n2₀, J₁⟫ +
          ⟪S.n1Vec θ t b, u₁⟫ * (⟪S.n2Vec θ t b, J₁⟫ - ⟪n2₀, J₁⟫))
        ((⟪S.n1Vec θ t b, J₁⟫ - ⟪n1₀, J₁⟫) * ⟪n2₀, u₁⟫ +
          ⟪S.n1Vec θ t b, J₁⟫ * (⟪S.n2Vec θ t b, u₁⟫ - ⟪n2₀, u₁⟫))
      have h_a1 := abs_add_le ((⟪S.n1Vec θ t b, u₁⟫ - ⟪n1₀, u₁⟫) * ⟪n2₀, J₁⟫)
        (⟪S.n1Vec θ t b, u₁⟫ * (⟪S.n2Vec θ t b, J₁⟫ - ⟪n2₀, J₁⟫))
      have h_a2 := abs_add_le ((⟪S.n1Vec θ t b, J₁⟫ - ⟪n1₀, J₁⟫) * ⟪n2₀, u₁⟫)
        (⟪S.n1Vec θ t b, J₁⟫ * (⟪S.n2Vec θ t b, u₁⟫ - ⟪n2₀, u₁⟫))
      linarith only [h_ab, h_a1, h_a2, ha1, ha2, ha3, ha4]
    have hdet_ge : D0 / 2 ≤ S.det2 θ t b := by
      have h1 : θ * 96 < D0 := (lt_div_iff₀ (by norm_num)).mp hθ_det
      linarith only [h1, hθ0, (abs_le.mp hdet_err).1]
    have hdet_pos : 0 < S.det2 θ t b := by linarith only [hdet_ge, hD0_pos]
    have hc1_lip (v v₀ : S.E) (M_v E_v : ℝ) (hMv : 0 ≤ M_v) (hEv : 0 ≤ E_v)
        (hv_bd : ‖v‖ ≤ M_v) (hv₀_bd : ‖v₀‖ ≤ M_v) (hv_err : ‖v - v₀‖ ≤ E_v * θ) :
        let num0 := ⟪v₀, u₁⟫ * ⟪n2₀, J₁⟫ - ⟪v₀, J₁⟫ * ⟪n2₀, u₁⟫
        |S.c1Of θ t b v - num0 / D0| ≤
          ((8 * E_v + 16 * M_v) / D0 + 256 * M_v / D0 ^ 2) * θ := by
      intro num0
      set num := ⟪v, u₁⟫ * ⟪S.n2Vec θ t b, J₁⟫ - ⟪v, J₁⟫ * ⟪S.n2Vec θ t b, u₁⟫
      have hvu_e : |⟪v, u₁⟫ - ⟪v₀, u₁⟫| ≤ E_v * θ := by
        rw [← inner_sub_left]
        calc _ ≤ ‖v - v₀‖ * ‖u₁‖ := abs_real_inner_le_norm _ _
          _ = ‖v - v₀‖ := by rw [hu₁, mul_one]
          _ ≤ E_v * θ := hv_err
      have hvJ_e : |⟪v, J₁⟫ - ⟪v₀, J₁⟫| ≤ E_v * θ := by
        rw [← inner_sub_left]
        calc _ ≤ ‖v - v₀‖ * ‖J₁‖ := abs_real_inner_le_norm _ _
          _ = ‖v - v₀‖ := by rw [hJ₁, mul_one]
          _ ≤ E_v * θ := hv_err
      have hvu_b : |⟪v, u₁⟫| ≤ M_v := by
        calc _ ≤ ‖v‖ * ‖u₁‖ := abs_real_inner_le_norm _ _
          _ = ‖v‖ := by rw [hu₁, mul_one]
          _ ≤ M_v := hv_bd
      have hvJ_b : |⟪v, J₁⟫| ≤ M_v := by
        calc _ ≤ ‖v‖ * ‖J₁‖ := abs_real_inner_le_norm _ _
          _ = ‖v‖ := by rw [hJ₁, mul_one]
          _ ≤ M_v := hv_bd
      have hv0u_b : |⟪v₀, u₁⟫| ≤ M_v := by
        calc _ ≤ ‖v₀‖ * ‖u₁‖ := abs_real_inner_le_norm _ _
          _ = ‖v₀‖ := by rw [hu₁, mul_one]
          _ ≤ M_v := hv₀_bd
      have hv0J_b : |⟪v₀, J₁⟫| ≤ M_v := by
        calc _ ≤ ‖v₀‖ * ‖J₁‖ := abs_real_inner_le_norm _ _
          _ = ‖v₀‖ := by rw [hJ₁, mul_one]
          _ ≤ M_v := hv₀_bd
      have hnum_err : |num - num0| ≤ (4 * E_v + 8 * M_v) * θ := by
        have hsp : num - num0 =
            ((⟪v, u₁⟫ - ⟪v₀, u₁⟫) * ⟪n2₀, J₁⟫ + ⟪v, u₁⟫ * (⟪S.n2Vec θ t b, J₁⟫ - ⟪n2₀, J₁⟫)) -
            ((⟪v, J₁⟫ - ⟪v₀, J₁⟫) * ⟪n2₀, u₁⟫ + ⟪v, J₁⟫ * (⟪S.n2Vec θ t b, u₁⟫ - ⟪n2₀, u₁⟫)) := by
          simp only [num, num0]; ring
        rw [hsp]
        have ha1 : |(⟪v, u₁⟫ - ⟪v₀, u₁⟫) * ⟪n2₀, J₁⟫| ≤ 2 * E_v * θ := by
          rw [abs_mul]; nlinarith only [hvu_e, h2J_bd, abs_nonneg (⟪v, u₁⟫ - ⟪v₀, u₁⟫), abs_nonneg ⟪n2₀, J₁⟫]
        have ha2 : |⟪v, u₁⟫ * (⟪S.n2Vec θ t b, J₁⟫ - ⟪n2₀, J₁⟫)| ≤ 4 * M_v * θ := by
          rw [abs_mul]; nlinarith only [hvu_b, h2J, abs_nonneg ⟪v, u₁⟫, abs_nonneg (⟪S.n2Vec θ t b, J₁⟫ - ⟪n2₀, J₁⟫)]
        have ha3 : |(⟪v, J₁⟫ - ⟪v₀, J₁⟫) * ⟪n2₀, u₁⟫| ≤ 2 * E_v * θ := by
          rw [abs_mul]; nlinarith only [hvJ_e, h2u_bd, abs_nonneg (⟪v, J₁⟫ - ⟪v₀, J₁⟫), abs_nonneg ⟪n2₀, u₁⟫]
        have ha4 : |⟪v, J₁⟫ * (⟪S.n2Vec θ t b, u₁⟫ - ⟪n2₀, u₁⟫)| ≤ 4 * M_v * θ := by
          rw [abs_mul]; nlinarith only [hvJ_b, h2u, abs_nonneg ⟪v, J₁⟫, abs_nonneg (⟪S.n2Vec θ t b, u₁⟫ - ⟪n2₀, u₁⟫)]
        have h_ab := abs_sub ((⟪v, u₁⟫ - ⟪v₀, u₁⟫) * ⟪n2₀, J₁⟫ + ⟪v, u₁⟫ * (⟪S.n2Vec θ t b, J₁⟫ - ⟪n2₀, J₁⟫))
          ((⟪v, J₁⟫ - ⟪v₀, J₁⟫) * ⟪n2₀, u₁⟫ + ⟪v, J₁⟫ * (⟪S.n2Vec θ t b, u₁⟫ - ⟪n2₀, u₁⟫))
        have h_a1 := abs_add_le ((⟪v, u₁⟫ - ⟪v₀, u₁⟫) * ⟪n2₀, J₁⟫) (⟪v, u₁⟫ * (⟪S.n2Vec θ t b, J₁⟫ - ⟪n2₀, J₁⟫))
        have h_a2 := abs_add_le ((⟪v, J₁⟫ - ⟪v₀, J₁⟫) * ⟪n2₀, u₁⟫) (⟪v, J₁⟫ * (⟪S.n2Vec θ t b, u₁⟫ - ⟪n2₀, u₁⟫))
        linarith only [h_ab, h_a1, h_a2, ha1, ha2, ha3, ha4]
      have hnum0_bd : |num0| ≤ 4 * M_v := by
        have ha1 : |⟪v₀, u₁⟫ * ⟪n2₀, J₁⟫| ≤ 2 * M_v := by
          rw [abs_mul]; nlinarith only [hv0u_b, h2J_bd, abs_nonneg ⟪v₀, u₁⟫, abs_nonneg ⟪n2₀, J₁⟫]
        have ha2 : |⟪v₀, J₁⟫ * ⟪n2₀, u₁⟫| ≤ 2 * M_v := by
          rw [abs_mul]; nlinarith only [hv0J_b, h2u_bd, abs_nonneg ⟪v₀, J₁⟫, abs_nonneg ⟪n2₀, u₁⟫]
        linarith only [abs_sub (⟪v₀, u₁⟫ * ⟪n2₀, J₁⟫) (⟪v₀, J₁⟫ * ⟪n2₀, u₁⟫), ha1, ha2]
      have hsp : S.c1Of θ t b v - num0 / D0 =
          (num - num0) / S.det2 θ t b + num0 * (D0 - S.det2 θ t b) / (S.det2 θ t b * D0) := by
        change num / S.det2 θ t b - num0 / D0 = _; field_simp [hdet_pos.ne', hD0_pos.ne']; ring
      rw [hsp]
      have ht1 : |(num - num0) / S.det2 θ t b| ≤ (8 * E_v + 16 * M_v) / D0 * θ := by
        rw [abs_div, abs_of_pos hdet_pos, div_le_iff₀ hdet_pos]
        have h1 : (4 * E_v + 8 * M_v) * θ = (8 * E_v + 16 * M_v) / D0 * θ * (D0 / 2) := by
          field_simp [hD0_pos.ne']; ring
        have h2 : 0 ≤ (8 * E_v + 16 * M_v) / D0 * θ := by positivity
        nlinarith only [hnum_err, h1, h2, hdet_ge]
      have ht2 : |num0 * (D0 - S.det2 θ t b) / (S.det2 θ t b * D0)| ≤ 256 * M_v / D0 ^ 2 * θ := by
        rw [abs_div, abs_mul, abs_of_pos (mul_pos hdet_pos hD0_pos), div_le_iff₀ (mul_pos hdet_pos hD0_pos)]
        have hd_abs : |D0 - S.det2 θ t b| ≤ 32 * θ := by rwa [abs_sub_comm]
        have hm1 : |num0| * |D0 - S.det2 θ t b| ≤ 128 * M_v * θ := by
          have := mul_le_mul hnum0_bd hd_abs (abs_nonneg _) (by linarith only [hMv])
          linarith only [this]
        have hm2 : 128 * M_v * θ = 256 * M_v / D0 ^ 2 * θ * ((D0 / 2) * D0) := by
          field_simp [hD0_pos.ne']; ring
        have hnn : 0 ≤ 256 * M_v / D0 ^ 2 * θ := by positivity
        have hdd : (D0 / 2) * D0 ≤ S.det2 θ t b * D0 := mul_le_mul_of_nonneg_right hdet_ge hD0_pos.le
        nlinarith only [hm1, hm2, hnn, hdd]
      have htr := abs_add_le ((num - num0) / S.det2 θ t b) (num0 * (D0 - S.det2 θ t b) / (S.det2 θ t b * D0))
      linarith only [htr, ht1, ht2]
    -- 1. Slope vector `c1_s` bound:
    obtain ⟨hs_ge, hwd_err⟩ := S.sTheta_bounds hθ0 hθ16 ht b
    have hs_pos : 0 < S.sTheta θ t b := by linarith only [hθ0, hs_ge]
    set vs := (1 / S.sTheta θ t b) • S.wDiff θ t b
    have hvs_bd : ‖vs‖ ≤ 2 := by
      have h1 : ‖vs + J₁‖ ≤ 2 * θ := by simpa [sub_neg_eq_add] using hwd_err
      have h2 := norm_sub_le (vs + J₁) J₁
      rw [add_sub_cancel_right, hJ₁] at h2
      linarith only [h1, h2, hθ16]
    have hc1_s_raw := hc1_lip vs (-J₁) 2 2 (by norm_num) (by norm_num) hvs_bd (by rw [norm_neg, hJ₁]; norm_num) hwd_err
    have hnum0_s : (⟪-J₁, u₁⟫ * ⟪n2₀, J₁⟫ - ⟪-J₁, J₁⟫ * ⟪n2₀, u₁⟫) / D0 = 1 / (4 * S.bVal * S.cVal) := by
      rw [inner_neg_left, inner_neg_left, real_inner_comm u₁ J₁, (S.uBase_ortho _).2.2, (S.uBase_ortho _).2.1, hd2u]
      unfold D0; field_simp [hb.ne', hc.ne']; ring
    dsimp only at hc1_s_raw
    rw [hnum0_s] at hc1_s_raw
    have hc1_s_err : |S.c1Of θ t b vs - 1 / (4 * S.bVal * S.cVal)| ≤ C_s * θ := by
      have : (8 * 2 + 16 * 2) / D0 + 256 * 2 / D0 ^ 2 = C_s := by unfold C_s; ring
      rwa [this] at hc1_s_raw
    -- 2. Base vector `c1_b` bound and exact limit `⟪X1_0, u₁⟫` for `n₀ = 3` and `n₀ = 4`!
    let X0 := (-2 * S.hVal) • S.eSw s
    let Xe := (-2 * S.hVal) • S.eSw (s + S.baseSides b)
    have hX0_n : ‖X0‖ = 2 * S.hVal := by
      unfold X0; rw [norm_smul, S.eSw_norm, mul_one, Real.norm_eq_abs,
        show (-2 : ℝ) * S.hVal = -(2 * S.hVal) by ring, abs_neg, abs_of_pos (by linarith only [hh])]
    have hXe_n : ‖Xe‖ = 2 * S.hVal := by
      unfold Xe; rw [norm_smul, S.eSw_norm, mul_one, Real.norm_eq_abs,
        show (-2 : ℝ) * S.hVal = -(2 * S.hVal) by ring, abs_neg, abs_of_pos (by linarith only [hh])]
    have hv_b_bd : ‖X0 - Xe‖ ≤ 4 * S.hVal := by
      calc ‖X0 - Xe‖ ≤ ‖X0‖ + ‖Xe‖ := norm_sub_le _ _
      _ = 4 * S.hVal := by rw [hX0_n, hXe_n]; ring
    have hc1_b_raw := hc1_lip (X0 - Xe) (X0 - Xe) (4 * S.hVal) 0 (by positivity) le_rfl hv_b_bd hv_b_bd (by rw [sub_self, norm_zero, zero_mul])
    set c1_b0 := (⟪X0 - Xe, u₁⟫ * ⟪n2₀, J₁⟫ - ⟪X0 - Xe, J₁⟫ * ⟪n2₀, u₁⟫) / D0
    have hc1_b_err : |S.c1Of θ t b (X0 - Xe) - c1_b0| ≤ C_b * θ := by
      have : (8 * 0 + 16 * (4 * S.hVal)) / D0 + 256 * (4 * S.hVal) / D0 ^ 2 = C_b := by unfold C_b; ring
      rwa [this] at hc1_b_raw
    have h2hc : 2 * S.hVal * S.cVal = S.kVal := by unfold hVal kVal; field_simp [hc.ne']; ring
    have hesw := S.eSw_dots s
    have hb_lim : |c1_b0| ≤ 2 / S.cVal ^ 2 ∧
        -S.kVal < ⟪X0 - c1_b0 • n1₀, u₁⟫ ∧ ⟪X0 - c1_b0 • n1₀, u₁⟫ ≤ -m_rad := by
      have hn0_cases : S.baseSides b = 3 ∨ S.baseSides b = 4 := by omega
      rcases hn0_cases with hn3 | hn4
      · have hXe3 : Xe = (-2 * S.hVal) • S.eSw (s + 3) := by simp only [Xe, hn3]
        have hvu : ⟪X0 - Xe, u₁⟫ = 0 := by
          rw [hXe3, inner_sub_left, real_inner_smul_left, real_inner_smul_left, hesw.2.2.2.2.1, hesw.2.2.2.2.2.2.1]; ring
        have hvJ : ⟪X0 - Xe, J₁⟫ = 4 * S.hVal * Real.sin (3 * S.β) := by
          rw [hXe3, inner_sub_left, real_inner_smul_left, real_inner_smul_left, hesw.2.2.2.2.2.1, hesw.2.2.2.2.2.2.2.1]; ring
        have hc1_eq : c1_b0 = -(2 * S.bVal * Real.sin (3 * S.β) / S.cVal ^ 2) := by
          simp only [c1_b0, hvu, hvJ, hd2u]; unfold D0 hVal; field_simp [hb.ne', hc.ne']; ring
        have hdot_eq : ⟪X0 - c1_b0 • n1₀, u₁⟫ = -S.kVal * (Real.cos (2 * S.β) / S.cVal ^ 2) := by
          rw [inner_sub_left, real_inner_smul_left, real_inner_smul_left, hesw.2.2.2.2.1, hd1u, hc1_eq]
          have hcos2 : S.cVal * Real.cos (3 * S.β) + S.bVal * Real.sin (3 * S.β) = Real.cos (2 * S.β) := by
            have h := Real.cos_sub (3 * S.β) S.β
            rw [show 3 * S.β - S.β = 2 * S.β by ring] at h
            unfold cVal bVal; linarith only [h]
          unfold hVal kVal
          have he : -2 * (2 * S.bVal ^ 2 / S.cVal) * Real.cos (3 * S.β) -
              -(2 * S.bVal * Real.sin (3 * S.β) / S.cVal ^ 2) * -(2 * S.bVal ^ 2) =
              -(4 * S.bVal ^ 2) * ((S.cVal * Real.cos (3 * S.β) + S.bVal * Real.sin (3 * S.β)) / S.cVal ^ 2) := by
            field_simp [hc.ne']; ring
          rw [he, hcos2]
        refine ⟨?_, ?_, ?_⟩
        · rw [hc1_eq, abs_neg, abs_div, abs_mul, abs_mul, abs_of_pos two_pos, abs_of_pos hb,
            abs_of_pos (sq_pos_of_pos hc), div_le_div_iff_of_pos_right (sq_pos_of_pos hc)]
          have hs1 : S.bVal ≤ 1 := Real.sin_le_one S.β
          have hs3 : |Real.sin (3 * S.β)| ≤ 1 := Real.abs_sin_le_one _
          nlinarith only [hb, hs1, hs3, abs_nonneg (Real.sin (3 * S.β))]
        · rw [hdot_eq]; nlinarith only [hk, hc2_lt]
        · rw [hdot_eq]; linarith only [min_le_left (S.kVal * (Real.cos (2 * S.β) / S.cVal ^ 2)) (2 * S.hVal * Real.cos (3 * S.β))]
      · have hXe4 : Xe = (-2 * S.hVal) • S.eSw (s + 4) := by simp only [Xe, hn4]
        have hvu : ⟪X0 - Xe, u₁⟫ = -2 * S.hVal * (Real.cos (3 * S.β) - Real.cos (5 * S.β)) := by
          rw [hXe4, inner_sub_left, real_inner_smul_left, real_inner_smul_left, hesw.2.2.2.2.1, hesw.2.2.2.2.2.2.2.2.1]; ring
        have hvJ : ⟪X0 - Xe, J₁⟫ = 2 * S.hVal * (Real.sin (3 * S.β) + Real.sin (5 * S.β)) := by
          rw [hXe4, inner_sub_left, real_inner_smul_left, real_inner_smul_left, hesw.2.2.2.2.2.1, hesw.2.2.2.2.2.2.2.2.2]; ring
        have hc1_eq : c1_b0 = 0 := by
          simp only [c1_b0, hvu, hvJ, hd2u, hd2J]
          have htrig : S.cVal * (Real.cos (3 * S.β) - Real.cos (5 * S.β)) -
              S.bVal * (Real.sin (3 * S.β) + Real.sin (5 * S.β)) = 0 := by
            have h1 := Real.cos_add (3 * S.β) S.β
            have h2 := Real.cos_sub (5 * S.β) S.β
            rw [show 3 * S.β + S.β = 4 * S.β by ring] at h1
            rw [show 5 * S.β - S.β = 4 * S.β by ring] at h2
            unfold cVal bVal; linarith only [h1, h2]
          have hnum : -2 * S.hVal * (Real.cos (3 * S.β) - Real.cos (5 * S.β)) * -(2 * S.bVal * S.cVal) -
              2 * S.hVal * (Real.sin (3 * S.β) + Real.sin (5 * S.β)) * (2 * S.bVal ^ 2) =
              4 * S.hVal * S.bVal * (S.cVal * (Real.cos (3 * S.β) - Real.cos (5 * S.β)) -
                S.bVal * (Real.sin (3 * S.β) + Real.sin (5 * S.β))) := by ring
          rw [hnum, htrig, mul_zero, zero_div]
        have hdot_eq : ⟪X0 - c1_b0 • n1₀, u₁⟫ = -(2 * S.hVal * Real.cos (3 * S.β)) := by
          rw [hc1_eq, zero_smul, sub_zero, real_inner_smul_left, hesw.2.2.2.2.1]; ring
        refine ⟨by rw [hc1_eq, abs_zero]; positivity, ?_, ?_⟩
        · rw [hdot_eq]; nlinarith only [hh, hc3_lt, h2hc]
        · rw [hdot_eq]; linarith only [min_le_right (S.kVal * (Real.cos (2 * S.β) / S.cVal ^ 2)) (2 * S.hVal * Real.cos (3 * S.β))]
    -- 3. Per-edge bounds on replacement edges `1 ≤ k ≤ repCount b`:
    have hrep_edge (k : Fin (S.countEdge b)) (hk1 : 1 ≤ k.val) (hkr : k.val ≤ S.repCount b) :
        S.rVal / 4 ≤ ⟪S.slopeVec θ t ⟨b, k⟩, S.vel θ t ⟨b, k⟩⟫ ∧
        ⟪S.baseVec θ t ⟨b, k⟩, S.vel θ t ⟨b, k⟩⟫ < 0 ∧
        -(5 / 4 * S.kVal) ≤ ⟪S.baseVec θ t ⟨b, k⟩, S.vel θ t ⟨b, k⟩⟫ := by
      have hv_err : ‖S.vel θ t ⟨b, k⟩ - u₁‖ ≤ 4 * θ := by
        have h := S.vel_approx hθ0 hθ16 ht ⟨b, k⟩
        unfold edgeSide at h; dsimp only at h
        simp only [show k.val ≠ 0 by omega, hkr, ↓reduceIte] at h; exact h
      have hv_u := S.vel_unit hθ0 hθ16 ht ⟨b, k⟩
      have hvf_err : ‖S.vFirst θ t b - u₁‖ ≤ 4 * θ := by
        have h := S.vel_approx hθ0 hθ16 ht ⟨b, ⟨1, by have := S.countEdge_ge4 b; omega⟩⟩
        unfold edgeSide at h; dsimp only at h
        simp only [one_ne_zero, show 1 ≤ S.repCount b by omega, ↓reduceIte] at h; exact h
      have hn1_dot_err : |⟪S.n1Vec θ t b, S.vel θ t ⟨b, k⟩⟫ - ⟪n1₀, u₁⟫| ≤ 12 * θ := by
        have hsp : ⟪S.n1Vec θ t b, S.vel θ t ⟨b, k⟩⟫ - ⟪n1₀, u₁⟫ =
            ⟪S.n1Vec θ t b - n1₀, S.vel θ t ⟨b, k⟩⟫ + ⟪n1₀, S.vel θ t ⟨b, k⟩ - u₁⟫ := by
          simp only [inner_sub_left, inner_sub_right]; ring
        rw [hsp]
        have ha1 : |⟪S.n1Vec θ t b - n1₀, S.vel θ t ⟨b, k⟩⟫| ≤ 4 * θ := by
          calc _ ≤ ‖S.n1Vec θ t b - n1₀‖ * ‖S.vel θ t ⟨b, k⟩‖ := abs_real_inner_le_norm _ _
            _ = ‖S.n1Vec θ t b - n1₀‖ := by rw [hv_u, mul_one]
            _ ≤ 4 * θ := hn1_err
        have ha2 : |⟪n1₀, S.vel θ t ⟨b, k⟩ - u₁⟫| ≤ 8 * θ := by
          calc _ ≤ ‖n1₀‖ * ‖S.vel θ t ⟨b, k⟩ - u₁‖ := abs_real_inner_le_norm _ _
          _ ≤ 2 * (4 * θ) := mul_le_mul hn1₀_le hv_err (norm_nonneg _) (by norm_num)
          _ = 8 * θ := by ring
        linarith only [abs_add_le ⟪S.n1Vec θ t b - n1₀, S.vel θ t ⟨b, k⟩⟫ ⟪n1₀, S.vel θ t ⟨b, k⟩ - u₁⟫, ha1, ha2]
      have hn1_v_bd : |⟪S.n1Vec θ t b, S.vel θ t ⟨b, k⟩⟫| ≤ 2 := by
        calc _ ≤ ‖S.n1Vec θ t b‖ * ‖S.vel θ t ⟨b, k⟩‖ := abs_real_inner_le_norm _ _
          _ = ‖S.n1Vec θ t b‖ := by rw [hv_u, mul_one]
          _ ≤ 2 := hn1_le
      -- (a) `slopeVec` dot product:
      have hsl_ge : S.rVal / 4 ≤ ⟪S.slopeVec θ t ⟨b, k⟩, S.vel θ t ⟨b, k⟩⟫ := by
        unfold slopeVec; dsimp only; simp only [show k.val ≠ 0 by omega, hkr, ↓reduceIte]
        rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
        -- Term 2: `|(1/sTheta) * ⟪vFirst - vel, vel⟫| ≤ 32 θ`!
        have ht2 : |(1 / S.sTheta θ t b) * ⟪S.vFirst θ t b - S.vel θ t ⟨b, k⟩, S.vel θ t ⟨b, k⟩⟫| ≤ 32 * θ := by
          have hnorm_diff : ‖S.vFirst θ t b - S.vel θ t ⟨b, k⟩‖ ≤ 8 * θ := by
            have htr : S.vFirst θ t b - S.vel θ t ⟨b, k⟩ = (S.vFirst θ t b - u₁) - (S.vel θ t ⟨b, k⟩ - u₁) := by abel
            rw [htr]
            calc _ ≤ ‖S.vFirst θ t b - u₁‖ + ‖S.vel θ t ⟨b, k⟩ - u₁‖ := norm_sub_le _ _
              _ ≤ 4 * θ + 4 * θ := add_le_add hvf_err hv_err
              _ = 8 * θ := by ring
          have hid : ⟪S.vFirst θ t b - S.vel θ t ⟨b, k⟩, S.vel θ t ⟨b, k⟩⟫ =
              -(‖S.vFirst θ t b - S.vel θ t ⟨b, k⟩‖ ^ 2 / 2) := by
            have hv1_u : ‖S.vFirst θ t b‖ = 1 := S.vel_unit hθ0 hθ16 ht _
            rw [norm_sub_sq_real, hv1_u, hv_u, inner_sub_left, real_inner_self_eq_norm_sq, hv_u]
            ring
          rw [hid, abs_mul, abs_neg, abs_of_pos (one_div_pos.mpr hs_pos), abs_of_nonneg (by positivity)]
          rw [one_div_mul_eq_div, div_le_iff₀ hs_pos]
          have hsq : ‖S.vFirst θ t b - S.vel θ t ⟨b, k⟩‖ ^ 2 ≤ 64 * θ ^ 2 := by
            nlinarith only [hnorm_diff, norm_nonneg (S.vFirst θ t b - S.vel θ t ⟨b, k⟩), hθ0]
          nlinarith only [hsq, hs_ge, hθ0]
        -- Term 1: `(-c1_s) * ⟪n1Vec, vel⟫` vs `S.rVal / 2`!
        have hlim1 : -(1 / (4 * S.bVal * S.cVal)) * ⟪n1₀, u₁⟫ = S.rVal / 2 := by
          rw [hd1u]; unfold rVal; field_simp [hb.ne', hc.ne']; ring
        have ht1 : |(-S.c1Of θ t b vs) * ⟪S.n1Vec θ t b, S.vel θ t ⟨b, k⟩⟫ - S.rVal / 2| ≤
            (2 * C_s + 3 / (S.bVal * S.cVal)) * θ := by
          rw [← hlim1]
          have hsp : (-S.c1Of θ t b vs) * ⟪S.n1Vec θ t b, S.vel θ t ⟨b, k⟩⟫ -
              -(1 / (4 * S.bVal * S.cVal)) * ⟪n1₀, u₁⟫ =
              -(S.c1Of θ t b vs - 1 / (4 * S.bVal * S.cVal)) * ⟪S.n1Vec θ t b, S.vel θ t ⟨b, k⟩⟫ -
              (1 / (4 * S.bVal * S.cVal)) * (⟪S.n1Vec θ t b, S.vel θ t ⟨b, k⟩⟫ - ⟪n1₀, u₁⟫) := by ring
          rw [hsp]
          have ha1 : |-(S.c1Of θ t b vs - 1 / (4 * S.bVal * S.cVal)) * ⟪S.n1Vec θ t b, S.vel θ t ⟨b, k⟩⟫| ≤ 2 * C_s * θ := by
            rw [abs_mul, abs_neg]; nlinarith only [hc1_s_err, hn1_v_bd, abs_nonneg (S.c1Of θ t b vs - 1 / (4 * S.bVal * S.cVal)), abs_nonneg ⟪S.n1Vec θ t b, S.vel θ t ⟨b, k⟩⟫]
          have ha2 : |(1 / (4 * S.bVal * S.cVal)) * (⟪S.n1Vec θ t b, S.vel θ t ⟨b, k⟩⟫ - ⟪n1₀, u₁⟫)| ≤ 3 / (S.bVal * S.cVal) * θ := by
            rw [abs_mul, abs_of_pos (by positivity)]
            have hm := mul_le_mul_of_nonneg_left hn1_dot_err (show 0 ≤ 1 / (4 * S.bVal * S.cVal) by positivity)
            have heq : 1 / (4 * S.bVal * S.cVal) * (12 * θ) = 3 / (S.bVal * S.cVal) * θ := by field_simp [hb.ne', hc.ne']; ring
            linarith only [hm, heq]
          linarith only [abs_sub (-(S.c1Of θ t b vs - 1 / (4 * S.bVal * S.cVal)) * ⟪S.n1Vec θ t b, S.vel θ t ⟨b, k⟩⟫)
            ((1 / (4 * S.bVal * S.cVal)) * (⟪S.n1Vec θ t b, S.vel θ t ⟨b, k⟩⟫ - ⟪n1₀, u₁⟫)), ha1, ha2]
        have hmargin : C_sl_tot * θ < S.rVal / 4 := by
          have := (lt_div_iff₀ (show 0 < 4 * C_sl_tot by positivity)).mp hθ_sl
          linarith only [this]
        have hcsum : (2 * C_s + 3 / (S.bVal * S.cVal)) * θ + 32 * θ = C_sl_tot * θ := by unfold C_sl_tot; ring
        linarith only [(abs_le.mp ht1).1, (abs_le.mp ht2).1, hmargin, hcsum]
      -- (b) `baseVec` dot product:
      have hb_err : |⟪S.baseVec θ t ⟨b, k⟩, S.vel θ t ⟨b, k⟩⟫ - ⟪X0 - c1_b0 • n1₀, u₁⟫| ≤ C_rad_tot * θ := by
        unfold baseVec; dsimp only; simp only [show k.val ≠ 0 by omega, hkr, ↓reduceIte]
        have hsp : ⟪X0 - S.c1Of θ t b (X0 - Xe) • S.n1Vec θ t b, S.vel θ t ⟨b, k⟩⟫ - ⟪X0 - c1_b0 • n1₀, u₁⟫ =
            ⟪X0, S.vel θ t ⟨b, k⟩ - u₁⟫ -
            (S.c1Of θ t b (X0 - Xe) - c1_b0) * ⟪S.n1Vec θ t b, S.vel θ t ⟨b, k⟩⟫ -
            c1_b0 * (⟪S.n1Vec θ t b, S.vel θ t ⟨b, k⟩⟫ - ⟪n1₀, u₁⟫) := by
          simp only [inner_sub_left, inner_sub_right, real_inner_smul_left]; ring
        rw [hsp]
        have ha1 : |⟪X0, S.vel θ t ⟨b, k⟩ - u₁⟫| ≤ 8 * S.hVal * θ := by
          calc _ ≤ ‖X0‖ * ‖S.vel θ t ⟨b, k⟩ - u₁‖ := abs_real_inner_le_norm _ _
          _ ≤ (2 * S.hVal) * (4 * θ) := by rw [hX0_n]; exact mul_le_mul_of_nonneg_left hv_err (by linarith only [hh])
          _ = 8 * S.hVal * θ := by ring
        have ha2 : |(S.c1Of θ t b (X0 - Xe) - c1_b0) * ⟪S.n1Vec θ t b, S.vel θ t ⟨b, k⟩⟫| ≤ 2 * C_b * θ := by
          rw [abs_mul]; nlinarith only [hc1_b_err, hn1_v_bd, abs_nonneg (S.c1Of θ t b (X0 - Xe) - c1_b0), abs_nonneg ⟪S.n1Vec θ t b, S.vel θ t ⟨b, k⟩⟫]
        have ha3 : |c1_b0 * (⟪S.n1Vec θ t b, S.vel θ t ⟨b, k⟩⟫ - ⟪n1₀, u₁⟫)| ≤ 24 / S.cVal ^ 2 * θ := by
          rw [abs_mul]
          have hm := mul_le_mul hb_lim.1 hn1_dot_err (abs_nonneg _) (by positivity)
          have heq : 2 / S.cVal ^ 2 * (12 * θ) = 24 / S.cVal ^ 2 * θ := by ring
          linarith only [hm, heq]
        have htri1 := abs_sub (⟪X0, S.vel θ t ⟨b, k⟩ - u₁⟫ -
            (S.c1Of θ t b (X0 - Xe) - c1_b0) * ⟪S.n1Vec θ t b, S.vel θ t ⟨b, k⟩⟫)
          (c1_b0 * (⟪S.n1Vec θ t b, S.vel θ t ⟨b, k⟩⟫ - ⟪n1₀, u₁⟫))
        have htri2 := abs_sub ⟪X0, S.vel θ t ⟨b, k⟩ - u₁⟫
          ((S.c1Of θ t b (X0 - Xe) - c1_b0) * ⟪S.n1Vec θ t b, S.vel θ t ⟨b, k⟩⟫)
        have hcsum : 8 * S.hVal * θ + 2 * C_b * θ + 24 / S.cVal ^ 2 * θ = C_rad_tot * θ := by unfold C_rad_tot; ring
        linarith only [htri1, htri2, ha1, ha2, ha3, hcsum]
      have hrm : C_rad_tot * θ < min m_rad (S.kVal / 4) / 2 := by
        have := (lt_div_iff₀ (show 0 < 2 * C_rad_tot by positivity)).mp hθ_rad
        linarith only [this]
      refine ⟨hsl_ge, ?_, ?_⟩
      · linarith only [(abs_le.mp hb_err).2, hb_lim.2.2, hrm, min_le_left m_rad (S.kVal / 4), hm_rad_pos]
      · linarith only [(abs_le.mp hb_err).1, hb_lim.2.1, hrm, min_le_right m_rad (S.kVal / 4), hk]
    -- 4. Sum `slopeInt` and `baseInt` over `k : Fin (countEdge b)`:
    have ⟨hsum_ge1, hsum_le87⟩ := S.repLocalLen_sum_le_eight_sevenths hθ0 hθ16 ht b
    have hrep_len_sum : ∑ k ∈ Finset.univ.filter (fun k : Fin (S.countEdge b) => 1 ≤ k.val ∧ k.val ≤ S.repCount b),
        S.len θ t ⟨b, k⟩ = ∑ r : Fin (S.repCount b), S.repLocalLen b θ t r := by
      refine Finset.sum_bij (fun k hk => ⟨k.val - 1, by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk; omega⟩) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro k₁ hk₁ k₂ hk₂ heq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk₁ hk₂
        have := congrArg Fin.val heq; dsimp only at this; exact Fin.ext (by omega)
      · intro r _
        refine ⟨⟨r.val + 1, by have := r.isLt; omega⟩, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and]; have := r.isLt; omega
        · ext; dsimp only; omega
      · intro k hk
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
        unfold len; dsimp only; simp only [show k.val ≠ 0 by omega, hk.2, ↓reduceDIte]
    have hsi_pos : 0 < S.slopeInt θ t b := by
      let F := Finset.univ.filter (fun k : Fin (S.countEdge b) => 1 ≤ k.val ∧ k.val ≤ S.repCount b)
      have hsplit : S.slopeInt θ t b =
          ∑ k ∈ F, S.len θ t ⟨b, k⟩ * ⟪S.slopeVec θ t ⟨b, k⟩, S.vel θ t ⟨b, k⟩⟫ := by
        unfold slopeInt
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin (S.countEdge b) => 1 ≤ k.val ∧ k.val ≤ S.repCount b)]
        have hzero : ∑ k ∈ Finset.univ.filter (fun k : Fin (S.countEdge b) => ¬ (1 ≤ k.val ∧ k.val ≤ S.repCount b)),
            S.len θ t ⟨b, k⟩ * ⟪S.slopeVec θ t ⟨b, k⟩, S.vel θ t ⟨b, k⟩⟫ = 0 := by
          apply Finset.sum_eq_zero; intro k hk
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and_or, not_le] at hk
          unfold slopeVec; dsimp only
          rcases hk with h0 | hgt
          · simp only [show k.val = 0 by omega, ↓reduceIte, inner_zero_left, mul_zero]
          · simp only [show k.val ≠ 0 by omega, show ¬ k.val ≤ S.repCount b by omega, ↓reduceIte, inner_zero_left, mul_zero]
        rw [hzero, add_zero]
      rw [hsplit]
      have hge : (S.rVal / 4) * ∑ k ∈ F, S.len θ t ⟨b, k⟩ ≤
          ∑ k ∈ F, S.len θ t ⟨b, k⟩ * ⟪S.slopeVec θ t ⟨b, k⟩, S.vel θ t ⟨b, k⟩⟫ := by
        rw [Finset.mul_sum]; apply Finset.sum_le_sum; intro k hk
        simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at hk
        have hlp := S.len_pos hθ0 hθ16 ht ⟨b, k⟩
        have hsl := (hrep_edge k hk.1 hk.2).1
        nlinarith only [hlp, hsl]
      rw [hrep_len_sum] at hge
      nlinarith only [hge, hsum_ge1, hr]
    have hbi_ge : -(5 * S.kVal) ≤ S.baseInt θ t b := by
      let F := Finset.univ.filter (fun k : Fin (S.countEdge b) => 1 ≤ k.val ∧ k.val ≤ S.repCount b)
      unfold baseInt
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin (S.countEdge b) => 1 ≤ k.val ∧ k.val ≤ S.repCount b)]
      have hrep_bd : -(3 / 2 * S.kVal) ≤ ∑ k ∈ F, S.len θ t ⟨b, k⟩ * ⟪S.baseVec θ t ⟨b, k⟩, S.vel θ t ⟨b, k⟩⟫ := by
        have hge : -(5 / 4 * S.kVal) * ∑ k ∈ F, S.len θ t ⟨b, k⟩ ≤
            ∑ k ∈ F, S.len θ t ⟨b, k⟩ * ⟪S.baseVec θ t ⟨b, k⟩, S.vel θ t ⟨b, k⟩⟫ := by
          rw [Finset.mul_sum]; apply Finset.sum_le_sum; intro k hk
          simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at hk
          have hlp := S.len_pos hθ0 hθ16 ht ⟨b, k⟩
          have hbv := (hrep_edge k hk.1 hk.2).2.2
          nlinarith only [hlp, hbv]
        rw [hrep_len_sum] at hge
        nlinarith only [hge, hsum_le87, hk]
      have hout_bd : -(3 * S.kVal) ≤
          ∑ k ∈ Finset.univ.filter (fun k : Fin (S.countEdge b) => ¬ (1 ≤ k.val ∧ k.val ≤ S.repCount b)),
            S.len θ t ⟨b, k⟩ * ⟪S.baseVec θ t ⟨b, k⟩, S.vel θ t ⟨b, k⟩⟫ := by
        have hterm_ge (k : Fin (S.countEdge b)) (hk' : ¬ (1 ≤ k.val ∧ k.val ≤ S.repCount b)) :
            -S.kVal ≤ S.len θ t ⟨b, k⟩ * ⟪S.baseVec θ t ⟨b, k⟩, S.vel θ t ⟨b, k⟩⟫ := by
          by_cases hk0 : k.val = 0
          · unfold len baseVec vel; dsimp only; simp only [hk0, ↓reduceDIte, ↓reduceIte, one_mul]
            rw [hesw.1]
          · have hgt : ¬ k.val ≤ S.repCount b := by omega
            unfold len baseVec vel; dsimp only; simp only [hk0, hgt, ↓reduceDIte, ↓reduceIte, one_mul]
            have hn0_cases : S.baseSides b = 3 ∨ S.baseSides b = 4 := by omega
            rcases hn0_cases with hn3 | hn4
            · have hk_eq : k.val = S.repCount b + 1 := by omega
              rw [hn3, show S.baseStart b + 1 + (k.val - S.repCount b) = S.baseStart b + 2 by omega, hesw.2.1]
            · have hk_c : k.val = S.repCount b + 1 ∨ k.val = S.repCount b + 2 := by omega
              rcases hk_c with hk1' | hk2'
              · rw [hn4, show S.baseStart b + 1 + (k.val - S.repCount b) = S.baseStart b + 2 by omega, hesw.2.2.2.1]
                nlinarith only [hh, hc3_lt, h2hc]
              · rw [hn4, show S.baseStart b + 1 + (k.val - S.repCount b) = S.baseStart b + 3 by omega, hesw.2.2.1]
        have hcard : (Finset.univ.filter (fun k : Fin (S.countEdge b) => ¬ (1 ≤ k.val ∧ k.val ≤ S.repCount b))).card ≤ 3 := by
          have hsub : Finset.univ.filter (fun k : Fin (S.countEdge b) => ¬ (1 ≤ k.val ∧ k.val ≤ S.repCount b)) ⊆
              ({⟨0, by omega⟩, ⟨S.repCount b + 1, by omega⟩, ⟨S.countEdge b - 1, by omega⟩} : Finset (Fin (S.countEdge b))) := by
            intro k hk'
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] at hk' ⊢
            have := k.isLt; omega
          exact (Finset.card_le_card hsub).trans (by exact Finset.card_le_three)
        have hsum_ge : ∑ k ∈ Finset.univ.filter (fun k : Fin (S.countEdge b) => ¬ (1 ≤ k.val ∧ k.val ≤ S.repCount b)),
            (-S.kVal) ≤ ∑ k ∈ Finset.univ.filter (fun k : Fin (S.countEdge b) => ¬ (1 ≤ k.val ∧ k.val ≤ S.repCount b)),
            S.len θ t ⟨b, k⟩ * ⟪S.baseVec θ t ⟨b, k⟩, S.vel θ t ⟨b, k⟩⟫ :=
          Finset.sum_le_sum fun k hk' => hterm_ge k (Finset.mem_filter.mp hk').2
        rw [Finset.sum_const, nsmul_eq_mul] at hsum_ge
        have hcr : ((Finset.univ.filter (fun k : Fin (S.countEdge b) => ¬ (1 ≤ k.val ∧ k.val ≤ S.repCount b))).card : ℝ) ≤ 3 := by
          exact_mod_cast hcard
        nlinarith only [hsum_ge, hcr, hk]
      linarith only [hrep_bd, hout_bd, hk]
    exact ⟨hdet_pos, hs_pos, hsi_pos, fun k hk1 hkr => ⟨by linarith only [(hrep_edge k hk1 hkr).1, hr], (hrep_edge k hk1 hkr).2.1⟩, hbi_ge⟩
  refine ⟨hθ16, fun b => ⟨(hblock b).1, (hblock b).2.1, (hblock b).2.2.1⟩, fun a l => ?_⟩
  rcases a with ⟨b, k⟩
  obtain ⟨_, _, hsi_pos, hrep, hbi_ge⟩ := hblock b
  have hrc := S.repCount_ge2 b; have hbs := S.baseSides_ge3 b; have hbs4 := S.baseSides_le4 b
  have hce : S.countEdge b = S.repCount b + S.baseSides b - 1 := rfl
  have hesw := S.eSw_dots (S.baseStart b)
  by_cases hk0 : k.val = 0
  · unfold DVec baseVec slopeVec vel; dsimp only; simp only [hk0, ↓reduceDIte, ↓reduceIte, smul_zero, add_zero]
    rw [hesw.1]; linarith only [hk]
  · by_cases hkr : k.val ≤ S.repCount b
    · obtain ⟨hsl_pos, hbv_neg⟩ := hrep k (by omega) hkr
      have hα_neg : (-2 * S.aCoeff b l - S.baseInt θ t b) / S.slopeInt θ t b < 0 := by
        have hgt := S.two_aCoeff_gt_five_k b l
        exact div_neg_of_neg_of_pos (by linarith only [hgt, hbi_ge]) hsi_pos
      unfold DVec; dsimp only
      rw [inner_add_left, real_inner_smul_left]
      nlinarith only [hbv_neg, hα_neg, hsl_pos]
    · unfold DVec baseVec slopeVec vel; dsimp only
      simp only [hk0, hkr, ↓reduceDIte, ↓reduceIte, smul_zero, add_zero]
      have hn0_cases : S.baseSides b = 3 ∨ S.baseSides b = 4 := by omega
      rcases hn0_cases with hn3 | hn4
      · have hk_eq : k.val = S.repCount b + 1 := by omega
        rw [hn3, show S.baseStart b + 1 + (k.val - S.repCount b) = S.baseStart b + 2 by omega, hesw.2.1]; linarith only [hk]
      · have hk_c : k.val = S.repCount b + 1 ∨ k.val = S.repCount b + 2 := by omega
        rcases hk_c with hk1' | hk2'
        · rw [hn4, show S.baseStart b + 1 + (k.val - S.repCount b) = S.baseStart b + 2 by omega, hesw.2.2.2.1]
          nlinarith only [hh, hc3_pos]
        · rw [hn4, show S.baseStart b + 1 + (k.val - S.repCount b) = S.baseStart b + 3 by omega, hesw.2.2.1]; linarith only [hk]

/-! ### Section 7: Quartic Dual Patches and `Caps.Dual` -/

/-- Quartic covector patch vector `pVec a u` in local block coordinates `u : Fin m → ℝ`. -/
def patchVec (θ t : ℝ) (a : S.Edge) (u : Fin S.m → ℝ) : S.E :=
  S.vel θ t a +
  (2 * S.rVal) • (∑ l : Fin S.m, u l • S.frame θ t a l) +
  ((1 / 2 : ℝ)) • (∑ l : Fin S.m, (u l) ^ 2 • S.DVec θ t a l) +
  S.HWeight a.1 u • S.GVec θ t a

/-- Dual covector patch `q a : (Fin m → ℝ) → S.E →L[ℝ] ℝ`. -/
def patch (θ t : ℝ) (a : S.Edge) (u : Fin S.m → ℝ) : S.E →L[ℝ] ℝ :=
  innerSL ℝ (S.patchVec θ t a u)

lemma patch_smooth (θ t : ℝ) (a : S.Edge) : ContDiff ℝ ∞ (S.patch θ t a) := by
  have hp (l : Fin S.m) : ContDiff ℝ ∞ (fun u : Fin S.m → ℝ => u l) :=
    contDiff_apply ℝ (fun _ : Fin S.m => ℝ) l
  have h1 : ContDiff ℝ ∞ (fun u : Fin S.m → ℝ => ∑ l : Fin S.m, u l • S.frame θ t a l) :=
    ContDiff.sum fun l _ => (hp l).smul contDiff_const
  have h2 : ContDiff ℝ ∞ (fun u : Fin S.m → ℝ => ∑ l : Fin S.m, (u l) ^ 2 • S.DVec θ t a l) :=
    ContDiff.sum fun l _ => ((hp l).pow 2).smul contDiff_const
  have h3 : ContDiff ℝ ∞ (fun u : Fin S.m → ℝ => S.HWeight a.1 u • S.GVec θ t a) :=
    (S.HWeight_smooth a.1).smul contDiff_const
  have hvec : ContDiff ℝ ∞ (S.patchVec θ t a) :=
    ((contDiff_const.add (h1.const_smul (2 * S.rVal))).add
      (h2.const_smul ((1 / 2 : ℝ)))).add h3
  exact (innerSL ℝ : S.E →L[ℝ] S.E →L[ℝ] ℝ).contDiff.comp hvec

lemma patch_line (θ t : ℝ) (a : S.Edge) (u : Fin S.m → ℝ) (y : S.E) (s : ℝ) :
    S.patch θ t a (s • u) y = Blocks.quartic
      ⟪S.vel θ t a, y⟫
      (2 * S.rVal * ∑ l : Fin S.m, u l * ⟪S.frame θ t a l, y⟫)
      ((1 / 2) * ∑ l : Fin S.m, (u l) ^ 2 * ⟪S.DVec θ t a l, y⟫)
      (S.HCubic a.1 u * ⟪S.GVec θ t a, y⟫)
      (S.HQuartic a.1 u * ⟪S.GVec θ t a, y⟫) s := by
  simp only [patch, innerSL_apply_apply, patchVec, S.HWeight_scale, Blocks.quartic,
    inner_add_left, real_inner_smul_left, sum_inner, Pi.smul_apply, smul_eq_mul, mul_pow]
  have h1 : ∑ l : Fin S.m, s * u l * ⟪S.frame θ t a l, y⟫ =
      s * ∑ l : Fin S.m, u l * ⟪S.frame θ t a l, y⟫ := by
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro l _; ring
  have h2 : ∑ l : Fin S.m, s ^ 2 * u l ^ 2 * ⟪S.DVec θ t a l, y⟫ =
      s ^ 2 * ∑ l : Fin S.m, u l ^ 2 * ⟪S.DVec θ t a l, y⟫ := by
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro l _; ring
  rw [h1, h2]; ring

lemma patch_first (θ t : ℝ) (a : S.Edge) (u : Fin S.m → ℝ) (y : S.E) :
    fderiv ℝ (S.patch θ t a) 0 u y = 2 * S.rVal * ∑ l : Fin S.m, u l * ⟪S.frame θ t a l, y⟫ :=
  (Blocks.covector_jet (S.patch_smooth θ t a) (S.patch_line θ t a u y)).1

lemma patch_second (θ t : ℝ) (a : S.Edge) (u : Fin S.m → ℝ) :
    fderiv ℝ (fderiv ℝ (S.patch θ t a)) 0 u u (S.vel θ t a) =
      ∑ l : Fin S.m, (u l) ^ 2 * ⟪S.DVec θ t a l, S.vel θ t a⟫ := by
  rw [(Blocks.covector_jet (S.patch_smooth θ t a) (S.patch_line θ t a u (S.vel θ t a))).2]
  ring

/-- `Caps.Dual (vel a) (patch a)` holds for EVERY edge `a : S.Edge`! -/
theorem patch_dual {θ t : ℝ} (hθ0 : 0 < θ) (hθ : θ ≤ 1 / 16) (hθβ : 2 * θ < S.β) (ht : |t| ≤ 1 / 2)
    (hDneg : ∀ a : S.Edge, ∀ l : Fin S.m, ⟪S.DVec θ t a l, S.vel θ t a⟫ < 0)
    (a : S.Edge) :
    Caps.Dual (S.vel θ t a) (S.patch θ t a) := by
  have ⟨hvf, hff⟩ := S.frame_ortho hθ0 hθ hθβ ht a
  refine ⟨by simp, S.vel_unit hθ0 hθ ht a, Eventually.of_forall fun _ => (S.patch_smooth θ t a).contDiffAt,
    ?_, ?_, ?_, ?_⟩
  · simp [patch, patchVec, HWeight]; rfl
  · intro u
    rw [S.patch_first]
    have h0 : ∑ l : Fin S.m, u l * ⟪S.frame θ t a l, S.vel θ t a⟫ = 0 :=
      Finset.sum_eq_zero fun l _ => by rw [real_inner_comm, hvf l, mul_zero]
    rw [h0, mul_zero]
  · -- Full frame: if `⟪vel a, y⟫ = 0` and `∀ l, ⟪frame a l, y⟫ = 0`, then `y = 0`!
    intro y hy hfirst
    have hfy (l : Fin S.m) : ⟪S.frame θ t a l, y⟫ = 0 := by
      have hh := hfirst (Pi.single l (1 : ℝ) : Fin S.m → ℝ)
      rw [S.patch_first] at hh
      have hsum : ∑ l' : Fin S.m, (Pi.single l (1 : ℝ) : Fin S.m → ℝ) l' * ⟪S.frame θ t a l', y⟫ = ⟪S.frame θ t a l, y⟫ := by
        rw [Finset.sum_eq_single l]
        · simp
        · intro l' _ hne; simp [Pi.single_eq_of_ne hne]
        · intro h; exact absurd (Finset.mem_univ l) h
      rw [hsum] at hh
      have hr2 : 2 * S.rVal ≠ 0 := by have := S.rVal_pos; linarith
      exact (mul_eq_zero.mp hh).resolve_left hr2
    -- Orthonormal family of `m + 1 = finrank E` vectors spans `E`!
    let bvec : Fin (S.m + 1) → S.E := fun j =>
      if hj : j.val < S.m then S.frame θ t a ⟨j.val, hj⟩ else S.vel θ t a
    have hb_on : Orthonormal ℝ bvec := by
      rw [orthonormal_iff_ite]
      intro i j
      by_cases hi : i.val < S.m <;> by_cases hj : j.val < S.m
      · simp only [bvec, hi, hj, ↓reduceDIte, hff]
        by_cases hij : i = j
        · subst hij; simp
        · have hne : (⟨i.val, hi⟩ : Fin S.m) ≠ ⟨j.val, hj⟩ := fun h => hij (Fin.ext (congrArg (fun x : Fin S.m => x.val) h))
          simp [hij, hne]
      · simp only [bvec, hi, hj, ↓reduceDIte]
        have hne : i ≠ j := fun h => hj (h ▸ hi)
        simp only [real_inner_comm (S.vel θ t a), hvf, hne, ↓reduceIte]
      · simp only [bvec, hi, hj, ↓reduceDIte]
        have hne : i ≠ j := fun h => hi (h.symm ▸ hj)
        simp only [hvf, hne, ↓reduceIte]
      · have hieq : i = j := Fin.ext (by have := i.isLt; have := j.isLt; omega)
        subst hieq; simp only [bvec, hi, ↓reduceDIte, ↓reduceIte, real_inner_self_eq_norm_sq,
          S.vel_unit hθ0 hθ ht a, one_pow]
    have hby (j : Fin (S.m + 1)) : ⟪bvec j, y⟫ = 0 := by
      unfold bvec; split_ifs with hj
      · exact hfy ⟨j.val, hj⟩
      · exact hy
    have hcard : Fintype.card (Fin (S.m + 1)) = Module.finrank ℝ S.E := by
      simp [E, V]
    let B := basisOfLinearIndependentOfCardEqFinrank hb_on.linearIndependent hcard
    have hny : ⟪y, y⟫ = 0 := by
      have h1 : ⟪∑ j, B.repr y j • B j, y⟫ = 0 := by
        rw [sum_inner]
        exact Finset.sum_eq_zero fun j _ => by
          rw [real_inner_smul_left]
          have hBj : B j = bvec j := by simp [B]
          rw [hBj, hby j, mul_zero]
      rwa [B.sum_repr y] at h1
    exact inner_self_eq_zero.mp hny
  · intro u hu
    rw [S.patch_second]
    obtain ⟨l₀, hl₀⟩ := Function.ne_iff.mp hu
    have hneg_sum : 0 < ∑ l : Fin S.m, -((u l) ^ 2 * ⟪S.DVec θ t a l, S.vel θ t a⟫) := by
      apply Finset.sum_pos'
      · intro l _; rw [neg_nonneg]; exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (hDneg a l).le
      · refine ⟨l₀, Finset.mem_univ _, ?_⟩
        rw [neg_pos]; exact mul_neg_of_pos_of_neg (sq_pos_of_ne_zero hl₀) (hDneg a l₀)
    rw [Finset.sum_neg_distrib, neg_pos] at hneg_sum
    exact hneg_sum

/-- Combined existence of concrete `(θ, t)` satisfying ALL geometric, frame, support, `Axes`,
coefficient, and `Caps.Dual` properties simultaneously! -/
theorem exists_full_params :
    ∃ θ t : ℝ, 0 < θ ∧ θ ≤ 1 / 16 ∧ 2 * θ < S.β ∧ |t| ≤ 1 / 2 ∧
      exMap θ t (Jv0 θ) = e3 ∧ exMap θ t e3 = Jv3 θ ∧
      (∀ a₁ a₂ : S.Edge, a₁ ≠ a₂ → ⟪S.wallNormal θ t a₁, S.pt θ t a₂ - S.pt θ t a₁⟫ < 0) ∧
      (∀ a : S.Edge, ⟪S.wallNormal θ t a, 0 - S.pt θ t a⟫ < 0) ∧
      Caps.Axes (S.vel θ t) ∧
      (∀ b : S.Block, 0 < S.det2 θ t b ∧ 0 < S.sTheta θ t b ∧ 0 < S.slopeInt θ t b) ∧
      (∀ a : S.Edge, ∀ l : Fin S.m, ⟪S.DVec θ t a l, S.vel θ t a⟫ < 0) ∧
      (∀ a : S.Edge, Caps.Dual (S.vel θ t a) (S.patch θ t a)) := by
  obtain ⟨θ₀, hθ₀_pos, hgood⟩ := S.exists_good_params
  obtain ⟨θ₁, hθ₁_pos, hcoeff⟩ := S.exists_coeff_theta
  let θ := min θ₀ θ₁ / 2
  have hθ0 : 0 < θ := half_pos (lt_min hθ₀_pos hθ₁_pos)
  have hθ_lt0 : θ < θ₀ := lt_of_lt_of_le (half_lt_self (lt_min hθ₀_pos hθ₁_pos)) (min_le_left _ _)
  have hθ_lt1 : θ < θ₁ := lt_of_lt_of_le (half_lt_self (lt_min hθ₀_pos hθ₁_pos)) (min_le_right _ _)
  obtain ⟨t, _, hθ16, hθβ, ht, hexJ, hexE, hsupp, horig, haxes⟩ := hgood θ ⟨hθ0, hθ_lt0⟩
  obtain ⟨_, hblk, hDneg⟩ := hcoeff θ ⟨hθ0, hθ_lt1⟩ t ht
  exact ⟨θ, t, hθ0, hθ16, hθβ, ht, hexJ, hexE, hsupp, horig, haxes, hblk, hDneg,
    fun a => S.patch_dual hθ0 hθ16 hθβ ht hDneg a⟩

end Spec
end MinkowskiBilliard.V4.LinearTail
