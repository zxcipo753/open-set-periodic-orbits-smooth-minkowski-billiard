module

public import MinkowskiBilliardLean.V4.SpecGate
public import MinkowskiBilliardLean.V4.ActionJet5
public import MinkowskiBilliardLean.V4.Order4Generic
public import MinkowskiBilliardLean.V4.OrderCriteria
public import MinkowskiBilliardLean.V3.Theorem5
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.RingTheory.Polynomial.Basic
public import Mathlib.LinearAlgebra.Matrix.Adjugate

/-!
# Polynomial Vector Fields, Noetherian Ideal Stabilization & Necessity for `V4.Proposition2`

Constructs for each planar axis assignment `b : Axis`:
- The 36-variable rational polynomial ring `R36 = MvPolynomial (Fin 36) ℚ` and its 37-variable
  localization ring `S37 = MvPolynomial (Fin 37) ℚ` adjoining `w = X 36` for the reciprocal of the
  common denominator `pDenom b = pDet4 b * pDet5 b`.
- The explicit rational vector fields `VS b 0, VS b 1` over `S37`, the polynomial derivations
  `derS b 0, derS b 1`, and the Noetherian-stabilized finite generating sets `eqsProp2 b` and
  `ineqsProp2 b` in `Finset (MvPolynomial (Fin 36) ℚ)`.
- The necessity direction `prop2_necessity`: every open triangular family `Family F Ω 3 U` on a
  smooth positively curved planar pair admits a point `s ∈ U` whose local contact 4-jets satisfy
  `eqsProp2 b = 0` and `ineqsProp2 b > 0`.
-/

@[expose] public section

open Set Filter Topology Function Real
open scoped ContDiff

namespace MinkowskiBilliard.V4

open V3 V3.Planar

noncomputable section

private lemma contDiffAt_iteratedDeriv' {f : ℝ → ℝ} {x : ℝ} (hf : ContDiffAt ℝ ∞ f x) (m : ℕ) :
    ContDiffAt ℝ ∞ (iteratedDeriv m f) x := by
  induction m with
  | zero => simpa using hf
  | succ m ih =>
    rw [iteratedDeriv_succ]
    exact (ih.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const

/-! ### Part 1: Rings `R36`, `S37`, lifting, clearing `w`, and `snocInv` -/

abbrev R36 := MvPolynomial (Fin 36) ℚ
abbrev S37 := MvPolynomial (Fin 37) ℚ

def idx36 (j : Fin 36) : Fin 37 := ⟨j.val, by omega⟩
def wIdx : Fin 37 := ⟨36, by decide⟩

/-- Inclusion `R36 →+* S37` sending `X j ↦ X (idx36 j)`. -/
def liftR : R36 →+* S37 := (MvPolynomial.rename (R := ℚ) idx36).toRingHom

/-- Append `(aeval z D)⁻¹` as coordinate `36`. -/
def snocInv (D : R36) (z : Inputs) : Fin 37 → ℝ :=
  fun k => if h : k.val < 36 then z ⟨k.val, h⟩ else (MvPolynomial.aeval z D)⁻¹

lemma snocInv_idx36 (D : R36) (z : Inputs) (j : Fin 36) :
    snocInv D z (idx36 j) = z j := by
  simp [snocInv, idx36, j.isLt]

lemma snocInv_wIdx (D : R36) (z : Inputs) :
    snocInv D z wIdx = (MvPolynomial.aeval z D)⁻¹ := by
  simp [snocInv, wIdx]

lemma aeval_liftR (D : R36) (z : Inputs) (p : R36) :
    MvPolynomial.aeval (snocInv D z) (liftR p) = MvPolynomial.aeval z p := by
  change MvPolynomial.aeval (snocInv D z) (MvPolynomial.rename idx36 p) = MvPolynomial.aeval z p
  rw [MvPolynomial.aeval_rename]
  have hcomp : snocInv D z ∘ idx36 = z := funext (snocInv_idx36 D z)
  rw [hcomp]

/-- Clear powers of `w = X 36` in `P : S37` by multiplying by `D ^ P.totalDegree` and substituting
`w ↦ D⁻¹` algebraically. -/
def clearW (D : R36) (P : S37) : R36 :=
  ∑ m ∈ P.support,
    MvPolynomial.C (P.coeff m) *
      (∏ j : Fin 36, MvPolynomial.X j ^ (m (idx36 j))) *
      D ^ (P.totalDegree - m wIdx)

lemma aeval_clearW (D : R36) (z : Inputs) (hD : MvPolynomial.aeval z D ≠ 0) (P : S37) :
    MvPolynomial.aeval z (clearW D P) =
      (MvPolynomial.aeval z D) ^ P.totalDegree * MvPolynomial.aeval (snocInv D z) P := by
  unfold clearW
  rw [map_sum]
  have hsumP : MvPolynomial.aeval (snocInv D z) P =
      ∑ m ∈ P.support, MvPolynomial.aeval (snocInv D z) (MvPolynomial.monomial m (P.coeff m)) := by
    conv_lhs => rw [P.as_sum]
    rw [map_sum]
  rw [hsumP, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m hm
  rw [MvPolynomial.monomial_eq, map_mul, map_mul, map_mul, map_pow, map_prod,
      MvPolynomial.aeval_C, MvPolynomial.aeval_C]
  have hmprod : (m.prod fun n e => (MvPolynomial.X n : S37) ^ e) =
      ∏ i : Fin 37, (MvPolynomial.X i : S37) ^ m i :=
    Finsupp.prod_fintype m (fun n e => (MvPolynomial.X n : S37) ^ e) (fun _ => pow_zero _)
  have hprod : MvPolynomial.aeval (snocInv D z) (m.prod fun n e => (MvPolynomial.X n : S37) ^ e) =
      (∏ j : Fin 36, z j ^ m (idx36 j)) * (MvPolynomial.aeval z D)⁻¹ ^ m wIdx := by
    rw [hmprod, map_prod, Fin.prod_univ_castSucc]
    congr 1
    · apply Finset.prod_congr rfl; intro j _
      rw [map_pow, MvPolynomial.aeval_X]; exact congrArg (· ^ _) (snocInv_idx36 D z j)
    · rw [map_pow, MvPolynomial.aeval_X]; exact congrArg (· ^ _) (snocInv_wIdx D z)
  have hprod_lhs : (∏ j : Fin 36, MvPolynomial.aeval z ((MvPolynomial.X j : R36) ^ m (idx36 j))) =
      ∏ j : Fin 36, z j ^ m (idx36 j) := by
    apply Finset.prod_congr rfl; intro j _; rw [map_pow, MvPolynomial.aeval_X]
  have hle : m wIdx ≤ P.totalDegree := by
    have h1 : m wIdx ≤ ∑ i ∈ m.support, m i := by
      by_cases hw : wIdx ∈ m.support
      · exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) hw
      · have : m wIdx = 0 := by simpa [Finsupp.mem_support_iff] using hw
        rw [this]; exact Nat.zero_le _
    exact h1.trans (Finset.le_sup (f := fun s : Fin 37 →₀ ℕ => s.sum fun _ e => e) hm)
  have hpow : (MvPolynomial.aeval z D) ^ P.totalDegree * (MvPolynomial.aeval z D)⁻¹ ^ m wIdx =
      (MvPolynomial.aeval z D) ^ (P.totalDegree - m wIdx) := by
    rw [inv_pow, mul_inv_eq_iff_eq_mul₀ (pow_ne_zero _ hD), ← pow_add, Nat.sub_add_cancel hle]
  rw [hprod_lhs, hprod]
  linear_combination ((algebraMap ℚ ℝ) (P.coeff m) * ∏ j : Fin 36, z j ^ m (idx36 j)) * hpow.symm

/-! ### Part 2: Polynomial formulas for the 36 coordinates, Hessian `4×4` block, and quintic matrix -/

def pX (i : Idx) (c : Fin 2) : R36 := MvPolynomial.X (Sheet.slot (i, Sum.inl c))
def pD (i : Idx) (k : Fin 4) : R36 := MvPolynomial.X (Sheet.slot (i, Sum.inr k))

def pSign (i : Idx) : ℚ := if i.2 then 1 else -1

lemma pSign_cast (i : Idx) : ((pSign i : ℚ) : ℝ) = sign i := by
  rcases i with ⟨j, m⟩; cases m <;> simp [pSign, sign]

def pBasisVec (b : Bool) (c : Fin 2) : ℚ :=
  if b then (if c = 1 then 1 else 0) else (if c = 0 then 1 else 0)

lemma pBasisVec_cast (b : Bool) (c : Fin 2) : ((pBasisVec b c : ℚ) : ℝ) = basisVec b c := by
  cases b <;> fin_cases c <;> simp [pBasisVec, basisVec]

def pT (b : Axis) (i : Idx) (c : Fin 2) : R36 :=
  MvPolynomial.C (pBasisVec (b i) c) + pD i 0 * MvPolynomial.C (pBasisVec (!(b i)) c)

def pDot (u v : Fin 2 → R36) : R36 := u 0 * v 0 + u 1 * v 1

def pRow (b : Axis) (i : Idx) : R36 :=
  MvPolynomial.C (pSign i) *
    pDot (pT b i) (fun c => pX (forward i) c - pX (back i) c)

def pNc (b : Axis) (i : Idx) : R36 :=
  MvPolynomial.C (pSign i) *
    pDot (fun c => MvPolynomial.C (pBasisVec (!(b i)) c))
      (fun c => pX (forward i) c - pX (back i) c)

def pEv (b : Axis) (i : Idx) : R36 :=
  MvPolynomial.C (pSign i) * pDot (pT b i) (pT b (forward i))

def pDv (b : Axis) (i : Idx) : R36 := pNc b i * pD i 1

/-- The four non-free indices `I4 = [(1, false), (1, true), (2, false), (2, true)]`. -/
def I4 : Fin 4 → Idx := ![(1, false), (1, true), (2, false), (2, true)]

/-- The two free indices `I2 = [(0, false), (0, true)]`. -/
def I2 : Fin 2 → Idx := ![(0, false), (0, true)]

/-- The `6×6` symmetric cyclic Hessian entry over `R36`. -/
def pHessEntry (b : Axis) (i j : Idx) : R36 :=
  if j = i then pDv b i
  else if j = forward i then pEv b i
  else if j = back i then pEv b (back i)
  else 0

/-- The `4×4` tridiagonal Hessian block on `I4`. -/
def pH4 (b : Axis) : Matrix (Fin 4) (Fin 4) R36 :=
  Matrix.of fun r c => pHessEntry b (I4 r) (I4 c)

/-- The `4×2` coupling block between `I4` and `I2`. -/
def pB4 (b : Axis) : Matrix (Fin 4) (Fin 2) R36 :=
  Matrix.of fun r c => pHessEntry b (I4 r) (I2 c)

def pDet4 (b : Axis) : R36 := (pH4 b).det

/-- Polynomial numerator of the two speed columns `u_{i, r}` (divided by `pDet4 b`). -/
def pU (b : Axis) (i : Idx) (r : Fin 2) : R36 :=
  match i with
  | (0, false) => if r = 0 then pDet4 b else 0
  | (0, true)  => if r = 1 then pDet4 b else 0
  | (1, false) => -((pH4 b).adjugate.mulVec (fun k => pB4 b k r)) 0
  | (1, true)  => -((pH4 b).adjugate.mulVec (fun k => pB4 b k r)) 1
  | (2, false) => -((pH4 b).adjugate.mulVec (fun k => pB4 b k r)) 2
  | (2, true)  => -((pH4 b).adjugate.mulVec (fun k => pB4 b k r)) 3

def idxEquiv : Fin 6 ≃ Idx where
  toFun
    | 0 => (0, false)
    | 1 => (0, true)
    | 2 => (1, false)
    | 3 => (1, true)
    | 4 => (2, false)
    | 5 => (2, true)
  invFun
    | (0, false) => 0
    | (0, true) => 1
    | (1, false) => 2
    | (1, true) => 3
    | (2, false) => 4
    | (2, true) => 5
  left_inv k := by fin_cases k <;> rfl
  right_inv i := by rcases i with ⟨j, m⟩; fin_cases j <;> cases m <;> rfl

/-- The `6×6` quintic Vandermonde matrix over `R36` with cleared `pDet4 b` denominators. -/
def pM5 (b : Axis) : Matrix (Fin 6) (Fin 6) R36 :=
  Matrix.of fun m k => pNc b (idxEquiv k) * (pU b (idxEquiv k) 0 + MvPolynomial.C (m.val : ℚ) * pU b (idxEquiv k) 1) ^ 5

def pDet5 (b : Axis) : R36 := (pM5 b).det

/-- Common denominator polynomial `D_b = pDet4 b * pDet5 b`. -/
def pDenom (b : Axis) : R36 := pDet4 b * pDet5 b

/-! ### Part 2b: Evaluation of `R36` polynomials at `z : Inputs` -/

def zX (z : Inputs) (i : Idx) : P :=
  WithLp.toLp 2 fun c : Fin 2 => z (Sheet.slot (i, Sum.inl c))

def zD (z : Inputs) (i : Idx) (k : Fin 5) : ℝ :=
  if h : k.val < 4 then z (Sheet.slot (i, Sum.inr ⟨k.val, h⟩)) else 0

lemma zX_jetCoords (X : Idx → P) (f : Arcs) (i : Idx) :
    zX (jetCoords X f) i = X i := by
  ext c; simp [zX, jetCoords]

lemma zD_jetCoords (X : Idx → P) (f : Arcs) (i : Idx) (k : Fin 4) :
    zD (jetCoords X f) i ⟨k.val, by omega⟩ = iteratedDeriv (k.val + 1) (f i) 0 := by
  simp [zD, jetCoords, k.isLt]

lemma aeval_pX (z : Inputs) (i : Idx) (c : Fin 2) :
    MvPolynomial.aeval z (pX i c) = zX z i c := by
  simp [pX, zX]

lemma aeval_pD (z : Inputs) (i : Idx) (k : Fin 4) :
    MvPolynomial.aeval z (pD i k) = zD z i ⟨k.val, by omega⟩ := by
  simp [pD, zD, k.isLt]

lemma aeval_pT (b : Axis) (z : Inputs) (i : Idx) (c : Fin 2) :
    MvPolynomial.aeval z (pT b i c) = Tvec b (zD z) i c := by
  simp [pT, Tvec, velocity, aeval_pD, pBasisVec_cast, zD]

lemma aeval_pDot (z : Inputs) (u v : Fin 2 → R36) (U V : P)
    (hu : ∀ c, MvPolynomial.aeval z (u c) = U c) (hv : ∀ c, MvPolynomial.aeval z (v c) = V c) :
    MvPolynomial.aeval z (pDot u v) = inner ℝ U V := by
  simp only [pDot, map_add, map_mul, hu, hv, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
    Fin.sum_univ_two, star_trivial]
  ring

lemma aeval_pRow (b : Axis) (z : Inputs) (i : Idx) :
    MvPolynomial.aeval z (pRow b i) = row0 (zX z) b (zD z) i := by
  unfold pRow row0
  rw [map_mul, MvPolynomial.aeval_C, eq_ratCast, pSign_cast]
  congr 1
  exact aeval_pDot z _ _ _ _ (aeval_pT b z i) fun c => by simp [aeval_pX]

lemma aeval_pNc (b : Axis) (z : Inputs) (i : Idx) :
    MvPolynomial.aeval z (pNc b i) = normalCoeff (zX z) b i := by
  unfold pNc normalCoeff
  rw [map_mul, MvPolynomial.aeval_C, eq_ratCast, pSign_cast]
  congr 1
  exact aeval_pDot z _ _ _ _ (fun c => by simp [pBasisVec_cast]) fun c => by simp [aeval_pX]

lemma aeval_pEv (b : Axis) (z : Inputs) (i : Idx) :
    MvPolynomial.aeval z (pEv b i) = eEdge b (zD z) i := by
  unfold pEv eEdge
  rw [map_mul, MvPolynomial.aeval_C, eq_ratCast, pSign_cast]
  congr 1
  exact aeval_pDot z _ _ _ _ (aeval_pT b z i) (aeval_pT b z (forward i))

lemma aeval_pDv (b : Axis) (z : Inputs) (i : Idx) :
    MvPolynomial.aeval z (pDv b i) = dDiag (zX z) b (zD z) i := by
  unfold pDv dDiag
  rw [map_mul, aeval_pNc, aeval_pD]; rfl

lemma aeval_pHessEntry (b : Axis) (z : Inputs) (i j : Idx) :
    MvPolynomial.aeval z (pHessEntry b i j) =
      if j = i then dDiag (zX z) b (zD z) i
      else if j = forward i then eEdge b (zD z) i
      else if j = back i then eEdge b (zD z) (back i)
      else 0 := by
  unfold pHessEntry
  split_ifs <;> simp [aeval_pDv, aeval_pEv]

lemma cyclic_eq_pHess_sum (b : Axis) (z : Inputs) (a : Six) (i : Idx) :
    cyclic (dDiag (zX z) b (zD z)) (eEdge b (zD z)) a i =
      ∑ j : Idx, MvPolynomial.aeval z (pHessEntry b i j) * a j := by
  have hne1 : forward i ≠ i := by rcases i with ⟨j, m⟩; cases m <;> simp [forward]
  have hne2 : back i ≠ i := by rcases i with ⟨j, m⟩; cases m <;> simp [back]
  have hne3 : back i ≠ forward i := by
    rcases i with ⟨j, m⟩; fin_cases j <;> cases m <;> simp [forward, back]
  have hsum : ∑ j : Idx, MvPolynomial.aeval z (pHessEntry b i j) * a j =
      MvPolynomial.aeval z (pHessEntry b i i) * a i +
      MvPolynomial.aeval z (pHessEntry b i (forward i)) * a (forward i) +
      MvPolynomial.aeval z (pHessEntry b i (back i)) * a (back i) := by
    have hsub : ({i, forward i, back i} : Finset Idx) ⊆ Finset.univ := Finset.subset_univ _
    rw [← Finset.sum_subset hsub]
    · rw [Finset.sum_insert (by simp [hne1.symm, hne2.symm]),
          Finset.sum_insert (by simp [hne3.symm]), Finset.sum_singleton]; ring
    · intro j _ hj
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
      simp only [aeval_pHessEntry, hj.1, hj.2.1, hj.2.2, ↓reduceIte, zero_mul]
  rw [hsum, aeval_pHessEntry, aeval_pHessEntry, aeval_pHessEntry]
  simp only [hne1, hne2, hne3, ↓reduceIte]
  rfl

lemma cyclic_I4_eq (b : Axis) (z : Inputs) (a : Six) (r : Fin 4) :
    cyclic (dDiag (zX z) b (zD z)) (eEdge b (zD z)) a (I4 r) =
      (((pH4 b).map (MvPolynomial.aeval z)).mulVec (fun k => a (I4 k))) r +
      (((pB4 b).map (MvPolynomial.aeval z)).mulVec (fun k => a (I2 k))) r := by
  rw [cyclic_eq_pHess_sum]
  have hsplit : ∀ f : Idx → ℝ, ∑ j : Idx, f j = (∑ k : Fin 4, f (I4 k)) + (∑ k : Fin 2, f (I2 k)) := by
    intro f
    rw [Fintype.sum_prod_type, Fin.sum_univ_three]
    simp only [Fintype.sum_bool, Fin.sum_univ_four, Fin.sum_univ_two, I4, I2,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.tail_cons, Matrix.head_cons]
    ring
  rw [hsplit]
  simp [Matrix.mulVec, dotProduct, pH4, pB4]

/-! ### Part 3: Rational fifth derivative `d4S`, vector fields `VS`, and derivations `derS` over `S37` -/

def invDet4S (b : Axis) : S37 := liftR (pDet5 b) * MvPolynomial.X wIdx
def invDet5S (b : Axis) : S37 := liftR (pDet4 b) * MvPolynomial.X wIdx

lemma aeval_invDet4S (b : Axis) (z : Inputs) (hD : MvPolynomial.aeval z (pDenom b) ≠ 0) :
    MvPolynomial.aeval (snocInv (pDenom b) z) (invDet4S b) = (MvPolynomial.aeval z (pDet4 b))⁻¹ := by
  have h5 : MvPolynomial.aeval z (pDet5 b) ≠ 0 := by
    intro h0; apply hD; simp [pDenom, h0]
  simp only [invDet4S, map_mul, aeval_liftR, MvPolynomial.aeval_X, snocInv_wIdx, pDenom, map_mul]
  field_simp [h5]

lemma aeval_invDet5S (b : Axis) (z : Inputs) (hD : MvPolynomial.aeval z (pDenom b) ≠ 0) :
    MvPolynomial.aeval (snocInv (pDenom b) z) (invDet5S b) = (MvPolynomial.aeval z (pDet5 b))⁻¹ := by
  have h4 : MvPolynomial.aeval z (pDet4 b) ≠ 0 := by
    intro h0; apply hD; simp [pDenom, h0]
  simp only [invDet5S, map_mul, aeval_liftR, MvPolynomial.aeval_X, snocInv_wIdx, pDenom, map_mul]
  field_simp [h4]

def uS (b : Axis) (i : Idx) (r : Fin 2) : S37 := liftR (pU b i r) * invDet4S b

/-- Solve `H₄ * x_4 = rhs_4` with `x(0, false) = x(0, true) = 0` over `S37`. -/
def solve4S (b : Axis) (rhs : Idx → S37) (i : Idx) : S37 :=
  match i with
  | (0, false) => 0
  | (0, true)  => 0
  | (1, false) => (((pH4 b).adjugate.map liftR).mulVec (fun k => rhs (I4 k))) 0 * invDet4S b
  | (1, true)  => (((pH4 b).adjugate.map liftR).mulVec (fun k => rhs (I4 k))) 1 * invDet4S b
  | (2, false) => (((pH4 b).adjugate.map liftR).mulVec (fun k => rhs (I4 k))) 2 * invDet4S b
  | (2, true)  => (((pH4 b).adjugate.map liftR).mulVec (fun k => rhs (I4 k))) 3 * invDet4S b

def pDotS (u v : Fin 2 → S37) : S37 := u 0 * v 0 + u 1 * v 1
def pTvecS (b : Axis) (i : Idx) (c : Fin 2) : S37 := liftR (pT b i c)
def pXS (i : Idx) (c : Fin 2) : S37 := liftR (pX i c)
def pDS (i : Idx) (k : Fin 4) : S37 := liftR (pD i k)
def pNcS (b : Axis) (i : Idx) : S37 := liftR (pNc b i)

def γ1S (b : Axis) (x1 : Idx → S37) (i : Idx) (c : Fin 2) : S37 :=
  x1 i * pTvecS b i c

def γ2S (b : Axis) (x1 x2 : Idx → S37) (i : Idx) (c : Fin 2) : S37 :=
  x2 i * pTvecS b i c + (pDS i 1 * x1 i ^ 2) * MvPolynomial.C (pBasisVec (!(b i)) c)

def γ3S (b : Axis) (x1 x2 x3 : Idx → S37) (i : Idx) (c : Fin 2) : S37 :=
  x3 i * pTvecS b i c +
    (3 * pDS i 1 * x1 i * x2 i + pDS i 2 * x1 i ^ 3) * MvPolynomial.C (pBasisVec (!(b i)) c)

def γ4RedS (b : Axis) (x1 x2 x3 : Idx → S37) (i : Idx) (c : Fin 2) : S37 :=
  (pDS i 1 * (4 * x1 i * x3 i + 3 * x2 i ^ 2) +
    6 * pDS i 2 * x1 i ^ 2 * x2 i + pDS i 3 * x1 i ^ 4) * MvPolynomial.C (pBasisVec (!(b i)) c)

/-- Reduced 5th curve jet with `d · 4 = 0` over `S37`. -/
def γ5Red0S (b : Axis) (x1 x2 x3 : Idx → S37) (i : Idx) (c : Fin 2) : S37 :=
  (pDS i 1 * (10 * x2 i * x3 i) +
    pDS i 2 * (10 * x1 i ^ 2 * x3 i + 15 * x1 i * x2 i ^ 2) +
    10 * pDS i 3 * x1 i ^ 3 * x2 i) * MvPolynomial.C (pBasisVec (!(b i)) c)

def rhs2S (b : Axis) (x1 : Idx → S37) (i : Idx) : S37 :=
  pNcS b i * pDS i 2 * x1 i ^ 2 +
  2 * MvPolynomial.C (pSign i) * (pDS i 1 * x1 i) *
    pDotS (fun c => MvPolynomial.C (pBasisVec (!(b i)) c))
      (fun c => γ1S b x1 (forward i) c - γ1S b x1 (back i) c) +
  MvPolynomial.C (pSign i) *
    pDotS (pTvecS b i)
      (fun c => (pDS (forward i) 1 * x1 (forward i) ^ 2) * MvPolynomial.C (pBasisVec (!(b (forward i))) c) -
                (pDS (back i) 1 * x1 (back i) ^ 2) * MvPolynomial.C (pBasisVec (!(b (back i))) c))

def rhs3S (b : Axis) (x1 x2 : Idx → S37) (i : Idx) : S37 :=
  pNcS b i * (3 * pDS i 2 * x1 i * x2 i + pDS i 3 * x1 i ^ 3) +
  3 * MvPolynomial.C (pSign i) * (pDS i 1 * x2 i + pDS i 2 * x1 i ^ 2) *
    pDotS (fun c => MvPolynomial.C (pBasisVec (!(b i)) c))
      (fun c => γ1S b x1 (forward i) c - γ1S b x1 (back i) c) +
  3 * MvPolynomial.C (pSign i) * (pDS i 1 * x1 i) *
    pDotS (fun c => MvPolynomial.C (pBasisVec (!(b i)) c))
      (fun c => γ2S b x1 x2 (forward i) c - γ2S b x1 x2 (back i) c) +
  MvPolynomial.C (pSign i) *
    pDotS (pTvecS b i)
      (fun c => (3 * pDS (forward i) 1 * x1 (forward i) * x2 (forward i) +
                  pDS (forward i) 2 * x1 (forward i) ^ 3) * MvPolynomial.C (pBasisVec (!(b (forward i))) c) -
                (3 * pDS (back i) 1 * x1 (back i) * x2 (back i) +
                  pDS (back i) 2 * x1 (back i) ^ 3) * MvPolynomial.C (pBasisVec (!(b (back i))) c))

/-- `R5` with `d · 4 = 0` over `S37`. -/
def R5ZeroS (b : Axis) (x1 x2 x3 : Idx → S37) : S37 :=
  ∑ i : Idx, MvPolynomial.C (pSign i) *
    pDotS (γ5Red0S b x1 x2 x3 i) (fun c => pXS (forward i) c - pXS (back i) c) +
  5 * ∑ i : Idx, MvPolynomial.C (pSign i) *
    pDotS (γ4RedS b x1 x2 x3 i) (fun c => γ1S b x1 (forward i) c - γ1S b x1 (back i) c) +
  10 * ∑ j : Fin 3,
    (pDotS (γ3S b x1 x2 x3 (j, true))
      (fun c => γ2S b x1 x2 (j + 1, false) c - γ2S b x1 x2 (j, false) c) +
     pDotS (γ2S b x1 x2 (j, true))
      (fun c => γ3S b x1 x2 x3 (j + 1, false) c - γ3S b x1 x2 x3 (j, false) c))

def x1RayS (b : Axis) (m : Fin 6) (i : Idx) : S37 :=
  uS b i 0 + MvPolynomial.C (m.val : ℚ) * uS b i 1

def x2RayS (b : Axis) (m : Fin 6) : Idx → S37 :=
  solve4S b (fun i => -rhs2S b (x1RayS b m) i)

def x3RayS (b : Axis) (m : Fin 6) : Idx → S37 :=
  solve4S b (fun i => -rhs3S b (x1RayS b m) (x2RayS b m) i)

/-- Rational fifth derivative `g_i^{(5)}(0)` over `S37`, uniquely determined by `R5 = 0` on
`rayVal 0..5`. -/
def d4S (b : Axis) (i : Idx) : S37 :=
  liftR (pDet4 b) ^ 5 *
    (((pM5 b).adjugate.map liftR).mulVec (fun m => -R5ZeroS b (x1RayS b m) (x2RayS b m) (x3RayS b m)) (idxEquiv.symm i)) *
    invDet5S b

/-- The two rational vector fields `VS b 0, VS b 1` on the 36 jet coordinates over `S37`. -/
def VS (b : Axis) (r : Fin 2) (a : Fin 36) : S37 :=
  match Sheet.slot.symm a with
  | (i, Sum.inl c) => uS b i r * pTvecS b i c
  | (i, Sum.inr k) =>
    match k with
    | 0 => pDS i 1 * uS b i r
    | 1 => pDS i 2 * uS b i r
    | 2 => pDS i 3 * uS b i r
    | 3 => d4S b i * uS b i r

/-- Extended vector field on all 37 variables (`w' = -w^2 * ∑ a, ∂_a(D_b) * V_r a`). -/
def VextS (b : Axis) (r : Fin 2) (k : Fin 37) : S37 :=
  if h : k.val < 36 then VS b r ⟨k.val, h⟩
  else -(MvPolynomial.X wIdx ^ 2 * ∑ a : Fin 36, liftR (MvPolynomial.pderiv a (pDenom b)) * VS b r a)

/-- Polynomial derivation `derS b r P = ∑ k, (∂_k P) * VextS b r k` on `S37`. -/
def derS (b : Axis) (r : Fin 2) : S37 →ₗ[ℚ] S37 where
  toFun P := ∑ k : Fin 37, MvPolynomial.pderiv k P * VextS b r k
  map_add' P Q := by
    simp only [map_add, add_mul, Finset.sum_add_distrib]
  map_smul' c P := by
    simp only [RingHom.id_apply, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [← smul_mul_assoc]
    exact congrArg (· * VextS b r k) ((MvPolynomial.pderiv k).map_smul c P)

lemma derS_mul (b : Axis) (r : Fin 2) (P Q : S37) :
    derS b r (P * Q) = P * derS b r Q + derS b r P * Q := by
  simp only [derS, LinearMap.coe_mk, AddHom.coe_mk, MvPolynomial.pderiv_mul, add_mul,
    Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
  rw [add_comm]
  exact congrArg₂ (· + ·)
    (Finset.sum_congr rfl fun k _ => mul_assoc _ _ _)
    (Finset.sum_congr rfl fun k _ => mul_right_comm _ _ _)

lemma derS_C (b : Axis) (r : Fin 2) (c : ℚ) : derS b r (MvPolynomial.C c) = 0 := by
  simp [derS]

lemma derS_X (b : Axis) (r : Fin 2) (k : Fin 37) : derS b r (MvPolynomial.X k) = VextS b r k := by
  simp only [derS, LinearMap.coe_mk, AddHom.coe_mk, MvPolynomial.pderiv_X, Pi.single_apply]
  rw [Finset.sum_eq_single k]
  · simp
  · intro j _ hj; simp [hj.symm]
  · intro hk; exact absurd (Finset.mem_univ k) hk

lemma derS_liftR (b : Axis) (r : Fin 2) (p : R36) :
    derS b r (liftR p) = ∑ a : Fin 36, liftR (MvPolynomial.pderiv a p) * VS b r a := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    have h1 : liftR (MvPolynomial.C c) = MvPolynomial.C c := MvPolynomial.rename_C idx36 c
    rw [h1, derS_C]
    exact (Finset.sum_eq_zero fun a _ => by simp).symm
  | add p q hp hq =>
    simp only [map_add, add_mul, Finset.sum_add_distrib, hp, hq]
  | mul_X p a hp =>
    have hX : liftR (MvPolynomial.X a) = MvPolynomial.X (idx36 a) := MvPolynomial.rename_X idx36 a
    rw [map_mul, hX, derS_mul, hp, derS_X]
    have hV : VextS b r (idx36 a) = VS b r a := by simp [VextS, idx36, a.isLt]
    rw [hV]
    simp only [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X, Pi.single_apply, map_add, map_mul,
      add_mul, Finset.sum_add_distrib, hX]
    have hsum1 : ∑ j : Fin 36, (liftR p * liftR (if a = j then 1 else 0)) * VS b r j =
        liftR p * VS b r a := by
      rw [Finset.sum_eq_single a]
      · simp
      · intro j _ hj; simp [hj.symm]
      · intro ha; exact absurd (Finset.mem_univ a) ha
    rw [hsum1, add_comm, Finset.sum_mul]
    exact congrArg (· + liftR p * VS b r a)
      (Finset.sum_congr rfl fun j _ => mul_right_comm _ _ _)

lemma derS_denom_rel (b : Axis) (r : Fin 2) :
    derS b r (liftR (pDenom b) * MvPolynomial.X wIdx - 1) =
      -(liftR (pDenom b) * MvPolynomial.X wIdx - 1) *
        (MvPolynomial.X wIdx * ∑ a : Fin 36, liftR (MvPolynomial.pderiv a (pDenom b)) * VS b r a) := by
  have h1 : derS b r (1 : S37) = 0 := by simpa using derS_C b r 1
  rw [map_sub, h1, sub_zero, derS_mul, derS_X, derS_liftR]
  have hVw : VextS b r wIdx =
      -(MvPolynomial.X wIdx ^ 2 * ∑ a : Fin 36, liftR (MvPolynomial.pderiv a (pDenom b)) * VS b r a) := by
    simp [VextS, wIdx]
  rw [hVw]; ring

/-! ### Part 4: Noetherian ideal stabilization and finite sets `eqsProp2`, `ineqsProp2` -/

/-- Initial finite generator set in `S37`: reciprocal relation `D_b * w - 1`, the 6 stationary rows,
and all 36 commutator components `[V₀, V₁]_a`. -/
def G0 (b : Axis) : Finset S37 :=
  {liftR (pDenom b) * MvPolynomial.X wIdx - 1} ∪
  (Finset.univ.image fun i : Idx => liftR (pRow b i)) ∪
  (Finset.univ.image fun a : Fin 36 => derS b 0 (VS b 1 a) - derS b 1 (VS b 0 a))

def Gstep (b : Axis) : ℕ → Finset S37
  | 0 => G0 b
  | n + 1 => Gstep b n ∪ (Gstep b n).image (derS b 0) ∪ (Gstep b n).image (derS b 1)

lemma Gstep_mono (b : Axis) {m n : ℕ} (h : m ≤ n) : Gstep b m ⊆ Gstep b n := by
  induction h with
  | refl => exact Subset.rfl
  | step _ ih =>
    intro x hx
    exact Finset.mem_union_left _ (Finset.mem_union_left _ (ih hx))

def Istep (b : Axis) (n : ℕ) : Ideal S37 := Ideal.span (Gstep b n : Set S37)

lemma Istep_mono (b : Axis) : Monotone (Istep b) := fun _ _ h =>
  Ideal.span_mono (Finset.coe_subset.mpr (Gstep_mono b h))

/-- Existence of a stabilization step `N` where `Istep b (N + 1) = Istep b N` by Hilbert's Basis
Theorem (`IsNoetherianRing (MvPolynomial (Fin 37) ℚ)`). -/
lemma exists_stabIdx (b : Axis) : ∃ N : ℕ, Istep b (N + 1) = Istep b N := by
  have hnoeth : IsNoetherianRing S37 := inferInstance
  obtain ⟨N, hN⟩ := monotone_stabilizes_iff_noetherian.mpr hnoeth ⟨Istep b, Istep_mono b⟩
  exact ⟨N, (hN (N + 1) (Nat.le_succ N)).symm⟩

def stabIdx (b : Axis) : ℕ := Classical.choose (exists_stabIdx b)

lemma Istep_stab (b : Axis) : Istep b (stabIdx b + 1) = Istep b (stabIdx b) :=
  Classical.choose_spec (exists_stabIdx b)

lemma derS_mem_Istep_stab (b : Axis) (r : Fin 2) {g : S37} (hg : g ∈ Gstep b (stabIdx b)) :
    derS b r g ∈ Istep b (stabIdx b) := by
  rw [← Istep_stab b]
  apply Ideal.subset_span
  fin_cases r
  · exact Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_image_of_mem _ hg)))
  · exact Finset.mem_coe.mpr (Finset.mem_union_right _
      (Finset.mem_image_of_mem _ hg))

/-- Explicit finite polynomial equation system in `R36 = MvPolynomial (Fin 36) ℚ`. -/
def eqsProp2 (b : Axis) : Finset R36 :=
  (Gstep b (stabIdx b)).image (clearW (pDenom b))

/-- Outward table normal `N_j = p_{j-1} - p_j` and outward dual normal `M_j = q_{j+1} - q_j`. -/
def pNtab (j : Fin 3) (c : Fin 2) : R36 := pX (j - 1, true) c - pX (j, true) c
def pMdual (j : Fin 3) (c : Fin 2) : R36 := pX (j + 1, false) c - pX (j, false) c
def pDetTri : R36 :=
  (pX (1, false) 0 - pX (0, false) 0) * (pX (2, false) 1 - pX (0, false) 1) -
  (pX (1, false) 1 - pX (0, false) 1) * (pX (2, false) 0 - pX (0, false) 0)

/-- Explicit finite strict polynomial inequality system in `R36 = MvPolynomial (Fin 36) ℚ`. -/
def ineqsProp2 (b : Axis) : Finset R36 :=
  {pDenom b ^ 2, pDetTri ^ 2} ∪
  (Finset.univ.image fun i : Idx => -pDv b i) ∪
  ((Finset.univ.filter fun p : Fin 3 × Fin 3 => p.2 ≠ p.1).image fun p =>
    pDot (pNtab p.1) (fun c => pX (p.1, false) c - pX (p.2, false) c)) ∪
  (Finset.univ.image fun j : Fin 3 => pDot (pMdual j) (fun c => pX (j, true) c)) ∪
  (Finset.univ.image fun p : Fin 3 × Fin 3 =>
    pDot (pMdual p.1) (fun c => pX (p.1, true) c + pX (p.2, true) c)) ∪
  ((Finset.univ.filter fun p : Fin 3 × Fin 3 => p.2 ≠ p.1).image fun p =>
    pDot (pMdual p.1) (fun c => pX (p.1, true) c - pX (p.2, true) c))

lemma eval_eqsProp2_iff (b : Axis) {z : Inputs} (hD : MvPolynomial.aeval z (pDenom b) ≠ 0) :
    (∀ p ∈ eqsProp2 b, MvPolynomial.aeval z p = 0) ↔
    (∀ g ∈ Gstep b (stabIdx b), MvPolynomial.aeval (snocInv (pDenom b) z) g = 0) := by
  constructor
  · intro h g hg
    have hp := h (clearW (pDenom b) g) (Finset.mem_image_of_mem _ hg)
    rw [aeval_clearW (pDenom b) z hD g] at hp
    exact (mul_eq_zero.mp hp).resolve_left (pow_ne_zero _ hD)
  · intro h p hp
    obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hp
    rw [aeval_clearW (pDenom b) z hD g, h g hg, mul_zero]

lemma pDenom_ne_of_ineqs (b : Axis) {z : Inputs}
    (hineq : ∀ q ∈ ineqsProp2 b, 0 < MvPolynomial.aeval z q) :
    MvPolynomial.aeval z (pDenom b) ≠ 0 := by
  have hmem : pDenom b ^ 2 ∈ ineqsProp2 b := by simp [ineqsProp2]
  have hpos := hineq _ hmem
  rw [map_pow] at hpos
  intro h0; rw [h0] at hpos; norm_num at hpos

/-! ### Part 5: Real vector fields `Vreal`, analyticity, and chain rule -/

def Vreal (b : Axis) (r : Fin 2) (z : Inputs) : Inputs :=
  fun a => MvPolynomial.aeval (snocInv (pDenom b) z) (VS b r a)

lemma analyticAt_aeval_R36 (p : R36) (z : Inputs) :
    AnalyticAt ℝ (fun y : Inputs => MvPolynomial.aeval y p) z := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    simpa only [MvPolynomial.aeval_C] using (analyticAt_const : AnalyticAt ℝ (fun _ : Inputs => (algebraMap ℚ ℝ) c) z)
  | add p q hp hq =>
    exact (hp.add hq).congr (Filter.Eventually.of_forall fun y => by simp [Pi.add_apply, map_add])
  | mul_X p a hp =>
    have hX : AnalyticAt ℝ (fun y : Inputs => y a) z :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 36 => ℝ) a).analyticAt z
    exact (hp.mul hX).congr (Filter.Eventually.of_forall fun y => by simp [Pi.mul_apply, map_mul, MvPolynomial.aeval_X])

lemma analyticAt_aeval_snocInv (D : R36) (P : S37) {z : Inputs}
    (hD : MvPolynomial.aeval z D ≠ 0) :
    AnalyticAt ℝ (fun y : Inputs => MvPolynomial.aeval (snocInv D y) P) z := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    simpa only [MvPolynomial.aeval_C] using (analyticAt_const : AnalyticAt ℝ (fun _ : Inputs => (algebraMap ℚ ℝ) c) z)
  | add p q hp hq =>
    exact (hp.add hq).congr (Filter.Eventually.of_forall fun y => by simp [Pi.add_apply, map_add])
  | mul_X p k hp =>
    have hX : AnalyticAt ℝ (fun y : Inputs => snocInv D y k) z := by
      by_cases hk : k.val < 36
      · have heq : (fun y : Inputs => snocInv D y k) = fun y => y ⟨k.val, hk⟩ :=
          funext fun y => by simp [snocInv, hk]
        rw [heq]
        exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 36 => ℝ) ⟨k.val, hk⟩).analyticAt z
      · have heq : (fun y : Inputs => snocInv D y k) = fun y => (MvPolynomial.aeval y D)⁻¹ :=
          funext fun y => by simp [snocInv, hk]
        rw [heq]
        exact (analyticAt_aeval_R36 D z).inv hD
    exact (hp.mul hX).congr (Filter.Eventually.of_forall fun y => by simp [Pi.mul_apply, map_mul, MvPolynomial.aeval_X])

lemma analyticAt_Vreal (b : Axis) (r : Fin 2) {z : Inputs}
    (hD : MvPolynomial.aeval z (pDenom b) ≠ 0) :
    AnalyticAt ℝ (Vreal b r) z := by
  have heq : Vreal b r = fun y => ∑ a : Fin 36,
      (MvPolynomial.aeval (snocInv (pDenom b) y) (VS b r a)) • (Pi.single a (1 : ℝ) : Inputs) := by
    funext y a
    simp only [Vreal, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  rw [heq]
  exact Finset.analyticAt_fun_sum Finset.univ fun a _ =>
    (analyticAt_aeval_snocInv (pDenom b) (VS b r a) hD).smul analyticAt_const

/-- Chain rule for `MvPolynomial.aeval` along a curve `γ : ℝ → (Fin n → ℝ)`. -/
lemma hasDerivAt_aeval_mv {n : ℕ} (p : MvPolynomial (Fin n) ℚ) {γ γ' : ℝ → Fin n → ℝ} {t : ℝ}
    (hγ : ∀ k : Fin n, HasDerivAt (fun s => γ s k) (γ' t k) t) :
    HasDerivAt (fun s => MvPolynomial.aeval (γ s) p)
      (∑ k : Fin n, MvPolynomial.aeval (γ t) (MvPolynomial.pderiv k p) * γ' t k) t := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    have hsum : (∑ k : Fin n, MvPolynomial.aeval (γ t) (MvPolynomial.pderiv k (MvPolynomial.C c)) * γ' t k) = 0 :=
      Finset.sum_eq_zero fun k _ => by simp
    rw [hsum]
    simpa only [MvPolynomial.aeval_C] using hasDerivAt_const t ((algebraMap ℚ ℝ) c)
  | add p q hp hq =>
    have hsum : (∑ k : Fin n, MvPolynomial.aeval (γ t) (MvPolynomial.pderiv k (p + q)) * γ' t k) =
        (∑ k : Fin n, MvPolynomial.aeval (γ t) (MvPolynomial.pderiv k p) * γ' t k) +
        (∑ k : Fin n, MvPolynomial.aeval (γ t) (MvPolynomial.pderiv k q) * γ' t k) := by
      simp only [map_add, add_mul, Finset.sum_add_distrib]
    rw [hsum]
    exact (hp.add hq).congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => by simp [Pi.add_apply, map_add])
  | mul_X p a hp =>
    have hsum : (∑ k : Fin n, MvPolynomial.aeval (γ t) (MvPolynomial.pderiv k (p * MvPolynomial.X a)) * γ' t k) =
        (∑ k : Fin n, MvPolynomial.aeval (γ t) (MvPolynomial.pderiv k p) * γ' t k) * γ t a +
        MvPolynomial.aeval (γ t) p * γ' t a := by
      simp only [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X, Pi.single_apply, map_add, map_mul,
        MvPolynomial.aeval_X, add_mul, Finset.sum_add_distrib]
      have h1 : ∑ k : Fin n, (MvPolynomial.aeval (γ t) p * MvPolynomial.aeval (γ t) (if a = k then (1 : MvPolynomial (Fin n) ℚ) else 0)) * γ' t k =
          MvPolynomial.aeval (γ t) p * γ' t a := by
        rw [Finset.sum_eq_single a]
        · simp
        · intro k _ hk; simp [hk.symm]
        · intro ha; exact absurd (Finset.mem_univ a) ha
      rw [h1, Finset.sum_mul]
      congr 1; apply Finset.sum_congr rfl; intro k _; ring
    rw [hsum]
    exact (hp.mul (hγ a)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => by simp [Pi.mul_apply, map_mul, MvPolynomial.aeval_X])

/-- Chain rule for `derS b r` along any integral curve `z'(t) = Vreal b r (z t)`! -/
lemma hasDerivAt_aeval_derS (b : Axis) (r : Fin 2) (P : S37) {z : ℝ → Inputs} {t : ℝ}
    (hD : MvPolynomial.aeval (z t) (pDenom b) ≠ 0)
    (hz : HasDerivAt z (Vreal b r (z t)) t) :
    HasDerivAt (fun s => MvPolynomial.aeval (snocInv (pDenom b) (z s)) P)
      (MvPolynomial.aeval (snocInv (pDenom b) (z t)) (derS b r P)) t := by
  have hz_coord (a : Fin 36) : HasDerivAt (fun s => z s a) (Vreal b r (z t) a) t :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 36 => ℝ) a).hasFDerivAt.comp_hasDerivAt t hz
  have hD_der : HasDerivAt (fun s => MvPolynomial.aeval (z s) (pDenom b))
      (∑ a : Fin 36, MvPolynomial.aeval (z t) (MvPolynomial.pderiv a (pDenom b)) * Vreal b r (z t) a) t :=
    hasDerivAt_aeval_mv (γ := z) (γ' := fun s => Vreal b r (z s)) (pDenom b) hz_coord
  have hinv_der : HasDerivAt (fun s => (MvPolynomial.aeval (z s) (pDenom b))⁻¹)
      (MvPolynomial.aeval (snocInv (pDenom b) (z t)) (VextS b r wIdx)) t := by
    have h1 := hD_der.inv hD
    convert h1 using 1
    simp only [VextS, wIdx, show ¬ (36 < 36) by decide, ↓reduceDIte, map_neg, map_mul, map_pow,
      MvPolynomial.aeval_X, map_sum, aeval_liftR]
    change -(snocInv (pDenom b) (z t) wIdx ^ 2 *
        ∑ a : Fin 36, MvPolynomial.aeval (z t) (MvPolynomial.pderiv a (pDenom b)) * Vreal b r (z t) a) = _
    rw [snocInv_wIdx, div_eq_mul_inv, ← inv_pow]; ring
  have hsnoc_der (k : Fin 37) : HasDerivAt (fun s => snocInv (pDenom b) (z s) k)
      (MvPolynomial.aeval (snocInv (pDenom b) (z t)) (VextS b r k)) t := by
    by_cases hk : k.val < 36
    · have heq : (fun s => snocInv (pDenom b) (z s) k) = fun s => z s ⟨k.val, hk⟩ :=
        funext fun s => by simp [snocInv, hk]
      rw [heq]
      simpa only [VextS, hk, ↓reduceDIte, Vreal] using hz_coord ⟨k.val, hk⟩
    · have hk_eq : k = wIdx := Fin.ext (by dsimp [wIdx]; omega)
      subst hk_eq
      have heq : (fun s => snocInv (pDenom b) (z s) wIdx) = fun s => (MvPolynomial.aeval (z s) (pDenom b))⁻¹ :=
        funext fun s => snocInv_wIdx (pDenom b) (z s)
      rw [heq]; exact hinv_der
  have hres := hasDerivAt_aeval_mv P (γ := fun s => snocInv (pDenom b) (z s))
    (γ' := fun s k => MvPolynomial.aeval (snocInv (pDenom b) (z s)) (VextS b r k)) hsnoc_der
  convert hres using 1
  simp [derS, map_sum, map_mul]

/-! ### Part 6: Evaluation on a `StationarySheet` and Necessity (`prop2_necessity`) -/

private lemma sheet_eval_algebra {b : Axis} (a : Sheet b) :
    let z := jetCoords a.X a.f
    let e0 : P := !₂[1, 0]
    let e1 : P := !₂[0, 1]
    MvPolynomial.aeval z (pDet4 b) ≠ 0 ∧
    MvPolynomial.aeval z (pDet5 b) ≠ 0 ∧
    (∀ i : Idx, MvPolynomial.aeval z (pRow b i) = 0) ∧
    (∀ i : Idx,
      MvPolynomial.aeval (snocInv (pDenom b) z) (uS b i 0) = rate a.u i e0 ∧
      MvPolynomial.aeval (snocInv (pDenom b) z) (uS b i 1) = rate a.u i e1) ∧
    (∀ i : Idx, MvPolynomial.aeval (snocInv (pDenom b) z) (d4S b i) = iteratedDeriv 5 (a.f i) 0) := by
  intro z e0 e1
  have hzX : zX z = a.X := funext (zX_jetCoords a.X a.f)
  have hzD_lt4 (i : Idx) (k : Fin 4) : zD z i ⟨k.val, by omega⟩ = iteratedDeriv (k.val + 1) (a.f i) 0 :=
    zD_jetCoords a.X a.f i k
  have hdv_eq (i : Idx) : dDiag (zX z) b (zD z) i = normalCoeff a.X b i * iteratedDeriv 2 (a.f i) 0 := by
    rw [dDiag, hzX]; exact congrArg (normalCoeff a.X b i * ·) (hzD_lt4 i 1)
  have hev_eq (i : Idx) : eEdge b (zD z) i = edge b a.f i := by
    unfold eEdge edge Tvec dir
    have h0 (j : Idx) : zD z j 0 = deriv (a.f j) 0 := by
      simpa [iteratedDeriv_one] using hzD_lt4 j 0
    simp only [h0]
  -- `rows_tangent` connects `jac` to `cyclic`
  have hjac_eq (w : Six) : jac (rows a.X b) a.f a.u (tangent a.f w) =
      cyclic (dDiag (zX z) b (zD z)) (eEdge b (zD z)) w := by
    rw [rows_tangent a.stat.toRegularSurface a.zero]
    congr 1 <;> funext i
    · exact (hdv_eq i).symm
    · exact (hev_eq i).symm
  -- `rate a.u · v` is in the kernel of `cyclic` for EVERY `v : P`!
  have hrate_ker (v : P) : cyclic (dDiag (zX z) b (zD z)) (eEdge b (zD z)) (fun i => rate a.u i v) = 0 := by
    have hf1 : fderiv ℝ (rows a.X b ∘ contact a.f a.u) 0 v = 0 := by
      rw [← iteratedFDeriv_one_apply (fun _ => v), a.stat.flat 1, zero_apply]
    rw [fderiv_comp 0 ((rows_smooth a.X b).differentiable (by simp) _)
        (a.stat.regular.differentiableAt (by simp)), ContinuousLinearMap.comp_apply,
        contact_deriv a.stat.toRegularSurface, ← jac, hjac_eq] at hf1
    exact hf1
  -- Free coordinates `rate a.u (0, false) v = v 0`, `rate a.u (0, true) v = v 1`!
  have hrate_free (k : Bool) (v : P) : rate a.u (0, k) v = along k v := by
    have hlin : a.u (0, k) = (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) (if k then 1 else 0)).comp
        (EuclideanSpace.equiv (Fin 2) ℝ).toContinuousLinearMap := by
      funext w; rw [a.stat.free k]; cases k <;> rfl
    rw [rate, hlin, ContinuousLinearMap.fderiv]; cases k <;> rfl
  -- Step 1: `pDet4 b ≠ 0` by `cyclic_symm` + `a.stat.solve`!
  let ev : R36 →+* ℝ := (MvPolynomial.aeval z).toRingHom
  let H4 : Matrix (Fin 4) (Fin 4) ℝ := (pH4 b).map ev
  let B4 : Matrix (Fin 4) (Fin 2) ℝ := (pB4 b).map ev
  have hH4_inj : ∀ y : Fin 4 → ℝ, H4.mulVec y = 0 → y = 0 := by
    intro y hy
    let w : Six := fun i => match i with
      | (0, false) => 0 | (0, true) => 0
      | (1, false) => y 0 | (1, true) => y 1 | (2, false) => y 2 | (2, true) => y 3
    have hcyc_I4 (r : Fin 4) : cyclic (dDiag (zX z) b (zD z)) (eEdge b (zD z)) w (I4 r) = 0 := by
      rw [cyclic_I4_eq]
      have h1 : (fun k : Fin 4 => w (I4 k)) = y := by funext k; fin_cases k <;> rfl
      have h2 : (fun k : Fin 2 => w (I2 k)) = 0 := by funext k; fin_cases k <;> rfl
      rw [h1, h2, Matrix.mulVec_zero, Pi.zero_apply, add_zero]
      exact congrFun hy r
    have hcyc_I2 (v : P) :
        along false v * cyclic (dDiag (zX z) b (zD z)) (eEdge b (zD z)) w (0, false) +
        along true v * cyclic (dDiag (zX z) b (zD z)) (eEdge b (zD z)) w (0, true) = 0 := by
      have hsym := cyclic_symm (dDiag (zX z) b (zD z)) (eEdge b (zD z)) w (fun i => rate a.u i v)
      rw [hrate_ker v] at hsym
      have h0 : ∑ i : Idx, rate a.u i v * cyclic (dDiag (zX z) b (zD z)) (eEdge b (zD z)) w i = 0 := by
        simpa using hsym
      rw [Fintype.sum_prod_type, Fin.sum_univ_three] at h0
      simp only [Fintype.sum_bool, hrate_free] at h0
      have h10 := hcyc_I4 0; have h11 := hcyc_I4 1; have h20 := hcyc_I4 2; have h21 := hcyc_I4 3
      simp only [I4, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
        Matrix.tail_cons, Matrix.head_cons] at h10 h11 h20 h21
      rw [h10, h11, h20, h21] at h0
      linarith
    have hcyc0 : cyclic (dDiag (zX z) b (zD z)) (eEdge b (zD z)) w = 0 := by
      funext ⟨j, m⟩
      fin_cases j <;> cases m
      · have := hcyc_I2 e0; simpa [along, e0] using this
      · have := hcyc_I2 e1; simpa [along, e1] using this
      · exact hcyc_I4 0
      · exact hcyc_I4 1
      · exact hcyc_I4 2
      · exact hcyc_I4 3
    have hw0 : w = 0 := a.stat.solve w (fun k => by cases k <;> rfl) (by rw [hjac_eq, hcyc0])
    funext r; fin_cases r
    · exact congrFun hw0 (1, false)
    · exact congrFun hw0 (1, true)
    · exact congrFun hw0 (2, false)
    · exact congrFun hw0 (2, true)
  have hdet4_eq : H4.det = MvPolynomial.aeval z (pDet4 b) := (RingHom.map_det ev (pH4 b)).symm
  have hadj4_map : H4.adjugate = (pH4 b).adjugate.map ev := (RingHom.map_adjugate ev (pH4 b)).symm
  have hDet4_ne : MvPolynomial.aeval z (pDet4 b) ≠ 0 := by
    rw [← hdet4_eq]
    intro h0
    obtain ⟨y, hy_ne, hy0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
    exact hy_ne (hH4_inj y hy0)
  -- Step 2: `aeval z (pU b i r) = aeval z (pDet4 b) * rate a.u i (e_r)`!
  have hrate_pU (i : Idx) (r : Fin 2) :
      MvPolynomial.aeval z (pU b i r) =
        MvPolynomial.aeval z (pDet4 b) * rate a.u i (if r = 0 then e0 else e1) := by
    have heq4 : H4.mulVec (fun k => rate a.u (I4 k) (if r = 0 then e0 else e1)) =
        -(B4.mulVec (fun k => rate a.u (I2 k) (if r = 0 then e0 else e1))) := by
      funext j
      have hc := congrFun (hrate_ker (if r = 0 then e0 else e1)) (I4 j)
      rw [cyclic_I4_eq] at hc
      change H4.mulVec _ j + B4.mulVec _ j = 0 at hc
      simp only [Pi.neg_apply]; linarith
    have hI2_vec : (fun k : Fin 2 => rate a.u (I2 k) (if r = 0 then e0 else e1)) = Pi.single r 1 := by
      funext k; fin_cases r <;> fin_cases k <;> simp [I2, hrate_free, along, e0, e1]
    have hcol : B4.mulVec (fun k => rate a.u (I2 k) (if r = 0 then e0 else e1)) = fun k => B4 k r := by
      rw [hI2_vec]; funext k; fin_cases r <;> simp [Matrix.mulVec, dotProduct]
    rw [hcol] at heq4
    have hadj := congrArg H4.adjugate.mulVec heq4
    rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.mulVec_neg] at hadj
    have hdet_eq : H4.det = MvPolynomial.aeval z (pDet4 b) := hdet4_eq
    have hadj_map : H4.adjugate = (pH4 b).adjugate.map ev := hadj4_map
    rcases i with ⟨j, m⟩
    fin_cases j <;> cases m
    · fin_cases r <;> simp [pU, hrate_free, along, e0, e1]
    · fin_cases r <;> simp [pU, hrate_free, along, e0, e1]
    · have := congrFun hadj 0
      simp only [Pi.smul_apply, smul_eq_mul, Pi.neg_apply, hdet_eq, hadj_map, I4,
        Matrix.cons_val_zero] at this
      simpa [pU, Matrix.mulVec, dotProduct, map_neg, map_sum, map_mul, B4, ev] using this.symm
    · have := congrFun hadj 1
      simp only [Pi.smul_apply, smul_eq_mul, Pi.neg_apply, hdet_eq, hadj_map, I4,
        Matrix.cons_val_one] at this
      simpa [pU, Matrix.mulVec, dotProduct, map_neg, map_sum, map_mul, B4, ev] using this.symm
    · have := congrFun hadj 2
      simp only [Pi.smul_apply, smul_eq_mul, Pi.neg_apply, hdet_eq, hadj_map, I4,
        Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at this
      simpa [pU, Matrix.mulVec, dotProduct, map_neg, map_sum, map_mul, B4, ev] using this.symm
    · have := congrFun hadj 3
      simp only [Pi.smul_apply, smul_eq_mul, Pi.neg_apply, hdet_eq, hadj_map, I4,
        Matrix.cons_val_three, Matrix.tail_cons, Matrix.head_cons] at this
      simpa [pU, Matrix.mulVec, dotProduct, map_neg, map_sum, map_mul, B4, ev] using this.symm
  -- Step 3: `pDet5 b ≠ 0` by `binary_powers_linearIndependent` from `a.stat.normal` and `a.stat.separate`!
  have hnc_ne : ∀ i : Idx, normalCoeff a.X b i ≠ 0 := by
    obtain ⟨c, hc_ne, hc_eq⟩ := a.stat.normal
    intro i
    have h1 := hc_eq (Pi.single i 1) i
    rw [rows_slopes a.stat.toRegularSurface a.zero] at h1
    simp only [Pi.single_eq_same, mul_one] at h1
    rw [h1]; exact hc_ne i
  have hsep_rate : ∀ i k : Idx, i ≠ k →
      rate a.u i e0 * rate a.u k e1 - rate a.u i e1 * rate a.u k e0 ≠ 0 := by
    intro i k hik
    obtain ⟨v, hvk, hvi⟩ := a.stat.separate hik
    have hdecomp : v = v 0 • e0 + v 1 • e1 := by ext c; fin_cases c <;> simp [e0, e1]
    have hvi' : v 0 * rate a.u i e0 + v 1 * rate a.u i e1 ≠ 0 := by
      have h1 : rate a.u i v = v 0 * rate a.u i e0 + v 1 * rate a.u i e1 := by
        conv_lhs => rw [hdecomp]; rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      rwa [← h1]
    have hvk' : v 0 * rate a.u k e0 + v 1 * rate a.u k e1 = 0 := by
      have h1 : rate a.u k v = v 0 * rate a.u k e0 + v 1 * rate a.u k e1 := by
        conv_lhs => rw [hdecomp]; rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      rwa [← h1]
    intro hdet0
    have h0 : v 0 * (rate a.u i e0 * rate a.u k e1 - rate a.u i e1 * rate a.u k e0) = 0 := by
      rw [hdet0, mul_zero]
    have h1 : v 1 * (rate a.u i e0 * rate a.u k e1 - rate a.u i e1 * rate a.u k e0) = 0 := by
      rw [hdet0, mul_zero]
    have h2 : rate a.u k e1 * (v 0 * rate a.u i e0 + v 1 * rate a.u i e1) = 0 := by linear_combination h0 + rate a.u i e1 * hvk'
    have h3 : rate a.u k e0 * (v 0 * rate a.u i e0 + v 1 * rate a.u i e1) = 0 := by linear_combination -h1 + rate a.u i e0 * hvk'
    have hk1 : rate a.u k e1 = 0 := (mul_eq_zero.mp h2).resolve_right hvi'
    have hk0 : rate a.u k e0 = 0 := (mul_eq_zero.mp h3).resolve_right hvi'
    obtain ⟨w, _, hwk⟩ := a.stat.separate hik.symm
    have hw_dec : w = w 0 • e0 + w 1 • e1 := by ext c; fin_cases c <;> simp [e0, e1]
    have hwk0 : rate a.u k w = 0 := by
      rw [hw_dec, map_add, map_smul, map_smul, hk0, hk1]; simp
    exact hwk hwk0
  let M5 : Matrix (Fin 6) (Fin 6) ℝ := (pM5 b).map ev
  have hdet5_eq : M5.det = MvPolynomial.aeval z (pDet5 b) := (RingHom.map_det ev (pM5 b)).symm
  have hadj5_map : M5.adjugate = (pM5 b).adjugate.map ev := (RingHom.map_adjugate ev (pM5 b)).symm
  have hDet5_ne : MvPolynomial.aeval z (pDet5 b) ≠ 0 := by
    rw [← hdet5_eq]
    intro h0
    obtain ⟨v, hv_ne, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
    have hli := binary_powers_linearIndependent (n := 5) (S := Finset.univ)
      (by simp [Idx]) (α := fun i => rate a.u i e0) (β := fun i => rate a.u i e1)
      (fun i _ => by
        obtain ⟨k, hki⟩ : ∃ k : Idx, i ≠ k := ⟨(i.1, !i.2), by rcases i with ⟨j, s⟩; cases s <;> simp⟩
        have hd := hsep_rate i k hki
        by_contra hn; push Not at hn; rw [hn.1, hn.2] at hd; simp at hd)
      (fun i _ j _ hij => hsep_rate i j hij)
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    have hsum0 : ∑ i : (Finset.univ : Finset Idx),
        (normalCoeff a.X b i.1 * (MvPolynomial.aeval z (pDet4 b)) ^ 5 * v (idxEquiv.symm i.1)) •
        (fun m : Fin 6 => (rate a.u i.1 e0 + (m.val : ℝ) * rate a.u i.1 e1) ^ 5) = 0 := by
      funext m
      have hm := congrFun hv0 m
      simp only [M5, ev, Matrix.mulVec, dotProduct, Matrix.map_apply, pM5, Matrix.of_apply,
        AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Pi.zero_apply, map_mul, map_pow, map_add,
        aeval_pNc, hzX, MvPolynomial.aeval_C, eq_ratCast, Rat.cast_natCast, hrate_pU, h10, ↓reduceIte] at hm
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      rw [Finset.sum_coe_sort_eq_attach]
      rw [Finset.sum_attach (s := (Finset.univ : Finset Idx)) (f := fun i : Idx =>
        (normalCoeff a.X b i * MvPolynomial.aeval z (pDet4 b) ^ 5 * v (idxEquiv.symm i)) *
          (rate a.u i e0 + (m.val : ℝ) * rate a.u i e1) ^ 5)]
      rw [← Equiv.sum_comp idxEquiv]
      rw [← hm]
      apply Finset.sum_congr rfl; intro k _; simp only [Equiv.symm_apply_apply]; ring
    have hc := Fintype.linearIndependent_iff.mp hli _ hsum0
    apply hv_ne; funext k
    have hi := hc ⟨idxEquiv k, Finset.mem_univ _⟩
    simp only [Equiv.symm_apply_apply] at hi
    exact (mul_eq_zero.mp hi).resolve_left (mul_ne_zero (hnc_ne (idxEquiv k)) (pow_ne_zero 5 hDet4_ne))
  have hDenom_ne : MvPolynomial.aeval z (pDenom b) ≠ 0 := by
    rw [pDenom, map_mul]; exact mul_ne_zero hDet4_ne hDet5_ne
  -- Step 4: Stationary rows vanish at `z`
  have hrow0 : ∀ i : Idx, MvPolynomial.aeval z (pRow b i) = 0 := by
    intro i
    rw [aeval_pRow, hzX]
    have hf0 := a.stat.flat 0
    have h0 : rows a.X b (contact a.f a.u 0) i = 0 := by
      have := congrFun (ContinuousMultilinearMap.ext_iff.mp hf0 Fin.elim0) i
      simpa [iteratedFDeriv_zero_apply] using this
    unfold row0 Tvec
    have hd0 : zD z i 0 = deriv (a.f i) 0 := by simpa [iteratedDeriv_one] using hzD_lt4 i 0
    rw [hd0]
    simpa [rows, point, contact, a.stat.base, a.zero] using h0
  -- Step 5: `aeval (snocInv ...) (uS b i r) = rate a.u i e_r`
  have huS_eq (i : Idx) :
      MvPolynomial.aeval (snocInv (pDenom b) z) (uS b i 0) = rate a.u i e0 ∧
      MvPolynomial.aeval (snocInv (pDenom b) z) (uS b i 1) = rate a.u i e1 := by
    constructor
    · simp only [uS, map_mul, aeval_liftR, aeval_invDet4S b z hDenom_ne, hrate_pU i 0, ↓reduceIte]
      field_simp [hDet4_ne]
    · have h10 : (1 : Fin 2) ≠ 0 := by decide
      simp only [uS, map_mul, aeval_liftR, aeval_invDet4S b z hDenom_ne, hrate_pU i 1, h10, ↓reduceIte]
      field_simp [hDet4_ne]
  -- Step 6: `aeval (snocInv ...) (d4S b i) = iteratedDeriv 5 (a.f i) 0` via `row1d_derivs` & `action1d_derivs`!
  have hd4S_eq (i : Idx) :
      MvPolynomial.aeval (snocInv (pDenom b) z) (d4S b i) = iteratedDeriv 5 (a.f i) 0 := by
    let d_act : Jet5 := fun j k => iteratedDeriv (k.val + 1) (a.f j) 0
    have hd_act_low (j : Idx) (k : Fin 4) : d_act j ⟨k.val, by omega⟩ = zD z j ⟨k.val, by omega⟩ :=
      (hzD_lt4 j k).symm
    -- For each ray `m : Fin 6`, consider `q_m i t := a.u i (t • rayVal m.val)`!
    have hray_R5 (m : Fin 6) :
        ∑ j : Idx, normalCoeff a.X b j * iteratedDeriv 5 (a.f j) 0 *
            (rate a.u j e0 + (m.val : ℝ) * rate a.u j e1) ^ 5 =
          -MvPolynomial.aeval (snocInv (pDenom b) z) (R5ZeroS b (x1RayS b m) (x2RayS b m) (x3RayS b m)) := by
      let v : P := rayVal m.val
      let q : Idx → ℝ → ℝ := fun j t => a.u j (t • v)
      have hv_dec : v = (1 : ℝ) • e0 + (m.val : ℝ) • e1 := by
        ext c; fin_cases c <;> simp [v, rayVal, e0, e1]
      have hq_sm (j : Idx) : ContDiffAt ℝ ∞ (q j) 0 := by
        have hlin : ContDiffAt ℝ ∞ (fun t : ℝ => t • v) 0 :=
          ((ContinuousLinearMap.id ℝ ℝ).smulRight v).contDiff.contDiffAt
        have hsm0 : ContDiffAt ℝ ∞ (a.u j) ((0 : ℝ) • v) := by rw [zero_smul]; exact a.stat.smooth j
        exact hsm0.comp (0 : ℝ) hlin
      have hq0 (j : Idx) : q j 0 = 0 := by simp [q, a.stat.base j]
      have hq_free (k : Bool) : q (0, k) = fun t => t * along k v := funext fun t => by
        simp [q, a.stat.free k, along]
      have hq_x1 (j : Idx) : iteratedDeriv 1 (q j) 0 = rate a.u j e0 + (m.val : ℝ) * rate a.u j e1 := by
        rw [iteratedDeriv_one]
        have hd : HasDerivAt (q j) (rate a.u j v) 0 := by
          have h1 : HasDerivAt (fun t : ℝ => t • v) v 0 := by
            simpa using (hasDerivAt_id (0 : ℝ)).smul_const v
          have h2 : HasFDerivAt (a.u j) (rate a.u j) ((0 : ℝ) • v) := by
            rw [zero_smul]
            exact ((a.stat.smooth j).differentiableAt (by simp)).hasFDerivAt
          exact h2.comp_hasDerivAt 0 h1
        rw [hd.deriv, hv_dec, map_add, map_smul, map_smul]; simp
      have hq_x2_free (k : Bool) : iteratedDeriv 2 (q (0, k)) 0 = 0 := by
        rw [hq_free k, iteratedDeriv_succ', iteratedDeriv_one]
        have : deriv (fun t : ℝ => t * along k v) = fun _ => along k v := funext fun t => by
          have hd : HasDerivAt (fun y : ℝ => y * along k v) (1 * along k v) t :=
            (hasDerivAt_id t).mul_const (along k v)
          rw [hd.deriv, one_mul]
        rw [this, deriv_const]
      have hq_x3_free (k : Bool) : iteratedDeriv 3 (q (0, k)) 0 = 0 := by
        rw [hq_free k, iteratedDeriv_succ', iteratedDeriv_succ', iteratedDeriv_one]
        have : deriv (fun t : ℝ => t * along k v) = fun _ => along k v := funext fun t => by
          have hd : HasDerivAt (fun y : ℝ => y * along k v) (1 * along k v) t :=
            (hasDerivAt_id t).mul_const (along k v)
          rw [hd.deriv, one_mul]
        rw [this]; simp
      -- `row1d a.X b a.f q j` vanishes to all orders at `0`!
      have hrow1d_eq (j : Idx) : row1d a.X b a.f q j = fun t => (rows a.X b ∘ contact a.f a.u) (t • v) j := rfl
      have hrow1d_zero (j : Idx) (n : ℕ) : iteratedDeriv n (row1d a.X b a.f q j) 0 = 0 := by
        have hsm : ContDiffAt ℝ ∞ (rows a.X b ∘ contact a.f a.u) 0 :=
          a.stat.rows.comp 0 a.stat.regular
        have hcomp := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Idx => ℝ) j).iteratedFDeriv_comp_left
          hsm (i := n) (by simp)
        have h0_f : iteratedFDeriv ℝ n (fun y => (rows a.X b ∘ contact a.f a.u) y j) 0 = 0 := by
          change iteratedFDeriv ℝ n ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Idx => ℝ) j) ∘
            (rows a.X b ∘ contact a.f a.u)) 0 = 0
          rw [hcomp, a.stat.flat n]; ext w; simp
        rw [hrow1d_eq j]
        have hline : iteratedDeriv n (fun t : ℝ => (rows a.X b ∘ contact a.f a.u) (t • v) j) 0 =
            iteratedFDeriv ℝ n (fun y => (rows a.X b ∘ contact a.f a.u) y j) 0 (fun _ => v) := by
          have hsm_j : ContDiffAt ℝ ∞ (fun y => (rows a.X b ∘ contact a.f a.u) y j) 0 :=
            (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Idx => ℝ) j).contDiff.contDiffAt.comp 0 hsm
          simpa using iteratedDeriv_line_eq n v hsm_j
        rw [hline, h0_f]; simp
      have hrow0_act (j : Idx) : row0 a.X b d_act j = 0 := by
        have h := hrow0 j
        rw [aeval_pRow, hzX] at h
        have hd0 : zD z j 0 = d_act j 0 := (hd_act_low j 0).symm
        unfold row0 Tvec at h ⊢
        rwa [hd0] at h
      -- Compare `x1, x2, x3` of `q` with `aeval (snocInv ...) (x1RayS, x2RayS, x3RayS)`!
      have hx1_eq (j : Idx) : MvPolynomial.aeval (snocInv (pDenom b) z) (x1RayS b m j) = iteratedDeriv 1 (q j) 0 := by
        rw [hq_x1 j]
        simp [x1RayS, huS_eq j]
      have hrow_d (j : Idx) := row1d_derivs a.zero a.stat.graph hq_sm hq0 hrow0_act j
      have hdv_act : dDiag a.X b d_act = dDiag (zX z) b (zD z) := by
        funext j; rw [hdv_eq j]; rfl
      have hev_act : eEdge b d_act = eEdge b (zD z) := by
        funext j
        have hd0 (k : Idx) : d_act k 0 = zD z k 0 := hd_act_low k 0
        simp only [eEdge, Tvec, hd0]
      have hcyc1 : cyclic (dDiag a.X b d_act) (eEdge b d_act) (fun j => iteratedDeriv 1 (q j) 0) = 0 := by
        funext j; rw [← (hrow_d j).1, hrow1d_zero j 1]; rfl
      -- Identify `rhs2S` and `x2RayS`!
      have hpDS_eval (j : Idx) (k : Fin 4) :
          MvPolynomial.aeval (snocInv (pDenom b) z) (pDS j k) = d_act j ⟨k.val, by omega⟩ := by
        rw [pDS, aeval_liftR, aeval_pD, ← hd_act_low j k]
      have hTvec_eval (j : Idx) (c : Fin 2) :
          MvPolynomial.aeval (snocInv (pDenom b) z) (pTvecS b j c) = Tvec b d_act j c := by
        have hd0 : zD z j 0 = d_act j 0 := (hd_act_low j 0).symm
        rw [pTvecS, aeval_liftR, aeval_pT]; simp only [Tvec, hd0]
      have hDotS_eval (u v : Fin 2 → S37) (U V : P)
          (hu : ∀ c, MvPolynomial.aeval (snocInv (pDenom b) z) (u c) = U c)
          (hv : ∀ c, MvPolynomial.aeval (snocInv (pDenom b) z) (v c) = V c) :
          MvPolynomial.aeval (snocInv (pDenom b) z) (pDotS u v) = inner ℝ U V := by
        simp only [pDotS, map_add, map_mul, hu, hv, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
          Fin.sum_univ_two, star_trivial]
        ring
      have hγ1_eval (j : Idx) (c : Fin 2) :
          MvPolynomial.aeval (snocInv (pDenom b) z) (γ1S b (x1RayS b m) j c) =
            γ1 b d_act (fun k => iteratedDeriv 1 (q k) 0) j c := by
        simp [γ1S, γ1, hTvec_eval, hx1_eq]
      have hrhs2_eval (j : Idx) :
          MvPolynomial.aeval (snocInv (pDenom b) z) (rhs2S b (x1RayS b m) j) =
            rhs2 a.X b d_act (fun k => iteratedDeriv 1 (q k) 0) j := by
        unfold rhs2S rhs2
        simp only [map_add, map_mul, map_pow, map_ofNat, pNcS, aeval_liftR, aeval_pNc, hzX,
          hpDS_eval, MvPolynomial.aeval_C, eq_ratCast, pSign_cast, hx1_eq]
        have hd1 : MvPolynomial.aeval (snocInv (pDenom b) z)
            (pDotS (fun c => MvPolynomial.C (pBasisVec (!(b j)) c))
              (fun c => γ1S b (x1RayS b m) (forward j) c - γ1S b (x1RayS b m) (back j) c)) =
            inner ℝ (basisVec (!(b j)))
              (γ1 b d_act (fun k => iteratedDeriv 1 (q k) 0) (forward j) -
               γ1 b d_act (fun k => iteratedDeriv 1 (q k) 0) (back j)) :=
          hDotS_eval _ _ _ _ (fun c => by simp [pBasisVec_cast]) fun c => by simp [hγ1_eval]
        have hd2 : MvPolynomial.aeval (snocInv (pDenom b) z)
            (pDotS (pTvecS b j)
              (fun c => (pDS (forward j) 1 * x1RayS b m (forward j) ^ 2) * MvPolynomial.C (pBasisVec (!(b (forward j))) c) -
                        (pDS (back j) 1 * x1RayS b m (back j) ^ 2) * MvPolynomial.C (pBasisVec (!(b (back j))) c))) =
            inner ℝ (Tvec b d_act j)
              ((d_act (forward j) 1 * iteratedDeriv 1 (q (forward j)) 0 ^ 2) • basisVec (!(b (forward j))) -
               (d_act (back j) 1 * iteratedDeriv 1 (q (back j)) 0 ^ 2) • basisVec (!(b (back j)))) :=
          hDotS_eval _ _ _ _ (hTvec_eval j) fun c => by
            simp only [map_sub, map_mul, map_pow, hpDS_eval, hx1_eq, MvPolynomial.aeval_C, eq_ratCast,
              pBasisVec_cast, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; rfl
        rw [hd1, hd2]; rfl
      have hsolve4_unique (rhs : Idx → S37) (x_act : Six)
          (hfree : x_act (0, false) = 0 ∧ x_act (0, true) = 0)
          (heq : ∀ r : Fin 4, cyclic (dDiag a.X b d_act) (eEdge b d_act) x_act (I4 r) =
            MvPolynomial.aeval (snocInv (pDenom b) z) (rhs (I4 r))) :
          ∀ j : Idx, MvPolynomial.aeval (snocInv (pDenom b) z) (solve4S b rhs j) = x_act j := by
        have hvec : H4.mulVec (fun k => x_act (I4 k)) = fun k => MvPolynomial.aeval (snocInv (pDenom b) z) (rhs (I4 k)) := by
          funext r
          have h1 := heq r
          rw [hdv_act, hev_act, cyclic_I4_eq] at h1
          have h2 : (fun k : Fin 2 => x_act (I2 k)) = 0 := by
            funext k; fin_cases k <;> [exact hfree.1; exact hfree.2]
          rw [h2, Matrix.mulVec_zero, Pi.zero_apply, add_zero] at h1
          exact h1
        have hadj := congrArg H4.adjugate.mulVec hvec
        rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec] at hadj
        have hdet_eq : H4.det = MvPolynomial.aeval z (pDet4 b) := hdet4_eq
        have hadj_map : H4.adjugate = (pH4 b).adjugate.map ev := hadj4_map
        have hnum_r (r : Fin 4) : MvPolynomial.aeval (snocInv (pDenom b) z)
            (((pH4 b).adjugate.map liftR).mulVec (fun k => rhs (I4 k)) r) =
            MvPolynomial.aeval z (pDet4 b) * x_act (I4 r) := by
          have h0 := congrFun hadj r
          simp only [Pi.smul_apply, smul_eq_mul, hdet_eq, hadj_map] at h0
          rw [h0]
          simp [Matrix.mulVec, dotProduct, map_sum, map_mul, aeval_liftR, ev]
        intro ⟨j, s⟩; fin_cases j <;> cases s
        · simp [solve4S, hfree.1]
        · simp [solve4S, hfree.2]
        · have h0 : MvPolynomial.aeval (snocInv (pDenom b) z)
              (((pH4 b).adjugate.map liftR).mulVec (fun k => rhs (I4 k)) 0) =
              MvPolynomial.aeval z (pDet4 b) * x_act (1, false) := hnum_r 0
          simp only [solve4S, map_mul, aeval_invDet4S b z hDenom_ne, h0]
          field_simp [hDet4_ne]; rfl
        · have h1 : MvPolynomial.aeval (snocInv (pDenom b) z)
              (((pH4 b).adjugate.map liftR).mulVec (fun k => rhs (I4 k)) 1) =
              MvPolynomial.aeval z (pDet4 b) * x_act (1, true) := hnum_r 1
          simp only [solve4S, map_mul, aeval_invDet4S b z hDenom_ne, h1]
          field_simp [hDet4_ne]; rfl
        · have h2 : MvPolynomial.aeval (snocInv (pDenom b) z)
              (((pH4 b).adjugate.map liftR).mulVec (fun k => rhs (I4 k)) 2) =
              MvPolynomial.aeval z (pDet4 b) * x_act (2, false) := hnum_r 2
          simp only [solve4S, map_mul, aeval_invDet4S b z hDenom_ne, h2]
          field_simp [hDet4_ne]; rfl
        · have h3 : MvPolynomial.aeval (snocInv (pDenom b) z)
              (((pH4 b).adjugate.map liftR).mulVec (fun k => rhs (I4 k)) 3) =
              MvPolynomial.aeval z (pDet4 b) * x_act (2, true) := hnum_r 3
          simp only [solve4S, map_mul, aeval_invDet4S b z hDenom_ne, h3]
          field_simp [hDet4_ne]; rfl
      have hx2_eq (j : Idx) : MvPolynomial.aeval (snocInv (pDenom b) z) (x2RayS b m j) = iteratedDeriv 2 (q j) 0 := by
        unfold x2RayS
        exact hsolve4_unique (fun i => -rhs2S b (x1RayS b m) i) (fun k => iteratedDeriv 2 (q k) 0)
          ⟨hq_x2_free false, hq_x2_free true⟩ (fun r => by
            have h2 := (hrow_d (I4 r)).2.1
            rw [hrow1d_zero (I4 r) 2] at h2
            rw [map_neg, hrhs2_eval]; linarith) j
      have hγ2_eval (j : Idx) (c : Fin 2) :
          MvPolynomial.aeval (snocInv (pDenom b) z) (γ2S b (x1RayS b m) (x2RayS b m) j c) =
            γ2 b d_act (fun k => iteratedDeriv 1 (q k) 0) (fun k => iteratedDeriv 2 (q k) 0) j c := by
        simp only [γ2S, γ2, map_add, map_mul, map_pow, hx1_eq, hx2_eq, hTvec_eval, hpDS_eval,
          MvPolynomial.aeval_C, eq_ratCast, pBasisVec_cast, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; rfl
      have hrhs3_eval (j : Idx) :
          MvPolynomial.aeval (snocInv (pDenom b) z) (rhs3S b (x1RayS b m) (x2RayS b m) j) =
            rhs3 a.X b d_act (fun k => iteratedDeriv 1 (q k) 0) (fun k => iteratedDeriv 2 (q k) 0) j := by
        unfold rhs3S rhs3
        simp only [map_add, map_mul, map_pow, map_ofNat, pNcS, aeval_liftR, aeval_pNc, hzX,
          hpDS_eval, MvPolynomial.aeval_C, eq_ratCast, pSign_cast, hx1_eq, hx2_eq]
        have hd1 : MvPolynomial.aeval (snocInv (pDenom b) z)
            (pDotS (fun c => MvPolynomial.C (pBasisVec (!(b j)) c))
              (fun c => γ1S b (x1RayS b m) (forward j) c - γ1S b (x1RayS b m) (back j) c)) =
            inner ℝ (basisVec (!(b j)))
              (γ1 b d_act (fun k => iteratedDeriv 1 (q k) 0) (forward j) -
               γ1 b d_act (fun k => iteratedDeriv 1 (q k) 0) (back j)) :=
          hDotS_eval _ _ _ _ (fun c => by simp [pBasisVec_cast]) fun c => by simp [hγ1_eval]
        have hd2 : MvPolynomial.aeval (snocInv (pDenom b) z)
            (pDotS (fun c => MvPolynomial.C (pBasisVec (!(b j)) c))
              (fun c => γ2S b (x1RayS b m) (x2RayS b m) (forward j) c - γ2S b (x1RayS b m) (x2RayS b m) (back j) c)) =
            inner ℝ (basisVec (!(b j)))
              (γ2 b d_act (fun k => iteratedDeriv 1 (q k) 0) (fun k => iteratedDeriv 2 (q k) 0) (forward j) -
               γ2 b d_act (fun k => iteratedDeriv 1 (q k) 0) (fun k => iteratedDeriv 2 (q k) 0) (back j)) :=
          hDotS_eval _ _ _ _ (fun c => by simp [pBasisVec_cast]) fun c => by simp [hγ2_eval]
        have hd3 : MvPolynomial.aeval (snocInv (pDenom b) z)
            (pDotS (pTvecS b j)
              (fun c => (3 * pDS (forward j) 1 * x1RayS b m (forward j) * x2RayS b m (forward j) +
                          pDS (forward j) 2 * x1RayS b m (forward j) ^ 3) * MvPolynomial.C (pBasisVec (!(b (forward j))) c) -
                        (3 * pDS (back j) 1 * x1RayS b m (back j) * x2RayS b m (back j) +
                          pDS (back j) 2 * x1RayS b m (back j) ^ 3) * MvPolynomial.C (pBasisVec (!(b (back j))) c))) =
            inner ℝ (Tvec b d_act j)
              ((3 * d_act (forward j) 1 * iteratedDeriv 1 (q (forward j)) 0 * iteratedDeriv 2 (q (forward j)) 0 +
                d_act (forward j) 2 * iteratedDeriv 1 (q (forward j)) 0 ^ 3) • basisVec (!(b (forward j))) -
               (3 * d_act (back j) 1 * iteratedDeriv 1 (q (back j)) 0 * iteratedDeriv 2 (q (back j)) 0 +
                d_act (back j) 2 * iteratedDeriv 1 (q (back j)) 0 ^ 3) • basisVec (!(b (back j)))) :=
          hDotS_eval _ _ _ _ (hTvec_eval j) fun c => by
            simp only [map_sub, map_add, map_mul, map_pow, map_ofNat, hpDS_eval, hx1_eq, hx2_eq,
              MvPolynomial.aeval_C, eq_ratCast, pBasisVec_cast, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; rfl
        rw [hd1, hd2, hd3]; rfl
      have hx3_eq (j : Idx) : MvPolynomial.aeval (snocInv (pDenom b) z) (x3RayS b m j) = iteratedDeriv 3 (q j) 0 := by
        unfold x3RayS
        exact hsolve4_unique (fun i => -rhs3S b (x1RayS b m) (x2RayS b m) i) (fun k => iteratedDeriv 3 (q k) 0)
          ⟨hq_x3_free false, hq_x3_free true⟩ (fun r => by
            have h3 := (hrow_d (I4 r)).2.2
            rw [hrow1d_zero (I4 r) 3] at h3
            rw [map_neg, hrhs3_eval]; linarith) j
      -- Evaluate `R5ZeroS` = `R5 a.X b (zeroJet 4 d_act) x1 x2 x3`!
      have hR50_eval : MvPolynomial.aeval (snocInv (pDenom b) z) (R5ZeroS b (x1RayS b m) (x2RayS b m) (x3RayS b m)) =
          R5 a.X b (zeroJet 4 d_act) (fun k => iteratedDeriv 1 (q k) 0)
            (fun k => iteratedDeriv 2 (q k) 0) (fun k => iteratedDeriv 3 (q k) 0) := by
        unfold R5ZeroS R5
        simp only [map_add, map_mul, map_sum, map_ofNat, MvPolynomial.aeval_C, eq_ratCast, pSign_cast]
        have hs1 : ∀ k : Idx, MvPolynomial.aeval (snocInv (pDenom b) z)
            (pDotS (γ5Red0S b (x1RayS b m) (x2RayS b m) (x3RayS b m) k)
              (fun c => pXS (forward k) c - pXS (back k) c)) =
            inner ℝ (γ5Red b (zeroJet 4 d_act) (fun l => iteratedDeriv 1 (q l) 0)
              (fun l => iteratedDeriv 2 (q l) 0) (fun l => iteratedDeriv 3 (q l) 0) k)
              (a.X (forward k) - a.X (back k)) := fun k =>
          hDotS_eval _ _ _ _ (fun c => by
            have h14 : (1 : Fin 5) ≠ 4 := by decide
            have h24 : (2 : Fin 5) ≠ 4 := by decide
            have h34 : (3 : Fin 5) ≠ 4 := by decide
            have hd1 : MvPolynomial.aeval (snocInv (pDenom b) z) (pDS k 1) = d_act k 1 := hpDS_eval k 1
            have hd2 : MvPolynomial.aeval (snocInv (pDenom b) z) (pDS k 2) = d_act k 2 := hpDS_eval k 2
            have hd3 : MvPolynomial.aeval (snocInv (pDenom b) z) (pDS k 3) = d_act k 3 := hpDS_eval k 3
            simp only [γ5Red0S, γ5Red, zeroJet, h14, h24, h34, ↓reduceIte, map_add, map_mul, map_pow, map_ofNat,
              hd1, hd2, hd3, hx1_eq, hx2_eq, hx3_eq, MvPolynomial.aeval_C, eq_ratCast, pBasisVec_cast,
              PiLp.smul_apply, smul_eq_mul]
            ring)
            fun c => by simp [pXS, aeval_liftR, aeval_pX, hzX]
        have hs2 : ∀ k : Idx, MvPolynomial.aeval (snocInv (pDenom b) z)
            (pDotS (γ4RedS b (x1RayS b m) (x2RayS b m) (x3RayS b m) k)
              (fun c => γ1S b (x1RayS b m) (forward k) c - γ1S b (x1RayS b m) (back k) c)) =
            inner ℝ (γ4Red b (zeroJet 4 d_act) (fun l => iteratedDeriv 1 (q l) 0)
              (fun l => iteratedDeriv 2 (q l) 0) (fun l => iteratedDeriv 3 (q l) 0) k)
              (γ1 b (zeroJet 4 d_act) (fun l => iteratedDeriv 1 (q l) 0) (forward k) -
               γ1 b (zeroJet 4 d_act) (fun l => iteratedDeriv 1 (q l) 0) (back k)) := fun k =>
          hDotS_eval _ _ _ _ (fun c => by
            simp only [γ4RedS, γ4Red, zeroJet, map_add, map_mul, map_pow, map_ofNat, hpDS_eval,
              hx1_eq, hx2_eq, hx3_eq, MvPolynomial.aeval_C, eq_ratCast, pBasisVec_cast, PiLp.smul_apply, smul_eq_mul]; rfl)
            fun c => by simp only [map_sub, hγ1_eval]; rfl
        have hγ3_eval (k : Idx) (c : Fin 2) :
            MvPolynomial.aeval (snocInv (pDenom b) z) (γ3S b (x1RayS b m) (x2RayS b m) (x3RayS b m) k c) =
              γ3 b (zeroJet 4 d_act) (fun l => iteratedDeriv 1 (q l) 0)
                (fun l => iteratedDeriv 2 (q l) 0) (fun l => iteratedDeriv 3 (q l) 0) k c := by
          simp only [γ3S, γ3, zeroJet, map_add, map_mul, map_pow, map_ofNat, hpDS_eval, hTvec_eval,
            hx1_eq, hx2_eq, hx3_eq, MvPolynomial.aeval_C, eq_ratCast, pBasisVec_cast, PiLp.add_apply,
            PiLp.smul_apply, smul_eq_mul]; rfl
        have hs3a : ∀ j : Fin 3, MvPolynomial.aeval (snocInv (pDenom b) z)
            (pDotS (γ3S b (x1RayS b m) (x2RayS b m) (x3RayS b m) (j, true))
              (fun c => γ2S b (x1RayS b m) (x2RayS b m) (j + 1, false) c - γ2S b (x1RayS b m) (x2RayS b m) (j, false) c)) =
            inner ℝ (γ3 b (zeroJet 4 d_act) (fun l => iteratedDeriv 1 (q l) 0)
              (fun l => iteratedDeriv 2 (q l) 0) (fun l => iteratedDeriv 3 (q l) 0) (j, true))
              (γ2 b (zeroJet 4 d_act) (fun l => iteratedDeriv 1 (q l) 0) (fun l => iteratedDeriv 2 (q l) 0) (j + 1, false) -
               γ2 b (zeroJet 4 d_act) (fun l => iteratedDeriv 1 (q l) 0) (fun l => iteratedDeriv 2 (q l) 0) (j, false)) := fun j =>
          hDotS_eval _ _ _ _ (hγ3_eval (j, true)) fun c => by simp only [map_sub, hγ2_eval]; rfl
        have hs3b : ∀ j : Fin 3, MvPolynomial.aeval (snocInv (pDenom b) z)
            (pDotS (γ2S b (x1RayS b m) (x2RayS b m) (j, true))
              (fun c => γ3S b (x1RayS b m) (x2RayS b m) (x3RayS b m) (j + 1, false) c -
                        γ3S b (x1RayS b m) (x2RayS b m) (x3RayS b m) (j, false) c)) =
            inner ℝ (γ2 b (zeroJet 4 d_act) (fun l => iteratedDeriv 1 (q l) 0) (fun l => iteratedDeriv 2 (q l) 0) (j, true))
              (γ3 b (zeroJet 4 d_act) (fun l => iteratedDeriv 1 (q l) 0)
                (fun l => iteratedDeriv 2 (q l) 0) (fun l => iteratedDeriv 3 (q l) 0) (j + 1, false) -
               γ3 b (zeroJet 4 d_act) (fun l => iteratedDeriv 1 (q l) 0)
                (fun l => iteratedDeriv 2 (q l) 0) (fun l => iteratedDeriv 3 (q l) 0) (j, false)) := fun j =>
          hDotS_eval _ _ _ _ (fun c => by rw [hγ2_eval]; rfl) fun c => by simp only [map_sub, hγ3_eval]; rfl
        simp only [hs1, hs2, hs3a, hs3b]
      -- Now `iteratedDeriv 5 (action1d a.X b a.f q) 0 = 0` from `deriv_action1d` + `hrow1d_zero`!
      have hact5 : iteratedDeriv 5 (action1d a.X b a.f q) 0 = 0 := by
        rw [iteratedDeriv_succ']
        have hd_eq : deriv (action1d a.X b a.f q) =ᶠ[𝓝 (0 : ℝ)]
            fun s => ∑ k : Idx, row1d a.X b a.f q k s * deriv (q k) s :=
          deriv_action1d a.stat.graph hq_sm hq0
        rw [hd_eq.iteratedDeriv_eq (n := 4)]
        have hrow_sm_all (k : Idx) : ContDiffAt ℝ ∞ (row1d a.X b a.f q k) 0 := by
          have h1 : ContDiffAt ℝ ∞ (rows a.X b ∘ contact a.f a.u) 0 := a.stat.rows.comp 0 a.stat.regular
          have h2 : ContDiffAt ℝ ∞ (fun y => (rows a.X b ∘ contact a.f a.u) y k) ((0 : ℝ) • v) := by
            rw [zero_smul]
            exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Idx => ℝ) k).contDiff.contDiffAt.comp 0 h1
          have hlin : ContDiffAt ℝ ∞ (fun t : ℝ => t • v) 0 :=
            ((ContinuousLinearMap.id ℝ ℝ).smulRight v).contDiff.contDiffAt
          change ContDiffAt ℝ ∞ ((fun y => (rows a.X b ∘ contact a.f a.u) y k) ∘ fun t : ℝ => t • v) 0
          exact h2.comp (0 : ℝ) hlin
        have hsum_d : iteratedDeriv 4 (fun s => ∑ k : Idx, row1d a.X b a.f q k s * deriv (q k) s) 0 =
            ∑ k : Idx, iteratedDeriv 4 (fun s => row1d a.X b a.f q k s * deriv (q k) s) 0 := by
          have hsm_k (k : Idx) : ContDiffAt ℝ ∞ (fun s => row1d a.X b a.f q k s * deriv (q k) s) 0 := by
            have hdq : ContDiffAt ℝ ∞ (deriv (q k)) 0 := by
              simpa [iteratedDeriv_one] using contDiffAt_iteratedDeriv' (hq_sm k) 1
            exact (hrow_sm_all k).mul hdq
          exact iteratedDeriv_fun_sum (fun k _ => (hsm_k k).of_le (by simp))
        rw [hsum_d]
        apply Finset.sum_eq_zero; intro k _
        have hdq : ContDiffAt ℝ ∞ (deriv (q k)) 0 := by
          simpa [iteratedDeriv_one] using contDiffAt_iteratedDeriv' (hq_sm k) 1
        have hrow_sm : ContDiffAt ℝ ∞ (row1d a.X b a.f q k) 0 := hrow_sm_all k
        rw [iteratedDeriv_fun_mul (hrow_sm.of_le (by simp)) (hdq.of_le (by simp))]
        apply Finset.sum_eq_zero; intro r _
        rw [hrow1d_zero k r, mul_zero, zero_mul]
      have hact := (action1d_derivs a.zero a.stat.graph hq_sm hq0 hrow0_act hcyc1).2.2
      rw [hact5] at hact
      rw [R5_split] at hact
      rw [hR50_eval]
      have hsum_eq : ∑ j : Idx, normalCoeff a.X b j * d_act j 4 * iteratedDeriv 1 (q j) 0 ^ 5 =
          ∑ j : Idx, normalCoeff a.X b j * iteratedDeriv 5 (a.f j) 0 *
            (rate a.u j e0 + (m.val : ℝ) * rate a.u j e1) ^ 5 :=
        Finset.sum_congr rfl fun j _ => by simp [d_act, hq_x1 j]
      linarith
    -- Now apply Cramer's rule to `M5 * (iteratedDeriv 5 (a.f (idxEquiv ·)) 0) = (pDet4)^5 * (-R5ZeroS)`!
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    have hM5_vec : M5.mulVec (fun k => iteratedDeriv 5 (a.f (idxEquiv k)) 0) =
        fun m => (MvPolynomial.aeval z (pDet4 b)) ^ 5 *
          (-MvPolynomial.aeval (snocInv (pDenom b) z) (R5ZeroS b (x1RayS b m) (x2RayS b m) (x3RayS b m))) := by
      funext m
      rw [← hray_R5 m, ← Equiv.sum_comp idxEquiv, Finset.mul_sum]
      simp only [Matrix.mulVec, dotProduct, M5, ev, Matrix.map_apply, pM5, Matrix.of_apply,
        AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_mul, map_pow, map_add, aeval_pNc, hzX,
        MvPolynomial.aeval_C, eq_ratCast, Rat.cast_natCast, hrate_pU, h10, ↓reduceIte]
      apply Finset.sum_congr rfl; intro k _; ring
    have hadj := congrArg M5.adjugate.mulVec hM5_vec
    rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec] at hadj
    have hi := congrFun hadj (idxEquiv.symm i)
    simp only [Pi.smul_apply, smul_eq_mul, hdet5_eq, hadj5_map, Equiv.apply_symm_apply] at hi
    simp only [d4S, map_mul, map_pow, aeval_liftR, aeval_invDet5S b z hDenom_ne]
    have hnum : MvPolynomial.aeval z (pDet4 b) ^ 5 *
        MvPolynomial.aeval (snocInv (pDenom b) z)
          (((pM5 b).adjugate.map liftR).mulVec (fun m => -R5ZeroS b (x1RayS b m) (x2RayS b m) (x3RayS b m)) (idxEquiv.symm i)) =
        MvPolynomial.aeval z (pDet5 b) * iteratedDeriv 5 (a.f i) 0 := by
      rw [hi]
      simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, map_sum, map_mul, map_neg, Matrix.map_apply,
        aeval_liftR, ev, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      apply Finset.sum_congr rfl; intro m _; ring
    rw [hnum]; field_simp [hDet5_ne]
  exact ⟨hDet4_ne, hDet5_ne, hrow0, huS_eq, hd4S_eq⟩

/-- If a `C^2` map `Z : P → Inputs` near `0` satisfies the two PDEs `∂_r Z = Vreal b r Z` with
`pDenom b ≠ 0` and `pRow b i = 0`, then every polynomial in `Gstep b n` vanishes along `Z` near `0`. -/
private lemma eval_Gstep_zero_of_pde (b : Axis) (Z : P → Inputs)
    (hZ_sm : ContDiffAt ℝ 2 Z 0)
    (hZ_pde : ∀ᶠ y in 𝓝 (0 : P),
      MvPolynomial.aeval (Z y) (pDenom b) ≠ 0 ∧
      (∀ i : Idx, MvPolynomial.aeval (Z y) (pRow b i) = 0) ∧
      HasDerivAt (fun t : ℝ => Z (y + t • (!₂[1, 0] : P))) (Vreal b 0 (Z y)) 0 ∧
      HasDerivAt (fun t : ℝ => Z (y + t • (!₂[0, 1] : P))) (Vreal b 1 (Z y)) 0) :
    ∀ n : ℕ, ∀ g ∈ Gstep b n, ∀ᶠ y in 𝓝 (0 : P),
      MvPolynomial.aeval (snocInv (pDenom b) (Z y)) g = 0 := by
  let e0 : P := !₂[1, 0]
  let e1 : P := !₂[0, 1]
  have hline_tendsto (y v : P) : Tendsto (fun t : ℝ => y + t • v) (𝓝 (0 : ℝ)) (𝓝 y) := by
    simpa using ((tendsto_id : Tendsto id (𝓝 (0 : ℝ)) (𝓝 (0 : ℝ))).smul_const v).const_add y
  intro n
  induction n with
  | zero =>
    intro g hg
    simp only [Gstep, G0, Finset.mem_union, Finset.mem_singleton, Finset.mem_image,
      Finset.mem_univ, true_and] at hg
    rcases hg with (rfl | ⟨i, rfl⟩) | ⟨a, rfl⟩
    · filter_upwards [hZ_pde] with y ⟨hDen, _, _, _⟩
      simp only [map_sub, map_mul, aeval_liftR, MvPolynomial.aeval_X, snocInv_wIdx, map_one]
      exact sub_eq_zero.mpr (mul_inv_cancel₀ hDen)
    · filter_upwards [hZ_pde] with y ⟨_, hrow, _, _⟩
      rw [aeval_liftR]; exact hrow i
    · filter_upwards [hZ_pde.eventually_nhds, hZ_sm.eventually (by decide)] with y hy hsm_y
      obtain ⟨hDen, _, hd0, hd1⟩ := hy.self_of_nhds
      have hder01 : HasDerivAt (fun t : ℝ => Vreal b 1 (Z (y + t • e0)) a)
          (MvPolynomial.aeval (snocInv (pDenom b) (Z y)) (derS b 0 (VS b 1 a))) 0 := by
        have hDen0 : MvPolynomial.aeval ((fun t : ℝ => Z (y + t • e0)) 0) (pDenom b) ≠ 0 := by
          simpa using hDen
        have hd0' : HasDerivAt (fun t : ℝ => Z (y + t • e0)) (Vreal b 0 ((fun t : ℝ => Z (y + t • e0)) 0)) 0 := by
          simpa using hd0
        have h := hasDerivAt_aeval_derS b 0 (VS b 1 a) (z := fun t : ℝ => Z (y + t • e0)) (t := (0 : ℝ)) hDen0 hd0'
        simpa [Vreal] using h
      have hder10 : HasDerivAt (fun t : ℝ => Vreal b 0 (Z (y + t • e1)) a)
          (MvPolynomial.aeval (snocInv (pDenom b) (Z y)) (derS b 1 (VS b 0 a))) 0 := by
        have hDen1 : MvPolynomial.aeval ((fun t : ℝ => Z (y + t • e1)) 0) (pDenom b) ≠ 0 := by
          simpa using hDen
        have hd1' : HasDerivAt (fun t : ℝ => Z (y + t • e1)) (Vreal b 1 ((fun t : ℝ => Z (y + t • e1)) 0)) 0 := by
          simpa using hd1
        have h := hasDerivAt_aeval_derS b 1 (VS b 0 a) (z := fun t : ℝ => Z (y + t • e1)) (t := (0 : ℝ)) hDen1 hd1'
        simpa [Vreal] using h
      have hZa_sm : ContDiffAt ℝ 2 (fun x : P => Z x a) y :=
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 36 => ℝ) a).contDiff.contDiffAt (n := (2 : ℕ∞ω))).comp y hsm_y
      have hV1_eq : (fun w : P => Vreal b 1 (Z w) a) =ᶠ[𝓝 y] fun w => fderiv ℝ (fun x => Z x a) w e1 := by
        filter_upwards [hy, hZa_sm.eventually (by decide)] with w ⟨_, _, _, hdw1⟩ hsm_w
        have h1 : HasDerivAt (fun t : ℝ => Z (w + t • e1) a) (Vreal b 1 (Z w) a) 0 :=
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 36 => ℝ) a).hasFDerivAt.comp_hasDerivAt 0 hdw1
        have h2 : HasDerivAt (fun t : ℝ => Z (w + t • e1) a) (fderiv ℝ (fun x => Z x a) w e1) 0 := by
          have hline : HasDerivAt (fun t : ℝ => w + t • e1) e1 0 := by
            simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e1).const_add w
          have hfd : HasFDerivAt (fun x => Z x a) (fderiv ℝ (fun x => Z x a) w) (w + (0 : ℝ) • e1) := by
            rw [zero_smul, add_zero]; exact (hsm_w.differentiableAt (by decide)).hasFDerivAt
          exact hfd.comp_hasDerivAt 0 hline
        exact h1.unique h2
      have hV0_eq : (fun w : P => Vreal b 0 (Z w) a) =ᶠ[𝓝 y] fun w => fderiv ℝ (fun x => Z x a) w e0 := by
        filter_upwards [hy, hZa_sm.eventually (by decide)] with w ⟨_, _, hdw0, _⟩ hsm_w
        have h1 : HasDerivAt (fun t : ℝ => Z (w + t • e0) a) (Vreal b 0 (Z w) a) 0 :=
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 36 => ℝ) a).hasFDerivAt.comp_hasDerivAt 0 hdw0
        have h2 : HasDerivAt (fun t : ℝ => Z (w + t • e0) a) (fderiv ℝ (fun x => Z x a) w e0) 0 := by
          have hline : HasDerivAt (fun t : ℝ => w + t • e0) e0 0 := by
            simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e0).const_add w
          have hfd : HasFDerivAt (fun x => Z x a) (fderiv ℝ (fun x => Z x a) w) (w + (0 : ℝ) • e0) := by
            rw [zero_smul, add_zero]; exact (hsm_w.differentiableAt (by decide)).hasFDerivAt
          exact hfd.comp_hasDerivAt 0 hline
        exact h1.unique h2
      have h2nd_01 : HasDerivAt (fun t : ℝ => fderiv ℝ (fun x => Z x a) (y + t • e0) e1)
          (fderiv ℝ (fderiv ℝ (fun x => Z x a)) y e0 e1) 0 := by
        have hline : HasDerivAt (fun t : ℝ => y + t • e0) e0 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e0).const_add y
        have hfd : HasFDerivAt (fderiv ℝ (fun x => Z x a)) (fderiv ℝ (fderiv ℝ (fun x => Z x a)) y) (y + (0 : ℝ) • e0) := by
          rw [zero_smul, add_zero]
          exact ((hZa_sm.fderiv_right (m := 1) (by norm_num)).differentiableAt (by decide)).hasFDerivAt
        exact (ContinuousLinearMap.apply ℝ ℝ e1).hasFDerivAt.comp_hasDerivAt 0 (hfd.comp_hasDerivAt 0 hline)
      have h2nd_10 : HasDerivAt (fun t : ℝ => fderiv ℝ (fun x => Z x a) (y + t • e1) e0)
          (fderiv ℝ (fderiv ℝ (fun x => Z x a)) y e1 e0) 0 := by
        have hline : HasDerivAt (fun t : ℝ => y + t • e1) e1 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e1).const_add y
        have hfd : HasFDerivAt (fderiv ℝ (fun x => Z x a)) (fderiv ℝ (fderiv ℝ (fun x => Z x a)) y) (y + (0 : ℝ) • e1) := by
          rw [zero_smul, add_zero]
          exact ((hZa_sm.fderiv_right (m := 1) (by norm_num)).differentiableAt (by decide)).hasFDerivAt
        exact (ContinuousLinearMap.apply ℝ ℝ e0).hasFDerivAt.comp_hasDerivAt 0 (hfd.comp_hasDerivAt 0 hline)
      have heq01 : MvPolynomial.aeval (snocInv (pDenom b) (Z y)) (derS b 0 (VS b 1 a)) =
          fderiv ℝ (fderiv ℝ (fun x => Z x a)) y e0 e1 :=
        (hder01.congr_of_eventuallyEq (Filter.EventuallyEq.symm ((hline_tendsto y e0).eventually hV1_eq))).unique h2nd_01
      have heq10 : MvPolynomial.aeval (snocInv (pDenom b) (Z y)) (derS b 1 (VS b 0 a)) =
          fderiv ℝ (fderiv ℝ (fun x => Z x a)) y e1 e0 :=
        (hder10.congr_of_eventuallyEq (Filter.EventuallyEq.symm ((hline_tendsto y e1).eventually hV0_eq))).unique h2nd_10
      have hsym := hZa_sm.isSymmSndFDerivAt (by norm_num) e0 e1
      rw [map_sub, heq01, heq10, hsym, sub_self]
  | succ n ih =>
    intro g hg
    simp only [Gstep, Finset.mem_union, Finset.mem_image] at hg
    rcases hg with (hg | ⟨p, hp, rfl⟩) | ⟨p, hp, rfl⟩
    · exact ih g hg
    · filter_upwards [(ih p hp).eventually_nhds, hZ_pde] with y hy ⟨hDen, _, hd0, _⟩
      have hDen0 : MvPolynomial.aeval ((fun t : ℝ => Z (y + t • e0)) 0) (pDenom b) ≠ 0 := by
        simpa using hDen
      have hd0' : HasDerivAt (fun t : ℝ => Z (y + t • e0)) (Vreal b 0 ((fun t : ℝ => Z (y + t • e0)) 0)) 0 := by
        simpa using hd0
      have hder := hasDerivAt_aeval_derS b 0 p (z := fun t : ℝ => Z (y + t • e0)) (t := (0 : ℝ)) hDen0 hd0'
      simp only [zero_smul, add_zero] at hder
      have hconst0 : (fun t : ℝ => MvPolynomial.aeval (snocInv (pDenom b) (Z (y + t • e0))) p) =ᶠ[𝓝 (0 : ℝ)] 0 :=
        (hline_tendsto y e0).eventually hy
      exact (hder.congr_of_eventuallyEq hconst0.symm).unique (hasDerivAt_const 0 0)
    · filter_upwards [(ih p hp).eventually_nhds, hZ_pde] with y hy ⟨hDen, _, _, hd1⟩
      have hDen1 : MvPolynomial.aeval ((fun t : ℝ => Z (y + t • e1)) 0) (pDenom b) ≠ 0 := by
        simpa using hDen
      have hd1' : HasDerivAt (fun t : ℝ => Z (y + t • e1)) (Vreal b 1 ((fun t : ℝ => Z (y + t • e1)) 0)) 0 := by
        simpa using hd1
      have hder := hasDerivAt_aeval_derS b 1 p (z := fun t : ℝ => Z (y + t • e1)) (t := (0 : ℝ)) hDen1 hd1'
      simp only [zero_smul, add_zero] at hder
      have hconst0 : (fun t : ℝ => MvPolynomial.aeval (snocInv (pDenom b) (Z (y + t • e1))) p) =ᶠ[𝓝 (0 : ℝ)] 0 :=
        (hline_tendsto y e1).eventually hy
      exact (hder.congr_of_eventuallyEq hconst0.symm).unique (hasDerivAt_const 0 0)

/-- **Necessity of `eqsProp2` and `ineqsProp2`**: every open triangular family `Family F Ω 3 U`
on a smooth positively curved planar pair admits a point `s ∈ U` with local contact graphs whose
36 fourth-jet coordinates satisfy `eqsProp2 b = 0` and `ineqsProp2 b > 0`! -/
theorem prop2_necessity {F : Gauge 2} (hF : SmoothNorm F) {Ω : Set P} (hΩ : Domain Ω) (hp : Positive Ω)
    {U : Set (State 2)} (hu : Family F Ω 3 U) :
    ∃ s ∈ U, ∃ b : Axis, ∃ f : Arcs, LocalGraphs F Ω s b f ∧
      let z := jetCoords (atContact F Ω s) f
      (∀ p ∈ eqsProp2 b, MvPolynomial.aeval z p = 0) ∧
      (∀ q ∈ ineqsProp2 b, 0 < MvPolynomial.aeval z q) := by
  -- Pick an `Independent` point `s ∈ U` via `V3.Planar.germ_rigidity` + `family_not_null`!
  obtain ⟨Good, _, hgr⟩ := V3.Planar.germ_rigidity
  obtain ⟨W, hW_open, hW_null, hW_good⟩ := (hgr F hF Ω hΩ hp).2 U hu
  have hUW_nonempty : (U ∩ W).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hsub : U ⊆ U \ W := fun s hs => ⟨hs, fun hW => Set.eq_empty_iff_forall_notMem.mp hemp s ⟨hs, hW⟩⟩
    exact family_not_null le_rfl hF hΩ.1 hu (hW_null.mono hsub)
  obtain ⟨s, hsU, hsW⟩ := hUW_nonempty
  -- Actually `independent_exists` / `dependent_null` directly gives `s ∈ U` with `Independent F Ω s`!
  have hdep_null : CollisionNull F Ω {t ∈ U | ¬ Independent F Ω t} :=
    (V3.Planar.dependent_null hF hΩ hp).mono fun t ⟨htU, hni⟩ => ⟨hu.2.2 t htU, hni⟩
  have hind_nonempty : {t ∈ U | Independent F Ω t}.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hsub : U ⊆ {t ∈ U | ¬ Independent F Ω t} := fun t ht =>
      ⟨ht, fun hi => Set.eq_empty_iff_forall_notMem.mp hemp t ⟨ht, hi⟩⟩
    exact family_not_null le_rfl hF hΩ.1 hu (hdep_null.mono hsub)
  obtain ⟨s, hsU, hsInd⟩ := hind_nonempty
  obtain ⟨b, f, S, hOS⟩ := V3.Planar.open_sheet hF hΩ hu hsU hsInd
  refine ⟨s, hsU, b, f, hOS.graphs, ?_, ?_⟩
  -- Part A: All equations in `eqsProp2 b` vanish at `z₀ = jetCoords (atContact F Ω s) f`!
  · let u := parameters F Ω s b S
    let Z : P → Inputs := fun y =>
      jetCoords (atContact F Ω (S y)) (fun i => recenter (f i) (u i y))
    have hZ0 : Z 0 = jetCoords (atContact F Ω s) f := by
      have hS0 : S 0 = s := hOS.base
      have hu0 (i : Idx) : u i 0 = 0 := (hOS.regular hOS.graphs).base i
      funext a
      simp only [Z, jetCoords, hS0]
      rcases Sheet.slot.symm a with ⟨i, c | k⟩
      · rfl
      · simp only [Sum.elim_inr, hu0 i]
        exact V3.Planar.recenter_jet (f i) 0 k.val
    -- Near `0 ∈ P`, `S y` gives a valid `Sheet b` with data `Z y`!
    have hsheet_near : ∀ᶠ y in 𝓝 (0 : P),
        ∃ a : Sheet b, jetCoords a.X a.f = Z y ∧
          (∀ i : Idx, a.X i = arc (atContact F Ω s i) (b i) (f i) (u i y) ∧
            ContDiffAt ℝ ∞ (f i) (u i y) ∧
            HasFDerivAt (u i) (rate a.u i) y ∧
            a.f i = recenter (f i) (u i y)) := by
      have hall : ∀ᶠ y in 𝓝 (0 : P), ∀ i : Idx,
          arc (atContact F Ω s i) (b i) (f i) (u i y) = atContact F Ω (S y) i ∧
          ContDiffAt ℝ ∞ (f i) (u i y) := by
        rw [eventually_all]; intro i
        filter_upwards [hOS.param_near i, hOS.local_arc hOS.graphs i] with y hy ha
        unfold u; rw [hy]; exact ⟨ha.atPoint, ha.smooth⟩
      filter_upwards [hOS.nearby, hall] with y hn ha
      let a : Sheet b := ⟨atContact F Ω (S y), fun i => recenter (f i) (u i y),
        parameters F Ω (S y) b (translated S y), fun i => (hn.1.graphs i).2.1,
        hn.1.sheet hn.1.graphs hn.1.sep⟩
      refine ⟨a, rfl, fun i => ⟨(ha i).1.symm, (ha i).2, ?_, rfl⟩⟩
      have hfd : HasFDerivAt (u i) (fderiv ℝ (u i) y) y := (hn.2 i).hasFDerivAt
      have hrate_eq : fderiv ℝ (u i) y = rate a.u i :=
        (V3.Planar.shifted_rate F Ω s b S y i (hn.2 i)).symm
      rwa [hrate_eq] at hfd
    -- Directional PDE `∂_r Z(y) = Vreal b r (Z y)` near `0 ∈ P`!
    let e0 : P := !₂[1, 0]
    let e1 : P := !₂[0, 1]
    have hZ_pde : ∀ᶠ y in 𝓝 (0 : P),
        MvPolynomial.aeval (Z y) (pDenom b) ≠ 0 ∧
        (∀ i : Idx, MvPolynomial.aeval (Z y) (pRow b i) = 0) ∧
        HasDerivAt (fun t : ℝ => Z (y + t • e0)) (Vreal b 0 (Z y)) 0 ∧
        HasDerivAt (fun t : ℝ => Z (y + t • e1)) (Vreal b 1 (Z y)) 0 := by
      filter_upwards [hsheet_near.eventually_nhds] with y hy
      obtain ⟨a, haZ, hap⟩ := hy.self_of_nhds
      obtain ⟨hD4, hD5, hrow, huS, hd4S⟩ := sheet_eval_algebra a
      rw [haZ] at hD4 hD5 hrow huS hd4S
      have hDen : MvPolynomial.aeval (Z y) (pDenom b) ≠ 0 := by
        rw [pDenom, map_mul]; exact mul_ne_zero hD4 hD5
      have hZ_dir (r : Fin 2) :
          HasDerivAt (fun t : ℝ => Z (y + t • (if r = 0 then e0 else e1))) (Vreal b r (Z y)) 0 := by
        let er : P := if r = 0 then e0 else e1
        rw [hasDerivAt_pi]
        intro slotIdx
        rcases hslot : Sheet.slot.symm slotIdx with ⟨i, c | k⟩
        · have hcoord_ev : (fun t : ℝ => Z (y + t • er) slotIdx) =ᶠ[𝓝 (0 : ℝ)]
              fun t : ℝ => arc (atContact F Ω s i) (b i) (f i) (u i (y + t • er)) c := by
            have hcont : Tendsto (fun t : ℝ => y + t • er) (𝓝 (0 : ℝ)) (𝓝 y) := by
              simpa using ((tendsto_id : Tendsto id (𝓝 (0 : ℝ)) (𝓝 (0 : ℝ))).smul_const er).const_add y
            filter_upwards [hcont.eventually hy] with t ⟨at_, hatZ, hatp⟩
            have h1 : Z (y + t • er) slotIdx = at_.X i c := by
              rw [← hatZ]; simp [jetCoords, hslot]
            rw [h1, (hatp i).1]
          have hline : HasDerivAt (fun t : ℝ => y + t • er) er 0 := by
            simpa using ((hasDerivAt_id (0 : ℝ)).smul_const er).const_add y
          have hu_d : HasDerivAt (fun t : ℝ => u i (y + t • er)) (rate a.u i er) 0 := by
            have h1 : HasFDerivAt (u i) (rate a.u i) (y + (0 : ℝ) • er) := by
              rw [zero_smul, add_zero]; exact (hap i).2.2.1
            exact h1.comp_hasDerivAt 0 hline
          have hf_d : HasDerivAt (f i) (deriv (f i) (u i y)) (u i y) :=
            ((hap i).2.1.differentiableAt (by simp)).hasDerivAt
          have hfq_d : HasDerivAt (fun t : ℝ => f i (u i (y + t • er))) (deriv (f i) (u i y) * rate a.u i er) 0 := by
            have hf_d' : HasDerivAt (f i) (deriv (f i) (u i y)) (u i (y + (0 : ℝ) • er)) := by
              rw [zero_smul, add_zero]; exact hf_d
            exact hf_d'.comp 0 hu_d
          have harc_d : HasDerivAt (fun t : ℝ => arc (atContact F Ω s i) (b i) (f i) (u i (y + t • er)) c)
              (rate a.u i er * velocity (b i) (deriv (f i) (u i y)) c) 0 := by
            have hdecomp : (fun t : ℝ => arc (atContact F Ω s i) (b i) (f i) (u i (y + t • er)) c) =
                fun t : ℝ => atContact F Ω s i c +
                  (u i (y + t • er) * basisVec (b i) c + f i (u i (y + t • er)) * basisVec (!(b i)) c) := by
              funext t; simp [arc, basisVec]; cases b i <;> fin_cases c <;> simp
            rw [hdecomp]
            have hd := ((hu_d.mul_const (basisVec (b i) c)).add (hfq_d.mul_const (basisVec (!(b i)) c))).const_add (atContact F Ω s i c)
            convert hd using 1
            simp only [velocity, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
          have hd0_eq : zD (Z y) i 0 = deriv (f i) (u i y) := by
            rw [← haZ]
            change zD (jetCoords a.X a.f) i ⟨(0 : Fin 4).val, by omega⟩ = _
            rw [zD_jetCoords a.X a.f i 0, (hap i).2.2.2]
            change iteratedDeriv (0 + 1) (recenter (f i) (u i y)) 0 = deriv (f i) (u i y)
            rw [V3.Planar.recenter_jet (f i) (u i y) 0, iteratedDeriv_one]
          have hu_r : MvPolynomial.aeval (snocInv (pDenom b) (Z y)) (uS b i r) = rate a.u i er := by
            fin_cases r
            · exact (huS i).1
            · exact (huS i).2
          have hval : Vreal b r (Z y) slotIdx = rate a.u i er * velocity (b i) (deriv (f i) (u i y)) c := by
            simp only [Vreal, VS, hslot, map_mul, pTvecS, aeval_liftR, aeval_pT, hu_r, Tvec, hd0_eq]
          rw [hval]
          exact harc_d.congr_of_eventuallyEq hcoord_ev
        · have hcoord_ev : (fun t : ℝ => Z (y + t • er) slotIdx) =ᶠ[𝓝 (0 : ℝ)]
              fun t : ℝ => iteratedDeriv (k.val + 1) (f i) (u i (y + t • er)) :=
            Filter.Eventually.of_forall fun t => by
              simp only [Z, jetCoords, hslot, Sum.elim_inr]
              exact V3.Planar.recenter_jet (f i) (u i (y + t • er)) k.val
          have hline : HasDerivAt (fun t : ℝ => y + t • er) er 0 := by
            simpa using ((hasDerivAt_id (0 : ℝ)).smul_const er).const_add y
          have hu_d : HasDerivAt (fun t : ℝ => u i (y + t • er)) (rate a.u i er) 0 := by
            have h1 : HasFDerivAt (u i) (rate a.u i) (y + (0 : ℝ) • er) := by
              rw [zero_smul, add_zero]; exact (hap i).2.2.1
            exact h1.comp_hasDerivAt 0 hline
          have hdk_d : HasDerivAt (iteratedDeriv (k.val + 1) (f i))
              (iteratedDeriv (k.val + 2) (f i) (u i y)) (u i y) := by
            have hsucc : iteratedDeriv (k.val + 2) (f i) (u i y) = deriv (iteratedDeriv (k.val + 1) (f i)) (u i y) := by
              rw [iteratedDeriv_succ]
            rw [hsucc]
            exact ((contDiffAt_iteratedDeriv' (hap i).2.1 (k.val + 1)).differentiableAt (by simp)).hasDerivAt
          have hcomp_d : HasDerivAt (fun t : ℝ => iteratedDeriv (k.val + 1) (f i) (u i (y + t • er)))
              (iteratedDeriv (k.val + 2) (f i) (u i y) * rate a.u i er) 0 := by
            have hdk_d' : HasDerivAt (iteratedDeriv (k.val + 1) (f i))
                (iteratedDeriv (k.val + 2) (f i) (u i y)) (u i (y + (0 : ℝ) • er)) := by
              rw [zero_smul, add_zero]; exact hdk_d
            exact hdk_d'.comp 0 hu_d
          have hu_r : MvPolynomial.aeval (snocInv (pDenom b) (Z y)) (uS b i r) = rate a.u i er := by
            fin_cases r
            · exact (huS i).1
            · exact (huS i).2
          have hval : Vreal b r (Z y) slotIdx = iteratedDeriv (k.val + 2) (f i) (u i y) * rate a.u i er := by
            fin_cases k
            · simp only [Vreal, VS, hslot, map_mul, pDS, aeval_liftR, aeval_pD, hu_r]
              rw [← haZ, zD_jetCoords a.X a.f i 1, (hap i).2.2.2]
              exact congrArg (· * _) (V3.Planar.recenter_jet (f i) (u i y) 1)
            · simp only [Vreal, VS, hslot, map_mul, pDS, aeval_liftR, aeval_pD, hu_r]
              rw [← haZ, zD_jetCoords a.X a.f i 2, (hap i).2.2.2]
              exact congrArg (· * _) (V3.Planar.recenter_jet (f i) (u i y) 2)
            · simp only [Vreal, VS, hslot, map_mul, pDS, aeval_liftR, aeval_pD, hu_r]
              rw [← haZ, zD_jetCoords a.X a.f i 3, (hap i).2.2.2]
              exact congrArg (· * _) (V3.Planar.recenter_jet (f i) (u i y) 3)
            · simp only [Vreal, VS, hslot, map_mul, hd4S i, hu_r, (hap i).2.2.2]
              exact congrArg (· * _) (V3.Planar.recenter_jet (f i) (u i y) 4)
          rw [hval]
          exact hcomp_d.congr_of_eventuallyEq hcoord_ev
      exact ⟨hDen, hrow, by simpa using hZ_dir 0, by simpa using hZ_dir 1⟩
    -- Smoothness of `Z` near `0` (so Schwarz symmetry holds for `[V₀, V₁](Z y) = 0`!)
    have hZ_sm : ContDiffAt ℝ ∞ Z 0 := by
      rw [contDiffAt_pi]
      intro slotIdx
      rcases hslot : Sheet.slot.symm slotIdx with ⟨i, c | k⟩
      · have heq : (fun y : P => Z y slotIdx) =ᶠ[𝓝 (0 : P)]
            fun y : P => arc (atContact F Ω s i) (b i) (f i) (u i y) c := by
          filter_upwards [hsheet_near] with y ⟨a, haZ, hap⟩
          rw [← haZ]; simp only [jetCoords, hslot, Sum.elim_inl]; exact congrArg (fun p : P => p c) (hap i).1
        apply ContDiffAt.congr_of_eventuallyEq _ heq
        have hu_sm : ContDiffAt ℝ ∞ (u i) 0 := (hOS.regular hOS.graphs).smooth i
        have hf_sm : ContDiffAt ℝ ∞ (f i) (u i 0) := by
          rw [show u i 0 = 0 from (hOS.regular hOS.graphs).base i]; exact (hOS.graphs i).2.2.1.self_of_nhds
        have hdecomp : (fun y : P => arc (atContact F Ω s i) (b i) (f i) (u i y) c) =
            fun y => atContact F Ω s i c + (u i y * basisVec (b i) c + f i (u i y) * basisVec (!(b i)) c) := by
          funext y; simp [arc, basisVec]; cases b i <;> fin_cases c <;> simp
        rw [hdecomp]
        exact contDiffAt_const.add ((hu_sm.mul contDiffAt_const).add ((hf_sm.comp 0 hu_sm).mul contDiffAt_const))
      · have heq : (fun y : P => Z y slotIdx) =ᶠ[𝓝 (0 : P)]
            fun y : P => iteratedDeriv (k.val + 1) (f i) (u i y) := by
          filter_upwards [hsheet_near] with y _
          simp only [Z, jetCoords, hslot, Sum.elim_inr]
          exact V3.Planar.recenter_jet (f i) (u i y) k.val
        apply ContDiffAt.congr_of_eventuallyEq _ heq
        have hu_sm : ContDiffAt ℝ ∞ (u i) 0 := (hOS.regular hOS.graphs).smooth i
        have hdk_sm : ContDiffAt ℝ ∞ (iteratedDeriv (k.val + 1) (f i)) (u i 0) := by
          rw [show u i 0 = 0 from (hOS.regular hOS.graphs).base i]
          exact contDiffAt_iteratedDeriv' (hOS.graphs i).2.2.1.self_of_nhds (k.val + 1)
        exact hdk_sm.comp 0 hu_sm
    have hG_van := eval_Gstep_zero_of_pde b Z (hZ_sm.of_le (by simp)) hZ_pde
    have hD0 : MvPolynomial.aeval (jetCoords (atContact F Ω s) f) (pDenom b) ≠ 0 := by
      rw [← hZ0]; exact hZ_pde.self_of_nhds.1
    rw [eval_eqsProp2_iff b hD0]
    intro g hg
    rw [← hZ0]
    exact (hG_van (stabIdx b) g hg).self_of_nhds
  -- Part B: All strict geometric inequalities in `ineqsProp2 b` hold at `z₀ = jetCoords (atContact F Ω s) f`!
  · let z := jetCoords (atContact F Ω s) f
    have htri : s ∈ triangles F Ω := hu.2.2 s hsU
    have hzX : zX z = atContact F Ω s := funext (zX_jetCoords _ _)
    have hzD_lt4 (i : Idx) (k : Fin 4) : zD z i ⟨k.val, by omega⟩ = iteratedDeriv (k.val + 1) (f i) 0 :=
      zD_jetCoords _ _ i k
    have hD0 : MvPolynomial.aeval z (pDenom b) ≠ 0 := by
      let a0 : Sheet b := ⟨atContact F Ω s, f, parameters F Ω s b S,
        fun i => (hOS.graphs i).2.1, hOS.sheet hOS.graphs hOS.sep⟩
      have ha0 := sheet_eval_algebra a0
      rw [pDenom, map_mul]; exact mul_ne_zero ha0.1 ha0.2.1
    -- Strict positive curvature `-dv i > 0` via `triangle_curv_signs` + `graph_curved`!
    obtain ⟨hnc_ne, _, hcurv_t, hcurv_f⟩ := triangle_curv_signs hF hΩ htri hOS.graphs
    have hcurv : ∀ i : Idx, 0 < MvPolynomial.aeval z (-pDv b i) := by
      intro ⟨j, m⟩
      rw [map_neg, aeval_pDv, hzX]
      have hd1 : zD z (j, m) 1 = iteratedDeriv 2 (f (j, m)) 0 := hzD_lt4 (j, m) 1
      change 0 < -(normalCoeff (atContact F Ω s) b (j, m) * zD z (j, m) 1)
      rw [hd1]
      cases m
      · have hle : dDiag (atContact F Ω s) b (fun i k => iteratedDeriv (k.val + 1) (f i) 0) (j, false) ≤ 0 := hcurv_f j
        have hne2 : iteratedDeriv 2 (f (j, false)) 0 ≠ 0 := graph_curved hp (hOS.graphs (j, false))
        have hne : normalCoeff (atContact F Ω s) b (j, false) * iteratedDeriv 2 (f (j, false)) 0 ≠ 0 :=
          mul_ne_zero (hnc_ne (j, false)) hne2
        have hlt : normalCoeff (atContact F Ω s) b (j, false) * iteratedDeriv 2 (f (j, false)) 0 < 0 :=
          lt_of_le_of_ne hle hne
        linarith
      · have hlt : normalCoeff (atContact F Ω s) b (j, true) * iteratedDeriv 2 (f (j, true)) 0 < 0 := hcurv_t j
        linarith
    -- Dual body `Polar.ball H` and `Surround (sides F Ω s)`
    obtain ⟨H, hH, _, hdual_eq, hm_polar⟩ := polar_support hF
    have hΩH : Domain (Polar.ball H) := Polar.ball_domain le_rfl hH
    have hpH : Positive (Polar.ball H) := Polar.ball_positive hH
    have hq_mem (j : Fin 3) : atContact F Ω s (j, false) ∈ frontier Ω := (hOS.graphs (j, false)).1
    have hp_mem (j : Fin 3) : atContact F Ω s (j, true) ∈ frontier (Polar.ball H) := by
      rw [← hdual_eq]; exact (hOS.graphs (j, true)).1
    -- Outward normals `jumps` (table) and `sides` (dual ball)
    have htab_outer (j : Fin 3) : IsOuter Ω (atContact F Ω s (j, false)) (jumps F Ω s j) := by
      have hh := cycle_step htri (j - 1)
      rw [sub_add_cancel] at hh
      exact Polar.jump_normal (ContinuousLinearEquiv.refl ℝ _) hF hh
    have hdual_outer (j : Fin 3) : IsOuter (Polar.ball H) (atContact F Ω s (j, true)) (sides F Ω s j) := by
      obtain ⟨r, hr, heq⟩ := sides_eq htri j
      have h := hm_polar _ (cycle_step htri j).1.2.1
      refine ⟨_, Polar.level_defining hH h.1, r, hr, ?_⟩
      rw [show atContact F Ω s (j, true) = momVector F (cycle F Ω s j).2 from rfl, heq, map_smul,
        Polar.level_deriv hH (unit_ne_zero h.1), h.2]
    have htab_max (j : Fin 3) : ∀ w ∈ closure Ω,
        inner ℝ (jumps F Ω s j) w ≤ inner ℝ (jumps F Ω s j) (atContact F Ω s (j, false)) := by
      obtain ⟨g, hg, r, hr, he⟩ := htab_outer j
      exact Polar.normal_max hΩ (hq_mem j) hg hr he
    have hdual_max (j : Fin 3) : ∀ w ∈ closure (Polar.ball H),
        inner ℝ (sides F Ω s j) w ≤ inner ℝ (sides F Ω s j) (atContact F Ω s (j, true)) := by
      obtain ⟨g, hg, r, hr, he⟩ := hdual_outer j
      exact Polar.normal_max hΩH (hp_mem j) hg hr he
    -- Strict supporting inequality on any strictly convex smooth domain `D` (`Domain D ∧ Positive D`):
    have hstrict_dom {D : Set P} (hD_dom : Domain D) (hD_pos : Positive D)
        {x y ν : P} (hx : x ∈ frontier D) (hy : y ∈ closure D) (hxy : y ≠ x)
        (hν : ∀ w ∈ closure D, inner ℝ ν w ≤ inner ℝ ν x) (hν_ne : ν ≠ 0) :
        0 < inner ℝ ν (x - y) := by
      have hle : inner ℝ ν y ≤ inner ℝ ν x := hν y hy
      rw [inner_sub_right]
      refine sub_pos.mpr (lt_of_le_of_ne hle ?_)
      intro heq
      let w : P := y - x
      have hw_ne : w ≠ 0 := sub_ne_zero.mpr hxy
      let p : ℝ → P := fun t => x + t • w
      have hp_cl : ∀ t ∈ Icc (0 : ℝ) 1, p t ∈ closure D := by
        intro t ht
        have hcvx : Convex ℝ (closure D) := hD_dom.2.closure
        have h1 : (1 - t) • x + t • y = p t := by dsimp [p, w]; module
        rw [← h1]
        exact hcvx hx.1 hy (sub_nonneg.mpr ht.2) ht.1 (by ring)
      have hp_not_mem : ∀ t : ℝ, p t ∉ D := by
        intro t ht
        obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hD_dom.1.2.2.1 (p t) ht
        have hνp : 0 < ‖ν‖ := norm_pos_iff.mpr hν_ne
        have hpt : p t + (r / (2 * ‖ν‖)) • ν ∈ D := by
          apply hball
          rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
              Real.norm_of_nonneg (by positivity)]
          have : r / (2 * ‖ν‖) * ‖ν‖ = r / 2 := by field_simp [hνp.ne']
          linarith
        have hle_p := hν _ (subset_closure hpt)
        have hinner_pt : inner ℝ ν (p t) = inner ℝ ν x := by
          dsimp [p, w]; rw [inner_add_right, real_inner_smul_right, inner_sub_right, heq]; ring
        rw [inner_add_right, hinner_pt, real_inner_smul_right, real_inner_self_eq_norm_sq] at hle_p
        have hpos_term : 0 < r / (2 * ‖ν‖) * ‖ν‖ ^ 2 := by positivity
        linarith
      obtain ⟨g, ⟨hg0, _, hg_ev⟩, hpos⟩ := hD_pos x hx
      have hp_tend : Tendsto p (𝓝 (0 : ℝ)) (𝓝 x) := by
        simpa [p] using ((tendsto_id : Tendsto id (𝓝 (0 : ℝ)) (𝓝 (0 : ℝ))).smul_const w).const_add x
      obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.mem_nhds_iff.mp (hp_tend.eventually hg_ev.eventually_nhds)
      let δ₁ : ℝ := min (δ / 2) 1
      have hδ₁_pos : 0 < δ₁ := lt_min (half_pos hδ_pos) zero_lt_one
      have hgp_zero : ∀ t ∈ Icc (0 : ℝ) δ₁, g (p t) = 0 := by
        intro t ht
        have ht_ball : t ∈ Metric.ball (0 : ℝ) δ := by
          rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
          exact lt_of_le_of_lt (ht.2.trans (min_le_left _ _)) (half_lt_self hδ_pos)
        have hnh : ∀ᶠ z in 𝓝 (p t), ContDiffAt ℝ ∞ g z ∧ (z ∈ D ↔ g z < 0) := hδ_ball ht_ball
        have hge : 0 ≤ g (p t) := not_lt.mp fun hlt => hp_not_mem t (hnh.self_of_nhds.2.mpr hlt)
        have hle0 : g (p t) ≤ 0 := by
          by_contra hgt
          have hgt' : 0 < g (p t) := not_le.mp hgt
          have hcont : ContinuousAt g (p t) := hnh.self_of_nhds.1.continuousAt
          have hpos_ev : ∀ᶠ z in 𝓝 (p t), 0 < g z := hcont.eventually (Ioi_mem_nhds hgt')
          have hmem_cl : p t ∈ closure D := hp_cl t ⟨ht.1, ht.2.trans (min_le_right _ _)⟩
          obtain ⟨z, hz_mem, hzD⟩ := mem_closure_iff_nhds.mp hmem_cl _ (hnh.and hpos_ev)
          have hlt0 : g z < 0 := hz_mem.1.2.mp hzD
          linarith [hz_mem.2]
        exact le_antisymm hle0 hge
      have hg_sm0 : ContDiffAt ℝ 2 g x := hg_ev.self_of_nhds.1.of_le (by simp)
      have hp_d (t : ℝ) : HasDerivAt p w t := by
        simpa [p] using ((hasDerivAt_id t).smul_const w).const_add x
      have hfg_zero : ∀ t ∈ Ioo (0 : ℝ) δ₁, fderiv ℝ g (p t) w = 0 := by
        intro t ht
        have ht_ball : t ∈ Metric.ball (0 : ℝ) δ := by
          rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg ht.1.le]
          exact lt_of_lt_of_le (ht.2.trans_le (min_le_left _ _)) (by linarith)
        have hdiff : DifferentiableAt ℝ g (p t) := (hδ_ball ht_ball).self_of_nhds.1.differentiableAt (by simp)
        have hd1 : HasDerivAt (g ∘ p) (fderiv ℝ g (p t) w) t := hdiff.hasFDerivAt.comp_hasDerivAt t (hp_d t)
        have hev0 : (g ∘ p) =ᶠ[𝓝 t] 0 := by
          filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
          exact hgp_zero s ⟨hs.1.le, hs.2.le⟩
        exact (hd1.congr_of_eventuallyEq hev0.symm).unique (hasDerivAt_const t 0)
      have hderiv1 : HasDerivAt (fun t : ℝ => fderiv ℝ g (p t) w) (hessianDiag g x w) 0 := by
        have hfd : HasFDerivAt (fderiv ℝ g) (fderiv ℝ (fderiv ℝ g) x) (p 0) := by
          have : p 0 = x := by simp [p]
          rw [this]
          exact ((hg_sm0.fderiv_right (m := 1) (by norm_num)).differentiableAt (by decide)).hasFDerivAt
        exact (ContinuousLinearMap.apply ℝ ℝ w).hasFDerivAt.comp_hasDerivAt 0 (hfd.comp_hasDerivAt 0 (hp_d 0))
      have hfg0 : fderiv ℝ g x w = 0 := by
        have hcont : Tendsto (fun t : ℝ => fderiv ℝ g (p t) w) (𝓝[>] (0 : ℝ)) (𝓝 (fderiv ℝ g x w)) := by
          have hc : Tendsto (fun t : ℝ => fderiv ℝ g (p t) w) (𝓝[>] (0 : ℝ)) (𝓝 (fderiv ℝ g (p 0) w)) :=
            hderiv1.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
          simpa [p] using hc
        have hzero_t : Tendsto (fun t : ℝ => fderiv ℝ g (p t) w) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [Ioo_mem_nhdsGT hδ₁_pos] with t ht
          exact (hfg_zero t ht).symm
        exact tendsto_nhds_unique hcont hzero_t
      have hhess0 : hessianDiag g x w = 0 := by
        have hdw1 : HasDerivWithinAt (fun t : ℝ => fderiv ℝ g (p t) w) (hessianDiag g x w) (Ioi (0 : ℝ)) 0 :=
          hderiv1.hasDerivWithinAt
        have hdw0 : HasDerivWithinAt (fun t : ℝ => fderiv ℝ g (p t) w) 0 (Ioi (0 : ℝ)) 0 := by
          apply (hasDerivWithinAt_const (0 : ℝ) (Ioi (0 : ℝ)) (0 : ℝ)).congr_of_eventuallyEq
          · filter_upwards [Ioo_mem_nhdsGT hδ₁_pos] with t ht
            exact hfg_zero t ht
          · simpa [p] using hfg0
        rw [← hdw1.derivWithin (uniqueDiffWithinAt_Ioi (0 : ℝ)),
            hdw0.derivWithin (uniqueDiffWithinAt_Ioi (0 : ℝ))]
      linarith [hpos w hw_ne hfg0]
    -- Nondegeneracy of triangle (`pDetTri ≠ 0`), distinct vertices `q_k ≠ q_j`, distinct signed momenta `±p_k ≠ p_j`:
    have hsur : Surround (sides F Ω s) := sides_surround hF htri
    have hdet_tri : det2 (sides F Ω s 0) (sides F Ω s 1) ≠ 0 := det2_ne_of_surround hsur
    have hDetTri_ne : MvPolynomial.aeval z pDetTri ≠ 0 := by
      have heq : MvPolynomial.aeval z pDetTri = det2 (sides F Ω s 0) (sides F Ω s 1) := by
        unfold pDetTri det2 sides
        simp only [map_sub, map_mul, aeval_pX, hzX, atContact_false_eq]
        have h1 : (0 : Fin 3) + 1 = 1 := rfl
        have h2 : (1 : Fin 3) + 1 = 2 := rfl
        rw [h1, h2]
        simp only [PiLp.sub_apply]; ring
      rw [heq]; exact hdet_tri
    have hq_ne : ∀ j k : Fin 3, k ≠ j → atContact F Ω s (k, false) ≠ atContact F Ω s (j, false) := by
      intro j k hkj heq
      have hzero : det2 (sides F Ω s 0) (sides F Ω s 1) = 0 := by
        have h01 : det2 (sides F Ω s 0) (sides F Ω s 1) =
            det2 (atContact F Ω s (1, false) - atContact F Ω s (0, false))
              (atContact F Ω s (2, false) - atContact F Ω s (0, false)) := by
          unfold det2 sides
          have h1 : (0 : Fin 3) + 1 = 1 := rfl
          have h2 : (1 : Fin 3) + 1 = 2 := rfl
          rw [h1, h2]; simp only [← atContact_false_eq, PiLp.sub_apply]; ring
        rw [h01]; fin_cases j <;> fin_cases k <;> simp at hkj <;>
          (try rw [show (⟨0, by decide⟩ : Fin 3) = 0 from rfl] at heq
           try rw [show (⟨1, by decide⟩ : Fin 3) = 1 from rfl] at heq
           try rw [show (⟨2, by decide⟩ : Fin 3) = 2 from rfl] at heq
           rw [heq]; unfold det2; simp only [PiLp.sub_apply]; ring)
      exact hdet_tri hzero
    have hN_ne (j : Fin 3) : jumps F Ω s j ≠ 0 := by
      intro h0
      have hnc0 : normalCoeff (atContact F Ω s) b (j, false) = 0 := by
        unfold normalCoeff sign forward back
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hsub : atContact F Ω s (j, true) - atContact F Ω s (j - 1, true) = -(jumps F Ω s j) := by
          unfold jumps; simp [atContact_true_eq]
        rw [hsub, h0, neg_zero, inner_zero_right, mul_zero]
      exact hnc_ne (j, false) hnc0
    have hM_ne (j : Fin 3) : sides F Ω s j ≠ 0 := by
      intro h0
      have hnc0 : normalCoeff (atContact F Ω s) b (j, true) = 0 := by
        unfold normalCoeff sign forward back
        simp only [↓reduceIte]
        have hsub : atContact F Ω s (j + 1, false) - atContact F Ω s (j, false) = sides F Ω s j := by
          unfold sides; simp [atContact_false_eq]
        rw [hsub, h0, inner_zero_right, mul_zero]
      exact hnc_ne (j, true) hnc0
    have h0_mem_H : (0 : P) ∈ closure (Polar.ball H) := subset_closure (by simp [Polar.ball, map_zero])
    have hp_ne0 (j : Fin 3) : atContact F Ω s (j, true) ≠ 0 := by
      intro h0
      have hmem := hp_mem j
      have hH1 : H (atContact F Ω s (j, true)) = 1 := by
        have hbody : Polar.ball H = StrongGauge.body (H : P → ℝ) 0 := by ext x; simp [Polar.ball, StrongGauge.body]
        have hH_sg : StrongGauge (H : P → ℝ) :=
          ⟨fun a ha x => by simpa [Real.norm_of_nonneg ha] using map_smul_eq_mul H a x,
           fun x hx => (hH.2.2 x hx).1, fun x hx => hH.pos hx, fun x hx => (hH.2.2 x hx).2⟩
        rw [hbody] at hmem; simpa using hH_sg.frontier_val hmem
      rw [h0, map_zero] at hH1; norm_num at hH1
    have hneg_p_mem (k : Fin 3) : -atContact F Ω s (k, true) ∈ closure (Polar.ball H) := by
      have hmem := frontier_subset_closure (hp_mem k)
      have hsym : closure (Polar.ball H) = {x | H x ≤ 1} := by
        have hbody : Polar.ball H = StrongGauge.body (H : P → ℝ) 0 := by ext x; simp [Polar.ball, StrongGauge.body]
        have hH_sg : StrongGauge (H : P → ℝ) :=
          ⟨fun a ha x => by simpa [Real.norm_of_nonneg ha] using map_smul_eq_mul H a x,
           fun x hx => (hH.2.2 x hx).1, fun x hx => hH.pos hx, fun x hx => (hH.2.2 x hx).2⟩
        ext x; constructor
        · intro hx; rw [hbody] at hx; simpa using hH_sg.closure_le hx
        · intro hx
          rcases (show H x ≤ 1 from hx).eq_or_lt with he | hlt
          · exact frontier_subset_closure (by rw [hbody]; exact hH_sg.frontier_of_val (by simpa using he))
          · exact subset_closure hlt
      rw [hsym] at hmem ⊢; simpa [map_neg_eq_map] using hmem
    -- Distinctness of `±p_k` from `p_j`: follows because outward normals `sides F Ω s j` are pairwise non-collinear!
    have hp_signed_ne (j k : Fin 3) (sgn : Bool) (hdiff : sgn = false → k ≠ j) :
        (if sgn then -atContact F Ω s (k, true) else atContact F Ω s (k, true)) ≠ atContact F Ω s (j, true) := by
      intro heq
      by_cases hkj : k = j
      · subst hkj
        have hs : sgn = true := by cases sgn <;> [exact absurd rfl (hdiff rfl); rfl]
        subst hs; simp only [↓reduceIte] at heq
        have : atContact F Ω s (k, true) = 0 := by
          have : (2 : ℝ) • atContact F Ω s (k, true) = 0 := by
            rw [two_smul]; exact add_eq_zero_iff_eq_neg.mpr heq.symm
          exact (smul_eq_zero.mp this).resolve_left (by norm_num)
        exact hp_ne0 k this
      · -- Two distinct indices `k ≠ j` have non-collinear outward normals `sides j` and `sides k`!
        obtain ⟨rj, hrj, hgj⟩ := sides_eq htri j
        obtain ⟨rk, hrk, hgk⟩ := sides_eq htri k
        have hmj := hm_polar _ (cycle_step htri j).1.2.1
        have hmk := hm_polar _ (cycle_step htri k).1.2.1
        -- `fderiv H (p_j) = c_j • innerSL (sides j)` and `fderiv H (±p_k) = ± c_k • innerSL (sides k)`
        have hfd_j : innerSL ℝ (sides F Ω s j) = rj • fderiv ℝ (H : P → ℝ) (atContact F Ω s (j, true)) := by
          rw [hgj, map_smul, ← hmj.2]; rfl
        have hfd_k : innerSL ℝ (sides F Ω s k) = rk • fderiv ℝ (H : P → ℝ) (atContact F Ω s (k, true)) := by
          rw [hgk, map_smul, ← hmk.2]; rfl
        have hfd_neg : fderiv ℝ (H : P → ℝ) (-atContact F Ω s (k, true)) =
            -fderiv ℝ (H : P → ℝ) (atContact F Ω s (k, true)) := by
          have hH_ev : (H : P → ℝ) ∘ (fun x : P => -x) = (H : P → ℝ) := funext fun x => map_neg_eq_map H x
          have hcomp : HasFDerivAt ((H : P → ℝ) ∘ (fun x : P => -x))
              ((fderiv ℝ (H : P → ℝ) (-atContact F Ω s (k, true))).comp (-ContinuousLinearMap.id ℝ P))
              (atContact F Ω s (k, true)) :=
            ((hH.2.2 _ (neg_ne_zero.mpr (hp_ne0 k))).1.differentiableAt (by simp)).hasFDerivAt.comp
              (atContact F Ω s (k, true)) (-ContinuousLinearMap.id ℝ P).hasFDerivAt
          rw [hH_ev] at hcomp
          have he := hcomp.unique ((hH.2.2 _ (hp_ne0 k)).1.differentiableAt (by simp)).hasFDerivAt
          ext v; have := DFunLike.congr_fun he v; simp only [ContinuousLinearMap.comp_apply,
            neg_apply, ContinuousLinearMap.id_apply, map_neg] at this
          rw [neg_apply]; linarith
        have hcol : ∃ c : ℝ, sides F Ω s j = c • sides F Ω s k := by
          cases sgn
          · simp only [Bool.false_eq_true, ↓reduceIte] at heq
            refine ⟨rj / rk, (InnerProductSpace.toDual ℝ P).injective ?_⟩
            change innerSL ℝ (sides F Ω s j) = innerSL ℝ ((rj / rk) • sides F Ω s k)
            rw [map_smul, hfd_j, hfd_k, ← heq, smul_smul, div_mul_cancel₀ _ hrk.ne']
          · simp only [↓reduceIte] at heq
            refine ⟨-(rj / rk), (InnerProductSpace.toDual ℝ P).injective ?_⟩
            change innerSL ℝ (sides F Ω s j) = innerSL ℝ ((-(rj / rk)) • sides F Ω s k)
            rw [map_smul, hfd_j, hfd_k, ← heq, hfd_neg, smul_neg, neg_smul, smul_smul,
                div_mul_cancel₀ _ hrk.ne']
        obtain ⟨c, hc⟩ := hcol
        have hzero : det2 (sides F Ω s j) (sides F Ω s k) = 0 := by
          rw [hc]; unfold det2; simp only [PiLp.smul_apply, smul_eq_mul]; ring
        have hdet_jk : det2 (sides F Ω s j) (sides F Ω s k) ≠ 0 := by
          have hsum : sides F Ω s 0 + sides F Ω s 1 + sides F Ω s 2 = 0 := by
            unfold sides; ext m; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.zero_apply]
            have h1 : (0 : Fin 3) + 1 = 1 := rfl
            have h2 : (1 : Fin 3) + 1 = 2 := rfl
            have h3 : (2 : Fin 3) + 1 = 0 := rfl
            rw [h1, h2, h3]; ring
          have h2 : sides F Ω s 2 = -(sides F Ω s 0 + sides F Ω s 1) := eq_neg_of_add_eq_zero_right hsum
          fin_cases j <;> fin_cases k <;> simp at hkj <;>
            (try rw [show (⟨2, by decide⟩ : Fin 3) = 2 from rfl]
             try rw [show (⟨1, by decide⟩ : Fin 3) = 1 from rfl]
             try rw [show (⟨0, by decide⟩ : Fin 3) = 0 from rfl]
             try rw [h2]
             unfold det2 at hdet_tri ⊢; simp only [PiLp.neg_apply, PiLp.add_apply] at *
             intro h0; apply hdet_tri; linarith)
        exact hdet_jk hzero
    -- Finally check every `q ∈ ineqsProp2 b`!
    intro q hq
    simp only [ineqsProp2, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
      Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter] at hq
    rcases hq with (((((rfl | rfl) | ⟨i, rfl⟩) | ⟨⟨j, k⟩, hkj, rfl⟩) | ⟨j, rfl⟩) | ⟨⟨j, k⟩, rfl⟩) | ⟨⟨j, k⟩, hkj, rfl⟩
    · rw [map_pow]; exact sq_pos_of_ne_zero hD0
    · rw [map_pow]; exact sq_pos_of_ne_zero hDetTri_ne
    · exact hcurv i
    · have hev : MvPolynomial.aeval z (pDot (pNtab j) (fun c => pX (j, false) c - pX (k, false) c)) =
          inner ℝ (jumps F Ω s j) (atContact F Ω s (j, false) - atContact F Ω s (k, false)) := by
        apply aeval_pDot
        · intro c; simp [pNtab, aeval_pX, hzX, jumps, atContact_true_eq]
        · intro c; simp [aeval_pX, hzX]
      rw [hev]
      exact hstrict_dom hΩ hp (hq_mem j) (frontier_subset_closure (hq_mem k)) (hq_ne j k hkj) (htab_max j) (hN_ne j)
    · have hev : MvPolynomial.aeval z (pDot (pMdual j) (fun c => pX (j, true) c)) =
          inner ℝ (sides F Ω s j) (atContact F Ω s (j, true) - 0) := by
        rw [sub_zero]
        apply aeval_pDot
        · intro c; simp [pMdual, aeval_pX, hzX, sides, atContact_false_eq]
        · intro c; simp [aeval_pX, hzX]
      rw [hev]
      exact hstrict_dom hΩH hpH (hp_mem j) h0_mem_H (hp_ne0 j).symm (hdual_max j) (hM_ne j)
    · have hev : MvPolynomial.aeval z (pDot (pMdual j) (fun c => pX (j, true) c + pX (k, true) c)) =
          inner ℝ (sides F Ω s j) (atContact F Ω s (j, true) - (-atContact F Ω s (k, true))) := by
        rw [sub_neg_eq_add]
        apply aeval_pDot
        · intro c; simp [pMdual, aeval_pX, hzX, sides, atContact_false_eq]
        · intro c; simp [aeval_pX, hzX]
      rw [hev]
      exact hstrict_dom hΩH hpH (hp_mem j) (hneg_p_mem k)
        (by simpa using hp_signed_ne j k true (by simp)) (hdual_max j) (hM_ne j)
    · have hev : MvPolynomial.aeval z (pDot (pMdual j) (fun c => pX (j, true) c - pX (k, true) c)) =
          inner ℝ (sides F Ω s j) (atContact F Ω s (j, true) - atContact F Ω s (k, true)) := by
        apply aeval_pDot
        · intro c; simp [pMdual, aeval_pX, hzX, sides, atContact_false_eq]
        · intro c; simp [aeval_pX, hzX]
      rw [hev]
      exact hstrict_dom hΩH hpH (hp_mem j) (frontier_subset_closure (hp_mem k))
        (by simpa using hp_signed_ne j k false (fun _ => hkj)) (hdual_max j) (hM_ne j)

end

end MinkowskiBilliard.V4
