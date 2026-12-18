module

public import MinkowskiBilliardLean.V4.FractionalFlow
public import MinkowskiBilliardLean.V4.Theorem1Rate
public import MinkowskiBilliardLean.V3.ConvexPatch

/-! Quantitative `O_k(M)` cap construction for holomorphic perturbations of spherical repair patches
    `q_H(u) = sphChart v W u + H u • w` (`Critical H`, `H` extending holomorphically to `H_C` with
    `‖H_C‖ ≤ M` on a fixed complex ball `B_ℂ(0, δ₀)`). Produces a strong support profile `g`
    independent of `k` with `g = bowl 1` outside `ball 0 r`, exact momentum recovery
    `momentum F ∘ normal v q_H =ᶠ[𝓝 0] form q_H`, `normal v q_H 0 = v`, `Immersed q_H (normal v q_H)`,
    and `dist (iteratedFDeriv ℝ k (singleCap v g) x) (iteratedFDeriv ℝ k ‖·‖ x) ≤ C_k * M` on `S^m`. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function Metric Real
open scoped ContDiff RealInnerProductSpace
namespace MinkowskiBilliard.V4

open V3 hiding E
open Circular Caps Shear Smoothing

/-! ### 1. Orthonormal Basis Decomposition for `OrthoFrame v W` -/

section FrameBasis

variable {m : ℕ} {v : E m} {W : Fin m → E m}

theorem orthoFrame_orthonormal (h : OrthoFrame v W) :
    Orthonormal ℝ (Fin.cons v W : Fin (m + 1) → E m) := by
  rw [orthonormal_iff_ite]
  intro a b
  refine Fin.cases ?_ (fun i => ?_) a <;> refine Fin.cases ?_ (fun j => ?_) b
  · simp only [Fin.cons_zero, ↓reduceIte]
    exact h.hunit
  · rw [Fin.cons_zero, Fin.cons_succ, ite_eq_right (Fin.succ_ne_zero j).symm]
    exact h.horth j
  · rw [Fin.cons_succ, Fin.cons_zero, ite_eq_right (Fin.succ_ne_zero i), real_inner_comm]
    exact h.horth i
  · simp only [Fin.cons_succ, Fin.succ_inj]
    exact h.hW i j

theorem orthoFrame_basis_decomp (h : OrthoFrame v W) (x : E m) :
    x = inner ℝ v x • v + ∑ j : Fin m, inner ℝ (W j) x • W j := by
  have hor := orthoFrame_orthonormal h
  let b := basisOfOrthonormalOfCardEqFinrank hor
    (by simp [E, V])
  have hcoe : (b : Fin (m + 1) → E m) = Fin.cons v W := coe_basisOfOrthonormalOfCardEqFinrank _ _
  have hrep := b.sum_repr x
  have hcoord (k : Fin (m + 1)) : b.repr x k = inner ℝ (b k) x := by
    have hin := congrArg (fun y => inner ℝ (b k) y) hrep
    rw [inner_sum] at hin
    rw [Finset.sum_eq_single k] at hin
    · rw [real_inner_smul_right, hcoe] at hin
      have h1 : inner ℝ ((Fin.cons v W : Fin (m + 1) → E m) k) ((Fin.cons v W : Fin (m + 1) → E m) k) = 1 := by
        rw [real_inner_self_eq_norm_sq, hor.1 k, one_pow]
      rw [h1, mul_one, ← hcoe] at hin
      exact hin
    · intro l _ hlk
      rw [real_inner_smul_right, hcoe, hor.2 hlk.symm, mul_zero]
    · intro hk; exact absurd (Finset.mem_univ k) hk
  rw [Fin.sum_univ_succ] at hrep
  simp only [hcoord, hcoe, Fin.cons_zero, Fin.cons_succ] at hrep
  exact hrep.symm

theorem orthoFrame_norm_sq (h : OrthoFrame v W) (x : E m) :
    ‖x‖ ^ 2 = (inner ℝ v x) ^ 2 + ∑ j : Fin m, (inner ℝ (W j) x) ^ 2 := by
  have hdec := orthoFrame_basis_decomp h x
  have hsq : ‖x‖ ^ 2 = inner ℝ x x := (real_inner_self_eq_norm_sq x).symm
  rw [hsq]
  nth_rw 1 [hdec]
  rw [inner_add_left, real_inner_smul_left, sum_inner]
  have h1 : inner ℝ v x * inner ℝ v x = (inner ℝ v x) ^ 2 := (sq _).symm
  rw [h1]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [real_inner_smul_left, sq]

def projW (W : Fin m → E m) : E m →L[ℝ] U m :=
  ContinuousLinearMap.pi fun j => innerSL ℝ (W j)

@[simp] theorem projW_apply (W : Fin m → E m) (x : E m) (j : Fin m) :
    projW W x j = inner ℝ (W j) x := rfl

theorem norm_projW_le (h : OrthoFrame v W) : ‖projW W‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
  rw [one_mul, pi_norm_le_iff_of_nonneg (norm_nonneg x)]
  intro j
  rw [projW_apply, Real.norm_eq_abs]
  have hunit : ‖W j‖ = 1 := by
    have hsq : ‖W j‖ ^ 2 = 1 := by rw [← real_inner_self_eq_norm_sq]; simpa using h.hW j j
    nlinarith [norm_nonneg (W j)]
  calc |inner ℝ (W j) x| ≤ ‖W j‖ * ‖x‖ := abs_real_inner_le_norm (W j) x
    _ = ‖x‖ := by rw [hunit, one_mul]

theorem orthoFrame_v_norm (h : OrthoFrame v W) : ‖v‖ = 1 := by
  have hsq : ‖v‖ ^ 2 = 1 := by rw [← real_inner_self_eq_norm_sq, h.hunit]
  nlinarith [norm_nonneg v]

theorem orthoFrame_base_eq (h : OrthoFrame v W) (x : E m) :
    base v x = ∑ j : Fin m, inner ℝ (W j) x • W j := by
  have hdec := orthoFrame_basis_decomp h x
  have hsp : height v x • v + base v x = x := (add_comm _ _).trans (Shear.split v x)
  have hh : height v x = inner ℝ v x := rfl
  rw [hh] at hsp
  have h1 : inner ℝ v x • v + base v x = inner ℝ v x • v + ∑ j : Fin m, inner ℝ (W j) x • W j :=
    hsp.trans hdec
  exact add_left_cancel h1

theorem orthoFrame_projW_side_eq (h : OrthoFrame v W) {x : E m} (hx : height v x = 0) :
    x = ∑ j : Fin m, projW W x j • W j := by
  have hdec := orthoFrame_basis_decomp h x
  have hv : inner ℝ v x = 0 := hx
  rw [hv, zero_smul, zero_add] at hdec
  exact hdec

theorem orthoFrame_norm_sq_of_orth (h : OrthoFrame v W) {x : E m} (hx : height v x = 0) :
    ‖x‖ ^ 2 = ∑ j : Fin m, (projW W x j) ^ 2 := by
  have hsq := orthoFrame_norm_sq h x
  have hv : inner ℝ v x = 0 := hx
  rw [hv] at hsq; simpa using hsq

theorem orthoFrame_side_inner_v (h : OrthoFrame v W) (x : E m) :
    height v (side v x) = 0 := by
  unfold side coord
  rw [map_smul, smul_eq_mul]
  have hb : height v (base v x) = 0 := by
    rw [orthoFrame_base_eq h x, height, innerSL_apply_apply, inner_sum]
    apply Finset.sum_eq_zero
    intro j _
    rw [real_inner_smul_right, h.horth j, mul_zero]
  rw [hb, mul_zero]

end FrameBasis

/-! ### 2. Holomorphic Radial & Bowl Primitives on `UC m` -/

section HolomorphicPrimitives

variable {m : ℕ}

def radialC (z : UC m) : ℂ := sqrtC (1 - ∑ j : Fin m, (z j) ^ 2)

def bowlC (y : UC m) : ℂ := sqrtC (1 + ∑ j : Fin m, (y j) ^ 2)

def uOfPC (p : UC m) : UC m := fun j => p j / bowlC p

def pOfUC (z : UC m) : UC m := fun j => z j / radialC z

theorem radialC_contDiffOn {r : ℝ} (hr : r ≤ 1 / (2 * ((m : ℝ) + 1))) :
    ContDiffOn ℂ ∞ (radialC (m := m)) (ball 0 r) ∧
    ∀ z ∈ ball (0 : UC m) r, 1 - ∑ j : Fin m, (z j) ^ 2 ∈ Complex.slitPlane ∧
      (1 / 2 : ℝ) ≤ ‖radialC z‖ ∧ ‖radialC z‖ ≤ 2 := by
  have hbd : ∀ z ∈ ball (0 : UC m) r, ‖∑ j : Fin m, (z j) ^ 2‖ ≤ 1 / 4 := by
    intro z hz
    rw [mem_ball, dist_zero_right] at hz
    have hr_nn : 0 ≤ r := le_trans (norm_nonneg z) hz.le
    have hle_j : ∀ j : Fin m, ‖(z j) ^ 2‖ ≤ r ^ 2 := by
      intro j
      rw [norm_pow]
      have h1 : ‖z j‖ ≤ r := (norm_le_pi_norm z j).trans hz.le
      nlinarith [norm_nonneg (z j)]
    calc ‖∑ j : Fin m, (z j) ^ 2‖ ≤ ∑ j : Fin m, ‖(z j) ^ 2‖ := norm_sum_le _ _
      _ ≤ ∑ _j : Fin m, r ^ 2 := Finset.sum_le_sum fun j _ => hle_j j
      _ = (m : ℝ) * r ^ 2 := by simp
      _ ≤ ((m : ℝ) + 1) * (1 / (2 * ((m : ℝ) + 1))) ^ 2 := by
          have hm1 : 0 ≤ (m : ℝ) + 1 := by positivity
          have hr1 : r ^ 2 ≤ (1 / (2 * ((m : ℝ) + 1))) ^ 2 := by nlinarith
          nlinarith [sq_nonneg r]
      _ = 1 / (4 * ((m : ℝ) + 1)) := by
          have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
          field_simp [hm1]; ring
      _ ≤ 1 / 4 := by
          have hm1 : (1 : ℝ) ≤ (m : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) m]
          rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 4)]
          linarith
  have hsum_cd : ContDiff ℂ ∞ (fun z : UC m => 1 - ∑ j : Fin m, (z j) ^ 2) := by
    apply contDiff_const.sub
    exact ContDiff.sum fun j _ =>
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin m => ℂ) j).contDiff).pow 2
  have hprop : ∀ z ∈ ball (0 : UC m) r, 1 - ∑ j : Fin m, (z j) ^ 2 ∈ Complex.slitPlane ∧
      (1 / 2 : ℝ) ≤ ‖radialC z‖ ∧ ‖radialC z‖ ≤ 2 := by
    intro z hz
    have hnorm := hbd z hz
    have hlt1 : ‖-(∑ j : Fin m, (z j) ^ 2)‖ < 1 := by rw [norm_neg]; linarith
    have hslit : 1 - ∑ j : Fin m, (z j) ^ 2 ∈ Complex.slitPlane := by
      simpa [sub_eq_add_neg] using Complex.mem_slitPlane_of_norm_lt_one hlt1
    have hsq : (radialC z) ^ 2 = 1 - ∑ j : Fin m, (z j) ^ 2 := sqrtC_sq hslit
    have hn_sq : ‖radialC z‖ ^ 2 = ‖1 - ∑ j : Fin m, (z j) ^ 2‖ := by
      rw [← norm_pow, hsq]
    have hlo : (3 / 4 : ℝ) ≤ ‖1 - ∑ j : Fin m, (z j) ^ 2‖ := by
      have htri := norm_sub_norm_le (1 : ℂ) (∑ j : Fin m, (z j) ^ 2)
      rw [norm_one] at htri; linarith
    have hhi : ‖1 - ∑ j : Fin m, (z j) ^ 2‖ ≤ 5 / 4 := by
      have htri := norm_sub_le (1 : ℂ) (∑ j : Fin m, (z j) ^ 2)
      rw [norm_one] at htri; linarith
    refine ⟨hslit, ?_, ?_⟩ <;> nlinarith [norm_nonneg (radialC z)]
  refine ⟨fun z hz => ((sqrtC_contDiffAt (hprop z hz).1).comp z hsum_cd.contDiffAt).contDiffWithinAt, hprop⟩

theorem bowlC_contDiffOn {r : ℝ} (hr : r ≤ 1 / (2 * ((m : ℝ) + 1))) :
    ContDiffOn ℂ ∞ (bowlC (m := m)) (ball 0 r) ∧
    ∀ y ∈ ball (0 : UC m) r, 1 + ∑ j : Fin m, (y j) ^ 2 ∈ Complex.slitPlane ∧
      (1 / 2 : ℝ) ≤ ‖bowlC y‖ ∧ ‖bowlC y‖ ≤ 2 := by
  have hbd : ∀ y ∈ ball (0 : UC m) r, ‖∑ j : Fin m, (y j) ^ 2‖ ≤ 1 / 4 := by
    intro y hy
    rw [mem_ball, dist_zero_right] at hy
    have hr_nn : 0 ≤ r := le_trans (norm_nonneg y) hy.le
    have hle_j : ∀ j : Fin m, ‖(y j) ^ 2‖ ≤ r ^ 2 := by
      intro j; rw [norm_pow]
      have h1 : ‖y j‖ ≤ r := (norm_le_pi_norm y j).trans hy.le
      nlinarith [norm_nonneg (y j)]
    calc ‖∑ j : Fin m, (y j) ^ 2‖ ≤ ∑ j : Fin m, ‖(y j) ^ 2‖ := norm_sum_le _ _
      _ ≤ ∑ _j : Fin m, r ^ 2 := Finset.sum_le_sum fun j _ => hle_j j
      _ = (m : ℝ) * r ^ 2 := by simp
      _ ≤ ((m : ℝ) + 1) * (1 / (2 * ((m : ℝ) + 1))) ^ 2 := by
          have hm1 : 0 ≤ (m : ℝ) + 1 := by positivity
          have hr1 : r ^ 2 ≤ (1 / (2 * ((m : ℝ) + 1))) ^ 2 := by nlinarith
          nlinarith [sq_nonneg r]
      _ = 1 / (4 * ((m : ℝ) + 1)) := by
          have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
          field_simp [hm1]; ring
      _ ≤ 1 / 4 := by
          have hm1 : (1 : ℝ) ≤ (m : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) m]
          rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 4)]
          linarith
  have hsum_cd : ContDiff ℂ ∞ (fun y : UC m => 1 + ∑ j : Fin m, (y j) ^ 2) := by
    apply contDiff_const.add
    exact ContDiff.sum fun j _ =>
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin m => ℂ) j).contDiff).pow 2
  have hprop : ∀ y ∈ ball (0 : UC m) r, 1 + ∑ j : Fin m, (y j) ^ 2 ∈ Complex.slitPlane ∧
      (1 / 2 : ℝ) ≤ ‖bowlC y‖ ∧ ‖bowlC y‖ ≤ 2 := by
    intro y hy
    have hnorm := hbd y hy
    have hslit : 1 + ∑ j : Fin m, (y j) ^ 2 ∈ Complex.slitPlane :=
      Complex.mem_slitPlane_of_norm_lt_one (by linarith)
    have hsq : (bowlC y) ^ 2 = 1 + ∑ j : Fin m, (y j) ^ 2 := sqrtC_sq hslit
    have hn_sq : ‖bowlC y‖ ^ 2 = ‖1 + ∑ j : Fin m, (y j) ^ 2‖ := by rw [← norm_pow, hsq]
    have hlo : (3 / 4 : ℝ) ≤ ‖1 + ∑ j : Fin m, (y j) ^ 2‖ := by
      have htri := norm_sub_norm_le (1 : ℂ) (-(∑ j : Fin m, (y j) ^ 2))
      rw [sub_neg_eq_add, norm_one, norm_neg] at htri; linarith
    have hhi : ‖1 + ∑ j : Fin m, (y j) ^ 2‖ ≤ 5 / 4 := by
      have htri := norm_add_le (1 : ℂ) (∑ j : Fin m, (y j) ^ 2)
      rw [norm_one] at htri; linarith
    refine ⟨hslit, ?_, ?_⟩ <;> nlinarith [norm_nonneg (bowlC y)]
  refine ⟨fun y hy => ((sqrtC_contDiffAt (hprop y hy).1).comp y hsum_cd.contDiffAt).contDiffWithinAt, hprop⟩

theorem radialC_ofReal {r : ℝ} (hr : r ≤ 1 / (2 * ((m : ℝ) + 1))) {u : U m} (hu : u ∈ ball 0 r) :
    radialC (ofRealCLM m u) = (radial u : ℂ) := by
  have hsum_le : ∑ j : Fin m, (u j) ^ 2 ≤ 1 / 4 := by
    rw [mem_ball, dist_zero_right] at hu
    have hr_nn : 0 ≤ r := le_trans (norm_nonneg u) hu.le
    calc ∑ j : Fin m, (u j) ^ 2 ≤ ∑ _j : Fin m, r ^ 2 := Finset.sum_le_sum fun j _ => by
          have h1 : |u j| ≤ r := (norm_le_pi_norm u j).trans hu.le
          nlinarith [sq_abs (u j), abs_nonneg (u j)]
      _ = (m : ℝ) * r ^ 2 := by simp
      _ ≤ ((m : ℝ) + 1) * (1 / (2 * ((m : ℝ) + 1))) ^ 2 := by
          have hm1 : 0 ≤ (m : ℝ) + 1 := by positivity
          have hr1 : r ^ 2 ≤ (1 / (2 * ((m : ℝ) + 1))) ^ 2 := by nlinarith
          nlinarith [sq_nonneg r]
      _ = 1 / (4 * ((m : ℝ) + 1)) := by
          have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
          field_simp [hm1]; ring
      _ ≤ 1 / 4 := by
          have hm1 : (1 : ℝ) ≤ (m : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) m]
          rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 4)]; linarith
  have hpos : 0 < 1 - ∑ j : Fin m, (u j) ^ 2 := by linarith
  unfold radialC radial norm2
  have hcast : (1 - ∑ j : Fin m, (ofRealCLM m u j) ^ 2 : ℂ) = ((1 - ∑ j : Fin m, (u j) ^ 2 : ℝ) : ℂ) := by
    push_cast; rfl
  rw [hcast, sqrtC_ofReal hpos]

theorem bowlC_ofReal (y : U m) :
    bowlC (ofRealCLM m y) = (Real.sqrt (1 + ∑ j : Fin m, (y j) ^ 2) : ℂ) := by
  have hpos : 0 < 1 + ∑ j : Fin m, (y j) ^ 2 := by
    have hnn : 0 ≤ ∑ j : Fin m, (y j) ^ 2 := Finset.sum_nonneg fun j _ => sq_nonneg _
    linarith
  unfold bowlC
  have hcast : (1 + ∑ j : Fin m, (ofRealCLM m y j) ^ 2 : ℂ) = ((1 + ∑ j : Fin m, (y j) ^ 2 : ℝ) : ℂ) := by
    push_cast; rfl
  rw [hcast, sqrtC_ofReal hpos]

theorem uOfPC_ofReal_radial {y : U m} :
    let u : U m := fun j => y j / Real.sqrt (1 + ∑ k : Fin m, (y k) ^ 2)
    radial u = (Real.sqrt (1 + ∑ k : Fin m, (y k) ^ 2))⁻¹ ∧
    (∀ j, u j / radial u = y j) := by
  intro u
  have hS_nn : 0 ≤ ∑ k : Fin m, (y k) ^ 2 := Finset.sum_nonneg fun k _ => sq_nonneg _
  have h1S : 0 < 1 + ∑ k : Fin m, (y k) ^ 2 := by linarith
  have hsq : Real.sqrt (1 + ∑ k : Fin m, (y k) ^ 2) ^ 2 = 1 + ∑ k : Fin m, (y k) ^ 2 :=
    Real.sq_sqrt h1S.le
  have hsqrt_pos : 0 < Real.sqrt (1 + ∑ k : Fin m, (y k) ^ 2) := Real.sqrt_pos.mpr h1S
  have hsum_u : ∑ k : Fin m, (u k) ^ 2 = (∑ k : Fin m, (y k) ^ 2) / (1 + ∑ k : Fin m, (y k) ^ 2) := by
    dsimp only [u]
    simp_rw [div_pow, hsq, ← Finset.sum_div]
  have hrad : radial u = (Real.sqrt (1 + ∑ k : Fin m, (y k) ^ 2))⁻¹ := by
    unfold radial norm2
    rw [hsum_u]
    have heq : 1 - (∑ k : Fin m, (y k) ^ 2) / (1 + ∑ k : Fin m, (y k) ^ 2) =
        (1 + ∑ k : Fin m, (y k) ^ 2)⁻¹ := by
      field_simp [h1S.ne']; ring
    rw [heq, Real.sqrt_inv]
  refine ⟨hrad, fun j => ?_⟩
  rw [hrad]; dsimp only [u]
  field_simp [hsqrt_pos.ne']

theorem pOfUC_uOfPC_real (y : U m) :
    let u : U m := fun j => y j / Real.sqrt (1 + ∑ k : Fin m, (y k) ^ 2)
    radial u + ∑ j : Fin m, u j * y j = Real.sqrt (1 + ∑ k : Fin m, (y k) ^ 2) := by
  intro u
  have hS_nn : 0 ≤ ∑ k : Fin m, (y k) ^ 2 := Finset.sum_nonneg fun k _ => sq_nonneg _
  have h1S : 0 < 1 + ∑ k : Fin m, (y k) ^ 2 := by linarith
  have hsqrt_pos : 0 < Real.sqrt (1 + ∑ k : Fin m, (y k) ^ 2) := Real.sqrt_pos.mpr h1S
  rw [(uOfPC_ofReal_radial (y := y)).1]
  have hsum : ∑ j : Fin m, u j * y j =
      (∑ j : Fin m, (y j) ^ 2) / Real.sqrt (1 + ∑ k : Fin m, (y k) ^ 2) := by
    dsimp only [u]
    simp_rw [div_mul_eq_mul_div, ← sq, ← Finset.sum_div]
  rw [hsum, inv_eq_one_div, ← add_div, div_eq_iff hsqrt_pos.ne', Real.mul_self_sqrt h1S.le]


theorem sqrtC_re_pos_of_close_one {w : ℂ} (hw : ‖w - 1‖ ≤ 1 / 4) : 0 < (sqrtC w).re := by
  have hlog : ‖Complex.log w‖ ≤ 3 / 8 := by
    have hle := Complex.norm_log_one_add_half_le_self (by linarith : ‖w - 1‖ ≤ 1 / 2)
    rw [add_sub_cancel] at hle; linarith
  have him : |((1 / 2 : ℂ) * Complex.log w).im| ≤ 3 / 16 := by
    calc |((1 / 2 : ℂ) * Complex.log w).im|
        ≤ ‖(1 / 2 : ℂ) * Complex.log w‖ := Complex.abs_im_le_norm _
      _ = (1 / 2 : ℝ) * ‖Complex.log w‖ := by rw [norm_mul]; norm_num
      _ ≤ 3 / 16 := by linarith
  unfold sqrtC
  rw [Complex.exp_re]
  apply mul_pos (Real.exp_pos _)
  apply Real.cos_pos_of_mem_Ioo
  have hpi : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
  constructor <;> linarith [abs_le.mp him]

theorem bowlC_identity {r : ℝ} (hr : r ≤ 1 / (4 * ((m : ℝ) + 1))) {y : UC m} (hy : y ∈ ball 0 r) :
    radialC (uOfPC y) + ∑ j : Fin m, uOfPC y j * y j = bowlC y := by
  have hr_std : r ≤ 1 / (2 * ((m : ℝ) + 1)) := by
    have hm1 : 0 < (m : ℝ) + 1 := by positivity
    calc r ≤ 1 / (4 * ((m : ℝ) + 1)) := hr
      _ ≤ 1 / (2 * ((m : ℝ) + 1)) := by rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
  have h2r_std : 2 * r ≤ 1 / (2 * ((m : ℝ) + 1)) := by
    have hm1 : 0 < (m : ℝ) + 1 := by positivity
    calc 2 * r ≤ 2 * (1 / (4 * ((m : ℝ) + 1))) := by linarith
      _ = 1 / (2 * ((m : ℝ) + 1)) := by field_simp [hm1.ne']; ring
  have hbowlC := bowlC_contDiffOn (m := m) hr_std
  have hradC := radialC_contDiffOn (m := m) (r := 2 * r) h2r_std
  have hby_slit := (hbowlC.2 y hy).1
  have hby_ge := (hbowlC.2 y hy).2.1
  have hby_ne : bowlC y ≠ 0 := by intro h0; rw [h0, norm_zero] at hby_ge; linarith
  have hby_sq : (bowlC y) ^ 2 = 1 + ∑ j : Fin m, (y j) ^ 2 := sqrtC_sq hby_slit
  have hu_ball : uOfPC y ∈ ball (0 : UC m) (2 * r) := by
    rw [mem_ball, dist_zero_right] at hy ⊢
    have hr_pos : 0 < r := lt_of_le_of_lt (norm_nonneg y) hy
    rw [pi_norm_lt_iff (by linarith)]
    intro j
    dsimp only [uOfPC]; rw [norm_div, div_lt_iff₀ (by linarith)]
    have h1 : ‖y j‖ < r := (norm_le_pi_norm y j).trans_lt hy
    nlinarith [norm_nonneg (y j)]
  have hrad_sq : 1 - ∑ j : Fin m, (uOfPC y j) ^ 2 = (bowlC y)⁻¹ ^ 2 := by
    dsimp only [uOfPC]
    simp_rw [div_pow, ← Finset.sum_div]
    rw [inv_pow]
    have hsq_ne : (bowlC y) ^ 2 ≠ 0 := pow_ne_zero 2 hby_ne
    field_simp [hsq_ne]
    rw [hby_sq]; ring
  have hrad_inv : radialC (uOfPC y) = (bowlC y)⁻¹ := by
    have h1 : (radialC (uOfPC y)) ^ 2 = (bowlC y)⁻¹ ^ 2 := by
      rw [← hrad_sq]; exact sqrtC_sq (hradC.2 _ hu_ball).1
    have hfac : (radialC (uOfPC y) - (bowlC y)⁻¹) * (radialC (uOfPC y) + (bowlC y)⁻¹) = 0 := by
      linear_combination h1
    rcases mul_eq_zero.mp hfac with hsub | hadd
    · exact sub_eq_zero.mp hsub
    · exfalso
      have hre1 : 0 < (radialC (uOfPC y)).re := by
        apply sqrtC_re_pos_of_close_one
        rw [sub_sub_cancel_left, norm_neg]
        rw [mem_ball, dist_zero_right] at hu_ball
        have hr_nn : 0 ≤ 2 * r := le_trans (norm_nonneg _) hu_ball.le
        calc ‖∑ j : Fin m, (uOfPC y j) ^ 2‖
            ≤ ∑ j : Fin m, ‖(uOfPC y j) ^ 2‖ := norm_sum_le _ _
          _ ≤ ∑ _j : Fin m, (2 * r) ^ 2 := Finset.sum_le_sum fun j _ => by
              rw [norm_pow]; have := (norm_le_pi_norm (uOfPC y) j).trans hu_ball.le
              nlinarith [norm_nonneg (uOfPC y j)]
          _ = (m : ℝ) * (2 * r) ^ 2 := by simp
          _ ≤ ((m : ℝ) + 1) * (1 / (2 * ((m : ℝ) + 1))) ^ 2 := by
              have hsq : (2 * r) ^ 2 ≤ (1 / (2 * ((m : ℝ) + 1))) ^ 2 := by nlinarith
              nlinarith [Nat.cast_nonneg (α := ℝ) m, sq_nonneg (2 * r)]
          _ = 1 / (4 * ((m : ℝ) + 1)) := by
              have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
              field_simp [hm1]; ring
          _ ≤ 1 / 4 := by
              have hm1 : (1 : ℝ) ≤ (m : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) m]
              rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 4)]; linarith
      have hre2 : 0 < (bowlC y).re := by
        apply sqrtC_re_pos_of_close_one
        rw [add_sub_cancel_left]
        rw [mem_ball, dist_zero_right] at hy
        have hr_nn : 0 ≤ r := le_trans (norm_nonneg y) hy.le
        calc ‖∑ j : Fin m, (y j) ^ 2‖
            ≤ ∑ j : Fin m, ‖(y j) ^ 2‖ := norm_sum_le _ _
          _ ≤ ∑ _j : Fin m, r ^ 2 := Finset.sum_le_sum fun j _ => by
              rw [norm_pow]; have := (norm_le_pi_norm y j).trans hy.le
              nlinarith [norm_nonneg (y j)]
          _ = (m : ℝ) * r ^ 2 := by simp
          _ ≤ ((m : ℝ) + 1) * (1 / (2 * ((m : ℝ) + 1))) ^ 2 := by
              have hsq : r ^ 2 ≤ (1 / (2 * ((m : ℝ) + 1))) ^ 2 := by nlinarith
              nlinarith [Nat.cast_nonneg (α := ℝ) m, sq_nonneg r]
          _ = 1 / (4 * ((m : ℝ) + 1)) := by
              have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
              field_simp [hm1]; ring
          _ ≤ 1 / 4 := by
              have hm1 : (1 : ℝ) ≤ (m : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) m]
              rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 4)]; linarith
      have hre_inv : 0 < ((bowlC y)⁻¹).re := by
        rw [Complex.inv_re]; exact div_pos hre2 (Complex.normSq_pos.mpr hby_ne)
      have hre_sum : (radialC (uOfPC y) + (bowlC y)⁻¹).re = 0 := by rw [hadd, Complex.zero_re]
      rw [Complex.add_re] at hre_sum; linarith
  rw [hrad_inv]
  have hsum : ∑ j : Fin m, uOfPC y j * y j = (∑ j : Fin m, (y j) ^ 2) / bowlC y := by
    dsimp only [uOfPC]; simp_rw [div_mul_eq_mul_div, ← sq, ← Finset.sum_div]
  rw [hsum, inv_eq_one_div, ← add_div, ← hby_sq, sq, mul_div_cancel_right₀ _ hby_ne]

end HolomorphicPrimitives

/-! ### 3. Main Quantitative Holomorphic Repair Cap Rate Theorem -/

section MainRepairCap

variable {m : ℕ}


theorem bowl_hessian_min {m : ℕ} {v : E m} (hv_norm : ‖v‖ = 1) {δ : ℝ} (hδ : 0 < δ) :
    ∃ c_hess : ℝ, 0 < c_hess ∧
      ∀ x ∈ closedBall (0 : E m) δ, ∀ u ∈ Metric.sphere (0 : E m) 1,
        c_hess ≤ hessianDiag (bowl 1) x u := by
  let K : Set (E m × E m) := closedBall (0 : E m) δ ×ˢ Metric.sphere (0 : E m) 1
  have hK_comp : IsCompact K := (isCompact_closedBall (0 : E m) δ).prod (isCompact_sphere (0 : E m) 1)
  have hK_ne : K.Nonempty := ⟨(0, v), mem_closedBall_self hδ.le, by simp [hv_norm]⟩
  have hcont : Continuous (fun p : E m × E m => hessianDiag (bowl 1) p.1 p.2) := by
    unfold hessianDiag
    have hfd2 : Continuous (fun x : E m => fderiv ℝ (fderiv ℝ (bowl (d := m + 1) 1)) x) :=
      (((bowl_smooth (d := m + 1) one_pos).fderiv_right (m := (1 : ℕ∞ω)) (by simp)).continuous_fderiv (by simp))
    exact ((hfd2.comp continuous_fst).clm_apply continuous_snd).clm_apply continuous_snd
  obtain ⟨p₀, hp₀K, hp₀min⟩ := hK_comp.exists_isMinOn hK_ne hcont.continuousOn
  have hp₀_pos : 0 < hessianDiag (bowl 1) p₀.1 p₀.2 :=
    (bowl_strong one_pos p₀.1).2 p₀.2 (by intro h0; have := hp₀K.2; simp [h0] at this)
  exact ⟨hessianDiag (bowl 1) p₀.1 p₀.2, hp₀_pos, fun x hx u hu =>
    hp₀min (show (x, u) ∈ K from Set.mk_mem_prod hx hu)⟩

set_option maxHeartbeats 800000 in
/-- Quantitative `O_k(M)` repair cap theorem:
    Given fixed `(v, W)` orthonormal, direction `w`, cap radius `r > 0`, and complex domain `δ₀ > 0`,
    there exist FIXED `M₀ > 0` and `(C_k)_{k : ℕ}` (independent of `H` and `M`) such that for EVERY
    `H : U m → ℝ` (`Critical H`) with holomorphic extension `H_C` bounded by `M ∈ [0, M₀]` on
    `ball (0 : UC m) δ₀`, the repair patch `q_H(u) = sphChart v W u + H u • w` admits a strong
    support profile `g : E m → ℝ` with `g = bowl 1` outside `ball 0 r`, `normal v q_H 0 = v`,
    `Immersed q_H (normal v q_H)`, exact momentum recovery, AND
    `dist (iteratedFDeriv ℝ k (singleCap v g) x) (iteratedFDeriv ℝ k ‖·‖ x) ≤ C_k * M` on `S^m`. -/
theorem holomorphic_repair_cap_rate {v : E m} {W : Fin m → E m}
    (hortho : OrthoFrame v W) (w : E m) {r δ₀ : ℝ} (hr : 0 < r) (hδ₀ : 0 < δ₀) :
    ∃ (M₀ : ℝ) (C_jet : ℕ → ℝ),
      0 < M₀ ∧ (∀ k, 0 ≤ C_jet k) ∧
      ∀ (H : U m → ℝ) (H_C : UC m → ℂ) (M : ℝ),
        0 ≤ M → M ≤ M₀ →
        Critical H →
        ContDiffOn ℂ ∞ H_C (ball 0 δ₀) →
        (∀ u ∈ ball (0 : U m) δ₀, H_C (ofRealCLM m u) = (H u : ℂ)) →
        (∀ z ∈ ball (0 : UC m) δ₀, ‖H_C z‖ ≤ M) →
        let q : U m → E m := fun u => sphChart v W u + H u • w
        ∃ g : E m → ℝ,
          Strong g ∧
          (∀ y, r ≤ ‖y‖ → g y = bowl 1 y) ∧
          normal v q 0 = v ∧
          Immersed q (normal v q) ∧
          (∀ F : Gauge (m + 1), (F : E m → ℝ) =ᶠ[𝓝 v] lift v g →
            momentum F ∘ normal v q =ᶠ[𝓝 0] form q) ∧
          (∀ k, ∀ x ∈ Metric.sphere (0 : E m) 1,
            dist (iteratedFDeriv ℝ k (singleCap v g) x)
              (iteratedFDeriv ℝ k (fun y : E m => ‖y‖) x) ≤ C_jet k * M) := by
  classical
  have hv_norm : ‖v‖ = 1 := orthoFrame_v_norm hortho
  -- Fixed basis coordinates of `w`
  let α : ℝ := inner ℝ v w
  let β : Fin m → ℝ := fun j => inner ℝ (W j) w
  have hw_decomp : w = α • v + ∑ j : Fin m, β j • W j := orthoFrame_basis_decomp hortho w
  -- Fixed complex ball radii
  let r_u : ℝ := min (δ₀ / 2) (1 / (4 * ((m : ℝ) + 1)))
  have hr_u_pos : 0 < r_u := by dsimp only [r_u]; positivity
  have hr_u_lt_δ₀ : r_u < δ₀ := (min_le_left _ _).trans_lt (half_lt_self hδ₀)
  have hr_u_le_std : r_u ≤ 1 / (2 * ((m : ℝ) + 1)) :=
    (min_le_right _ _).trans (by
      have hm1 : 0 < (m : ℝ) + 1 := by positivity
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith)
  -- `R_p := r_u / 4`: `uOfPC` maps `ball 0 R_p` into `ball 0 (r_u / 2)` since `‖bowlC p‖ ≥ 1/2`!
  let R_p : ℝ := r_u / 4
  have hRp_pos : 0 < R_p := by dsimp only [R_p]; positivity
  have hRp_le_std : R_p ≤ 1 / (2 * ((m : ℝ) + 1)) := by dsimp only [R_p]; linarith
  have hbowlC := bowlC_contDiffOn (m := m) hRp_le_std
  have hradC := radialC_contDiffOn (m := m) hr_u_le_std
  have huOfPC_maps : ∀ p ∈ ball (0 : UC m) R_p, uOfPC p ∈ ball (0 : UC m) (r_u / 2) := by
    intro p hp
    have hb_ge := (hbowlC.2 p hp).2.1
    rw [mem_ball, dist_zero_right] at hp ⊢
    rw [pi_norm_lt_iff (half_pos hr_u_pos)]
    intro j
    dsimp only [uOfPC]
    rw [norm_div]
    have h1 : ‖p j‖ < r_u / 4 := (norm_le_pi_norm p j).trans_lt hp
    rw [div_lt_iff₀ (by linarith)]
    nlinarith [norm_nonneg (p j)]
  have huOfPC_cd : ContDiffOn ℂ ∞ (uOfPC (m := m)) (ball 0 R_p) := by
    intro p hp
    have hbc : ContDiffAt ℂ ∞ (bowlC (m := m)) p := hbowlC.1.contDiffAt (isOpen_ball.mem_nhds hp)
    have hne : bowlC p ≠ 0 := by intro h0; have := (hbowlC.2 p hp).2.1; rw [h0, norm_zero] at this; linarith
    refine (contDiffAt_pi.mpr fun j => ?_).contDiffWithinAt
    exact ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin m => ℂ) j).contDiff.contDiffAt).div hbc hne
  -- Uniform Schwarz constant `C_grad` for `‖fderiv ℂ H_C z‖ ≤ C_grad * M` on `ball 0 (r_u / 2)`
  obtain ⟨C_grad, hCg_nn, hCg⟩ := exists_iteratedFDeriv_bound_of_holomorphic
    (E := UC m) (F := ℂ) (0 : UC m) 1 (half_pos hr_u_pos) (lt_trans (half_lt_self hr_u_pos) hr_u_lt_δ₀)
  -- Fixed constants bounding `α + ∑ β_j p_j` and `∑ |β_j|`
  let B_β : ℝ := ∑ j : Fin m, |β j|
  have hBβ_nn : 0 ≤ B_β := Finset.sum_nonneg fun _ _ => abs_nonneg _
  let B_lin : ℝ := |α| + B_β * R_p
  have hBlin_nn : 0 ≤ B_lin := by positivity
  -- Threshold `M₁` so `B_β * C_grad * M ≤ 1 / 2` and `C_e * M ≤ R_p / 16`
  let C_e : ℝ := 2 * B_lin * C_grad
  have hCe_nn : 0 ≤ C_e := by positivity
  -- Fixed Lipschitz constant for `uOfPC` and `radialC` on `ball 0 (R_p / 4)` and `ball 0 (r_u / 2)`
  obtain ⟨C_u1, hCu1_nn, hCu1⟩ := exists_iteratedFDeriv_bound_of_holomorphic
    (E := UC m) (F := UC m) (0 : UC m) 1 (r := R_p / 4) (R := R_p) (by positivity) (by linarith)
  have hLu_bd : ∀ p ∈ ball (0 : UC m) (R_p / 4), ‖fderiv ℂ (uOfPC (m := m)) p‖ ≤ C_u1 * (r_u / 2) := by
    intro p hp
    have h1 := hCu1 (uOfPC (m := m)) (r_u / 2) (by positivity) huOfPC_cd
      (fun z hz => by have := huOfPC_maps z hz; rw [mem_ball, dist_zero_right] at this; exact this.le) p hp
    rwa [norm_iteratedFDeriv_one] at h1
  let L_u : ℝ := C_u1 * (r_u / 2)
  have hLu_nn : 0 ≤ L_u := by positivity
  obtain ⟨C_r1, hCr1_nn, hCr1⟩ := exists_iteratedFDeriv_bound_of_holomorphic
    (E := UC m) (F := ℂ) (0 : UC m) 1 (half_pos hr_u_pos) (half_lt_self hr_u_pos)
  have hLr_bd : ∀ z ∈ ball (0 : UC m) (r_u / 2), ‖fderiv ℂ (radialC (m := m)) z‖ ≤ C_r1 * 2 := by
    intro z hz
    have h1 := hCr1 (radialC (m := m)) 2 (by norm_num) hradC.1 (fun w hw => (hradC.2 w hw).2.2) z hz
    rwa [norm_iteratedFDeriv_one] at h1
  let L_r : ℝ := C_r1 * 2
  have hLr_nn : 0 ≤ L_r := by positivity
  -- Fixed constant `C_diff` bounding `‖diff_C y‖ ≤ C_diff * M` on `ball 0 (R_p / 8)`
  let C_diff : ℝ := (L_r + (m : ℝ) * (R_p / 8)) * (L_u * C_e) + B_lin
  have hCdiff_nn : 0 ≤ C_diff := by positivity
  -- Fixed blend radius `δ_b := min r (R_p / 32)`
  let δ_b : ℝ := min r (R_p / 32)
  have hδb_pos : 0 < δ_b := lt_min hr (by positivity)
  have hδb_le_r : δ_b ≤ r := min_le_left _ _
  have hδb_lt_R16 : δ_b < R_p / 16 := (min_le_right _ _).trans_lt (by linarith)
  -- Fixed cutoff smooth function `χ x = cutoff (δ_b ^ 2) (‖x‖ ^ 2)`
  let χ : E m → ℝ := fun x => cutoff (δ_b ^ 2) (‖x‖ ^ 2)
  have hχ_cd : ContDiff ℝ ∞ χ :=
    (cutoff_smooth (δ_b ^ 2)).comp (contDiff_norm_sq ℝ)
  have hχ_zero : ∀ x : E m, δ_b ≤ ‖x‖ → χ x = 0 := by
    intro x hx
    exact cutoff_zero (sq_pos_of_pos hδb_pos) (by rw [abs_of_nonneg (sq_nonneg _)]; nlinarith)
  -- Fixed Schwarz constants for `diff_C` on `ball 0 (R_p / 16) ⊂ ball 0 (R_p / 8)`
  have hdiff_schwarz (j : ℕ) := exists_iteratedFDeriv_bound_of_holomorphic
    (E := UC m) (F := ℂ) (0 : UC m) j (r := R_p / 16) (R := R_p / 8) (by positivity) (by linarith)
  choose C_sch hCsch_nn hCsch using hdiff_schwarz
  -- Fixed bounds for `iteratedFDeriv ℝ i χ` on compact `closedBall 0 δ_b`
  have hχ_bd_ex (i : ℕ) : ∃ B : ℝ, 0 ≤ B ∧ ∀ x ∈ closedBall (0 : E m) δ_b, ‖iteratedFDeriv ℝ i χ x‖ ≤ B := by
    have hcont : Continuous (fun x : E m => ‖iteratedFDeriv ℝ i χ x‖) :=
      (hχ_cd.continuous_iteratedFDeriv (by simp)).norm
    obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : E m) δ_b).exists_bound_of_continuousOn hcont.continuousOn
    refine ⟨max B 0, le_max_right _ _, fun x hx => ?_⟩
    have h1 := hB x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] at h1
    exact h1.trans (le_max_left _ _)
  choose B_χ hBχ_nn hBχ using hχ_bd_ex
  -- Fixed constant `C_g j` for `‖iteratedFDeriv ℝ j (fun x => χ x * diff_R (projW W x)) x‖ ≤ C_g j * M`
  let C_g (j : ℕ) : ℝ := ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * B_χ i * (C_sch (j - i) * C_diff)
  have hCg_jet_nn (j : ℕ) : 0 ≤ C_g j :=
    Finset.sum_nonneg fun i _ => by have := hBχ_nn i; have := hCsch_nn (j - i); positivity
  obtain ⟨c_hess, hchess_pos, hchess⟩ := bowl_hessian_min hv_norm hδb_pos
  -- Fixed positive height threshold `c_h` on the sphere cap `{‖base v x‖ ≤ δ_b * |height v x|}`
  let c_h : ℝ := 1 / Real.sqrt (1 + δ_b ^ 2)
  have hch_pos : 0 < c_h := by dsimp only [c_h]; positivity
  let U_cap : Set (E m) := {x : E m | c_h / 2 < |height v x|}
  have hUcap_open : IsOpen U_cap :=
    isOpen_lt continuous_const ((height v).continuous.abs)
  have hside_cd_cap : ContDiffOn ℝ ∞ (side v) U_cap := fun x hx =>
    (coord_smooth _ (abs_pos.mp (lt_trans (half_pos hch_pos) hx))).contDiffWithinAt
  have habs_cd_cap : ContDiffOn ℝ ∞ (fun x : E m => |height v x|) U_cap := fun x hx =>
    (((height v).contDiff.contDiffAt).norm ℝ (abs_pos.mp (lt_trans (half_pos hch_pos) hx))).contDiffWithinAt
  let K_cap : Set (E m) := {x ∈ Metric.sphere (0 : E m) 1 | c_h ≤ |height v x|}
  have hKcap_comp : IsCompact K_cap :=
    (isCompact_sphere (0 : E m) 1).of_isClosed_subset
      ((isClosed_sphere).inter (isClosed_le continuous_const (height v).continuous.abs))
      (fun _ hx => hx.1)
  have hKcap_sub : K_cap ⊆ U_cap := fun _ hx => lt_of_lt_of_le (half_lt_self hch_pos) hx.2
  -- Uniform `C^i` bounds on `K_cap` for `|height v|` and `side v`
  have habs_bd_ex (i : ℕ) : ∃ B : ℝ, 0 ≤ B ∧ ∀ x ∈ K_cap, ‖iteratedFDeriv ℝ i (fun y : E m => |height v y|) x‖ ≤ B := by
    have hcont : ContinuousOn (fun x : E m => ‖iteratedFDeriv ℝ i (fun y : E m => |height v y|) x‖) K_cap := by
      have h1 : ContinuousOn (fun x => iteratedFDerivWithin ℝ i (fun y : E m => |height v y|) U_cap x) K_cap :=
        (habs_cd_cap.continuousOn_iteratedFDerivWithin (by simp) hUcap_open.uniqueDiffOn).mono hKcap_sub
      exact h1.norm.congr fun x hx => by dsimp only; rw [iteratedFDerivWithin_of_isOpen i hUcap_open (hKcap_sub hx)]
    obtain ⟨B, hB⟩ := hKcap_comp.exists_bound_of_continuousOn hcont
    refine ⟨max B 0, le_max_right _ _, fun x hx => ?_⟩
    have h1 := hB x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] at h1
    exact h1.trans (le_max_left _ _)
  choose B_abs hBabs_nn hBabs using habs_bd_ex
  have hside_bd_ex (i : ℕ) : ∃ B : ℝ, 1 ≤ B ∧ ∀ x ∈ K_cap, ‖iteratedFDeriv ℝ i (side v) x‖ ≤ B := by
    have hcont : ContinuousOn (fun x : E m => ‖iteratedFDeriv ℝ i (side v) x‖) K_cap := by
      have h1 : ContinuousOn (fun x => iteratedFDerivWithin ℝ i (side v) U_cap x) K_cap :=
        (hside_cd_cap.continuousOn_iteratedFDerivWithin (by simp) hUcap_open.uniqueDiffOn).mono hKcap_sub
      exact h1.norm.congr fun x hx => by dsimp only; rw [iteratedFDerivWithin_of_isOpen i hUcap_open (hKcap_sub hx)]
    obtain ⟨B, hB⟩ := hKcap_comp.exists_bound_of_continuousOn hcont
    refine ⟨max B 1, le_max_right _ _, fun x hx => ?_⟩
    have h1 := hB x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] at h1
    exact h1.trans (le_max_left _ _)
  choose B_side hBside_ge1 hBside using hside_bd_ex
  -- Final `C_jet k` and `M₀ > 0`
  let D_side (k : ℕ) : ℝ := 1 + ∑ j ∈ Finset.range (k + 1), B_side j
  have hDside_ge1 (k : ℕ) : 1 ≤ D_side k := by
    dsimp only [D_side]
    have : 0 ≤ ∑ j ∈ Finset.range (k + 1), B_side j :=
      Finset.sum_nonneg fun j _ => by linarith [hBside_ge1 j]
    linarith
  let C_g_max (k : ℕ) : ℝ := ∑ j ∈ Finset.range (k + 1), C_g j
  have hCgmax_nn (k : ℕ) : 0 ≤ C_g_max k := Finset.sum_nonneg fun j _ => hCg_jet_nn j
  let C_jet (k : ℕ) : ℝ :=
    ∑ i ∈ Finset.range (k + 1),
      (k.choose i : ℝ) * B_abs i * (((k - i).factorial : ℝ) * C_g_max (k - i) * D_side (k - i) ^ (k - i))
  have hCjet_nn (k : ℕ) : 0 ≤ C_jet k := by
    refine Finset.sum_nonneg fun i _ => ?_
    have := hBabs_nn i; have := hCgmax_nn (k - i); have := hDside_ge1 (k - i)
    positivity
  let M₀ : ℝ := min
    (min (1 / (2 * (B_β * C_grad + 1))) (R_p / (16 * (C_e + 1))))
    (min (1 / (2 * (C_g 0 + 1))) (c_hess / (2 * (C_g 2 + 1))))
  have hM₀_pos : 0 < M₀ := by
    dsimp only [M₀]
    have := hCg_jet_nn 0; have := hCg_jet_nn 2
    positivity
  refine ⟨M₀, C_jet, hM₀_pos, hCjet_nn, ?_⟩
  -- Now fix ANY `H`, `H_C`, `M ∈ [0, M₀]`!
  intro H H_C M hM0 hMle hHcrit hHC_cd hHC_real hHC_bd q
  -- 1. Gradient bound for `H_C` on `ball 0 (r_u / 2)`
  have hHC_grad_bd : ∀ z ∈ ball (0 : UC m) (r_u / 2), ‖fderiv ℂ H_C z‖ ≤ C_grad * M := by
    intro z hz
    have h1 := hCg H_C M hM0 hHC_cd hHC_bd z hz
    rwa [norm_iteratedFDeriv_one] at h1
  let dH_C (j : Fin m) (z : UC m) : ℂ := fderiv ℂ H_C z (Pi.single j 1)
  have hdH_C_bd : ∀ j : Fin m, ∀ z ∈ ball (0 : UC m) (r_u / 2), ‖dH_C j z‖ ≤ C_grad * M := by
    intro j z hz
    dsimp only [dH_C]
    let ej : UC m := Pi.single (M := fun _ : Fin m => ℂ) j (1 : ℂ)
    have h1 : ‖ej‖ ≤ 1 := by
      rw [pi_norm_le_iff_of_nonneg zero_le_one]; intro k
      by_cases hk : k = j
      · subst hk; simp [ej]
      · simp [ej, Pi.single_eq_of_ne hk]
    calc ‖fderiv ℂ H_C z ej‖
        ≤ ‖fderiv ℂ H_C z‖ * ‖ej‖ := (fderiv ℂ H_C z).le_opNorm ej
      _ ≤ (C_grad * M) * 1 := mul_le_mul (hHC_grad_bd z hz) h1 (norm_nonneg _) (by positivity)
      _ = C_grad * M := mul_one _
  have hdH_C_cd : ∀ j : Fin m, ContDiffOn ℂ ∞ (dH_C j) (ball 0 (r_u / 2)) := by
    intro j
    have hfd : ContDiffOn ℂ ∞ (fderiv ℂ H_C) (ball 0 (r_u / 2)) :=
      (hHC_cd.mono (ball_subset_ball (lt_trans (half_lt_self hr_u_pos) hr_u_lt_δ₀).le)).fderiv_of_isOpen
        isOpen_ball (by simp)
    let ej : UC m := Pi.single (M := fun _ : Fin m => ℂ) j (1 : ℂ)
    exact (ContinuousLinearMap.apply ℂ ℂ ej).contDiff.contDiffOn.comp hfd (mapsTo_univ _ _)
  -- Reality of `dH_C j` on real vectors
  have hdH_C_real : ∀ j : Fin m, ∀ u ∈ ball (0 : U m) (r_u / 2),
      dH_C j (ofRealCLM m u) = (fderiv ℝ H u (Pi.single j 1) : ℂ) := by
    intro j u hu
    have huC : ofRealCLM m u ∈ ball (0 : UC m) δ₀ := by
      rw [mem_ball, dist_zero_right, norm_ofRealCLM_apply]
      rw [mem_ball, dist_zero_right] at hu
      linarith
    have hdaC : HasFDerivAt H_C (fderiv ℂ H_C (ofRealCLM m u)) (ofRealCLM m u) :=
      ((hHC_cd.differentiableOn (by simp)).differentiableAt (isOpen_ball.mem_nhds huC)).hasFDerivAt
    have hcompC : HasFDerivAt (fun x : U m => H_C (ofRealCLM m x))
        ((fderiv ℂ H_C (ofRealCLM m u)).restrictScalars ℝ |>.comp (ofRealCLM m)) u :=
      (hdaC.restrictScalars ℝ).comp u (ofRealCLM m).hasFDerivAt
    have hcomp_eq : (fun x : U m => H_C (ofRealCLM m x)) =ᶠ[𝓝 u] (fun x : U m => (H x : ℂ)) := by
      have hu_δ : u ∈ ball (0 : U m) δ₀ := by
        rw [mem_ball, dist_zero_right] at hu ⊢; linarith
      filter_upwards [isOpen_ball.mem_nhds hu_δ] with x hx
      exact hHC_real x hx
    have hH_at : HasFDerivAt H (fderiv ℝ H u) u := by
      have hcd : ContDiffAt ℝ ∞ (fun x : U m => (H_C (ofRealCLM m x)).re) u :=
        Complex.reCLM.contDiff.contDiffAt.comp u
          (((hHC_cd.contDiffAt (isOpen_ball.mem_nhds huC)).restrict_scalars ℝ).comp u (ofRealCLM m).contDiff.contDiffAt)
      have heqR : H =ᶠ[𝓝 u] fun x => (H_C (ofRealCLM m x)).re :=
        hcomp_eq.mono fun x hx => by dsimp only at hx ⊢; rw [hx, Complex.ofReal_re]
      exact ((hcd.congr_of_eventuallyEq heqR).differentiableAt (by simp)).hasFDerivAt
    have hcompR : HasFDerivAt (fun x : U m => (H x : ℂ)) (Complex.ofRealCLM.comp (fderiv ℝ H u)) u :=
      Complex.ofRealCLM.hasFDerivAt.comp u hH_at
    have hfd_eq := hcompC.unique (hcompR.congr_of_eventuallyEq hcomp_eq)
    have h1 := DFunLike.congr_fun hfd_eq (Pi.single j (1 : ℝ))
    have hsing : ofRealCLM m (Pi.single j (1 : ℝ)) = Pi.single j (1 : ℂ) := by
      ext k; by_cases hk : k = j
      · subst hk; simp
      · simp [Pi.single_eq_of_ne hk]
    simpa only [dH_C, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
      hsing, Complex.ofRealCLM_apply] using h1
  -- 2. Define holomorphic perturbation `e_C : UC m → UC m` on `ball 0 R_p`
  let denC (p : UC m) : ℂ := 1 + ∑ j : Fin m, (β j : ℂ) * dH_C j (uOfPC p)
  let numC (p : UC m) : ℂ := (α : ℂ) + ∑ j : Fin m, (β j : ℂ) * p j
  let e_C (p : UC m) : UC m := fun i => -(numC p / denC p) * dH_C i (uOfPC p)
  have hden_ge : ∀ p ∈ ball (0 : UC m) R_p, (1 / 2 : ℝ) ≤ ‖denC p‖ := by
    intro p hp
    have hsum_le : ‖∑ j : Fin m, (β j : ℂ) * dH_C j (uOfPC p)‖ ≤ B_β * (C_grad * M) := by
      calc ‖∑ j : Fin m, (β j : ℂ) * dH_C j (uOfPC p)‖
          ≤ ∑ j : Fin m, ‖(β j : ℂ) * dH_C j (uOfPC p)‖ := norm_sum_le _ _
        _ ≤ ∑ j : Fin m, |β j| * (C_grad * M) := Finset.sum_le_sum fun j _ => by
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
            exact mul_le_mul_of_nonneg_left (hdH_C_bd j _ (huOfPC_maps p hp)) (abs_nonneg _)
        _ = B_β * (C_grad * M) := by rw [← Finset.sum_mul]
    have hBM_le : B_β * (C_grad * M) ≤ 1 / 2 := by
      have h1 : M ≤ 1 / (2 * (B_β * C_grad + 1)) :=
        hMle.trans ((min_le_left _ _).trans (min_le_left _ _))
      have hpos : 0 < 2 * (B_β * C_grad + 1) := by positivity
      have h2 := (le_div_iff₀ hpos).mp h1
      nlinarith
    have htri := norm_sub_norm_le (1 : ℂ) (-(∑ j : Fin m, (β j : ℂ) * dH_C j (uOfPC p)))
    rw [sub_neg_eq_add, norm_one, norm_neg] at htri
    dsimp only [denC]; linarith
  have hnum_le : ∀ p ∈ ball (0 : UC m) R_p, ‖numC p‖ ≤ B_lin := by
    intro p hp
    rw [mem_ball, dist_zero_right] at hp
    have hsum_le : ‖∑ j : Fin m, (β j : ℂ) * p j‖ ≤ B_β * R_p := by
      calc ‖∑ j : Fin m, (β j : ℂ) * p j‖
          ≤ ∑ j : Fin m, ‖(β j : ℂ) * p j‖ := norm_sum_le _ _
        _ ≤ ∑ j : Fin m, |β j| * R_p := Finset.sum_le_sum fun j _ => by
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
            exact mul_le_mul_of_nonneg_left ((norm_le_pi_norm p j).trans hp.le) (abs_nonneg _)
        _ = B_β * R_p := by rw [← Finset.sum_mul]
    calc ‖numC p‖ ≤ ‖(α : ℂ)‖ + ‖∑ j : Fin m, (β j : ℂ) * p j‖ := norm_add_le _ _
      _ ≤ |α| + B_β * R_p := by rw [Complex.norm_real, Real.norm_eq_abs]; linarith
  have heC_bd : ∀ p ∈ ball (0 : UC m) R_p, ‖e_C p‖ ≤ C_e * M := by
    intro p hp
    rw [pi_norm_le_iff_of_nonneg (by positivity)]
    intro i
    dsimp only [e_C]
    rw [norm_mul, norm_neg, norm_div]
    have hden := hden_ge p hp
    have hnum := hnum_le p hp
    have hdH := hdH_C_bd i _ (huOfPC_maps p hp)
    have hfrac : ‖numC p‖ / ‖denC p‖ ≤ 2 * B_lin := by
      rw [div_le_iff₀ (by linarith)]; nlinarith
    calc ‖numC p‖ / ‖denC p‖ * ‖dH_C i (uOfPC p)‖
        ≤ (2 * B_lin) * (C_grad * M) := mul_le_mul hfrac hdH (norm_nonneg _) (by positivity)
      _ = C_e * M := by dsimp only [C_e]; ring
  have heC_cd : ContDiffOn ℂ ∞ e_C (ball 0 R_p) := by
    have hden_cd : ContDiffOn ℂ ∞ denC (ball 0 R_p) := by
      refine contDiffOn_const.add (ContDiffOn.sum fun j _ => contDiffOn_const.mul ?_)
      exact (hdH_C_cd j).comp huOfPC_cd huOfPC_maps
    have hnum_cd : ContDiffOn ℂ ∞ numC (ball 0 R_p) := by
      refine contDiffOn_const.add (ContDiffOn.sum fun j _ => contDiffOn_const.mul ?_)
      exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin m => ℂ) j).contDiff.contDiffOn
    intro p hp
    have hden_ne : denC p ≠ 0 := by
      intro h0; have := hden_ge p hp; rw [h0, norm_zero] at this; linarith
    have hfrac_at : ContDiffAt ℂ ∞ (fun z => -(numC z / denC z)) p :=
      ((hnum_cd.contDiffAt (isOpen_ball.mem_nhds hp)).div
        (hden_cd.contDiffAt (isOpen_ball.mem_nhds hp)) hden_ne).neg
    refine (contDiffAt_pi.mpr fun i => ?_).contDiffWithinAt
    exact hfrac_at.mul (((hdH_C_cd i).comp huOfPC_cd huOfPC_maps).contDiffAt (isOpen_ball.mem_nhds hp))
  have hCeM_le : C_e * M ≤ R_p / 16 := by
    have h1 : M ≤ R_p / (16 * (C_e + 1)) :=
      hMle.trans ((min_le_left _ _).trans (min_le_right _ _))
    have hpos : 0 < 16 * (C_e + 1) := by positivity
    have h2 := (le_div_iff₀ hpos).mp h1
    nlinarith
  -- 3. Invert `p ↦ p + e_C p` holomorphically via `holomorphic_perturbation_inverse`!
  obtain ⟨B_C, hBC_cd, hBC_in, hBC_fix, hBC_dist, hBC_pres⟩ :=
    holomorphic_perturbation_inverse hRp_pos (by positivity) hCeM_le heC_cd heC_bd
  -- `e_C` preserves real vectors on `ball 0 R_p`, so `B_C` preserves real vectors on `ball 0 (R_p / 8)`!
  have heC_real_pres : ∀ z ∈ ball (0 : UC m) R_p, isRealVec z → isRealVec (e_C z) := by
    intro z hz hzr
    let y : U m := reCLM m z
    have hzy : z = ofRealCLM m y := isRealVec_eq_ofRealCLM hzr
    have hy_ball : y ∈ ball (0 : U m) R_p := by
      rw [hzy, mem_ball_ofReal] at hz; exact hz
    let u_y : U m := fun j => y j / Real.sqrt (1 + ∑ k : Fin m, (y k) ^ 2)
    have huOfPC_eq : uOfPC (ofRealCLM m y) = ofRealCLM m u_y := by
      ext j; simp [uOfPC, bowlC_ofReal, u_y]
    have huy_ball : u_y ∈ ball (0 : U m) (r_u / 2) := by
      have h1 := huOfPC_maps _ (mem_ball_ofReal.mpr hy_ball)
      rwa [huOfPC_eq, mem_ball_ofReal] at h1
    rw [hzy]
    intro i
    have hd_all (j : Fin m) : dH_C j (uOfPC (ofRealCLM m y)) = (fderiv ℝ H u_y (Pi.single j 1) : ℂ) := by
      rw [huOfPC_eq]; exact hdH_C_real j u_y huy_ball
    have hnum_r : numC (ofRealCLM m y) = ((α + ∑ j : Fin m, β j * y j : ℝ) : ℂ) := by
      dsimp only [numC]; push_cast; rfl
    have hden_r : denC (ofRealCLM m y) = ((1 + ∑ j : Fin m, β j * fderiv ℝ H u_y (Pi.single j 1) : ℝ) : ℂ) := by
      dsimp only [denC]; simp_rw [hd_all]; push_cast; rfl
    dsimp only [e_C]
    rw [hnum_r, hden_r, hd_all i]
    norm_cast
  have hBC_real : ∀ y ∈ ball (0 : U m) (R_p / 8),
      B_C (ofRealCLM m y) = ofRealCLM m (reCLM m (B_C (ofRealCLM m y))) := fun y hy =>
    isRealVec_eq_ofRealCLM (hBC_pres isRealVec (isClosed_isRealVec m) heC_real_pres
      (fun a b ha hb j => by simp [ha j, hb j]) _ (mem_ball_ofReal.mpr hy) (isRealVec_ofRealCLM y))
  -- 4. Define holomorphic support profile `prof_C` and `diff_C = prof_C - bowlC` on `ball 0 (R_p / 8)`
  let A_C (y : UC m) : UC m := uOfPC (B_C y)
  let prof_C (y : UC m) : ℂ :=
    radialC (A_C y) + (∑ j : Fin m, A_C y j * y j) + H_C (A_C y) * numC y
  let diff_C (y : UC m) : ℂ := prof_C y - bowlC y
  have hAC_maps : ∀ y ∈ ball (0 : UC m) (R_p / 8), A_C y ∈ ball (0 : UC m) (r_u / 2) := fun y hy =>
    huOfPC_maps (B_C y) (ball_subset_ball (by linarith) (hBC_in y hy))
  have hAC_cd : ContDiffOn ℂ ∞ A_C (ball 0 (R_p / 8)) :=
    huOfPC_cd.comp hBC_cd (fun y hy => ball_subset_ball (by linarith) (hBC_in y hy))
  have hdiffC_cd : ContDiffOn ℂ ∞ diff_C (ball 0 (R_p / 8)) := by
    have h1 : ContDiffOn ℂ ∞ (fun y => radialC (A_C y)) (ball 0 (R_p / 8)) :=
      hradC.1.comp hAC_cd (fun y hy => ball_subset_ball (half_lt_self hr_u_pos).le (hAC_maps y hy))
    have h2 : ContDiffOn ℂ ∞ (fun y => ∑ j : Fin m, A_C y j * y j) (ball 0 (R_p / 8)) :=
      ContDiffOn.sum fun j _ =>
        ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin m => ℂ) j).contDiff.contDiffOn.comp hAC_cd
          (mapsTo_univ _ _)).mul
          (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin m => ℂ) j).contDiff.contDiffOn
    have h3 : ContDiffOn ℂ ∞ (fun y => H_C (A_C y)) (ball 0 (R_p / 8)) :=
      hHC_cd.comp hAC_cd (fun y hy => ball_subset_ball (lt_trans (half_lt_self hr_u_pos) hr_u_lt_δ₀).le (hAC_maps y hy))
    have h4 : ContDiffOn ℂ ∞ numC (ball 0 (R_p / 8)) :=
      contDiffOn_const.add (ContDiffOn.sum fun j _ => contDiffOn_const.mul
        (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin m => ℂ) j).contDiff.contDiffOn)
    exact ((h1.add h2).add (h3.mul h4)).sub (hbowlC.1.mono (ball_subset_ball (by linarith)))
  have hbowl_id : ∀ y ∈ ball (0 : UC m) (R_p / 8),
      radialC (uOfPC y) + ∑ j : Fin m, uOfPC y j * y j = bowlC y := fun y hy =>
    bowlC_identity (r := R_p / 8) (by dsimp only [R_p, r_u]; linarith [min_le_right (δ₀ / 2) (1 / (4 * ((m : ℝ) + 1)))]) hy
  -- Quantitative bound `‖diff_C y‖ ≤ C_diff * M` on `ball 0 (R_p / 8)`
  have hdiffC_bd : ∀ y ∈ ball (0 : UC m) (R_p / 8), ‖diff_C y‖ ≤ C_diff * M := by
    intro y hy
    have hBy_in := hBC_in y hy
    have hy_in4 : y ∈ ball (0 : UC m) (R_p / 4) := ball_subset_ball (by linarith) hy
    have hAC_sub : ‖A_C y - uOfPC y‖ ≤ L_u * (C_e * M) := by
      have hconv : Convex ℝ (ball (0 : UC m) (R_p / 4)) := convex_ball 0 (R_p / 4)
      have hdiff : ∀ p ∈ ball (0 : UC m) (R_p / 4), DifferentiableAt ℝ (uOfPC (m := m)) p := fun p hp =>
        ((huOfPC_cd.differentiableOn (by simp)).differentiableAt
          (isOpen_ball.mem_nhds (ball_subset_ball (by linarith) hp))).restrictScalars ℝ
      have hfd : ∀ p ∈ ball (0 : UC m) (R_p / 4), ‖fderiv ℝ (uOfPC (m := m)) p‖ ≤ L_u := by
        intro p hp
        have hda : DifferentiableAt ℂ (uOfPC (m := m)) p :=
          (huOfPC_cd.differentiableOn (by simp)).differentiableAt
            (isOpen_ball.mem_nhds (ball_subset_ball (by linarith) hp))
        rw [(hda.hasFDerivAt.restrictScalars ℝ).fderiv, ContinuousLinearMap.norm_restrictScalars]
        exact hLu_bd p hp
      exact (hconv.norm_image_sub_le_of_norm_fderiv_le hdiff hfd hy_in4 hBy_in).trans
        (mul_le_mul_of_nonneg_left (hBC_dist y hy) hLu_nn)
    have hrad_sub : ‖radialC (A_C y) - radialC (uOfPC y)‖ ≤ L_r * ‖A_C y - uOfPC y‖ := by
      have hconv : Convex ℝ (ball (0 : UC m) (r_u / 2)) := convex_ball 0 (r_u / 2)
      have hdiff : ∀ z ∈ ball (0 : UC m) (r_u / 2), DifferentiableAt ℝ (radialC (m := m)) z := fun z hz =>
        ((hradC.1.differentiableOn (by simp)).differentiableAt
          (isOpen_ball.mem_nhds (ball_subset_ball (half_lt_self hr_u_pos).le hz))).restrictScalars ℝ
      have hfd : ∀ z ∈ ball (0 : UC m) (r_u / 2), ‖fderiv ℝ (radialC (m := m)) z‖ ≤ L_r := by
        intro z hz
        have hda : DifferentiableAt ℂ (radialC (m := m)) z :=
          (hradC.1.differentiableOn (by simp)).differentiableAt
            (isOpen_ball.mem_nhds (ball_subset_ball (half_lt_self hr_u_pos).le hz))
        rw [(hda.hasFDerivAt.restrictScalars ℝ).fderiv, ContinuousLinearMap.norm_restrictScalars]
        exact hLr_bd z hz
      exact hconv.norm_image_sub_le_of_norm_fderiv_le hdiff hfd
        (huOfPC_maps y (ball_subset_ball (by linarith) hy)) (hAC_maps y hy)
    have hsum_sub : ‖∑ j : Fin m, (A_C y j - uOfPC y j) * y j‖ ≤ (m : ℝ) * (R_p / 8) * ‖A_C y - uOfPC y‖ := by
      have hy_lt : ‖y‖ < R_p / 8 := by rwa [mem_ball, dist_zero_right] at hy
      calc ‖∑ j : Fin m, (A_C y j - uOfPC y j) * y j‖
          ≤ ∑ j : Fin m, ‖(A_C y j - uOfPC y j) * y j‖ := norm_sum_le _ _
        _ ≤ ∑ _j : Fin m, ‖A_C y - uOfPC y‖ * (R_p / 8) := Finset.sum_le_sum fun j _ => by
            rw [norm_mul]
            exact mul_le_mul (norm_le_pi_norm (A_C y - uOfPC y) j)
              ((norm_le_pi_norm y j).trans hy_lt.le) (norm_nonneg _) (norm_nonneg _)
        _ = (m : ℝ) * (R_p / 8) * ‖A_C y - uOfPC y‖ := by simp; ring
    have hH_mul : ‖H_C (A_C y) * numC y‖ ≤ M * B_lin := by
      rw [norm_mul]
      exact mul_le_mul
        (hHC_bd (A_C y) (ball_subset_ball (lt_trans (half_lt_self hr_u_pos) hr_u_lt_δ₀).le (hAC_maps y hy)))
        (hnum_le y (ball_subset_ball (by linarith) hy)) (norm_nonneg _) hM0
    have hrew : diff_C y = (radialC (A_C y) - radialC (uOfPC y)) +
        (∑ j : Fin m, (A_C y j - uOfPC y j) * y j) + H_C (A_C y) * numC y := by
      dsimp only [diff_C, prof_C]
      rw [← hbowl_id y hy]
      have hsub_s : (∑ j : Fin m, A_C y j * y j) - (∑ j : Fin m, uOfPC y j * y j) =
          ∑ j : Fin m, (A_C y j - uOfPC y j) * y j := by
        rw [← Finset.sum_sub_distrib]; apply Finset.sum_congr rfl; intro j _; ring
      linear_combination hsub_s
    rw [hrew]
    have h1 := norm_add_le ((radialC (A_C y) - radialC (uOfPC y)) + ∑ j : Fin m, (A_C y j - uOfPC y j) * y j)
      (H_C (A_C y) * numC y)
    have h2 := norm_add_le (radialC (A_C y) - radialC (uOfPC y)) (∑ j : Fin m, (A_C y j - uOfPC y j) * y j)
    have hcomb : (L_r + (m : ℝ) * (R_p / 8)) * ‖A_C y - uOfPC y‖ ≤ (L_r + (m : ℝ) * (R_p / 8)) * (L_u * (C_e * M)) :=
      mul_le_mul_of_nonneg_left hAC_sub (by positivity)
    dsimp only [C_diff]
    linarith
  -- 5. Define real support profile `g(x) = bowl 1 x + χ x * diff_R (projW W x)`
  let diff_R (y : U m) : ℝ := (diff_C (ofRealCLM m y)).re
  let bump_g (x : E m) : ℝ := χ x * diff_R (projW W x)
  let g (x : E m) : ℝ := bowl 1 x + bump_g x
  have hdiffR_cd : ContDiffOn ℝ ∞ diff_R (ball 0 (R_p / 8)) := fun y hy =>
    (Complex.reCLM.contDiff.contDiffAt.comp y
      (((hdiffC_cd.contDiffAt (isOpen_ball.mem_nhds (mem_ball_ofReal.mpr hy))).restrict_scalars ℝ).comp y
        (ofRealCLM m).contDiff.contDiffAt)).contDiffWithinAt
  have hdiffR_jet : ∀ j : ℕ, ∀ y ∈ ball (0 : U m) (R_p / 16),
      ‖iteratedFDeriv ℝ j diff_R y‖ ≤ C_sch j * C_diff * M := by
    intro j y hy
    have h1 := norm_iteratedFDeriv_real_comp_clm_le (k := j) (ofRealCLM m) Complex.reCLM
      norm_ofRealCLM_le (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => by
        rw [one_mul]; exact Complex.abs_re_le_norm z)
      isOpen_ball hdiffC_cd (mem_ball_ofReal.mpr (ball_subset_ball (by linarith) hy))
    have h2 := hCsch j diff_C (C_diff * M) (by positivity) hdiffC_cd hdiffC_bd
      (ofRealCLM m y) (mem_ball_ofReal.mpr hy)
    calc ‖iteratedFDeriv ℝ j diff_R y‖ ≤ ‖iteratedFDeriv ℂ j diff_C (ofRealCLM m y)‖ := h1
      _ ≤ C_sch j * (C_diff * M) := h2
      _ = C_sch j * C_diff * M := by ring
  have hdiffR_comp_cd : ContDiffOn ℝ ∞ (fun x : E m => diff_R (projW W x)) (ball 0 (R_p / 16)) := by
    have hsub : ContDiffOn ℝ ∞ diff_R (ball 0 (R_p / 16)) := hdiffR_cd.mono (ball_subset_ball (by linarith [hRp_pos]))
    refine hsub.comp (projW W).contDiff.contDiffOn ?_
    intro x hx
    rw [mem_ball, dist_zero_right] at hx ⊢
    calc ‖projW W x‖ ≤ ‖projW W‖ * ‖x‖ := (projW W).le_opNorm x
      _ ≤ 1 * ‖x‖ := mul_le_mul_of_nonneg_right (norm_projW_le hortho) (norm_nonneg x)
      _ = ‖x‖ := one_mul _
      _ < R_p / 16 := hx
  have hdiffR_comp_jet : ∀ j : ℕ, ∀ x ∈ ball (0 : E m) (R_p / 16),
      ‖iteratedFDeriv ℝ j (fun y : E m => diff_R (projW W y)) x‖ ≤ C_sch j * C_diff * M := by
    intro j x hx
    have hpx : projW W x ∈ ball (0 : U m) (R_p / 16) := by
      rw [mem_ball, dist_zero_right] at hx ⊢
      exact ((projW W).le_opNorm x).trans_lt (by nlinarith [norm_projW_le hortho, norm_nonneg x])
    have hpre : IsOpen ((projW W) ⁻¹' ball (0 : U m) (R_p / 16)) := isOpen_ball.preimage (projW W).continuous
    have heq : iteratedFDeriv ℝ j (diff_R ∘ projW W) x =
        (iteratedFDeriv ℝ j diff_R (projW W x)).compContinuousLinearMap (fun _ => projW W) := by
      rw [← iteratedFDerivWithin_of_isOpen j hpre hpx, ← iteratedFDerivWithin_of_isOpen j isOpen_ball hpx]
      exact (projW W).iteratedFDerivWithin_comp_right (hdiffR_cd.mono (ball_subset_ball (by linarith [hRp_pos])))
        isOpen_ball.uniqueDiffOn hpre.uniqueDiffOn hpx (by simp)
    rw [show (fun y : E m => diff_R (projW W y)) = diff_R ∘ projW W from rfl, heq]
    have hprod : (∏ _i : Fin j, ‖projW W‖) ≤ 1 := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      exact pow_le_one₀ (norm_nonneg _) (norm_projW_le hortho)
    calc ‖(iteratedFDeriv ℝ j diff_R (projW W x)).compContinuousLinearMap (fun _ => projW W)‖
        ≤ ‖iteratedFDeriv ℝ j diff_R (projW W x)‖ * ∏ _i : Fin j, ‖projW W‖ :=
          ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
      _ ≤ (C_sch j * C_diff * M) * 1 :=
          mul_le_mul (hdiffR_jet j _ hpx) hprod (by positivity) (by have := hCsch_nn j; positivity)
      _ = C_sch j * C_diff * M := mul_one _
  have hbump_cd : ContDiff ℝ ∞ bump_g := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : ‖x‖ < R_p / 16
    · exact hχ_cd.contDiffAt.mul (hdiffR_comp_cd.contDiffAt (isOpen_ball.mem_nhds (by simpa [mem_ball, dist_zero_right] using hx)))
    · have hgt : δ_b < ‖x‖ := lt_of_lt_of_le hδb_lt_R16 (not_lt.mp hx)
      have hev : bump_g =ᶠ[𝓝 x] fun _ => (0 : ℝ) :=
        (continuous_norm.continuousAt.eventually (lt_mem_nhds hgt)).mono fun y hy => by
          simp [bump_g, hχ_zero y hy.le]
      exact contDiffAt_const.congr_of_eventuallyEq hev
  have hbump_jet : ∀ j : ℕ, ∀ x : E m, ‖iteratedFDeriv ℝ j bump_g x‖ ≤ C_g j * M := by
    intro j x
    by_cases hx : ‖x‖ ≤ δ_b
    · have hx_open : x ∈ ball (0 : E m) (R_p / 16) := by
        rw [mem_ball, dist_zero_right]; exact hx.trans_lt hδb_lt_R16
      have hmul := norm_iteratedFDerivWithin_mul_le (𝕜 := ℝ) (n := j) (N := ∞)
        hχ_cd.contDiffOn hdiffR_comp_cd isOpen_ball.uniqueDiffOn hx_open (by simp)
      rw [iteratedFDerivWithin_of_isOpen j isOpen_ball hx_open] at hmul
      refine hmul.trans ?_
      dsimp only [C_g]
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [iteratedFDerivWithin_of_isOpen i isOpen_ball hx_open,
          iteratedFDerivWithin_of_isOpen (j - i) isOpen_ball hx_open]
      have h1 := hBχ i x (by rwa [mem_closedBall, dist_zero_right])
      have h2 := hdiffR_comp_jet (j - i) x hx_open
      have hch_nn : (0 : ℝ) ≤ (j.choose i : ℝ) := Nat.cast_nonneg _
      have hB_nn : 0 ≤ B_χ i := hBχ_nn i
      calc (j.choose i : ℝ) * ‖iteratedFDeriv ℝ i χ x‖ * ‖iteratedFDeriv ℝ (j - i) (fun y => diff_R (projW W y)) x‖
          ≤ (j.choose i : ℝ) * B_χ i * (C_sch (j - i) * C_diff * M) := by
            gcongr
        _ = (j.choose i : ℝ) * B_χ i * (C_sch (j - i) * C_diff) * M := by ring
    · have hgt : δ_b < ‖x‖ := not_le.mp hx
      have hev : bump_g =ᶠ[𝓝 x] fun _ => (0 : ℝ) :=
        (continuous_norm.continuousAt.eventually (lt_mem_nhds hgt)).mono fun y hy => by
          simp [bump_g, hχ_zero y hy.le]
      rw [(Filter.EventuallyEq.iteratedFDeriv (𝕜 := ℝ) hev j).eq_of_nhds]
      have hz0 : ‖iteratedFDeriv ℝ j (fun _ : E m => (0 : ℝ)) x‖ = 0 := by
        cases j with
        | zero => simp
        | succ j => rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero j)]; simp
      rw [hz0]
      exact mul_nonneg (hCg_jet_nn j) hM0
  have hg_cd : ContDiff ℝ ∞ g := (bowl_smooth one_pos).add hbump_cd
  have hg_round : ∀ y : E m, r ≤ ‖y‖ → g y = bowl 1 y := by
    intro y hy
    simp [g, bump_g, hχ_zero y (hδb_le_r.trans hy)]
  -- 6. Prove `Strong g`
  have hg_strong : Strong g := by
    intro x
    by_cases hx : ‖x‖ ≤ δ_b
    · have h0_bd : |bump_g x| ≤ C_g 0 * M := by
        have h := hbump_jet 0 x
        rwa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h
      have hCM0 : C_g 0 * M ≤ 1 / 2 := by
        have h1 : M ≤ 1 / (2 * (C_g 0 + 1)) := hMle.trans ((min_le_right _ _).trans (min_le_left _ _))
        have hpos : 0 < 2 * (C_g 0 + 1) := by have := hCg_jet_nn 0; positivity
        have h2 := (le_div_iff₀ hpos).mp h1
        nlinarith [hCg_jet_nn 0]
      have hbowl_ge1 : 1 ≤ bowl 1 x := by
        unfold bowl; rw [Real.one_le_sqrt]; nlinarith [sq_nonneg ‖x‖]
      refine ⟨by dsimp only [g]; linarith [(abs_le.mp h0_bd).1], hg_cd.contDiffAt, fun u hu => ?_⟩
      have hune : ‖u‖ ≠ 0 := norm_ne_zero_iff.mpr hu
      let u1 : E m := ‖u‖⁻¹ • u
      have hu1_sph : u1 ∈ Metric.sphere (0 : E m) 1 := by simp [u1, norm_smul, hune]
      have hhess_b : c_hess ≤ hessianDiag (bowl 1) x u1 :=
        hchess x (by rwa [mem_closedBall, dist_zero_right]) u1 hu1_sph
      have hhess_g_split : hessianDiag g x u1 = hessianDiag (bowl 1) x u1 + hessianDiag bump_g x u1 := by
        unfold hessianDiag
        have hfd_eq : fderiv ℝ g = fun y => fderiv ℝ (bowl 1) y + fderiv ℝ bump_g y := by
          funext y
          exact fderiv_add ((bowl_smooth one_pos).differentiable (by simp) y)
            (hbump_cd.differentiable (by simp) y)
        rw [hfd_eq]
        have hd1 : DifferentiableAt ℝ (fderiv ℝ (bowl 1)) x :=
          ((bowl_smooth one_pos).fderiv_right (m := (1 : ℕ∞ω)) (by simp)).differentiable (by simp) x
        have hd2 : DifferentiableAt ℝ (fderiv ℝ bump_g) x :=
          (hbump_cd.fderiv_right (m := (1 : ℕ∞ω)) (by simp)).differentiable (by simp) x
        rw [fderiv_fun_add hd1 hd2]
        simp
      have hhess_bump : |hessianDiag bump_g x u1| ≤ C_g 2 * M := by
        unfold hessianDiag
        have hnorm_u1 : ‖u1‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hu1_sph
        have h2 := hbump_jet 2 x
        have hfd2 : ‖fderiv ℝ (fderiv ℝ bump_g) x‖ = ‖iteratedFDeriv ℝ 2 bump_g x‖ := by
          rw [show (2 : ℕ) = 1 + 1 from rfl, ← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one]
        calc |((fderiv ℝ (fderiv ℝ bump_g) x) u1) u1|
            ≤ ‖(fderiv ℝ (fderiv ℝ bump_g) x) u1‖ * ‖u1‖ := ((fderiv ℝ (fderiv ℝ bump_g) x) u1).le_opNorm u1
          _ ≤ (‖fderiv ℝ (fderiv ℝ bump_g) x‖ * ‖u1‖) * ‖u1‖ :=
              mul_le_mul_of_nonneg_right ((fderiv ℝ (fderiv ℝ bump_g) x).le_opNorm u1) (norm_nonneg u1)
          _ = ‖iteratedFDeriv ℝ 2 bump_g x‖ := by rw [hnorm_u1, hfd2]; ring
          _ ≤ C_g 2 * M := h2
      have hCM2 : C_g 2 * M ≤ c_hess / 2 := by
        have h1 : M ≤ c_hess / (2 * (C_g 2 + 1)) := hMle.trans ((min_le_right _ _).trans (min_le_right _ _))
        have hpos : 0 < 2 * (C_g 2 + 1) := by have := hCg_jet_nn 2; positivity
        have h2 := (le_div_iff₀ hpos).mp h1
        nlinarith [hCg_jet_nn 2]
      have hpos_u1 : 0 < hessianDiag g x u1 := by
        rw [hhess_g_split]; linarith [(abs_le.mp hhess_bump).1]
      unfold hessianDiag at hpos_u1 ⊢
      dsimp only [u1] at hpos_u1
      rw [map_smul, map_smul, smul_apply, smul_eq_mul, smul_eq_mul] at hpos_u1
      exact pos_of_mul_pos_right (pos_of_mul_pos_right hpos_u1 (by positivity)) (by positivity)
    · have hgt : δ_b < ‖x‖ := not_le.mp hx
      have hev : g =ᶠ[𝓝 x] bowl 1 :=
        (continuous_norm.continuousAt.eventually (lt_mem_nhds hgt)).mono fun y hy => by
          simp [g, bump_g, hχ_zero y hy.le]
      have h1 := bowl_pos one_pos x
      obtain ⟨h2, h3⟩ := bowl_strong one_pos x
      exact ⟨hev.eq_of_nhds.symm ▸ h1, h2.congr_of_eventuallyEq hev,
        fun u hu => by rw [hessian_congr hev]; exact h3 u hu⟩
  -- 7. Prove `singleCap v g` jet rate `≤ C_jet k * M` on `Metric.sphere 0 1`
  have hcap_jet : ∀ k, ∀ x ∈ Metric.sphere (0 : E m) 1,
      dist (iteratedFDeriv ℝ k (singleCap v g) x)
        (iteratedFDeriv ℝ k (fun y : E m => ‖y‖) x) ≤ C_jet k * M := by
    intro k x hx
    have hx_ne : x ≠ 0 := by intro h0; simp [h0] at hx
    by_cases hcone : ‖base v x‖ ≤ δ_b * |height v x|
    · -- Inside the cap: `|height v x| ≥ c_h > 0`, so `x ∈ K_cap ⊆ U_cap`
      have hx_norm : ‖x‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hx
      have hpyth := pythagoras hv_norm x 0
      rw [zero_smul, sub_zero, sub_zero, hx_norm, one_pow] at hpyth
      have hh_ge : c_h ≤ |height v x| := by
        have hsq_ge : 1 ≤ (1 + δ_b ^ 2) * |height v x| ^ 2 := by
          have h1 : ‖base v x‖ ^ 2 ≤ (δ_b * |height v x|) ^ 2 := by
            nlinarith [norm_nonneg (base v x), abs_nonneg (height v x)]
          rw [mul_pow, sq_abs] at h1
          rw [sq_abs]
          nlinarith [hpyth]
        dsimp only [c_h]
        rw [div_le_iff₀ (Real.sqrt_pos.mpr (by positivity))]
        have h2 : (1 : ℝ) ^ 2 ≤ (|height v x| * Real.sqrt (1 + δ_b ^ 2)) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by positivity)]; linarith
        nlinarith [mul_nonneg (abs_nonneg (height v x)) (Real.sqrt_nonneg (1 + δ_b ^ 2))]
      have hx_Kcap : x ∈ K_cap := ⟨hx, hh_ge⟩
      have hx_Ucap : x ∈ U_cap := hKcap_sub hx_Kcap
      have hdiff_eq : (fun y : E m => singleCap v g y - ‖y‖) =
          fun y => |height v y| * bump_g (side v y) := by
        funext y; simp [singleCap, g]
      have hnorm_cd : ContDiffAt ℝ ∞ (fun y : E m => ‖y‖) x := contDiffAt_id.norm ℝ hx_ne
      have hprod_cd : ContDiffAt ℝ ∞ (fun y : E m => |height v y| * bump_g (side v y)) x :=
        (habs_cd_cap.contDiffAt (hUcap_open.mem_nhds hx_Ucap)).mul
          (hbump_cd.contDiffAt.comp x (hside_cd_cap.contDiffAt (hUcap_open.mem_nhds hx_Ucap)))
      have hcap_cd : ContDiffAt ℝ ∞ (singleCap v g) x := by
        have heq : singleCap v g = fun y => ‖y‖ + |height v y| * bump_g (side v y) := by
          funext y; simp [singleCap, g]
        rw [heq]; exact hnorm_cd.add hprod_cd
      have hdist_eq : dist (iteratedFDeriv ℝ k (singleCap v g) x)
          (iteratedFDeriv ℝ k (fun y : E m => ‖y‖) x) =
          ‖iteratedFDeriv ℝ k (fun y : E m => |height v y| * bump_g (side v y)) x‖ := by
        rw [dist_eq_norm, ← hdiff_eq]
        have hsub : iteratedFDeriv ℝ k (fun y : E m => singleCap v g y - ‖y‖) x =
            iteratedFDeriv ℝ k (singleCap v g) x - iteratedFDeriv ℝ k (fun y : E m => ‖y‖) x :=
          iteratedFDeriv_sub_apply (hcap_cd.of_le (by simp)) (hnorm_cd.of_le (by simp))
        rw [hsub]
      rw [hdist_eq]
      have hcomp_cd_on : ContDiffOn ℝ ∞ (bump_g ∘ side v) U_cap := hbump_cd.contDiffOn.comp hside_cd_cap (mapsTo_univ _ _)
      have hmul := norm_iteratedFDerivWithin_mul_le (𝕜 := ℝ) (n := k) (N := ∞)
        habs_cd_cap hcomp_cd_on hUcap_open.uniqueDiffOn hx_Ucap (by simp)
      rw [iteratedFDerivWithin_of_isOpen k hUcap_open hx_Ucap] at hmul
      refine hmul.trans ?_
      dsimp only [C_jet]
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun i hi => ?_
      rw [iteratedFDerivWithin_of_isOpen i hUcap_open hx_Ucap,
          iteratedFDerivWithin_of_isOpen (k - i) hUcap_open hx_Ucap]
      have h1 := hBabs i x hx_Kcap
      have h2 : ‖iteratedFDeriv ℝ (k - i) (bump_g ∘ side v) x‖ ≤
          ((k - i).factorial : ℝ) * (C_g_max (k - i) * M) * D_side (k - i) ^ (k - i) := by
        rw [← iteratedFDerivWithin_of_isOpen (k - i) hUcap_open hx_Ucap]
        refine norm_iteratedFDerivWithin_comp_le hbump_cd.contDiffOn hside_cd_cap (by simp)
          uniqueDiffOn_univ hUcap_open.uniqueDiffOn (mapsTo_univ _ _) hx_Ucap ?_ ?_
        · intro j hj
          rw [iteratedFDerivWithin_univ]
          have hterm : C_g j ≤ C_g_max (k - i) :=
            Finset.single_le_sum (fun r _ => hCg_jet_nn r) (Finset.mem_range.mpr (by omega))
          exact (hbump_jet j (side v x)).trans (mul_le_mul_of_nonneg_right hterm hM0)
        · intro j hj1 hj2
          rw [iteratedFDerivWithin_of_isOpen j hUcap_open hx_Ucap]
          have hterm : B_side j ≤ D_side (k - i) := by
            have hs : B_side j ≤ ∑ r ∈ Finset.range (k - i + 1), B_side r :=
              Finset.single_le_sum (fun r _ => by linarith [hBside_ge1 r]) (Finset.mem_range.mpr (by omega))
            dsimp only [D_side]; linarith
          have hpow : D_side (k - i) ≤ D_side (k - i) ^ j :=
            le_self_pow₀ (hDside_ge1 (k - i)) (by omega)
          exact (hBside j x hx_Kcap).trans (hterm.trans hpow)
      have hch_nn : (0 : ℝ) ≤ (k.choose i : ℝ) := Nat.cast_nonneg _
      have hB_nn := hBabs_nn i
      calc (k.choose i : ℝ) * ‖iteratedFDeriv ℝ i (fun y : E m => |height v y|) x‖ *
              ‖iteratedFDeriv ℝ (k - i) (bump_g ∘ side v) x‖
          ≤ (k.choose i : ℝ) * B_abs i *
              (((k - i).factorial : ℝ) * (C_g_max (k - i) * M) * D_side (k - i) ^ (k - i)) := by
            gcongr
        _ = (k.choose i : ℝ) * B_abs i *
              (((k - i).factorial : ℝ) * C_g_max (k - i) * D_side (k - i) ^ (k - i)) * M := by ring
    · -- Outside the cap: `singleCap v g =ᶠ[𝓝 x] ‖·‖`
      have hlt : δ_b * |height v x| < ‖base v x‖ := not_le.mp hcone
      have hev : singleCap v g =ᶠ[𝓝 x] fun y : E m => ‖y‖ :=
        ((continuous_const.mul (height v).continuous.abs).continuousAt.eventually_lt
          (base v).continuous.norm.continuousAt hlt).mono fun y hy =>
          cap_vanish g (fun z hz => by simp [g, bump_g, hχ_zero z hz]) hy
      rw [(Filter.EventuallyEq.iteratedFDeriv (𝕜 := ℝ) hev k).eq_of_nhds, dist_self]
      exact mul_nonneg (hCjet_nn k) hM0
  -- 8. Prove `normal v q 0 = v`, `Immersed q (normal v q)`, and exact momentum recovery!
  -- First, exact polar normal `n_R(u) = v + ∑ y_R(u) j • W j` near `u = 0`!
  have hH_cd_ev : ∀ᶠ u in 𝓝 (0 : U m), ContDiffAt ℝ ∞ H u := by
    filter_upwards [ball_mem_nhds (0 : U m) hδ₀] with u hu
    have hcd : ContDiffAt ℝ ∞ (fun x : U m => (H_C (ofRealCLM m x)).re) u :=
      Complex.reCLM.contDiff.contDiffAt.comp u
        (((hHC_cd.contDiffAt (isOpen_ball.mem_nhds (mem_ball_ofReal.mpr hu))).restrict_scalars ℝ).comp u
          (ofRealCLM m).contDiff.contDiffAt)
    have heq : H =ᶠ[𝓝 u] fun x => (H_C (ofRealCLM m x)).re :=
      Filter.Eventually.mono (isOpen_ball.mem_nhds hu) fun x hx => by dsimp only; rw [hHC_real x hx, Complex.ofReal_re]
    exact hcd.congr_of_eventuallyEq heq
  have hq_cd_ev : ∀ᶠ u in 𝓝 (0 : U m), ContDiffAt ℝ ∞ q u := by
    filter_upwards [radial_near (m := m), hH_cd_ev] with u hr hH
    have hsph : ContDiffAt ℝ ∞ (sphChart v W) u := by
      unfold sphChart
      exact (hr.1.smul contDiffAt_const).add
        (ContDiffAt.sum fun j _ => ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) j).contDiff.contDiffAt).smul contDiffAt_const)
    exact hsph.add (hH.smul contDiffAt_const)
  have hq_fderiv_0 : fderiv ℝ q 0 = fderiv ℝ (sphChart v W) 0 := by
    have hsph_cd : ContDiffAt ℝ ∞ (sphChart v W) 0 := by
      have hr := (radial_near (m := m)).self_of_nhds.1
      unfold sphChart
      exact (hr.smul contDiffAt_const).add
        (ContDiffAt.sum fun j _ => ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) j).contDiff.contDiffAt).smul contDiffAt_const)
    have h1 := (hsph_cd.differentiableAt (by simp)).hasFDerivAt
    have h2 : HasFDerivAt (fun u : U m => H u • w) (0 : U m →L[ℝ] E m) 0 := by
      have hH0 : HasFDerivAt H (0 : U m →L[ℝ] ℝ) 0 := by
        rw [← hHcrit.deriv]; exact (hH_cd_ev.self_of_nhds.differentiableAt (by simp)).hasFDerivAt
      simpa using hH0.smul_const w
    have hsum := h1.add h2
    rw [add_zero] at hsum
    exact hsum.fderiv
  have hq_full : ∀ y : E m, height v y = 0 → (∀ a, inner ℝ (fderiv ℝ q 0 a) y = 0) → y = 0 := by
    intro y hy ha
    have hdec := orthoFrame_projW_side_eq hortho hy
    rw [hdec]
    apply Finset.sum_eq_zero
    intro j _
    have hfd_sph : fderiv ℝ (sphChart v W) 0 (Pi.single j 1) = W j := by
      rw [sphChart_deriv, fderiv_radial_zero, zero_apply, zero_smul, zero_add, sphLin_apply]
      rw [Finset.sum_eq_single j]
      · simp
      · intro k _ hkj; simp [Pi.single_eq_of_ne hkj]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    have haj := ha (Pi.single j 1)
    rw [hq_fderiv_0, hfd_sph] at haj
    change projW W y j = 0 at haj
    rw [haj, zero_smul]
  have hpol_inv_0 : (polar v q 0).IsInvertible := by
    apply Caps.invertible
    · rw [finrank_euclideanSpace_fin, Module.finrank_prod, Caps.dual_dim, Module.finrank_self]
      simp [U, K]
    intro y hy
    apply hq_full y (congrArg Prod.snd hy)
    intro a
    have hd := (hq_cd_ev.self_of_nhds.differentiableAt (by simp))
    rw [← innerSL_apply_apply, ← form_deriv hd]
    exact DFunLike.congr_fun (show (fderiv ℝ (form q) 0).flip y = 0 from congrArg Prod.fst hy) a
  have hpol_ev : ∀ᶠ u in 𝓝 (0 : U m),
      ContDiffAt ℝ ∞ q u ∧ (polar v q u).IsInvertible ∧ ContDiffAt ℝ ∞ (normal v q) u := by
    have hpol_sm : ∀ᶠ u in 𝓝 (0 : U m), ContDiffAt ℝ ∞ (polar v q) u := by
      filter_upwards [hq_cd_ev] with u hu
      have hform : ContDiffAt ℝ ∞ (form q) u := (innerSL ℝ (E := E m)).contDiff.contDiffAt.comp u hu
      have hfd : ContDiffAt ℝ ∞ (fderiv ℝ (form q)) u := hform.fderiv_right (m := ∞) (by simp)
      rw [← contDiffWithinAt_univ, contDiffWithinAt_clm_apply]
      intro x; rw [contDiffWithinAt_univ]
      have he : ContDiffAt ℝ ∞ (fun y : U m => (fderiv ℝ (form q) y).flip x) u := by
        rw [← contDiffWithinAt_univ, contDiffWithinAt_clm_apply]
        intro a; rw [contDiffWithinAt_univ]
        exact (hfd.clm_apply contDiffAt_const).clm_apply contDiffAt_const
      exact he.prodMk contDiffAt_const
    filter_upwards [hq_cd_ev, hpol_sm, hpol_sm.self_of_nhds.continuousAt.eventually hpol_inv_0.eventually_nhds]
      with u hu hps hi
    exact ⟨hu, hi, (hi.contDiffAt_map_inverse.comp u hps).clm_apply contDiffAt_const⟩
  have hnorm0 : normal v q 0 = v := by
    apply hpol_inv_0.injective
    rw [show polar v q 0 (normal v q 0) = (0, 1) from (hpol_inv_0.inverse_apply_eq.mp rfl).symm]
    symm
    rw [polar_eq]
    refine ⟨fun a => ?_, by rw [height, innerSL_apply_apply, hortho.hunit]⟩
    have hd := hq_cd_ev.self_of_nhds.differentiableAt (by simp)
    rw [form_deriv hd, innerSL_apply_apply, hq_fderiv_0]
    have hval : fderiv ℝ (sphChart v W) 0 a = ∑ k : Fin m, a k • W k := by
      rw [sphChart_deriv, fderiv_radial_zero, zero_apply, zero_smul, zero_add, sphLin_apply]
    rw [hval, sum_inner]
    apply Finset.sum_eq_zero; intro k _
    rw [real_inner_smul_left, real_inner_comm v (W k), hortho.horth k, mul_zero]
  have himm : Immersed q (normal v q) := by
    refine ⟨hq_cd_ev.mono fun u hu => (innerSL ℝ (E := E m)).contDiff.contDiffAt.comp u hu,
      polar_rank hpol_inv_0, hpol_ev.mono fun u hu => ⟨hu.2.2, normal_unique hu.2.1⟩⟩
  -- Explicit inverse coordinate map `A_R(y) = reCLM (A_C (ofRealCLM y))` and momentum recovery!
  let B_R (y : U m) : U m := reCLM m (B_C (ofRealCLM m y))
  let A_R (y : U m) : U m := fun j => B_R y j / Real.sqrt (1 + ∑ k : Fin m, (B_R y k) ^ 2)
  have hAR_cd : ContDiffOn ℝ ∞ A_R (ball 0 (R_p / 8)) := by
    intro y hy
    have h1 : ContDiffAt ℝ ∞ (fun z : U m => reCLM m (A_C (ofRealCLM m z))) y :=
      (reCLM m).contDiff.contDiffAt.comp y
        (((hAC_cd.contDiffAt (isOpen_ball.mem_nhds (mem_ball_ofReal.mpr hy))).restrict_scalars ℝ).comp y
          (ofRealCLM m).contDiff.contDiffAt)
    have heq : A_R =ᶠ[𝓝 y] fun z => reCLM m (A_C (ofRealCLM m z)) := by
      filter_upwards [isOpen_ball.mem_nhds hy] with z hz
      ext j
      have hBCz : B_C (ofRealCLM m z) = ofRealCLM m (B_R z) := hBC_real z hz
      dsimp only [A_R, A_C]
      rw [hBCz]
      simp only [uOfPC, bowlC_ofReal, reCLM_apply, ofRealCLM_apply, ← Complex.ofReal_div, Complex.ofReal_re]
    exact (h1.congr_of_eventuallyEq heq).contDiffWithinAt
  have hprof_real : ∀ y ∈ ball (0 : U m) (R_p / 8),
      A_C (ofRealCLM m y) = ofRealCLM m (A_R y) ∧
      A_R y ∈ ball (0 : U m) (r_u / 2) ∧
      (prof_C (ofRealCLM m y)).re = inner ℝ (q (A_R y)) (v + ∑ j : Fin m, y j • W j) := by
    intro y hy
    have hyC : ofRealCLM m y ∈ ball (0 : UC m) (R_p / 8) := mem_ball_ofReal.mpr hy
    have hBC_eq : B_C (ofRealCLM m y) = ofRealCLM m (B_R y) := hBC_real y hy
    have hAC_eq : A_C (ofRealCLM m y) = ofRealCLM m (A_R y) := by
      dsimp only [A_C]; rw [hBC_eq]; ext j; simp [uOfPC, bowlC_ofReal, A_R]
    have huy_ball : A_R y ∈ ball (0 : U m) (r_u / 2) := by
      have h1 := hAC_maps _ hyC
      rwa [hAC_eq, mem_ball_ofReal] at h1
    have hinner : inner ℝ (q (A_R y)) (v + ∑ j : Fin m, y j • W j) =
        radial (A_R y) + (∑ j : Fin m, A_R y j * y j) + H (A_R y) * (α + ∑ j : Fin m, β j * y j) := by
      dsimp only [q, sphChart]
      have horth_sv : inner ℝ (radial (A_R y) • v + ∑ k : Fin m, A_R y k • W k) (v + ∑ j : Fin m, y j • W j) =
          radial (A_R y) + ∑ j : Fin m, A_R y j * y j := by
        rw [inner_add_left, inner_add_right, inner_add_right, real_inner_smul_left, hortho.hunit, mul_one,
            real_inner_smul_left, inner_sum, sum_inner, sum_inner]
        have hz1 : ∑ j : Fin m, inner ℝ v (y j • W j) = 0 := Finset.sum_eq_zero fun j _ => by
          rw [real_inner_smul_right, hortho.horth j, mul_zero]
        have hz2 : ∑ k : Fin m, inner ℝ (A_R y k • W k) v = 0 := Finset.sum_eq_zero fun k _ => by
          rw [real_inner_smul_left, real_inner_comm, hortho.horth k, mul_zero]
        have hcross : ∑ k : Fin m, inner ℝ (A_R y k • W k) (∑ j : Fin m, y j • W j) = ∑ j : Fin m, A_R y j * y j := by
          apply Finset.sum_congr rfl; intro k _
          rw [inner_sum, Finset.sum_eq_single k]
          · rw [real_inner_smul_left, real_inner_smul_right, hortho.hW k k]; simp
          · intro j _ hjk
            rw [real_inner_smul_left, real_inner_smul_right, hortho.hW k j, ite_eq_right (Ne.symm hjk)]; ring
          · intro hk; exact absurd (Finset.mem_univ k) hk
        rw [hz1, hz2, hcross]; ring
      have hinner_w : inner ℝ w (v + ∑ j : Fin m, y j • W j) = α + ∑ j : Fin m, β j * y j := by
        rw [inner_add_right, real_inner_comm v w, inner_sum]
        congr 1
        apply Finset.sum_congr rfl; intro j _
        rw [real_inner_smul_right, real_inner_comm (W j) w]; ring
      rw [inner_add_left, horth_sv, real_inner_smul_left, hinner_w]
    refine ⟨hAC_eq, huy_ball, ?_⟩
    rw [hinner]
    dsimp only [prof_C, numC]
    rw [hAC_eq, radialC_ofReal hr_u_le_std (ball_subset_ball (half_lt_self hr_u_pos).le huy_ball),
        hHC_real (A_R y) (ball_subset_ball (lt_trans (half_lt_self hr_u_pos) hr_u_lt_δ₀).le huy_ball)]
    have hcast : ((radial (A_R y) : ℂ) + (∑ j : Fin m, (A_R y j : ℂ) * (y j : ℂ)) +
        (H (A_R y) : ℂ) * ((α : ℂ) + ∑ j : Fin m, (β j : ℂ) * (y j : ℂ))) =
        ((radial (A_R y) + (∑ j : Fin m, A_R y j * y j) + H (A_R y) * (α + ∑ j : Fin m, β j * y j) : ℝ) : ℂ) := by
      push_cast; rfl
    simp only [ofRealCLM_apply]
    rw [hcast, Complex.ofReal_re]
  -- Contraction of `e_C` on `ball 0 (R_p / 2)` so `p + e_C p` is injective on `ball 0 (R_p / 2)`!
  have heC_lip : ∀ z₁ ∈ ball (0 : UC m) (R_p / 2), ∀ z₂ ∈ ball (0 : UC m) (R_p / 2),
      ‖e_C z₁ - e_C z₂‖ ≤ (1 / 2 : ℝ) * ‖z₁ - z₂‖ := by
    have hfd_bd : ∀ z ∈ ball (0 : UC m) (R_p / 2), ‖fderiv ℂ e_C z‖ ≤ 1 / 2 := by
      intro z hz
      have hsub : ball z (R_p / 2) ⊆ ball 0 R_p := by
        intro y hy
        rw [mem_ball, dist_zero_right] at hz ⊢; rw [mem_ball, dist_eq_norm] at hy
        calc ‖y‖ = ‖(y - z) + z‖ := by abel_nf
          _ ≤ ‖y - z‖ + ‖z‖ := norm_add_le _ _
          _ < R_p / 2 + R_p / 2 := add_lt_add hy hz
          _ = R_p := by ring
      have hd : DifferentiableOn ℂ e_C (ball z (R_p / 2)) := (heC_cd.differentiableOn (by simp)).mono hsub
      have hmaps : MapsTo e_C (ball z (R_p / 2)) (closedBall (e_C z) (2 * (C_e * M))) := by
        intro y hy; rw [mem_closedBall, dist_eq_norm]
        linarith [norm_sub_le (e_C y) (e_C z), heC_bd y (hsub hy), heC_bd z (hsub (mem_ball_self (half_pos hRp_pos)))]
      have hsch := Complex.norm_fderiv_le_div_of_mapsTo_ball hd hmaps (half_pos hRp_pos)
      have hle : 2 * (C_e * M) / (R_p / 2) ≤ 1 / 2 := by rw [div_le_iff₀ (half_pos hRp_pos)]; linarith
      exact hsch.trans hle
    intro z₁ hz₁ z₂ hz₂
    have hconv : Convex ℝ (ball (0 : UC m) (R_p / 2)) := convex_ball 0 (R_p / 2)
    have hdiff : ∀ z ∈ ball (0 : UC m) (R_p / 2), DifferentiableAt ℝ e_C z := fun z hz =>
      ((heC_cd.differentiableOn (by simp)).differentiableAt
        (isOpen_ball.mem_nhds (ball_subset_ball (by linarith) hz))).restrictScalars ℝ
    have hfdR : ∀ z ∈ ball (0 : UC m) (R_p / 2), ‖fderiv ℝ e_C z‖ ≤ 1 / 2 := by
      intro z hz
      have hda : DifferentiableAt ℂ e_C z :=
        (heC_cd.differentiableOn (by simp)).differentiableAt (isOpen_ball.mem_nhds (ball_subset_ball (by linarith) hz))
      rw [(hda.hasFDerivAt.restrictScalars ℝ).fderiv, ContinuousLinearMap.norm_restrictScalars]
      exact hfd_bd z hz
    exact hconv.norm_image_sub_le_of_norm_fderiv_le hdiff hfdR hz₂ hz₁
  -- Left-inverse: `A_R (projW W (side v (normal v q u))) = u` near `u = 0`!
  have hAR_left : ∀ᶠ u in 𝓝 (0 : U m), A_R (projW W (side v (normal v q u))) = u := by
    have hnorm_t : Tendsto (normal v q) (𝓝 0) (𝓝 v) := by
      simpa only [hnorm0] using hpol_ev.self_of_nhds.2.2.continuousAt.tendsto
    have hside_t : Tendsto (fun u : U m => side v (normal v q u)) (𝓝 0) (𝓝 0) := by
      have hs : ContinuousAt (side v) v := (coord_smooth _ ((unit_height hv_norm).trans_ne one_ne_zero)).continuousAt
      have hc := hs.tendsto.comp hnorm_t
      rwa [side_center hv_norm] at hc
    have hy_small : ∀ᶠ u in 𝓝 (0 : U m), projW W (side v (normal v q u)) ∈ ball (0 : U m) (R_p / 8) := by
      have ht : Tendsto (fun u : U m => projW W (side v (normal v q u))) (𝓝 0) (𝓝 0) := by
        have h1 : Tendsto ((projW W) ∘ fun u : U m => side v (normal v q u)) (𝓝 0) (𝓝 (projW W 0)) :=
          (projW W).continuous.continuousAt.tendsto.comp hside_t
        rw [map_zero] at h1; exact h1
      exact ht.eventually (ball_mem_nhds 0 (by positivity))
    have hp_small : ∀ᶠ u in 𝓝 (0 : U m), (fun j => u j / radial u) ∈ ball (0 : U m) (R_p / 4) := by
      have hp_cont : ContinuousAt (fun u : U m => (fun j => u j / radial u)) 0 := by
        rw [continuousAt_pi]; intro j
        exact ((continuous_apply j).continuousAt).div
          ((radial_near (m := m)).self_of_nhds.1.continuousAt) (by rw [radial_zero]; exact one_ne_zero)
      have ht : Tendsto (fun u : U m => (fun j => u j / radial u)) (𝓝 0) (𝓝 0) := by
        have h0 : (fun j : Fin m => ((0 : U m) j) / radial (0 : U m)) = 0 := by ext j; simp
        have h1 := hp_cont.tendsto
        rw [h0] at h1; exact h1
      exact ht.eventually (ball_mem_nhds 0 (by positivity))
    filter_upwards [hpol_ev, radial_near (m := m), hH_cd_ev, ball_mem_nhds (0 : U m) (half_pos hr_u_pos),
      hy_small, hp_small] with u hpol hrad hHcd hu_ball hy_ball hp_ball
    let y : U m := projW W (side v (normal v q u))
    let p : U m := fun j => u j / radial u
    have hnu_eq : normal v q u = v + ∑ j : Fin m, y j • W j := by
      have h1 : height v (normal v q u) = 1 := (normal_eq hpol.2.1).2
      have hsp : height v (normal v q u) • v + base v (normal v q u) = normal v q u := (add_comm _ _).trans (Shear.split v (normal v q u))
      rw [h1, one_smul] at hsp
      have hside_eq : side v (normal v q u) = base v (normal v q u) := by
        unfold side coord; rw [h1, inv_one, one_smul]
      have hdec := orthoFrame_projW_side_eq hortho (orthoFrame_side_inner_v hortho (normal v q u))
      rw [← hsp, ← hside_eq]; congr 1
    -- Differentiate `radial` at `u` along `Pi.single i 1`: `fderiv ℝ radial u (Pi.single i 1) = -u i / radial u`
    have hrad_deriv (i : Fin m) : fderiv ℝ (radial (m := m)) u (Pi.single i 1) = -(u i / radial u) := by
      have hsq_ev : (fun x : U m => (radial x) ^ 2) =ᶠ[𝓝 u] fun x => 1 - ∑ k : Fin m, (x k) ^ 2 := by
        have hopen : IsOpen (ball (0 : U m) r_u) := isOpen_ball
        have hu_in : u ∈ ball (0 : U m) r_u := ball_subset_ball (half_lt_self hr_u_pos).le hu_ball
        filter_upwards [hopen.mem_nhds hu_in] with x hx
        have hrc := radialC_ofReal hr_u_le_std hx
        have hsqC := sqrtC_sq (hradC.2 _ (mem_ball_ofReal.mpr hx)).1
        change (radialC (ofRealCLM m x)) ^ 2 = 1 - ∑ k : Fin m, (ofRealCLM m x k) ^ 2 at hsqC
        rw [hrc] at hsqC
        have hre := congrArg Complex.re hsqC
        have h1 : ((radial x : ℂ) ^ 2).re = (radial x) ^ 2 := by norm_cast
        have h2 : (1 - ∑ k : Fin m, (ofRealCLM m x k) ^ 2).re = 1 - ∑ k : Fin m, (x k) ^ 2 := by
          have hc : (1 - ∑ k : Fin m, (ofRealCLM m x k) ^ 2 : ℂ) = ((1 - ∑ k : Fin m, (x k) ^ 2 : ℝ) : ℂ) := by
            push_cast; rfl
          rw [hc, Complex.ofReal_re]
        rw [h1, h2] at hre; exact hre
      have hL : HasFDerivAt (fun x : U m => (radial x) ^ 2) ((2 * radial u) • fderiv ℝ radial u) u := by
        have h1 := ((hasDerivAt_pow 2 (radial u)).hasFDerivAt).comp u (hrad.1.differentiableAt (by simp)).hasFDerivAt
        have hlin : (ContinuousLinearMap.toSpanSingleton ℝ ((2 : ℕ) * radial u ^ (2 - 1))).comp (fderiv ℝ radial u) =
            (2 * radial u) • fderiv ℝ radial u := by
          ext v; simp [mul_comm]
        rw [hlin] at h1; exact h1
      have hR : HasFDerivAt (fun x : U m => 1 - ∑ k : Fin m, (x k) ^ 2)
          (-(∑ k : Fin m, (2 * u k) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) k)) u := by
        have hsum : HasFDerivAt (fun x : U m => ∑ k : Fin m, (x k) ^ 2)
            (∑ k : Fin m, (2 * u k) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) k) u := by
          refine HasFDerivAt.fun_sum fun k _ => ?_
          have hp := ((hasDerivAt_pow 2 (u k)).hasFDerivAt).comp u
            ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) k).hasFDerivAt (x := u))
          have hlin : (ContinuousLinearMap.toSpanSingleton ℝ ((2 : ℕ) * u k ^ (2 - 1))).comp
              (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) k) =
              (2 * u k) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) k := by
            ext v; simp [mul_comm]
          rw [hlin] at hp; exact hp
        have hsub := (hasFDerivAt_const (1 : ℝ) u).sub hsum
        rw [zero_sub] at hsub; exact hsub
      have hfd_eq := (hL.congr_of_eventuallyEq hsq_ev.symm).unique hR
      have hi := DFunLike.congr_fun hfd_eq (Pi.single i (1 : ℝ))
      simp only [FunLike.coe_smul, Pi.smul_apply, neg_apply,
        FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.proj_apply, smul_eq_mul] at hi
      rw [Finset.sum_eq_single i] at hi
      · simp only [Pi.single_eq_same, mul_one] at hi
        have hrad_ne : radial u ≠ 0 := hrad.2.1.ne'
        have h2 : 2 * radial u * fderiv ℝ radial u (Pi.single i 1) = -(2 * u i) := by linarith
        field_simp [hrad_ne]; linarith
      · intro k _ hki; simp [Pi.single_eq_of_ne hki]
      · intro hi'; exact absurd (Finset.mem_univ i) hi'
    -- Polar equation for `i : Fin m`: `y i + (α + ∑ β_k y_k) * ∂_i H u = p i`
    have hpol_eq (i : Fin m) : y i + (α + ∑ k : Fin m, β k * y k) * fderiv ℝ H u (Pi.single i 1) = p i := by
      have h0 := (normal_eq hpol.2.1).1 (Pi.single i 1)
      have hqd := hpol.1.differentiableAt (by simp)
      rw [form_deriv hqd, innerSL_apply_apply, hnu_eq] at h0
      have hq_fd : fderiv ℝ q u (Pi.single i 1) =
          (-(u i / radial u)) • v + W i + (fderiv ℝ H u (Pi.single i 1)) • w := by
        have h1 := ((hrad.1.differentiableAt (by simp)).hasFDerivAt).smul_const v
        have h2 : HasFDerivAt (fun x : U m => ∑ k : Fin m, x k • W k)
            (∑ k : Fin m, (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) k).smulRight (W k)) u :=
          HasFDerivAt.fun_sum fun k _ => ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) k).hasFDerivAt).smul_const (W k)
        have h3 := ((hHcd.differentiableAt (by simp)).hasFDerivAt).smul_const w
        have htot := (h1.add h2).add h3
        have hval := DFunLike.congr_fun htot.fderiv (Pi.single i (1 : ℝ))
        simp only [add_apply, ContinuousLinearMap.smulRight_apply,
          sum_apply, ContinuousLinearMap.proj_apply] at hval
        rw [Finset.sum_eq_single i] at hval
        · simp only [Pi.single_eq_same, one_smul, hrad_deriv i] at hval
          exact hval
        · intro k _ hki; simp [Pi.single_eq_of_ne hki]
        · intro hi'; exact absurd (Finset.mem_univ i) hi'
      rw [hq_fd] at h0
      have hinner_v : inner ℝ v (v + ∑ k : Fin m, y k • W k) = 1 := by
        rw [inner_add_right, hortho.hunit, inner_sum]
        have hz : ∑ k : Fin m, inner ℝ v (y k • W k) = 0 := Finset.sum_eq_zero fun k _ => by
          rw [real_inner_smul_right, hortho.horth k, mul_zero]
        rw [hz, add_zero]
      have hinner_W : inner ℝ (W i) (v + ∑ k : Fin m, y k • W k) = y i := by
        rw [inner_add_right, real_inner_comm v (W i), hortho.horth i, zero_add, inner_sum,
            Finset.sum_eq_single i]
        · rw [real_inner_smul_right, hortho.hW i i]; simp
        · intro k _ hki; rw [real_inner_smul_right, hortho.hW i k, ite_eq_right (Ne.symm hki), mul_zero]
        · intro hi'; exact absurd (Finset.mem_univ i) hi'
      have hinner_w : inner ℝ w (v + ∑ k : Fin m, y k • W k) = α + ∑ k : Fin m, β k * y k := by
        rw [inner_add_right, real_inner_comm v w, inner_sum]
        congr 1; apply Finset.sum_congr rfl; intro k _
        rw [real_inner_smul_right, real_inner_comm (W k) w]; ring
      rw [inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
          hinner_v, hinner_W, hinner_w] at h0
      dsimp only [p]; linarith
    -- Deduce `ofRealCLM m p + e_C (ofRealCLM m p) = ofRealCLM m y`!
    have hu_of_p : uOfPC (ofRealCLM m p) = ofRealCLM m u := by
      have hrad_pos : 0 < radial u := hrad.2.1
      have hsum_u : ∑ k : Fin m, (u k) ^ 2 = 1 - (radial u) ^ 2 := by
        have h := hrad.2.2; unfold norm2 at h; linarith
      have h1p : 1 + ∑ k : Fin m, (p k) ^ 2 = (radial u)⁻¹ ^ 2 := by
        dsimp only [p]; simp_rw [div_pow, ← Finset.sum_div, hsum_u]
        rw [inv_pow]; field_simp [hrad_pos.ne']; ring
      have hbowl_p : Real.sqrt (1 + ∑ k : Fin m, (p k) ^ 2) = (radial u)⁻¹ := by
        rw [h1p, Real.sqrt_sq (inv_nonneg.mpr hrad_pos.le)]
      ext j; dsimp only [uOfPC, p]
      rw [bowlC_ofReal, hbowl_p, ofRealCLM_apply, ofRealCLM_apply]
      have hne : (radial u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hrad_pos.ne'
      push_cast; field_simp [hne]
    have hp_fix : ofRealCLM m p + e_C (ofRealCLM m p) = ofRealCLM m y := by
      have hden_ne : 1 + ∑ k : Fin m, β k * fderiv ℝ H u (Pi.single k 1) ≠ 0 := by
        have h1 := hden_ge (ofRealCLM m p) (mem_ball_ofReal.mpr (ball_subset_ball (by linarith [hRp_pos]) hp_ball))
        have hden_r : denC (ofRealCLM m p) = ((1 + ∑ k : Fin m, β k * fderiv ℝ H u (Pi.single k 1) : ℝ) : ℂ) := by
          dsimp only [denC]; rw [hu_of_p]
          simp_rw [hdH_C_real _ u hu_ball]; push_cast; rfl
        intro h0; rw [hden_r, h0, Complex.ofReal_zero, norm_zero] at h1; linarith
      -- Sum `β k * hpol_eq k` to express `α + ∑ β k * y k` in terms of `p`!
      have hsum_β : (α + ∑ k : Fin m, β k * y k) * (1 + ∑ k : Fin m, β k * fderiv ℝ H u (Pi.single k 1)) =
          α + ∑ k : Fin m, β k * p k := by
        have hlin : ∑ k : Fin m, β k * p k =
            (∑ k : Fin m, β k * y k) + (α + ∑ k : Fin m, β k * y k) * ∑ k : Fin m, β k * fderiv ℝ H u (Pi.single k 1) := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl; intro k _
          have hk := hpol_eq k; rw [← hk]; ring
        linarith
      have hS_eq : α + ∑ k : Fin m, β k * y k =
          (α + ∑ k : Fin m, β k * p k) / (1 + ∑ k : Fin m, β k * fderiv ℝ H u (Pi.single k 1)) :=
        eq_div_of_mul_eq hden_ne hsum_β
      ext i
      simp only [Pi.add_apply, ofRealCLM_apply, e_C, numC, denC]
      rw [hu_of_p]
      simp_rw [hdH_C_real _ u hu_ball]
      have hcast : ((p i : ℂ) + -(((α : ℂ) + ∑ j : Fin m, (β j : ℂ) * (p j : ℂ)) /
          (1 + ∑ j : Fin m, (β j : ℂ) * (fderiv ℝ H u (Pi.single j 1) : ℂ))) *
          (fderiv ℝ H u (Pi.single i 1) : ℂ)) =
          ((p i - ((α + ∑ j : Fin m, β j * p j) /
            (1 + ∑ j : Fin m, β j * fderiv ℝ H u (Pi.single j 1))) *
            fderiv ℝ H u (Pi.single i 1) : ℝ) : ℂ) := by
        push_cast; ring
      rw [hcast, ← hS_eq]
      congr 1
      linarith [hpol_eq i]
    -- By contraction of `e_C`, `B_C (ofRealCLM m y) = ofRealCLM m p`, hence `A_R y = u`!
    have hB_eq_p : B_C (ofRealCLM m y) = ofRealCLM m p := by
      have hBy_in : B_C (ofRealCLM m y) ∈ ball (0 : UC m) (R_p / 2) :=
        ball_subset_ball (by linarith) (hBC_in _ (mem_ball_ofReal.mpr hy_ball))
      have hp_in : ofRealCLM m p ∈ ball (0 : UC m) (R_p / 2) :=
        mem_ball_ofReal.mpr (ball_subset_ball (by linarith) hp_ball)
      have hfix := hBC_fix _ (mem_ball_ofReal.mpr hy_ball)
      have hsub_eq : B_C (ofRealCLM m y) - ofRealCLM m p = -(e_C (B_C (ofRealCLM m y)) - e_C (ofRealCLM m p)) := by
        have : (B_C (ofRealCLM m y) - ofRealCLM m p) + (e_C (B_C (ofRealCLM m y)) - e_C (ofRealCLM m p)) = 0 := by
          calc (B_C (ofRealCLM m y) - ofRealCLM m p) + (e_C (B_C (ofRealCLM m y)) - e_C (ofRealCLM m p))
              = (B_C (ofRealCLM m y) + e_C (B_C (ofRealCLM m y))) - (ofRealCLM m p + e_C (ofRealCLM m p)) := by abel
            _ = ofRealCLM m y - ofRealCLM m y := by rw [hfix, hp_fix]
            _ = 0 := sub_self _
        exact eq_neg_of_add_eq_zero_left this
      have hlip := heC_lip _ hBy_in _ hp_in
      have hnorm : ‖B_C (ofRealCLM m y) - ofRealCLM m p‖ ≤ (1 / 2 : ℝ) * ‖B_C (ofRealCLM m y) - ofRealCLM m p‖ := by
        conv_lhs => rw [hsub_eq, norm_neg]
        exact hlip
      have h0 : ‖B_C (ofRealCLM m y) - ofRealCLM m p‖ = 0 := by linarith [norm_nonneg (B_C (ofRealCLM m y) - ofRealCLM m p)]
      exact sub_eq_zero.mp (norm_eq_zero.mp h0)
    have hAC_eq_u : A_C (ofRealCLM m y) = ofRealCLM m u := by
      dsimp only [A_C]; rw [hB_eq_p, hu_of_p]
    have hAR_eq_u : ofRealCLM m (A_R y) = ofRealCLM m u := by
      rw [← (hprof_real y hy_ball).1, hAC_eq_u]
    simpa [reCLM_ofRealCLM] using congrArg (reCLM m) hAR_eq_u
  -- Finally, prove `momentum F ∘ normal v q =ᶠ[𝓝 0] form q` for any `F =ᶠ[𝓝 v] lift v g`!
  have hmom : ∀ F : Gauge (m + 1), (F : E m → ℝ) =ᶠ[𝓝 v] lift v g →
      momentum F ∘ normal v q =ᶠ[𝓝 0] form q := by
    intro F hF
    let G : E m → U m := fun x => A_R (projW W (side v x))
    have hside_t0 : Tendsto (side v) (𝓝 v) (𝓝 0) := by
      have hs : ContinuousAt (side v) v := (coord_smooth _ ((unit_height hv_norm).trans_ne one_ne_zero)).continuousAt
      simpa only [side_center hv_norm] using hs.tendsto
    have hlift_eq : ∀ᶠ x in 𝓝 v, lift v g x = form q (G x) x := by
      have hht_pos : ∀ᶠ x in 𝓝 v, 0 < height v x :=
        (height v).continuous.continuousAt.eventually (lt_mem_nhds (by rw [unit_height hv_norm]; exact one_pos))
      have hcut_one : ∀ᶠ x in 𝓝 v, χ (side v x) = 1 := by
        have ht : Tendsto (fun x : E m => ‖side v x‖ ^ 2) (𝓝 v) (𝓝 0) := by
          have h1 : Tendsto ((fun z : E m => ‖z‖ ^ 2) ∘ side v) (𝓝 v) (𝓝 (‖(0 : E m)‖ ^ 2)) :=
            (continuous_norm.pow 2).continuousAt.tendsto.comp hside_t0
          rw [norm_zero, zero_pow two_ne_zero] at h1; exact h1
        exact ht.eventually (cutoff_one (δ_b ^ 2))
      have hproj_ball : ∀ᶠ x in 𝓝 v, projW W (side v x) ∈ ball (0 : U m) (R_p / 8) := by
        have ht : Tendsto (fun x : E m => projW W (side v x)) (𝓝 v) (𝓝 0) := by
          have h1 : Tendsto ((projW W) ∘ side v) (𝓝 v) (𝓝 (projW W 0)) :=
            (projW W).continuous.continuousAt.tendsto.comp hside_t0
          rw [map_zero] at h1; exact h1
        exact ht.eventually (ball_mem_nhds 0 (by positivity))
      filter_upwards [hht_pos, hcut_one, hproj_ball] with x hx_pos hx_cut hx_ball
      let y : U m := projW W (side v x)
      have hside_orth : height v (side v x) = 0 := orthoFrame_side_inner_v hortho x
      have hbowl_eq : bowl 1 (side v x) = Real.sqrt (1 + ∑ j : Fin m, (y j) ^ 2) := by
        unfold bowl
        rw [one_pow, orthoFrame_norm_sq_of_orth hortho hside_orth]
      have hg_val : g (side v x) = inner ℝ (q (G x)) (v + ∑ j : Fin m, y j • W j) := by
        dsimp only [g, bump_g]
        rw [hx_cut, one_mul, hbowl_eq]
        dsimp only [diff_R, diff_C]
        rw [Complex.sub_re, bowlC_ofReal, Complex.ofReal_re, (hprof_real y hx_ball).2.2]
        ring
      have hside_sum : ∑ j : Fin m, y j • W j = side v x :=
        (orthoFrame_projW_side_eq hortho hside_orth).symm
      have hv_side : height v x • (v + side v x) = x := by
        rw [smul_add]
        have hhs : height v x • side v x = base v x := by
          unfold side coord; rw [smul_smul, mul_inv_cancel₀ hx_pos.ne', one_smul]
        rw [hhs, add_comm, Shear.split v x]
      unfold lift form
      rw [hg_val, hside_sum, innerSL_apply_apply, ← inner_smul_right, hv_side]
    have hG_cd : ∀ᶠ x in 𝓝 v, ContDiffAt ℝ ∞ G x := by
      have hht_ne : ∀ᶠ x in 𝓝 v, height v x ≠ 0 :=
        (height v).continuous.continuousAt.eventually_ne ((unit_height hv_norm).trans_ne one_ne_zero)
      have hproj_ball : ∀ᶠ x in 𝓝 v, projW W (side v x) ∈ ball (0 : U m) (R_p / 8) := by
        have ht : Tendsto (fun x : E m => projW W (side v x)) (𝓝 v) (𝓝 0) := by
          have h1 : Tendsto ((projW W) ∘ side v) (𝓝 v) (𝓝 (projW W 0)) :=
            (projW W).continuous.continuousAt.tendsto.comp hside_t0
          rw [map_zero] at h1; exact h1
        exact ht.eventually (ball_mem_nhds 0 (by positivity))
      filter_upwards [hht_ne, hproj_ball] with x hne hball
      exact (hAR_cd.contDiffAt (isOpen_ball.mem_nhds hball)).comp x
        ((projW W).contDiff.contDiffAt.comp x (coord_smooth _ hne))
    have hnorm_t : Tendsto (normal v q) (𝓝 0) (𝓝 v) := by
      simpa only [hnorm0] using hpol_ev.self_of_nhds.2.2.continuousAt.tendsto
    filter_upwards [hpol_ev, hAR_left,
      hnorm_t.eventually (eventually_eventually_nhds.mpr hF),
      hnorm_t.eventually (eventually_eventually_nhds.mpr hlift_eq),
      hnorm_t.eventually hG_cd] with u hpol hleft hFu hlu hGu
    let n := normal v q u
    have hGn : G n = u := hleft
    have hF_form : (F : E m → ℝ) =ᶠ[𝓝 n] fun x => form q (G x) x := Filter.EventuallyEq.trans hFu hlu
    have hp : ContDiffAt ℝ ∞ (form q) (G n) := by
      rw [hGn]; exact (innerSL ℝ (E := E m)).contDiff.contDiffAt.comp u hpol.1
    have hh := ((hp.differentiableAt (by simp)).hasFDerivAt.comp n
      (hGu.differentiableAt (by simp)).hasFDerivAt).clm_apply (hasFDerivAt_id (𝕜 := ℝ) n)
    change fderiv ℝ (F : E m → ℝ) n = form q u
    ext a
    rw [(hh.congr_of_eventuallyEq hF_form).fderiv]
    simp only [add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.flip_apply, ContinuousLinearMap.id_apply, comp_apply, id_eq, hGn]
    rw [(normal_eq hpol.2.1).1 _, add_zero]
  exact ⟨g, hg_strong, hg_round, hnorm0, himm, hmom, hcap_jet⟩

end MainRepairCap

end MinkowskiBilliard.V4
