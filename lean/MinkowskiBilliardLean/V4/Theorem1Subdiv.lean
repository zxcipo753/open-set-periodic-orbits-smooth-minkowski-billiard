module

public import MinkowskiBilliardLean.V4.IntervalAssembly
public import MinkowskiBilliardLean.V4.Theorem1Rate
public import MinkowskiBilliardLean.V3.ConvexPatch

/-! Universal `+ 2r` planar subdivision on a fixed smooth norm `F`:
Given any interval-assembled convex periodic family having 3 consecutive Euclidean planar
vertices `(i₀, i₁, i₂)` whose chord `[Q i₁ 0, Q i₂ 0]` strictly supports the polygon,
inserts `2r` tiny planar flat bounces between `i₁` and `i₂` (conserving exact total length
and total displacement via a 3×3 trigonometric Cramer system, preserving frame closure via
`(-1)^{2r} = +1`, and preserving `IntervalData.dep` identically) to produce an open
convex periodic family of exact least period `Fintype.card I + 2 * r` on the EXACT same `F`. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function Real
open scoped ContDiff RealInnerProductSpace
namespace MinkowskiBilliard.V4.T1

open Circular Caps Assembly
open V3 hiding E refl

/-! ### Section 1: Planar Trig Identities and 3×3 Length+Displacement Solver -/

section PlanarTrig

variable {m : ℕ} [NeZero m]

lemma left2_sub_eq_dir2 (α β : ℝ) :
    left2 (m := m) α - left2 β = (2 * sin ((β - α) / 2)) • dir2 ((α + β) / 2) := by
  unfold left2 dir2
  have h0 : -sin α - -sin β = 2 * sin ((β - α) / 2) * cos ((α + β) / 2) := by
    have := sin_sub_sin β α
    rw [show (β + α) / 2 = (α + β) / 2 by ring] at this
    linarith
  have h1 : cos α - cos β = 2 * sin ((β - α) / 2) * sin ((α + β) / 2) := by
    have := cos_sub_cos α β
    rw [show (α - β) / 2 = -((β - α) / 2) by ring, sin_neg] at this
    linarith
  rw [smul_add, smul_smul, smul_smul, ← h0, ← h1]
  module

lemma left2_inner (α β : ℝ) : inner ℝ (left2 (m := m) α) (left2 β) = cos (α - β) := by
  unfold left2
  rw [inner_add_left, inner_add_right, inner_add_right,
    real_inner_smul_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left,
    inner_smul_right, inner_smul_right, inner_smul_right, inner_smul_right,
    e0_e0, e1_e1, e0_e1, e1_e0, cos_sub]
  ring

lemma dir2_ne_zero (α : ℝ) : dir2 (m := m) α ≠ 0 := by
  intro h
  have := dir2_norm_sq (m := m) α
  rw [h, inner_zero_left] at this
  norm_num at this

lemma left2_sub_norm_sq (α β : ℝ) :
    ‖left2 (m := m) β - left2 α‖ ^ 2 = 2 * (1 - cos (β - α)) := by
  rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
    left2_norm_sq, left2_norm_sq, left2_inner, left2_inner,
    show α - β = -(β - α) by ring, cos_neg]
  ring

lemma cos_ne_one_of_lt_pi {a b : ℝ} (hab : a < b) (hpi : b - a < π) : cos (b - a) ≠ 1 := by
  have hsin : 0 < sin ((b - a) / 2) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hc : 1 - cos (b - a) = 2 * sin ((b - a) / 2) ^ 2 := by
    have h1 := cos_two_mul ((b - a) / 2)
    rw [show 2 * ((b - a) / 2) = b - a by ring] at h1
    linarith [sin_sq_add_cos_sq ((b - a) / 2)]
  nlinarith [sq_pos_of_pos hsin]

omit [NeZero m] in
lemma refl_comm_axes (a b x : E m) : V3.refl b a x = V3.refl a b x := by
  unfold V3.refl
  have hneg : a - b = -(b - a) := by abel
  rw [hneg, inner_neg_left, norm_neg, mul_neg, neg_div, smul_neg, neg_smul, neg_neg]

omit [NeZero m] in
lemma refl_self_inv {a b : E m} (hne : a ≠ b) (x : E m) : V3.refl a b (V3.refl a b x) = x := by
  have hnorm : ‖b - a‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne.symm)
  unfold V3.refl
  rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq]
  have hcoeff : 2 * (inner ℝ (b - a) x - 2 * inner ℝ (b - a) x / ‖b - a‖ ^ 2 * ‖b - a‖ ^ 2) / ‖b - a‖ ^ 2 =
      -(2 * inner ℝ (b - a) x / ‖b - a‖ ^ 2) := by field_simp [hnorm]; ring
  rw [hcoeff, neg_smul]; abel

lemma refl_left2_dir2 {α β : ℝ} (hcos : cos (β - α) ≠ 1) :
    V3.refl (left2 (m := m) α) (left2 β) (dir2 α) = -dir2 β := by
  have h1c : 1 - cos (β - α) ≠ 0 := sub_ne_zero.mpr hcos.symm
  have hnsq : ‖left2 (m := m) β - left2 α‖ ^ 2 = 2 * (1 - cos (β - α)) := left2_sub_norm_sq α β
  have hdot : inner ℝ (left2 (m := m) β - left2 α) (dir2 α) = -sin (β - α) := by
    rw [inner_sub_left, real_inner_comm (dir2 (m := m) α) (left2 β), dir2_left2,
      real_inner_comm (dir2 (m := m) α) (left2 α), dir2_left2, sub_self, sin_zero, sub_zero,
      show α - β = -(β - α) by ring, sin_neg]
  unfold V3.refl
  rw [hnsq, hdot]
  have hfrac : 2 * -sin (β - α) / (2 * (1 - cos (β - α))) = -sin (β - α) / (1 - cos (β - α)) := by
    field_simp [h1c]
  rw [hfrac]
  unfold dir2 left2
  have he0 : cos α - (-sin (β - α) / (1 - cos (β - α))) * (-sin β - -sin α) = -cos β := by
    field_simp [h1c]
    rw [cos_sub, sin_sub]
    linear_combination (-cos α) * sin_sq_add_cos_sq β + (-cos β) * sin_sq_add_cos_sq α
  have he1 : sin α - (-sin (β - α) / (1 - cos (β - α))) * (cos β - cos α) = -sin β := by
    field_simp [h1c]
    rw [cos_sub, sin_sub]
    linear_combination (-sin α) * sin_sq_add_cos_sq β + (-sin β) * sin_sq_add_cos_sq α
  have hsub : (-sin β • e0 (m := m) + cos β • e1) - (-sin α • e0 + cos α • e1) =
      (-sin β - -sin α) • e0 + (cos β - cos α) • e1 := by module
  rw [hsub, smul_add, smul_smul, smul_smul]
  have hgoal : (cos α • e0 (m := m) + sin α • e1) -
      ((-sin (β - α) / (1 - cos (β - α)) * (-sin β - -sin α)) • e0 +
       (-sin (β - α) / (1 - cos (β - α)) * (cos β - cos α)) • e1) =
      (cos α - (-sin (β - α) / (1 - cos (β - α))) * (-sin β - -sin α)) • e0 +
      (sin α - (-sin (β - α) / (1 - cos (β - α))) * (cos β - cos α)) • e1 := by module
  rw [hgoal, he0, he1]; module

lemma refl_left2_orth {α β : ℝ} {w : E m}
    (h0 : inner ℝ (e0 (m := m)) w = 0) (h1 : inner ℝ (e1 (m := m)) w = 0) :
    V3.refl (left2 (m := m) α) (left2 β) w = w := by
  have hdot : inner ℝ (left2 (m := m) β - left2 α) w = 0 := by
    unfold left2
    rw [inner_sub_left, inner_add_left, inner_add_left,
      real_inner_smul_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left,
      h0, h1]
    ring
  unfold V3.refl; rw [hdot, mul_zero, zero_div, zero_smul, sub_zero]

lemma three_angle_det_pos {α₀ α₁ α₂ : ℝ} (h01 : α₀ < α₁) (h12 : α₁ < α₂) (h02 : α₂ - α₀ < 2 * π) :
    0 < sin (α₂ - α₁) + sin (α₁ - α₀) - sin (α₂ - α₀) := by
  have hid : sin (α₂ - α₁) + sin (α₁ - α₀) - sin (α₂ - α₀) =
      4 * sin ((α₁ - α₀) / 2) * sin ((α₂ - α₁) / 2) * sin ((α₂ - α₀) / 2) := by
    have ha : α₁ - α₀ = 2 * ((α₁ - α₀) / 2) := by ring
    have hb : α₂ - α₁ = 2 * ((α₂ - α₁) / 2) := by ring
    have h1 : sin (α₁ - α₀) = 2 * sin ((α₁ - α₀) / 2) * cos ((α₁ - α₀) / 2) := by
      conv_lhs => rw [ha]; exact sin_two_mul _
    have h2 : sin (α₂ - α₁) = 2 * sin ((α₂ - α₁) / 2) * cos ((α₂ - α₁) / 2) := by
      conv_lhs => rw [hb]; exact sin_two_mul _
    have h3 : sin (α₂ - α₀) = 2 * sin ((α₂ - α₀) / 2) * cos ((α₂ - α₀) / 2) := by
      conv_lhs => rw [show α₂ - α₀ = 2 * ((α₂ - α₀) / 2) by ring]; exact sin_two_mul _
    have h4 : (α₂ - α₀) / 2 = (α₁ - α₀) / 2 + (α₂ - α₁) / 2 := by ring
    rw [h1, h2, h3, h4, sin_add, cos_add]
    linear_combination (-2 * sin ((α₁ - α₀) / 2) * cos ((α₁ - α₀) / 2)) *
      sin_sq_add_cos_sq ((α₂ - α₁) / 2) +
      (-2 * sin ((α₂ - α₁) / 2) * cos ((α₂ - α₁) / 2)) *
      sin_sq_add_cos_sq ((α₁ - α₀) / 2)
  rw [hid]
  have hs1 : 0 < sin ((α₁ - α₀) / 2) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hs2 : 0 < sin ((α₂ - α₁) / 2) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hs3 : 0 < sin ((α₂ - α₀) / 2) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  positivity

theorem solve_subdiv_lengths {α₀ α₁ α₂ : ℝ} (h01 : α₀ < α₁) (h12 : α₁ < α₂) (h02 : α₂ - α₀ < 2 * π)
    {n : ℕ} (γ : Fin n → ℝ) :
    ∃ c₀ c₁ c₂ : ℝ,
      c₀ + c₁ + c₂ = -(n : ℝ) ∧
      c₀ • left2 (m := m) α₀ + c₁ • left2 α₁ + c₂ • left2 α₂ = -∑ t : Fin n, left2 (γ t) := by
  let Δ : ℝ := sin (α₂ - α₁) + sin (α₁ - α₀) - sin (α₂ - α₀)
  have hΔ : Δ ≠ 0 := (three_angle_det_pos h01 h12 h02).ne'
  let S0 : ℝ := -(n : ℝ)
  let S1 : ℝ := -∑ t : Fin n, (-sin (γ t))
  let S2 : ℝ := -∑ t : Fin n, cos (γ t)
  let c₀ : ℝ := (S0 * sin (α₂ - α₁) + S1 * (cos α₁ - cos α₂) + S2 * (sin α₁ - sin α₂)) / Δ
  let c₁ : ℝ := (S0 * sin (α₀ - α₂) + S1 * (cos α₂ - cos α₀) + S2 * (sin α₂ - sin α₀)) / Δ
  let c₂ : ℝ := (S0 * sin (α₁ - α₀) + S1 * (cos α₀ - cos α₁) + S2 * (sin α₀ - sin α₁)) / Δ
  have hsum : c₀ + c₁ + c₂ = S0 := by
    dsimp only [c₀, c₁, c₂]
    have hneg : sin (α₀ - α₂) = -sin (α₂ - α₀) := by rw [← sin_neg]; congr 1; ring
    field_simp [hΔ]
    rw [hneg]
    dsimp only [Δ]; ring
  have h1 : -sin α₀ * c₀ + -sin α₁ * c₁ + -sin α₂ * c₂ = S1 := by
    dsimp only [c₀, c₁, c₂]
    field_simp [hΔ]
    dsimp only [Δ]
    rw [sin_sub α₂ α₁, sin_sub α₀ α₂, sin_sub α₁ α₀, sin_sub α₂ α₀]
    ring
  have h2 : cos α₀ * c₀ + cos α₁ * c₁ + cos α₂ * c₂ = S2 := by
    dsimp only [c₀, c₁, c₂]
    field_simp [hΔ]
    dsimp only [Δ]
    rw [sin_sub α₂ α₁, sin_sub α₀ α₂, sin_sub α₁ α₀, sin_sub α₂ α₀]
    ring
  refine ⟨c₀, c₁, c₂, hsum, ?_⟩
  have hrhs : -∑ t : Fin n, left2 (m := m) (γ t) = S1 • e0 + S2 • e1 := by
    unfold left2
    rw [Finset.sum_add_distrib, ← Finset.sum_smul, ← Finset.sum_smul, neg_add, ← neg_smul, ← neg_smul]
  have hlhs : c₀ • left2 (m := m) α₀ + c₁ • left2 α₁ + c₂ • left2 α₂ =
      (-sin α₀ * c₀ + -sin α₁ * c₁ + -sin α₂ * c₂) • e0 +
      (cos α₀ * c₀ + cos α₁ * c₁ + cos α₂ * c₂) • e1 := by
    unfold left2; module
  rw [hlhs, hrhs, h1, h2]

end PlanarTrig

/-! ### Section 2: Cycle Splicing Permutation `splicePerm` -/

section SplicePerm

variable {I : Type} [DecidableEq I]

def spliceFun (σ : Equiv.Perm I) (i₁ : I) {n : ℕ} (hn : 0 < n) : I ⊕ Fin n → I ⊕ Fin n
  | .inl i => if i = i₁ then .inr ⟨0, hn⟩ else .inl (σ i)
  | .inr k => if h : k.val + 1 < n then .inr ⟨k.val + 1, h⟩ else .inl (σ i₁)

def spliceInv (σ : Equiv.Perm I) (i₁ : I) {n : ℕ} (hn : 0 < n) : I ⊕ Fin n → I ⊕ Fin n
  | .inl i => if i = σ i₁ then .inr ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ else .inl (σ.symm i)
  | .inr k => if h : 0 < k.val then .inr ⟨k.val - 1, by omega⟩ else .inl i₁

def splicePerm (σ : Equiv.Perm I) (i₁ : I) {n : ℕ} (hn : 0 < n) : Equiv.Perm (I ⊕ Fin n) where
  toFun := spliceFun σ i₁ hn
  invFun := spliceInv σ i₁ hn
  left_inv x := by
    rcases x with i | k
    · dsimp only [spliceFun]
      by_cases hi : i = i₁
      · rw [ite_eq_left hi]; dsimp only [spliceInv]; rw [dite_eq_right (by omega), hi]
      · rw [ite_eq_right hi]; dsimp only [spliceInv]
        have hne : σ i ≠ σ i₁ := fun h => hi (σ.injective h)
        rw [ite_eq_right hne, σ.symm_apply_apply]
    · dsimp only [spliceFun]
      by_cases hk : k.val + 1 < n
      · rw [dite_eq_left hk]; dsimp only [spliceInv]; rw [dite_eq_left (by omega)]
        exact congrArg Sum.inr (Fin.ext (by dsimp only; omega))
      · rw [dite_eq_right hk]; dsimp only [spliceInv]; rw [ite_eq_left rfl]
        exact congrArg Sum.inr (Fin.ext (by have := k.isLt; dsimp only; omega))
  right_inv x := by
    rcases x with i | k
    · dsimp only [spliceInv]
      by_cases hi : i = σ i₁
      · rw [ite_eq_left hi]; dsimp only [spliceFun]; rw [dite_eq_right (by omega), hi]
      · rw [ite_eq_right hi]; dsimp only [spliceFun]
        have hne : σ.symm i ≠ i₁ := fun h => hi (by rw [← h, σ.apply_symm_apply])
        rw [ite_eq_right hne, σ.apply_symm_apply]
    · dsimp only [spliceInv]
      by_cases hk : 0 < k.val
      · rw [dite_eq_left hk]; dsimp only [spliceFun]; rw [dite_eq_left (by have := k.isLt; omega)]
        exact congrArg Sum.inr (Fin.ext (by dsimp only; omega))
      · rw [dite_eq_right hk]; dsimp only [spliceFun]; rw [ite_eq_left rfl]
        exact congrArg Sum.inr (Fin.ext (by dsimp only; omega))

lemma splicePerm_pow_inr (σ : Equiv.Perm I) (i₁ : I) {n : ℕ} (hn : 0 < n) (t : Fin n) :
    (splicePerm σ i₁ hn)^[t.val + 1] (.inl i₁) = .inr t := by
  rcases t with ⟨k, hk⟩
  induction k with
  | zero => simp [splicePerm, spliceFun]
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih (by omega)]
    change spliceFun σ i₁ hn (.inr ⟨k, by omega⟩) = .inr ⟨k + 1, hk⟩
    dsimp only [spliceFun]
    rw [dite_eq_left hk]

lemma splicePerm_pow_succ_n (σ : Equiv.Perm I) (i₁ : I) {n : ℕ} (hn : 0 < n) :
    (splicePerm σ i₁ hn)^[n + 1] (.inl i₁) = .inl (σ i₁) := by
  have h1 := splicePerm_pow_inr σ i₁ hn ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩
  have heq : (n - 1) + 1 = n := Nat.sub_add_cancel hn
  rw [heq] at h1
  rw [Function.iterate_succ_apply', h1]
  change spliceFun σ i₁ hn (.inr ⟨n - 1, _⟩) = .inl (σ i₁)
  dsimp only [spliceFun]
  rw [dite_eq_right (by omega)]

theorem splicePerm_isCycleOn [Fintype I] {σ : Equiv.Perm I} (hcyc : σ.IsCycleOn (↑(Finset.univ : Finset I)))
    (i₁ : I) {n : ℕ} (hn : 0 < n) :
    (splicePerm σ i₁ hn).IsCycleOn (↑(Finset.univ : Finset (I ⊕ Fin n))) := by
  let σ' := splicePerm σ i₁ hn
  have hreach : ∀ x : I ⊕ Fin n, ∃ k : ℕ, σ'^[k] (.inl i₁) = x := by
    intro x
    rcases x with i | t
    · by_cases hi : i = i₁
      · exact ⟨0, by simp [hi]⟩
      · have hsame : σ.SameCycle i₁ i := hcyc.2 (by simp) (by simp)
        obtain ⟨k, hk⟩ := hsame.exists_nat_pow_eq
        have hex : ∃ m : ℕ, σ^[m] i₁ = i := ⟨k, by rwa [Equiv.Perm.coe_pow] at hk⟩
        let m := Nat.find hex
        have hm_eq : σ^[m] i₁ = i := Nat.find_spec hex
        have hm_pos : 0 < m := by
          by_contra h0
          have hm0 : m = 0 := by omega
          rw [hm0] at hm_eq
          exact hi hm_eq.symm
        have hstep_walk : ∀ j : ℕ, 1 ≤ j → j ≤ m →
            (∀ r, 1 ≤ r → r < j → σ^[r] i₁ ≠ i₁) → σ'^[n + j] (.inl i₁) = .inl (σ^[j] i₁) := by
          intro j hj1 hjm hne_prev
          induction j with
          | zero => omega
          | succ j ih =>
            by_cases hj0 : j = 0
            · subst hj0; simpa using splicePerm_pow_succ_n σ i₁ hn
            · have hprev := ih (by omega) (by omega) (fun r hr1 hr2 => hne_prev r hr1 (by omega))
              rw [show n + (j + 1) = (n + j) + 1 by omega, Function.iterate_succ_apply', hprev,
                Function.iterate_succ_apply']
              change spliceFun σ i₁ hn (.inl (σ^[j] i₁)) = .inl (σ (σ^[j] i₁))
              dsimp only [spliceFun]
              rw [ite_eq_right (hne_prev j (by omega) (by omega))]
        have hne_prev : ∀ r, 1 ≤ r → r < m → σ^[r] i₁ ≠ i₁ := by
          intro r hr1 hrm heq
          have hshift : σ^[m - r] i₁ = i := by
            have h1 : σ^[m - r] (σ^[r] i₁) = σ^[m] i₁ := by
              rw [← Function.iterate_add_apply, Nat.sub_add_cancel hrm.le]
            rwa [heq, hm_eq] at h1
          exact Nat.find_min hex (show m - r < m by omega) hshift
        exact ⟨n + m, by rw [hstep_walk m hm_pos le_rfl hne_prev, hm_eq]⟩
    · exact ⟨t.val + 1, splicePerm_pow_inr σ i₁ hn t⟩
  refine ⟨?_, fun x _ y _ => ?_⟩
  · rw [Finset.coe_univ]; exact Set.bijOn_univ.mpr σ'.bijective
  obtain ⟨kx, hkx⟩ := hreach x
  obtain ⟨ky, hky⟩ := hreach y
  have h1 : σ'.SameCycle (.inl i₁) x := ⟨(kx : ℤ), by rw [zpow_natCast, Equiv.Perm.coe_pow]; exact hkx⟩
  have h2 : σ'.SameCycle (.inl i₁) y := ⟨(ky : ℤ), by rw [zpow_natCast, Equiv.Perm.coe_pow]; exact hky⟩
  exact h1.symm.trans h2

end SplicePerm

/-! ### Section 3: Column Cancellation and Radial Derivative Helpers -/

section ColumnHelpers

variable {m : ℕ} {I : Type}

lemma columns_eq_of_flat_diff {label : I × K m → Circular.J m} {w : I → U m → E m}
    {e₁ e₂ : I} {a : Circular.Param m} {n y : E m}
    (hlab : ∀ k, label (e₁, k) = label (e₂, k))
    (hd1 : DifferentiableAt ℝ (form (w e₁)) (select label e₁ a))
    (hd2 : DifferentiableAt ℝ (form (w e₂)) (select label e₂ a))
    (hflat : ∀ u : U m, ∃ c : ℝ, w e₁ u - w e₂ u = c • n)
    (hy : inner ℝ n y = 0) (k : K m) :
    columns label (form ∘ w) e₁ k a y = columns label (form ∘ w) e₂ k a y := by
  have hsel : select label e₁ a = select label e₂ a := by
    ext k'; change a (label (e₁, k')) = a (label (e₂, k')); rw [hlab k']
  set u := select label e₁ a
  have hhd2 : DifferentiableAt ℝ (form (w e₂)) u := by rwa [hsel]
  let ev : (E m →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ y
  have hf1 : HasFDerivAt (fun x => form (w e₁) x y) (ev.comp (fderiv ℝ (form (w e₁)) u)) u :=
    ev.hasFDerivAt.comp u hd1.hasFDerivAt
  have hf2 : HasFDerivAt (fun x => form (w e₂) x y) (ev.comp (fderiv ℝ (form (w e₂)) u)) u :=
    ev.hasFDerivAt.comp u hhd2.hasFDerivAt
  have heq_fn : (fun x => form (w e₁) x y) = (fun x => form (w e₂) x y) := by
    funext x
    obtain ⟨c, hc⟩ := hflat x
    have hdiff : inner ℝ (w e₁ x) y - inner ℝ (w e₂ x) y = 0 := by
      rw [← inner_sub_left, hc, real_inner_smul_left, hy, mul_zero]
    change inner ℝ (w e₁ x) y = inner ℝ (w e₂ x) y
    linarith
  rw [heq_fn] at hf1
  have hfd := hf1.unique hf2
  have happ := congrArg (fun L : U m →L[ℝ] ℝ => L ((Pi.basisFun ℝ (K m)) k)) hfd
  change fderiv ℝ (form (w e₁)) u ((Pi.basisFun ℝ (K m)) k) y =
    fderiv ℝ (form (w e₂)) u ((Pi.basisFun ℝ (K m)) k) y at happ
  unfold columns
  change fderiv ℝ (form (w e₁)) (select label e₁ a) ((Pi.basisFun ℝ (K m)) k) y =
    fderiv ℝ (form (w e₂)) (select label e₂ a) ((Pi.basisFun ℝ (K m)) k) y
  rw [← hsel]
  exact happ

lemma columns_sphChart_vel {label : I × K m → Circular.J m} {w : I → U m → E m}
    {e : I} {v : E m} {W : Fin m → E m} (hW : OrthoFrame v W)
    (hw : w e = sphChart v W) {a : Circular.Param m}
    (hd : DifferentiableAt ℝ (form (w e)) (select label e a)) (k : K m) :
    columns label (form ∘ w) e k a v =
      fderiv ℝ (radial (m := m)) (select label e a) ((Pi.basisFun ℝ (K m)) k) := by
  set u := select label e a
  let ev : (E m →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ v
  have hf1 : HasFDerivAt (fun x => form (w e) x v) (ev.comp (fderiv ℝ (form (w e)) u)) u :=
    ev.hasFDerivAt.comp u hd.hasFDerivAt
  have heq : (fun x => form (w e) x v) = radial (m := m) := by
    funext x
    change inner ℝ (w e x) v = radial x
    rw [hw, real_inner_comm, sphChart_inner_v hW]
  rw [heq] at hf1
  have hfd := hf1.fderiv
  have happ := congrArg (fun L : U m →L[ℝ] ℝ => L ((Pi.basisFun ℝ (K m)) k)) hfd
  exact happ.symm

end ColumnHelpers

/-! ### Section 4: `SubdivInput` and Modular `SubdivPack` Construction -/

structure SubdivInput (m : ℕ) [NeZero m] (F : Gauge (m + 1)) where
  I : Type
  W : Type
  L : Type
  instFinI : Fintype I
  instDecI : DecidableEq I
  instNonemptyI : Nonempty I
  instFinW : Fintype W
  instDecW : DecidableEq W
  instFinL : Fintype L
  instDecL : DecidableEq L
  hF : SmoothNorm F
  σ : Equiv.Perm I
  hcyc : σ.IsCycleOn (↑(Finset.univ : Finset I))
  label : I × K m → Circular.J m
  hlab : Labels σ label
  iv : I × K m → L
  hiv_surj : Surjective iv
  w : I → U m → E m
  v : I → E m
  hw : ∀ i, Circular.Realized F (w i) (v i)
  Q : I → Circular.Param m → E m
  B : I → Submodule ℝ (E m)
  wallOf : I → W
  G : W → E m → ℝ
  hW_sm : ∀ wall, ContDiff ℝ ∞ (G wall)
  hW_conv : ∀ wall, ConvexOn ℝ univ (G wall)
  hW_0 : ∀ wall, G wall 0 < 0
  hW_sep : ∀ wall i, wallOf i ≠ wall → G wall (Q i 0) < 0
  hQ_inj : Injective (fun i => Q i 0)
  hwall_diff : ∀ i, wallOf (σ i) ≠ wallOf i
  hW_z : ∀ i, G (wallOf i) (Q i 0) = 0
  hW_le : ∀ i j, fderiv ℝ (G (wallOf i)) (Q i 0) (Q j 0 - Q i 0) ≤ 0
  hW_lt : ∀ i j, wallOf j ≠ wallOf i → fderiv ℝ (G (wallOf i)) (Q i 0) (Q j 0 - Q i 0) < 0
  hW_along : ∀ᶠ x in 𝓝 (0 : Circular.Param m), ∀ i,
    ContDiffAt ℝ ∞ (Q i) x ∧
    ∀ z : B i, G (wallOf i) (Q i x + z.val) = 0 ∧
      ∃ c : ℝ, pull label (form ∘ w) (σ.symm i) x - pull label (form ∘ w) i x =
        c • fderiv ℝ (G (wallOf i)) (Q i x + z.val)
  hdim : (∑ i, Module.finrank ℝ (B i)) + Fintype.card L = Fintype.card I * m
  hcenter : ∀ i, ∃ t : ℝ, 0 < t ∧ Q (σ i) 0 - Q i 0 = t • v i
  hdep : ∀ᶠ a in 𝓝 (0 : Circular.Param m), ∀ z : (i : I) → B i,
    rowSums iv (fun r => columns label (form ∘ w) r.1 r.2 a
      ((Q (σ r.1) a + (z (σ r.1)).val) - (Q r.1 a + (z r.1).val))) = 0
  i₀ : I
  i₁ : I
  i₂ : I
  hσ0 : σ i₀ = i₁
  hσ1 : σ i₁ = i₂
  h01_ne : i₀ ≠ i₁
  h02_ne : i₀ ≠ i₂
  h12_ne : i₁ ≠ i₂
  h23_ne : σ i₂ ≠ i₀
  h23_ne1 : σ i₂ ≠ i₁
  h23_ne2 : σ i₂ ≠ i₂
  hwall_priv1 : ∀ j, wallOf j = wallOf i₁ ↔ j = i₁
  hwall_priv2 : ∀ j, wallOf j = wallOf i₂ ↔ j = i₂
  hlab_01 : ∀ k, label (i₀, k) = label (i₁, k)
  hlab_12 : ∀ k, label (i₁, k) = label (i₂, k)
  hiv_01 : ∀ k, iv (i₀, k) = iv (i₁, k)
  hiv_12 : ∀ k, iv (i₁, k) = iv (i₂, k)
  hQ_const0 : ∀ᶠ a in 𝓝 (0 : Circular.Param m), Q i₀ a = Q i₀ 0
  hQ_const1 : ∀ᶠ a in 𝓝 (0 : Circular.Param m), Q i₁ a = Q i₁ 0
  hQ_const2 : ∀ᶠ a in 𝓝 (0 : Circular.Param m), Q i₂ a = Q i₂ 0
  α₀ : ℝ
  α₁ : ℝ
  α₂ : ℝ
  hα01 : α₀ < α₁
  hα12 : α₁ < α₂
  hα02 : α₂ - α₀ < π
  hv0 : v i₀ = left2 α₀
  hv1 : v i₁ = left2 α₁
  hv2 : v i₂ = left2 α₂
  W₁ : Fin m → E m
  hW₁_ortho : OrthoFrame (left2 α₁) W₁
  sgn₁ : ℝ
  hsgn₁ : sgn₁ ^ 2 = 1
  hW₁_0 : W₁ ⟨0, NeZero.pos m⟩ = sgn₁ • dir2 α₁
  hW₁_orth : ∀ k : Fin m, k.val ≠ 0 → inner ℝ (e0 (m := m)) (W₁ k) = 0 ∧ inner ℝ (e1 (m := m)) (W₁ k) = 0
  hw0 : w i₀ = sphChart (left2 α₀) (fun k => V3.refl (left2 α₁) (left2 α₀) (W₁ k))
  hw1 : w i₁ = sphChart (left2 α₁) W₁
  hw2 : w i₂ = sphChart (left2 α₂) (fun k => V3.refl (left2 α₁) (left2 α₂) (W₁ k))
  hB1 : B i₁ = LinearMap.ker (innerSL ℝ (left2 α₀ - left2 α₁)).toLinearMap
  hB2 : B i₂ = LinearMap.ker (innerSL ℝ (left2 α₁ - left2 α₂)).toLinearMap
  hG1_grad : fderiv ℝ (G (wallOf i₁)) (Q i₁ 0) = innerSL ℝ (left2 α₀ - left2 α₁)
  hG2_grad : fderiv ℝ (G (wallOf i₂)) (Q i₂ 0) = innerSL ℝ (left2 α₁ - left2 α₂)
  hG1_0 : inner ℝ (left2 α₀ - left2 α₁) (0 - Q i₁ 0) < 0
  hG2_0 : inner ℝ (left2 α₁ - left2 α₂) (0 - Q i₂ 0) < 0
  U_eucl : Set (E m)
  hU_open : IsOpen U_eucl
  hU_mem : left2 α₁ ∈ U_eucl
  hU_eucl : ∀ y ∈ U_eucl, (F : E m → ℝ) =ᶠ[𝓝 y] fun z => ‖z‖
  hchord_0 : inner ℝ (dir2 α₁) (0 - Q i₂ 0) < 0
  hchord_lt : ∀ j, j ≠ i₁ → j ≠ i₂ → inner ℝ (dir2 α₁) (Q j 0 - Q i₂ 0) < 0

attribute [instance] SubdivInput.instFinI SubdivInput.instDecI SubdivInput.instNonemptyI
  SubdivInput.instFinW SubdivInput.instDecW SubdivInput.instFinL SubdivInput.instDecL

/-- Direct realization (`r = 0`) of `SubdivInput` via `V4.IntervalConstruction.markedMotion`. -/
theorem SubdivInput.openFamily_base {m : ℕ} [NeZero m] {F : Gauge (m + 1)} (S : SubdivInput m F) :
    ∃ Ω : Set (E m), V3.Domain Ω ∧ OpenFamily F Ω (Fintype.card S.I) := by
  obtain ⟨Ω, hT, hConv, hnear⟩ :=
    glue_walls (fun i => S.Q i 0) S.wallOf S.G S.hW_sm S.hW_conv S.hW_0 S.hW_sep
  have hdef (i : S.I) : Defining Ω (S.Q i 0) (S.G (S.wallOf i)) := by
    refine ⟨S.hW_z i, ?_, ?_⟩
    · intro hzero
      have hneg := S.hW_lt i (S.σ i) (S.hwall_diff i)
      rw [hzero, zero_apply] at hneg
      exact lt_irrefl _ hneg
    · filter_upwards [hnear i] with x hx
      exact ⟨(S.hW_sm (S.wallOf i)).contDiffAt, hx⟩
  have hcontact : ContactData S.σ (fun i => S.Q i 0) (fun i => S.G (S.wallOf i)) :=
    supported_wall_contacts S.hQ_inj S.hwall_diff S.hW_sm S.hW_z S.hW_le S.hW_lt
  have hon : OnWalls S.σ (pull S.label (form ∘ S.w)) S.Q S.B (fun i => S.G (S.wallOf i)) :=
    ⟨hcontact, S.hW_along⟩
  choose N hN0 hNimm hNret using S.hw
  have hconstr : IntervalConstruction S.σ S.label S.iv (pull S.label (form ∘ S.w))
      (columns S.label (form ∘ S.w)) (directions S.label N) S.Q S.B (fun i => S.G (S.wallOf i)) := by
    refine ⟨S.hlab, S.hiv_surj, S.hcyc, immersed_system S.label hNimm, hon,
      by simp [Circular.J, K, mul_comm], by simpa only [K, Fintype.card_fin] using S.hdim, ?_, S.hdep⟩
    intro i
    simpa only [directions, comp_apply, map_zero, hN0] using S.hcenter i
  obtain ⟨X, Wvel, hmot, hdet, hX0⟩ := hconstr.markedMotion S.hF (active_retains S.label hNret)
  have hdefX (i : S.I) : Defining Ω (X i 0) (S.G (S.wallOf i)) := by rw [hX0 i]; exact hdef i
  have hstab := hmot.contact.convex_stable hT.2.2.1 hConv hdefX
  have hcard : Module.finrank ℝ (Circular.Param m) = 2 * ((m + 1) - 1) := by
    rw [Module.finrank_pi ℝ]; simp [Circular.J, K, mul_comm]
  exact ⟨Ω, ⟨hT, hConv⟩, hmot.family S.hF (by have := NeZero.pos m; omega) hcard S.hcyc hdet
    hT.2.2.1 hdefX hstab⟩

/-- Chosen parameters `(δ, c₀, c₁, c₂, ε)` for splicing `2 * r` (`r > 0`) bounces into `S`. -/
structure SubdivPack {m : ℕ} [NeZero m] {F : Gauge (m + 1)} (S : SubdivInput m F) (r : ℕ) where
  hr : 0 < r
  L₀ : ℝ
  L₁ : ℝ
  L₂ : ℝ
  hL0_pos : 0 < L₀
  hL1_pos : 0 < L₁
  hL2_pos : 0 < L₂
  hL0_eq : S.Q S.i₁ 0 - S.Q S.i₀ 0 = L₀ • left2 S.α₀
  hL1_eq : S.Q S.i₂ 0 - S.Q S.i₁ 0 = L₁ • left2 S.α₁
  hL2_eq : S.Q (S.σ S.i₂) 0 - S.Q S.i₂ 0 = L₂ • left2 S.α₂
  δ : ℝ
  hδ_pos : 0 < δ
  hδ_lt : δ < S.α₂ - S.α₁
  c₀ : ℝ
  c₁ : ℝ
  c₂ : ℝ
  hc_sum : c₀ + c₁ + c₂ = -((2 * r : ℕ) : ℝ)
  hc_vec : c₀ • left2 (m := m) S.α₀ + c₁ • left2 S.α₁ + c₂ • left2 S.α₂ =
    -∑ t : Fin (2 * r), left2 (S.α₁ + ((t.val + 1 : ℝ) / ((2 * r + 1 : ℕ) : ℝ)) * δ)
  ε : ℝ
  hε_pos : 0 < ε
  hL0' : 0 < L₀ + ε * c₀
  hL1' : 0 < L₁ + ε * c₁
  hL2' : 0 < L₂ + ε * c₂
  hγ_eucl : ∀ t : Fin (2 * r),
    left2 (m := m) (S.α₁ + ((t.val + 1 : ℝ) / ((2 * r + 1 : ℕ) : ℝ)) * δ) ∈ S.U_eucl
  hWold : ∀ w : S.W, w ≠ S.wallOf S.i₁ → w ≠ S.wallOf S.i₂ →
    S.G w (S.Q S.i₀ 0 + (L₀ + ε * c₀) • left2 S.α₀) < 0 ∧
    ∀ k : Fin (2 * r + 1),
      S.G w (S.Q S.i₀ 0 + (L₀ + ε * c₀) • left2 S.α₀ + (L₁ + ε * c₁) • left2 S.α₁ +
        ε • ∑ j ∈ Finset.univ.filter (fun t : Fin (2 * r) => t.val < k.val),
          left2 (S.α₁ + ((j.val + 1 : ℝ) / ((2 * r + 1 : ℕ) : ℝ)) * δ)) < 0
  hGold : ∀ i : S.I, i ≠ S.i₁ → i ≠ S.i₂ →
    fderiv ℝ (S.G (S.wallOf i)) (S.Q i 0)
      ((S.Q S.i₀ 0 + (L₀ + ε * c₀) • left2 S.α₀) - S.Q i 0) < 0 ∧
    ∀ k : Fin (2 * r + 1),
      fderiv ℝ (S.G (S.wallOf i)) (S.Q i 0)
        ((S.Q S.i₀ 0 + (L₀ + ε * c₀) • left2 S.α₀ + (L₁ + ε * c₁) • left2 S.α₁ +
          ε • ∑ j ∈ Finset.univ.filter (fun t : Fin (2 * r) => t.val < k.val),
            left2 (S.α₁ + ((j.val + 1 : ℝ) / ((2 * r + 1 : ℕ) : ℝ)) * δ)) - S.Q i 0) < 0
  hN1_0 : inner ℝ (left2 S.α₀ - left2 S.α₁) (0 - (S.Q S.i₀ 0 + (L₀ + ε * c₀) • left2 S.α₀)) < 0
  hN1_P : ∀ k : Fin (2 * r + 1),
    inner ℝ (left2 S.α₀ - left2 S.α₁)
      ((S.Q S.i₀ 0 + (L₀ + ε * c₀) • left2 S.α₀ + (L₁ + ε * c₁) • left2 S.α₁ +
        ε • ∑ j ∈ Finset.univ.filter (fun t : Fin (2 * r) => t.val < k.val),
          left2 (S.α₁ + ((j.val + 1 : ℝ) / ((2 * r + 1 : ℕ) : ℝ)) * δ)) -
        (S.Q S.i₀ 0 + (L₀ + ε * c₀) • left2 S.α₀)) < 0
  hN1_Q : ∀ j : S.I, j ≠ S.i₁ →
    inner ℝ (left2 S.α₀ - left2 S.α₁) (S.Q j 0 - (S.Q S.i₀ 0 + (L₀ + ε * c₀) • left2 S.α₀)) < 0
  hNt_0 : ∀ t : Fin (2 * r),
    inner ℝ (dir2 (if _h : t.val = 0 then (S.α₁ + (S.α₁ + ((t.val + 1 : ℝ) / ((2 * r + 1 : ℕ) : ℝ)) * δ)) / 2
      else ((S.α₁ + (((t.val - 1 : ℕ) + 1 : ℝ) / ((2 * r + 1 : ℕ) : ℝ)) * δ) +
        (S.α₁ + ((t.val + 1 : ℝ) / ((2 * r + 1 : ℕ) : ℝ)) * δ)) / 2))
      (0 - (S.Q S.i₀ 0 + (L₀ + ε * c₀) • left2 S.α₀ + (L₁ + ε * c₁) • left2 S.α₁ +
        ε • ∑ j ∈ Finset.univ.filter (fun u : Fin (2 * r) => u.val < t.val),
          left2 (S.α₁ + ((j.val + 1 : ℝ) / ((2 * r + 1 : ℕ) : ℝ)) * δ))) < 0
  hNt_Q : ∀ t : Fin (2 * r), ∀ j : S.I, j ≠ S.i₁ → j ≠ S.i₂ →
    inner ℝ (dir2 (if _h : t.val = 0 then (S.α₁ + (S.α₁ + ((t.val + 1 : ℝ) / ((2 * r + 1 : ℕ) : ℝ)) * δ)) / 2
      else ((S.α₁ + (((t.val - 1 : ℕ) + 1 : ℝ) / ((2 * r + 1 : ℕ) : ℝ)) * δ) +
        (S.α₁ + ((t.val + 1 : ℝ) / ((2 * r + 1 : ℕ) : ℝ)) * δ)) / 2))
      (S.Q j 0 - (S.Q S.i₀ 0 + (L₀ + ε * c₀) • left2 S.α₀ + (L₁ + ε * c₁) • left2 S.α₁ +
        ε • ∑ j ∈ Finset.univ.filter (fun u : Fin (2 * r) => u.val < t.val),
          left2 (S.α₁ + ((j.val + 1 : ℝ) / ((2 * r + 1 : ℕ) : ℝ)) * δ))) < 0
  hNL_0 :
    inner ℝ (dir2 (((S.α₁ + (((2 * r - 1 : ℕ) + 1 : ℝ) / ((2 * r + 1 : ℕ) : ℝ)) * δ) + S.α₂) / 2))
      (0 - (S.Q S.i₀ 0 + (L₀ + ε * c₀) • left2 S.α₀ + (L₁ + ε * c₁) • left2 S.α₁ +
        ε • ∑ j ∈ Finset.univ.filter (fun u : Fin (2 * r) => u.val < 2 * r),
          left2 (S.α₁ + ((j.val + 1 : ℝ) / ((2 * r + 1 : ℕ) : ℝ)) * δ))) < 0
  hNL_Q : ∀ j : S.I, j ≠ S.i₂ →
    inner ℝ (dir2 (((S.α₁ + (((2 * r - 1 : ℕ) + 1 : ℝ) / ((2 * r + 1 : ℕ) : ℝ)) * δ) + S.α₂) / 2))
      (S.Q j 0 - (S.Q S.i₀ 0 + (L₀ + ε * c₀) • left2 S.α₀ + (L₁ + ε * c₁) • left2 S.α₁ +
        ε • ∑ j ∈ Finset.univ.filter (fun u : Fin (2 * r) => u.val < 2 * r),
          left2 (S.α₁ + ((j.val + 1 : ℝ) / ((2 * r + 1 : ℕ) : ℝ)) * δ))) < 0

namespace SubdivPack

variable {m : ℕ} [NeZero m] {F : Gauge (m + 1)} {S : SubdivInput m F} {r : ℕ}

lemma exists_pack (S : SubdivInput m F) {r : ℕ} (hr : 0 < r) : Nonempty (SubdivPack S r) := by
  have hn : 0 < 2 * r := by omega
  let n : ℕ := 2 * r
  obtain ⟨L₀, hL0_pos, hL0_eq⟩ := S.hcenter S.i₀
  obtain ⟨L₁, hL1_pos, hL1_eq⟩ := S.hcenter S.i₁
  obtain ⟨L₂, hL2_pos, hL2_eq⟩ := S.hcenter S.i₂
  rw [S.hσ0, S.hv0] at hL0_eq
  rw [S.hσ1, S.hv1] at hL1_eq
  rw [S.hv2] at hL2_eq
  let γ_of (δ : ℝ) (t : Fin n) : ℝ := S.α₁ + ((t.val + 1 : ℝ) / ((n + 1 : ℕ) : ℝ)) * δ
  let θ_of (δ : ℝ) (t : Fin n) : ℝ :=
    if _h : t.val = 0 then (S.α₁ + γ_of δ t) / 2
    else (γ_of δ ⟨t.val - 1, by omega⟩ + γ_of δ t) / 2
  let θ_last (δ : ℝ) : ℝ := (γ_of δ ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ + S.α₂) / 2
  have hleft2_cont : Continuous (fun α : ℝ => left2 (m := m) α) :=
    ((continuous_sin.neg.smul continuous_const).add (continuous_cos.smul continuous_const))
  have hdir2_cont : Continuous (fun α : ℝ => dir2 (m := m) α) :=
    ((continuous_cos.smul continuous_const).add (continuous_sin.smul continuous_const))
  have hγ_lim (t : Fin n) : Tendsto (fun δ => γ_of δ t) (𝓝 0) (𝓝 S.α₁) := by
    have hc : Continuous (fun δ : ℝ => S.α₁ + ((t.val + 1 : ℝ) / ((n + 1 : ℕ) : ℝ)) * δ) := by fun_prop
    simpa only [mul_zero, add_zero] using hc.tendsto 0
  have hθ_lim (t : Fin n) : Tendsto (fun δ => θ_of δ t) (𝓝 0) (𝓝 S.α₁) := by
    dsimp only [θ_of]
    split_ifs with ht
    · have := ((tendsto_const_nhds (x := S.α₁)).add (hγ_lim t)).div_const 2
      simpa [show (S.α₁ + S.α₁) / 2 = S.α₁ by ring] using this
    · have := ((hγ_lim ⟨t.val - 1, by omega⟩).add (hγ_lim t)).div_const 2
      simpa [show (S.α₁ + S.α₁) / 2 = S.α₁ by ring] using this
  have hθ_last_lim : Tendsto (fun δ => θ_last δ) (𝓝 0) (𝓝 ((S.α₁ + S.α₂) / 2)) :=
    ((hγ_lim ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩).add tendsto_const_nhds).div_const 2
  have hsin12_pos : 0 < 2 * sin ((S.α₂ - S.α₁) / 2) := by
    have hs : 0 < sin ((S.α₂ - S.α₁) / 2) :=
      sin_pos_of_pos_of_lt_pi (by linarith [S.hα12]) (by linarith [S.hα01, S.hα12, S.hα02])
    linarith
  have hlast_0 : inner ℝ (dir2 ((S.α₁ + S.α₂) / 2)) (0 - S.Q S.i₂ 0) < 0 := by
    have h := S.hG2_0
    rw [left2_sub_eq_dir2, real_inner_smul_left] at h
    exact neg_of_mul_neg_right h hsin12_pos.le
  have hlast_lt (j : S.I) (hj : j ≠ S.i₂) :
      inner ℝ (dir2 ((S.α₁ + S.α₂) / 2)) (S.Q j 0 - S.Q S.i₂ 0) < 0 := by
    have hne : S.wallOf j ≠ S.wallOf S.i₂ := fun heq => hj ((S.hwall_priv2 j).mp heq)
    have h := S.hW_lt S.i₂ j hne
    rw [S.hG2_grad, innerSL_apply_apply, left2_sub_eq_dir2, real_inner_smul_left] at h
    exact neg_of_mul_neg_right h hsin12_pos.le
  have hδ_ev : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      (δ < S.α₂ - S.α₁) ∧
      (∀ t : Fin n, left2 (m := m) (γ_of δ t) ∈ S.U_eucl) ∧
      (∀ t : Fin n, inner ℝ (dir2 (θ_of δ t)) (0 - S.Q S.i₂ 0) < 0) ∧
      (∀ t : Fin n, ∀ j : S.I, j ≠ S.i₁ → j ≠ S.i₂ →
        inner ℝ (dir2 (θ_of δ t)) (S.Q j 0 - S.Q S.i₂ 0) < 0) ∧
      (inner ℝ (dir2 (θ_last δ)) (0 - S.Q S.i₂ 0) < 0) ∧
      (∀ j : S.I, j ≠ S.i₂ → inner ℝ (dir2 (θ_last δ)) (S.Q j 0 - S.Q S.i₂ 0) < 0) := by
    have h1 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ < S.α₂ - S.α₁ :=
      (eventually_mem_set.mpr (Ioo_mem_nhdsGT (sub_pos.mpr S.hα12))).mono fun _ h => h.2
    have h2 : ∀ᶠ δ in 𝓝 (0 : ℝ), ∀ t : Fin n, left2 (m := m) (γ_of δ t) ∈ S.U_eucl := by
      apply eventually_all.mpr; intro t
      exact (hleft2_cont.continuousAt.tendsto.comp (hγ_lim t)).eventually (S.hU_open.mem_nhds S.hU_mem)
    have h3 : ∀ᶠ δ in 𝓝 (0 : ℝ), ∀ t : Fin n, inner ℝ (dir2 (θ_of δ t)) (0 - S.Q S.i₂ 0) < 0 := by
      apply eventually_all.mpr; intro t
      have hc : Continuous (fun x : E m => inner ℝ x (0 - S.Q S.i₂ 0)) := continuous_id.inner continuous_const
      exact (hc.continuousAt.tendsto.comp (hdir2_cont.continuousAt.tendsto.comp (hθ_lim t))).eventually
        (gt_mem_nhds S.hchord_0)
    have h4 : ∀ᶠ δ in 𝓝 (0 : ℝ), ∀ t : Fin n, ∀ j : S.I, j ≠ S.i₁ → j ≠ S.i₂ →
        inner ℝ (dir2 (θ_of δ t)) (S.Q j 0 - S.Q S.i₂ 0) < 0 := by
      apply eventually_all.mpr; intro t
      apply eventually_all.mpr; intro j
      by_cases hj1 : j = S.i₁
      · exact Eventually.of_forall fun _ h => (h hj1).elim
      by_cases hj2 : j = S.i₂
      · exact Eventually.of_forall fun _ _ h => (h hj2).elim
      have hc : Continuous (fun x : E m => inner ℝ x (S.Q j 0 - S.Q S.i₂ 0)) := continuous_id.inner continuous_const
      exact ((hc.continuousAt.tendsto.comp (hdir2_cont.continuousAt.tendsto.comp (hθ_lim t))).eventually
        (gt_mem_nhds (S.hchord_lt j hj1 hj2))).mono fun _ h _ _ => h
    have h5 : ∀ᶠ δ in 𝓝 (0 : ℝ), inner ℝ (dir2 (θ_last δ)) (0 - S.Q S.i₂ 0) < 0 := by
      have hc : Continuous (fun x : E m => inner ℝ x (0 - S.Q S.i₂ 0)) := continuous_id.inner continuous_const
      exact (hc.continuousAt.tendsto.comp (hdir2_cont.continuousAt.tendsto.comp hθ_last_lim)).eventually
        (gt_mem_nhds hlast_0)
    have h6 : ∀ᶠ δ in 𝓝 (0 : ℝ), ∀ j : S.I, j ≠ S.i₂ →
        inner ℝ (dir2 (θ_last δ)) (S.Q j 0 - S.Q S.i₂ 0) < 0 := by
      apply eventually_all.mpr; intro j
      by_cases hj2 : j = S.i₂
      · exact Eventually.of_forall fun _ h => (h hj2).elim
      have hc : Continuous (fun x : E m => inner ℝ x (S.Q j 0 - S.Q S.i₂ 0)) := continuous_id.inner continuous_const
      exact ((hc.continuousAt.tendsto.comp (hdir2_cont.continuousAt.tendsto.comp hθ_last_lim)).eventually
        (gt_mem_nhds (hlast_lt j hj2))).mono fun _ h _ => h
    have hall := (h2.and (h3.and (h4.and (h5.and h6)))).filter_mono (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    exact (h1.and hall).mono fun _ h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩
  obtain ⟨δ, hδ_mem, hδ_lt, hγ_eucl, hθ_0, hθ_lt, hθlast_0, hθlast_lt⟩ :=
    ((eventually_mem_set.mpr self_mem_nhdsWithin).and hδ_ev).exists
  have hδ_pos : 0 < δ := hδ_mem
  let γ : Fin n → ℝ := γ_of δ
  let θ : Fin n → ℝ := θ_of δ
  let θL : ℝ := θ_last δ
  obtain ⟨c₀, c₁, c₂, hc_sum, hc_vec⟩ :=
    solve_subdiv_lengths (m := m) S.hα01 S.hα12 (by linarith [S.hα02, pi_pos]) γ
  let Q1 (ε : ℝ) : E m := S.Q S.i₀ 0 + (L₀ + ε * c₀) • left2 S.α₀
  let Q2 (ε : ℝ) : E m := Q1 ε + (L₁ + ε * c₁) • left2 S.α₁
  let P_pt (ε : ℝ) (k : ℕ) : E m :=
    Q2 ε + ε • ∑ j ∈ Finset.univ.filter (fun t : Fin n => t.val < k), left2 (γ j)
  have hQ1_eq (ε : ℝ) : Q1 ε = S.Q S.i₁ 0 + (ε * c₀) • left2 S.α₀ := by
    dsimp only [Q1]
    have h1 : S.Q S.i₁ 0 = S.Q S.i₀ 0 + L₀ • left2 S.α₀ := by rw [← hL0_eq]; abel
    rw [h1, add_smul, add_assoc]
  have hQ2_eq (ε : ℝ) : Q2 ε = S.Q S.i₂ 0 + (ε * c₀) • left2 S.α₀ + (ε * c₁) • left2 S.α₁ := by
    dsimp only [Q2]; rw [hQ1_eq]
    have h2 : S.Q S.i₂ 0 = S.Q S.i₁ 0 + L₁ • left2 S.α₁ := by rw [← hL1_eq]; abel
    rw [h2, add_smul]; abel
  have hQ1_lim : Tendsto Q1 (𝓝 0) (𝓝 (S.Q S.i₁ 0)) := by
    have hc : Continuous (fun ε : ℝ => S.Q S.i₁ 0 + (ε * c₀) • left2 S.α₀) := by fun_prop
    rw [show Q1 = fun ε => S.Q S.i₁ 0 + (ε * c₀) • left2 S.α₀ from funext hQ1_eq]
    simpa only [zero_mul, zero_smul, add_zero] using hc.tendsto 0
  have hP_lim (k : ℕ) : Tendsto (fun ε => P_pt ε k) (𝓝 0) (𝓝 (S.Q S.i₂ 0)) := by
    have hQ2_lim : Tendsto Q2 (𝓝 0) (𝓝 (S.Q S.i₂ 0)) := by
      have hc : Continuous (fun ε : ℝ => S.Q S.i₂ 0 + (ε * c₀) • left2 S.α₀ + (ε * c₁) • left2 S.α₁) := by fun_prop
      rw [show Q2 = fun ε => S.Q S.i₂ 0 + (ε * c₀) • left2 S.α₀ + (ε * c₁) • left2 S.α₁ from funext hQ2_eq]
      simpa only [zero_mul, zero_smul, add_zero] using hc.tendsto 0
    have hc2 : Tendsto (fun ε : ℝ => ε • ∑ j ∈ Finset.univ.filter (fun t : Fin n => t.val < k), left2 (γ j))
        (𝓝 0) (𝓝 (0 : E m)) := by
      have hc : Continuous (fun ε : ℝ => ε • ∑ j ∈ Finset.univ.filter (fun t : Fin n => t.val < k), left2 (m := m) (γ j)) := by fun_prop
      simpa only [zero_smul] using hc.tendsto 0
    simpa only [add_zero] using hQ2_lim.add hc2
  have h1_lt (j : S.I) (hj : j ≠ S.i₁) :
      inner ℝ (left2 S.α₀ - left2 S.α₁) (S.Q j 0 - S.Q S.i₁ 0) < 0 := by
    have hne : S.wallOf j ≠ S.wallOf S.i₁ := fun h => hj ((S.hwall_priv1 j).mp h)
    have h := S.hW_lt S.i₁ j hne
    rwa [S.hG1_grad, innerSL_apply_apply] at h
  have hε_ev : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      (0 < L₀ + ε * c₀) ∧ (0 < L₁ + ε * c₁) ∧ (0 < L₂ + ε * c₂) ∧
      (∀ w : S.W, w ≠ S.wallOf S.i₁ → w ≠ S.wallOf S.i₂ →
        S.G w (Q1 ε) < 0 ∧ ∀ k : Fin (n + 1), S.G w (P_pt ε k.val) < 0) ∧
      (∀ i : S.I, i ≠ S.i₁ → i ≠ S.i₂ →
        fderiv ℝ (S.G (S.wallOf i)) (S.Q i 0) (Q1 ε - S.Q i 0) < 0 ∧
        ∀ k : Fin (n + 1), fderiv ℝ (S.G (S.wallOf i)) (S.Q i 0) (P_pt ε k.val - S.Q i 0) < 0) ∧
      (inner ℝ (left2 S.α₀ - left2 S.α₁) (0 - Q1 ε) < 0) ∧
      (∀ k : Fin (n + 1), inner ℝ (left2 S.α₀ - left2 S.α₁) (P_pt ε k.val - Q1 ε) < 0) ∧
      (∀ j : S.I, j ≠ S.i₁ → inner ℝ (left2 S.α₀ - left2 S.α₁) (S.Q j 0 - Q1 ε) < 0) ∧
      (∀ t : Fin n, inner ℝ (dir2 (θ t)) (0 - P_pt ε t.val) < 0) ∧
      (∀ t : Fin n, ∀ j : S.I, j ≠ S.i₁ → j ≠ S.i₂ →
        inner ℝ (dir2 (θ t)) (S.Q j 0 - P_pt ε t.val) < 0) ∧
      (inner ℝ (dir2 θL) (0 - P_pt ε n) < 0) ∧
      (∀ j : S.I, j ≠ S.i₂ → inner ℝ (dir2 θL) (S.Q j 0 - P_pt ε n) < 0) := by
    have hL0_ev : ∀ᶠ ε in 𝓝 (0 : ℝ), 0 < L₀ + ε * c₀ :=
      (show Tendsto (fun ε : ℝ => L₀ + ε * c₀) (𝓝 0) (𝓝 L₀) by
        have hc : Continuous (fun ε : ℝ => L₀ + ε * c₀) := by fun_prop
        simpa only [zero_mul, add_zero] using hc.tendsto 0).eventually (lt_mem_nhds hL0_pos)
    have hL1_ev : ∀ᶠ ε in 𝓝 (0 : ℝ), 0 < L₁ + ε * c₁ :=
      (show Tendsto (fun ε : ℝ => L₁ + ε * c₁) (𝓝 0) (𝓝 L₁) by
        have hc : Continuous (fun ε : ℝ => L₁ + ε * c₁) := by fun_prop
        simpa only [zero_mul, add_zero] using hc.tendsto 0).eventually (lt_mem_nhds hL1_pos)
    have hL2_ev : ∀ᶠ ε in 𝓝 (0 : ℝ), 0 < L₂ + ε * c₂ :=
      (show Tendsto (fun ε : ℝ => L₂ + ε * c₂) (𝓝 0) (𝓝 L₂) by
        have hc : Continuous (fun ε : ℝ => L₂ + ε * c₂) := by fun_prop
        simpa only [zero_mul, add_zero] using hc.tendsto 0).eventually (lt_mem_nhds hL2_pos)
    have hWold_ev : ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ w : S.W, w ≠ S.wallOf S.i₁ → w ≠ S.wallOf S.i₂ →
        S.G w (Q1 ε) < 0 ∧ ∀ k : Fin (n + 1), S.G w (P_pt ε k.val) < 0 := by
      apply eventually_all.mpr; intro w
      by_cases hw1 : w = S.wallOf S.i₁
      · exact Eventually.of_forall fun _ h => (h hw1).elim
      by_cases hw2 : w = S.wallOf S.i₂
      · exact Eventually.of_forall fun _ _ h => (h hw2).elim
      have hcont := (S.hW_sm w).continuous
      have hq1 := (hcont.continuousAt.tendsto.comp hQ1_lim).eventually
        (gt_mem_nhds (S.hW_sep w S.i₁ (Ne.symm hw1)))
      have hp : ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ k : Fin (n + 1), S.G w (P_pt ε k.val) < 0 := by
        apply eventually_all.mpr; intro k
        exact (hcont.continuousAt.tendsto.comp (hP_lim k.val)).eventually
          (gt_mem_nhds (S.hW_sep w S.i₂ (Ne.symm hw2)))
      exact (hq1.and hp).mono fun _ h _ _ => h
    have hGold_ev : ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ i : S.I, i ≠ S.i₁ → i ≠ S.i₂ →
        fderiv ℝ (S.G (S.wallOf i)) (S.Q i 0) (Q1 ε - S.Q i 0) < 0 ∧
        ∀ k : Fin (n + 1), fderiv ℝ (S.G (S.wallOf i)) (S.Q i 0) (P_pt ε k.val - S.Q i 0) < 0 := by
      apply eventually_all.mpr; intro i
      by_cases hi1 : i = S.i₁
      · exact Eventually.of_forall fun _ h => (h hi1).elim
      by_cases hi2 : i = S.i₂
      · exact Eventually.of_forall fun _ _ h => (h hi2).elim
      have hne1 : S.wallOf S.i₁ ≠ S.wallOf i := fun h => hi1 ((S.hwall_priv1 i).mp h.symm)
      have hne2 : S.wallOf S.i₂ ≠ S.wallOf i := fun h => hi2 ((S.hwall_priv2 i).mp h.symm)
      have hLcont := (fderiv ℝ (S.G (S.wallOf i)) (S.Q i 0)).continuous
      have hq1 := (hLcont.continuousAt.tendsto.comp (hQ1_lim.sub tendsto_const_nhds)).eventually
        (gt_mem_nhds (S.hW_lt i S.i₁ hne1))
      have hp : ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ k : Fin (n + 1),
          fderiv ℝ (S.G (S.wallOf i)) (S.Q i 0) (P_pt ε k.val - S.Q i 0) < 0 := by
        apply eventually_all.mpr; intro k
        exact (hLcont.continuousAt.tendsto.comp ((hP_lim k.val).sub tendsto_const_nhds)).eventually
          (gt_mem_nhds (S.hW_lt i S.i₂ hne2))
      exact (hq1.and hp).mono fun _ h _ _ => h
    have hn1_cont : Continuous (fun v : E m => inner ℝ (left2 S.α₀ - left2 S.α₁) v) :=
      continuous_const.inner continuous_id
    have hN1_0 : ∀ᶠ ε in 𝓝 (0 : ℝ), inner ℝ (left2 S.α₀ - left2 S.α₁) (0 - Q1 ε) < 0 :=
      (hn1_cont.continuousAt.tendsto.comp (tendsto_const_nhds.sub hQ1_lim)).eventually (gt_mem_nhds S.hG1_0)
    have hN1_P : ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ k : Fin (n + 1),
        inner ℝ (left2 S.α₀ - left2 S.α₁) (P_pt ε k.val - Q1 ε) < 0 := by
      apply eventually_all.mpr; intro k
      exact (hn1_cont.continuousAt.tendsto.comp ((hP_lim k.val).sub hQ1_lim)).eventually
        (gt_mem_nhds (h1_lt S.i₂ S.h12_ne.symm))
    have hN1_Q : ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ j : S.I, j ≠ S.i₁ →
        inner ℝ (left2 S.α₀ - left2 S.α₁) (S.Q j 0 - Q1 ε) < 0 := by
      apply eventually_all.mpr; intro j
      by_cases hj : j = S.i₁
      · exact Eventually.of_forall fun _ h => (h hj).elim
      exact ((hn1_cont.continuousAt.tendsto.comp (tendsto_const_nhds.sub hQ1_lim)).eventually
        (gt_mem_nhds (h1_lt j hj))).mono fun _ h _ => h
    have hNt_0 : ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ t : Fin n, inner ℝ (dir2 (θ t)) (0 - P_pt ε t.val) < 0 := by
      apply eventually_all.mpr; intro t
      have hc : Continuous (fun v : E m => inner ℝ (dir2 (θ t)) v) := continuous_const.inner continuous_id
      exact (hc.continuousAt.tendsto.comp (tendsto_const_nhds.sub (hP_lim t.val))).eventually
        (gt_mem_nhds (hθ_0 t))
    have hNt_Q : ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ t : Fin n, ∀ j : S.I, j ≠ S.i₁ → j ≠ S.i₂ →
        inner ℝ (dir2 (θ t)) (S.Q j 0 - P_pt ε t.val) < 0 := by
      apply eventually_all.mpr; intro t
      apply eventually_all.mpr; intro j
      by_cases hj1 : j = S.i₁
      · exact Eventually.of_forall fun _ h => (h hj1).elim
      by_cases hj2 : j = S.i₂
      · exact Eventually.of_forall fun _ _ h => (h hj2).elim
      have hc : Continuous (fun v : E m => inner ℝ (dir2 (θ t)) v) := continuous_const.inner continuous_id
      exact ((hc.continuousAt.tendsto.comp (tendsto_const_nhds.sub (hP_lim t.val))).eventually
        (gt_mem_nhds (hθ_lt t j hj1 hj2))).mono fun _ h _ _ => h
    have hnL_cont : Continuous (fun v : E m => inner ℝ (dir2 θL) v) :=
      continuous_const.inner continuous_id
    have hNL_0 : ∀ᶠ ε in 𝓝 (0 : ℝ), inner ℝ (dir2 θL) (0 - P_pt ε n) < 0 :=
      (hnL_cont.continuousAt.tendsto.comp (tendsto_const_nhds.sub (hP_lim n))).eventually
        (gt_mem_nhds hθlast_0)
    have hNL_Q : ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ j : S.I, j ≠ S.i₂ →
        inner ℝ (dir2 θL) (S.Q j 0 - P_pt ε n) < 0 := by
      apply eventually_all.mpr; intro j
      by_cases hj : j = S.i₂
      · exact Eventually.of_forall fun _ h => (h hj).elim
      exact ((hnL_cont.continuousAt.tendsto.comp (tendsto_const_nhds.sub (hP_lim n))).eventually
        (gt_mem_nhds (hθlast_lt j hj))).mono fun _ h _ => h
    have hall := hL0_ev.and (hL1_ev.and (hL2_ev.and (hWold_ev.and (hGold_ev.and (hN1_0.and
      (hN1_P.and (hN1_Q.and (hNt_0.and (hNt_Q.and (hNL_0.and hNL_Q))))))))))
    exact (hall.filter_mono nhdsWithin_le_nhds).mono fun _ h =>
      ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1,
       h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1,
       h.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2⟩
  obtain ⟨ε, hε_mem, hL0', hL1', hL2', hWold, hGold, hN1_0, hN1_P, hN1_Q, hNt_0, hNt_Q, hNL_0, hNL_Q⟩ :=
    ((eventually_mem_set.mpr self_mem_nhdsWithin).and hε_ev).exists
  exact ⟨⟨hr, L₀, L₁, L₂, hL0_pos, hL1_pos, hL2_pos, hL0_eq, hL1_eq, hL2_eq,
    δ, hδ_pos, hδ_lt, c₀, c₁, c₂, hc_sum, hc_vec, ε, hε_mem, hL0', hL1', hL2',
    hγ_eucl, hWold, hGold, hN1_0, hN1_P, hN1_Q, hNt_0, hNt_Q, hNL_0, hNL_Q⟩⟩

variable (P : SubdivPack S r)

abbrev n (_ : SubdivPack S r) : ℕ := 2 * r
lemma hn : 0 < P.n := by have := P.hr; dsimp only [n]; omega

abbrev I' (_ : SubdivPack S r) : Type := S.I ⊕ Fin (2 * r)
abbrev W' (_ : SubdivPack S r) : Type := S.W ⊕ Fin (2 * r)
def σ' : Equiv.Perm P.I' := splicePerm S.σ S.i₁ P.hn

def γ (t : Fin (2 * r)) : ℝ := S.α₁ + ((t.val + 1 : ℝ) / ((2 * r + 1 : ℕ) : ℝ)) * P.δ

def θ (t : Fin (2 * r)) : ℝ :=
  if _h : t.val = 0 then (S.α₁ + P.γ t) / 2
  else (P.γ ⟨t.val - 1, by omega⟩ + P.γ t) / 2

def θL : ℝ := (P.γ ⟨2 * r - 1, by have := P.hr; omega⟩ + S.α₂) / 2

def Q1 : E m := S.Q S.i₀ 0 + (P.L₀ + P.ε * P.c₀) • left2 S.α₀
def Q2 : E m := P.Q1 + (P.L₁ + P.ε * P.c₁) • left2 S.α₁
def P_pt (k : ℕ) : E m :=
  P.Q2 + P.ε • ∑ j ∈ Finset.univ.filter (fun t : Fin (2 * r) => t.val < k), left2 (P.γ j)

def label' : P.I' × K m → Circular.J m := fun rk =>
  match rk.1 with | .inl i => S.label (i, rk.2) | .inr _ => S.label (S.i₁, rk.2)

def iv' : P.I' × K m → S.L := fun rk =>
  match rk.1 with | .inl i => S.iv (i, rk.2) | .inr _ => S.iv (S.i₁, rk.2)

def W_new (t : Fin (2 * r)) : Fin m → E m := fun k =>
  if k.val = 0 then (((-1 : ℝ) ^ (t.val + 1)) * S.sgn₁) • dir2 (P.γ t) else S.W₁ k

def w' : P.I' → U m → E m := fun x =>
  match x with | .inl i => S.w i | .inr t => sphChart (left2 (P.γ t)) (P.W_new t)

def v' : P.I' → E m := fun x =>
  match x with | .inl i => S.v i | .inr t => left2 (P.γ t)

def Q' : P.I' → Circular.Param m → E m := fun x a =>
  match x with
  | .inl i => if i = S.i₁ then P.Q1 else if i = S.i₂ then P.P_pt (2 * r) else S.Q i a
  | .inr t => P.P_pt t.val

def wallOf' : P.I' → P.W' := fun x =>
  match x with | .inl i => .inl (S.wallOf i) | .inr t => .inr t

def G' : P.W' → E m → ℝ := fun w y =>
  match w with
  | .inl w0 =>
    if w0 = S.wallOf S.i₁ then inner ℝ (left2 S.α₀ - left2 S.α₁) (y - P.Q1)
    else if w0 = S.wallOf S.i₂ then inner ℝ (dir2 P.θL) (y - P.P_pt (2 * r))
    else S.G w0 y
  | .inr t => inner ℝ (dir2 (P.θ t)) (y - P.P_pt t.val)

def B' : P.I' → Submodule ℝ (E m) := fun x =>
  match x with
  | .inl i => if i = S.i₂ then LinearMap.ker (innerSL ℝ (dir2 P.θL)).toLinearMap else S.B i
  | .inr t => LinearMap.ker (innerSL ℝ (dir2 (P.θ t))).toLinearMap

-- Basic angle & point lemmas
lemma γ_gt (t : Fin (2 * r)) : S.α₁ < P.γ t := by
  dsimp only [γ]; have hδ := P.hδ_pos
  have hpos : (0 : ℝ) < ((t.val + 1 : ℝ) / ((2 * r + 1 : ℕ) : ℝ)) * P.δ := by positivity
  linarith

lemma γ_lt (t : Fin (2 * r)) : P.γ t < S.α₂ := by
  dsimp only [γ]; have hδ := P.hδ_pos; have hlt := P.hδ_lt
  have hlt1 : (t.val + 1 : ℝ) / ((2 * r + 1 : ℕ) : ℝ) < 1 := by
    rw [div_lt_one (by positivity)]
    have := t.isLt
    exact_mod_cast (show t.val + 1 < 2 * r + 1 by omega)
  nlinarith

lemma γ_strict {t₁ t₂ : Fin (2 * r)} (hlt : t₁.val < t₂.val) : P.γ t₁ < P.γ t₂ := by
  dsimp only [γ]; have hδ := P.hδ_pos
  have h1 : (t₁.val + 1 : ℝ) < (t₂.val + 1 : ℝ) := by exact_mod_cast (show t₁.val + 1 < t₂.val + 1 by omega)
  have hdiv : (t₁.val + 1 : ℝ) / ((2 * r + 1 : ℕ) : ℝ) < (t₂.val + 1 : ℝ) / ((2 * r + 1 : ℕ) : ℝ) :=
    div_lt_div_of_pos_right h1 (by positivity)
  nlinarith

lemma θ_bounds (t : Fin (2 * r)) :
    (if _h : t.val = 0 then S.α₁ else P.γ ⟨t.val - 1, by omega⟩) < P.θ t ∧ P.θ t < P.γ t := by
  dsimp only [θ]
  split_ifs with ht
  · exact ⟨by linarith [P.γ_gt t], by linarith [P.γ_gt t]⟩
  · have hst := P.γ_strict (t₁ := ⟨t.val - 1, by omega⟩) (t₂ := t) (by dsimp only; omega)
    exact ⟨by linarith, by linarith⟩

lemma θ_gt_α₁ (t : Fin (2 * r)) : S.α₁ < P.θ t := by
  have h := (P.θ_bounds t).1
  split_ifs at h with ht
  · exact h
  · exact lt_trans (P.γ_gt ⟨t.val - 1, by omega⟩) h

lemma θ_lt_α₂ (t : Fin (2 * r)) : P.θ t < S.α₂ := lt_trans (P.θ_bounds t).2 (P.γ_lt t)

lemma θL_gt : P.γ ⟨2 * r - 1, by have := P.hr; omega⟩ < P.θL := by
  dsimp only [θL]; linarith [P.γ_lt ⟨2 * r - 1, by have := P.hr; omega⟩]

lemma θL_lt : P.θL < S.α₂ := by
  dsimp only [θL]; linarith [P.γ_lt ⟨2 * r - 1, by have := P.hr; omega⟩]

lemma Q1_eq : P.Q1 = S.Q S.i₁ 0 + (P.ε * P.c₀) • left2 S.α₀ := by
  dsimp only [Q1]
  have h1 : S.Q S.i₁ 0 = S.Q S.i₀ 0 + P.L₀ • left2 S.α₀ := by rw [← P.hL0_eq]; abel
  rw [h1, add_smul, add_assoc]

lemma Q2_eq : P.Q2 = S.Q S.i₂ 0 + (P.ε * P.c₀) • left2 S.α₀ + (P.ε * P.c₁) • left2 S.α₁ := by
  dsimp only [Q2]; rw [P.Q1_eq]
  have h2 : S.Q S.i₂ 0 = S.Q S.i₁ 0 + P.L₁ • left2 S.α₁ := by rw [← P.hL1_eq]; abel
  rw [h2, add_smul]; abel

lemma P_pt_zero : P.P_pt 0 = P.Q2 := by
  dsimp only [P_pt]
  have : Finset.univ.filter (fun t : Fin (2 * r) => t.val < 0) = ∅ := by ext t; simp
  rw [this, Finset.sum_empty, smul_zero, add_zero]

lemma P_pt_step (t : Fin (2 * r)) : P.P_pt (t.val + 1) - P.P_pt t.val = P.ε • left2 (P.γ t) := by
  dsimp only [P_pt]
  have hfilt : Finset.univ.filter (fun j : Fin (2 * r) => j.val < t.val + 1) =
      insert t (Finset.univ.filter (fun j : Fin (2 * r) => j.val < t.val)) := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    constructor
    · intro hlt; by_cases he : j.val = t.val
      · exact Or.inl (Fin.ext he)
      · exact Or.inr (by omega)
    · rintro (rfl | hlt) <;> omega
  have hnotmem : t ∉ Finset.univ.filter (fun j : Fin (2 * r) => j.val < t.val) := by simp
  rw [hfilt, Finset.sum_insert hnotmem, smul_add]; abel

lemma P_pt_last_to_i3 : S.Q (S.σ S.i₂) 0 - P.P_pt (2 * r) = (P.L₂ + P.ε * P.c₂) • left2 S.α₂ := by
  dsimp only [P_pt]
  have hfilt : Finset.univ.filter (fun j : Fin (2 * r) => j.val < 2 * r) = Finset.univ := by ext j; simp
  rw [hfilt, P.Q2_eq]
  have h3 : S.Q (S.σ S.i₂) 0 = S.Q S.i₂ 0 + P.L₂ • left2 S.α₂ := by rw [← P.hL2_eq]; abel
  have hvec : P.ε • (P.c₀ • left2 (m := m) S.α₀ + P.c₁ • left2 S.α₁ + P.c₂ • left2 S.α₂) =
      -(P.ε • ∑ t : Fin (2 * r), left2 (P.γ t)) := by rw [P.hc_vec, smul_neg]; rfl
  rw [h3, add_smul]
  rw [smul_add, smul_add, smul_smul, smul_smul, smul_smul] at hvec
  have hsub : (S.Q S.i₂ 0 + P.L₂ • left2 S.α₂) -
      (S.Q S.i₂ 0 + (P.ε * P.c₀) • left2 S.α₀ + (P.ε * P.c₁) • left2 S.α₁ +
        P.ε • ∑ t : Fin (2 * r), left2 (P.γ t)) =
      P.L₂ • left2 S.α₂ - ((P.ε * P.c₀) • left2 S.α₀ + (P.ε * P.c₁) • left2 S.α₁ +
        P.ε • ∑ t : Fin (2 * r), left2 (P.γ t)) := by abel
  rw [hsub]
  have h2 : (P.ε * P.c₀) • left2 (m := m) S.α₀ + (P.ε * P.c₁) • left2 S.α₁ +
      P.ε • ∑ t : Fin (2 * r), left2 (P.γ t) = -((P.ε * P.c₂) • left2 S.α₂) := by
    have := congrArg (fun v => v + P.ε • ∑ t : Fin (2 * r), left2 (m := m) (P.γ t) - (P.ε * P.c₂) • left2 S.α₂) hvec
    calc (P.ε * P.c₀) • left2 (m := m) S.α₀ + (P.ε * P.c₁) • left2 S.α₁ + P.ε • ∑ t : Fin (2 * r), left2 (P.γ t)
        = (P.ε * P.c₀) • left2 S.α₀ + (P.ε * P.c₁) • left2 S.α₁ + (P.ε * P.c₂) • left2 S.α₂ +
            P.ε • ∑ t : Fin (2 * r), left2 (P.γ t) - (P.ε * P.c₂) • left2 S.α₂ := by abel
      _ = -(P.ε • ∑ t : Fin (2 * r), left2 (P.γ t)) + P.ε • ∑ t : Fin (2 * r), left2 (P.γ t) - (P.ε * P.c₂) • left2 S.α₂ := this
      _ = -((P.ε * P.c₂) • left2 S.α₂) := by abel
  rw [h2, sub_neg_eq_add]

lemma P_pt_diff_lt (k₁ k₂ : ℕ) (hk : k₁ < k₂) :
    P.P_pt k₂ - P.P_pt k₁ =
      P.ε • ∑ j ∈ Finset.univ.filter (fun t : Fin (2 * r) => k₁ ≤ t.val ∧ t.val < k₂), left2 (P.γ j) := by
  unfold P_pt
  have hsub : Finset.univ.filter (fun t : Fin (2 * r) => t.val < k₁) ⊆
      Finset.univ.filter (fun t : Fin (2 * r) => t.val < k₂) := by
    intro t ht; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢; omega
  have hsdiff : (Finset.univ.filter (fun t : Fin (2 * r) => t.val < k₂)) \
      (Finset.univ.filter (fun t : Fin (2 * r) => t.val < k₁)) =
      Finset.univ.filter (fun t : Fin (2 * r) => k₁ ≤ t.val ∧ t.val < k₂) := by
    ext t; simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and]; omega
  rw [show P.Q2 + P.ε • ∑ j ∈ Finset.univ.filter (fun t : Fin (2 * r) => t.val < k₂), left2 (P.γ j) -
        (P.Q2 + P.ε • ∑ j ∈ Finset.univ.filter (fun t : Fin (2 * r) => t.val < k₁), left2 (P.γ j)) =
        P.ε • ((∑ j ∈ Finset.univ.filter (fun t : Fin (2 * r) => t.val < k₂), left2 (P.γ j)) -
          (∑ j ∈ Finset.univ.filter (fun t : Fin (2 * r) => t.val < k₁), left2 (P.γ j))) by module]
  rw [← Finset.sum_sdiff_eq_sub hsub, hsdiff]

lemma sum_neg_of_lt_ang (φ : ℝ) (hφ_hi : φ < S.α₂) (k₁ k₂ : ℕ) (hk : k₁ < k₂) (hk2 : k₂ ≤ 2 * r)
    (hupper : ∀ t : Fin (2 * r), k₁ ≤ t.val → t.val < k₂ → P.γ t < φ) :
    inner ℝ (dir2 (m := m) φ) (P.P_pt k₁ - P.P_pt k₂) < 0 := by
  have hε := P.hε_pos
  rw [show P.P_pt k₁ - P.P_pt k₂ = -(P.P_pt k₂ - P.P_pt k₁) by abel, P.P_pt_diff_lt k₁ k₂ hk,
    inner_neg_right, inner_smul_right, inner_sum]
  have hne : (Finset.univ.filter (fun t : Fin (2 * r) => k₁ ≤ t.val ∧ t.val < k₂)).Nonempty :=
    ⟨⟨k₁, by omega⟩, by simp [hk]⟩
  have hpos : 0 < ∑ t ∈ Finset.univ.filter (fun t : Fin (2 * r) => k₁ ≤ t.val ∧ t.val < k₂),
      inner ℝ (dir2 (m := m) φ) (left2 (P.γ t)) := by
    apply Finset.sum_pos (fun t ht => ?_) hne
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
    rw [dir2_left2]
    exact sin_pos_of_pos_of_lt_pi (by linarith [hupper t ht.1 ht.2])
      (by linarith [P.γ_gt t, hφ_hi, S.hα01, S.hα02])
  nlinarith

lemma sum_neg_of_gt_ang (φ : ℝ) (hφ_lo : S.α₁ < φ) (k₁ k₂ : ℕ) (hk : k₁ < k₂) (hk2 : k₂ ≤ 2 * r)
    (hlower : ∀ t : Fin (2 * r), k₁ ≤ t.val → t.val < k₂ → φ < P.γ t) :
    inner ℝ (dir2 (m := m) φ) (P.P_pt k₂ - P.P_pt k₁) < 0 := by
  have hε := P.hε_pos
  rw [P.P_pt_diff_lt k₁ k₂ hk, inner_smul_right, inner_sum]
  have hne : (Finset.univ.filter (fun t : Fin (2 * r) => k₁ ≤ t.val ∧ t.val < k₂)).Nonempty :=
    ⟨⟨k₁, by omega⟩, by simp [hk]⟩
  have hneg : ∑ t ∈ Finset.univ.filter (fun t : Fin (2 * r) => k₁ ≤ t.val ∧ t.val < k₂),
      inner ℝ (dir2 (m := m) φ) (left2 (P.γ t)) < 0 := by
    apply Finset.sum_neg (fun t ht => ?_) hne
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
    rw [dir2_left2, show φ - P.γ t = -(P.γ t - φ) by ring, sin_neg]
    have : 0 < sin (P.γ t - φ) := sin_pos_of_pos_of_lt_pi (by linarith [hlower t ht.1 ht.2])
      (by linarith [P.γ_lt t, hφ_lo, S.hα01, S.hα02])
    linarith
  nlinarith

lemma Q1_neg_on_dir (φ : ℝ) (hφ_lo : S.α₁ < φ) (hφ_hi : φ < S.α₂)
    (k : ℕ) (hk : k ≤ 2 * r) (hupper : ∀ t : Fin (2 * r), t.val < k → P.γ t < φ) :
    inner ℝ (dir2 φ) (P.Q1 - P.P_pt k) < 0 := by
  have hsplit : P.Q1 - P.P_pt k = (P.Q1 - P.P_pt 0) + (P.P_pt 0 - P.P_pt k) := by abel
  rw [hsplit, inner_add_right]
  have hfirst : inner ℝ (dir2 φ) (P.Q1 - P.P_pt 0) < 0 := by
    rw [P.P_pt_zero, show P.Q1 - P.Q2 = -((P.L₁ + P.ε * P.c₁) • left2 S.α₁) by dsimp only [Q2]; abel,
      inner_neg_right, inner_smul_right, dir2_left2]
    have hs : 0 < sin (φ - S.α₁) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [S.hα01, S.hα02])
    nlinarith [P.hL1']
  by_cases hk0 : k = 0
  · subst hk0; rw [sub_self, inner_zero_right, add_zero]; exact hfirst
  · have hsec := P.sum_neg_of_lt_ang φ hφ_hi 0 k (by omega) hk (fun t _ ht => hupper t ht)
    linarith

-- Frame transport and flat-wall difference laws
lemma W_new_ortho (t : Fin (2 * r)) : OrthoFrame (left2 (P.γ t)) (P.W_new t) := by
  refine ⟨left2_norm_sq (P.γ t), fun k => ?_, fun k l => ?_⟩
  · dsimp only [W_new]
    by_cases hk : k.val = 0
    · rw [ite_eq_left hk, inner_smul_right, real_inner_comm (dir2 (P.γ t)) (left2 (P.γ t)),
        dir2_left2, sub_self, sin_zero, mul_zero]
    · rw [ite_eq_right hk]
      have ho := S.hW₁_orth k hk
      unfold left2
      rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, ho.1, ho.2]; ring
  · dsimp only [W_new]
    by_cases hk : k.val = 0 <;> by_cases hl : l.val = 0
    · have hkl : k = l := Fin.ext (by omega)
      rw [ite_eq_left hk, ite_eq_left hl, ite_eq_left hkl,
        real_inner_smul_left, inner_smul_right, dir2_norm_sq]
      have h1 : ((-1 : ℝ) ^ (t.val + 1)) ^ 2 = 1 := by
        rw [← pow_mul, mul_comm, pow_mul]; norm_num
      nlinarith [S.hsgn₁]
    · have hkl : k ≠ l := fun h => hl (by rw [← h]; exact hk)
      rw [ite_eq_left hk, ite_eq_right hl, ite_eq_right hkl, real_inner_smul_left]
      have ho := S.hW₁_orth l hl
      unfold dir2
      rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, ho.1, ho.2]; ring
    · have hkl : k ≠ l := fun h => hk (by rw [h]; exact hl)
      rw [ite_eq_right hk, ite_eq_left hl, ite_eq_right hkl, inner_smul_right]
      have ho := S.hW₁_orth k hk
      unfold dir2
      rw [inner_add_right, inner_smul_right, inner_smul_right,
        real_inner_comm (e0 (m := m)) (S.W₁ k), ho.1, real_inner_comm (e1 (m := m)) (S.W₁ k), ho.2]; ring
    · rw [ite_eq_right hk, ite_eq_right hl]
      exact S.hW₁_ortho.hW k l

lemma refl_0 : (fun k => V3.refl (left2 S.α₁) (left2 (P.γ ⟨0, P.hn⟩)) (S.W₁ k)) = P.W_new ⟨0, P.hn⟩ := by
  funext k; dsimp only [W_new]
  by_cases hk : k.val = 0
  · have hk0 : k = ⟨0, NeZero.pos m⟩ := Fin.ext hk
    rw [ite_eq_left hk, hk0, S.hW₁_0, V3.refl_smul,
      refl_left2_dir2 (cos_ne_one_of_lt_pi (P.γ_gt ⟨0, P.hn⟩) (by linarith [P.γ_lt ⟨0, P.hn⟩, S.hα01, S.hα02]))]
    simp [smul_neg, neg_smul]
  · rw [ite_eq_right hk]
    have ho := S.hW₁_orth k hk; exact refl_left2_orth ho.1 ho.2

lemma refl_step (t : Fin (2 * r)) (ht : t.val + 1 < 2 * r) :
    (fun k => V3.refl (left2 (P.γ t)) (left2 (P.γ ⟨t.val + 1, ht⟩)) (P.W_new t k)) = P.W_new ⟨t.val + 1, ht⟩ := by
  funext k; dsimp only [W_new]
  by_cases hk : k.val = 0
  · rw [ite_eq_left hk, ite_eq_left hk, V3.refl_smul,
      refl_left2_dir2 (cos_ne_one_of_lt_pi (P.γ_strict (by dsimp only; omega))
        (by linarith [P.γ_gt t, P.γ_lt ⟨t.val + 1, ht⟩, S.hα01, S.hα02]))]
    rw [smul_neg, ← neg_smul]
    congr 1; rw [pow_succ]; ring
  · rw [ite_eq_right hk, ite_eq_right hk]
    have ho := S.hW₁_orth k hk; exact refl_left2_orth ho.1 ho.2

lemma refl_last :
    (fun k => V3.refl (left2 (P.γ ⟨2 * r - 1, by have := P.hr; omega⟩)) (left2 S.α₂)
      (P.W_new ⟨2 * r - 1, by have := P.hr; omega⟩ k)) =
    (fun k => V3.refl (left2 S.α₁) (left2 S.α₂) (S.W₁ k)) := by
  funext k; dsimp only [W_new]
  by_cases hk : k.val = 0
  · have hk0 : k = ⟨0, NeZero.pos m⟩ := Fin.ext hk
    rw [ite_eq_left hk, hk0, S.hW₁_0, V3.refl_smul, V3.refl_smul,
      refl_left2_dir2 (cos_ne_one_of_lt_pi (P.γ_lt ⟨2 * r - 1, by have := P.hr; omega⟩)
        (by linarith [P.γ_gt ⟨2 * r - 1, by have := P.hr; omega⟩, S.hα01, S.hα02])),
      refl_left2_dir2 (cos_ne_one_of_lt_pi S.hα12 (by linarith [S.hα01, S.hα02]))]
    have heven : (-1 : ℝ) ^ ((2 * r - 1) + 1) = 1 := by
      have hsub : 2 * r - 1 + 1 = 2 * r := by have := P.hr; omega
      rw [hsub, pow_mul]; norm_num
    rw [heven, one_mul]
  · rw [ite_eq_right hk]
    have ho := S.hW₁_orth k hk
    rw [refl_left2_orth ho.1 ho.2, refl_left2_orth ho.1 ho.2]

lemma flat_i1 (u : U m) : ∃ c : ℝ, P.w' (.inl S.i₀) u - P.w' (.inl S.i₁) u = c • (left2 S.α₀ - left2 S.α₁) := by
  dsimp only [w']; rw [S.hw0, S.hw1]
  have hrefl_sym : (fun k => V3.refl (left2 (m := m) S.α₀) (left2 S.α₁)
      (V3.refl (left2 S.α₁) (left2 S.α₀) (S.W₁ k))) = S.W₁ := by
    funext k
    have hne : left2 (m := m) S.α₁ ≠ left2 S.α₀ := fun h => by
      have := congrArg (inner ℝ (left2 (m := m) S.α₁)) h
      rw [left2_norm_sq, left2_inner] at this
      exact (cos_ne_one_of_lt_pi S.hα01 (by linarith [S.hα12, S.hα02])) this.symm
    rw [refl_comm_axes, refl_self_inv hne]
  obtain ⟨c, hc⟩ := sphChart_flat (v1 := left2 S.α₀) (v2 := left2 S.α₁)
    (W1 := fun k => V3.refl (left2 S.α₁) (left2 S.α₀) (S.W₁ k)) u
  rw [hrefl_sym] at hc
  exact ⟨c, hc⟩

lemma flat_inr (t : Fin (2 * r)) (u : U m) :
    ∃ c : ℝ, P.w' (P.σ'.symm (.inr t)) u - P.w' (.inr t) u = c • dir2 (P.θ t) := by
  by_cases ht : t.val = 0
  · have ht0 : t = ⟨0, P.hn⟩ := Fin.ext ht
    have hprev : P.σ'.symm (.inr t) = .inl S.i₁ := by
      change spliceInv S.σ S.i₁ P.hn (.inr t) = .inl S.i₁
      dsimp only [spliceInv]; rw [dite_eq_right (by omega)]
    rw [hprev, ht0]
    dsimp only [w']; rw [S.hw1, ← P.refl_0]
    obtain ⟨c, hc⟩ := sphChart_flat (v1 := left2 S.α₁) (v2 := left2 (P.γ ⟨0, P.hn⟩)) (W1 := S.W₁) u
    rw [left2_sub_eq_dir2, smul_smul] at hc
    have hθ0 : P.θ ⟨0, P.hn⟩ = (S.α₁ + P.γ ⟨0, P.hn⟩) / 2 := by dsimp only [θ]; simp
    rw [hθ0]
    exact ⟨c * (2 * sin ((P.γ ⟨0, P.hn⟩ - S.α₁) / 2)), hc⟩
  · have htl : t.val < 2 * r := t.isLt
    have hprev : P.σ'.symm (.inr t) = .inr ⟨t.val - 1, by omega⟩ := by
      change spliceInv S.σ S.i₁ P.hn (.inr t) = .inr ⟨t.val - 1, by dsimp only [n]; omega⟩
      dsimp only [spliceInv]; rw [dite_eq_left (by omega)]
    rw [hprev]; dsimp only [w']
    have hlt' : (⟨t.val - 1, by omega⟩ : Fin (2 * r)).val + 1 < 2 * r := by
      have := t.isLt; dsimp only; omega
    have hstep := P.refl_step ⟨t.val - 1, by omega⟩ hlt'
    have hteq : (⟨(⟨t.val - 1, by omega⟩ : Fin (2 * r)).val + 1, hlt'⟩ : Fin (2 * r)) = t :=
      Fin.ext (by dsimp only; omega)
    rw [hteq] at hstep
    rw [← hstep]
    obtain ⟨c, hc⟩ := sphChart_flat (v1 := left2 (P.γ ⟨t.val - 1, by omega⟩)) (v2 := left2 (P.γ t))
      (W1 := P.W_new ⟨t.val - 1, by omega⟩) u
    rw [left2_sub_eq_dir2, smul_smul] at hc
    have hθt : P.θ t = (P.γ ⟨t.val - 1, by omega⟩ + P.γ t) / 2 := by
      dsimp only [θ]; rw [dite_eq_right ht]
    rw [hθt]
    exact ⟨c * (2 * sin ((P.γ t - P.γ ⟨t.val - 1, by omega⟩) / 2)), hc⟩

lemma flat_i2 (u : U m) : ∃ c : ℝ, P.w' (P.σ'.symm (.inl S.i₂)) u - P.w' (.inl S.i₂) u = c • dir2 P.θL := by
  have hprev : P.σ'.symm (.inl S.i₂) = .inr ⟨2 * r - 1, Nat.sub_lt P.hn Nat.one_pos⟩ := by
    change spliceInv S.σ S.i₁ P.hn (.inl S.i₂) = .inr ⟨2 * r - 1, Nat.sub_lt P.hn Nat.one_pos⟩
    dsimp only [spliceInv]; rw [ite_eq_left S.hσ1.symm]
  rw [hprev]; dsimp only [w']; rw [S.hw2, ← P.refl_last]
  obtain ⟨c, hc⟩ := sphChart_flat
    (v1 := left2 (P.γ ⟨2 * r - 1, by have := P.hr; omega⟩)) (v2 := left2 S.α₂)
    (W1 := P.W_new ⟨2 * r - 1, by have := P.hr; omega⟩) u
  rw [left2_sub_eq_dir2, smul_smul] at hc
  exact ⟨c * (2 * sin ((S.α₂ - P.γ ⟨2 * r - 1, by have := P.hr; omega⟩) / 2)), hc⟩

-- Wall properties
omit [NeZero m] in
lemma G'_fderiv_lin (v0 p0 y : E m) :
    fderiv ℝ (fun z : E m => inner ℝ v0 (z - p0)) y = innerSL ℝ v0 := by
  have h1 := (innerSL ℝ v0).hasFDerivAt.comp y ((hasFDerivAt_id y).sub_const p0)
  rw [ContinuousLinearMap.comp_id] at h1
  exact h1.fderiv

lemma W'_sm : ∀ w : P.W', ContDiff ℝ ∞ (P.G' w) := by
  rintro (w0 | t)
  · unfold G'; dsimp only
    split_ifs
    · exact (innerSL ℝ (left2 S.α₀ - left2 S.α₁)).contDiff.comp (contDiff_id.sub contDiff_const)
    · exact (innerSL ℝ (dir2 P.θL)).contDiff.comp (contDiff_id.sub contDiff_const)
    · exact S.hW_sm w0
  · exact (innerSL ℝ (dir2 (P.θ t))).contDiff.comp (contDiff_id.sub contDiff_const)

lemma W'_conv : ∀ w : P.W', ConvexOn ℝ univ (P.G' w) := by
  have hlin (v0 p0 : E m) : ConvexOn ℝ univ (fun y : E m => inner ℝ v0 (y - p0)) := by
    refine ⟨convex_univ, fun x _ y _ a b _ _ hab => ?_⟩
    dsimp only
    have hxy : a • x + b • y - p0 = a • (x - p0) + b • (y - p0) := by
      calc a • x + b • y - p0 = a • x + b • y - (a + b) • p0 := by rw [hab, one_smul]
        _ = a • (x - p0) + b • (y - p0) := by module
    rw [hxy, inner_add_right, inner_smul_right, inner_smul_right]; simp
  rintro (w0 | t)
  · unfold G'; dsimp only; split_ifs <;> [exact hlin _ _; exact hlin _ _; exact S.hW_conv w0]
  · exact hlin _ _

lemma W'_0 : ∀ w : P.W', P.G' w 0 < 0 := by
  rintro (w0 | t)
  · dsimp only [G']
    split_ifs with h1 h2
    · exact P.hN1_0
    · exact P.hNL_0
    · exact S.hW_0 w0
  · exact P.hNt_0 t

lemma W'_sep : ∀ w : P.W', ∀ x : P.I', P.wallOf' x ≠ w → P.G' w (P.Q' x 0) < 0 := by
  rintro (w0 | t) (j | s) hne
  · dsimp only [G', Q']
    by_cases hw1 : w0 = S.wallOf S.i₁
    · rw [ite_eq_left hw1]
      have hj1 : j ≠ S.i₁ := fun h => hne (by simp [wallOf', h, hw1])
      rw [ite_eq_right hj1]
      by_cases hj2 : j = S.i₂
      · rw [ite_eq_left hj2]; exact P.hN1_P ⟨2 * r, by omega⟩
      · rw [ite_eq_right hj2]; exact P.hN1_Q j hj1
    · rw [ite_eq_right hw1]
      by_cases hw2 : w0 = S.wallOf S.i₂
      · rw [ite_eq_left hw2]
        have hj2 : j ≠ S.i₂ := fun h => hne (by simp [wallOf', h, hw2])
        by_cases hj1 : j = S.i₁
        · rw [ite_eq_left hj1]
          exact P.Q1_neg_on_dir P.θL (lt_trans (P.γ_gt ⟨2 * r - 1, by have := P.hr; omega⟩) P.θL_gt)
            P.θL_lt (2 * r) le_rfl (fun u _ => lt_of_le_of_lt (by
              by_cases hu : u.val = 2 * r - 1
              · rw [show u = ⟨2 * r - 1, by have := P.hr; omega⟩ from Fin.ext hu]
              · exact (P.γ_strict (by have := u.isLt; dsimp only; omega)).le) P.θL_gt)
        · rw [ite_eq_right hj1, ite_eq_right hj2]; exact P.hNL_Q j hj2
      · rw [ite_eq_right hw2]
        by_cases hj1 : j = S.i₁
        · rw [ite_eq_left hj1]; exact (P.hWold w0 hw1 hw2).1
        · by_cases hj2 : j = S.i₂
          · rw [ite_eq_right hj1, ite_eq_left hj2]; exact (P.hWold w0 hw1 hw2).2 ⟨2 * r, by omega⟩
          · rw [ite_eq_right hj1, ite_eq_right hj2]
            exact S.hW_sep w0 j (fun h => hne (by simp [wallOf', h]))
  · dsimp only [G', Q']
    by_cases hw1 : w0 = S.wallOf S.i₁
    · rw [ite_eq_left hw1]; exact P.hN1_P ⟨s.val, by have := s.isLt; omega⟩
    · rw [ite_eq_right hw1]
      by_cases hw2 : w0 = S.wallOf S.i₂
      · rw [ite_eq_left hw2]
        exact P.sum_neg_of_lt_ang P.θL P.θL_lt s.val (2 * r) s.isLt le_rfl (fun u _ _ => lt_of_le_of_lt (by
          by_cases hu : u.val = 2 * r - 1
          · rw [show u = ⟨2 * r - 1, by have := P.hr; omega⟩ from Fin.ext hu]
          · exact (P.γ_strict (by have := u.isLt; dsimp only; omega)).le) P.θL_gt)
      · rw [ite_eq_right hw2]; exact (P.hWold w0 hw1 hw2).2 ⟨s.val, by have := s.isLt; omega⟩
  · dsimp only [G', Q']
    by_cases hj1 : j = S.i₁
    · rw [ite_eq_left hj1]
      exact P.Q1_neg_on_dir (P.θ t) (P.θ_gt_α₁ t) (P.θ_lt_α₂ t) t.val t.isLt.le (fun u hu => by
        have h1 := (P.θ_bounds t).1
        rw [dite_eq_right (by omega : t.val ≠ 0)] at h1
        by_cases he : u.val = t.val - 1
        · rwa [show u = ⟨t.val - 1, by omega⟩ from Fin.ext he]
        · exact lt_trans (P.γ_strict (by dsimp only; omega)) h1)
    · by_cases hj2 : j = S.i₂
      · rw [ite_eq_right hj1, ite_eq_left hj2]
        exact P.sum_neg_of_gt_ang (P.θ t) (P.θ_gt_α₁ t) t.val (2 * r) t.isLt le_rfl (fun u hu _ => by
          by_cases he : u.val = t.val
          · rw [show u = t from Fin.ext he]; exact (P.θ_bounds t).2
          · exact lt_trans (P.θ_bounds t).2 (P.γ_strict (by omega)))
      · rw [ite_eq_right hj1, ite_eq_right hj2]; exact P.hNt_Q t j hj1 hj2
  · dsimp only [G', Q']
    have hts : s ≠ t := fun h => hne (by simp [wallOf', h])
    rcases lt_or_gt_of_ne (fun h : s.val = t.val => hts (Fin.ext h)) with hlt | hgt
    · exact P.sum_neg_of_lt_ang (P.θ t) (P.θ_lt_α₂ t) s.val t.val hlt t.isLt.le (fun u _ hu => by
        have h1 := (P.θ_bounds t).1
        rw [dite_eq_right (by omega : t.val ≠ 0)] at h1
        by_cases he : u.val = t.val - 1
        · rwa [show u = ⟨t.val - 1, by omega⟩ from Fin.ext he]
        · exact lt_trans (P.γ_strict (by dsimp only; omega)) h1)
    · exact P.sum_neg_of_gt_ang (P.θ t) (P.θ_gt_α₁ t) t.val s.val hgt s.isLt.le (fun u hu _ => by
        by_cases he : u.val = t.val
        · rw [show u = t from Fin.ext he]; exact (P.θ_bounds t).2
        · exact lt_trans (P.θ_bounds t).2 (P.γ_strict (by omega)))

lemma W'_z : ∀ x : P.I', P.G' (P.wallOf' x) (P.Q' x 0) = 0 := by
  rintro (i | t)
  · dsimp only [G', wallOf', Q']
    by_cases hi1 : i = S.i₁
    · subst hi1; simp
    · by_cases hi2 : i = S.i₂
      · subst hi2
        have hwne : S.wallOf S.i₂ ≠ S.wallOf S.i₁ := fun h => hi1 ((S.hwall_priv1 S.i₂).mp h)
        rw [ite_eq_right hwne, ite_eq_left rfl, ite_eq_right hi1, ite_eq_left rfl, sub_self, inner_zero_right]
      · have hw1 : S.wallOf i ≠ S.wallOf S.i₁ := fun h => hi1 ((S.hwall_priv1 i).mp h)
        have hw2 : S.wallOf i ≠ S.wallOf S.i₂ := fun h => hi2 ((S.hwall_priv2 i).mp h)
        rw [ite_eq_right hw1, ite_eq_right hw2, ite_eq_right hi1, ite_eq_right hi2]
        exact S.hW_z i
  · dsimp only [G', wallOf', Q']; rw [sub_self, inner_zero_right]

lemma Q'_inj : Injective (fun x : P.I' => P.Q' x 0) := by
  intro x y hxy
  by_contra hne
  have hwall_ne_or_old : P.wallOf' x ≠ P.wallOf' y ∨
      (∃ i j : S.I, x = .inl i ∧ y = .inl j ∧ i ≠ S.i₁ ∧ i ≠ S.i₂ ∧ j ≠ S.i₁ ∧ j ≠ S.i₂) := by
    rcases x with i | s <;> rcases y with j | t
    · by_cases hi1 : i = S.i₁
      · left; intro hw; apply hne; congr 1
        have := Sum.inl.inj hw; rw [hi1] at this; exact hi1.trans ((S.hwall_priv1 j).mp this.symm).symm
      · by_cases hi2 : i = S.i₂
        · left; intro hw; apply hne; congr 1
          have := Sum.inl.inj hw; rw [hi2] at this; exact hi2.trans ((S.hwall_priv2 j).mp this.symm).symm
        · by_cases hj1 : j = S.i₁
          · left; intro hw; apply hne; congr 1
            have := Sum.inl.inj hw; rw [hj1] at this; exact ((S.hwall_priv1 i).mp this).trans hj1.symm
          · by_cases hj2 : j = S.i₂
            · left; intro hw; apply hne; congr 1
              have := Sum.inl.inj hw; rw [hj2] at this; exact ((S.hwall_priv2 i).mp this).trans hj2.symm
            · exact Or.inr ⟨i, j, rfl, rfl, hi1, hi2, hj1, hj2⟩
    · left; simp [wallOf']
    · left; simp [wallOf']
    · left; intro hw; exact hne (congrArg Sum.inr (Sum.inr.inj hw))
  rcases hwall_ne_or_old with hwn | ⟨i, j, rfl, rfl, hi1, hi2, hj1, hj2⟩
  · have hlt := P.W'_sep (P.wallOf' y) x hwn
    change P.Q' x 0 = P.Q' y 0 at hxy
    rw [hxy, P.W'_z y] at hlt
    exact lt_irrefl _ hlt
  · change P.Q' (.inl i) 0 = P.Q' (.inl j) 0 at hxy
    simp only [Q', ite_eq_right hi1, ite_eq_right hi2, ite_eq_right hj1, ite_eq_right hj2] at hxy
    exact hne (congrArg Sum.inl (S.hQ_inj hxy))

lemma wall'_diff : ∀ x : P.I', P.wallOf' (P.σ' x) ≠ P.wallOf' x := by
  rintro (i | t)
  · change P.wallOf' (spliceFun S.σ S.i₁ P.hn (.inl i)) ≠ .inl (S.wallOf i)
    dsimp only [spliceFun]
    by_cases hi1 : i = S.i₁
    · rw [ite_eq_left hi1]; simp [wallOf']
    · rw [ite_eq_right hi1]; intro h; exact S.hwall_diff i (Sum.inl.inj h)
  · change P.wallOf' (spliceFun S.σ S.i₁ P.hn (.inr t)) ≠ .inr t
    dsimp only [spliceFun]
    by_cases ht : t.val + 1 < 2 * r
    · rw [dite_eq_left ht]; intro h
      have := congrArg Fin.val (Sum.inr.inj h); dsimp only at this; omega
    · rw [dite_eq_right ht]; simp [wallOf']

lemma W'_fderiv_eq (x : P.I') (y : E m) :
    fderiv ℝ (P.G' (P.wallOf' x)) (P.Q' x 0) y =
    match x with
    | .inl i =>
      if i = S.i₁ then inner ℝ (left2 S.α₀ - left2 S.α₁) y
      else if i = S.i₂ then inner ℝ (dir2 P.θL) y
      else fderiv ℝ (S.G (S.wallOf i)) (S.Q i 0) y
    | .inr t => inner ℝ (dir2 (P.θ t)) y := by
  rcases x with i | t
  · by_cases hi1 : i = S.i₁
    · subst hi1
      have hfn : P.G' (P.wallOf' (.inl S.i₁)) = fun z => inner ℝ (left2 S.α₀ - left2 S.α₁) (z - P.Q1) := by
        funext z; simp [G', wallOf']
      rw [hfn, G'_fderiv_lin]; simp only [↓reduceIte, innerSL_apply_apply]
    · by_cases hi2 : i = S.i₂
      · subst hi2
        have hwne : S.wallOf S.i₂ ≠ S.wallOf S.i₁ := fun h => hi1 ((S.hwall_priv1 S.i₂).mp h)
        have hfn : P.G' (P.wallOf' (.inl S.i₂)) = fun z => inner ℝ (dir2 P.θL) (z - P.P_pt (2 * r)) := by
          funext z; dsimp only [G', wallOf']; rw [ite_eq_right hwne, ite_eq_left rfl]
        rw [hfn, G'_fderiv_lin]; simp only [hi1, ↓reduceIte, innerSL_apply_apply]
      · have hw1 : S.wallOf i ≠ S.wallOf S.i₁ := fun h => hi1 ((S.hwall_priv1 i).mp h)
        have hw2 : S.wallOf i ≠ S.wallOf S.i₂ := fun h => hi2 ((S.hwall_priv2 i).mp h)
        have hfn : P.G' (P.wallOf' (.inl i)) = S.G (S.wallOf i) := by
          funext z; dsimp only [G', wallOf']; rw [ite_eq_right hw1, ite_eq_right hw2]
        rw [hfn]; simp [Q', hi1, hi2]
  · have hfn : P.G' (P.wallOf' (.inr t)) = fun z => inner ℝ (dir2 (P.θ t)) (z - P.P_pt t.val) := rfl
    rw [hfn, G'_fderiv_lin]; rfl

lemma W'_lt : ∀ x y : P.I', P.wallOf' y ≠ P.wallOf' x →
    fderiv ℝ (P.G' (P.wallOf' x)) (P.Q' x 0) (P.Q' y 0 - P.Q' x 0) < 0 := by
  intro x y hne
  rw [P.W'_fderiv_eq]
  rcases x with i | t
  · dsimp only
    by_cases hi1 : i = S.i₁
    · subst hi1; rw [ite_eq_left rfl]
      have hsep := P.W'_sep (P.wallOf' (.inl S.i₁)) y hne
      simpa [G', wallOf', Q'] using hsep
    · by_cases hi2 : i = S.i₂
      · subst hi2; rw [ite_eq_right hi1, ite_eq_left rfl]
        have hwne : S.wallOf S.i₂ ≠ S.wallOf S.i₁ := fun h => hi1 ((S.hwall_priv1 S.i₂).mp h)
        have hsep := P.W'_sep (P.wallOf' (.inl S.i₂)) y hne
        dsimp only [G', wallOf'] at hsep
        rw [ite_eq_right hwne, ite_eq_left rfl] at hsep
        simpa [Q', hi1] using hsep
      · rw [ite_eq_right hi1, ite_eq_right hi2]
        rcases y with j | s
        · dsimp only [Q']; rw [ite_eq_right hi1, ite_eq_right hi2]
          by_cases hj1 : j = S.i₁
          · rw [ite_eq_left hj1]; exact (P.hGold i hi1 hi2).1
          · by_cases hj2 : j = S.i₂
            · rw [ite_eq_right hj1, ite_eq_left hj2]; exact (P.hGold i hi1 hi2).2 ⟨2 * r, by omega⟩
            · rw [ite_eq_right hj1, ite_eq_right hj2]
              exact S.hW_lt i j (fun h => hne (by simp [wallOf', h]))
        · dsimp only [Q']; rw [ite_eq_right hi1, ite_eq_right hi2]
          exact (P.hGold i hi1 hi2).2 ⟨s.val, by have := s.isLt; omega⟩
  · have hsep := P.W'_sep (P.wallOf' (.inr t)) y hne
    simpa [G', wallOf', Q'] using hsep

lemma W'_le : ∀ x y : P.I', fderiv ℝ (P.G' (P.wallOf' x)) (P.Q' x 0) (P.Q' y 0 - P.Q' x 0) ≤ 0 := by
  intro x y
  by_cases hw : P.wallOf' y = P.wallOf' x
  · rcases x with i | t <;> rcases y with j | s
    · have hweq : S.wallOf j = S.wallOf i := Sum.inl.inj hw
      by_cases hi1 : i = S.i₁
      · have hj1 : j = S.i₁ := (S.hwall_priv1 j).mp (by rwa [hi1] at hweq)
        subst hi1; subst hj1; rw [sub_self, map_zero]
      · by_cases hi2 : i = S.i₂
        · have hj2 : j = S.i₂ := (S.hwall_priv2 j).mp (by rwa [hi2] at hweq)
          subst hi2; subst hj2; rw [sub_self, map_zero]
        · have hj1 : j ≠ S.i₁ := fun h => hi1 ((S.hwall_priv1 i).mp (by rw [← hweq, h]))
          have hj2 : j ≠ S.i₂ := fun h => hi2 ((S.hwall_priv2 i).mp (by rw [← hweq, h]))
          rw [P.W'_fderiv_eq]; dsimp only; rw [ite_eq_right hi1, ite_eq_right hi2]
          dsimp only [Q']; rw [ite_eq_right hi1, ite_eq_right hi2, ite_eq_right hj1, ite_eq_right hj2]
          exact S.hW_le i j
    · exact absurd hw (by simp [wallOf'])
    · exact absurd hw (by simp [wallOf'])
    · have hst : s = t := Sum.inr.inj hw; subst hst; rw [sub_self, map_zero]
  · exact (P.W'_lt x y hw).le

-- Labels, realized, center, dim, along
lemma lab'_prev (x : P.I') (k : K m) :
    P.label' (P.σ'.symm x, k) =
      match x with | .inl i => S.label (S.σ.symm i, k) | .inr _ => S.label (S.i₁, k) := by
  rcases x with i | t
  · change P.label' (spliceInv S.σ S.i₁ P.hn (.inl i), k) = S.label (S.σ.symm i, k)
    dsimp only [spliceInv]
    by_cases hi : i = S.σ S.i₁
    · subst hi; rw [ite_eq_left rfl, S.σ.symm_apply_apply]; rfl
    · rw [ite_eq_right hi]; rfl
  · change P.label' (spliceInv S.σ S.i₁ P.hn (.inr t), k) = S.label (S.i₁, k)
    dsimp only [spliceInv]; split_ifs <;> rfl

lemma lab' : Labels P.σ' P.label' := by
  refine ⟨?_, ?_, ?_⟩
  · intro j; obtain ⟨⟨i, k⟩, hik⟩ := S.hlab.used j
    exact ⟨(.inl i, k), hik⟩
  · intro x y k l h
    rcases x with i | _ <;> rcases y with j | _
    · exact S.hlab.fixed i j k l h
    · exact S.hlab.fixed i S.i₁ k l h
    · exact S.hlab.fixed S.i₁ j k l h
    · exact S.hlab.fixed S.i₁ S.i₁ k l h
  · intro k; obtain ⟨i, hi⟩ := S.hlab.change k
    refine ⟨.inl i, ?_⟩
    rw [P.lab'_prev (.inl i) k]; exact hi

lemma iv'_surj : Surjective P.iv' := fun l => by
  obtain ⟨⟨i, k⟩, hik⟩ := S.hiv_surj l; exact ⟨(.inl i, k), hik⟩

lemma w'_realized : ∀ x : P.I', Circular.Realized F (P.w' x) (P.v' x) := by
  rintro (i | t)
  · exact S.hw i
  · exact sphChart_round_realized (P.W_new_ortho t) (S.hU_eucl _ (P.hγ_eucl t))

lemma center' : ∀ x : P.I', ∃ t : ℝ, 0 < t ∧ P.Q' (P.σ' x) 0 - P.Q' x 0 = t • P.v' x := by
  rintro (i | t)
  · change ∃ s : ℝ, 0 < s ∧ P.Q' (spliceFun S.σ S.i₁ P.hn (.inl i)) 0 - P.Q' (.inl i) 0 = s • S.v i
    dsimp only [spliceFun]
    by_cases hi1 : i = S.i₁
    · subst hi1; rw [ite_eq_left rfl]
      refine ⟨P.L₁ + P.ε * P.c₁, P.hL1', ?_⟩
      dsimp only [Q']; rw [ite_eq_left rfl, S.hv1, P.P_pt_zero]
      dsimp only [Q2]; abel
    · rw [ite_eq_right hi1]
      by_cases hi0 : i = S.i₀
      · subst hi0; rw [S.hσ0]
        refine ⟨P.L₀ + P.ε * P.c₀, P.hL0', ?_⟩
        dsimp only [Q']; rw [ite_eq_left rfl, ite_eq_right S.h01_ne, ite_eq_right S.h02_ne, S.hv0]
        dsimp only [Q1]; abel
      · by_cases hi2 : i = S.i₂
        · subst hi2
          refine ⟨P.L₂ + P.ε * P.c₂, P.hL2', ?_⟩
          dsimp only [Q']
          rw [ite_eq_right S.h23_ne1, ite_eq_right S.h23_ne2, ite_eq_right hi1, ite_eq_left rfl, S.hv2]
          exact P.P_pt_last_to_i3
        · have hσi1 : S.σ i ≠ S.i₁ := fun h => hi0 (S.σ.injective (h.trans S.hσ0.symm))
          have hσi2 : S.σ i ≠ S.i₂ := fun h => hi1 (S.σ.injective (h.trans S.hσ1.symm))
          dsimp only [Q']
          rw [ite_eq_right hσi1, ite_eq_right hσi2, ite_eq_right hi1, ite_eq_right hi2]
          exact S.hcenter i
  · refine ⟨P.ε, P.hε_pos, ?_⟩
    change P.Q' (spliceFun S.σ S.i₁ P.hn (.inr t)) 0 - P.P_pt t.val = P.ε • left2 (P.γ t)
    dsimp only [spliceFun]
    by_cases ht : t.val + 1 < 2 * r
    · rw [dite_eq_left ht]; exact P.P_pt_step t
    · rw [dite_eq_right ht, S.hσ1]
      have heq : 2 * r = t.val + 1 := by have := t.isLt; omega
      dsimp only [Q']; rw [ite_eq_right S.h12_ne.symm, ite_eq_left rfl]
      rw [show P.P_pt (2 * r) = P.P_pt (t.val + 1) from congrArg P.P_pt heq]; exact P.P_pt_step t

lemma dim' : (∑ x : P.I', Module.finrank ℝ (P.B' x)) + Fintype.card S.L = Fintype.card P.I' * m := by
  rw [Fintype.sum_sum_type, Fintype.card_sum, Fintype.card_fin]
  have hsum_inr : ∑ t : Fin (2 * r), Module.finrank ℝ (P.B' (.inr t)) = (2 * r) * m := by
    have h1 : ∀ t : Fin (2 * r), Module.finrank ℝ (P.B' (.inr t)) = m := fun t =>
      ker_innerSL_finrank (dir2_ne_zero (P.θ t))
    simp [h1]
  have hsum_inl : ∑ i : S.I, Module.finrank ℝ (P.B' (.inl i)) = ∑ i : S.I, Module.finrank ℝ (S.B i) := by
    apply Finset.sum_congr rfl; intro i _
    by_cases hi2 : i = S.i₂
    · subst hi2
      have hBi : P.B' (.inl S.i₂) = LinearMap.ker (innerSL ℝ (dir2 P.θL)).toLinearMap := by
        dsimp only [B']; rw [ite_eq_left rfl]
      rw [hBi, S.hB2, ker_innerSL_finrank (dir2_ne_zero P.θL)]
      have hsin12 : 0 < 2 * sin ((S.α₂ - S.α₁) / 2) := by
        have hs : 0 < sin ((S.α₂ - S.α₁) / 2) :=
          sin_pos_of_pos_of_lt_pi (by linarith [S.hα12]) (by linarith [S.hα01, S.hα12, S.hα02])
        linarith
      have hne : left2 (m := m) S.α₁ - left2 S.α₂ ≠ 0 := by
        rw [left2_sub_eq_dir2]; exact smul_ne_zero hsin12.ne' (dir2_ne_zero _)
      exact (ker_innerSL_finrank hne).symm
    · have hBi : P.B' (.inl i) = S.B i := by dsimp only [B']; rw [ite_eq_right hi2]
      rw [hBi]
  rw [hsum_inl, hsum_inr, add_mul]
  have := S.hdim; omega

lemma W'_along : ∀ᶠ a in 𝓝 (0 : Circular.Param m), ∀ x : P.I',
    ContDiffAt ℝ ∞ (P.Q' x) a ∧
    ∀ z : P.B' x, P.G' (P.wallOf' x) (P.Q' x a + z.val) = 0 ∧
      ∃ c : ℝ, pull P.label' (form ∘ P.w') (P.σ'.symm x) a - pull P.label' (form ∘ P.w') x a =
        c • fderiv ℝ (P.G' (P.wallOf' x)) (P.Q' x a + z.val) := by
  filter_upwards [S.hW_along] with a ha x
  rcases x with i | t
  · by_cases hi1 : i = S.i₁
    · subst hi1
      have hQc : P.Q' (.inl S.i₁) = fun _ => P.Q1 := funext fun _ => by simp [Q']
      refine ⟨by rw [hQc]; exact contDiffAt_const, fun z => ?_⟩
      have hfn : P.G' (P.wallOf' (.inl S.i₁)) = fun y => inner ℝ (left2 S.α₀ - left2 S.α₁) (y - P.Q1) := by
        funext y; simp [G', wallOf']
      have hz0 : inner ℝ (left2 S.α₀ - left2 S.α₁) z.val = 0 := by
        have hBi : P.B' (.inl S.i₁) = LinearMap.ker (innerSL ℝ (left2 S.α₀ - left2 S.α₁)).toLinearMap := by
          dsimp only [B']; rw [ite_eq_right S.h12_ne, S.hB1]
        have hz : z.val ∈ LinearMap.ker (innerSL ℝ (left2 S.α₀ - left2 S.α₁)).toLinearMap := by
          rw [← hBi]; exact z.property
        exact hz
      refine ⟨?_, ?_⟩
      · rw [hfn, hQc]; dsimp only; rw [add_sub_cancel_left]; exact hz0
      · rw [hfn, G'_fderiv_lin]
        have hprev : P.σ'.symm (.inl S.i₁) = .inl S.i₀ := by
          change spliceInv S.σ S.i₁ P.hn (.inl S.i₁) = .inl S.i₀
          dsimp only [spliceInv]
          rw [ite_eq_right (by rw [S.hσ1]; exact S.h12_ne)]
          exact congrArg Sum.inl (S.σ.symm_apply_eq.mpr S.hσ0.symm)
        rw [hprev]
        have hsel : select P.label' (.inl S.i₀) a = select P.label' (.inl S.i₁) a := by
          ext k; exact congrArg a (S.hlab_01 k)
        obtain ⟨c, hc⟩ := P.flat_i1 (select P.label' (.inl S.i₁) a)
        refine ⟨c, ?_⟩
        ext y
        simp only [pull, sub_apply, smul_apply, Function.comp_apply, form, innerSL_apply_apply,
          smul_eq_mul, hsel]
        rw [← inner_sub_left, hc, real_inner_smul_left]
    · by_cases hi2 : i = S.i₂
      · subst hi2
        have hQc : P.Q' (.inl S.i₂) = fun _ => P.P_pt (2 * r) :=
          funext fun _ => by dsimp only [Q']; rw [ite_eq_right hi1, ite_eq_left rfl]
        refine ⟨by rw [hQc]; exact contDiffAt_const, fun z => ?_⟩
        have hwne : S.wallOf S.i₂ ≠ S.wallOf S.i₁ := fun h => hi1 ((S.hwall_priv1 S.i₂).mp h)
        have hfn : P.G' (P.wallOf' (.inl S.i₂)) = fun y => inner ℝ (dir2 P.θL) (y - P.P_pt (2 * r)) := by
          funext y; dsimp only [G', wallOf']; rw [ite_eq_right hwne, ite_eq_left rfl]
        have hz0 : inner ℝ (dir2 P.θL) z.val = 0 := by
          have hBi : P.B' (.inl S.i₂) = LinearMap.ker (innerSL ℝ (dir2 P.θL)).toLinearMap := by
            dsimp only [B']; rw [ite_eq_left rfl]
          have hz : z.val ∈ LinearMap.ker (innerSL ℝ (dir2 P.θL)).toLinearMap := by
            rw [← hBi]; exact z.property
          exact hz
        refine ⟨?_, ?_⟩
        · rw [hfn, hQc]; dsimp only; rw [add_sub_cancel_left]; exact hz0
        · rw [hfn, G'_fderiv_lin]
          have hsel : select P.label' (P.σ'.symm (.inl S.i₂)) a = select P.label' (.inl S.i₂) a := by
            ext k
            have h1 := P.lab'_prev (.inl S.i₂) k
            dsimp only at h1
            rw [show S.σ.symm S.i₂ = S.i₁ from S.σ.symm_apply_eq.mpr S.hσ1.symm] at h1
            exact congrArg a (h1.trans (S.hlab_12 k))
          obtain ⟨c, hc⟩ := P.flat_i2 (select P.label' (.inl S.i₂) a)
          refine ⟨c, ?_⟩
          ext y
          simp only [pull, sub_apply, smul_apply, Function.comp_apply, form, innerSL_apply_apply,
            smul_eq_mul, hsel]
          rw [← inner_sub_left, hc, real_inner_smul_left]
      · have hw1 : S.wallOf i ≠ S.wallOf S.i₁ := fun h => hi1 ((S.hwall_priv1 i).mp h)
        have hw2 : S.wallOf i ≠ S.wallOf S.i₂ := fun h => hi2 ((S.hwall_priv2 i).mp h)
        have hfn : P.G' (P.wallOf' (.inl i)) = S.G (S.wallOf i) := by
          funext y; dsimp only [G', wallOf']; rw [ite_eq_right hw1, ite_eq_right hw2]
        have hQa : P.Q' (.inl i) = S.Q i := by
          funext b; dsimp only [Q']; rw [ite_eq_right hi1, ite_eq_right hi2]
        have hprev : P.σ'.symm (.inl i) = .inl (S.σ.symm i) := by
          change spliceInv S.σ S.i₁ P.hn (.inl i) = .inl (S.σ.symm i)
          dsimp only [spliceInv]; rw [ite_eq_right (by rw [S.hσ1]; exact hi2)]
        have hBi : P.B' (.inl i) = S.B i := by dsimp only [B']; rw [ite_eq_right hi2]
        refine ⟨by rw [hQa]; exact (ha i).1, fun z => ?_⟩
        have hzS : z.val ∈ S.B i := by rw [← hBi]; exact z.property
        rw [hfn, hQa, hprev]
        exact (ha i).2 ⟨z.val, hzS⟩
  · have hQc : P.Q' (.inr t) = fun _ => P.P_pt t.val := rfl
    refine ⟨by rw [hQc]; exact contDiffAt_const, fun z => ?_⟩
    have hfn : P.G' (P.wallOf' (.inr t)) = fun y => inner ℝ (dir2 (P.θ t)) (y - P.P_pt t.val) := rfl
    have hz0 : inner ℝ (dir2 (P.θ t)) z.val = 0 := z.property
    refine ⟨?_, ?_⟩
    · rw [hfn, hQc]; dsimp only; rw [add_sub_cancel_left]; exact hz0
    · rw [hfn, G'_fderiv_lin]
      have hsel : select P.label' (P.σ'.symm (.inr t)) a = select P.label' (.inr t) a := by
        ext k; exact congrArg a (P.lab'_prev (.inr t) k)
      obtain ⟨c, hc⟩ := P.flat_inr t (select P.label' (.inr t) a)
      refine ⟨c, ?_⟩
      ext y
      simp only [pull, sub_apply, smul_apply, Function.comp_apply, form, innerSL_apply_apply,
        smul_eq_mul, hsel]
      rw [← inner_sub_left, hc, real_inner_smul_left]

-- Interval dependency: Step A (kill z on splice), Step B (compare remaining sum to old S.hdep)
lemma dep'_kill_z {a : Circular.Param m}
    (hdiff : ∀ x : P.I', DifferentiableAt ℝ (form (P.w' x)) (select P.label' x a))
    (z : (x : P.I') → P.B' x) :
    let z0 : (x : P.I') → P.B' x := fun x =>
      match x with
      | .inl i => if i = S.i₁ ∨ i = S.i₂ then 0 else z (.inl i)
      | .inr _ => 0
    rowSums P.iv' (fun r => columns P.label' (form ∘ P.w') r.1 r.2 a
      ((P.Q' (P.σ' r.1) a + (z (P.σ' r.1)).val) - (P.Q' r.1 a + (z r.1).val))) =
    rowSums P.iv' (fun r => columns P.label' (form ∘ P.w') r.1 r.2 a
      ((P.Q' (P.σ' r.1) a + (z0 (P.σ' r.1)).val) - (P.Q' r.1 a + (z0 r.1).val))) := by
  intro z0
  let δz : P.I' → E m := fun x => (z x).val - (z0 x).val
  have hdiff_z (x : P.I') : δz x =
      match x with
      | .inl i => if i = S.i₁ ∨ i = S.i₂ then (z (.inl i)).val else 0
      | .inr t => (z (.inr t)).val := by
    rcases x with i | t
    · dsimp only [δz, z0]; split_ifs <;> simp
    · dsimp only [δz, z0]; simp
  have hterm (r : P.I' × K m) :
      columns P.label' (form ∘ P.w') r.1 r.2 a
        ((P.Q' (P.σ' r.1) a + (z (P.σ' r.1)).val) - (P.Q' r.1 a + (z r.1).val)) -
      columns P.label' (form ∘ P.w') r.1 r.2 a
        ((P.Q' (P.σ' r.1) a + (z0 (P.σ' r.1)).val) - (P.Q' r.1 a + (z0 r.1).val)) =
      columns P.label' (form ∘ P.w') r.1 r.2 a (δz (P.σ' r.1)) -
      columns P.label' (form ∘ P.w') r.1 r.2 a (δz r.1) := by
    rw [← map_sub, ← map_sub]; congr 1; dsimp only [δz]; abel
  ext ℓ
  have hsub_zero :
      (rowSums P.iv' (fun r => columns P.label' (form ∘ P.w') r.1 r.2 a
        ((P.Q' (P.σ' r.1) a + (z (P.σ' r.1)).val) - (P.Q' r.1 a + (z r.1).val)))) ℓ -
      (rowSums P.iv' (fun r => columns P.label' (form ∘ P.w') r.1 r.2 a
        ((P.Q' (P.σ' r.1) a + (z0 (P.σ' r.1)).val) - (P.Q' r.1 a + (z0 r.1).val)))) ℓ = 0 := by
    change (∑ r : P.I' × K m, if P.iv' r = ℓ then _ else 0) -
      (∑ r : P.I' × K m, if P.iv' r = ℓ then _ else 0) = 0
    rw [← Finset.sum_sub_distrib]
    have hrw : ∀ r : P.I' × K m,
        (if P.iv' r = ℓ then columns P.label' (form ∘ P.w') r.1 r.2 a
            ((P.Q' (P.σ' r.1) a + (z (P.σ' r.1)).val) - (P.Q' r.1 a + (z r.1).val)) else 0) -
        (if P.iv' r = ℓ then columns P.label' (form ∘ P.w') r.1 r.2 a
            ((P.Q' (P.σ' r.1) a + (z0 (P.σ' r.1)).val) - (P.Q' r.1 a + (z0 r.1).val)) else 0) =
        (if P.iv' r = ℓ then columns P.label' (form ∘ P.w') r.1 r.2 a (δz (P.σ' r.1)) else 0) -
        (if P.iv' r = ℓ then columns P.label' (form ∘ P.w') r.1 r.2 a (δz r.1) else 0) := by
      intro r; by_cases h : P.iv' r = ℓ
      · simp only [h, ↓reduceIte]; exact hterm r
      · simp [h]
    simp_rw [hrw]
    rw [Finset.sum_sub_distrib, Fintype.sum_prod_type, Fintype.sum_prod_type]
    have hcomp : ∑ x : P.I', ∑ k : K m,
        (if P.iv' (x, k) = ℓ then columns P.label' (form ∘ P.w') x k a (δz (P.σ' x)) else 0) =
        ∑ x : P.I', ∑ k : K m,
        (if P.iv' (P.σ'.symm x, k) = ℓ then columns P.label' (form ∘ P.w') (P.σ'.symm x) k a (δz x) else 0) := by
      rw [← Equiv.sum_comp P.σ'.symm]
      apply Finset.sum_congr rfl; intro x _; simp only [Equiv.apply_symm_apply]
    rw [hcomp, ← Finset.sum_sub_distrib]
    apply Finset.sum_eq_zero; intro x _
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_eq_zero; intro k _
    rcases x with i | t
    · by_cases hi1 : i = S.i₁
      · subst hi1
        have hprev : P.σ'.symm (.inl S.i₁) = .inl S.i₀ := by
          change spliceInv S.σ S.i₁ P.hn (.inl S.i₁) = .inl S.i₀
          dsimp only [spliceInv]
          rw [ite_eq_right (by rw [S.hσ1]; exact S.h12_ne)]
          exact congrArg Sum.inl (S.σ.symm_apply_eq.mpr S.hσ0.symm)
        rw [hprev]
        have hiv_eq : P.iv' (.inl S.i₀, k) = P.iv' (.inl S.i₁, k) := S.hiv_01 k
        have hcol_eq : columns P.label' (form ∘ P.w') (.inl S.i₀) k a (δz (.inl S.i₁)) =
            columns P.label' (form ∘ P.w') (.inl S.i₁) k a (δz (.inl S.i₁)) := by
          refine columns_eq_of_flat_diff S.hlab_01 (hdiff (.inl S.i₀)) (hdiff (.inl S.i₁)) P.flat_i1 ?_ k
          rw [hdiff_z (.inl S.i₁)]; simp only [true_or, ↓reduceIte]
          have hBi : P.B' (.inl S.i₁) = LinearMap.ker (innerSL ℝ (left2 S.α₀ - left2 S.α₁)).toLinearMap := by
            dsimp only [B']; rw [ite_eq_right S.h12_ne, S.hB1]
          have hz : (z (.inl S.i₁)).val ∈ LinearMap.ker (innerSL ℝ (left2 S.α₀ - left2 S.α₁)).toLinearMap := by
            rw [← hBi]; exact (z (.inl S.i₁)).property
          exact hz
        rw [hiv_eq, hcol_eq, sub_self]
      · by_cases hi2 : i = S.i₂
        · subst hi2
          have hprev : P.σ'.symm (.inl S.i₂) = .inr ⟨2 * r - 1, Nat.sub_lt P.hn Nat.one_pos⟩ := by
            change spliceInv S.σ S.i₁ P.hn (.inl S.i₂) = .inr ⟨2 * r - 1, Nat.sub_lt P.hn Nat.one_pos⟩
            dsimp only [spliceInv]; rw [ite_eq_left S.hσ1.symm]
          have hiv_eq : P.iv' (P.σ'.symm (.inl S.i₂), k) = P.iv' (.inl S.i₂, k) := by
            rw [hprev]; exact S.hiv_12 k
          have hlab_eq : ∀ k', P.label' (P.σ'.symm (.inl S.i₂), k') = P.label' (.inl S.i₂, k') := by
            intro k'; rw [hprev]; exact S.hlab_12 k'
          have hcol_eq : columns P.label' (form ∘ P.w') (P.σ'.symm (.inl S.i₂)) k a (δz (.inl S.i₂)) =
              columns P.label' (form ∘ P.w') (.inl S.i₂) k a (δz (.inl S.i₂)) := by
            refine columns_eq_of_flat_diff hlab_eq (hdiff (P.σ'.symm (.inl S.i₂))) (hdiff (.inl S.i₂)) P.flat_i2 ?_ k
            rw [hdiff_z (.inl S.i₂)]; simp only [or_true, ↓reduceIte]
            have hBi : P.B' (.inl S.i₂) = LinearMap.ker (innerSL ℝ (dir2 P.θL)).toLinearMap := by
              dsimp only [B']; rw [ite_eq_left rfl]
            have hz : (z (.inl S.i₂)).val ∈ LinearMap.ker (innerSL ℝ (dir2 P.θL)).toLinearMap := by
              rw [← hBi]; exact (z (.inl S.i₂)).property
            exact hz
          rw [hiv_eq, hcol_eq, sub_self]
        · have hδ0 : δz (.inl i) = 0 := by rw [hdiff_z (.inl i)]; simp [hi1, hi2]
          simp [hδ0]
    · have hiv_eq : P.iv' (P.σ'.symm (.inr t), k) = P.iv' (.inr t, k) := by
        change P.iv' (spliceInv S.σ S.i₁ P.hn (.inr t), k) = S.iv (S.i₁, k)
        dsimp only [spliceInv]; split_ifs <;> rfl
      have hlab_eq : ∀ k', P.label' (P.σ'.symm (.inr t), k') = P.label' (.inr t, k') :=
        P.lab'_prev (.inr t)
      have hcol_eq : columns P.label' (form ∘ P.w') (P.σ'.symm (.inr t)) k a (δz (.inr t)) =
          columns P.label' (form ∘ P.w') (.inr t) k a (δz (.inr t)) := by
        refine columns_eq_of_flat_diff hlab_eq (hdiff (P.σ'.symm (.inr t))) (hdiff (.inr t)) (P.flat_inr t) ?_ k
        rw [hdiff_z (.inr t)]; exact (z (.inr t)).property
      rw [hiv_eq, hcol_eq, sub_self]
  linarith

lemma dep' : ∀ᶠ a in 𝓝 (0 : Circular.Param m), ∀ z : (x : P.I') → P.B' x,
    rowSums P.iv' (fun r => columns P.label' (form ∘ P.w') r.1 r.2 a
      ((P.Q' (P.σ' r.1) a + (z (P.σ' r.1)).val) - (P.Q' r.1 a + (z r.1).val))) = 0 := by
  choose N' _ hN'imm _ using P.w'_realized
  have hdiff_all : ∀ᶠ a in 𝓝 (0 : Circular.Param m), ∀ x : P.I',
      DifferentiableAt ℝ (form (P.w' x)) (select P.label' x a) := by
    apply eventually_all.mpr; intro x
    exact ((select_limit P.label' x).eventually (hN'imm x).smooth).mono fun a ha => ha.differentiableAt (by simp)
  filter_upwards [S.hdep, S.hQ_const0, S.hQ_const1, S.hQ_const2, hdiff_all] with a hdep_old hQ0c hQ1c hQ2c hdiff z
  rw [P.dep'_kill_z hdiff z]
  let z0 : (x : P.I') → P.B' x := fun x =>
    match x with
    | .inl i => if i = S.i₁ ∨ i = S.i₂ then 0 else z (.inl i)
    | .inr _ => 0
  let z_old : (i : S.I) → S.B i := fun i =>
    if h1 : i = S.i₁ then 0
    else if h2 : i = S.i₂ then 0
    else ⟨(z (.inl i)).val, by
      have hBi : P.B' (.inl i) = S.B i := by dsimp only [B']; rw [ite_eq_right h2]
      rw [← hBi]; exact (z (.inl i)).property⟩
  rw [← hdep_old z_old]
  ext ℓ
  change (∑ r : P.I' × K m, if P.iv' r = ℓ then _ else 0) =
    (∑ r : S.I × K m, if S.iv r = ℓ then _ else 0)
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_sum_type]
  let S_tri : Finset S.I := {S.i₀, S.i₁, S.i₂}
  have htri_sum (f : S.I → ℝ) :
      ∑ i : S.I, f i = (f S.i₀ + f S.i₁ + f S.i₂) + ∑ i ∈ Finset.univ \ S_tri, f i := by
    rw [← Finset.sum_sdiff (Finset.subset_univ S_tri), add_comm]; congr 1
    dsimp only [S_tri]
    rw [Finset.sum_insert (by simp [S.h01_ne, S.h02_ne]),
      Finset.sum_insert (by simp [S.h12_ne]), Finset.sum_singleton]; ring
  rw [htri_sum, htri_sum]
  have hout : ∀ i ∈ Finset.univ \ S_tri,
      (∑ k : K m, if P.iv' (.inl i, k) = ℓ then columns P.label' (form ∘ P.w') (.inl i) k a
        ((P.Q' (P.σ' (.inl i)) a + (z0 (P.σ' (.inl i))).val) - (P.Q' (.inl i) a + (z0 (.inl i)).val)) else 0) =
      (∑ k : K m, if S.iv (i, k) = ℓ then columns S.label (form ∘ S.w) i k a
        ((S.Q (S.σ i) a + (z_old (S.σ i)).val) - (S.Q i a + (z_old i).val)) else 0) := by
    intro i hi
    have hni0 : i ≠ S.i₀ := fun h => by simp [S_tri, h] at hi
    have hni1 : i ≠ S.i₁ := fun h => by simp [S_tri, h] at hi
    have hni2 : i ≠ S.i₂ := fun h => by simp [S_tri, h] at hi
    have hσi1 : S.σ i ≠ S.i₁ := fun h => hni0 (S.σ.injective (h.trans S.hσ0.symm))
    have hσi2 : S.σ i ≠ S.i₂ := fun h => hni1 (S.σ.injective (h.trans S.hσ1.symm))
    have hσ_eq : P.σ' (.inl i) = .inl (S.σ i) := by
      change spliceFun S.σ S.i₁ P.hn (.inl i) = .inl (S.σ i)
      dsimp only [spliceFun]; rw [ite_eq_right hni1]
    have hQ1 : P.Q' (.inl i) a = S.Q i a := by dsimp only [Q']; rw [ite_eq_right hni1, ite_eq_right hni2]
    have hQ2 : P.Q' (P.σ' (.inl i)) a = S.Q (S.σ i) a := by
      rw [hσ_eq]; dsimp only [Q']; rw [ite_eq_right hσi1, ite_eq_right hσi2]
    have hz1 : (z0 (.inl i)).val = (z_old i).val := by dsimp only [z0, z_old]; simp [hni1, hni2]
    have hz2 : (z0 (P.σ' (.inl i))).val = (z_old (S.σ i)).val := by
      rw [hσ_eq]; dsimp only [z0, z_old]; simp [hσi1, hσi2]
    apply Finset.sum_congr rfl; intro k _
    have hcol : columns P.label' (form ∘ P.w') (.inl i) k a = columns S.label (form ∘ S.w) i k a := rfl
    rw [hQ1, hQ2, hz1, hz2, hcol]; rfl
  rw [Finset.sum_congr rfl hout]
  have htri_eq :
      (∑ k : K m, if P.iv' (.inl S.i₀, k) = ℓ then columns P.label' (form ∘ P.w') (.inl S.i₀) k a
        ((P.Q' (P.σ' (.inl S.i₀)) a + (z0 (P.σ' (.inl S.i₀))).val) - (P.Q' (.inl S.i₀) a + (z0 (.inl S.i₀)).val)) else 0) +
      (∑ k : K m, if P.iv' (.inl S.i₁, k) = ℓ then columns P.label' (form ∘ P.w') (.inl S.i₁) k a
        ((P.Q' (P.σ' (.inl S.i₁)) a + (z0 (P.σ' (.inl S.i₁))).val) - (P.Q' (.inl S.i₁) a + (z0 (.inl S.i₁)).val)) else 0) +
      (∑ k : K m, if P.iv' (.inl S.i₂, k) = ℓ then columns P.label' (form ∘ P.w') (.inl S.i₂) k a
        ((P.Q' (P.σ' (.inl S.i₂)) a + (z0 (P.σ' (.inl S.i₂))).val) - (P.Q' (.inl S.i₂) a + (z0 (.inl S.i₂)).val)) else 0) +
      (∑ t : Fin (2 * r), ∑ k : K m, if P.iv' (.inr t, k) = ℓ then columns P.label' (form ∘ P.w') (.inr t) k a
        ((P.Q' (P.σ' (.inr t)) a + (z0 (P.σ' (.inr t))).val) - (P.Q' (.inr t) a + (z0 (.inr t)).val)) else 0) =
      (∑ k : K m, if S.iv (S.i₀, k) = ℓ then columns S.label (form ∘ S.w) S.i₀ k a
        ((S.Q (S.σ S.i₀) a + (z_old (S.σ S.i₀)).val) - (S.Q S.i₀ a + (z_old S.i₀).val)) else 0) +
      (∑ k : K m, if S.iv (S.i₁, k) = ℓ then columns S.label (form ∘ S.w) S.i₁ k a
        ((S.Q (S.σ S.i₁) a + (z_old (S.σ S.i₁)).val) - (S.Q S.i₁ a + (z_old S.i₁).val)) else 0) +
      (∑ k : K m, if S.iv (S.i₂, k) = ℓ then columns S.label (form ∘ S.w) S.i₂ k a
        ((S.Q (S.σ S.i₂) a + (z_old (S.σ S.i₂)).val) - (S.Q S.i₂ a + (z_old S.i₂).val)) else 0) := by
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
    simp_rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro k _
    have hiv0 : P.iv' (.inl S.i₀, k) = S.iv (S.i₁, k) := S.hiv_01 k
    have hiv1 : P.iv' (.inl S.i₁, k) = S.iv (S.i₁, k) := rfl
    have hiv2 : P.iv' (.inl S.i₂, k) = S.iv (S.i₁, k) := (S.hiv_12 k).symm
    have hivt (t : Fin (2 * r)) : P.iv' (.inr t, k) = S.iv (S.i₁, k) := rfl
    have hiv0_o : S.iv (S.i₀, k) = S.iv (S.i₁, k) := S.hiv_01 k
    have hiv2_o : S.iv (S.i₂, k) = S.iv (S.i₁, k) := (S.hiv_12 k).symm
    rw [hiv0, hiv1, hiv2, hiv0_o, hiv2_o]
    simp_rw [hivt]
    by_cases hℓ : S.iv (S.i₁, k) = ℓ
    · simp only [hℓ, ↓reduceIte]
      have hW0_ortho : OrthoFrame (left2 S.α₀) (fun k' => V3.refl (left2 S.α₁) (left2 S.α₀) (S.W₁ k')) :=
        S.hW₁_ortho.transport (left2_norm_sq S.α₀) (fun h => by
          have := congrArg (inner ℝ (left2 (m := m) S.α₀)) h
          rw [left2_norm_sq, left2_inner] at this
          exact (cos_ne_one_of_lt_pi S.hα01 (by linarith [S.hα12, S.hα02]))
            (by rw [show S.α₁ - S.α₀ = -(S.α₀ - S.α₁) by ring, cos_neg]; exact this))
      have hW2_ortho : OrthoFrame (left2 S.α₂) (fun k' => V3.refl (left2 S.α₁) (left2 S.α₂) (S.W₁ k')) :=
        S.hW₁_ortho.transport (left2_norm_sq S.α₂) (fun h => by
          have := congrArg (inner ℝ (left2 (m := m) S.α₂)) h
          rw [left2_norm_sq, left2_inner] at this
          exact (cos_ne_one_of_lt_pi S.hα12 (by linarith [S.hα01, S.hα02])) this)
      have hsel0 : select P.label' (.inl S.i₀) a = select P.label' (.inl S.i₁) a := by
        ext k'; exact congrArg a (S.hlab_01 k')
      have hsel2 : select P.label' (.inl S.i₂) a = select P.label' (.inl S.i₁) a := by
        ext k'; exact congrArg a (S.hlab_12 k').symm
      have hselt (t : Fin (2 * r)) : select P.label' (.inr t) a = select P.label' (.inl S.i₁) a := rfl
      set D := fderiv ℝ (radial (m := m)) (select P.label' (.inl S.i₁) a) ((Pi.basisFun ℝ (K m)) k)
      have hD0 : columns P.label' (form ∘ P.w') (.inl S.i₀) k a (left2 S.α₀) = D := by
        rw [columns_sphChart_vel hW0_ortho (show P.w' (.inl S.i₀) = _ from S.hw0) (hdiff (.inl S.i₀)) k, hsel0]
      have hD1 : columns P.label' (form ∘ P.w') (.inl S.i₁) k a (left2 S.α₁) = D :=
        columns_sphChart_vel S.hW₁_ortho (show P.w' (.inl S.i₁) = _ from S.hw1) (hdiff (.inl S.i₁)) k
      have hD2 : columns P.label' (form ∘ P.w') (.inl S.i₂) k a (left2 S.α₂) = D := by
        rw [columns_sphChart_vel hW2_ortho (show P.w' (.inl S.i₂) = _ from S.hw2) (hdiff (.inl S.i₂)) k, hsel2]
      have hDt (t : Fin (2 * r)) : columns P.label' (form ∘ P.w') (.inr t) k a (left2 (P.γ t)) = D := by
        rw [columns_sphChart_vel (P.W_new_ortho t) (rfl : P.w' (.inr t) = _) (hdiff (.inr t)) k, hselt t]
      have h_i0 :
          columns P.label' (form ∘ P.w') (.inl S.i₀) k a
            ((P.Q' (P.σ' (.inl S.i₀)) a + (z0 (P.σ' (.inl S.i₀))).val) - (P.Q' (.inl S.i₀) a + (z0 (.inl S.i₀)).val)) -
          columns S.label (form ∘ S.w) S.i₀ k a
            ((S.Q (S.σ S.i₀) a + (z_old (S.σ S.i₀)).val) - (S.Q S.i₀ a + (z_old S.i₀).val)) =
          (P.ε * P.c₀) * D := by
        have hσ0' : P.σ' (.inl S.i₀) = .inl S.i₁ := by
          change spliceFun S.σ S.i₁ P.hn (.inl S.i₀) = .inl S.i₁
          dsimp only [spliceFun]; rw [ite_eq_right S.h01_ne, S.hσ0]
        have hQ0' : P.Q' (.inl S.i₀) a = S.Q S.i₀ 0 := by
          dsimp only [Q']; rw [ite_eq_right S.h01_ne, ite_eq_right S.h02_ne, hQ0c]
        have hQ1' : P.Q' (.inl S.i₁) a = P.Q1 := by simp [Q']
        have hz0_1 : (z0 (.inl S.i₁)).val = 0 := by simp [z0]
        have hz_o1 : (z_old S.i₁).val = 0 := by simp [z_old]
        have hz0_0 : (z0 (.inl S.i₀)).val = (z_old S.i₀).val := by dsimp only [z0, z_old]; simp [S.h01_ne, S.h02_ne]
        have hcol_id : columns S.label (form ∘ S.w) S.i₀ k a = columns P.label' (form ∘ P.w') (.inl S.i₀) k a := rfl
        rw [hσ0', S.hσ0, hQ0', hQ1', hQ0c, hQ1c, hz0_1, hz_o1, hz0_0, hcol_id, ← map_sub]
        have hdiff_v : ((P.Q1 + 0) - (S.Q S.i₀ 0 + (z_old S.i₀).val)) -
            ((S.Q S.i₁ 0 + 0) - (S.Q S.i₀ 0 + (z_old S.i₀).val)) = (P.ε * P.c₀) • left2 S.α₀ := by
          rw [P.Q1_eq]; abel
        rw [hdiff_v, map_smul, smul_eq_mul, hD0]
      have h_i1 :
          columns P.label' (form ∘ P.w') (.inl S.i₁) k a
            ((P.Q' (P.σ' (.inl S.i₁)) a + (z0 (P.σ' (.inl S.i₁))).val) - (P.Q' (.inl S.i₁) a + (z0 (.inl S.i₁)).val)) -
          columns S.label (form ∘ S.w) S.i₁ k a
            ((S.Q (S.σ S.i₁) a + (z_old (S.σ S.i₁)).val) - (S.Q S.i₁ a + (z_old S.i₁).val)) =
          (P.ε * P.c₁) * D := by
        have hσ1' : P.σ' (.inl S.i₁) = .inr ⟨0, P.hn⟩ := by
          change spliceFun S.σ S.i₁ P.hn (.inl S.i₁) = .inr ⟨0, P.hn⟩; simp [spliceFun]
        have hcol_id : columns S.label (form ∘ S.w) S.i₁ k a = columns P.label' (form ∘ P.w') (.inl S.i₁) k a := rfl
        rw [hσ1', S.hσ1, hQ1c, hQ2c, hcol_id, ← map_sub]
        have hdiff_v : ((P.Q' (.inr ⟨0, P.hn⟩) a + (z0 (.inr ⟨0, P.hn⟩)).val) - (P.Q' (.inl S.i₁) a + (z0 (.inl S.i₁)).val)) -
            ((S.Q S.i₂ 0 + (z_old S.i₂).val) - (S.Q S.i₁ 0 + (z_old S.i₁).val)) = (P.ε * P.c₁) • left2 S.α₁ := by
          have hz_o1 : (z_old S.i₁).val = 0 := by simp [z_old]
          have hz_o2 : (z_old S.i₂).val = 0 := by simp [z_old, S.h12_ne.symm]
          have hz0_1 : (z0 (.inl S.i₁)).val = 0 := by simp [z0]
          have hz0_r : (z0 (.inr ⟨0, P.hn⟩)).val = 0 := rfl
          have hQ1' : P.Q' (.inl S.i₁) a = P.Q1 := by simp [Q']
          have hQr' : P.Q' (.inr ⟨0, P.hn⟩) a = P.Q2 := P.P_pt_zero
          rw [hz_o1, hz_o2, hz0_1, hz0_r, hQ1', hQr', add_zero, add_zero, add_zero, add_zero, P.hL1_eq]
          dsimp only [Q2]; rw [add_smul]; abel
        rw [hdiff_v, map_smul, smul_eq_mul, hD1]
      have h_i2 :
          columns P.label' (form ∘ P.w') (.inl S.i₂) k a
            ((P.Q' (P.σ' (.inl S.i₂)) a + (z0 (P.σ' (.inl S.i₂))).val) - (P.Q' (.inl S.i₂) a + (z0 (.inl S.i₂)).val)) -
          columns S.label (form ∘ S.w) S.i₂ k a
            ((S.Q (S.σ S.i₂) a + (z_old (S.σ S.i₂)).val) - (S.Q S.i₂ a + (z_old S.i₂).val)) =
          (P.ε * P.c₂) * D := by
        have hσ2' : P.σ' (.inl S.i₂) = .inl (S.σ S.i₂) := by
          change spliceFun S.σ S.i₁ P.hn (.inl S.i₂) = .inl (S.σ S.i₂)
          dsimp only [spliceFun]; rw [ite_eq_right S.h12_ne.symm]
        have hQ3' : P.Q' (.inl (S.σ S.i₂)) a = S.Q (S.σ S.i₂) a := by
          dsimp only [Q']; rw [ite_eq_right S.h23_ne1, ite_eq_right S.h23_ne2]
        have hz0_3 : (z0 (.inl (S.σ S.i₂))).val = (z_old (S.σ S.i₂)).val := by
          dsimp only [z0, z_old]; simp [S.h23_ne1, S.h23_ne2]
        have hcol_id : columns S.label (form ∘ S.w) S.i₂ k a = columns P.label' (form ∘ P.w') (.inl S.i₂) k a := rfl
        rw [hσ2', hQ3', hQ2c, hz0_3, hcol_id, ← map_sub]
        have hdiff_v : ((S.Q (S.σ S.i₂) a + (z_old (S.σ S.i₂)).val) - (P.Q' (.inl S.i₂) a + (z0 (.inl S.i₂)).val)) -
            ((S.Q (S.σ S.i₂) a + (z_old (S.σ S.i₂)).val) - (S.Q S.i₂ 0 + (z_old S.i₂).val)) =
            (P.ε * P.c₂) • left2 S.α₂ := by
          have hz_o2 : (z_old S.i₂).val = 0 := by simp [z_old, S.h12_ne.symm]
          have hz0_2 : (z0 (.inl S.i₂)).val = 0 := by simp [z0]
          have hQ2' : P.Q' (.inl S.i₂) a = P.P_pt (2 * r) := by
            dsimp only [Q']; rw [ite_eq_right S.h12_ne.symm, ite_eq_left rfl]
          rw [hz_o2, hz0_2, hQ2', add_zero, add_zero]
          have h1 : S.Q S.i₂ 0 - P.P_pt (2 * r) =
              (S.Q (S.σ S.i₂) 0 - P.P_pt (2 * r)) - (S.Q (S.σ S.i₂) 0 - S.Q S.i₂ 0) := by abel
          have h2 : S.Q S.i₂ 0 - P.P_pt (2 * r) = (P.ε * P.c₂) • left2 S.α₂ := by
            rw [h1, P.P_pt_last_to_i3, P.hL2_eq, add_smul]; abel
          calc (S.Q (S.σ S.i₂) a + (z_old (S.σ S.i₂)).val) - P.P_pt (2 * r) -
                ((S.Q (S.σ S.i₂) a + (z_old (S.σ S.i₂)).val) - S.Q S.i₂ 0)
              = S.Q S.i₂ 0 - P.P_pt (2 * r) := by abel
            _ = (P.ε * P.c₂) • left2 S.α₂ := h2
        rw [hdiff_v, map_smul, smul_eq_mul, hD2]
      have h_inr :
          ∑ t : Fin (2 * r), columns P.label' (form ∘ P.w') (.inr t) k a
            ((P.Q' (P.σ' (.inr t)) a + (z0 (P.σ' (.inr t))).val) - (P.Q' (.inr t) a + (z0 (.inr t)).val)) =
          ((2 * r : ℕ) : ℝ) * P.ε * D := by
        have hterm_t (t : Fin (2 * r)) :
            columns P.label' (form ∘ P.w') (.inr t) k a
              ((P.Q' (P.σ' (.inr t)) a + (z0 (P.σ' (.inr t))).val) - (P.Q' (.inr t) a + (z0 (.inr t)).val)) =
            P.ε * D := by
          have hstep_v : (P.Q' (P.σ' (.inr t)) a + (z0 (P.σ' (.inr t))).val) -
              (P.Q' (.inr t) a + (z0 (.inr t)).val) = P.ε • left2 (P.γ t) := by
            change (P.Q' (spliceFun S.σ S.i₁ P.hn (.inr t)) a + (z0 (spliceFun S.σ S.i₁ P.hn (.inr t))).val) -
              (P.P_pt t.val + 0) = P.ε • left2 (P.γ t)
            dsimp only [spliceFun]
            by_cases ht : t.val + 1 < 2 * r
            · rw [dite_eq_left ht]; simp only [Q', z0, ZeroMemClass.coe_zero, add_zero]
              exact P.P_pt_step t
            · rw [dite_eq_right ht, S.hσ1]
              have heq : 2 * r = t.val + 1 := by have := t.isLt; omega
              simp only [Q', z0, S.h12_ne.symm, ↓reduceIte, or_true, ZeroMemClass.coe_zero, add_zero]
              rw [show P.P_pt (2 * r) = P.P_pt (t.val + 1) from congrArg P.P_pt heq]; exact P.P_pt_step t
          rw [hstep_v, map_smul, smul_eq_mul, hDt t]
        simp [hterm_t, mul_assoc]
      have htot : (P.ε * P.c₀) * D + (P.ε * P.c₁) * D + (P.ε * P.c₂) * D + ((2 * r : ℕ) : ℝ) * P.ε * D = 0 := by
        have : (P.ε * P.c₀) * D + (P.ε * P.c₁) * D + (P.ε * P.c₂) * D + ((2 * r : ℕ) : ℝ) * P.ε * D =
            P.ε * (P.c₀ + P.c₁ + P.c₂ + ((2 * r : ℕ) : ℝ)) * D := by ring
        rw [this, P.hc_sum]; ring
      linarith
    · simp [hℓ]
  linarith

lemma openFamily (P : SubdivPack S r) :
    ∃ Ω : Set (E m), V3.Domain Ω ∧ OpenFamily F Ω (Fintype.card S.I + 2 * r) := by
  obtain ⟨Ω, hT, hConv, hnear⟩ :=
    glue_walls (fun x => P.Q' x 0) P.wallOf' P.G' P.W'_sm P.W'_conv P.W'_0 P.W'_sep
  have hdef (x : P.I') : Defining Ω (P.Q' x 0) (P.G' (P.wallOf' x)) := by
    refine ⟨P.W'_z x, ?_, ?_⟩
    · intro hzero
      have hneg := P.W'_lt x (P.σ' x) (P.wall'_diff x)
      rw [hzero, zero_apply] at hneg
      exact lt_irrefl _ hneg
    · filter_upwards [hnear x] with y hy
      exact ⟨(P.W'_sm (P.wallOf' x)).contDiffAt, hy⟩
  have hcontact : ContactData P.σ' (fun x => P.Q' x 0) (fun x => P.G' (P.wallOf' x)) :=
    supported_wall_contacts P.Q'_inj P.wall'_diff P.W'_sm P.W'_z P.W'_le P.W'_lt
  have hon : OnWalls P.σ' (pull P.label' (form ∘ P.w')) P.Q' P.B' (fun x => P.G' (P.wallOf' x)) :=
    ⟨hcontact, P.W'_along⟩
  have hcyc' : P.σ'.IsCycleOn (↑(Finset.univ : Finset P.I')) :=
    splicePerm_isCycleOn S.hcyc S.i₁ P.hn
  choose N' hN'0 hN'imm hN'ret using P.w'_realized
  have hconstr' : IntervalConstruction P.σ' P.label' P.iv' (pull P.label' (form ∘ P.w'))
      (columns P.label' (form ∘ P.w')) (directions P.label' N') P.Q' P.B' (fun x => P.G' (P.wallOf' x)) := by
    refine ⟨P.lab', P.iv'_surj, hcyc', immersed_system P.label' hN'imm, hon,
      by simp [Circular.J, K, mul_comm], by simpa only [K, Fintype.card_fin] using P.dim', ?_, P.dep'⟩
    intro x
    simpa only [directions, comp_apply, map_zero, hN'0] using P.center' x
  obtain ⟨X, Wvel, hmot, hdet, hX0⟩ := hconstr'.markedMotion S.hF (active_retains P.label' hN'ret)
  have hdefX (x : P.I') : Defining Ω (X x 0) (P.G' (P.wallOf' x)) := by rw [hX0 x]; exact hdef x
  have hstab := hmot.contact.convex_stable hT.2.2.1 hConv hdefX
  have hcard_dim : Module.finrank ℝ (Circular.Param m) = 2 * ((m + 1) - 1) := by
    rw [Module.finrank_pi ℝ]; simp [Circular.J, K, mul_comm]
  have hcard : Fintype.card P.I' = Fintype.card S.I + 2 * r := by simp [I']
  have hfam := hmot.family S.hF (by have := NeZero.pos m; omega) hcard_dim hcyc' hdet
    hT.2.2.1 hdefX hstab
  rw [hcard] at hfam
  exact ⟨Ω, ⟨hT, hConv⟩, hfam⟩

end SubdivPack

/-- Main universal `+ 2r` planar subdivision theorem on the fixed smooth norm `F`! -/
theorem SubdivInput.openFamily_add_even {m : ℕ} [NeZero m] {F : Gauge (m + 1)}
    (S : SubdivInput m F) (r : ℕ) :
    ∃ Ω : Set (E m), V3.Domain Ω ∧ OpenFamily F Ω (Fintype.card S.I + 2 * r) := by
  by_cases hr0 : r = 0
  · subst hr0; simpa using S.openFamily_base
  · obtain ⟨P⟩ := SubdivPack.exists_pack S (Nat.pos_of_ne_zero hr0)
    exact P.openFamily

end MinkowskiBilliard.V4.T1
