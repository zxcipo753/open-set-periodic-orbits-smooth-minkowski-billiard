module

public import MinkowskiBilliardLean.V4.DualWalls
public import MinkowskiBilliardLean.V4.FractionalFlow
public import MinkowskiBilliardLean.V4.IntervalAssembly

/-! Dual-parity (`ν = m + 1`) weighted switch schedule, complex holomorphic fractional flow,
    `a ∈ {0, 4}` 1-parameter flow stages, block frames, switch jump/pairing identities,
    and exact `2(m + 1)`-interval `rowSums ivOf = 0` stationarity theorem for `V4.Theorem1`. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff
namespace MinkowskiBilliard.V4.Dual

open V3 hiding E refl gridOf bendGapIn swSite markSite flipGapMid bendGapOut flipGapFinal
  markSite_inj swSite_inj swSite_ne_markSite MainRole mainRoleAux mainRole
  mainRole_markSite mainRole_swSite mainRole_eq_mark_iff mainRole_eq_sw_iff
  mainRole_pflip_iff mainRole_qbend_iff mainRole_plain_of_mod_ne
  SpecIdx specSiteLap specSiteLap_inj specAxis specAxes reserve_special_axes
  slotCount slotCount_pos Vert vert_ext instNonemptyVert stepFun stepPrevFun stepPerm
  vertRank stepPerm_pow_zero stepPerm_isCycleOn inSwitchInterval labelOf labels_step
  Wall instFintypeWall wallOf wallOf_step_ne activeSlotAux activeSlot planarSign
  planarSign_sq switch_false_slot_sign switch_true_slot_sign

open Real Circular Caps Assembly

/-! ### Section 1: Dual-Parity (`ν = m + 1`) Weighted Switch Schedule & Fractional Flow -/

section DualSwitchSchedule

variable {m : ℕ} [NeZero m]

/-- Weight `w_0 = 2`, `w_j = 1` (`j ≥ 1`) accounting for the duplicate coordinate-`0` switch pair. -/
def dualWeight (j : Fin m) : ℝ := if j.val = 0 then 2 else 1

def swCentralDual (β : ℝ) (m : ℕ) : ℝ := sin β ^ 2 / (4 * ((m : ℝ) + 2))

/-- Weighted transfer vanishes on `i = m` (`(m, true)` has zero intervening blocks!) and acts on `i < m`. -/
def swTransferDual (β : ℝ) (i : Fin (m + 1)) (u : U m) : ℝ :=
  if i.val < m then
    2 * swCentralDual β m * ∑ j ∈ Finset.univ.erase (coordOf i), dualWeight j / (1 + rho j u)
  else 0

def swFactorDual (β : ℝ) (hβ0 : 0 < β) (hβ1 : β < π / 2) (i : Fin (m + 1)) (b : Bool) (u : U m) : ℝ :=
  swCoeff β hβ0 hβ1 b (ratio (coordOf i) u) / rho (coordOf i) u - (if b then swTransferDual β i u else 0)

def swDeficitDual (β : ℝ) (hβ0 : 0 < β) (hβ1 : β < π / 2) (i : Fin (m + 1)) (b : Bool) (u : U m) : ℝ :=
  swCentralDual β m * (1 - rho (coordOf i) u) + (u (coordOf i)) ^ 2 * swFactorDual β hβ0 hβ1 i b u

def swGainDual (β : ℝ) (hβ0 : 0 < β) (hβ1 : β < π / 2) (i : Fin (m + 1)) (b : Bool) (u : U m) : ℝ :=
  swFactorDual β hβ0 hβ1 i b u / swCentralDual β m

def swRemainingDual (β : ℝ) (hβ0 : 0 < β) (hβ1 : β < π / 2) (i : Fin (m + 1)) (b : Bool) (u : U m) : ℝ :=
  rho (coordOf i) u - (u (coordOf i)) ^ 2 * swGainDual β hβ0 hβ1 i b u

def swScaleSqDual (β : ℝ) (hβ0 : 0 < β) (hβ1 : β < π / 2) (i : Fin (m + 1)) (b : Bool) (u : U m) : ℝ :=
  swGainDual β hβ0 hβ1 i b u * (rho (coordOf i) u + swRemainingDual β hβ0 hβ1 i b u)

def swScaleDual (β : ℝ) (hβ0 : 0 < β) (hβ1 : β < π / 2) (i : Fin (m + 1)) (b : Bool) (u : U m) : ℝ :=
  √(swScaleSqDual β hβ0 hβ1 i b u)

def swTargetDual (β : ℝ) (hβ0 : 0 < β) (hβ1 : β < π / 2) (i : Fin (m + 1)) (b : Bool) : U m → U m :=
  adjust (coordOf i) (swScaleDual β hβ0 hβ1 i b)

omit [NeZero m] in
theorem swCentralDual_pos {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < π / 2) (m : ℕ) :
    0 < swCentralDual β m := by
  unfold swCentralDual
  have hsin : 0 < sin β := sin_pos_of_pos_of_lt_pi hβ0 (by linarith [pi_pos])
  positivity

theorem dualWeight_sum_erase_le (k : Fin m) :
    ∑ j ∈ Finset.univ.erase k, dualWeight j ≤ (m : ℝ) := by
  have htot : ∑ j : Fin m, dualWeight j = (m : ℝ) + 1 := by
    let z0 : Fin m := ⟨0, NeZero.pos m⟩
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ z0)]
    have hz0 : dualWeight z0 = 2 := by simp [dualWeight, z0]
    have hrest : ∑ j ∈ Finset.univ.erase z0, dualWeight j = ((m - 1 : ℕ) : ℝ) := by
      have hcongr : ∑ j ∈ Finset.univ.erase z0, dualWeight j =
          ∑ _j ∈ Finset.univ.erase z0, (1 : ℝ) := by
        apply Finset.sum_congr rfl; intro j hj
        have hne : j ≠ z0 := (Finset.mem_erase.mp hj).1
        have hval : j.val ≠ 0 := fun h => hne (Fin.ext h)
        simp [dualWeight, hval]
      rw [hcongr, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    have hm1 : 1 ≤ m := NeZero.one_le
    rw [hz0, hrest, Nat.cast_sub hm1, Nat.cast_one]; ring
  have hk_ge : (1 : ℝ) ≤ dualWeight k := by unfold dualWeight; split_ifs <;> norm_num
  have hadd := Finset.add_sum_erase Finset.univ dualWeight (Finset.mem_univ k)
  linarith

theorem swTransferDual_zero_le {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < π / 2) (i : Fin (m + 1)) :
    swTransferDual β i 0 ≤ swCentralDual β m * (m : ℝ) := by
  have hc : 0 < swCentralDual β m := swCentralDual_pos hβ0 hβ1 m
  unfold swTransferDual
  by_cases hlt : i.val < m
  · rw [ite_eq_left hlt]
    have hsum : ∑ j ∈ Finset.univ.erase (coordOf i), dualWeight j / (1 + rho j (0 : U m)) =
        (∑ j ∈ Finset.univ.erase (coordOf i), dualWeight j) / 2 := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl; intro j _
      rw [rho_zero]; ring
    rw [hsum]
    have hle := dualWeight_sum_erase_le (coordOf i)
    nlinarith
  · rw [ite_eq_right hlt]; positivity

theorem swFactorDual_zero_ge {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < π / 2) (i : Fin (m + 1)) (b : Bool) :
    swCentralDual β m * ((m : ℝ) + 4) ≤ swFactorDual β hβ0 hβ1 i b 0 := by
  have hsin : 0 < sin β := sin_pos_of_pos_of_lt_pi hβ0 (by linarith [pi_pos])
  have hsin2 : 0 < sin β ^ 2 := sq_pos_of_pos hsin
  have htr_le := swTransferDual_zero_le hβ0 hβ1 i
  have htr_nn : 0 ≤ swTransferDual β i 0 := by
    unfold swTransferDual
    by_cases hlt : i.val < m
    · rw [ite_eq_left hlt]
      have hc := swCentralDual_pos hβ0 hβ1 m
      refine mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ => ?_)
      rw [rho_zero]
      have : (0 : ℝ) ≤ dualWeight j := by unfold dualWeight; split_ifs <;> norm_num
      positivity
    · rw [ite_eq_right hlt]
  rw [swFactorDual, ratio_zero, swCoeff_zero, rho_zero, div_one]
  have hhalf : sin β ^ 2 / 2 = swCentralDual β m * (2 * ((m : ℝ) + 2)) := by
    unfold swCentralDual; field_simp; ring
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, sub_zero]
    rw [hhalf]
    have hc := swCentralDual_pos hβ0 hβ1 m
    nlinarith [Nat.cast_nonneg (α := ℝ) m]
  · simp only [↓reduceIte]
    rw [hhalf]
    nlinarith [swCentralDual_pos hβ0 hβ1 m]

theorem swFactorDual_pos {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < π / 2) (i : Fin (m + 1)) (b : Bool) :
    0 < swFactorDual β hβ0 hβ1 i b 0 := by
  have h1 := swFactorDual_zero_ge hβ0 hβ1 i b
  have hc := swCentralDual_pos hβ0 hβ1 m
  have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  nlinarith

theorem swScaleDual_zero_gt_two {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < π / 2)
    (i : Fin (m + 1)) (b : Bool) :
    2 < swScaleDual β hβ0 hβ1 i b 0 := by
  have hc := swCentralDual_pos hβ0 hβ1 m
  have hf := swFactorDual_zero_ge hβ0 hβ1 i b
  have hgain : (m : ℝ) + 4 ≤ swGainDual β hβ0 hβ1 i b 0 := by
    unfold swGainDual
    rw [le_div_iff₀ hc]
    linarith
  have hsq : 4 < swScaleSqDual β hβ0 hβ1 i b 0 := by
    unfold swScaleSqDual swRemainingDual
    simp only [rho_zero, Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      zero_mul, sub_zero]
    have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    linarith
  have h2 : (2 : ℝ) = Real.sqrt 4 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [h2, swScaleDual]
  exact Real.sqrt_lt_sqrt (by norm_num) hsq

theorem swTransferDual_smooth (β : ℝ) (i : Fin (m + 1)) :
    ∀ᶠ u in 𝓝 (0 : U m), ContDiffAt ℝ ∞ (swTransferDual β i) u := by
  unfold swTransferDual
  by_cases hlt : i.val < m
  · simp only [hlt, ↓reduceIte]
    filter_upwards [eventually_all.mpr (fun j : K m => rho_near j)] with u h
    apply contDiffAt_const.mul
    apply ContDiffAt.sum
    intro j _
    exact contDiffAt_const.div (contDiffAt_const.add (h j).1) (add_pos one_pos (h j).2.1).ne'
  · simp only [hlt, ↓reduceIte]
    exact Eventually.of_forall fun _ => contDiffAt_const

theorem swFactorDual_smooth {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < π / 2)
    (i : Fin (m + 1)) (b : Bool) :
    ∀ᶠ u in 𝓝 (0 : U m), ContDiffAt ℝ ∞ (swFactorDual β hβ0 hβ1 i b) u := by
  filter_upwards [rho_near (coordOf i), ratio_smooth (coordOf i),
    (ratio_limit (coordOf i)).eventually (swCoeff_law β hβ0 hβ1 b),
    swTransferDual_smooth β i] with u hr hs hc ht
  apply ((hc.1.comp _ hs).div hr.1 hr.2.1.ne').sub
  cases b
  · exact contDiffAt_const
  · exact ht

theorem swDeficitDual_eq {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < π / 2)
    (i : Fin (m + 1)) (b : Bool) :
    ∀ᶠ u in 𝓝 (0 : U m), swDeficitDual β hβ0 hβ1 i b u =
      swCentralDual β m * (1 - rho (coordOf i) u) + rho (coordOf i) u * swD β b (angle (coordOf i) u) -
        (if b then (u (coordOf i)) ^ 2 * swTransferDual β i u else 0) := by
  filter_upwards [rho_near (coordOf i),
    (ratio_limit (coordOf i)).eventually (swCoeff_law β hβ0 hβ1 b)] with u hr hc
  have hp := hr.2.1.ne'
  rw [swDeficitDual, swFactorDual, angle, hc.2, ratio]
  cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> field_simp [hp] <;> ring

theorem swDeficitDual_m_true {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < π / 2) :
    ∀ᶠ u in 𝓝 (0 : U m),
      swDeficitDual β hβ0 hβ1 ⟨m, Nat.lt_succ_self m⟩ true u =
        swCentralDual β m * (1 - rho ⟨0, NeZero.pos m⟩ u) +
          rho ⟨0, NeZero.pos m⟩ u * swD β true (angle ⟨0, NeZero.pos m⟩ u) := by
  filter_upwards [swDeficitDual_eq hβ0 hβ1 ⟨m, Nat.lt_succ_self m⟩ true] with u hu
  have hc0 : coordOf (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)) = ⟨0, NeZero.pos m⟩ := by
    unfold coordOf; rw [dite_eq_right (lt_irrefl m)]
  have htr : swTransferDual β ⟨m, Nat.lt_succ_self m⟩ u = 0 := by
    unfold swTransferDual; rw [ite_eq_right (lt_irrefl m)]
  rw [hu, hc0, htr]; simp

theorem swTotalDual_transfer (β : ℝ) :
    ∀ᶠ u in 𝓝 (0 : U m), ∑ i : Fin (m + 1), (u (coordOf i)) ^ 2 * swTransferDual β i u =
      2 * swCentralDual β m * ∑ i : Fin (m + 1), (1 - rho (coordOf i) u) := by
  filter_upwards [eventually_all.mpr (fun j : K m => rho_near j)] with u h
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
  have hlast_tr : swTransferDual β (Fin.last m) u = 0 := by
    unfold swTransferDual; simp
  have hlast_c : coordOf (Fin.last m) = ⟨0, NeZero.pos m⟩ := by
    unfold coordOf; simp
  have hcast_c (k : Fin m) : coordOf (Fin.castSucc k) = k := by
    unfold coordOf; simp [k.isLt]
  rw [hlast_tr, mul_zero, add_zero, hlast_c]
  have hstep1 : ∑ k : Fin m, (u (coordOf k.castSucc)) ^ 2 * swTransferDual β k.castSucc u =
      2 * swCentralDual β m *
        ∑ k : Fin m, ∑ j ∈ Finset.univ.erase k, (u k) ^ 2 * (dualWeight j / (1 + rho j u)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro k _
    rw [hcast_c k]
    unfold swTransferDual
    simp only [Fin.val_castSucc, k.isLt, ↓reduceIte, hcast_c k]
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro j _; ring
  rw [hstep1]
  congr 1
  have hswap : ∑ k : Fin m, ∑ j ∈ Finset.univ.erase k, (u k) ^ 2 * (dualWeight j / (1 + rho j u)) =
      ∑ j : Fin m, ∑ k ∈ Finset.univ.erase j, (u k) ^ 2 * (dualWeight j / (1 + rho j u)) := by
    have h1 (k : Fin m) : ∑ j ∈ Finset.univ.erase k, (u k) ^ 2 * (dualWeight j / (1 + rho j u)) =
        ∑ j : Fin m, if j ≠ k then (u k) ^ 2 * (dualWeight j / (1 + rho j u)) else 0 := by
      rw [← Finset.sum_filter]; congr 1; ext j; simp
    have h2 (j : Fin m) : ∑ k ∈ Finset.univ.erase j, (u k) ^ 2 * (dualWeight j / (1 + rho j u)) =
        ∑ k : Fin m, if k ≠ j then (u k) ^ 2 * (dualWeight j / (1 + rho j u)) else 0 := by
      rw [← Finset.sum_filter]; congr 1; ext k; simp
    simp_rw [h1, h2]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro j _
    apply Finset.sum_congr rfl; intro k _
    by_cases hkj : k = j <;> simp [hkj, Ne.symm]
  rw [hswap]
  have hsimp : ∑ j : Fin m, ∑ k ∈ Finset.univ.erase j, (u k) ^ 2 * (dualWeight j / (1 + rho j u)) =
      ∑ j : Fin m, dualWeight j * (1 - rho j u) := by
    apply Finset.sum_congr rfl; intro j _
    rw [← Finset.sum_mul]
    have hpas : ∑ k ∈ Finset.univ.erase j, (u k) ^ 2 = 1 - (rho j u) ^ 2 := by
      have h1 := (h j).2.2; unfold passive at h1; linarith
    have hden : 1 + rho j u ≠ 0 := (add_pos one_pos (h j).2.1).ne'
    rw [hpas]
    field_simp [hden]
    ring
  rw [hsimp]
  let z0 : Fin m := ⟨0, NeZero.pos m⟩
  have hdecomp : ∑ j : Fin m, dualWeight j * (1 - rho j u) =
      (∑ j : Fin m, (1 - rho j u)) + (1 - rho z0 u) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ z0)]
    conv_rhs => rw [← Finset.add_sum_erase _ _ (Finset.mem_univ z0)]
    have hz0 : dualWeight z0 = 2 := by simp [dualWeight, z0]
    have hrest : ∑ j ∈ Finset.univ.erase z0, dualWeight j * (1 - rho j u) =
        ∑ j ∈ Finset.univ.erase z0, (1 - rho j u) := by
      apply Finset.sum_congr rfl; intro j hj
      have hne : j.val ≠ 0 := fun h0 => (Finset.mem_erase.mp hj).1 (Fin.ext h0)
      simp [dualWeight, hne]
    rw [hz0, hrest]; ring
  rw [hdecomp]
  congr 1
  apply Finset.sum_congr rfl; intro k _; rw [hcast_c k]

theorem swGrandDual_cancel {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < π / 2) :
    ∀ᶠ p : U m × U m in 𝓝 0,
      ∑ i : Fin (m + 1), (swDeficitDual β hβ0 hβ1 i false (Function.update p.1 (coordOf i) (p.2 (coordOf i))) +
        swDeficitDual β hβ0 hβ1 i true p.1) =
      ∑ i : Fin (m + 1), rho (coordOf i) p.1 *
        swH β (angle (coordOf i) (Function.update p.1 (coordOf i) (p.2 (coordOf i))))
          (β + angle (coordOf i) p.1) := by
  have hf (i : Fin (m + 1)) :
      Tendsto (fun p : U m × U m => Function.update p.1 (coordOf i) (p.2 (coordOf i))) (𝓝 0) (𝓝 0) := by
    have hc : Continuous (fun p : U m × U m => Function.update p.1 (coordOf i) (p.2 (coordOf i))) := by
      apply continuous_pi; intro k
      by_cases hk : k = coordOf i
      · subst hk; simp only [Function.update_self]
        exact (continuous_apply (coordOf i) : Continuous fun u : U m => u (coordOf i)).comp continuous_snd
      · simp only [Function.update_of_ne hk]
        exact (continuous_apply k : Continuous fun u : U m => u k).comp continuous_fst
    have h0 : Function.update ((0 : U m × U m).1) (coordOf i) ((0 : U m × U m).2 (coordOf i)) = 0 := by
      ext k; by_cases hk : k = coordOf i <;> simp [hk]
    simpa only [h0] using hc.tendsto 0
  have h1 := eventually_all.mpr fun i : Fin (m + 1) =>
    (hf i).eventually (swDeficitDual_eq hβ0 hβ1 i false)
  have h2 := eventually_all.mpr fun i : Fin (m + 1) =>
    (continuous_fst.tendsto (0 : U m × U m)).eventually (swDeficitDual_eq hβ0 hβ1 i true)
  have h3 := (continuous_fst.tendsto (0 : U m × U m)).eventually (swTotalDual_transfer (m := m) β)
  filter_upwards [h1, h2, h3] with p hp1 hp2 hp3
  have hrho (i : Fin (m + 1)) :
      rho (coordOf i) (Function.update p.1 (coordOf i) (p.2 (coordOf i))) = rho (coordOf i) p.1 :=
    rho_same (coordOf i) fun j hj => by simp [hj]
  calc ∑ i : Fin (m + 1), (swDeficitDual β hβ0 hβ1 i false (Function.update p.1 (coordOf i) (p.2 (coordOf i))) +
        swDeficitDual β hβ0 hβ1 i true p.1)
      = ∑ i : Fin (m + 1), (2 * swCentralDual β m * (1 - rho (coordOf i) p.1) +
          rho (coordOf i) p.1 * (swD β false (angle (coordOf i) (Function.update p.1 (coordOf i) (p.2 (coordOf i)))) +
            swD β true (angle (coordOf i) p.1)) - (p.1 (coordOf i)) ^ 2 * swTransferDual β i p.1) := by
          apply Finset.sum_congr rfl; intro i _
          rw [hp1 i, hp2 i, hrho i]; simp only [Bool.false_eq_true, ↓reduceIte]; ring
    _ = 2 * swCentralDual β m * (∑ i : Fin (m + 1), (1 - rho (coordOf i) p.1)) +
        (∑ i : Fin (m + 1), rho (coordOf i) p.1 *
          (swD β false (angle (coordOf i) (Function.update p.1 (coordOf i) (p.2 (coordOf i)))) +
            swD β true (angle (coordOf i) p.1))) -
        (∑ i : Fin (m + 1), (p.1 (coordOf i)) ^ 2 * swTransferDual β i p.1) := by
          rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    _ = ∑ i : Fin (m + 1), rho (coordOf i) p.1 *
          swH β (angle (coordOf i) (Function.update p.1 (coordOf i) (p.2 (coordOf i))))
            (β + angle (coordOf i) p.1) := by
          rw [hp3, add_sub_cancel_left]
          apply Finset.sum_congr rfl; intro i _
          rw [swH_sep]

theorem swScaleDual_near {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < π / 2)
    (i : Fin (m + 1)) (b : Bool) :
    ∀ᶠ u in 𝓝 (0 : U m),
      ContDiffAt ℝ ∞ (swScaleDual β hβ0 hβ1 i b) u ∧
      swScaleDual β hβ0 hβ1 i b u ^ 2 = swScaleSqDual β hβ0 hβ1 i b u ∧
      0 < swRemainingDual β hβ0 hβ1 i b u := by
  have hsm : ∀ᶠ u in 𝓝 (0 : U m),
      ContDiffAt ℝ ∞ (swRemainingDual β hβ0 hβ1 i b) u ∧
      ContDiffAt ℝ ∞ (swScaleSqDual β hβ0 hβ1 i b) u := by
    filter_upwards [rho_near (coordOf i), swFactorDual_smooth hβ0 hβ1 i b] with u hr hf
    have hg : ContDiffAt ℝ ∞ (swGainDual β hβ0 hβ1 i b) u := hf.div_const _
    have he : ContDiffAt ℝ ∞ (swRemainingDual β hβ0 hβ1 i b) u :=
      hr.1.sub (((show ContDiffAt ℝ ∞ (fun x : U m => x (coordOf i)) u by fun_prop).pow 2).mul hg)
    exact ⟨he, hg.mul (hr.1.add he)⟩
  obtain ⟨hr0, hs0⟩ := hsm.self_of_nhds
  have hrem0 : 0 < swRemainingDual β hβ0 hβ1 i b 0 := by
    unfold swRemainingDual; simp [rho_zero]
  have hsq0 : 0 < swScaleSqDual β hβ0 hβ1 i b 0 := by
    have hgt := swScaleDual_zero_gt_two hβ0 hβ1 i b
    unfold swScaleDual at hgt
    by_contra hle; push Not at hle
    rw [Real.sqrt_eq_zero_of_nonpos hle] at hgt; linarith
  filter_upwards [hsm, hr0.continuousAt.eventually (lt_mem_nhds hrem0),
    hs0.continuousAt.eventually (lt_mem_nhds hsq0)] with u hd hp hq
  exact ⟨hd.2.sqrt hq.ne', Real.sq_sqrt hq.le, hp⟩

theorem swTargetDual_cost {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < π / 2)
    (i : Fin (m + 1)) (b : Bool) :
    ∀ᶠ u in 𝓝 (0 : U m),
      swCentralDual β m * (1 - radial (swTargetDual β hβ0 hβ1 i b u)) =
        swDeficitDual β hβ0 hβ1 i b u := by
  have hsm : ∀ᶠ u in 𝓝 (0 : U m), ContDiffAt ℝ ∞ (swTargetDual β hβ0 hβ1 i b) u :=
    (swScaleDual_near hβ0 hβ1 i b).mono fun _ h => smooth_dilate (coordOf i) h.1 contDiffAt_id
  have ht : Tendsto (swTargetDual β hβ0 hβ1 i b) (𝓝 0) (𝓝 0) := by
    have h0 : swTargetDual β hβ0 hβ1 i b 0 = 0 := adjust_zero _ _
    simpa only [h0] using hsm.self_of_nhds.continuousAt.tendsto
  filter_upwards [ht.eventually radial_near, swScaleDual_near hβ0 hβ1 i b,
    ht.eventually (rho_near (coordOf i))] with u hr hs hq
  have he : radial (swTargetDual β hβ0 hβ1 i b u) = swRemainingDual β hβ0 hβ1 i b u := by
    rw [← sq_eq_sq₀ hr.2.1.le hs.2.2.le, hr.2.2, split_norm (coordOf i), ← sub_sub,
      ← hq.2.2, swTargetDual, adjust, dilate]
    unfold dilate
    have hrho_eq : rho (coordOf i) (fun j => if j = coordOf i then swScaleDual β hβ0 hβ1 i b u * u (coordOf i) else u j) =
        rho (coordOf i) u := rho_same (coordOf i) fun j hj => by simp [hj]
    rw [hrho_eq, ite_eq_left rfl, mul_pow, hs.2.1, swScaleSqDual, swRemainingDual]; ring
  rw [he, swRemainingDual, swDeficitDual, swGainDual]
  have hc := (swCentralDual_pos hβ0 hβ1 m).ne'
  field_simp [hc]; ring

/-! #### Complex Holomorphic Extension of `swScaleDual` & `exists_dualFlowData` -/

def swTransferDualC (β : ℝ) (i : Fin (m + 1)) (z : UC m) : ℂ :=
  if i.val < m then
    (2 * swCentralDual β m : ℂ) * ∑ j ∈ Finset.univ.erase (coordOf i),
      (dualWeight j : ℂ) / (1 + rhoC j z)
  else 0

def swFactorDualC (β : ℝ) (i : Fin (m + 1)) (b : Bool) (z : UC m) : ℂ :=
  swCoeffC β b (ratioC (coordOf i) z) / rhoC (coordOf i) z -
    (if b then swTransferDualC β i z else 0)

def swGainDualC (β : ℝ) (i : Fin (m + 1)) (b : Bool) (z : UC m) : ℂ :=
  swFactorDualC β i b z / (swCentralDual β m : ℂ)

def swRemainingDualC (β : ℝ) (i : Fin (m + 1)) (b : Bool) (z : UC m) : ℂ :=
  rhoC (coordOf i) z - (z (coordOf i)) ^ 2 * swGainDualC β i b z

def swScaleSqDualC (β : ℝ) (i : Fin (m + 1)) (b : Bool) (z : UC m) : ℂ :=
  swGainDualC β i b z * (rhoC (coordOf i) z + swRemainingDualC β i b z)

def swScaleDualC (β : ℝ) (i : Fin (m + 1)) (b : Bool) (z : UC m) : ℂ :=
  sqrtC (swScaleSqDualC β i b z)

theorem swScaleDualC_ofReal_and_smooth {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < Real.pi / 2)
    (i : Fin (m + 1)) (b : Bool) :
    (∀ᶠ z in 𝓝 (0 : UC m), ContDiffAt ℂ ∞ (swScaleDualC β i b) z) ∧
    swScaleDualC β i b 0 = (swScaleDual β hβ0 hβ1 i b 0 : ℂ) ∧
    (∀ᶠ u : U m in 𝓝 0, swScaleDualC β i b (ofRealCLM m u) = (swScaleDual β hβ0 hβ1 i b u : ℂ)) := by
  have hrho_all_ev : ∀ᶠ z in 𝓝 (0 : UC m),
      ∀ j : Fin m, ContDiffAt ℂ ∞ (rhoC j) z ∧ rhoC j z ≠ 0 ∧ 1 + rhoC j z ≠ 0 :=
    eventually_all.mpr fun j => rhoC_contDiffAt_eventually j
  have hrat_cd_ev : ∀ᶠ z in 𝓝 (0 : UC m), ContDiffAt ℂ ∞ (ratioC (coordOf i)) z :=
    hrho_all_ev.mono fun z hz =>
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin m => ℂ) (coordOf i)).contDiff.contDiffAt).div
        (hz (coordOf i)).1 (hz (coordOf i)).2.1
  have hrat_t : Tendsto (ratioC (coordOf i)) (𝓝 (0 : UC m)) (𝓝 0) := by
    have h0 : ratioC (coordOf i) (0 : UC m) = 0 := by simp [ratioC]
    simpa [h0] using hrat_cd_ev.self_of_nhds.continuousAt.tendsto
  have htr_cd_ev : ∀ᶠ z in 𝓝 (0 : UC m), ContDiffAt ℂ ∞ (swTransferDualC β i) z := by
    unfold swTransferDualC
    by_cases hlt : i.val < m
    · simp only [hlt, ↓reduceIte]
      exact hrho_all_ev.mono fun z hz =>
        contDiffAt_const.mul (ContDiffAt.sum fun j _ => contDiffAt_const.div (contDiffAt_const.add (hz j).1) (hz j).2.2)
    · simp only [hlt, ↓reduceIte]
      exact Eventually.of_forall fun _ => contDiffAt_const
  have hfac_cd_ev : ∀ᶠ z in 𝓝 (0 : UC m), ContDiffAt ℂ ∞ (swFactorDualC β i b) z := by
    filter_upwards [hrho_all_ev, hrat_cd_ev, hrat_t.eventually (swCoeffC_contDiffAt_eventually β b), htr_cd_ev]
      with z hz hrat hc htr
    have h2 : ContDiffAt ℂ ∞ (fun w : UC m => swCoeffC β b (ratioC (coordOf i) w) / rhoC (coordOf i) w) z :=
      (hc.comp z hrat).div (hz (coordOf i)).1 (hz (coordOf i)).2.1
    cases b
    · have heq : swFactorDualC β i false = fun w => swCoeffC β false (ratioC (coordOf i) w) / rhoC (coordOf i) w := by
        funext w; simp [swFactorDualC]
      rw [heq]; exact h2
    · exact h2.sub htr
  have hsq_cd_ev : ∀ᶠ z in 𝓝 (0 : UC m), ContDiffAt ℂ ∞ (swScaleSqDualC β i b) z := by
    filter_upwards [hrho_all_ev, hfac_cd_ev] with z hz hfac
    have hgain : ContDiffAt ℂ ∞ (swGainDualC β i b) z := hfac.div_const _
    have hrem : ContDiffAt ℂ ∞ (swRemainingDualC β i b) z :=
      (hz (coordOf i)).1.sub
        ((((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin m => ℂ) (coordOf i)).contDiff.contDiffAt).pow 2).mul hgain)
    exact hgain.mul ((hz (coordOf i)).1.add hrem)
  have hsq_cd : ContDiffAt ℂ ∞ (swScaleSqDualC β i b) (0 : UC m) := hsq_cd_ev.self_of_nhds
  have hsq_ofReal : ∀ᶠ u : U m in 𝓝 0,
      swScaleSqDualC β i b (ofRealCLM m u) = (swScaleSqDual β hβ0 hβ1 i b u : ℂ) := by
    have hrho_all : ∀ᶠ u : U m in 𝓝 0, ∀ j : Fin m, rhoC j (ofRealCLM m u) = (rho j u : ℂ) :=
      eventually_all.mpr fun j => rhoC_ofReal j
    filter_upwards [hrho_all, (ratio_limit (coordOf i)).eventually (swCoeffC_ofReal hβ0 hβ1 b)] with u hru hcu
    have hrat_eq : ratioC (coordOf i) (ofRealCLM m u) = (ratio (coordOf i) u : ℂ) := by
      unfold ratioC ratio; rw [ofRealCLM_apply, hru (coordOf i)]; push_cast; rfl
    have htr_eq : swTransferDualC β i (ofRealCLM m u) = (swTransferDual β i u : ℂ) := by
      unfold swTransferDualC swTransferDual
      by_cases hlt : i.val < m
      · simp only [hlt, ↓reduceIte, hru]; push_cast; rfl
      · simp only [hlt, ↓reduceIte]; push_cast; rfl
    have hfac_eq : swFactorDualC β i b (ofRealCLM m u) = (swFactorDual β hβ0 hβ1 i b u : ℂ) := by
      unfold swFactorDualC swFactorDual
      rw [hrat_eq, hcu, hru (coordOf i), htr_eq]
      cases b <;> simp
    have hgain_eq : swGainDualC β i b (ofRealCLM m u) = (swGainDual β hβ0 hβ1 i b u : ℂ) := by
      unfold swGainDualC swGainDual; rw [hfac_eq]; push_cast; rfl
    have hrem_eq : swRemainingDualC β i b (ofRealCLM m u) = (swRemainingDual β hβ0 hβ1 i b u : ℂ) := by
      unfold swRemainingDualC swRemainingDual; rw [hru (coordOf i), ofRealCLM_apply, hgain_eq]; push_cast; rfl
    unfold swScaleSqDualC swScaleSqDual
    rw [hgain_eq, hru (coordOf i), hrem_eq]; push_cast; rfl
  have hsq0_pos : 0 < swScaleSqDual β hβ0 hβ1 i b 0 := by
    have hgt := swScaleDual_zero_gt_two hβ0 hβ1 i b
    unfold swScaleDual at hgt
    by_contra hle; push Not at hle
    rw [Real.sqrt_eq_zero_of_nonpos hle] at hgt; linarith
  have hsq0_eq : swScaleSqDualC β i b 0 = (swScaleSqDual β hβ0 hβ1 i b 0 : ℂ) := by
    have h0 := hsq_ofReal.self_of_nhds
    rwa [map_zero] at h0
  have hsq_slit : ∀ᶠ z in 𝓝 (0 : UC m), swScaleSqDualC β i b z ∈ Complex.slitPlane :=
    hsq_cd.continuousAt.eventually (Complex.isOpen_slitPlane.mem_nhds
      (by rw [hsq0_eq]; exact Or.inl (by simp [hsq0_pos])))
  have hsc_cd : ∀ᶠ z in 𝓝 (0 : UC m), ContDiffAt ℂ ∞ (swScaleDualC β i b) z := by
    filter_upwards [hsq_cd_ev, hsq_slit] with z hz hs
    exact (sqrtC_contDiffAt hs).comp z hz
  have hsc_0 : swScaleDualC β i b 0 = (swScaleDual β hβ0 hβ1 i b 0 : ℂ) := by
    unfold swScaleDualC swScaleDual; rw [hsq0_eq, sqrtC_ofReal hsq0_pos]
  have hsq_pos_ev : ∀ᶠ u : U m in 𝓝 0, 0 < swScaleSqDual β hβ0 hβ1 i b u := by
    have hc := ((swScaleDual_near hβ0 hβ1 i b).self_of_nhds.1.pow 2).continuousAt
    have heq : ∀ᶠ u in 𝓝 (0 : U m), swScaleDual β hβ0 hβ1 i b u ^ 2 = swScaleSqDual β hβ0 hβ1 i b u :=
      (swScaleDual_near hβ0 hβ1 i b).mono fun _ h => h.2.1
    have hc' : ContinuousAt (swScaleSqDual β hβ0 hβ1 i b) 0 := hc.congr heq
    exact hc'.eventually (lt_mem_nhds hsq0_pos)
  have hsc_real : ∀ᶠ u : U m in 𝓝 0,
      swScaleDualC β i b (ofRealCLM m u) = (swScaleDual β hβ0 hβ1 i b u : ℂ) := by
    filter_upwards [hsq_ofReal, hsq_pos_ev] with u hu hpos
    unfold swScaleDualC swScaleDual; rw [hu, sqrtC_ofReal hpos]
  exact ⟨hsc_cd, hsc_0, hsc_real⟩

abbrev DualFlowData {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < Real.pi / 2)
    (i : Fin (m + 1)) (b : Bool) (r_tgt : ℝ) :=
  ScaleFlowData (m := m) (coordOf i) (swScaleDual β hβ0 hβ1 i b) r_tgt

/-- Exact 1-parameter holomorphic fractional flow for `V4.Dual`'s `swTargetDual` via `exists_scaleFlowData`. -/
theorem exists_dualFlowData {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < Real.pi / 2)
    (i : Fin (m + 1)) (b : Bool) {r_tgt : ℝ} (hr_tgt : 0 < r_tgt) :
    Nonempty (DualFlowData (m := m) hβ0 hβ1 i b r_tgt) := by
  have hsc := swScaleDualC_ofReal_and_smooth (m := m) hβ0 hβ1 i b
  exact exists_scaleFlowData (coordOf i) (swScaleDual β hβ0 hβ1 i b) (swScaleDualC β i b)
    hsc.1 hsc.2.1 hsc.2.2
    ((swScaleDual_near hβ0 hβ1 i b).mono fun _ h => h.1)
    (swScaleDual_zero_gt_two hβ0 hβ1 i b) hr_tgt

end DualSwitchSchedule

/-! ### Section 2: `N_lap`-Independent Mark Frames -/

section MarkFramesAndChange

variable {m : ℕ} [NeZero m]

/-- Orthonormal frame on internal lap edge `l` of mark `(i, b, a)`, independent of `N_lap` and lap index `r`. -/
def markFrame (pg : PerturbedGrid (gridOf m)) (i : Fin (m + 1)) (b : Bool) (a : Fin 7)
    (l : Fin (gridOf m).K) : Fin m → E m :=
  let p := (gridOf m).siteIdx (markSite i b a)
  baseFrame p (pg.lapDir (markSite i b a) l)
    (if l.val % 2 = 0 then planarSign p else -planarSign p)

theorem activeSlot_markSite (i : Fin (m + 1)) (b : Bool) (a : Fin 7) :
    activeSlot ((gridOf m).siteIdx (markSite i b a)) = coordOf i := by
  have hM := (gridOf m).M_ge
  have hMp := (gridOf m).M_pos
  let d : ℕ := (if b then 10 else 2) + a.val
  have hd : 2 ≤ d ∧ d ≤ 16 := by cases b <;> (simp only [d, ↓reduceIte, Bool.false_eq_true]; omega)
  have hval : ((gridOf m).siteIdx (markSite i b a)).val = d * (gridOf m).M + i.val * (17 * (gridOf m).M) := by
    change (17 * i.val + (if b then 10 else 2) + a.val) * (gridOf m).M = _
    dsimp only [d]; ring
  have hdM : d * (gridOf m).M < 17 * (gridOf m).M := Nat.mul_lt_mul_of_pos_right (by omega) hMp
  have hdiv : ((gridOf m).siteIdx (markSite i b a)).val / (17 * (gridOf m).M) = i.val := by
    rw [hval, Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hdM, zero_add]
  have hmod : ((gridOf m).siteIdx (markSite i b a)).val % (17 * (gridOf m).M) = d * (gridOf m).M := by
    rw [hval, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hdM]
  have hlo : (gridOf m).M / 2 + 1 ≤ d * (gridOf m).M := by
    have : 2 * (gridOf m).M ≤ d * (gridOf m).M := Nat.mul_le_mul_right _ hd.1
    omega
  have hhi : d * (gridOf m).M ≤ 16 * (gridOf m).M + (gridOf m).M / 2 := by
    have : d * (gridOf m).M ≤ 16 * (gridOf m).M := Nat.mul_le_mul_right _ hd.2
    omega
  unfold activeSlot; rw [hdiv, hmod]; unfold activeSlotAux coordOf
  by_cases hlt : i.val < m
  · rw [dite_eq_left hlt]
    by_cases hi : 0 < i.val
    · rw [dite_eq_left ⟨hlt, hi, hlo, hhi⟩]
    · rw [dite_eq_right (by omega)]; exact Fin.ext (by dsimp only; omega)
  · rw [dite_eq_right hlt, dite_eq_right (by omega)]

theorem markFrame_ortho (pg : PerturbedGrid (gridOf m)) (i : Fin (m + 1)) (b : Bool) (a : Fin 7)
    (l : Fin (gridOf m).K) :
    OrthoFrame (pg.lapDir (markSite i b a) l) (markFrame pg i b a l) := by
  unfold markFrame
  have hsq : (if l.val % 2 = 0 then planarSign ((gridOf m).siteIdx (markSite i b a))
      else -planarSign ((gridOf m).siteIdx (markSite i b a))) ^ 2 = 1 := by
    split_ifs <;> simp [planarSign_sq]
  exact baseFrame_ortho _ (IsPlanar.of_left2 _) (left2_norm_sq _) hsq

theorem markFrame_i_planar (pg : PerturbedGrid (gridOf m)) (i : Fin (m + 1)) (b : Bool) (a : Fin 7)
    (l : Fin (gridOf m).K) :
    IsPlanar (markFrame pg i b a l (coordOf i)) := by
  unfold markFrame baseFrame
  dsimp only
  rw [activeSlot_markSite, ite_eq_left rfl, show -(rot90 (pg.lapDir (m := m) (markSite i b a) l)) =
    (-1 : ℝ) • rot90 (pg.lapDir (markSite i b a) l) by module]
  exact ((rot90_planar _).smul _).smul _

theorem markFrame_transport (pg : PerturbedGrid (gridOf m)) (i : Fin (m + 1)) (b : Bool) (a : Fin 7)
    (l : Fin (gridOf m).K) (hl : l.val + 1 < (gridOf m).K) :
    markFrame pg i b a ⟨l.val + 1, hl⟩ =
      fun k => V3.refl (pg.lapDir (markSite i b a) l)
        (pg.lapDir (markSite i b a) ⟨l.val + 1, hl⟩) (markFrame pg i b a l k) := by
  let s := markSite i b a
  let v1 := pg.lapDir (m := m) s l
  let v2 := pg.lapDir (m := m) s ⟨l.val + 1, hl⟩
  have hv1p : IsPlanar v1 := IsPlanar.of_left2 _
  have hv2p : IsPlanar v2 := IsPlanar.of_left2 _
  have hv1u : inner ℝ v1 v1 = 1 := left2_norm_sq _
  have hv2u : inner ℝ v2 v2 = 1 := left2_norm_sq _
  have hne : v1 ≠ v2 := by
    have hnp := (pg.nonparallel_all (m := m)).2.2 s l s ⟨l.val + 1, hl⟩
      (by intro h; have := congrArg (fun x => x.2.val) h; dsimp only at this; omega)
    exact hnp.1
  have hpe0 (j : Fin m) : inner ℝ (e0 (m := m)) (perpAxis j) = 0 := by rw [real_inner_comm]; exact perp_e0
  have hpe1 (j : Fin m) : inner ℝ (e1 (m := m)) (perpAxis j) = 0 := by rw [real_inner_comm]; exact perp_e1
  have hpar : (if (l.val + 1) % 2 = 0 then planarSign ((gridOf m).siteIdx s) else -planarSign ((gridOf m).siteIdx s)) =
      -(if l.val % 2 = 0 then planarSign ((gridOf m).siteIdx s) else -planarSign ((gridOf m).siteIdx s)) := by
    by_cases he : l.val % 2 = 0
    · rw [ite_eq_left he, ite_eq_right (by omega)]
    · rw [ite_eq_right he, ite_eq_left (by omega), neg_neg]
  funext k
  unfold markFrame baseFrame
  dsimp only
  by_cases hki : k = activeSlot ((gridOf m).siteIdx s)
  · rw [ite_eq_left hki, ite_eq_left hki, hpar]
    have hlin (c : ℝ) (x : E m) : V3.refl v1 v2 (c • x) = c • V3.refl v1 v2 x := by
      unfold V3.refl; rw [inner_smul_right]; module
    have hneg (x : E m) : V3.refl v1 v2 (-x) = -V3.refl v1 v2 x := by
      unfold V3.refl; rw [inner_neg_right]; module
    rw [hlin, hneg, refl_rot90 hv1p hv2p hv1u hv2u hne]; module
  · rw [ite_eq_right hki, ite_eq_right hki]
    split_ifs
    · have hneg (x : E m) : V3.refl v1 v2 (-x) = -V3.refl v1 v2 x := by
        unfold V3.refl; rw [inner_neg_right]; module
      rw [hneg, refl_fix_orth_planar hv1p hv2p (hpe0 _) (hpe1 _)]
    · rw [refl_fix_orth_planar hv1p hv2p (hpe0 k) (hpe1 k)]

theorem frameOf_eq_markFrame {pg : PerturbedGrid (gridOf m)} {r : ℝ} (pi : PolyInput pg r)
    (v : Vert m pi.N_lap) (i : Fin (m + 1)) (b : Bool) (a : Fin 7)
    (hr : mainRole v.1 = .mark i b a) (hlt : v.2.val < pi.N_lap (i, b, a) * (gridOf m).K) :
    frameOf pi.momDir pi.bc.θ pg v =
      markFrame pg i b a ⟨v.2.val % (gridOf m).K, Nat.mod_lt _ (by have := (gridOf m).K_ge; omega)⟩ := by
  have hp : v.1 = (gridOf m).siteIdx (markSite i b a) := (mainRole_eq_mark_iff v.1 i b a).mp hr
  have hmod2 : (v.2.val % (gridOf m).K) % 2 = v.2.val % 2 := by
    obtain ⟨t, ht⟩ := (gridOf m).K_even
    have hdiv := Nat.div_add_mod v.2.val (gridOf m).K
    have h2 : (gridOf m).K * (v.2.val / (gridOf m).K) = 2 * (t * (v.2.val / (gridOf m).K)) := by rw [ht]; ring
    have heq : v.2.val = v.2.val % (gridOf m).K + 2 * (t * (v.2.val / (gridOf m).K)) := by omega
    conv_rhs => rw [heq]
    rw [Nat.add_mul_mod_self_left]
  have hmom : pi.momDir v = pg.lapDir (markSite i b a)
      ⟨v.2.val % (gridOf m).K, Nat.mod_lt _ (by have := (gridOf m).K_ge; omega)⟩ := by
    unfold PolyInput.momDir; rw [hr]; dsimp only; rw [ite_eq_right hlt.ne]
  have hact : activeSlot v.1 = activeSlot ((gridOf m).siteIdx (markSite i b a)) := congrArg activeSlot hp
  have hsgn : planarSign v.1 = planarSign ((gridOf m).siteIdx (markSite i b a)) := congrArg planarSign hp
  funext k
  unfold frameOf markFrame
  rw [hr]; dsimp only
  unfold baseFrame; dsimp only
  rw [hmom, hact, hsgn, hmod2]

/-! ### Section 3: 1-Parameter Fractional Flow Patches & Stages (`a ∈ {0, 4}`, `a ∈ {1, 2, 5, 6}` idle) -/

/-- Lap count schedule for `V4.Dual`: `N` laps at `a = 0, 4`, `N_mid (i, b)` laps at `a = 3`, `1` lap at `a = 1, 2, 5, 6`. -/
def flowLapCount (N : ℕ) (N_mid : Fin (m + 1) × Bool → ℕ) : Fin (m + 1) × Bool × Fin 7 → ℕ :=
  fun t => if t.2.2.val = 0 ∨ t.2.2.val = 4 then N else if t.2.2.val = 3 then N_mid (t.1, t.2.1) else 1

/-- 1-parameter forward change patch at mark `(i, b, a)` (`a = 0` with `flow τ`, `a = 4` with `flow (-τ)`). -/
def flowPatchFwd (pg : PerturbedGrid (gridOf m)) (i : Fin (m + 1)) (b : Bool) (a : Fin 7)
    (Ψ : ℝ → U m → U m) (τ : ℝ) (u : U m) : E m :=
  let s := markSite i b a
  have hK := (gridOf m).K_ge
  sphModFwd (pg.lapDir s ⟨0, by omega⟩) (pg.lapDir s ⟨1, by omega⟩) (pg.lapDir s ⟨2, by omega⟩)
    (markFrame pg i b a ⟨1, by omega⟩) (markFrame pg i b a ⟨2, by omega⟩) Ψ τ u

theorem flowPatchFwd_deform (pg : PerturbedGrid (gridOf m)) (i : Fin (m + 1)) (b : Bool) (a : Fin 7)
    {Ψ : ℝ → U m → U m}
    (hΨ_sm : ∀ᶠ p : ℝ × U m in 𝓝 (0, 0), ContDiffAt ℝ ∞ (fun q : ℝ × U m => Ψ q.1 q.2) p)
    (hΨ_0 : Ψ 0 0 = 0)
    (hΨ_id : ∀ᶠ u in 𝓝 (0 : U m), Ψ 0 u = u) :
    Deform (pg.lapDir (markSite i b a) ⟨1, by have := (gridOf m).K_ge; omega⟩)
      (flowPatchFwd pg i b a Ψ) := by
  have hK := (gridOf m).K_ge
  exact sphModFwd_deform (markFrame_ortho pg i b a ⟨1, by omega⟩) hΨ_sm hΨ_0 hΨ_id

theorem flowPatchFwd_normal_planar (pg : PerturbedGrid (gridOf m)) (i : Fin (m + 1)) (b : Bool) (a : Fin 7)
    {mult : ℝ → U m → ℝ} {τ : ℝ}
    (hmult : ContDiffAt ℝ ∞ (mult τ) 0)
    (himm : Immersed (flowPatchFwd pg i b a (fun t => adjust (coordOf i) (mult t)) τ)
      (normal (pg.lapDir (markSite i b a) ⟨1, by have := (gridOf m).K_ge; omega⟩)
        (flowPatchFwd pg i b a (fun t => adjust (coordOf i) (mult t)) τ))) :
    IsPlanar (normal (pg.lapDir (markSite i b a) ⟨1, by have := (gridOf m).K_ge; omega⟩)
      (flowPatchFwd pg i b a (fun t => adjust (coordOf i) (mult t)) τ) 0) := by
  have hK := (gridOf m).K_ge
  have hF1 := markFrame_ortho pg i b a ⟨1, by omega⟩
  have hv1 := IsPlanar.of_left2 (m := m) (pg.lapDirAng (markSite i b a) ⟨1, by omega⟩)
  have hW1i := markFrame_i_planar pg i b a ⟨1, by omega⟩
  exact sphModFwd_normal_planar hF1 hv1 hW1i hmult himm

/-- Stage map at every vertex `v` for `V4.Dual` with `N` fractional laps at `a ∈ {0, 4}`. -/
def flowStage {β : ℝ} {hβ0 : 0 < β} {hβ1 : β < π / 2} {r_tgt : ℝ}
    (fl : ∀ (i : Fin (m + 1)) (b : Bool), DualFlowData (m := m) hβ0 hβ1 i b r_tgt)
    (N : ℕ) (N_mid : Fin (m + 1) × Bool → ℕ)
    (v : Vert m (flowLapCount N N_mid)) : U m → U m :=
  match mainRole v.1 with
  | .mark i b a =>
    if a.val = 0 then
      if v.2.val = N * (gridOf m).K then (fl i b).flow 1
      else
        let q := v.2.val / (gridOf m).K
        let l := v.2.val % (gridOf m).K
        if l ≤ 1 then (fl i b).flow ((q : ℝ) / (N : ℝ))
        else (fl i b).flow ((((q + 1 : ℕ) : ℝ)) / (N : ℝ))
    else if a.val = 1 ∨ a.val = 2 ∨ a.val = 3 then (fl i b).flow 1
    else if a.val = 4 then
      if v.2.val = N * (gridOf m).K then id
      else
        let q := v.2.val / (gridOf m).K
        let l := v.2.val % (gridOf m).K
        if l ≤ 1 then (fl i b).flow (1 - (q : ℝ) / (N : ℝ))
        else (fl i b).flow (1 - (((q + 1 : ℕ) : ℝ)) / (N : ℝ))
    else id
  | _ =>
    let j := v.1.val / (17 * (gridOf m).M)
    let rem := (v.1.val % (17 * (gridOf m).M)) / (gridOf m).M
    if hj : j < m + 1 then
      if 2 ≤ rem ∧ rem ≤ 5 then (fl ⟨j, hj⟩ false).flow 1
      else if 10 ≤ rem ∧ rem ≤ 13 then (fl ⟨j, hj⟩ true).flow 1
      else id
    else id


private theorem flowStage_mark_eq {β : ℝ} {hβ0 : 0 < β} {hβ1 : β < π / 2} {r_tgt : ℝ}
    (fl : ∀ (i : Fin (m + 1)) (b : Bool), DualFlowData (m := m) hβ0 hβ1 i b r_tgt)
    (N : ℕ) (N_mid : Fin (m + 1) × Bool → ℕ) (v : Vert m (flowLapCount N N_mid))
    {i : Fin (m + 1)} {b : Bool} {a : Fin 7} (hr : mainRole v.1 = .mark i b a) (u : U m) :
    flowStage fl N N_mid v u =
      (if a.val = 0 then
        if v.2.val = N * (gridOf m).K then (fl i b).flow 1 u
        else
          let q := v.2.val / (gridOf m).K
          let l := v.2.val % (gridOf m).K
          if l ≤ 1 then (fl i b).flow ((q : ℝ) / (N : ℝ)) u
          else (fl i b).flow ((((q + 1 : ℕ) : ℝ)) / (N : ℝ)) u
      else if a.val = 1 ∨ a.val = 2 ∨ a.val = 3 then (fl i b).flow 1 u
      else if a.val = 4 then
        if v.2.val = N * (gridOf m).K then u
        else
          let q := v.2.val / (gridOf m).K
          let l := v.2.val % (gridOf m).K
          if l ≤ 1 then (fl i b).flow (1 - (q : ℝ) / (N : ℝ)) u
          else (fl i b).flow (1 - (((q + 1 : ℕ) : ℝ)) / (N : ℝ)) u
      else u) := by
  unfold flowStage; rw [hr]; dsimp only
  split_ifs <;> rfl

private theorem flowStage_nonmark {β : ℝ} {hβ0 : 0 < β} {hβ1 : β < π / 2} {r_tgt : ℝ}
    (fl : ∀ (i : Fin (m + 1)) (b : Bool), DualFlowData (m := m) hβ0 hβ1 i b r_tgt)
    (N : ℕ) (N_mid : Fin (m + 1) × Bool → ℕ) (v : Vert m (flowLapCount N N_mid))
    (hnm : ∀ i b a, mainRole v.1 ≠ .mark i b a) :
    flowStage fl N N_mid v =
      let j := v.1.val / (17 * (gridOf m).M)
      let rem := (v.1.val % (17 * (gridOf m).M)) / (gridOf m).M
      if hj : j < m + 1 then
        if 2 ≤ rem ∧ rem ≤ 5 then (fl ⟨j, hj⟩ false).flow 1
        else if 10 ≤ rem ∧ rem ≤ 13 then (fl ⟨j, hj⟩ true).flow 1
        else id
      else id := by
  unfold flowStage
  cases hr : mainRole v.1 with
  | mark i b a => exact absurd hr (hnm i b a)
  | _ => rfl

theorem flowStage_a3 {β : ℝ} {hβ0 : 0 < β} {hβ1 : β < π / 2} {r_tgt : ℝ}
    (fl : ∀ (i : Fin (m + 1)) (b : Bool), DualFlowData (m := m) hβ0 hβ1 i b r_tgt)
    (N : ℕ) (N_mid : Fin (m + 1) × Bool → ℕ) (i : Fin (m + 1)) (b : Bool) :
    (∀ v : Vert m (flowLapCount N N_mid), mainRole v.1 = .mark i b ⟨3, by omega⟩ →
      flowStage fl N N_mid v = (fl i b).flow 1) ∧
    (flowStage fl N N_mid
      ⟨(gridOf m).mainPrev ((gridOf m).siteIdx (markSite i b ⟨3, by omega⟩)),
        ⟨0, slotCount_pos _ _⟩⟩ = (fl i b).flow 1) := by
  have hM := (gridOf m).M_ge
  have hMp := (gridOf m).M_pos
  constructor
  · intro v hr
    unfold flowStage; rw [hr]; simp
  · let q := (gridOf m).mainPrev ((gridOf m).siteIdx (markSite i b ⟨3, by omega⟩))
    have hq_val : q.val = (17 * i.val + (if b then 13 else 5)) * (gridOf m).M - 1 := by
      have hppos : 0 < ((gridOf m).siteIdx (markSite i b ⟨3, by omega⟩)).val := by
        change 0 < (17 * i.val + (if b then 10 else 2) + 3) * (gridOf m).M
        cases b <;> (simp only [↓reduceIte, Bool.false_eq_true]; exact Nat.mul_pos (by omega) hMp)
      rw [(gridOf m).mainPrev_val_pos hppos]
      change (17 * i.val + (if b then 10 else 2) + 3) * (gridOf m).M - 1 = _
      cases b <;> simp only [↓reduceIte, Bool.false_eq_true]
    let d : ℕ := if b then 12 else 4
    have hd_eq : q.val = (d * (gridOf m).M + ((gridOf m).M - 1)) + i.val * (17 * (gridOf m).M) := by
      rw [hq_val]; cases b
      · simp only [d, Bool.false_eq_true, ↓reduceIte]
        have : (17 * i.val + 5) * (gridOf m).M = (4 * (gridOf m).M + (gridOf m).M) + i.val * (17 * (gridOf m).M) := by ring
        omega
      · simp only [d, ↓reduceIte]
        have : (17 * i.val + 13) * (gridOf m).M = (12 * (gridOf m).M + (gridOf m).M) + i.val * (17 * (gridOf m).M) := by ring
        omega
    have hlt17 : d * (gridOf m).M + ((gridOf m).M - 1) < 17 * (gridOf m).M := by
      have hd_le : d ≤ 12 := by cases b <;> simp [d]
      have : d * (gridOf m).M ≤ 12 * (gridOf m).M := Nat.mul_le_mul_right _ hd_le
      omega
    have hq_modM : q.val % (gridOf m).M = (gridOf m).M - 1 := by
      have heq : q.val = ((gridOf m).M - 1) + (d + 17 * i.val) * (gridOf m).M := by rw [hd_eq]; ring
      rw [heq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
    have hnm : ∀ i' b' a', mainRole q ≠ .mark i' b' a' := by
      intro i' b' a' hmk
      have hpl := mainRole_plain_of_mod_ne q (by rw [hq_modM]; omega) (by rw [hq_modM]; omega)
      rw [hpl] at hmk; cases hmk
    change flowStage fl N N_mid ⟨q, ⟨0, slotCount_pos _ _⟩⟩ = _
    rw [flowStage_nonmark fl N N_mid ⟨q, ⟨0, slotCount_pos _ _⟩⟩ hnm]
    dsimp only
    have hdiv : q.val / (17 * (gridOf m).M) = i.val := by
      rw [hd_eq, Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hlt17, zero_add]
    have hrem : (q.val % (17 * (gridOf m).M)) / (gridOf m).M = d := by
      rw [hd_eq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt17, add_comm,
          Nat.add_mul_div_right _ _ hMp, Nat.div_eq_of_lt (by omega), zero_add]
    rw [hdiv, hrem, dite_eq_left i.isLt]
    cases b <;> simp [d]

theorem flowStage_switch {β : ℝ} {hβ0 : 0 < β} {hβ1 : β < π / 2} {r_tgt : ℝ}
    (fl : ∀ (i : Fin (m + 1)) (b : Bool), DualFlowData (m := m) hβ0 hβ1 i b r_tgt)
    (N : ℕ) (N_mid : Fin (m + 1) × Bool → ℕ) (i : Fin (m + 1)) (b : Bool) :
    let v_sw : Vert m (flowLapCount N N_mid) :=
      ⟨(gridOf m).siteIdx (swSite i b), ⟨0, slotCount_pos _ _⟩⟩
    flowStage fl N N_mid v_sw = id ∧
    flowStage fl N N_mid ((stepPerm (flowLapCount N N_mid)).symm v_sw) = id := by
  intro v_sw
  have hM := (gridOf m).M_ge
  have hMp := (gridOf m).M_pos
  have hsw_val : v_sw.1.val = (17 * i.val + (if b then 9 else 1)) * (gridOf m).M := rfl
  have hsw_pos : 0 < v_sw.1.val := by
    rw [hsw_val]; cases b <;> (simp only [↓reduceIte, Bool.false_eq_true]; exact Nat.mul_pos (by omega) hMp)
  have hprev_eq : ((stepPerm (flowLapCount N N_mid)).symm v_sw).1 = (gridOf m).mainPrev v_sw.1 := by
    change (stepPrevFun _ v_sw).1 = _; unfold stepPrevFun; simp [v_sw]
  have hprev_val : ((stepPerm (flowLapCount N N_mid)).symm v_sw).1.val = v_sw.1.val - 1 := by
    rw [hprev_eq]; exact (gridOf m).mainPrev_val_pos hsw_pos
  have hprev_modM : ((stepPerm (flowLapCount N N_mid)).symm v_sw).1.val % (gridOf m).M = (gridOf m).M - 1 := by
    let d : ℕ := if b then 8 else 0
    have heq : v_sw.1.val - 1 = ((gridOf m).M - 1) + (d + 17 * i.val) * (gridOf m).M := by
      rw [hsw_val]; cases b
      · simp only [d, Bool.false_eq_true, ↓reduceIte]
        have : (17 * i.val + 1) * (gridOf m).M = (gridOf m).M + (0 + 17 * i.val) * (gridOf m).M := by ring
        omega
      · simp only [d, ↓reduceIte]
        have : (17 * i.val + 9) * (gridOf m).M = (gridOf m).M + (8 + 17 * i.val) * (gridOf m).M := by ring
        omega
    rw [hprev_val, heq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
  have hnm1 : ∀ i' b' a', mainRole v_sw.1 ≠ .mark i' b' a' := by
    intro i' b' a' hm; dsimp only [v_sw] at hm; rw [mainRole_swSite] at hm; cases hm
  have hnm2 : ∀ i' b' a', mainRole ((stepPerm (flowLapCount N N_mid)).symm v_sw).1 ≠ .mark i' b' a' := by
    intro i' b' a' hm
    have hpl := mainRole_plain_of_mod_ne _ (by rw [hprev_modM]; omega) (by rw [hprev_modM]; omega)
    rw [hpl] at hm; cases hm
  constructor
  · rw [flowStage_nonmark fl N N_mid v_sw hnm1]; dsimp only
    let d : ℕ := if b then 9 else 1
    have hsplit : v_sw.1.val = d * (gridOf m).M + i.val * (17 * (gridOf m).M) := by
      rw [hsw_val]; cases b <;> (simp only [d, ↓reduceIte, Bool.false_eq_true]; ring)
    have hdlt : d * (gridOf m).M < 17 * (gridOf m).M := by
      cases b <;> (simp only [d, ↓reduceIte, Bool.false_eq_true]; omega)
    have hdiv : v_sw.1.val / (17 * (gridOf m).M) = i.val := by
      rw [hsplit, Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hdlt, zero_add]
    have hrem : (v_sw.1.val % (17 * (gridOf m).M)) / (gridOf m).M = d := by
      rw [hsplit, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hdlt, Nat.mul_div_cancel _ hMp]
    rw [hdiv, hrem, dite_eq_left i.isLt]
    cases b <;> simp [d]
  · rw [flowStage_nonmark fl N N_mid _ hnm2]; dsimp only
    let d : ℕ := if b then 8 else 0
    have hsplit : ((stepPerm (flowLapCount N N_mid)).symm v_sw).1.val =
        (d * (gridOf m).M + ((gridOf m).M - 1)) + i.val * (17 * (gridOf m).M) := by
      rw [hprev_val, hsw_val]; cases b
      · simp only [d, Bool.false_eq_true, ↓reduceIte]
        have : (17 * i.val + 1) * (gridOf m).M = (0 * (gridOf m).M + (gridOf m).M) + i.val * (17 * (gridOf m).M) := by ring
        omega
      · simp only [d, ↓reduceIte]
        have : (17 * i.val + 9) * (gridOf m).M = (8 * (gridOf m).M + (gridOf m).M) + i.val * (17 * (gridOf m).M) := by ring
        omega
    have hdlt : d * (gridOf m).M + ((gridOf m).M - 1) < 17 * (gridOf m).M := by
      cases b <;> (simp only [d, ↓reduceIte, Bool.false_eq_true]; omega)
    have hdiv : ((stepPerm (flowLapCount N N_mid)).symm v_sw).1.val / (17 * (gridOf m).M) = i.val := by
      rw [hsplit, Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hdlt, zero_add]
    have hrem : (((stepPerm (flowLapCount N N_mid)).symm v_sw).1.val % (17 * (gridOf m).M)) / (gridOf m).M = d := by
      rw [hsplit, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hdlt, add_comm,
          Nat.add_mul_div_right _ _ hMp, Nat.div_eq_of_lt (by omega), zero_add]
    rw [hdiv, hrem, dite_eq_left i.isLt]
    cases b <;> simp [d]

private theorem flowStage_nonmark_mainPrev_eq
    {β : ℝ} {hβ0 : 0 < β} {hβ1 : β < π / 2} {r_tgt : ℝ}
    (fl : ∀ (i : Fin (m + 1)) (b : Bool), DualFlowData (m := m) hβ0 hβ1 i b r_tgt)
    (p : Fin (gridOf m).P)
    (hnm_p : ∀ i b a, mainRole p ≠ .mark i b a)
    (u : U m) :
    (let j := p.val / (17 * (gridOf m).M)
     let rem := (p.val % (17 * (gridOf m).M)) / (gridOf m).M
     if hj : j < m + 1 then
       if 2 ≤ rem ∧ rem ≤ 5 then (fl ⟨j, hj⟩ false).flow 1
       else if 10 ≤ rem ∧ rem ≤ 13 then (fl ⟨j, hj⟩ true).flow 1
       else id
     else id) u =
    (let p' := (gridOf m).mainPrev p
     let j := p'.val / (17 * (gridOf m).M)
     let rem := (p'.val % (17 * (gridOf m).M)) / (gridOf m).M
     if hj : j < m + 1 then
       if 2 ≤ rem ∧ rem ≤ 5 then (fl ⟨j, hj⟩ false).flow 1
       else if 10 ≤ rem ∧ rem ≤ 13 then (fl ⟨j, hj⟩ true).flow 1
       else id
     else id) u := by
  have hM := (gridOf m).M_ge
  have hMp : 0 < (gridOf m).M := by omega
  let p' := (gridOf m).mainPrev p
  dsimp only
  by_cases hp0 : p.val = 0
  · have hp'_val : p'.val = (gridOf m).P - 1 := (gridOf m).mainPrev_val_zero hp0
    have hp'_ge : (m + 1) * (17 * (gridOf m).M) ≤ p'.val := by
      rw [hp'_val]
      have hB : (gridOf m).B = 17 * (m + 1) + 2 := rfl
      have h1 : (m + 1) * (17 * (gridOf m).M) ≤ (gridOf m).B * (gridOf m).M := by
        rw [hB, ← mul_assoc, mul_comm (m + 1) 17]
        exact Nat.mul_le_mul_right _ (by omega)
      have hBM := (gridOf m).P_sub_two_ge_BM
      omega
    have hdv : p.val / (17 * (gridOf m).M) = 0 := by rw [hp0]; simp
    have hrv : (p.val % (17 * (gridOf m).M)) / (gridOf m).M = 0 := by rw [hp0]; simp
    have hdp : ¬ p'.val / (17 * (gridOf m).M) < m + 1 := by
      intro hlt
      have h1 := Nat.lt_mul_of_div_lt hlt (by positivity : 0 < 17 * (gridOf m).M)
      omega
    rw [hdv, hrv, dite_eq_left (Nat.succ_pos m), dite_eq_right hdp]; simp
  · have hp_pos : 0 < p.val := Nat.pos_of_ne_zero hp0
    have hp'_val : p'.val = p.val - 1 := (gridOf m).mainPrev_val_pos hp_pos
    have hp_eq1 : p.val = p'.val + 1 := by omega
    let j := p'.val / (17 * (gridOf m).M)
    let rem := (p'.val % (17 * (gridOf m).M)) / (gridOf m).M
    have hdiv17 := Nat.div_add_mod p'.val (17 * (gridOf m).M)
    have hsubmod : (p'.val % (17 * (gridOf m).M)) % (gridOf m).M = p'.val % (gridOf m).M := by
      have heq : p'.val = p'.val % (17 * (gridOf m).M) + (17 * j) * (gridOf m).M := by dsimp only [j]; linarith
      conv_rhs => rw [heq]; rw [Nat.add_mul_mod_self_right]
    have hdm := Nat.div_add_mod (p'.val % (17 * (gridOf m).M)) (gridOf m).M
    rw [hsubmod] at hdm
    have hrem_lt17 : rem < 17 :=
      Nat.div_lt_of_lt_mul (by linarith [Nat.mod_lt p'.val (by positivity : 0 < 17 * (gridOf m).M)])
    by_cases hcross : p'.val % (gridOf m).M + 1 < (gridOf m).M
    · have hrem1_lt : p'.val % (17 * (gridOf m).M) + 1 < 17 * (gridOf m).M := by
        have h16 : rem * (gridOf m).M ≤ 16 * (gridOf m).M := Nat.mul_le_mul_right _ (by omega)
        dsimp only [rem] at h16; linarith
      have hv17 : p.val = (p'.val % (17 * (gridOf m).M) + 1) + j * (17 * (gridOf m).M) := by
        rw [hp_eq1]; dsimp only [j] at hdiv17 ⊢; linarith
      have hdj : p.val / (17 * (gridOf m).M) = j := by
        rw [hv17, Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hrem1_lt, zero_add]
      have hmj : p.val % (17 * (gridOf m).M) = p'.val % (17 * (gridOf m).M) + 1 := by
        rw [hv17, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hrem1_lt]
      have hdrem : (p'.val % (17 * (gridOf m).M) + 1) / (gridOf m).M = rem := by
        have heq : p'.val % (17 * (gridOf m).M) + 1 = (p'.val % (gridOf m).M + 1) + rem * (gridOf m).M := by
          dsimp only [rem]; linarith
        rw [heq, Nat.add_mul_div_right _ _ hMp, Nat.div_eq_of_lt hcross, zero_add]
      rw [hdj, hmj, hdrem]
    · have hp_eq : p'.val = (rem * (gridOf m).M + ((gridOf m).M - 1)) + j * (17 * (gridOf m).M) := by
        have : p'.val % (gridOf m).M = (gridOf m).M - 1 := by have := Nat.mod_lt p'.val hMp; omega
        dsimp only [j, rem] at hdiv17 hdm ⊢; linarith
      by_cases hrem16 : rem < 16
      · have hv_eq' : p.val = (rem + 1) * (gridOf m).M + j * (17 * (gridOf m).M) := by
          rw [hp_eq1, hp_eq, add_mul, one_mul]; omega
        have hv_eq_mul : p.val = (17 * j + (rem + 1)) * (gridOf m).M := by
          rw [hv_eq', ← Nat.mul_assoc j 17, Nat.mul_comm j 17, Nat.add_comm, ← Nat.add_mul]
        have hdj : p.val / (17 * (gridOf m).M) = j := by
          rw [hv_eq', Nat.add_mul_div_right _ _ (by positivity),
              Nat.div_eq_of_lt (Nat.mul_lt_mul_of_pos_right (by omega : rem + 1 < 17) hMp), zero_add]
        have hrem' : (p.val % (17 * (gridOf m).M)) / (gridOf m).M = rem + 1 := by
          rw [hv_eq', Nat.add_mul_mod_self_right,
              Nat.mod_eq_of_lt (Nat.mul_lt_mul_of_pos_right (by omega : rem + 1 < 17) hMp),
              Nat.mul_div_cancel _ hMp]
        rw [hdj, hrem']
        by_cases hj : j < m + 1
        · rw [dite_eq_left hj, dite_eq_left hj]
          have hnot1 : ¬ (2 ≤ rem + 1 ∧ rem + 1 ≤ 8) := by
            rintro ⟨hlo, hhi⟩
            exact hnm_p ⟨j, hj⟩ false ⟨rem + 1 - 2, by omega⟩
              ((mainRole_eq_mark_iff p ⟨j, hj⟩ false ⟨rem + 1 - 2, by omega⟩).mpr (by
                apply Fin.ext
                change p.val = (17 * j + 2 + (rem + 1 - 2)) * (gridOf m).M
                rw [hv_eq_mul, show 17 * j + (rem + 1) = 17 * j + 2 + (rem + 1 - 2) by omega]))
          have hnot2 : ¬ (10 ≤ rem + 1 ∧ rem + 1 ≤ 16) := by
            rintro ⟨hlo, hhi⟩
            exact hnm_p ⟨j, hj⟩ true ⟨rem + 1 - 10, by omega⟩
              ((mainRole_eq_mark_iff p ⟨j, hj⟩ true ⟨rem + 1 - 10, by omega⟩).mpr (by
                apply Fin.ext
                change p.val = (17 * j + 10 + (rem + 1 - 10)) * (gridOf m).M
                rw [hv_eq_mul, show 17 * j + (rem + 1) = 17 * j + 10 + (rem + 1 - 10) by omega]))
          have hrem_cases : rem = 0 ∨ rem = 8 := by
            by_cases h0 : rem = 0
            · exact Or.inl h0
            · by_cases h8 : rem = 8
              · exact Or.inr h8
              · exfalso
                by_cases hlt8 : rem < 8
                · exact hnot1 ⟨Nat.succ_le_succ (Nat.pos_of_ne_zero h0), hlt8⟩
                · exact hnot2 ⟨Nat.succ_le_succ (Nat.lt_of_le_of_ne (Nat.not_lt.mp hlt8) (Ne.symm h8)), hrem16⟩
          rcases hrem_cases with hr_val | hr_val
          · have hr_rhs : ((gridOf m).mainPrev p).val % (17 * (gridOf m).M) / (gridOf m).M = 0 := hr_val
            rw [hr_val, hr_rhs]; simp
          · have hr_rhs : ((gridOf m).mainPrev p).val % (17 * (gridOf m).M) / (gridOf m).M = 8 := hr_val
            rw [hr_val, hr_rhs]; simp
        · rw [dite_eq_right hj, dite_eq_right hj]
      · have hr16 : rem = 16 := by omega
        have hv_eq' : p.val = (j + 1) * (17 * (gridOf m).M) := by
          have h1 : 16 * (gridOf m).M + ((gridOf m).M - 1) + 1 = 17 * (gridOf m).M := by omega
          rw [hp_eq1, hp_eq, hr16, Nat.add_right_comm, h1, Nat.add_comm, ← Nat.succ_mul]
        have hdj : p.val / (17 * (gridOf m).M) = j + 1 := by
          rw [hv_eq', Nat.mul_div_cancel _ (by positivity)]
        have hrem' : (p.val % (17 * (gridOf m).M)) / (gridOf m).M = 0 := by
          rw [hv_eq', Nat.mul_mod_left, Nat.zero_div]
        have hr_rhs : ((gridOf m).mainPrev p).val % (17 * (gridOf m).M) / (gridOf m).M = 16 := hr16
        rw [hdj, hrem', hr_rhs]
        by_cases hj1 : j + 1 < m + 1
        · rw [dite_eq_left hj1, dite_eq_left (by omega : j < m + 1)]; simp
        · rw [dite_eq_right hj1]
          by_cases hj : j < m + 1
          · rw [dite_eq_left hj]; simp
          · rw [dite_eq_right hj]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
/-- Exact stage transition law along `stepPerm` near `0`. -/
theorem flowStage_step {β : ℝ} {hβ0 : 0 < β} {hβ1 : β < π / 2} {r_tgt : ℝ}
    (fl : ∀ (i : Fin (m + 1)) (b : Bool), DualFlowData (m := m) hβ0 hβ1 i b r_tgt)
    {N : ℕ} (hN : 1 ≤ N) (N_mid : Fin (m + 1) × Bool → ℕ)
    (v : Vert m (flowLapCount N N_mid)) :
    ∀ᶠ u in 𝓝 (0 : U m),
      match mainRole v.1 with
      | .mark i b a =>
        if (a.val = 0 ∨ a.val = 4) ∧ v.2.val < N * (gridOf m).K ∧ v.2.val % (gridOf m).K = 2 then
          flowStage fl N N_mid v u =
            (fl i b).flow (if a.val = 0 then (1 : ℝ) / (N : ℝ) else -(1 : ℝ) / (N : ℝ))
              (flowStage fl N N_mid ((stepPerm (flowLapCount N N_mid)).symm v) u)
        else
          flowStage fl N N_mid v u =
            flowStage fl N N_mid ((stepPerm (flowLapCount N N_mid)).symm v) u
      | _ =>
        flowStage fl N N_mid v u =
          flowStage fl N N_mid ((stepPerm (flowLapCount N N_mid)).symm v) u := by
  have hM := (gridOf m).M_ge
  have hMp := (gridOf m).M_pos
  have hK := (gridOf m).K_ge
  have hKp : 0 < (gridOf m).K := by omega
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  let N_lap := flowLapCount N N_mid
  have hpred_eq : (stepPerm N_lap).symm v = stepPrevFun N_lap v := rfl
  have hall_ball : ∀ᶠ u in 𝓝 (0 : U m), ∀ (i : Fin (m + 1)) (b : Bool), u ∈ Metric.ball (0 : U m) (fl i b).δ :=
    eventually_all.mpr fun i => eventually_all.mpr fun b => Metric.ball_mem_nhds 0 (fl i b).hδ_pos
  filter_upwards [hall_ball] with u hu
  cases hr : mainRole v.1 with
  | mark i b a =>
    dsimp only
    by_cases h04 : a.val = 0 ∨ a.val = 4
    · have hsc : slotCount N_lap v.1 = N * (gridOf m).K + 1 := by
        unfold slotCount; rw [hr]; dsimp only [N_lap, flowLapCount]; rw [ite_eq_left h04]
      have hv_le : v.2.val ≤ N * (gridOf m).K := by have hlt : v.2.val < N * (gridOf m).K + 1 := Nat.lt_of_lt_of_eq v.2.isLt hsc; omega
      by_cases hv0 : v.2.val = 0
      · have hnot2 : ¬ ((a.val = 0 ∨ a.val = 4) ∧ v.2.val < N * (gridOf m).K ∧ v.2.val % (gridOf m).K = 2) := by
          rw [hv0, Nat.zero_mod]; omega
        rw [ite_eq_right hnot2]
        have hp_eq : v.1 = (gridOf m).siteIdx (markSite i b a) := (mainRole_eq_mark_iff v.1 i b a).mp hr
        let p' := (gridOf m).mainPrev v.1
        have hpred1 : ((stepPerm N_lap).symm v).1 = p' := by
          rw [hpred_eq]; unfold stepPrevFun; rw [dite_eq_right (by omega)]
        have hp_pos : 0 < v.1.val := by
          rw [hp_eq]; change 0 < (17 * i.val + (if b then 10 else 2) + a.val) * (gridOf m).M
          cases b <;> (simp only [↓reduceIte, Bool.false_eq_true]; exact Nat.mul_pos (by omega) hMp)
        have hp'_val : p'.val = (17 * i.val + (if b then 10 else 2) + a.val) * (gridOf m).M - 1 := by
          dsimp only [p']; rw [(gridOf m).mainPrev_val_pos hp_pos, hp_eq]; rfl
        let d : ℕ := (if b then 10 else 2) + a.val - 1
        have hd_ge : 1 ≤ d := by cases b <;> (simp only [d, ↓reduceIte, Bool.false_eq_true]; omega)
        have hd_le : d ≤ 15 := by have := a.isLt; cases b <;> (simp only [d, ↓reduceIte, Bool.false_eq_true]; omega)
        have hp'_eq : p'.val = (d * (gridOf m).M + ((gridOf m).M - 1)) + i.val * (17 * (gridOf m).M) := by
          rw [hp'_val]
          have h1 : (17 * i.val + (if b then 10 else 2) + a.val) * (gridOf m).M =
              (d * (gridOf m).M + (gridOf m).M) + i.val * (17 * (gridOf m).M) := by
            have : (if b then 10 else 2) + a.val = d + 1 := by omega
            calc (17 * i.val + (if b then 10 else 2) + a.val) * (gridOf m).M
                = (17 * i.val + (d + 1)) * (gridOf m).M := by rw [← this]; ring_nf
              _ = (d * (gridOf m).M + (gridOf m).M) + i.val * (17 * (gridOf m).M) := by ring
          omega
        have hdlt : d * (gridOf m).M + ((gridOf m).M - 1) < 17 * (gridOf m).M := by
          have : d * (gridOf m).M ≤ 15 * (gridOf m).M := Nat.mul_le_mul_right _ hd_le
          omega
        have hp'_modM : p'.val % (gridOf m).M = (gridOf m).M - 1 := by
          have heq : p'.val = ((gridOf m).M - 1) + (d + 17 * i.val) * (gridOf m).M := by rw [hp'_eq]; ring
          rw [heq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
        have hnm : ∀ i' b' a', mainRole ((stepPerm N_lap).symm v).1 ≠ .mark i' b' a' := by
          rw [hpred1]; intro i' b' a' hmk
          have hpl := mainRole_plain_of_mod_ne p' (by rw [hp'_modM]; omega) (by rw [hp'_modM]; omega)
          rw [hpl] at hmk; cases hmk
        rw [flowStage_nonmark fl N N_mid _ hnm, hpred1]
        have hdiv : p'.val / (17 * (gridOf m).M) = i.val := by
          rw [hp'_eq, Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hdlt, zero_add]
        have hrem : (p'.val % (17 * (gridOf m).M)) / (gridOf m).M = d := by
          rw [hp'_eq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hdlt, add_comm,
              Nat.add_mul_div_right _ _ hMp, Nat.div_eq_of_lt (by omega), zero_add]
        dsimp only; rw [hdiv, hrem, dite_eq_left i.isLt]
        unfold flowStage; rw [hr]; dsimp only
        rcases h04 with ha0 | ha4
        · rw [ite_eq_left ha0, ite_eq_right (by rw [hv0]; exact (Nat.mul_pos hN hKp).ne)]
          rw [hv0, Nat.zero_div, Nat.zero_mod, ite_eq_left (by omega)]
          simp only [Nat.cast_zero, zero_div, (fl i b).hflow_0 u (hu i b)]
          cases b <;> simp [d, ha0]
        · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left ha4,
              ite_eq_right (by rw [hv0]; exact (Nat.mul_pos hN hKp).ne)]
          rw [hv0, Nat.zero_div, Nat.zero_mod, ite_eq_left (by omega)]
          simp only [Nat.cast_zero, zero_div, sub_zero]
          cases b <;> simp [d, ha4]
      · have hv_pos : 0 < v.2.val := Nat.pos_of_ne_zero hv0
        have hpred1 : ((stepPerm N_lap).symm v).1 = v.1 := by
          rw [hpred_eq]; unfold stepPrevFun; rw [dite_eq_left hv_pos]
        have hpred2 : ((stepPerm N_lap).symm v).2.val = v.2.val - 1 := by
          rw [hpred_eq]; unfold stepPrevFun; rw [dite_eq_left hv_pos]
        by_cases hlast : v.2.val = N * (gridOf m).K
        · have hnot : ¬ ((a.val = 0 ∨ a.val = 4) ∧ v.2.val < N * (gridOf m).K ∧ v.2.val % (gridOf m).K = 2) := by omega
          rw [ite_eq_right hnot]
          have hplt : v.2.val - 1 < N * (gridOf m).K := by omega
          have hpdiv : (v.2.val - 1) / (gridOf m).K = N - 1 := by
            have heq : v.2.val - 1 = ((gridOf m).K - 1) + (N - 1) * (gridOf m).K := by
              rw [hlast]; have : N * (gridOf m).K = (gridOf m).K + (N - 1) * (gridOf m).K := by
                cases N with | zero => omega | succ n => simp [Nat.succ_mul]; ring
              omega
            rw [heq, Nat.add_mul_div_right _ _ hKp, Nat.div_eq_of_lt (by omega), zero_add]
          have hpmod : (v.2.val - 1) % (gridOf m).K = (gridOf m).K - 1 := by
            have heq : v.2.val - 1 = ((gridOf m).K - 1) + (N - 1) * (gridOf m).K := by
              rw [hlast]; have : N * (gridOf m).K = (gridOf m).K + (N - 1) * (gridOf m).K := by
                cases N with | zero => omega | succ n => simp [Nat.succ_mul]; ring
              omega
            rw [heq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
          have hq1 : (N - 1) + 1 = N := by omega
          rw [flowStage_mark_eq fl N N_mid v hr u, flowStage_mark_eq fl N N_mid ((stepPerm N_lap).symm v) (by rw [hpred1]; exact hr) u, hpred2]; dsimp only
          have hK_not1 : ¬ ((gridOf m).K - 1 ≤ 1) := by omega
          rcases h04 with ha0 | ha4
          · simp only [ha0, ↓reduceIte]
            rw [ite_eq_left hlast, ite_eq_right hplt.ne, hpdiv, hpmod, ite_eq_right hK_not1, hq1, div_self hN_pos.ne']
          · simp only [ha4, OfNat.ofNat_ne_zero, Nat.reduceEqDiff, or_self, ↓reduceIte]
            rw [ite_eq_left hlast, ite_eq_right hplt.ne, hpdiv, hpmod, ite_eq_right hK_not1, hq1,
                div_self hN_pos.ne', sub_self, (fl i b).hflow_0 u (hu i b)]
        · have hv_lt : v.2.val < N * (gridOf m).K := by omega
          have hp_lt : v.2.val - 1 < N * (gridOf m).K := by omega
          let q := v.2.val / (gridOf m).K
          let l := v.2.val % (gridOf m).K
          have hq_lt : q < N := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
          have hv_dm : v.2.val = l + q * (gridOf m).K := by
            have := Nat.div_add_mod v.2.val (gridOf m).K; dsimp only [q, l]; linarith
          by_cases hl2 : l = 2
          · rw [ite_eq_left ⟨h04, hv_lt, hl2⟩]
            have hpdiv : (v.2.val - 1) / (gridOf m).K = q := by
              have heq : v.2.val - 1 = 1 + q * (gridOf m).K := by omega
              rw [heq, Nat.add_mul_div_right _ _ hKp, Nat.div_eq_of_lt (by omega), zero_add]
            have hpmod : (v.2.val - 1) % (gridOf m).K = 1 := by
              have heq : v.2.val - 1 = 1 + q * (gridOf m).K := by omega
              rw [heq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
            rw [flowStage_mark_eq fl N N_mid v hr u, flowStage_mark_eq fl N N_mid ((stepPerm N_lap).symm v) (by rw [hpred1]; exact hr) u, hpred2]; dsimp only
            have hq_nn : (0 : ℝ) ≤ (q : ℝ) / (N : ℝ) := by positivity
            have hq_le1 : ((q + 1 : ℕ) : ℝ) / (N : ℝ) ≤ 1 := by
              rw [div_le_one hN_pos]; exact_mod_cast (show q + 1 ≤ N by omega)
            have h1N_le1 : (1 : ℝ) / (N : ℝ) ≤ 1 := by
              rw [div_le_one hN_pos]; exact_mod_cast hN
            have h1N_nn : (0 : ℝ) ≤ (1 : ℝ) / (N : ℝ) := by positivity
            have hl_not1 : ¬ (v.2.val % (gridOf m).K ≤ 1) := by change ¬ (l ≤ 1); omega
            rcases h04 with ha0 | ha4
            · simp only [ha0, ↓reduceIte, hv_lt.ne, hp_lt.ne, hpdiv, hpmod, hl_not1, le_refl]
              rw [(fl i b).hflow_add ((1 : ℝ) / (N : ℝ)) ⟨by linarith, h1N_le1⟩
                    ((q : ℝ) / (N : ℝ)) ⟨by linarith, by linarith [(show (q : ℝ) / (N : ℝ) ≤ ((q + 1 : ℕ) : ℝ) / (N : ℝ) by
                      apply div_le_div_of_nonneg_right _ hN_pos.le; push_cast; linarith)]⟩
                    ⟨by linarith, by
                      have : (1 : ℝ) / (N : ℝ) + (q : ℝ) / (N : ℝ) = ((q + 1 : ℕ) : ℝ) / (N : ℝ) := by
                        push_cast; ring
                      linarith⟩ u (hu i b)]
              congr 1; push_cast; ring
            · simp only [ha4, OfNat.ofNat_ne_zero, Nat.reduceEqDiff, or_self, ↓reduceIte,
                hv_lt.ne, hp_lt.ne, hpdiv, hpmod, hl_not1, le_refl]
              have hq_le1' : (q : ℝ) / (N : ℝ) ≤ 1 := by
                rw [div_le_one hN_pos]; exact_mod_cast (show q ≤ N by omega)
              rw [(fl i b).hflow_add (-(1 : ℝ) / (N : ℝ)) ⟨by rw [neg_div]; linarith, by rw [neg_div]; linarith⟩
                    (1 - (q : ℝ) / (N : ℝ)) ⟨by linarith, by linarith⟩
                    ⟨by
                      have : -(1 : ℝ) / (N : ℝ) + (1 - (q : ℝ) / (N : ℝ)) = 1 - ((q + 1 : ℕ) : ℝ) / (N : ℝ) := by
                        push_cast; ring
                      linarith, by rw [neg_div]; linarith⟩ u (hu i b)]
              congr 1; push_cast; ring
          · have hnot : ¬ ((a.val = 0 ∨ a.val = 4) ∧ v.2.val < N * (gridOf m).K ∧ v.2.val % (gridOf m).K = 2) := by
              intro h; exact hl2 h.2.2
            rw [ite_eq_right hnot]
            rw [flowStage_mark_eq fl N N_mid v hr u, flowStage_mark_eq fl N N_mid ((stepPerm N_lap).symm v) (by rw [hpred1]; exact hr) u, hpred2]; dsimp only
            by_cases hl0 : l = 0
            · have hq_pos : 1 ≤ q := Nat.pos_of_ne_zero fun hq0 => by
                rw [hq0, zero_mul, hl0, add_zero] at hv_dm; omega
              have hqK_eq : q * (gridOf m).K = (gridOf m).K + (q - 1) * (gridOf m).K := by
                cases hq : q with | zero => omega | succ q' => simp [Nat.succ_mul]; ring
              have heq_m1 : v.2.val - 1 = ((gridOf m).K - 1) + (q - 1) * (gridOf m).K := by
                have h1 : v.2.val = (gridOf m).K + (q - 1) * (gridOf m).K := by
                  calc v.2.val = l + q * (gridOf m).K := hv_dm
                    _ = 0 + q * (gridOf m).K := by rw [hl0]
                    _ = (gridOf m).K + (q - 1) * (gridOf m).K := by rw [zero_add, hqK_eq]
                omega
              have hpdiv : (v.2.val - 1) / (gridOf m).K = q - 1 := by
                rw [heq_m1, Nat.add_mul_div_right _ _ hKp, Nat.div_eq_of_lt (by omega), zero_add]
              have hpmod : (v.2.val - 1) % (gridOf m).K = (gridOf m).K - 1 := by
                rw [heq_m1, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
              have hq1 : (q - 1) + 1 = q := by omega
              have hl_le1 : v.2.val % (gridOf m).K ≤ 1 := by change l ≤ 1; omega
              have hdiv_v : v.2.val / (gridOf m).K = q := rfl
              rcases h04 with ha0 | ha4
              · simp only [ha0, ↓reduceIte, hv_lt.ne, hp_lt.ne, hpdiv, hpmod, hdiv_v, hl_le1,
                  show ¬ ((gridOf m).K - 1 ≤ 1) by omega, hq1]
              · simp only [ha4, OfNat.ofNat_ne_zero, Nat.reduceEqDiff, or_self, ↓reduceIte,
                  hv_lt.ne, hp_lt.ne, hpdiv, hpmod, hdiv_v, hl_le1, show ¬ ((gridOf m).K - 1 ≤ 1) by omega, hq1]
            · have hpdiv : (v.2.val - 1) / (gridOf m).K = q := by
                have heq : v.2.val - 1 = (l - 1) + q * (gridOf m).K := by omega
                have hl_lt : l < (gridOf m).K := Nat.mod_lt _ hKp
                rw [heq, Nat.add_mul_div_right _ _ hKp, Nat.div_eq_of_lt (by omega), zero_add]
              have hpmod : (v.2.val - 1) % (gridOf m).K = l - 1 := by
                have heq : v.2.val - 1 = (l - 1) + q * (gridOf m).K := by omega
                have hl_lt : l < (gridOf m).K := Nat.mod_lt _ hKp
                rw [heq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
              have hsame : (l ≤ 1 ↔ l - 1 ≤ 1) := by omega
              have hdiv_v : v.2.val / (gridOf m).K = q := rfl
              rcases h04 with ha0 | ha4
              · simp only [ha0, ↓reduceIte, hv_lt.ne, hp_lt.ne, hpdiv, hpmod, hdiv_v]
                by_cases h1 : l ≤ 1
                · simp only [show v.2.val % (gridOf m).K ≤ 1 from h1, hsame.mp h1, ↓reduceIte]
                · simp only [show ¬ v.2.val % (gridOf m).K ≤ 1 from h1, show ¬ (l - 1 ≤ 1) from fun h => h1 (hsame.mpr h), ↓reduceIte]
              · simp only [ha4, OfNat.ofNat_ne_zero, Nat.reduceEqDiff, or_self, ↓reduceIte,
                  hv_lt.ne, hp_lt.ne, hpdiv, hpmod, hdiv_v]
                by_cases h1 : l ≤ 1
                · simp only [show v.2.val % (gridOf m).K ≤ 1 from h1, hsame.mp h1, ↓reduceIte]
                · simp only [show ¬ v.2.val % (gridOf m).K ≤ 1 from h1, show ¬ (l - 1 ≤ 1) from fun h => h1 (hsame.mpr h), ↓reduceIte]
    · rw [ite_eq_right (fun h => h04 h.1)]
      by_cases hv0 : v.2.val = 0
      · have hp_eq : v.1 = (gridOf m).siteIdx (markSite i b a) := (mainRole_eq_mark_iff v.1 i b a).mp hr
        let p' := (gridOf m).mainPrev v.1
        have hpred1 : ((stepPerm N_lap).symm v).1 = p' := by
          rw [hpred_eq]; unfold stepPrevFun; rw [dite_eq_right (by omega)]
        have hp_pos : 0 < v.1.val := by
          rw [hp_eq]; change 0 < (17 * i.val + (if b then 10 else 2) + a.val) * (gridOf m).M
          cases b <;> (simp only [↓reduceIte, Bool.false_eq_true]; exact Nat.mul_pos (by omega) hMp)
        have hp'_val : p'.val = (17 * i.val + (if b then 10 else 2) + a.val) * (gridOf m).M - 1 := by
          dsimp only [p']; rw [(gridOf m).mainPrev_val_pos hp_pos, hp_eq]; rfl
        let d : ℕ := (if b then 10 else 2) + a.val - 1
        have hd_ge : 1 ≤ d := by cases b <;> (simp only [d, ↓reduceIte, Bool.false_eq_true]; omega)
        have hd_le : d ≤ 15 := by have := a.isLt; cases b <;> (simp only [d, ↓reduceIte, Bool.false_eq_true]; omega)
        have hp'_eq : p'.val = (d * (gridOf m).M + ((gridOf m).M - 1)) + i.val * (17 * (gridOf m).M) := by
          rw [hp'_val]
          have h1 : (17 * i.val + (if b then 10 else 2) + a.val) * (gridOf m).M =
              (d * (gridOf m).M + (gridOf m).M) + i.val * (17 * (gridOf m).M) := by
            have : (if b then 10 else 2) + a.val = d + 1 := by omega
            calc (17 * i.val + (if b then 10 else 2) + a.val) * (gridOf m).M
                = (17 * i.val + (d + 1)) * (gridOf m).M := by rw [← this]; ring_nf
              _ = (d * (gridOf m).M + (gridOf m).M) + i.val * (17 * (gridOf m).M) := by ring
          omega
        have hdlt : d * (gridOf m).M + ((gridOf m).M - 1) < 17 * (gridOf m).M := by
          have : d * (gridOf m).M ≤ 15 * (gridOf m).M := Nat.mul_le_mul_right _ hd_le
          omega
        have hp'_modM : p'.val % (gridOf m).M = (gridOf m).M - 1 := by
          have heq : p'.val = ((gridOf m).M - 1) + (d + 17 * i.val) * (gridOf m).M := by rw [hp'_eq]; ring
          rw [heq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
        have hnm : ∀ i' b' a', mainRole ((stepPerm N_lap).symm v).1 ≠ .mark i' b' a' := by
          rw [hpred1]; intro i' b' a' hmk
          have hpl := mainRole_plain_of_mod_ne p' (by rw [hp'_modM]; omega) (by rw [hp'_modM]; omega)
          rw [hpl] at hmk; cases hmk
        rw [flowStage_nonmark fl N N_mid _ hnm, hpred1]
        have hdiv : p'.val / (17 * (gridOf m).M) = i.val := by
          rw [hp'_eq, Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hdlt, zero_add]
        have hrem : (p'.val % (17 * (gridOf m).M)) / (gridOf m).M = d := by
          rw [hp'_eq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hdlt, add_comm,
              Nat.add_mul_div_right _ _ hMp, Nat.div_eq_of_lt (by omega), zero_add]
        dsimp only; rw [hdiv, hrem, dite_eq_left i.isLt]
        unfold flowStage; rw [hr]; dsimp only
        have ha_lt := a.isLt
        have ha_cases : a.val = 1 ∨ a.val = 2 ∨ a.val = 3 ∨ a.val = 5 ∨ a.val = 6 := by omega
        rcases ha_cases with ha | ha | ha | ha | ha <;> (cases b <;> simp [d, ha])
      · have hv_pos : 0 < v.2.val := Nat.pos_of_ne_zero hv0
        have hpred1 : ((stepPerm N_lap).symm v).1 = v.1 := by
          rw [hpred_eq]; unfold stepPrevFun; rw [dite_eq_left hv_pos]
        rw [flowStage_mark_eq fl N N_mid v hr u, flowStage_mark_eq fl N N_mid ((stepPerm N_lap).symm v) (by rw [hpred1]; exact hr) u]; dsimp only
        have ha0 : a.val ≠ 0 := fun h => h04 (Or.inl h)
        have ha4 : a.val ≠ 4 := fun h => h04 (Or.inr h)
        simp [ha0, ha4]
  | _ =>
    have hnm_v : ∀ i b a, mainRole v.1 ≠ .mark i b a := by intro i b a h; rw [hr] at h; cases h
    by_cases hv_pos : 0 < v.2.val
    · have hpred1 : ((stepPerm N_lap).symm v).1 = v.1 := by
        rw [hpred_eq]; unfold stepPrevFun; rw [dite_eq_left hv_pos]
      rw [flowStage_nonmark fl N N_mid v hnm_v,
          flowStage_nonmark fl N N_mid _ (by rw [hpred1]; exact hnm_v), hpred1]
    · have hv0 : v.2.val = 0 := by omega
      let p' := (gridOf m).mainPrev v.1
      have hpred1 : ((stepPerm N_lap).symm v).1 = p' := by
        rw [hpred_eq]; unfold stepPrevFun; rw [dite_eq_right hv_pos]
      have hpred2 : ((stepPerm N_lap).symm v).2.val = slotCount N_lap p' - 1 := by
        rw [hpred_eq]; unfold stepPrevFun; rw [dite_eq_right hv_pos]
      cases hr' : mainRole p' with
      | mark i b a =>
        have hp'_eq : p' = (gridOf m).siteIdx (markSite i b a) := (mainRole_eq_mark_iff p' i b a).mp hr'
        have hv1_val : v.1.val = (17 * i.val + (if b then 10 else 2) + a.val) * (gridOf m).M + 1 := by
          have hnxt : (gridOf m).mainNext p' = v.1 := by dsimp only [p']; exact (gridOf m).mainNext_mainPrev v.1
          have hp'_lt : p'.val + 1 < (gridOf m).P := by
            rw [hp'_eq]
            have h1 : (17 * i.val + (if b then 10 else 2) + a.val) < 17 * (m + 1) + 2 := by
              have := i.isLt; have := a.isLt; cases b <;> simp <;> omega
            have h2 : ((gridOf m).siteIdx (markSite i b a)).val < (17 * (m + 1) + 2) * (gridOf m).M :=
              Nat.mul_lt_mul_of_pos_right h1 hMp
            have hP_ge : (17 * (m + 1) + 2) * (gridOf m).M + 1 < (gridOf m).P := by
              have hB : (gridOf m).B = 17 * (m + 1) + 2 := rfl
              rw [← hB]; unfold GridParams.P; omega
            omega
          have hnv : ((gridOf m).mainNext p').val = p'.val + 1 := by
            unfold GridParams.mainNext; dsimp only; rw [Nat.mod_eq_of_lt hp'_lt]
          rw [← hnxt, hnv, hp'_eq]; rfl
        let d : ℕ := (if b then 10 else 2) + a.val
        have hd_lt17 : d * (gridOf m).M + 1 < 17 * (gridOf m).M := by
          have : d ≤ 16 := by have := a.isLt; cases b <;> (simp only [d, ↓reduceIte, Bool.false_eq_true]; omega)
          have h1 : d * (gridOf m).M ≤ 16 * (gridOf m).M := Nat.mul_le_mul_right _ this
          omega
        have hv_split : v.1.val = (d * (gridOf m).M + 1) + i.val * (17 * (gridOf m).M) := by
          rw [hv1_val]; dsimp only [d]; ring
        have hdiv : v.1.val / (17 * (gridOf m).M) = i.val := by
          rw [hv_split, Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hd_lt17, zero_add]
        have hrem : (v.1.val % (17 * (gridOf m).M)) / (gridOf m).M = d := by
          rw [hv_split, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hd_lt17, add_comm,
              Nat.add_mul_div_right _ _ hMp, Nat.div_eq_of_lt (by omega), zero_add]
        rw [flowStage_nonmark fl N N_mid v hnm_v]; dsimp only
        rw [hdiv, hrem, dite_eq_left i.isLt]
        rw [flowStage_mark_eq fl N N_mid ((stepPerm N_lap).symm v) (by rw [hpred1]; exact hr') u, hpred2]; dsimp only
        have hsc : slotCount N_lap p' = N_lap (i, b, a) * (gridOf m).K + 1 := by unfold slotCount; rw [hr']
        rw [hsc, Nat.add_sub_cancel]
        have ha_lt := a.isLt
        have ha_cases : a.val = 0 ∨ a.val = 1 ∨ a.val = 2 ∨ a.val = 3 ∨ a.val = 4 ∨ a.val = 5 ∨ a.val = 6 := by omega
        rcases ha_cases with h0 | h1 | h2 | h3 | h4 | h5 | h6
        · have hl : N_lap (i, b, a) = N := by dsimp only [N_lap, flowLapCount]; rw [ite_eq_left (Or.inl h0)]
          rw [hl]; cases b <;> simp [d, h0]
        · cases b <;> simp [d, h1]
        · cases b <;> simp [d, h2]
        · cases b <;> simp [d, h3]
        · have hl : N_lap (i, b, a) = N := by dsimp only [N_lap, flowLapCount]; rw [ite_eq_left (Or.inr h4)]
          rw [hl]; cases b <;> simp [d, h4]
        · cases b <;> simp [d, h5]
        · cases b <;> simp [d, h6]
      | _ =>
        have hnm_p' : ∀ i b a, mainRole ((stepPerm N_lap).symm v).1 ≠ .mark i b a := by
          rw [hpred1]; intro i b a h; rw [hr'] at h; cases h
        rw [flowStage_nonmark fl N N_mid v hnm_v, flowStage_nonmark fl N N_mid _ hnm_p', hpred1]
        exact flowStage_nonmark_mainPrev_eq fl v.1 hnm_v u

/-! ### Section 4: Labels, Block Selectors & Switch Jump/Pairing Identities -/

def uTrue (x : Circular.Param m) : U m := fun k => x (k, true)
def uFalse (x : Circular.Param m) : U m := fun k => x (k, false)
def uBlock (i : Fin m) (b : Bool) (x : Circular.Param m) : U m :=
  if b then uTrue x else Function.update (uTrue x) i (uFalse x i)

omit [NeZero m] in
theorem uTrue_continuous : Continuous (uTrue (m := m)) :=
  continuous_pi fun k => continuous_apply (k, true)

omit [NeZero m] in
theorem uBlock_continuous (i : Fin m) (b : Bool) : Continuous (uBlock (m := m) i b) := by
  unfold uBlock; cases b
  · simp only [Bool.false_eq_true, ↓reduceIte]
    refine continuous_pi fun k => ?_
    by_cases hki : k = i
    · subst hki; simp only [Function.update_self]; exact continuous_apply (k, false)
    · simp only [Function.update_of_ne hki]; exact continuous_apply (k, true)
  · exact uTrue_continuous

omit [NeZero m] in
theorem uBlock_zero (i : Fin m) (b : Bool) : uBlock (m := m) i b 0 = 0 := by
  ext k; unfold uBlock uTrue uFalse; cases b
  · by_cases hki : k = i <;> simp [hki]
  · simp

omit [NeZero m] in
theorem uTrue_tendsto : Tendsto (uTrue (m := m)) (𝓝 0) (𝓝 0) := by
  have h0 : uTrue (m := m) 0 = 0 := by ext k; rfl
  rw [← h0]
  exact uTrue_continuous.tendsto 0

omit [NeZero m] in
theorem uBlock_tendsto (i : Fin m) (b : Bool) : Tendsto (uBlock (m := m) i b) (𝓝 0) (𝓝 0) := by
  simpa only [uBlock_zero] using (uBlock_continuous i b).tendsto 0

omit [NeZero m] in
theorem inSwitchInterval_disjoint {i₁ i₂ : Fin m} {p : Fin (gridOf m).P}
    (h1 : inSwitchInterval i₁ p = true) (h2 : inSwitchInterval i₂ p = true) : i₁ = i₂ := by
  have hMp := (gridOf m).M_pos
  unfold inSwitchInterval at h1 h2
  simp only [decide_eq_true_eq] at h1 h2
  by_contra hne
  have hval : i₁.val ≠ i₂.val := fun h => hne (Fin.ext h)
  rcases h1 with ⟨ha1, hb1⟩ | ⟨hi1, ha1, hb1⟩ <;> rcases h2 with ⟨ha2, hb2⟩ | ⟨hi2, ha2, hb2⟩
  · rcases lt_or_gt_of_ne hval with hlt | hgt
    · have := Nat.mul_le_mul_right (gridOf m).M (show 17 * i₁.val + 9 ≤ 17 * i₂.val + 1 by omega); omega
    · have := Nat.mul_le_mul_right (gridOf m).M (show 17 * i₂.val + 9 ≤ 17 * i₁.val + 1 by omega); omega
  · have := Nat.mul_le_mul_right (gridOf m).M (show 17 * i₁.val + 9 ≤ 17 * m + 1 by have := i₁.isLt; omega); omega
  · have := Nat.mul_le_mul_right (gridOf m).M (show 17 * i₂.val + 9 ≤ 17 * m + 1 by have := i₂.isLt; omega); omega
  · exact hval (hi1.trans hi2.symm)

omit [NeZero m] in
theorem select_labelOf_in {N_lap : Fin (m + 1) × Bool × Fin 7 → ℕ} {v : Vert m N_lap} {i : Fin m}
    (hin : inSwitchInterval i v.1 = true) (x : Circular.Param m) :
    select (labelOf N_lap) v x = uBlock i false x := by
  ext k
  change x (labelOf N_lap (v, k)) = _
  unfold labelOf uBlock uTrue uFalse
  simp only [Bool.false_eq_true, ↓reduceIte]
  by_cases hki : k = i
  · subst hki; simp [hin]
  · have hout : inSwitchInterval k v.1 = false := by
      cases hc : inSwitchInterval k v.1
      · rfl
      · exact absurd (inSwitchInterval_disjoint hc hin) hki
    simp [hki, hout]

omit [NeZero m] in
theorem select_labelOf_out {N_lap : Fin (m + 1) × Bool × Fin 7 → ℕ} {v : Vert m N_lap}
    (hout : ∀ i : Fin m, inSwitchInterval i v.1 = false) (x : Circular.Param m) :
    select (labelOf N_lap) v x = uTrue x := by
  ext k
  change x (labelOf N_lap (v, k)) = x (k, true)
  unfold labelOf; simp [hout k]

set_option maxRecDepth 16384 in
theorem inSwitchInterval_markSite (i : Fin (m + 1)) (b : Bool) (a : Fin 7) :
    (b = false → inSwitchInterval (coordOf i) ((gridOf m).siteIdx (markSite i b a)) = true) ∧
    (b = true → ∀ k : Fin m, inSwitchInterval k ((gridOf m).siteIdx (markSite i b a)) = false) := by
  have hMp := (gridOf m).M_pos
  have ha := a.isLt
  constructor
  · intro hb; subst hb; unfold inSwitchInterval; rw [decide_eq_true_eq]
    by_cases hltm : i.val < m
    · left
      have hc : (coordOf i).val = i.val := by unfold coordOf; rw [dite_eq_left hltm]
      rw [hc]
      change (17 * i.val + 1) * (gridOf m).M ≤ (17 * i.val + 2 + a.val) * (gridOf m).M ∧
        (17 * i.val + 2 + a.val) * (gridOf m).M < (17 * i.val + 9) * (gridOf m).M
      exact ⟨Nat.mul_le_mul_right _ (by omega), Nat.mul_lt_mul_of_pos_right (by omega) hMp⟩
    · right
      have him : i.val = m := by have := i.isLt; omega
      have hc : (coordOf i).val = 0 := by unfold coordOf; rw [dite_eq_right hltm]
      refine ⟨hc, ?_, ?_⟩
      · change (17 * m + 1) * (gridOf m).M ≤ (17 * i.val + 2 + a.val) * (gridOf m).M
        exact Nat.mul_le_mul_right _ (by omega)
      · change (17 * i.val + 2 + a.val) * (gridOf m).M < (17 * m + 9) * (gridOf m).M
        exact Nat.mul_lt_mul_of_pos_right (by omega) hMp
  · intro hb k; subst hb; unfold inSwitchInterval; rw [decide_eq_false_iff_not]
    rintro (⟨h1, h2⟩ | ⟨_, h1, h2⟩)
    · have h1' : 17 * k.val + 1 ≤ 17 * i.val + 10 + a.val := Nat.le_of_mul_le_mul_right h1 hMp
      have h2' : 17 * i.val + 10 + a.val < 17 * k.val + 9 := Nat.lt_of_mul_lt_mul_right h2
      omega
    · have h1' : 17 * m + 1 ≤ 17 * i.val + 10 + a.val := Nat.le_of_mul_le_mul_right h1 hMp
      have h2' : 17 * i.val + 10 + a.val < 17 * m + 9 := Nat.lt_of_mul_lt_mul_right h2
      omega

set_option maxRecDepth 4096 in
omit [NeZero m] in
theorem select_labelOf_nonSwitch {N_lap : Fin (m + 1) × Bool × Fin 7 → ℕ} {v : Vert m N_lap}
    (hnsw : ∀ (i : Fin (m + 1)) (b : Bool), mainRole v.1 ≠ .sw i b) (x : Circular.Param m) :
    select (labelOf N_lap) ((stepPerm N_lap).symm v) x = select (labelOf N_lap) v x := by
  have hMp := (gridOf m).M_pos
  ext k
  change x (labelOf N_lap ((stepPerm N_lap).symm v, k)) = x (labelOf N_lap (v, k))
  unfold labelOf
  congr 2
  by_cases hpos : 0 < v.2.val
  · have h1 : ((stepPerm N_lap).symm v).1 = v.1 := by
      change (stepPrevFun N_lap v).1 = v.1; unfold stepPrevFun; rw [dite_eq_left hpos]
    rw [h1]
  · have h1 : ((stepPerm N_lap).symm v).1 = (gridOf m).mainPrev v.1 := by
      change (stepPrevFun N_lap v).1 = _; unfold stepPrevFun; rw [dite_eq_right hpos]
    rw [h1]
    unfold inSwitchInterval; dsimp only
    let jk : Fin (m + 1) := ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩
    let jm : Fin (m + 1) := ⟨m, Nat.lt_succ_self m⟩
    have hnotA : v.1.val ≠ (17 * k.val + 1) * (gridOf m).M := by
      intro heq; apply hnsw jk false; rw [mainRole_eq_sw_iff]; exact Fin.ext heq
    have hnotB : v.1.val ≠ (17 * k.val + 9) * (gridOf m).M := by
      intro heq; apply hnsw jk true; rw [mainRole_eq_sw_iff]; exact Fin.ext heq
    have hnotAm : v.1.val ≠ (17 * m + 1) * (gridOf m).M := by
      intro heq; apply hnsw jm false; rw [mainRole_eq_sw_iff]; exact Fin.ext heq
    have hnotBm : v.1.val ≠ (17 * m + 9) * (gridOf m).M := by
      intro heq; apply hnsw jm true; rw [mainRole_eq_sw_iff]; exact Fin.ext heq
    by_cases hv0 : v.1.val = 0
    · have hpr : ((gridOf m).mainPrev v.1).val = (gridOf m).P - 1 := (gridOf m).mainPrev_val_zero hv0
      have hBM := (gridOf m).P_sub_two_ge_BM
      have hge : (17 * k.val + 9) * (gridOf m).M ≤ (gridOf m).P - 1 := by
        have : (17 * k.val + 9) * (gridOf m).M < (gridOf m).B * (gridOf m).M :=
          Nat.mul_lt_mul_of_pos_right (by change 17 * k.val + 9 < 17 * (m + 1) + 2; omega) hMp
        omega
      have hgem : (17 * m + 9) * (gridOf m).M ≤ (gridOf m).P - 1 := by
        have : (17 * m + 9) * (gridOf m).M < (gridOf m).B * (gridOf m).M :=
          Nat.mul_lt_mul_of_pos_right (by change 17 * m + 9 < 17 * (m + 1) + 2; omega) hMp
        omega
      have hposA : 0 < (17 * k.val + 1) * (gridOf m).M := Nat.mul_pos (by omega) hMp
      have hposAm : 0 < (17 * m + 1) * (gridOf m).M := Nat.mul_pos (by omega) hMp
      rw [hv0, hpr]; congr 1; apply decide_eq_decide.mpr
      constructor <;> (rintro (⟨h1, h2⟩ | ⟨_, h1, h2⟩) <;> omega)
    · have hpr : ((gridOf m).mainPrev v.1).val = v.1.val - 1 := (gridOf m).mainPrev_val_pos (by omega)
      rw [hpr]; congr 1; apply decide_eq_decide.mpr
      constructor
      · rintro (⟨h1, h2⟩ | ⟨h0, h1, h2⟩)
        · left; omega
        · right; omega
      · rintro (⟨h1, h2⟩ | ⟨h0, h1, h2⟩)
        · left; omega
        · right; omega

theorem select_labelOf_switch {N_lap : Fin (m + 1) × Bool × Fin 7 → ℕ} (i : Fin (m + 1)) (b : Bool)
    (x : Circular.Param m) :
    let v_sw : Vert m N_lap := ⟨(gridOf m).siteIdx (swSite i b), ⟨0, slotCount_pos N_lap _⟩⟩
    select (labelOf N_lap) ((stepPerm N_lap).symm v_sw) x =
      (if b then uBlock (coordOf i) false x else uTrue x) ∧
    select (labelOf N_lap) v_sw x =
      (if b then uTrue x else uBlock (coordOf i) false x) := by
  intro v_sw
  have hMp := (gridOf m).M_pos
  have hprev_eq : ((stepPerm N_lap).symm v_sw).1 = (gridOf m).mainPrev v_sw.1 := by
    change (stepPrevFun N_lap v_sw).1 = _; unfold stepPrevFun; simp [v_sw]
  have hp_pos : 0 < v_sw.1.val := by
    change 0 < (17 * i.val + (if b then 9 else 1)) * (gridOf m).M
    cases b <;> (simp only [↓reduceIte, Bool.false_eq_true]; exact Nat.mul_pos (by omega) hMp)
  have hprev_val : ((stepPerm N_lap).symm v_sw).1.val = v_sw.1.val - 1 := by
    rw [hprev_eq]; exact (gridOf m).mainPrev_val_pos hp_pos
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hv_val : v_sw.1.val = (17 * i.val + 1) * (gridOf m).M := rfl
    refine ⟨select_labelOf_out (fun k => ?_) x, select_labelOf_in ?_ x⟩
    · unfold inSwitchInterval; rw [decide_eq_false_iff_not, hprev_val, hv_val]
      rintro (⟨h1, h2⟩ | ⟨_, h1, h2⟩)
      · have h1' : (17 * k.val + 1) * (gridOf m).M < (17 * i.val + 1) * (gridOf m).M := by omega
        have hlt : 17 * k.val + 1 < 17 * i.val + 1 := Nat.lt_of_mul_lt_mul_right h1'
        have hge : (17 * k.val + 9) * (gridOf m).M < (17 * i.val + 1) * (gridOf m).M :=
          Nat.mul_lt_mul_of_pos_right (by omega) hMp
        omega
      · have h1' : (17 * m + 1) * (gridOf m).M < (17 * i.val + 1) * (gridOf m).M := by omega
        have hlt : 17 * m + 1 < 17 * i.val + 1 := Nat.lt_of_mul_lt_mul_right h1'
        have := i.isLt; omega
    · unfold inSwitchInterval; rw [decide_eq_true_eq, hv_val]
      by_cases hltm : i.val < m
      · left; have hc : (coordOf i).val = i.val := by unfold coordOf; rw [dite_eq_left hltm]
        rw [hc]; exact ⟨le_rfl, Nat.mul_lt_mul_of_pos_right (by omega) hMp⟩
      · right; have him : i.val = m := by have := i.isLt; omega
        have hc : (coordOf i).val = 0 := by unfold coordOf; rw [dite_eq_right hltm]
        exact ⟨hc, by rw [him], by rw [him]; exact Nat.mul_lt_mul_of_pos_right (by omega) hMp⟩
  · simp only [↓reduceIte]
    have hv_val : v_sw.1.val = (17 * i.val + 9) * (gridOf m).M := rfl
    refine ⟨select_labelOf_in ?_ x, select_labelOf_out (fun k => ?_) x⟩
    · unfold inSwitchInterval; rw [decide_eq_true_eq, hprev_val, hv_val]
      by_cases hltm : i.val < m
      · left; have hc : (coordOf i).val = i.val := by unfold coordOf; rw [dite_eq_left hltm]
        rw [hc]
        have hle : (17 * i.val + 1) * (gridOf m).M + 1 ≤ (17 * i.val + 9) * (gridOf m).M := by
          have := Nat.mul_lt_mul_of_pos_right (show 17 * i.val + 1 < 17 * i.val + 9 by omega) hMp; omega
        exact ⟨by omega, by omega⟩
      · right; have him : i.val = m := by have := i.isLt; omega
        have hc : (coordOf i).val = 0 := by unfold coordOf; rw [dite_eq_right hltm]
        have hle : (17 * m + 1) * (gridOf m).M + 1 ≤ (17 * m + 9) * (gridOf m).M := by
          have := Nat.mul_lt_mul_of_pos_right (show 17 * m + 1 < 17 * m + 9 by omega) hMp; omega
        rw [him]; exact ⟨hc, by omega, by omega⟩
    · unfold inSwitchInterval; rw [decide_eq_false_iff_not, hv_val]
      rintro (⟨h1, h2⟩ | ⟨_, h1, h2⟩)
      · have h1' : 17 * k.val + 1 ≤ 17 * i.val + 9 := Nat.le_of_mul_le_mul_right h1 hMp
        have h2' : 17 * i.val + 9 < 17 * k.val + 9 := Nat.lt_of_mul_lt_mul_right h2
        omega
      · have h1' : 17 * m + 1 ≤ 17 * i.val + 9 := Nat.le_of_mul_le_mul_right h1 hMp
        have h2' : 17 * i.val + 9 < 17 * m + 9 := Nat.lt_of_mul_lt_mul_right h2
        omega

def swAngleOf (β : ℝ) (i : Fin (m + 1)) (b : Bool) (x : Circular.Param m) : ℝ :=
  if b then β + angle (coordOf i) (uTrue x) - angle (coordOf i) (uBlock (coordOf i) false x)
  else β + angle (coordOf i) (uTrue x) + angle (coordOf i) (uBlock (coordOf i) false x)

@[simp] theorem swAngleOf_zero (β : ℝ) (i : Fin (m + 1)) (b : Bool) : swAngleOf (m := m) β i b 0 = β := by
  unfold swAngleOf
  have ht : uTrue (m := m) 0 = 0 := by ext k; rfl
  have hf : uBlock (m := m) (coordOf i) false 0 = 0 := uBlock_zero (coordOf i) false
  rw [ht, hf, angle_zero]; cases b <;> simp

theorem swAngleOf_smooth (β : ℝ) (i : Fin (m + 1)) (b : Bool) :
    ∀ᶠ x in 𝓝 (0 : Circular.Param m), ContDiffAt ℝ ∞ (swAngleOf β i b) x := by
  have h1 : Tendsto (uTrue (m := m)) (𝓝 0) (𝓝 0) := uTrue_tendsto
  have h2 : Tendsto (uBlock (m := m) (coordOf i) false) (𝓝 0) (𝓝 0) := uBlock_tendsto (coordOf i) false
  have hs1 : ContDiff ℝ ∞ (uTrue (m := m)) :=
    contDiff_pi.mpr fun k => (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Circular.J m => ℝ) (k, true)).contDiff
  have hs2 : ContDiff ℝ ∞ (uBlock (m := m) (coordOf i) false) := by
    apply contDiff_pi.mpr; intro k
    unfold uBlock uTrue uFalse; simp only [Bool.false_eq_true, ↓reduceIte]
    by_cases hki : k = coordOf i
    · subst hki; simp only [Function.update_self]
      exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Circular.J m => ℝ) (coordOf i, false)).contDiff
    · simp only [Function.update_of_ne hki]
      exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Circular.J m => ℝ) (k, true)).contDiff
  filter_upwards [h1.eventually (angle_near (coordOf i)), h2.eventually (angle_near (coordOf i))] with x hx1 hx2
  unfold swAngleOf
  have ha1 : ContDiffAt ℝ ∞ (fun y => angle (coordOf i) (uTrue y)) x := hx1.1.comp x hs1.contDiffAt
  have ha2 : ContDiffAt ℝ ∞ (fun y => angle (coordOf i) (uBlock (coordOf i) false y)) x := hx2.1.comp x hs2.contDiffAt
  cases b
  · exact (contDiffAt_const.add ha1).add ha2
  · exact (contDiffAt_const.add ha1).sub ha2

/-- Exact switch momentum jump (parallel to `swNormal`) AND exact action-shift pairing `swH`! -/
theorem switch_jump_and_shift {pg : PerturbedGrid (gridOf m)} {r : ℝ} (pi : PolyInput pg r)
    (i : Fin (m + 1)) :
    let β := π / ((gridOf m).P : ℝ)
    let vA : Vert m pi.N_lap := ⟨(gridOf m).siteIdx (swSite i false), ⟨0, slotCount_pos _ _⟩⟩
    let vB : Vert m pi.N_lap := ⟨(gridOf m).siteIdx (swSite i true), ⟨0, slotCount_pos _ _⟩⟩
    let pEdge (v : Vert m pi.N_lap) (x : Circular.Param m) : E m :=
      sphChart (pi.momDir v) (frameOf pi.momDir pi.bc.θ pg v) (select (labelOf pi.N_lap) v x)
    ∀ᶠ x in 𝓝 (0 : Circular.Param m),
      (let φA := pg.mainAng ((gridOf m).siteIdx (swSite i false))
       let eA : E m := left2 φA; let wA : E m := -dir2 φA
       pEdge ((stepPerm pi.N_lap).symm vA) x - pEdge vA x =
         (rho (coordOf i) (uTrue x) * (2 * sin (β + angle (coordOf i) (uTrue x) - angle (coordOf i) (uBlock (coordOf i) false x)))) •
           swNormal β eA wA (-1) (swAngleOf β i false x)) ∧
      (let φB := pg.mainAng ((gridOf m).siteIdx (swSite i true))
       let eB : E m := left2 φB; let wB : E m := -dir2 φB
       pEdge ((stepPerm pi.N_lap).symm vB) x - pEdge vB x =
         (rho (coordOf i) (uTrue x) * (2 * sin (β + angle (coordOf i) (uBlock (coordOf i) false x) + angle (coordOf i) (uTrue x)))) •
           swNormal β eB wB 1 (swAngleOf β i true x)) ∧
      (let φA := pg.mainAng ((gridOf m).siteIdx (swSite i false))
       inner ℝ (pEdge ((stepPerm pi.N_lap).symm vA) x - pEdge vA x)
         (pi.c_sw • swShift β (left2 φA) (-dir2 φA) (-1) (swAngleOf β i false x)) =
       pi.c_sw * rho (coordOf i) (uTrue x) *
         (2 * sin (β + angle (coordOf i) (uTrue x) - angle (coordOf i) (uBlock (coordOf i) false x)) *
           swF β (β + angle (coordOf i) (uTrue x) + angle (coordOf i) (uBlock (coordOf i) false x)))) ∧
      (let φB := pg.mainAng ((gridOf m).siteIdx (swSite i true))
       inner ℝ (pEdge ((stepPerm pi.N_lap).symm vB) x - pEdge vB x)
         (pi.c_sw • swShift β (left2 φB) (-dir2 φB) 1 (swAngleOf β i true x)) =
       pi.c_sw * rho (coordOf i) (uTrue x) *
         (2 * sin (β + angle (coordOf i) (uBlock (coordOf i) false x) + angle (coordOf i) (uTrue x)) *
           swF β (β + angle (coordOf i) (uTrue x) - angle (coordOf i) (uBlock (coordOf i) false x)))) ∧
      (let φA := pg.mainAng ((gridOf m).siteIdx (swSite i false))
       let φB := pg.mainAng ((gridOf m).siteIdx (swSite i true))
       inner ℝ (pEdge ((stepPerm pi.N_lap).symm vA) x - pEdge vA x)
         (pi.c_sw • swShift β (left2 φA) (-dir2 φA) (-1) (swAngleOf β i false x)) +
       inner ℝ (pEdge ((stepPerm pi.N_lap).symm vB) x - pEdge vB x)
         (pi.c_sw • swShift β (left2 φB) (-dir2 φB) 1 (swAngleOf β i true x)) =
       pi.c_sw * rho (coordOf i) (uTrue x) * swH β (angle (coordOf i) (uBlock (coordOf i) false x)) (β + angle (coordOf i) (uTrue x))) := by
  intro β vA vB pEdge
  have h1 : Tendsto (uTrue (m := m)) (𝓝 0) (𝓝 0) := uTrue_tendsto
  have h2 : Tendsto (uBlock (m := m) (coordOf i) false) (𝓝 0) (𝓝 0) := uBlock_tendsto (coordOf i) false
  have hrot_left (α γ : ℝ) : cos γ • left2 (m := m) α + sin γ • dir2 α = left2 (α - γ) := by
    unfold left2 dir2
    have hsin : -sin (α - γ) = -(cos γ * sin α) + sin γ * cos α := by rw [sin_sub]; ring
    have hcos : cos (α - γ) = cos γ * cos α + sin γ * sin α := by rw [cos_sub]; ring
    rw [smul_add, smul_add, smul_smul, smul_smul, smul_smul, smul_smul, hsin, hcos]; module
  have hrot_left_neg (α γ : ℝ) : cos γ • left2 (m := m) α + sin γ • (-dir2 α) = left2 (α + γ) := by
    have h := hrot_left α (-γ)
    rw [cos_neg, sin_neg, sub_neg_eq_add] at h
    rw [← h]; module
  have hleft_swRay (φ τ : ℝ) : left2 (m := m) (φ + β - 2 * τ) = swRay β (left2 φ) (-dir2 φ) τ := by
    unfold swRay; rw [show φ + β - 2 * τ = φ + (β - 2 * τ) by ring, left2_add]; module
  have hleft_swRay_in (φ γ : ℝ) : left2 (m := m) (φ - β - 2 * γ) = swRay β (left2 φ) (-dir2 φ) (β + γ) := by
    rw [show φ - β - 2 * γ = φ + β - 2 * (β + γ) by ring]; exact hleft_swRay φ (β + γ)
  have hleft_swRay_out_neg (φ γ : ℝ) : left2 (m := m) (φ + β + 2 * γ) = swRay β (left2 φ) (-dir2 φ) (-γ) := by
    rw [show φ + β + 2 * γ = φ + β - 2 * (-γ) by ring]; exact hleft_swRay φ (-γ)
  have hdirA := pi.switch_dirs i false
  have hdirB := pi.switch_dirs i true
  have halA := frameOf_switch_align (θ_bend := pi.bc.θ) i false hdirA.1 hdirA.2
  have halB := frameOf_switch_align (θ_bend := pi.bc.θ) i true hdirB.1 hdirB.2
  have hrayA := pg.site_switch_rays (m := m) (swSite i false)
  have hrayB := pg.site_switch_rays (m := m) (swSite i true)
  have hdirA_in : pi.momDir ((stepPerm pi.N_lap).symm vA) = left2 (pg.mainAng ((gridOf m).siteIdx (swSite i false)) - β) := by
    rw [hdirA.1, hrayA.2.2.1]; symm
    have h := hleft_swRay_in (pg.mainAng ((gridOf m).siteIdx (swSite i false))) 0
    rw [mul_zero, sub_zero, add_zero] at h; exact h
  have hdirA_out : pi.momDir vA = left2 (pg.mainAng ((gridOf m).siteIdx (swSite i false)) + β) := by
    rw [hdirA.2, hrayA.2.2.2.1]; symm
    have h := hleft_swRay (pg.mainAng ((gridOf m).siteIdx (swSite i false))) 0
    rw [mul_zero, sub_zero] at h; exact h
  have hdirB_in : pi.momDir ((stepPerm pi.N_lap).symm vB) = left2 (pg.mainAng ((gridOf m).siteIdx (swSite i true)) - β) := by
    rw [hdirB.1, hrayB.2.2.1]; symm
    have h := hleft_swRay_in (pg.mainAng ((gridOf m).siteIdx (swSite i true))) 0
    rw [mul_zero, sub_zero, add_zero] at h; exact h
  have hdirB_out : pi.momDir vB = left2 (pg.mainAng ((gridOf m).siteIdx (swSite i true)) + β) := by
    rw [hdirB.2, hrayB.2.2.2.1]; symm
    have h := hleft_swRay (pg.mainAng ((gridOf m).siteIdx (swSite i true))) 0
    rw [mul_zero, sub_zero] at h; exact h
  filter_upwards [h1.eventually (angle_near (coordOf i)), h2.eventually (angle_near (coordOf i))] with x hx1 hx2
  have hrho_eq : rho (coordOf i) (uBlock (coordOf i) false x) = rho (coordOf i) (uTrue x) :=
    rho_same (coordOf i) fun j hj => by unfold uBlock; simp [hj]
  have hpass_eq (k : Fin m) (hk : k ≠ coordOf i) : uBlock (coordOf i) false x k = uTrue x k := by
    unfold uBlock; simp [hk]
  set z := angle (coordOf i) (uTrue x)
  set t := angle (coordOf i) (uBlock (coordOf i) false x)
  have hA : pEdge ((stepPerm pi.N_lap).symm vA) x - pEdge vA x =
      (rho (coordOf i) (uTrue x) * (2 * sin (β + z - t))) •
        swNormal β (left2 (pg.mainAng ((gridOf m).siteIdx (swSite i false))))
          (-dir2 (pg.mainAng ((gridOf m).siteIdx (swSite i false)))) (-1) (swAngleOf β i false x) := by
    let φA := pg.mainAng ((gridOf m).siteIdx (swSite i false))
    have hsel := select_labelOf_switch (N_lap := pi.N_lap) i false x
    dsimp only [pEdge, sphChart]
    rw [hsel.1, hsel.2]; simp only [Bool.false_eq_true, ↓reduceIte]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (coordOf i)), ← Finset.add_sum_erase _ _ (Finset.mem_univ (coordOf i))]
    have hsum_eq : ∑ k ∈ Finset.univ.erase (coordOf i), uTrue x k • frameOf pi.momDir pi.bc.θ pg ((stepPerm pi.N_lap).symm vA) k =
        ∑ k ∈ Finset.univ.erase (coordOf i), uBlock (coordOf i) false x k • frameOf pi.momDir pi.bc.θ pg vA k := by
      apply Finset.sum_congr rfl; intro k hk
      have hki := (Finset.mem_erase.mp hk).1
      rw [hpass_eq k hki, (halA.2.2 k hki).1]
    rw [hsum_eq, ← add_assoc, ← add_assoc, add_sub_add_right_eq_sub, hdirA_in, hdirA_out, halA.1, halA.2.1]
    simp only [Bool.false_eq_true, ↓reduceIte, one_smul]
    rw [← hx1.2.2, ← hx1.2.1, ← hx2.2.2, ← hx2.2.1, hrho_eq, mul_smul, mul_smul, mul_smul, mul_smul,
        ← smul_add, ← smul_add, ← smul_sub, hrot_left, hrot_left, hleft_swRay_in, hleft_swRay,
        swJump_false, smul_smul]
    rfl
  have hB : pEdge ((stepPerm pi.N_lap).symm vB) x - pEdge vB x =
      (rho (coordOf i) (uTrue x) * (2 * sin (β + t + z))) •
        swNormal β (left2 (pg.mainAng ((gridOf m).siteIdx (swSite i true))))
          (-dir2 (pg.mainAng ((gridOf m).siteIdx (swSite i true)))) 1 (swAngleOf β i true x) := by
    let φB := pg.mainAng ((gridOf m).siteIdx (swSite i true))
    have hsel := select_labelOf_switch (N_lap := pi.N_lap) i true x
    dsimp only [pEdge, sphChart]
    rw [hsel.1, hsel.2]; simp only [↓reduceIte]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (coordOf i)), ← Finset.add_sum_erase _ _ (Finset.mem_univ (coordOf i))]
    have hsum_eq : ∑ k ∈ Finset.univ.erase (coordOf i), uBlock (coordOf i) false x k • frameOf pi.momDir pi.bc.θ pg ((stepPerm pi.N_lap).symm vB) k =
        ∑ k ∈ Finset.univ.erase (coordOf i), uTrue x k • frameOf pi.momDir pi.bc.θ pg vB k := by
      apply Finset.sum_congr rfl; intro k hk
      have hki := (Finset.mem_erase.mp hk).1
      rw [hpass_eq k hki, (halB.2.2 k hki).1]
    rw [hsum_eq, ← add_assoc, ← add_assoc, add_sub_add_right_eq_sub, hdirB_in, hdirB_out, halB.1, halB.2.1]
    simp only [↓reduceIte, neg_one_smul]
    rw [← hx1.2.2, ← hx1.2.1, ← hx2.2.2, ← hx2.2.1, hrho_eq, mul_smul, mul_smul, mul_smul, mul_smul,
        ← smul_add, ← smul_add, ← smul_sub, hrot_left, hrot_left_neg, hleft_swRay_in,
        hleft_swRay_out_neg, swJump_true, smul_smul]
    rfl
  have hsup (φ σ : ℝ) (hσ : σ ^ 2 = 1) (U : ℝ) :
      inner ℝ (swNormal β (left2 (m := m) φ) (-dir2 φ) σ U)
        (swShift β (left2 φ) (-dir2 φ) σ U) = swF β U :=
    swSupport (left2_norm_sq φ) (by rw [inner_neg_left, inner_neg_right, neg_neg, dir2_norm_sq])
      (by rw [inner_neg_right, real_inner_comm, dir2_left2, sub_self, sin_zero, neg_zero]) hσ β U
  have hpairA :
      inner ℝ (pEdge ((stepPerm pi.N_lap).symm vA) x - pEdge vA x)
        (pi.c_sw • swShift β (left2 (pg.mainAng ((gridOf m).siteIdx (swSite i false))))
          (-dir2 (pg.mainAng ((gridOf m).siteIdx (swSite i false)))) (-1) (swAngleOf β i false x)) =
      pi.c_sw * rho (coordOf i) (uTrue x) * (2 * sin (β + z - t) * swF β (β + z + t)) := by
    rw [hA, real_inner_smul_left, inner_smul_right, hsup _ (-1) (by norm_num)]
    unfold swAngleOf; simp only [Bool.false_eq_true, ↓reduceIte]; ring
  have hpairB :
      inner ℝ (pEdge ((stepPerm pi.N_lap).symm vB) x - pEdge vB x)
        (pi.c_sw • swShift β (left2 (pg.mainAng ((gridOf m).siteIdx (swSite i true))))
          (-dir2 (pg.mainAng ((gridOf m).siteIdx (swSite i true)))) 1 (swAngleOf β i true x)) =
      pi.c_sw * rho (coordOf i) (uTrue x) * (2 * sin (β + t + z) * swF β (β + z - t)) := by
    rw [hB, real_inner_smul_left, inner_smul_right, hsup _ 1 (by norm_num)]
    unfold swAngleOf; simp only [↓reduceIte]; ring
  refine ⟨hA, hB, hpairA, hpairB, ?_⟩
  dsimp only
  rw [hpairA, hpairB]
  unfold swH
  have h1' : β + t + z = β + z + t := by ring
  rw [h1']; ring


end MarkFramesAndChange

/-! ### Section 5: Exact `2(m + 1)`-Interval Stationarity (`rowSums ivOf = 0`) -/

section IntervalDepDual

variable {m : ℕ} [NeZero m]

/-- Local interval action on a cyclic interval `S` with entry `a ∈ S` and exit `b ∉ S`. -/
def localAction {I : Type*} [Fintype I] [DecidableEq I]
    (σ : Equiv.Perm I) (S : Finset I) (a b : I)
    (p : I → Circular.Param m → E m →L[ℝ] ℝ) (Q0 : I → E m) (X : I → Circular.Param m → E m)
    (x : Circular.Param m) : ℝ :=
  (∑ v ∈ S, p v x (X (σ v) x - X v x)) +
    p (σ.symm a) x (X a x - Q0 a) - p b x (X b x - Q0 b)

omit [NeZero m] in
/-- Pure algebraic telescoping on a cyclic interval `S` with `S.image σ = insert b (S.erase a)`. -/
theorem interval_telescoping {I : Type*} [Fintype I] [DecidableEq I]
    (σ : Equiv.Perm I) (S : Finset I) (a b : I)
    (ha : a ∈ S) (hb : b ∉ S) (himg : S.image σ = insert b (S.erase a))
    (p : I → E m →L[ℝ] ℝ) (Δ : I → E m) :
    (∑ v ∈ S, p v (Δ (σ v) - Δ v)) + p (σ.symm a) (Δ a) - p b (Δ b) =
      (p (σ.symm a) - p a) (Δ a) + (p (σ.symm b) - p b) (Δ b) +
        ∑ v ∈ S.erase a, (p (σ.symm v) - p v) (Δ v) := by
  have hb_not_erase : b ∉ S.erase a := fun h => hb (Finset.mem_of_mem_erase h)
  have hsum1 : ∑ v ∈ S, p v (Δ (σ v)) =
      p (σ.symm b) (Δ b) + ∑ v ∈ S.erase a, p (σ.symm v) (Δ v) := by
    have heq : ∑ v ∈ S, p v (Δ (σ v)) = ∑ w ∈ S.image σ, p (σ.symm w) (Δ w) := by
      rw [Finset.sum_image (fun x _ y _ h => σ.injective h)]
      apply Finset.sum_congr rfl; intro v _; rw [Equiv.symm_apply_apply]
    rw [heq, himg, Finset.sum_insert hb_not_erase]
  have hsum2 : ∑ v ∈ S, p v (Δ v) = p a (Δ a) + ∑ v ∈ S.erase a, p v (Δ v) := by
    rw [← Finset.add_sum_erase _ _ ha]
  simp_rw [map_sub, Finset.sum_sub_distrib]
  rw [hsum1, hsum2, sub_apply, sub_apply]
  simp_rw [sub_apply, Finset.sum_sub_distrib]
  ring

omit [NeZero m] in
/-- `localAction` is invariant under adding wall-tangent offsets `z : I → E m`. -/
theorem localAction_add_offset {I : Type*} [Fintype I] [DecidableEq I]
    (σ : Equiv.Perm I) (S : Finset I) (a b : I)
    (ha : a ∈ S) (hb : b ∉ S) (himg : S.image σ = insert b (S.erase a))
    (p : I → Circular.Param m → E m →L[ℝ] ℝ) (Q0 : I → E m)
    (Q : I → Circular.Param m → E m) (z : I → E m) (x : Circular.Param m)
    (htan : ∀ v : I, (p (σ.symm v) x - p v x) (z v) = 0) :
    localAction σ S a b p Q0 (fun v y => Q v y + z v) x = localAction σ S a b p Q0 Q x := by
  have hdiff : localAction σ S a b p Q0 (fun v y => Q v y + z v) x - localAction σ S a b p Q0 Q x =
      (∑ v ∈ S, p v x (z (σ v) - z v)) + p (σ.symm a) x (z a) - p b x (z b) := by
    unfold localAction
    have hs : ∑ v ∈ S, p v x ((Q (σ v) x + z (σ v)) - (Q v x + z v)) -
        ∑ v ∈ S, p v x (Q (σ v) x - Q v x) = ∑ v ∈ S, p v x (z (σ v) - z v) := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro v _
      rw [← map_sub]; congr 1; abel
    have ha' : p (σ.symm a) x (Q a x + z a - Q0 a) - p (σ.symm a) x (Q a x - Q0 a) =
        p (σ.symm a) x (z a) := by rw [← map_sub]; congr 1; abel
    have hb' : p b x (Q b x + z b - Q0 b) - p b x (Q b x - Q0 b) =
        p b x (z b) := by rw [← map_sub]; congr 1; abel
    linarith
  have htel := interval_telescoping σ S a b ha hb himg (fun v => p v x) z
  have hzero : (p (σ.symm a) x - p a x) (z a) + (p (σ.symm b) x - p b x) (z b) +
      ∑ v ∈ S.erase a, (p (σ.symm v) x - p v x) (z v) = 0 := by
    rw [htan a, htan b, Finset.sum_eq_zero (fun v _ => htan v)]; ring
  linarith

omit [NeZero m] in
/-- Explicit shift form of `localAction` separating fixed chords from boundary/interior jumps. -/
theorem localAction_shift {I : Type*} [Fintype I] [DecidableEq I]
    (σ : Equiv.Perm I) (S : Finset I) (a b : I)
    (ha : a ∈ S) (hb : b ∉ S) (himg : S.image σ = insert b (S.erase a))
    (p : I → Circular.Param m → E m →L[ℝ] ℝ) (Q0 : I → E m)
    (Q : I → Circular.Param m → E m) (x : Circular.Param m)
    (hQ_int : ∀ v ∈ S.erase a, Q v x = Q0 v) :
    localAction σ S a b p Q0 Q x =
      (∑ v ∈ S, p v x (Q0 (σ v) - Q0 v)) +
        (p (σ.symm a) x - p a x) (Q a x - Q0 a) +
        (p (σ.symm b) x - p b x) (Q b x - Q0 b) := by
  let Δ : I → E m := fun v => Q v x - Q0 v
  have hsplit : localAction σ S a b p Q0 Q x - ∑ v ∈ S, p v x (Q0 (σ v) - Q0 v) =
      (∑ v ∈ S, p v x (Δ (σ v) - Δ v)) + p (σ.symm a) x (Δ a) - p b x (Δ b) := by
    unfold localAction
    have hs : ∑ v ∈ S, p v x (Q (σ v) x - Q v x) - ∑ v ∈ S, p v x (Q0 (σ v) - Q0 v) =
        ∑ v ∈ S, p v x (Δ (σ v) - Δ v) := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro v _
      rw [← map_sub]; congr 1; dsimp only [Δ]; abel
    linarith
  have htel := interval_telescoping σ S a b ha hb himg (fun v => p v x) Δ
  have hzero : ∑ v ∈ S.erase a, (p (σ.symm v) x - p v x) (Δ v) = 0 :=
    Finset.sum_eq_zero fun v hv => by dsimp only [Δ]; rw [hQ_int v hv, sub_self, map_zero]
  linarith

omit [NeZero m] in
/-- Directional derivative of `localAction` equals the interval sum of `fderiv (p v) x w (X (σ v) - X v)`! -/
theorem localAction_deriv {I : Type*} [Fintype I] [DecidableEq I]
    (σ : Equiv.Perm I) (S : Finset I) (a b : I)
    (ha : a ∈ S) (hb : b ∉ S) (himg : S.image σ = insert b (S.erase a))
    {p : I → Circular.Param m → E m →L[ℝ] ℝ} {Q0 : I → E m}
    {Q : I → Circular.Param m → E m} {z : I → E m} {x w : Circular.Param m}
    (hp : ∀ v : I, DifferentiableAt ℝ (p v) x)
    (hQ : ∀ v : I, DifferentiableAt ℝ (Q v) x)
    (htan_z : ∀ᶠ y in 𝓝 x, ∀ v : I, (p (σ.symm v) y - p v y) (z v) = 0)
    (htan_dQ : ∀ v : I, (p (σ.symm v) x - p v x) (fderiv ℝ (Q v) x w) = 0)
    (hpa_zero : fderiv ℝ (p (σ.symm a)) x w = 0)
    (hpb_zero : fderiv ℝ (p b) x w = 0) :
    fderiv ℝ (localAction σ S a b p Q0 Q) x w =
      ∑ v ∈ S, fderiv ℝ (p v) x w ((Q (σ v) x + z (σ v)) - (Q v x + z v)) := by
  let X : I → Circular.Param m → E m := fun v y => Q v y + z v
  have hX (v : I) : DifferentiableAt ℝ (X v) x := (hQ v).add (differentiableAt_const (z v))
  have hdX (v : I) : fderiv ℝ (X v) x = fderiv ℝ (Q v) x := fderiv_add_const (z v)
  have heq_ev : localAction σ S a b p Q0 X =ᶠ[𝓝 x] localAction σ S a b p Q0 Q :=
    htan_z.mono fun y hy => localAction_add_offset σ S a b ha hb himg p Q0 Q z y hy
  rw [← heq_ev.fderiv_eq]
  have hd_sum := HasFDerivAt.fun_sum (u := S) (fun v _ =>
    (hp v).hasFDerivAt.clm_apply ((hX (σ v)).hasFDerivAt.sub (hX v).hasFDerivAt))
  have hd_a := (hp (σ.symm a)).hasFDerivAt.clm_apply ((hX a).hasFDerivAt.sub (hasFDerivAt_const (Q0 a) x))
  have hd_b := (hp b).hasFDerivAt.clm_apply ((hX b).hasFDerivAt.sub (hasFDerivAt_const (Q0 b) x))
  have hd_tot := (hd_sum.add hd_a).sub hd_b
  have hval := DFunLike.congr_fun hd_tot.fderiv w
  change fderiv ℝ (localAction σ S a b p Q0 X) x w = _ at hval
  rw [hval]
  simp only [sub_apply, add_apply, sum_apply, Pi.sub_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply, zero_apply, sub_zero,
    hpa_zero, hpb_zero, add_zero, Finset.sum_add_distrib]
  simp_rw [hdX]
  dsimp only [X]
  have htel := interval_telescoping σ S a b ha hb himg (fun v => p v x) (fun v => fderiv ℝ (Q v) x w)
  have hzero : (p (σ.symm a) x - p a x) (fderiv ℝ (Q a) x w) +
      (p (σ.symm b) x - p b x) (fderiv ℝ (Q b) x w) +
      ∑ v ∈ S.erase a, (p (σ.symm v) x - p v x) (fderiv ℝ (Q v) x w) = 0 := by
    rw [htan_dQ a, htan_dQ b, Finset.sum_eq_zero (fun v _ => htan_dQ v)]; ring
  linarith

/-- Cyclic interval membership sets for coordinate-`0` intervals. -/
def ivSet0 (N_lap : Fin (m + 1) × Bool × Fin 7 → ℕ) (ℓ : Fin (m + 1) × Bool) :
    Finset (Vert m N_lap) :=
  Finset.univ.filter (fun v => ivOf N_lap (v, ⟨0, NeZero.pos m⟩) = ℓ)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
theorem ivSet0_step_image (N_lap : Fin (m + 1) × Bool × Fin 7 → ℕ) :
    let vA0 : Vert m N_lap := ⟨(gridOf m).siteIdx (swSite ⟨0, Nat.succ_pos m⟩ false), ⟨0, slotCount_pos _ _⟩⟩
    let vB0 : Vert m N_lap := ⟨(gridOf m).siteIdx (swSite ⟨0, Nat.succ_pos m⟩ true), ⟨0, slotCount_pos _ _⟩⟩
    let vAm : Vert m N_lap := ⟨(gridOf m).siteIdx (swSite ⟨m, Nat.lt_succ_self m⟩ false), ⟨0, slotCount_pos _ _⟩⟩
    let vBm : Vert m N_lap := ⟨(gridOf m).siteIdx (swSite ⟨m, Nat.lt_succ_self m⟩ true), ⟨0, slotCount_pos _ _⟩⟩
    let S0f := ivSet0 N_lap (⟨0, Nat.succ_pos m⟩, false)
    let Smf := ivSet0 N_lap (⟨m, Nat.lt_succ_self m⟩, false)
    let Smt := ivSet0 N_lap (⟨m, Nat.lt_succ_self m⟩, true)
    (vA0 ∈ S0f ∧ vB0 ∉ S0f ∧ S0f.image (stepPerm N_lap) = insert vB0 (S0f.erase vA0) ∧
      ∀ v ∈ S0f.erase vA0, ∀ i b, mainRole v.1 ≠ .sw i b) ∧
    (vAm ∈ Smf ∧ vBm ∉ Smf ∧ Smf.image (stepPerm N_lap) = insert vBm (Smf.erase vAm) ∧
      ∀ v ∈ Smf.erase vAm, ∀ i b, mainRole v.1 ≠ .sw i b) ∧
    (vBm ∈ Smt ∧ vA0 ∉ Smt ∧ Smt.image (stepPerm N_lap) = insert vA0 (Smt.erase vBm) ∧
      ∀ v ∈ Smt.erase vBm, ∀ i b, mainRole v.1 ≠ .sw i b) := by
  have hMp := (gridOf m).M_pos
  have hM := (gridOf m).M_ge
  have hm_pos : 0 < m := NeZero.pos m
  have hP_ge : (17 * (m + 1) + 2) * (gridOf m).M < (gridOf m).P - 1 := by
    have hBM := (gridOf m).P_sub_two_ge_BM
    have hB : (gridOf m).B = 17 * (m + 1) + 2 := rfl
    rw [← hB]; omega
  have hlt_9_17m1 : 9 * (gridOf m).M < (17 * m + 1) * (gridOf m).M :=
    Nat.mul_lt_mul_of_pos_right (by omega) hMp
  have hlt_17m1_9 : (17 * m + 1) * (gridOf m).M < (17 * m + 9) * (gridOf m).M :=
    Nat.mul_lt_mul_of_pos_right (by omega) hMp
  have hlt_17m9_B : (17 * m + 9) * (gridOf m).M < (17 * (m + 1) + 2) * (gridOf m).M :=
    Nat.mul_lt_mul_of_pos_right (by omega) hMp
  intro vA0 vB0 vAm vBm S0f Smf Smt
  have hiv_0f (v : Vert m N_lap) : v ∈ S0f ↔
      (gridOf m).M ≤ v.1.val ∧ v.1.val < 9 * (gridOf m).M := by
    simp only [S0f, ivSet0, Finset.mem_filter, Finset.mem_univ, true_and, ivOf,
      Nat.mul_zero, zero_add, one_mul]
    split_ifs with h1 h2 h3 <;> simp [Fin.ext_iff] <;> omega
  have hiv_mf (v : Vert m N_lap) : v ∈ Smf ↔
      (17 * m + 1) * (gridOf m).M ≤ v.1.val ∧ v.1.val < (17 * m + 9) * (gridOf m).M := by
    simp only [Smf, ivSet0, Finset.mem_filter, Finset.mem_univ, true_and, ivOf,
      Nat.mul_zero, zero_add, one_mul]
    split_ifs with h1 h2 h3 <;> simp [Fin.ext_iff] <;> omega
  have hiv_mt (v : Vert m N_lap) : v ∈ Smt ↔
      (17 * m + 9) * (gridOf m).M ≤ v.1.val ∨ v.1.val < (gridOf m).M := by
    simp only [Smt, ivSet0, Finset.mem_filter, Finset.mem_univ, true_and, ivOf,
      Nat.mul_zero, zero_add, one_mul]
    split_ifs with h1 h2 h3 <;> simp [Fin.ext_iff] <;> omega
  have hpred_val (w : Vert m N_lap) :
      ((stepPerm N_lap).symm w).1.val =
        if 0 < w.2.val then w.1.val
        else if 0 < w.1.val then w.1.val - 1 else (gridOf m).P - 1 := by
    change (stepPrevFun N_lap w).1.val = _
    unfold stepPrevFun
    by_cases h2 : 0 < w.2.val
    · rw [dite_eq_left h2, ite_eq_left h2]
    · rw [dite_eq_right h2, ite_eq_right h2]
      by_cases h1 : 0 < w.1.val
      · rw [ite_eq_left h1]; exact (gridOf m).mainPrev_val_pos h1
      · rw [ite_eq_right h1]; exact (gridOf m).mainPrev_val_zero (by omega)
  have himg_of_pred (S : Finset (Vert m N_lap)) (a b : Vert m N_lap)
      (hiff : ∀ w : Vert m N_lap, (stepPerm N_lap).symm w ∈ S ↔ w ∈ insert b (S.erase a)) :
      S.image (stepPerm N_lap) = insert b (S.erase a) := by
    ext w
    rw [Finset.mem_image]
    constructor
    · rintro ⟨v, hv, rfl⟩; exact (hiff _).mp (by simpa using hv)
    · intro hw; exact ⟨(stepPerm N_lap).symm w, (hiff w).mpr hw, Equiv.apply_symm_apply _ _⟩
  have hA0 : vA0.1.val = (gridOf m).M := by change (17 * 0 + 1) * (gridOf m).M = _; ring
  have hB0 : vB0.1.val = 9 * (gridOf m).M := by change (17 * 0 + 9) * (gridOf m).M = _; ring
  have hAm : vAm.1.val = (17 * m + 1) * (gridOf m).M := rfl
  have hBm : vBm.1.val = (17 * m + 9) * (gridOf m).M := rfl
  have hA0_2 : vA0.2.val = 0 := rfl
  have hB0_2 : vB0.2.val = 0 := rfl
  have hAm_2 : vAm.2.val = 0 := rfl
  have hBm_2 : vBm.2.val = 0 := rfl
  have hslot_sw (i : Fin (m + 1)) (b : Bool) : slotCount N_lap ((gridOf m).siteIdx (swSite i b)) = 1 := by
    unfold slotCount; rw [mainRole_swSite]
  have heq_sw (i : Fin (m + 1)) (b : Bool) (w : Vert m N_lap)
      (hw : w.1.val = (17 * i.val + (if b then 9 else 1)) * (gridOf m).M) :
      w = ⟨(gridOf m).siteIdx (swSite i b), ⟨0, slotCount_pos _ _⟩⟩ := by
    have h1 : w.1 = (gridOf m).siteIdx (swSite i b) := Fin.ext hw
    have hsc : slotCount N_lap w.1 = 1 := by rw [h1]; exact hslot_sw i b
    have hlt : w.2.val < 1 := Nat.lt_of_lt_of_eq w.2.isLt hsc
    exact vert_ext h1 (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hlt))
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩
  · exact (hiv_0f vA0).mpr ⟨by omega, by rw [hA0]; omega⟩
  · rw [hiv_0f, hB0]; omega
  · apply himg_of_pred; intro w
    rw [hiv_0f, Finset.mem_insert, Finset.mem_erase, hiv_0f, hpred_val]
    constructor
    · intro hp
      by_cases h2 : 0 < w.2.val
      · rw [ite_eq_left h2] at hp
        right; refine ⟨fun h => by rw [h, hA0_2] at h2; omega, hp⟩
      · rw [ite_eq_right h2] at hp
        by_cases h1 : 0 < w.1.val
        · rw [ite_eq_left h1] at hp
          by_cases hwB : w.1.val = 9 * (gridOf m).M
          · left; exact heq_sw ⟨0, Nat.succ_pos m⟩ true w (by simpa using hwB)
          · right; refine ⟨fun h => by rw [h, hA0] at hp; omega, by omega, by omega⟩
        · rw [ite_eq_right h1] at hp; omega
    · rintro (rfl | ⟨hne, hlo, hhi⟩)
      · rw [ite_eq_right (by omega), ite_eq_left (by omega), hB0]; omega
      · by_cases h2 : 0 < w.2.val
        · rw [ite_eq_left h2]; exact ⟨hlo, hhi⟩
        · rw [ite_eq_right h2, ite_eq_left (by omega)]
          have hw_ne : w.1.val ≠ (gridOf m).M := fun h => hne (heq_sw ⟨0, Nat.succ_pos m⟩ false w (by simpa using h))
          omega
  · intro v hv i b hr
    obtain ⟨hne, hv'⟩ := Finset.mem_erase.mp hv
    rw [hiv_0f] at hv'
    have hval : v.1.val = (17 * i.val + (if b then 9 else 1)) * (gridOf m).M := by
      have := (mainRole_eq_sw_iff v.1 i b).mp hr; exact congrArg Fin.val this
    rw [hval] at hv'
    have hhi : 17 * i.val + (if b then 9 else 1) < 9 := Nat.lt_of_mul_lt_mul_right hv'.2
    have hi0 : i.val = 0 := by cases b <;> simp at hhi; omega
    have hb0 : b = false := by
      cases b
      · rfl
      · simp at hhi
    subst hb0
    have hieq : i = ⟨0, Nat.succ_pos m⟩ := Fin.ext hi0; subst hieq
    exact hne (heq_sw ⟨0, Nat.succ_pos m⟩ false v hval)
  · exact (hiv_mf vAm).mpr ⟨by omega, by omega⟩
  · rw [hiv_mf, hBm]; omega
  · apply himg_of_pred; intro w
    rw [hiv_mf, Finset.mem_insert, Finset.mem_erase, hiv_mf, hpred_val]
    constructor
    · intro hp
      by_cases h2 : 0 < w.2.val
      · rw [ite_eq_left h2] at hp
        right; refine ⟨fun h => by rw [h, hAm_2] at h2; omega, hp⟩
      · rw [ite_eq_right h2] at hp
        by_cases h1 : 0 < w.1.val
        · rw [ite_eq_left h1] at hp
          by_cases hwB : w.1.val = (17 * m + 9) * (gridOf m).M
          · left; exact heq_sw ⟨m, Nat.lt_succ_self m⟩ true w (by simpa using hwB)
          · right; refine ⟨fun h => by rw [h, hAm] at hp; omega, by omega, by omega⟩
        · rw [ite_eq_right h1] at hp; omega
    · rintro (rfl | ⟨hne, hlo, hhi⟩)
      · rw [ite_eq_right (by omega), ite_eq_left (by omega), hBm]; omega
      · by_cases h2 : 0 < w.2.val
        · rw [ite_eq_left h2]; exact ⟨hlo, hhi⟩
        · rw [ite_eq_right h2, ite_eq_left (by omega)]
          have hw_ne : w.1.val ≠ (17 * m + 1) * (gridOf m).M :=
            fun h => hne (heq_sw ⟨m, Nat.lt_succ_self m⟩ false w (by simpa using h))
          omega
  · intro v hv i b hr
    obtain ⟨hne, hv'⟩ := Finset.mem_erase.mp hv
    rw [hiv_mf] at hv'
    have hval : v.1.val = (17 * i.val + (if b then 9 else 1)) * (gridOf m).M := by
      have := (mainRole_eq_sw_iff v.1 i b).mp hr; exact congrArg Fin.val this
    rw [hval] at hv'
    have hlo : 17 * m + 1 ≤ 17 * i.val + (if b then 9 else 1) := Nat.le_of_mul_le_mul_right hv'.1 hMp
    have hhi : 17 * i.val + (if b then 9 else 1) < 17 * m + 9 := Nat.lt_of_mul_lt_mul_right hv'.2
    have him : i.val = m := by have := i.isLt; cases b <;> simp at hlo hhi <;> omega
    have hb0 : b = false := by
      cases b
      · rfl
      · rw [him] at hhi; simp at hhi
    subst hb0
    have hieq : i = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext him; subst hieq
    exact hne (heq_sw ⟨m, Nat.lt_succ_self m⟩ false v hval)
  · exact (hiv_mt vBm).mpr (Or.inl (by omega))
  · rw [hiv_mt, hA0]; omega
  · apply himg_of_pred; intro w
    rw [hiv_mt, Finset.mem_insert, Finset.mem_erase, hiv_mt, hpred_val]
    constructor
    · intro hp
      by_cases h2 : 0 < w.2.val
      · rw [ite_eq_left h2] at hp
        right; refine ⟨fun h => by rw [h, hBm_2] at h2; omega, hp⟩
      · rw [ite_eq_right h2] at hp
        by_cases h1 : 0 < w.1.val
        · rw [ite_eq_left h1] at hp
          by_cases hwA : w.1.val = (gridOf m).M
          · left; exact heq_sw ⟨0, Nat.succ_pos m⟩ false w (by simpa using hwA)
          · right
            refine ⟨fun h => by rw [h, hBm] at hp; omega, ?_⟩
            rcases hp with h' | h'
            · left; omega
            · right; omega
        · rw [ite_eq_right h1] at hp
          right
          refine ⟨fun h => by rw [h, hBm] at h1; omega, Or.inr (by omega)⟩
    · rintro (rfl | ⟨hne, hp⟩)
      · rw [ite_eq_right (by omega), ite_eq_left (by omega), hA0]; right; omega
      · by_cases h2 : 0 < w.2.val
        · rw [ite_eq_left h2]; exact hp
        · rw [ite_eq_right h2]
          by_cases h1 : 0 < w.1.val
          · rw [ite_eq_left h1]
            rcases hp with hge | hlt
            · left
              have hw_ne : w.1.val ≠ (17 * m + 9) * (gridOf m).M :=
                fun h => hne (heq_sw ⟨m, Nat.lt_succ_self m⟩ true w (by simpa using h))
              omega
            · right; omega
          · rw [ite_eq_right h1]; left; omega
  · intro v hv i b hr
    obtain ⟨hne, hv'⟩ := Finset.mem_erase.mp hv
    rw [hiv_mt] at hv'
    have hval : v.1.val = (17 * i.val + (if b then 9 else 1)) * (gridOf m).M := by
      have := (mainRole_eq_sw_iff v.1 i b).mp hr; exact congrArg Fin.val this
    rw [hval] at hv'
    rcases hv' with hge | hlt
    · have hlo : 17 * m + 9 ≤ 17 * i.val + (if b then 9 else 1) := Nat.le_of_mul_le_mul_right hge hMp
      have him : i.val = m := by have := i.isLt; cases b <;> simp at hlo <;> omega
      have hb1 : b = true := by
        cases b
        · simp at hlo; omega
        · rfl
      subst hb1
      have hieq : i = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext him; subst hieq
      exact hne (heq_sw ⟨m, Nat.lt_succ_self m⟩ true v hval)
    · have hlt' : 17 * i.val + (if b then 9 else 1) < 1 := Nat.lt_of_mul_lt_mul_right (by simpa using hlt)
      cases b <;> simp at hlt'

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
/-- Master `2(m + 1)`-interval `rowSums ivOf = 0` theorem. -/
theorem interval_dep_dual {N_lap : Fin (m + 1) × Bool × Fin 7 → ℕ}
    {patch : Vert m N_lap → U m → E m}
    {Q : Vert m N_lap → Circular.Param m → E m}
    {B : Vert m N_lap → Submodule ℝ (E m)}
    {W : Type} {wallOf' : Vert m N_lap → W} {G : W → E m → ℝ}
    (hW_sm : ∀ w, ContDiff ℝ ∞ (G w))
    (hpatch_sm : ∀ v, ∀ᶠ u in 𝓝 (0 : U m), ContDiffAt ℝ ∞ (patch v) u)
    (hW_along : ∀ᶠ x in 𝓝 (0 : Circular.Param m), ∀ v,
      ContDiffAt ℝ ∞ (Q v) x ∧
      ∀ z : B v, G (wallOf' v) (Q v x + z.val) = 0 ∧
        ∃ c : ℝ, pull (labelOf N_lap) (form ∘ patch) ((stepPerm N_lap).symm v) x -
          pull (labelOf N_lap) (form ∘ patch) v x =
          c • fderiv ℝ (G (wallOf' v)) (Q v x + z.val))
    (hconst_glob : ∃ C : ℝ, ∀ᶠ x in 𝓝 (0 : Circular.Param m),
      action (stepPerm N_lap) (fun v => pull (labelOf N_lap) (form ∘ patch) v x) (fun v => Q v x) = C)
    (hloc_0f :
      let vA0 : Vert m N_lap := ⟨(gridOf m).siteIdx (swSite ⟨0, Nat.succ_pos m⟩ false), ⟨0, slotCount_pos _ _⟩⟩
      let vB0 : Vert m N_lap := ⟨(gridOf m).siteIdx (swSite ⟨0, Nat.succ_pos m⟩ true), ⟨0, slotCount_pos _ _⟩⟩
      ∀ᶠ x in 𝓝 (0 : Circular.Param m),
        fderiv ℝ (localAction (stepPerm N_lap) (ivSet0 N_lap (⟨0, Nat.succ_pos m⟩, false)) vA0 vB0
          (pull (labelOf N_lap) (form ∘ patch)) (fun v => Q v 0) Q) x
          (Pi.single (M := fun _ : Circular.J m => ℝ) (⟨0, NeZero.pos m⟩, false) (1 : ℝ)) = 0)
    (hloc_mf :
      let vAm : Vert m N_lap := ⟨(gridOf m).siteIdx (swSite ⟨m, Nat.lt_succ_self m⟩ false), ⟨0, slotCount_pos _ _⟩⟩
      let vBm : Vert m N_lap := ⟨(gridOf m).siteIdx (swSite ⟨m, Nat.lt_succ_self m⟩ true), ⟨0, slotCount_pos _ _⟩⟩
      ∀ᶠ x in 𝓝 (0 : Circular.Param m),
        fderiv ℝ (localAction (stepPerm N_lap) (ivSet0 N_lap (⟨m, Nat.lt_succ_self m⟩, false)) vAm vBm
          (pull (labelOf N_lap) (form ∘ patch)) (fun v => Q v 0) Q) x
          (Pi.single (M := fun _ : Circular.J m => ℝ) (⟨0, NeZero.pos m⟩, false) (1 : ℝ)) = 0)
    (hloc_mt :
      let vBm : Vert m N_lap := ⟨(gridOf m).siteIdx (swSite ⟨m, Nat.lt_succ_self m⟩ true), ⟨0, slotCount_pos _ _⟩⟩
      let vA0 : Vert m N_lap := ⟨(gridOf m).siteIdx (swSite ⟨0, Nat.succ_pos m⟩ false), ⟨0, slotCount_pos _ _⟩⟩
      ∀ᶠ x in 𝓝 (0 : Circular.Param m),
        fderiv ℝ (localAction (stepPerm N_lap) (ivSet0 N_lap (⟨m, Nat.lt_succ_self m⟩, true)) vBm vA0
          (pull (labelOf N_lap) (form ∘ patch)) (fun v => Q v 0) Q) x
          (Pi.single (M := fun _ : Circular.J m => ℝ) (⟨0, NeZero.pos m⟩, true) (1 : ℝ)) = 0) :
    ∀ᶠ x in 𝓝 (0 : Circular.Param m), ∀ z : (v : Vert m N_lap) → B v,
      rowSums (ivOf N_lap) (fun r => columns (labelOf N_lap) (form ∘ patch) r.1 r.2 x
        ((Q (stepPerm N_lap r.1) x + (z (stepPerm N_lap r.1)).val) - (Q r.1 x + (z r.1).val))) = 0 := by
  let σ := stepPerm N_lap
  let p := pull (labelOf N_lap) (form ∘ patch)
  obtain ⟨C_glob, hC_glob⟩ := hconst_glob
  have hp_sm : ∀ᶠ x in 𝓝 (0 : Circular.Param m), ∀ v : Vert m N_lap,
      DifferentiableAt ℝ (form (patch v)) (select (labelOf N_lap) v x) ∧
      DifferentiableAt ℝ (p v) x := by
    rw [eventually_all]; intro v
    have hform : ∀ᶠ u in 𝓝 (0 : U m), ContDiffAt ℝ ∞ (form (patch v)) u :=
      (hpatch_sm v).mono fun u hu => (innerSL ℝ (E := E m)).contDiff.contDiffAt.comp u hu
    filter_upwards [(select_limit (labelOf N_lap) v).eventually hform] with x hx
    have hd1 : DifferentiableAt ℝ (form (patch v)) (select (labelOf N_lap) v x) := hx.differentiableAt (by simp)
    exact ⟨hd1, hd1.comp x (select (labelOf N_lap) v).differentiableAt⟩
  have htan : ∀ᶠ x in 𝓝 (0 : Circular.Param m),
      (∀ v (z : B v), (p (σ.symm v) x - p v x) z.val = 0) ∧
      (∀ v (w : Circular.Param m), (p (σ.symm v) x - p v x) (fderiv ℝ (Q v) x w) = 0) := by
    filter_upwards [eventually_eventually_nhds.mpr hW_along] with x hx
    have hx0 := hx.self_of_nhds
    constructor
    · intro v z
      obtain ⟨_, c, hc⟩ := (hx0 v).2 0
      rw [ZeroMemClass.coe_zero, add_zero] at hc
      rw [hc, smul_apply, smul_eq_mul]
      have hconst : (fun t : ℝ => G (wallOf' v) (Q v x + t • z.val)) = fun _ => 0 := by
        funext t
        exact ((hx0 v).2 ⟨t • z.val, (B v).smul_mem t z.property⟩).1
      have hd_line : HasDerivAt (fun t : ℝ => Q v x + t • z.val) z.val 0 := by
        simpa using (hasDerivAt_const (0 : ℝ) (Q v x)).fun_add ((hasDerivAt_id (0 : ℝ)).smul_const z.val)
      have hd_comp := ((hW_sm (wallOf' v)).contDiffAt.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt 0 hd_line
      rw [zero_smul, add_zero] at hd_comp
      have hd0 : HasDerivAt (fun t : ℝ => G (wallOf' v) (Q v x + t • z.val)) 0 0 := by
        rw [hconst]; exact hasDerivAt_const 0 0
      rw [hd_comp.unique hd0, mul_zero]
    · intro v w
      obtain ⟨_, c, hc⟩ := (hx0 v).2 0
      rw [ZeroMemClass.coe_zero, add_zero] at hc
      rw [hc, smul_apply, smul_eq_mul]
      have hzero_ev : (fun y => G (wallOf' v) (Q v y)) =ᶠ[𝓝 x] fun _ => 0 :=
        hx.mono fun y hy => by simpa using ((hy v).2 0).1
      have hd_comp := ((hW_sm (wallOf' v)).contDiffAt.differentiableAt (by simp)).hasFDerivAt.comp x
        ((hx0 v).1.differentiableAt (by simp)).hasFDerivAt
      have hd0 : HasFDerivAt (fun y => G (wallOf' v) (Q v y)) (0 : Circular.Param m →L[ℝ] ℝ) x :=
        (hasFDerivAt_const (0 : ℝ) x).congr_of_eventuallyEq hzero_ev
      have hfd := DFunLike.congr_fun (hd_comp.unique hd0) w
      simp only [ContinuousLinearMap.comp_apply, zero_apply] at hfd
      rw [hfd, mul_zero]
  have hp_single (x : Circular.Param m) (hx : ∀ v, DifferentiableAt ℝ (form (patch v)) (select (labelOf N_lap) v x))
      (v : Vert m N_lap) (k0 : K m) (b0 : Bool) :
      fderiv ℝ (p v) x (Pi.single (M := fun _ : Circular.J m => ℝ) (k0, b0) (1 : ℝ)) =
        if labelOf N_lap (v, k0) = (k0, b0) then columns (labelOf N_lap) (form ∘ patch) v k0 x else 0 := by
    rw [select_deriv (labelOf N_lap) (hx v)]
    rw [Finset.sum_eq_single k0]
    · by_cases heq : labelOf N_lap (v, k0) = (k0, b0)
      · rw [ite_eq_left heq, heq, Pi.single_eq_same, one_smul]
      · rw [ite_eq_right heq, Pi.single_eq_of_ne heq, zero_smul]
    · intro k _ hkk0
      have hne : labelOf N_lap (v, k) ≠ (k0, b0) := fun h => hkk0 (congrArg Prod.fst h)
      rw [Pi.single_eq_of_ne hne, zero_smul]
    · intro hk0; exact absurd (Finset.mem_univ k0) hk0
  have hsets := ivSet0_step_image N_lap
  let vA0 : Vert m N_lap := ⟨(gridOf m).siteIdx (swSite ⟨0, Nat.succ_pos m⟩ false), ⟨0, slotCount_pos _ _⟩⟩
  let vB0 : Vert m N_lap := ⟨(gridOf m).siteIdx (swSite ⟨0, Nat.succ_pos m⟩ true), ⟨0, slotCount_pos _ _⟩⟩
  let vAm : Vert m N_lap := ⟨(gridOf m).siteIdx (swSite ⟨m, Nat.lt_succ_self m⟩ false), ⟨0, slotCount_pos _ _⟩⟩
  let vBm : Vert m N_lap := ⟨(gridOf m).siteIdx (swSite ⟨m, Nat.lt_succ_self m⟩ true), ⟨0, slotCount_pos _ _⟩⟩
  have hMp := (gridOf m).M_pos
  have hlab_of_select (v : Vert m N_lap) (b0 : Bool)
      (h : ∀ x : Circular.Param m, select (labelOf N_lap) v x ⟨0, NeZero.pos m⟩ = x (⟨0, NeZero.pos m⟩, b0)) :
      labelOf N_lap (v, ⟨0, NeZero.pos m⟩) = (⟨0, NeZero.pos m⟩, b0) := by
    have h1 : (Pi.single (M := fun _ : Circular.J m => ℝ) (⟨0, NeZero.pos m⟩, b0) (1 : ℝ))
        (labelOf N_lap (v, ⟨0, NeZero.pos m⟩)) =
        (Pi.single (M := fun _ : Circular.J m => ℝ) (⟨0, NeZero.pos m⟩, b0) (1 : ℝ)) (⟨0, NeZero.pos m⟩, b0) :=
      h (Pi.single (M := fun _ : Circular.J m => ℝ) (⟨0, NeZero.pos m⟩, b0) (1 : ℝ))
    rw [Pi.single_eq_same] at h1
    by_contra hne; rw [Pi.single_eq_of_ne hne] at h1; norm_num at h1
  have hlab_sw_prev_A (i : Fin (m + 1)) :
      let vA : Vert m N_lap := ⟨(gridOf m).siteIdx (swSite i false), ⟨0, slotCount_pos _ _⟩⟩
      labelOf N_lap (σ.symm vA, ⟨0, NeZero.pos m⟩) = (⟨0, NeZero.pos m⟩, true) := by
    intro vA; apply hlab_of_select; intro x
    have hsel := (select_labelOf_switch (N_lap := N_lap) i false x).1
    simp only [Bool.false_eq_true, ↓reduceIte] at hsel
    exact congrFun hsel ⟨0, NeZero.pos m⟩
  have hlab_sw_B (i : Fin (m + 1)) :
      let vB : Vert m N_lap := ⟨(gridOf m).siteIdx (swSite i true), ⟨0, slotCount_pos _ _⟩⟩
      labelOf N_lap (vB, ⟨0, NeZero.pos m⟩) = (⟨0, NeZero.pos m⟩, true) := by
    intro vB; apply hlab_of_select; intro x
    have hsel := (select_labelOf_switch (N_lap := N_lap) i true x).2
    simp only [↓reduceIte] at hsel
    exact congrFun hsel ⟨0, NeZero.pos m⟩
  have hlab_sw_prev_B (i : Fin (m + 1)) (hi : coordOf i = ⟨0, NeZero.pos m⟩) :
      let vB : Vert m N_lap := ⟨(gridOf m).siteIdx (swSite i true), ⟨0, slotCount_pos _ _⟩⟩
      labelOf N_lap (σ.symm vB, ⟨0, NeZero.pos m⟩) = (⟨0, NeZero.pos m⟩, false) := by
    intro vB; apply hlab_of_select; intro x
    have hsel := (select_labelOf_switch (N_lap := N_lap) i true x).1
    simp only [↓reduceIte, hi] at hsel
    simpa [uBlock, uFalse] using congrFun hsel ⟨0, NeZero.pos m⟩
  have hlab_sw_A (i : Fin (m + 1)) (hi : coordOf i = ⟨0, NeZero.pos m⟩) :
      let vA : Vert m N_lap := ⟨(gridOf m).siteIdx (swSite i false), ⟨0, slotCount_pos _ _⟩⟩
      labelOf N_lap (vA, ⟨0, NeZero.pos m⟩) = (⟨0, NeZero.pos m⟩, false) := by
    intro vA; apply hlab_of_select; intro x
    have hsel := (select_labelOf_switch (N_lap := N_lap) i false x).2
    simp only [Bool.false_eq_true, ↓reduceIte, hi] at hsel
    simpa [uBlock, uFalse] using congrFun hsel ⟨0, NeZero.pos m⟩
  have hc0 : coordOf (⟨0, Nat.succ_pos m⟩ : Fin (m + 1)) = ⟨0, NeZero.pos m⟩ := by unfold coordOf; simp [NeZero.pos m]
  have hcm : coordOf (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)) = ⟨0, NeZero.pos m⟩ := by unfold coordOf; simp
  filter_upwards [hp_sm, hW_along, eventually_eventually_nhds.mpr htan,
    eventually_eventually_nhds.mpr hC_glob, hloc_0f, hloc_mf, hloc_mt]
    with x hpx hWx htan_ev hC_ev h0f hmf hmt z
  have htan0 := htan_ev.self_of_nhds
  have hglob (k0 : K m) (b0 : Bool) :
      ∑ v : Vert m N_lap, (if labelOf N_lap (v, k0) = (k0, b0) then
        columns (labelOf N_lap) (form ∘ patch) v k0 x
          ((Q (σ v) x + (z (σ v)).val) - (Q v x + (z v).val)) else 0) = 0 := by
    let X : Vert m N_lap → Circular.Param m → E m := fun v y => Q v y + (z v).val
    have hX_const : ∀ᶠ y in 𝓝 x, action σ (fun v => p v y) (fun v => X v y) = C_glob := by
      filter_upwards [hC_ev, htan_ev] with y hy ht
      rw [action_tangent σ (fun v => p v y) (fun v => Q v y) (fun v => X v y)
        (fun v => sub_eq_zero.mp (by simpa [X] using ht.1 v (z v)))]
      exact hy
    have hst := action_stationary σ (fun v => (hpx v).2)
      (fun v => ((hWx v).1.differentiableAt (by simp)).add (differentiableAt_const _))
      hX_const (Pi.single (M := fun _ : Circular.J m => ℝ) (k0, b0) (1 : ℝ))
      (fun v => sub_eq_zero.mp (by change (p (σ.symm v) x - p v x) (fderiv ℝ (fun y => Q v y + (z v).val) x _) = 0; rw [fderiv_add_const]; exact htan0.2 v _))
    refine (Finset.sum_congr rfl fun v _ => ?_).trans hst
    rw [hp_single x (fun w => (hpx w).1) v k0 b0]
    by_cases h : labelOf N_lap (v, k0) = (k0, b0)
    · simp only [h, ↓reduceIte]; rfl
    · simp only [h, ↓reduceIte]; simp
  ext ⟨j, b⟩
  simp only [rowSums, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply, Fintype.sum_prod_type]
  have hiv_k (v : Vert m N_lap) (k : K m) (h : ivOf N_lap (v, k) = (j, b)) : k = coordOf j := by
    unfold ivOf at h
    by_cases hk0 : k.val = 0
    · rw [dite_eq_left hk0] at h
      have hj0m : j.val = 0 ∨ j.val = m := by
        split_ifs at h <;> (have := congrArg (fun p : Fin (m + 1) × Bool => p.1.val) h; dsimp only at this; omega)
      rcases hj0m with h0 | hm'
      · ext; unfold coordOf; simp [h0, hk0, NeZero.pos m]
      · ext; unfold coordOf; simp [hm', hk0]
    · rw [dite_eq_right hk0] at h
      have hjk : k.val = j.val := congrArg (fun p : Fin (m + 1) × Bool => p.1.val) h
      ext; unfold coordOf; rw [dite_eq_left (by omega)]; exact hjk
  have hsum_k : ∑ v : Vert m N_lap, ∑ k : K m,
      (if ivOf N_lap (v, k) = (j, b) then
        columns (labelOf N_lap) (form ∘ patch) v k x
          ((Q (σ v) x + (z (σ v)).val) - (Q v x + (z v).val)) else 0) =
      ∑ v : Vert m N_lap,
        if ivOf N_lap (v, coordOf j) = (j, b) then
          columns (labelOf N_lap) (form ∘ patch) v (coordOf j) x
            ((Q (σ v) x + (z (σ v)).val) - (Q v x + (z v).val)) else 0 := by
    apply Finset.sum_congr rfl; intro v _
    rw [Finset.sum_eq_single (coordOf j)]
    · intro k _ hk; rw [ite_eq_right (fun h => hk (hiv_k v k h))]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hsum_k]
  have hiv0_label (v : Vert m N_lap) (j0 : Fin (m + 1)) (b0 : Bool)
      (h : ivOf N_lap (v, ⟨0, NeZero.pos m⟩) = (j0, b0)) :
      labelOf N_lap (v, ⟨0, NeZero.pos m⟩) = (⟨0, NeZero.pos m⟩, b0) := by
    unfold ivOf at h; rw [dite_eq_left rfl] at h
    unfold labelOf inSwitchInterval
    simp only [Nat.mul_zero, zero_add, one_mul] at h ⊢
    split_ifs at h with h1 h2 h3
    · have hb : b0 = false := (congrArg Prod.snd h).symm; subst hb
      simp [h1]
    · have hb : b0 = true := (congrArg Prod.snd h).symm; subst hb
      have hlt1 : 9 * (gridOf m).M < (17 * m + 1) * (gridOf m).M :=
        Nat.mul_lt_mul_of_pos_right (by omega) hMp
      simp only [Prod.mk.injEq, true_and, Bool.not_eq_true', decide_eq_false_iff_not]
      rintro (h' | ⟨_, h'⟩) <;> omega
    · have hb : b0 = false := (congrArg Prod.snd h).symm; subst hb
      simp [h3]
    · have hb : b0 = true := (congrArg Prod.snd h).symm; subst hb
      simp only [Prod.mk.injEq, true_and, Bool.not_eq_true', decide_eq_false_iff_not]
      rintro (h' | ⟨_, h'⟩) <;> omega
  by_cases hj0 : j.val = 0
  · have hjeq : j = ⟨0, Nat.succ_pos m⟩ := Fin.ext hj0; subst hjeq
    rw [hc0]
    cases b
    · have hd := localAction_deriv (Q0 := fun v => Q v 0) σ (ivSet0 N_lap (⟨0, Nat.succ_pos m⟩, false)) vA0 vB0
        hsets.1.1 hsets.1.2.1 hsets.1.2.2.1
        (fun v => (hpx v).2) (fun v => (hWx v).1.differentiableAt (by simp))
        (htan_ev.mono fun y hy v => hy.1 v (z v)) (fun v => htan0.2 v _)
        (by rw [hp_single x (fun w => (hpx w).1) (σ.symm vA0) ⟨0, NeZero.pos m⟩ false,
                hlab_sw_prev_A ⟨0, Nat.succ_pos m⟩]; simp)
        (by rw [hp_single x (fun w => (hpx w).1) vB0 ⟨0, NeZero.pos m⟩ false,
                hlab_sw_B ⟨0, Nat.succ_pos m⟩]; simp)
      rw [h0f] at hd
      rw [← Finset.sum_filter, show Finset.univ.filter (fun v => ivOf N_lap (v, ⟨0, NeZero.pos m⟩) = (⟨0, Nat.succ_pos m⟩, false)) =
          ivSet0 N_lap (⟨0, Nat.succ_pos m⟩, false) from rfl]
      rw [hd]
      apply Finset.sum_congr rfl; intro v hv
      have hv' : ivOf N_lap (v, ⟨0, NeZero.pos m⟩) = (⟨0, Nat.succ_pos m⟩, false) := (Finset.mem_filter.mp hv).2
      rw [hp_single x (fun w => (hpx w).1) v ⟨0, NeZero.pos m⟩ false, hiv0_label v _ _ hv', ite_eq_left rfl]
    · have hmt_val : ∑ v ∈ ivSet0 N_lap (⟨m, Nat.lt_succ_self m⟩, true),
          columns (labelOf N_lap) (form ∘ patch) v ⟨0, NeZero.pos m⟩ x
            ((Q (σ v) x + (z (σ v)).val) - (Q v x + (z v).val)) = 0 := by
        have hd := localAction_deriv (Q0 := fun v => Q v 0) σ (ivSet0 N_lap (⟨m, Nat.lt_succ_self m⟩, true)) vBm vA0
          hsets.2.2.1 hsets.2.2.2.1 hsets.2.2.2.2.1
          (fun v => (hpx v).2) (fun v => (hWx v).1.differentiableAt (by simp))
          (htan_ev.mono fun y hy v => hy.1 v (z v)) (fun v => htan0.2 v _)
          (by rw [hp_single x (fun w => (hpx w).1) (σ.symm vBm) ⟨0, NeZero.pos m⟩ true,
                  hlab_sw_prev_B ⟨m, Nat.lt_succ_self m⟩ hcm]; simp)
          (by rw [hp_single x (fun w => (hpx w).1) vA0 ⟨0, NeZero.pos m⟩ true,
                  hlab_sw_A ⟨0, Nat.succ_pos m⟩ hc0]; simp)
        rw [hmt] at hd
        rw [hd]
        apply Finset.sum_congr rfl; intro v hv
        have hv' : ivOf N_lap (v, ⟨0, NeZero.pos m⟩) = (⟨m, Nat.lt_succ_self m⟩, true) := (Finset.mem_filter.mp hv).2
        rw [hp_single x (fun w => (hpx w).1) v ⟨0, NeZero.pos m⟩ true, hiv0_label v _ _ hv', ite_eq_left rfl]
      have hsplit_true : ∑ v : Vert m N_lap,
          (if labelOf N_lap (v, ⟨0, NeZero.pos m⟩) = (⟨0, NeZero.pos m⟩, true) then
            columns (labelOf N_lap) (form ∘ patch) v ⟨0, NeZero.pos m⟩ x
              ((Q (σ v) x + (z (σ v)).val) - (Q v x + (z v).val)) else 0) =
          (∑ v : Vert m N_lap,
            if ivOf N_lap (v, ⟨0, NeZero.pos m⟩) = (⟨0, Nat.succ_pos m⟩, true) then
              columns (labelOf N_lap) (form ∘ patch) v ⟨0, NeZero.pos m⟩ x
                ((Q (σ v) x + (z (σ v)).val) - (Q v x + (z v).val)) else 0) +
          (∑ v ∈ ivSet0 N_lap (⟨m, Nat.lt_succ_self m⟩, true),
            columns (labelOf N_lap) (form ∘ patch) v ⟨0, NeZero.pos m⟩ x
              ((Q (σ v) x + (z (σ v)).val) - (Q v x + (z v).val))) := by
        rw [show ∑ v ∈ ivSet0 N_lap (⟨m, Nat.lt_succ_self m⟩, true), _ =
            ∑ v : Vert m N_lap, if ivOf N_lap (v, ⟨0, NeZero.pos m⟩) = (⟨m, Nat.lt_succ_self m⟩, true) then
              columns (labelOf N_lap) (form ∘ patch) v ⟨0, NeZero.pos m⟩ x
                ((Q (σ v) x + (z (σ v)).val) - (Q v x + (z v).val)) else 0 from Finset.sum_filter _ _]
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro v _
        unfold labelOf inSwitchInterval ivOf
        simp only [↓reduceDIte, Nat.mul_zero, zero_add, one_mul, true_and]
        have hlt1 : 9 * (gridOf m).M < (17 * m + 1) * (gridOf m).M :=
          Nat.mul_lt_mul_of_pos_right (by omega : 9 < 17 * m + 1) hMp
        have hlt2 : (17 * m + 1) * (gridOf m).M < (17 * m + 9) * (gridOf m).M :=
          Nat.mul_lt_mul_of_pos_right (by omega) hMp
        have hm_ne : m ≠ 0 := NeZero.ne m
        by_cases h1 : (gridOf m).M ≤ v.1.val ∧ v.1.val < 9 * (gridOf m).M
        · simp [h1]
        · by_cases h2 : 9 * (gridOf m).M ≤ v.1.val ∧ v.1.val < (17 * m + 1) * (gridOf m).M
          · have hnot3 : ¬ ((17 * m + 1) * (gridOf m).M ≤ v.1.val ∧ v.1.val < (17 * m + 9) * (gridOf m).M) := by omega
            simp [h1, h2, hnot3, hm_ne]
          · by_cases h3 : (17 * m + 1) * (gridOf m).M ≤ v.1.val ∧ v.1.val < (17 * m + 9) * (gridOf m).M
            · simp [h1, h2, h3]
            · simp [h1, h2, h3, hm_ne]
      have h0t := hglob ⟨0, NeZero.pos m⟩ true
      rw [hsplit_true, hmt_val, add_zero] at h0t
      exact h0t
  · by_cases hjm : j.val = m
    · have hjeq : j = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext hjm; subst hjeq
      rw [hcm]
      cases b
      · have hd := localAction_deriv (Q0 := fun v => Q v 0) σ (ivSet0 N_lap (⟨m, Nat.lt_succ_self m⟩, false)) vAm vBm
          hsets.2.1.1 hsets.2.1.2.1 hsets.2.1.2.2.1
          (fun v => (hpx v).2) (fun v => (hWx v).1.differentiableAt (by simp))
          (htan_ev.mono fun y hy v => hy.1 v (z v)) (fun v => htan0.2 v _)
          (by rw [hp_single x (fun w => (hpx w).1) (σ.symm vAm) ⟨0, NeZero.pos m⟩ false,
                  hlab_sw_prev_A ⟨m, Nat.lt_succ_self m⟩]; simp)
          (by rw [hp_single x (fun w => (hpx w).1) vBm ⟨0, NeZero.pos m⟩ false,
                  hlab_sw_B ⟨m, Nat.lt_succ_self m⟩]; simp)
        rw [hmf] at hd
        rw [← Finset.sum_filter, show Finset.univ.filter (fun v => ivOf N_lap (v, ⟨0, NeZero.pos m⟩) = (⟨m, Nat.lt_succ_self m⟩, false)) =
            ivSet0 N_lap (⟨m, Nat.lt_succ_self m⟩, false) from rfl]
        rw [hd]
        apply Finset.sum_congr rfl; intro v hv
        have hv' : ivOf N_lap (v, ⟨0, NeZero.pos m⟩) = (⟨m, Nat.lt_succ_self m⟩, false) := (Finset.mem_filter.mp hv).2
        rw [hp_single x (fun w => (hpx w).1) v ⟨0, NeZero.pos m⟩ false, hiv0_label v _ _ hv', ite_eq_left rfl]
      · have hd := localAction_deriv (Q0 := fun v => Q v 0) σ (ivSet0 N_lap (⟨m, Nat.lt_succ_self m⟩, true)) vBm vA0
          hsets.2.2.1 hsets.2.2.2.1 hsets.2.2.2.2.1
          (fun v => (hpx v).2) (fun v => (hWx v).1.differentiableAt (by simp))
          (htan_ev.mono fun y hy v => hy.1 v (z v)) (fun v => htan0.2 v _)
          (by rw [hp_single x (fun w => (hpx w).1) (σ.symm vBm) ⟨0, NeZero.pos m⟩ true,
                  hlab_sw_prev_B ⟨m, Nat.lt_succ_self m⟩ hcm]; simp)
          (by rw [hp_single x (fun w => (hpx w).1) vA0 ⟨0, NeZero.pos m⟩ true,
                  hlab_sw_A ⟨0, Nat.succ_pos m⟩ hc0]; simp)
        rw [hmt] at hd
        rw [← Finset.sum_filter, show Finset.univ.filter (fun v => ivOf N_lap (v, ⟨0, NeZero.pos m⟩) = (⟨m, Nat.lt_succ_self m⟩, true)) =
            ivSet0 N_lap (⟨m, Nat.lt_succ_self m⟩, true) from rfl]
        rw [hd]
        apply Finset.sum_congr rfl; intro v hv
        have hv' : ivOf N_lap (v, ⟨0, NeZero.pos m⟩) = (⟨m, Nat.lt_succ_self m⟩, true) := (Finset.mem_filter.mp hv).2
        rw [hp_single x (fun w => (hpx w).1) v ⟨0, NeZero.pos m⟩ true, hiv0_label v _ _ hv', ite_eq_left rfl]
    · have hjlt : j.val < m := by have := j.isLt; omega
      have hcj : (coordOf j).val = j.val := by unfold coordOf; simp [hjlt]
      trans (∑ v : Vert m N_lap, if labelOf N_lap (v, coordOf j) = (coordOf j, b) then
          columns (labelOf N_lap) (form ∘ patch) v (coordOf j) x
            ((Q (σ v) x + (z (σ v)).val) - (Q v x + (z v).val)) else 0)
      · apply Finset.sum_congr rfl; intro v _
        have hiff : ivOf N_lap (v, coordOf j) = (j, b) ↔ labelOf N_lap (v, coordOf j) = (coordOf j, b) := by
          unfold ivOf labelOf
          rw [dite_eq_right (by rw [hcj]; exact hj0)]
          have hjeq : (⟨(coordOf j).val, Nat.lt_succ_of_lt (coordOf j).isLt⟩ : Fin (m + 1)) = j := Fin.ext hcj
          rw [hjeq]
          simp only [Prod.mk.injEq, true_and]
        by_cases h : ivOf N_lap (v, coordOf j) = (j, b)
        · rw [ite_eq_left h, ite_eq_left (hiff.mp h)]
        · rw [ite_eq_right h, ite_eq_right (fun h' => h (hiff.mpr h'))]
      · exact hglob (coordOf j) b

end IntervalDepDual

end MinkowskiBilliard.V4.Dual
