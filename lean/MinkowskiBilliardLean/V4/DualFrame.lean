module

public import MinkowskiBilliardLean.V4.DualLayout

/-! Exact closed-form orthonormal frame assignment `frameOf : Vert m N_lap → Fin m → E m`
    and proof of global reflection-frame transport & identity holonomy for all dimensions `d = m + 1 ≥ 2`. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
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

open Real Circular

section FrameHolonomy

variable {m : ℕ} [NeZero m]

/-! ### 1. Exact Step Lemmas for `activeSlot` and `planarSign` -/

theorem activeSlot_mainNext (p : Fin (gridOf m).P) :
    match mainRole p with
    | .qbend i _ false => activeSlot p = ⟨0, NeZero.pos m⟩ ∧ activeSlot ((gridOf m).mainNext p) = i
    | .qbend i _ true => activeSlot p = i ∧ activeSlot ((gridOf m).mainNext p) = ⟨0, NeZero.pos m⟩
    | _ => activeSlot ((gridOf m).mainNext p) = activeSlot p := by
  have hM := (gridOf m).M_ge
  have hMp := (gridOf m).M_pos
  have hP := (gridOf m).P_ge
  have hBM := (gridOf m).BM_lt_P
  have h17m : 17 * m * (gridOf m).M < (gridOf m).P := by
    have hB : (gridOf m).B = 17 * (m + 1) + 2 := rfl
    have : 17 * m * (gridOf m).M < (gridOf m).B * (gridOf m).M :=
      Nat.mul_lt_mul_of_pos_right (by omega) hMp
    omega
  have hrem_div (n : ℕ) : (n / (17 * (gridOf m).M)) * (17 * (gridOf m).M) + n % (17 * (gridOf m).M) = n := by
    rw [mul_comm]; exact Nat.div_add_mod n (17 * (gridOf m).M)
  by_cases h1 : ∃ (i : Fin m) (hi : 0 < i.val), p = (gridOf m).gapLeft (bendGapIn i)
  · obtain ⟨i, hi, rfl⟩ := h1
    have hr : mainRole ((gridOf m).gapLeft (bendGapIn i)) = .qbend i hi false :=
      (mainRole_qbend_iff _ i hi false).mpr rfl
    rw [hr]
    have hval : ((gridOf m).gapLeft (bendGapIn i)).val = (gridOf m).M / 2 + i.val * (17 * (gridOf m).M) := by
      change (17 * i.val) * (gridOf m).M + (gridOf m).M / 2 = _; ring
    have hltP : ((gridOf m).gapLeft (bendGapIn i)).val + 1 < (gridOf m).P := by
      have : i.val * (17 * (gridOf m).M) + (gridOf m).M ≤ 17 * m * (gridOf m).M := by
        have h1 : (i.val + 1) * (17 * (gridOf m).M) ≤ m * (17 * (gridOf m).M) :=
          Nat.mul_le_mul_right _ i.isLt
        have h2 : m * (17 * (gridOf m).M) = 17 * m * (gridOf m).M := by ring
        have h3 : (i.val + 1) * (17 * (gridOf m).M) = i.val * (17 * (gridOf m).M) + 17 * (gridOf m).M := by ring
        omega
      omega
    have hnxt_val : ((gridOf m).mainNext ((gridOf m).gapLeft (bendGapIn i))).val =
        ((gridOf m).M / 2 + 1) + i.val * (17 * (gridOf m).M) := by
      rw [(gridOf m).mainNext_val_lt hltP, hval]; omega
    have hdiv1 : ((gridOf m).gapLeft (bendGapIn i)).val / (17 * (gridOf m).M) = i.val := by
      rw [hval, Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt (by omega), zero_add]
    have hmod1 : ((gridOf m).gapLeft (bendGapIn i)).val % (17 * (gridOf m).M) = (gridOf m).M / 2 := by
      rw [hval, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
    have hdiv2 : ((gridOf m).mainNext ((gridOf m).gapLeft (bendGapIn i))).val / (17 * (gridOf m).M) = i.val := by
      rw [hnxt_val, Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt (by omega), zero_add]
    have hmod2 : ((gridOf m).mainNext ((gridOf m).gapLeft (bendGapIn i))).val % (17 * (gridOf m).M) =
        (gridOf m).M / 2 + 1 := by
      rw [hnxt_val, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
    constructor
    · unfold activeSlot; rw [hdiv1, hmod1]; unfold activeSlotAux; rw [dite_eq_right (by omega)]
    · unfold activeSlot; rw [hdiv2, hmod2]; unfold activeSlotAux
      rw [dite_eq_left ⟨i.isLt, hi, le_rfl, by omega⟩]
  by_cases h2 : ∃ (i : Fin m) (hi : 0 < i.val), p = (gridOf m).gapLeft (bendGapOut i)
  · obtain ⟨i, hi, rfl⟩ := h2
    have hr : mainRole ((gridOf m).gapLeft (bendGapOut i)) = .qbend i hi true :=
      (mainRole_qbend_iff _ i hi true).mpr rfl
    rw [hr]
    have hval : ((gridOf m).gapLeft (bendGapOut i)).val =
        (16 * (gridOf m).M + (gridOf m).M / 2) + i.val * (17 * (gridOf m).M) := by
      change (17 * i.val + 16) * (gridOf m).M + (gridOf m).M / 2 = _; ring
    have hltP : ((gridOf m).gapLeft (bendGapOut i)).val + 1 < (gridOf m).P := by
      have : (i.val + 1) * (17 * (gridOf m).M) ≤ 17 * m * (gridOf m).M := by
        calc (i.val + 1) * (17 * (gridOf m).M) ≤ m * (17 * (gridOf m).M) := Nat.mul_le_mul_right _ i.isLt
          _ = 17 * m * (gridOf m).M := by ring
      have h3 : (i.val + 1) * (17 * (gridOf m).M) = i.val * (17 * (gridOf m).M) + 17 * (gridOf m).M := by ring
      omega
    have hnxt_val : ((gridOf m).mainNext ((gridOf m).gapLeft (bendGapOut i))).val =
        (16 * (gridOf m).M + (gridOf m).M / 2 + 1) + i.val * (17 * (gridOf m).M) := by
      rw [(gridOf m).mainNext_val_lt hltP, hval]; omega
    have hdiv1 : ((gridOf m).gapLeft (bendGapOut i)).val / (17 * (gridOf m).M) = i.val := by
      rw [hval, Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt (by omega), zero_add]
    have hmod1 : ((gridOf m).gapLeft (bendGapOut i)).val % (17 * (gridOf m).M) =
        16 * (gridOf m).M + (gridOf m).M / 2 := by
      rw [hval, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
    have hdiv2 : ((gridOf m).mainNext ((gridOf m).gapLeft (bendGapOut i))).val / (17 * (gridOf m).M) = i.val := by
      rw [hnxt_val, Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt (by omega), zero_add]
    have hmod2 : ((gridOf m).mainNext ((gridOf m).gapLeft (bendGapOut i))).val % (17 * (gridOf m).M) =
        16 * (gridOf m).M + (gridOf m).M / 2 + 1 := by
      rw [hnxt_val, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
    constructor
    · unfold activeSlot; rw [hdiv1, hmod1]; unfold activeSlotAux
      rw [dite_eq_left ⟨i.isLt, hi, by omega, le_rfl⟩]
    · unfold activeSlot; rw [hdiv2, hmod2]; unfold activeSlotAux; rw [dite_eq_right (by omega)]
  have hnotq : ∀ i hi isOut, mainRole p ≠ .qbend i hi isOut := by
    intro i hi isOut hr
    have hp := (mainRole_qbend_iff p i hi isOut).mp hr
    cases isOut
    · exact h1 ⟨i, hi, hp⟩
    · exact h2 ⟨i, hi, hp⟩
  have hgoal : activeSlot ((gridOf m).mainNext p) = activeSlot p := by
    by_cases hlast : p.val + 1 < (gridOf m).P
    · have hnxt : ((gridOf m).mainNext p).val = p.val + 1 := (gridOf m).mainNext_val_lt hlast
      set j := p.val / (17 * (gridOf m).M)
      set rem := p.val % (17 * (gridOf m).M)
      have hdecomp : p.val = j * (17 * (gridOf m).M) + rem := (hrem_div p.val).symm
      have hrem_lt : rem < 17 * (gridOf m).M := Nat.mod_lt p.val (by positivity)
      by_cases hwrap : rem + 1 < 17 * (gridOf m).M
      · have hdiv2 : ((gridOf m).mainNext p).val / (17 * (gridOf m).M) = j := by
          rw [hnxt, hdecomp, show j * (17 * (gridOf m).M) + rem + 1 = (rem + 1) + j * (17 * (gridOf m).M) by omega,
              Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hwrap, zero_add]
        have hmod2 : ((gridOf m).mainNext p).val % (17 * (gridOf m).M) = rem + 1 := by
          rw [hnxt, hdecomp, show j * (17 * (gridOf m).M) + rem + 1 = (rem + 1) + j * (17 * (gridOf m).M) by omega,
              Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hwrap]
        have hne_in : ¬ (j < m ∧ 0 < j ∧ rem = (gridOf m).M / 2) := by
          rintro ⟨hjm, hj0, hreq⟩
          apply h1
          refine ⟨⟨j, hjm⟩, hj0, Fin.ext ?_⟩
          change p.val = (17 * j) * (gridOf m).M + (gridOf m).M / 2
          rw [hdecomp, hreq]; ring
        have hne_out : ¬ (j < m ∧ 0 < j ∧ rem = 16 * (gridOf m).M + (gridOf m).M / 2) := by
          rintro ⟨hjm, hj0, hreq⟩
          apply h2
          refine ⟨⟨j, hjm⟩, hj0, Fin.ext ?_⟩
          change p.val = (17 * j + 16) * (gridOf m).M + (gridOf m).M / 2
          rw [hdecomp, hreq]; ring
        unfold activeSlot
        rw [hdiv2, hmod2]
        change activeSlotAux j (rem + 1) = activeSlotAux j rem
        unfold activeSlotAux
        by_cases hcond : j < m ∧ 0 < j ∧ (gridOf m).M / 2 + 1 ≤ rem ∧ rem ≤ 16 * (gridOf m).M + (gridOf m).M / 2
        · have hlt_out : rem < 16 * (gridOf m).M + (gridOf m).M / 2 := by
            rcases lt_or_eq_of_le hcond.2.2.2 with hlt | heq
            · exact hlt
            · exact (hne_out ⟨hcond.1, hcond.2.1, heq⟩).elim
          rw [dite_eq_left ⟨hcond.1, hcond.2.1, by omega, by omega⟩, dite_eq_left hcond]
        · have hcond2 : ¬ (j < m ∧ 0 < j ∧ (gridOf m).M / 2 + 1 ≤ rem + 1 ∧
              rem + 1 ≤ 16 * (gridOf m).M + (gridOf m).M / 2) := by
            rintro ⟨hjm, hj0, hlo, hhi⟩
            by_cases hrem_eq : rem = (gridOf m).M / 2
            · exact hne_in ⟨hjm, hj0, hrem_eq⟩
            · exact hcond ⟨hjm, hj0, by omega, by omega⟩
          rw [dite_eq_right hcond2, dite_eq_right hcond]
      · have hrem_eq : rem = 17 * (gridOf m).M - 1 := by omega
        have hnxt2 : ((gridOf m).mainNext p).val = (j + 1) * (17 * (gridOf m).M) := by
          rw [hnxt, hdecomp, hrem_eq]; ring_nf; omega
        have hdiv2 : ((gridOf m).mainNext p).val / (17 * (gridOf m).M) = j + 1 := by
          rw [hnxt2, Nat.mul_div_cancel _ (by positivity)]
        have hmod2 : ((gridOf m).mainNext p).val % (17 * (gridOf m).M) = 0 := by
          rw [hnxt2, Nat.mul_mod_left]
        unfold activeSlot
        rw [hdiv2, hmod2]
        change activeSlotAux (j + 1) 0 = activeSlotAux j rem
        unfold activeSlotAux
        rw [dite_eq_right (by omega), dite_eq_right (by omega)]
    · have hlast' : p.val = (gridOf m).P - 1 := by omega
      have hnxt0 : ((gridOf m).mainNext p).val = 0 := by
        change (p.val + 1) % (gridOf m).P = 0
        have h1 : 1 ≤ (gridOf m).P := by omega
        rw [hlast', Nat.sub_add_cancel h1, Nat.mod_self]
      have hj_ge : m ≤ p.val / (17 * (gridOf m).M) := by
        by_contra hlt; push Not at hlt
        have h1 : p.val < (p.val / (17 * (gridOf m).M) + 1) * (17 * (gridOf m).M) := by
          have := hrem_div p.val; have := Nat.mod_lt p.val (by positivity : 0 < 17 * (gridOf m).M)
          have : (p.val / (17 * (gridOf m).M) + 1) * (17 * (gridOf m).M) =
            p.val / (17 * (gridOf m).M) * (17 * (gridOf m).M) + 17 * (gridOf m).M := by ring
          omega
        have h2 : (p.val / (17 * (gridOf m).M) + 1) * (17 * (gridOf m).M) ≤ m * (17 * (gridOf m).M) :=
          Nat.mul_le_mul_right _ hlt
        have h3 : m * (17 * (gridOf m).M) = 17 * m * (gridOf m).M := by ring
        omega
      unfold activeSlot
      rw [hnxt0, Nat.zero_div, Nat.zero_mod]
      unfold activeSlotAux
      rw [dite_eq_right (by omega), dite_eq_right (by omega)]
  cases hr : mainRole p
  · exact hgoal
  · exact hgoal
  · exact hgoal
  · exact (hnotq _ _ _ hr).elim
  · exact hgoal

/-- Parity base `(-1)^n` helper so `ite` on `n % 2 = 0` never collides with outer `ite` rewrites. -/
private def parSign (n : ℕ) : ℝ := if n % 2 = 0 then 1 else -1

private theorem parSign_succ (n : ℕ) : parSign (n + 1) = -parSign n := by
  unfold parSign
  split_ifs <;> first | omega | norm_num

omit [NeZero m] in
private theorem planarSign_eq (p : Fin (gridOf m).P) :
    planarSign p =
      if (17 * (m + 1) + 1) * (gridOf m).M + (gridOf m).M / 2 + 1 ≤ p.val then parSign p.val
      else if p.val < 17 * (m + 1) * (gridOf m).M then
        if (gridOf m).M ≤ p.val % (17 * (gridOf m).M) ∧
           p.val % (17 * (gridOf m).M) ≤ 8 * (gridOf m).M + (gridOf m).M / 2
        then parSign p.val else -parSign p.val
      else -parSign p.val := rfl

theorem planarSign_mainNext (p : Fin (gridOf m).P) :
    match mainRole p with
    | .pflip _ => planarSign ((gridOf m).mainNext p) = planarSign p
    | .qbend _ _ _ => planarSign p = -1 ∧ planarSign ((gridOf m).mainNext p) = 1
    | _ =>
      match mainRole ((gridOf m).mainNext p) with
      | .sw _ false => planarSign ((gridOf m).mainNext p) = planarSign p
      | _ => planarSign ((gridOf m).mainNext p) = -planarSign p := by
  have hM := (gridOf m).M_ge
  have hMp := (gridOf m).M_pos
  have hP := (gridOf m).P_ge
  have hMeven : (gridOf m).M % 2 = 0 := by change (1024 * ((gridOf m).B + 2)) % 2 = 0; omega
  have hM2even : ((gridOf m).M / 2) % 2 = 0 := by change (1024 * ((gridOf m).B + 2) / 2) % 2 = 0; omega
  have hPeven : ((gridOf m).P - 1) % 2 = 0 := by
    have hPdef : (gridOf m).P = 100 * (Nat.floor (gridOf m).H + (gridOf m).B * (gridOf m).M + 1) + 1 := rfl
    omega
  have hB : (gridOf m).B = 17 * (m + 1) + 2 := rfl
  have hBM := (gridOf m).BM_lt_P
  have hfin_lt : (17 * (m + 1) + 1) * (gridOf m).M + (gridOf m).M / 2 + 1 < (gridOf m).P := by
    have : (17 * (m + 1) + 1) * (gridOf m).M + (gridOf m).M = (gridOf m).B * (gridOf m).M := by rw [hB]; ring
    omega
  have h17_lt_fin : 17 * (m + 1) * (gridOf m).M + (gridOf m).M ≤ (17 * (m + 1) + 1) * (gridOf m).M := by ring_nf; omega
  by_cases hlast : p.val + 1 < (gridOf m).P
  · have hnxt : ((gridOf m).mainNext p).val = p.val + 1 := (gridOf m).mainNext_val_lt hlast
    have hrem_div : (p.val / (17 * (gridOf m).M)) * (17 * (gridOf m).M) + p.val % (17 * (gridOf m).M) = p.val := by
      rw [mul_comm]; exact Nat.div_add_mod p.val (17 * (gridOf m).M)
    -- Case 1: p = flipGapFinal
    by_cases hff : p.val = (17 * (m + 1) + 1) * (gridOf m).M + (gridOf m).M / 2
    · have hp_eq : p = (gridOf m).gapLeft flipGapFinal := Fin.ext hff
      have hr : mainRole p = .pflip flipGapFinal := (mainRole_pflip_iff p flipGapFinal).mpr ⟨hp_eq, Or.inl rfl⟩
      rw [hr, planarSign_eq, planarSign_eq, hnxt, hff]
      rw [ite_eq_left (le_rfl), ite_eq_right (by omega), ite_eq_right (by omega), parSign_succ]
    -- Case 2: p = flipGapMid i
    by_cases hfm : ∃ i : Fin (m + 1), p = (gridOf m).gapLeft (flipGapMid i)
    · obtain ⟨i, rfl⟩ := hfm
      have hr : mainRole ((gridOf m).gapLeft (flipGapMid i)) = .pflip (flipGapMid i) :=
        (mainRole_pflip_iff _ _).mpr ⟨rfl, Or.inr ⟨i, rfl⟩⟩
      rw [hr]
      have hval : ((gridOf m).gapLeft (flipGapMid i)).val =
          (8 * (gridOf m).M + (gridOf m).M / 2) + i.val * (17 * (gridOf m).M) := by
        change (17 * i.val + 8) * (gridOf m).M + (gridOf m).M / 2 = _; ring
      have hlt17 : ((gridOf m).gapLeft (flipGapMid i)).val + 1 < 17 * (m + 1) * (gridOf m).M := by
        have h1 : (i.val + 1) * (17 * (gridOf m).M) ≤ 17 * (m + 1) * (gridOf m).M := by
          calc (i.val + 1) * (17 * (gridOf m).M) ≤ (m + 1) * (17 * (gridOf m).M) := Nat.mul_le_mul_right _ (by have := i.isLt; omega)
            _ = 17 * (m + 1) * (gridOf m).M := by ring
        have h2 : (i.val + 1) * (17 * (gridOf m).M) = i.val * (17 * (gridOf m).M) + 17 * (gridOf m).M := by ring
        omega
      have hmod1 : ((gridOf m).gapLeft (flipGapMid i)).val % (17 * (gridOf m).M) =
          8 * (gridOf m).M + (gridOf m).M / 2 := by
        rw [hval, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
      have hmod2 : ((gridOf m).mainNext ((gridOf m).gapLeft (flipGapMid i))).val % (17 * (gridOf m).M) =
          8 * (gridOf m).M + (gridOf m).M / 2 + 1 := by
        rw [hnxt, hval, show 8 * (gridOf m).M + (gridOf m).M / 2 + i.val * (17 * (gridOf m).M) + 1 =
            (8 * (gridOf m).M + (gridOf m).M / 2 + 1) + i.val * (17 * (gridOf m).M) by omega,
            Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
      rw [planarSign_eq, planarSign_eq, hmod2, hmod1, hnxt]
      rw [ite_eq_right (by omega), ite_eq_left hlt17, ite_eq_right (by omega),
          ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_left ⟨by omega, le_rfl⟩,
          parSign_succ, neg_neg]
    -- Case 3: p = qbend
    by_cases hqb : ∃ (i : Fin m) (hi : 0 < i.val) (isOut : Bool),
        p = (gridOf m).gapLeft (if isOut then bendGapOut i else bendGapIn i)
    · obtain ⟨i, hi, isOut, rfl⟩ := hqb
      have hr : mainRole ((gridOf m).gapLeft (if isOut then bendGapOut i else bendGapIn i)) =
          .qbend i hi isOut := (mainRole_qbend_iff _ i hi isOut).mpr rfl
      rw [hr]
      have h17i : (i.val + 1) * (17 * (gridOf m).M) ≤ 17 * (m + 1) * (gridOf m).M := by
        calc (i.val + 1) * (17 * (gridOf m).M) ≤ (m + 1) * (17 * (gridOf m).M) := Nat.mul_le_mul_right _ (by have := i.isLt; omega)
          _ = 17 * (m + 1) * (gridOf m).M := by ring
      have h17i' : (i.val + 1) * (17 * (gridOf m).M) = i.val * (17 * (gridOf m).M) + 17 * (gridOf m).M := by ring
      cases isOut
      · simp only [Bool.false_eq_true, ↓reduceIte] at hnxt ⊢
        have hval : ((gridOf m).gapLeft (bendGapIn i)).val =
            (gridOf m).M / 2 + i.val * (17 * (gridOf m).M) := by
          change (17 * i.val) * (gridOf m).M + (gridOf m).M / 2 = _; ring
        have hmod1 : ((gridOf m).gapLeft (bendGapIn i)).val % (17 * (gridOf m).M) = (gridOf m).M / 2 := by
          rw [hval, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
        have hmod2 : ((gridOf m).mainNext ((gridOf m).gapLeft (bendGapIn i))).val % (17 * (gridOf m).M) =
            (gridOf m).M / 2 + 1 := by
          rw [hnxt, hval, show (gridOf m).M / 2 + i.val * (17 * (gridOf m).M) + 1 =
              ((gridOf m).M / 2 + 1) + i.val * (17 * (gridOf m).M) by omega,
              Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
        have heven : ((gridOf m).gapLeft (bendGapIn i)).val % 2 = 0 := by
          rw [hval, Nat.add_mod, hM2even, Nat.mul_mod, Nat.mul_mod 17, hMeven]; simp
        have hpar : parSign ((gridOf m).gapLeft (bendGapIn i)).val = 1 := by
          unfold parSign; rw [ite_eq_left heven]
        rw [planarSign_eq, planarSign_eq, hmod1, hmod2, hnxt]
        rw [ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_right (by omega),
            ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_right (by omega),
            parSign_succ, hpar]
        exact ⟨rfl, by norm_num⟩
      · simp only [↓reduceIte] at hnxt ⊢
        have hval : ((gridOf m).gapLeft (bendGapOut i)).val =
            (16 * (gridOf m).M + (gridOf m).M / 2) + i.val * (17 * (gridOf m).M) := by
          change (17 * i.val + 16) * (gridOf m).M + (gridOf m).M / 2 = _; ring
        have hmod1 : ((gridOf m).gapLeft (bendGapOut i)).val % (17 * (gridOf m).M) =
            16 * (gridOf m).M + (gridOf m).M / 2 := by
          rw [hval, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
        have hmod2 : ((gridOf m).mainNext ((gridOf m).gapLeft (bendGapOut i))).val % (17 * (gridOf m).M) =
            16 * (gridOf m).M + (gridOf m).M / 2 + 1 := by
          rw [hnxt, hval, show 16 * (gridOf m).M + (gridOf m).M / 2 + i.val * (17 * (gridOf m).M) + 1 =
              (16 * (gridOf m).M + (gridOf m).M / 2 + 1) + i.val * (17 * (gridOf m).M) by omega,
              Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
        have heven : ((gridOf m).gapLeft (bendGapOut i)).val % 2 = 0 := by
          rw [hval, Nat.add_mod, Nat.add_mod (16 * _), Nat.mul_mod 16, hMeven, hM2even,
              Nat.mul_mod i.val, Nat.mul_mod 17, hMeven]; simp
        have hpar : parSign ((gridOf m).gapLeft (bendGapOut i)).val = 1 := by
          unfold parSign; rw [ite_eq_left heven]
        rw [planarSign_eq, planarSign_eq, hmod1, hmod2, hnxt]
        rw [ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_right (by omega),
            ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_right (by omega),
            parSign_succ, hpar]
        exact ⟨rfl, by norm_num⟩
    -- Case 4: mainNext p = sw i false
    have hnot_pflip : ∀ s, mainRole p ≠ .pflip s := by
      intro s hr
      obtain ⟨rfl, rfl | ⟨i, rfl⟩⟩ := (mainRole_pflip_iff p s).mp hr
      · exact hff rfl
      · exact hfm ⟨i, rfl⟩
    have hnot_qbend : ∀ i hi isOut, mainRole p ≠ .qbend i hi isOut := by
      intro i hi isOut hr
      exact hqb ⟨i, hi, isOut, (mainRole_qbend_iff p i hi isOut).mp hr⟩
    by_cases hswA : ∃ i : Fin (m + 1), (gridOf m).mainNext p = (gridOf m).siteIdx (swSite i false)
    · obtain ⟨i, hpi⟩ := hswA
      have hrn : mainRole ((gridOf m).mainNext p) = .sw i false := (mainRole_eq_sw_iff _ i false).mpr hpi
      have hp_eq : p = (gridOf m).mainPrev ((gridOf m).siteIdx (swSite i false)) := by
        rw [← hpi]; apply Fin.ext
        change p.val = ((p.val + 1) % (gridOf m).P + (gridOf m).P - 1) % (gridOf m).P
        rw [Nat.mod_eq_of_lt hlast, show p.val + 1 + (gridOf m).P - 1 = p.val + (gridOf m).P by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt p.isLt]
      have hss := switch_false_slot_sign i
      have hEq : planarSign ((gridOf m).mainNext p) = planarSign p := by
        rw [hpi, hp_eq, hss.2.2.1, hss.2.2.2]
      cases hr : mainRole p with
      | pflip s => exact (hnot_pflip s hr).elim
      | qbend i hi isOut => exact (hnot_qbend i hi isOut hr).elim
      | mark _ _ _ => rw [hrn]; exact hEq
      | sw _ _ => rw [hrn]; exact hEq
      | plain => rw [hrn]; exact hEq
    · have hnot_swA : ∀ i, mainRole ((gridOf m).mainNext p) ≠ .sw i false := by
        intro i hr; exact hswA ⟨i, (mainRole_eq_sw_iff _ i false).mp hr⟩
      have hflip : planarSign ((gridOf m).mainNext p) = -planarSign p := by
        rw [planarSign_eq, planarSign_eq, hnxt]
        by_cases hge : (17 * (m + 1) + 1) * (gridOf m).M + (gridOf m).M / 2 + 1 ≤ p.val
        · rw [ite_eq_left (by omega), ite_eq_left hge, parSign_succ]
        · have hge2 : ¬ ((17 * (m + 1) + 1) * (gridOf m).M + (gridOf m).M / 2 + 1 ≤ p.val + 1) := by omega
          rw [ite_eq_right hge2, ite_eq_right hge]
          by_cases hlt17 : p.val < 17 * (m + 1) * (gridOf m).M
          · by_cases hlt17' : p.val + 1 < 17 * (m + 1) * (gridOf m).M
            · rw [ite_eq_left hlt17', ite_eq_left hlt17]
              set j := p.val / (17 * (gridOf m).M)
              set rem := p.val % (17 * (gridOf m).M)
              have hj_lt : j < m + 1 := by
                have h1 : j * (17 * (gridOf m).M) ≤ p.val := by omega
                have hmulm : (m + 1) * (17 * (gridOf m).M) = 17 * (m + 1) * (gridOf m).M := by ring
                have h2 : j * (17 * (gridOf m).M) < (m + 1) * (17 * (gridOf m).M) := by omega
                exact Nat.lt_of_mul_lt_mul_right h2
              have hrem_lt : rem < 17 * (gridOf m).M := Nat.mod_lt p.val (by positivity)
              by_cases hwrap : rem + 1 < 17 * (gridOf m).M
              · have hmod2 : (p.val + 1) % (17 * (gridOf m).M) = rem + 1 := by
                  rw [← hrem_div, show j * (17 * (gridOf m).M) + rem + 1 =
                    (rem + 1) + j * (17 * (gridOf m).M) by omega,
                    Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hwrap]
                rw [hmod2]
                have hne_M1 : rem ≠ (gridOf m).M - 1 := by
                  intro hre
                  apply hswA
                  refine ⟨⟨j, hj_lt⟩, Fin.ext ?_⟩
                  rw [hnxt]; change p.val + 1 = (17 * j + 1) * (gridOf m).M
                  have hmulj : j * (17 * (gridOf m).M) + (gridOf m).M = (17 * j + 1) * (gridOf m).M := by ring
                  omega
                have hne_mid : rem ≠ 8 * (gridOf m).M + (gridOf m).M / 2 := by
                  intro hre
                  apply hfm
                  refine ⟨⟨j, hj_lt⟩, Fin.ext ?_⟩
                  change p.val = (17 * j + 8) * (gridOf m).M + (gridOf m).M / 2
                  rw [← hrem_div, hre]; ring
                by_cases hin : (gridOf m).M ≤ rem ∧ rem ≤ 8 * (gridOf m).M + (gridOf m).M / 2
                · rw [ite_eq_left ⟨by omega, by omega⟩, ite_eq_left hin, parSign_succ]
                · rw [ite_eq_right (by omega), ite_eq_right hin, parSign_succ]
              · have hrem_eq : rem = 17 * (gridOf m).M - 1 := by omega
                have hmod2 : (p.val + 1) % (17 * (gridOf m).M) = 0 := by
                  have h1 : p.val + 1 = (j + 1) * (17 * (gridOf m).M) := by
                    have : (j + 1) * (17 * (gridOf m).M) = j * (17 * (gridOf m).M) + 17 * (gridOf m).M := by ring
                    omega
                  rw [h1, Nat.mul_mod_left]
                rw [hmod2, ite_eq_right (by omega), ite_eq_right (by omega), parSign_succ]
            · have hp_eq : p.val + 1 = 17 * (m + 1) * (gridOf m).M := by omega
              have hmod1 : p.val % (17 * (gridOf m).M) = 17 * (gridOf m).M - 1 := by
                have h1 : p.val = (17 * (gridOf m).M - 1) + m * (17 * (gridOf m).M) := by
                  
                  have hmul : m * (17 * (gridOf m).M) + 17 * (gridOf m).M = 17 * (m + 1) * (gridOf m).M := by ring
                  omega
                have hlt17M : 17 * (gridOf m).M - 1 < 17 * (gridOf m).M := by omega
                rw [h1, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt17M]
              rw [ite_eq_right hlt17', ite_eq_left hlt17, hmod1, ite_eq_right (by omega), parSign_succ]
          · rw [ite_eq_right (by omega), ite_eq_right hlt17, parSign_succ]
      cases hr : mainRole p with
      | pflip s => exact (hnot_pflip s hr).elim
      | qbend i hi isOut => exact (hnot_qbend i hi isOut hr).elim
      | mark _ _ _ =>
        cases hrn : mainRole ((gridOf m).mainNext p) with
        | sw i b => cases b; exact (hnot_swA i hrn).elim; exact hflip
        | _ => exact hflip
      | sw _ _ =>
        cases hrn : mainRole ((gridOf m).mainNext p) with
        | sw i b => cases b; exact (hnot_swA i hrn).elim; exact hflip
        | _ => exact hflip
      | plain =>
        cases hrn : mainRole ((gridOf m).mainNext p) with
        | sw i b => cases b; exact (hnot_swA i hrn).elim; exact hflip
        | _ => exact hflip
  · have hlast' : p.val = (gridOf m).P - 1 := by omega
    have hnxt0 : ((gridOf m).mainNext p).val = 0 := by
      change (p.val + 1) % (gridOf m).P = 0
      have h1 : 1 ≤ (gridOf m).P := by omega
      rw [hlast', Nat.sub_add_cancel h1, Nat.mod_self]
    have hrp : mainRole p = .plain := by
      unfold mainRole mainRoleAux
      have hgeB : (gridOf m).B ≤ p.val / (gridOf m).M := by
        by_contra hlt; push Not at hlt
        have h1 : p.val < (gridOf m).B * (gridOf m).M := by
          have := Nat.div_add_mod p.val (gridOf m).M; have := Nat.mod_lt p.val hMp
          have h2 : (p.val / (gridOf m).M + 1) * (gridOf m).M ≤ (gridOf m).B * (gridOf m).M :=
            Nat.mul_le_mul_right _ hlt
          have h3 : (p.val / (gridOf m).M + 1) * (gridOf m).M =
            (gridOf m).M * (p.val / (gridOf m).M) + (gridOf m).M := by ring
          omega
        have := (gridOf m).P_sub_two_ge_BM; omega
      rw [dite_eq_right (by omega)]
    have hrn : mainRole ((gridOf m).mainNext p) = .plain := by
      unfold mainRole; rw [hnxt0, Nat.zero_div, Nat.zero_mod]; unfold mainRoleAux
      rw [dite_eq_left (by omega : 0 < (gridOf m).B), ite_eq_left rfl,
          dite_eq_left (by have := NeZero.pos m; omega)]
      dsimp only
      rw [ite_eq_right (by omega), ite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega)]
    rw [hrp, hrn, planarSign_eq, planarSign_eq, hnxt0, hlast', Nat.zero_mod]
    rw [ite_eq_right (by omega), ite_eq_left (by have := NeZero.pos m; exact Nat.mul_pos (by omega) hMp),
        ite_eq_right (by omega), ite_eq_left (by omega)]
    unfold parSign
    rw [ite_eq_left rfl, ite_eq_left hPeven]

/-! ### 2. Closed-Form Orthonormal Frame `frameOf` & Universal Transport Theorem -/

/-- Base planar frame on a planar edge `dir` (unit planar vector) with active slot `j` and sign `sgn`:
    - slot `j` gets `sgn • (-rot90 dir)`
    - if `j ≠ 0`, slot `0` gets `-perpAxis j`
    - all other slots `k` get `+perpAxis k`. -/
def baseFrame (p : Fin (gridOf m).P) (dir : E m) (sgn : ℝ) (k : Fin m) : E m :=
  let j := activeSlot p
  if k = j then sgn • (-rot90 dir)
  else if k.val = 0 then -perpAxis j
  else perpAxis k

private theorem perpAxis_orth_planar {v : E m} (hv : IsPlanar v) (k : Fin m) :
    inner ℝ v (perpAxis k) = 0 := by
  conv_lhs => rw [hv]
  rw [inner_add_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_comm (perpAxis k) (e0 (m := m)), real_inner_comm (perpAxis k) (e1 (m := m)),
      perp_e0, perp_e1]
  ring

theorem baseFrame_ortho (p : Fin (gridOf m).P) {dir : E m} (hp : IsPlanar dir)
    (h1 : inner ℝ dir dir = 1) {sgn : ℝ} (hs : sgn ^ 2 = 1) :
    OrthoFrame dir (baseFrame p dir sgn) := by
  set j := activeSlot p
  refine ⟨h1, fun k => ?_, fun a b => ?_⟩
  · unfold baseFrame; dsimp only
    split_ifs with hkj hk0
    · rw [inner_smul_right, inner_neg_right, inner_rot90_self dir]; ring
    · rw [inner_neg_right, perpAxis_orth_planar hp j, neg_zero]
    · exact perpAxis_orth_planar hp k
  · unfold baseFrame; dsimp only
    by_cases ha1 : a = j
    · by_cases hb1 : b = j
      · have hab : a = b := ha1.trans hb1.symm
        rw [ite_eq_left ha1, ite_eq_left hb1, ite_eq_left hab,
            real_inner_smul_left, inner_smul_right, inner_neg_left, inner_neg_right, neg_neg,
            rot90_norm_sq hp, h1]
        linear_combination hs
      · have hab : a ≠ b := fun h => hb1 (h.symm.trans ha1)
        rw [ite_eq_left ha1, ite_eq_right hb1, ite_eq_right hab]
        by_cases hb0 : b.val = 0
        · rw [ite_eq_left hb0, real_inner_smul_left, inner_neg_left, inner_neg_right, neg_neg,
              perpAxis_orth_planar (rot90_planar dir) j]; ring
        · rw [ite_eq_right hb0, real_inner_smul_left, inner_neg_left,
              perpAxis_orth_planar (rot90_planar dir) b]; ring
    · by_cases hb1 : b = j
      · have hab : a ≠ b := fun h => ha1 (h.trans hb1)
        rw [ite_eq_right ha1, ite_eq_left hb1, ite_eq_right hab]
        by_cases ha0 : a.val = 0
        · rw [ite_eq_left ha0, inner_smul_right, inner_neg_left, inner_neg_right, neg_neg,
              real_inner_comm (rot90 dir) (perpAxis j), perpAxis_orth_planar (rot90_planar dir) j]; ring
        · rw [ite_eq_right ha0, inner_smul_right, inner_neg_right,
              real_inner_comm (rot90 dir) (perpAxis a), perpAxis_orth_planar (rot90_planar dir) a]; ring
      · rw [ite_eq_right ha1, ite_eq_right hb1]
        by_cases ha0 : a.val = 0
        · by_cases hb0 : b.val = 0
          · have hjne : j.val ≠ 0 := fun h => ha1 (Fin.ext (by omega))
            have hab : a = b := Fin.ext (by omega)
            rw [ite_eq_left ha0, ite_eq_left hb0, ite_eq_left hab,
                inner_neg_left, inner_neg_right, neg_neg, perp_norm hjne]
          · have hab : a ≠ b := fun h => hb0 (by rw [← h, ha0])
            rw [ite_eq_left ha0, ite_eq_right hb0, ite_eq_right hab,
                inner_neg_left, perp_orth (Ne.symm hb1), neg_zero]
        · by_cases hb0 : b.val = 0
          · have hab : a ≠ b := fun h => ha0 (by rw [h, hb0])
            rw [ite_eq_right ha0, ite_eq_left hb0, ite_eq_right hab,
                inner_neg_right, perp_orth ha1, neg_zero]
          · rw [ite_eq_right ha0, ite_eq_right hb0]
            by_cases hab : a = b
            · subst hab; rw [ite_eq_left rfl, perp_norm ha0]
            · rw [ite_eq_right hab, perp_orth hab]

/-- Recursive `k`-step `QuarterBend` reflection chain `V3.refl (d (k-1)) (d k) ∘ ... ∘ V3.refl (d 0) (d 1)`. -/
def qBendStepRefl (d : Fin 7 → E m) : ℕ → E m → E m
  | 0, y => y
  | k + 1, y =>
    if h : k + 1 < 7 then V3.refl (d ⟨k, by omega⟩) (d ⟨k + 1, h⟩) (qBendStepRefl d k y)
    else y

theorem qBendStepRefl_six (α θ s : ℝ) (w y : E m) :
    qBendStepRefl (qDir α θ s w) 6 y = qBendRefl α θ s w y := by
  unfold qBendStepRefl qBendRefl
  rfl

/-- Closed-form orthonormal frame on ALL `v : Vert m N_lap` given reference momentum directions `momDir`. -/
def frameOf {N_lap : Fin (m + 1) × Bool × Fin 7 → ℕ}
    (momDir : Vert m N_lap → E m) (θ_bend : ℝ) (pg : PerturbedGrid (gridOf m))
    (v : Vert m N_lap) (k : Fin m) : E m :=
  match mainRole v.1 with
  | .qbend i _ isOut =>
    let sGap := if isOut then bendGapOut i else bendGapIn i
    let α := pg.mainDirAng ((gridOf m).gapLeft sGap) + π / 2
    let sSign : ℝ := if isOut then 1 else -1
    qBendStepRefl (qDir α θ_bend sSign (perpAxis i)) v.2.val
      (baseFrame v.1 (qDir α θ_bend sSign (perpAxis i) 0) (planarSign v.1) k)
  | _ =>
    baseFrame v.1 (momDir v) (if v.2.val % 2 = 0 then planarSign v.1 else -planarSign v.1) k

/-- Full transport specification for `momDir` needed for `frameOf_ortho` and `frameOf_transport`. -/
structure MomDirSpec {N_lap : Fin (m + 1) × Bool × Fin 7 → ℕ}
    (pg : PerturbedGrid (gridOf m)) (θ_bend : ℝ) (momDir : Vert m N_lap → E m) : Prop where
  hsin : sin θ_bend ≠ 0
  hunit : ∀ v, inner ℝ (momDir v) (momDir v) = 1
  hne : ∀ v, momDir v ≠ momDir (stepPerm N_lap v)
  hplanar : ∀ v, (∀ i hi isOut, mainRole v.1 ≠ .qbend i hi isOut) → IsPlanar (momDir v)
  hqbend : ∀ (v : Vert m N_lap) (i : Fin m) (hi : 0 < i.val) (isOut : Bool),
    mainRole v.1 = .qbend i hi isOut → ∀ (hv7 : v.2.val < 7),
    let sGap := if isOut then bendGapOut i else bendGapIn i
    let α := pg.mainDirAng ((gridOf m).gapLeft sGap) + π / 2
    let sSign : ℝ := if isOut then 1 else -1
    momDir v = qDir α θ_bend sSign (perpAxis i) ⟨v.2.val, hv7⟩

theorem frameOf_ortho {N_lap : Fin (m + 1) × Bool × Fin 7 → ℕ}
    {pg : PerturbedGrid (gridOf m)} {θ_bend : ℝ} {momDir : Vert m N_lap → E m}
    (hspec : MomDirSpec pg θ_bend momDir) (v : Vert m N_lap) :
    OrthoFrame (momDir v) (frameOf momDir θ_bend pg v) := by
  unfold frameOf
  cases hr : mainRole v.1 with
  | qbend i hi isOut =>
    dsimp only
    let sGap := if isOut then bendGapOut i else bendGapIn i
    let α := pg.mainDirAng ((gridOf m).gapLeft sGap) + π / 2
    let sSign : ℝ := if isOut then 1 else -1
    have hsc : slotCount N_lap v.1 = 7 := by unfold slotCount; rw [hr]
    have hvlt : v.2.val < 7 := hsc ▸ v.2.isLt
    have hmd := hspec.hqbend v i hi isOut hr hvlt
    dsimp only at hmd
    have hqt := qBend_transport (α := α) (θ := θ_bend) (s := sSign) (w := perpAxis i)
      hspec.hsin (by cases isOut <;> simp [sSign]) (perp_norm (by omega)) perp_e0 perp_e1
    have hqu (j : Fin 7) : inner ℝ (qDir (m := m) α θ_bend sSign (perpAxis i) j)
        (qDir α θ_bend sSign (perpAxis i) j) = 1 :=
      qDir_unit (by cases isOut <;> simp [sSign]) (perp_norm (by omega)) perp_e0 perp_e1 j
    have hbase : OrthoFrame (qDir (m := m) α θ_bend sSign (perpAxis i) 0)
        (baseFrame v.1 (qDir α θ_bend sSign (perpAxis i) 0) (planarSign v.1)) :=
      baseFrame_ortho v.1 (by simp only [qDir]; exact IsPlanar.of_dir2 _)
        (hqu 0) (planarSign_sq v.1)
    have hind : ∀ (t : ℕ) (ht : t < 7),
        OrthoFrame (qDir (m := m) α θ_bend sSign (perpAxis i) ⟨t, ht⟩)
          (fun k => qBendStepRefl (qDir α θ_bend sSign (perpAxis i)) t
            (baseFrame v.1 (qDir α θ_bend sSign (perpAxis i) 0) (planarSign v.1) k)) := by
      intro t
      induction t with
      | zero => intro _; exact hbase
      | succ r ihr =>
        intro hr7
        have hstep := (ihr (by omega)).transport (hqu ⟨r + 1, hr7⟩) (hqt.1 ⟨r, by omega⟩)
        simpa only [qBendStepRefl, dite_eq_left hr7] using hstep
    rw [hmd]
    exact hind v.2.val hvlt
  | mark i b a =>
    dsimp only
    exact baseFrame_ortho v.1 (hspec.hplanar v (by rw [hr]; intro _ _ _ h; cases h))
      (hspec.hunit v) (by split_ifs <;> simp [planarSign_sq])
  | sw i b =>
    dsimp only
    exact baseFrame_ortho v.1 (hspec.hplanar v (by rw [hr]; intro _ _ _ h; cases h))
      (hspec.hunit v) (by split_ifs <;> simp [planarSign_sq])
  | pflip s =>
    dsimp only
    exact baseFrame_ortho v.1 (hspec.hplanar v (by rw [hr]; intro _ _ _ h; cases h))
      (hspec.hunit v) (by split_ifs <;> simp [planarSign_sq])
  | plain =>
    dsimp only
    exact baseFrame_ortho v.1 (hspec.hplanar v (by rw [hr]; intro _ _ _ h; cases h))
      (hspec.hunit v) (by split_ifs <;> simp [planarSign_sq])

/-- Exact flat reflection transport of `frameOf` across EVERY non-switch vertex `stepPerm N_lap v`! -/
theorem frameOf_transport {N_lap : Fin (m + 1) × Bool × Fin 7 → ℕ}
    {pg : PerturbedGrid (gridOf m)} {θ_bend : ℝ} {momDir : Vert m N_lap → E m}
    (hspec : MomDirSpec pg θ_bend momDir) (v : Vert m N_lap)
    (hnotsw : ∀ i b, mainRole (stepPerm N_lap v).1 ≠ .sw i b) (k : Fin m) :
    frameOf momDir θ_bend pg (stepPerm N_lap v) k =
      V3.refl (momDir v) (momDir (stepPerm N_lap v)) (frameOf momDir θ_bend pg v k) := by
  let w := stepPerm N_lap v
  have hne : momDir v ≠ momDir w := hspec.hne v
  have hrefl_base : ∀ (p₁ p₂ : Fin (gridOf m).P) (d₁ d₂ : E m) (s : ℝ),
      activeSlot p₂ = activeSlot p₁ → IsPlanar d₁ → IsPlanar d₂ →
      inner ℝ d₁ d₁ = 1 → inner ℝ d₂ d₂ = 1 → d₁ ≠ d₂ →
      baseFrame p₂ d₂ (-s) k = V3.refl d₁ d₂ (baseFrame p₁ d₁ s k) := by
    intro p₁ p₂ d₁ d₂ s hact hp1 hp2 hu1 hu2 hdne
    unfold baseFrame; rw [hact]; dsimp only
    have hlin (c : ℝ) (x : E m) : V3.refl d₁ d₂ (c • x) = c • V3.refl d₁ d₂ x := by
      unfold V3.refl
      rw [inner_smul_right,
          show 2 * (c * inner ℝ (d₂ - d₁) x) / ‖d₂ - d₁‖ ^ 2 =
            c * (2 * inner ℝ (d₂ - d₁) x / ‖d₂ - d₁‖ ^ 2) by ring]
      module
    have hneg (x : E m) : V3.refl d₁ d₂ (-x) = -V3.refl d₁ d₂ x := by
      have := hlin (-1) x; simpa using this
    split_ifs with hkj hk0
    · rw [hlin, hneg, refl_rot90 hp1 hp2 hu1 hu2 hdne]; module
    · rw [hneg, refl_fix_orth_planar hp1 hp2 (by rw [real_inner_comm]; exact perp_e0)
          (by rw [real_inner_comm]; exact perp_e1)]
    · exact (refl_fix_orth_planar hp1 hp2 (by rw [real_inner_comm]; exact perp_e0)
          (by rw [real_inner_comm]; exact perp_e1)).symm
  by_cases hstay : v.2.val + 1 < slotCount N_lap v.1
  · have hw_eq : w = ⟨v.1, ⟨v.2.val + 1, hstay⟩⟩ := by
      change stepFun N_lap v = _; unfold stepFun; rw [dite_eq_left hstay]
    have hw_eval : frameOf momDir θ_bend pg w k =
        frameOf momDir θ_bend pg ⟨v.1, ⟨v.2.val + 1, hstay⟩⟩ k := congrArg (fun u => frameOf momDir θ_bend pg u k) hw_eq
    cases hr : mainRole v.1 with
    | qbend i hi isOut =>
      have hsc : slotCount N_lap v.1 = 7 := by unfold slotCount; rw [hr]
      have hlt7 : v.2.val + 1 < 7 := hsc ▸ hstay
      have hmd1 := hspec.hqbend v i hi isOut hr (by omega)
      have hmd2 := hspec.hqbend w i hi isOut (by rw [hw_eq]; exact hr) (by rw [hw_eq]; exact hlt7)
      change frameOf momDir θ_bend pg w k = V3.refl (momDir v) (momDir w) (frameOf momDir θ_bend pg v k)
      rw [hw_eval, hmd1, hmd2]
      simp only [show w.2.val = v.2.val + 1 by rw [hw_eq]]
      unfold frameOf; rw [hr]; dsimp only
      rw [qBendStepRefl, dite_eq_left hlt7]
    | mark i b a =>
      have hp1 : IsPlanar (momDir v) := hspec.hplanar v (by rw [hr]; intro _ _ _ h; cases h)
      have hp2 : IsPlanar (momDir w) := hspec.hplanar w (by rw [hw_eq]; dsimp only; rw [hr]; intro _ _ _ h; cases h)
      change frameOf momDir θ_bend pg w k = V3.refl (momDir v) (momDir w) (frameOf momDir θ_bend pg v k)
      rw [hw_eval]
      unfold frameOf; rw [hr]; dsimp only
      rw [show momDir ⟨v.1, ⟨v.2.val + 1, hstay⟩⟩ = momDir w from congrArg momDir hw_eq.symm]
      have hsgn : (if (v.2.val + 1) % 2 = 0 then planarSign v.1 else -planarSign v.1) =
          -(if v.2.val % 2 = 0 then planarSign v.1 else -planarSign v.1) := by
        split_ifs <;> first | omega | ring
      rw [hsgn]
      exact hrefl_base v.1 v.1 _ _ _ rfl hp1 hp2 (hspec.hunit v) (hspec.hunit w) hne
    | pflip s =>
      have hp1 : IsPlanar (momDir v) := hspec.hplanar v (by rw [hr]; intro _ _ _ h; cases h)
      have hp2 : IsPlanar (momDir w) := hspec.hplanar w (by rw [hw_eq]; dsimp only; rw [hr]; intro _ _ _ h; cases h)
      change frameOf momDir θ_bend pg w k = V3.refl (momDir v) (momDir w) (frameOf momDir θ_bend pg v k)
      rw [hw_eval]
      unfold frameOf; rw [hr]; dsimp only
      rw [show momDir ⟨v.1, ⟨v.2.val + 1, hstay⟩⟩ = momDir w from congrArg momDir hw_eq.symm]
      have hsgn : (if (v.2.val + 1) % 2 = 0 then planarSign v.1 else -planarSign v.1) =
          -(if v.2.val % 2 = 0 then planarSign v.1 else -planarSign v.1) := by
        split_ifs <;> first | omega | ring
      rw [hsgn]
      exact hrefl_base v.1 v.1 _ _ _ rfl hp1 hp2 (hspec.hunit v) (hspec.hunit w) hne
    | sw i b =>
      have hsc : slotCount N_lap v.1 = 1 := by unfold slotCount; rw [hr]
      omega
    | plain =>
      have hsc : slotCount N_lap v.1 = 1 := by unfold slotCount; rw [hr]
      omega
  · have hw_eq : w = ⟨(gridOf m).mainNext v.1, ⟨0, slotCount_pos N_lap _⟩⟩ := by
      change stepFun N_lap v = _; unfold stepFun; rw [dite_eq_right hstay]
    have hw1 : w.1 = (gridOf m).mainNext v.1 := by rw [hw_eq]
    have hw2 : w.2.val = 0 := by rw [hw_eq]
    have hframe_w : frameOf momDir θ_bend pg w k = baseFrame w.1 (momDir w) (planarSign w.1) k := by
      unfold frameOf
      cases hrw : mainRole w.1 with
      | qbend i hi isOut =>
        dsimp only
        rw [hw2, qBendStepRefl]
        have hmdw := hspec.hqbend w i hi isOut hrw (by omega)
        dsimp only at hmdw
        rw [hmdw]; congr 2; exact Fin.ext hw2.symm
      | mark _ _ _ => dsimp only; rw [hw2]; simp
      | sw _ _ => dsimp only; rw [hw2]; simp
      | pflip _ => dsimp only; rw [hw2]; simp
      | plain => dsimp only; rw [hw2]; simp
    have hplanar_w : IsPlanar (momDir w) := by
      by_cases hqw : ∃ i hi isOut, mainRole w.1 = .qbend i hi isOut
      · obtain ⟨i, hi, isOut, hrw⟩ := hqw
        have hmdw := hspec.hqbend w i hi isOut hrw (by omega)
        dsimp only at hmdw
        rw [hmdw]; simp only [hw2, qDir]; exact IsPlanar.of_dir2 _
      · push Not at hqw; exact hspec.hplanar w hqw
    have hact := activeSlot_mainNext v.1
    have hps := planarSign_mainNext v.1
    cases hr : mainRole v.1 with
    | qbend i hi isOut =>
      have hsc : slotCount N_lap v.1 = 7 := by unfold slotCount; rw [hr]
      have hv6 : v.2.val = 6 := by have := v.2.isLt; omega
      let sGap := if isOut then bendGapOut i else bendGapIn i
      let α := pg.mainDirAng ((gridOf m).gapLeft sGap) + π / 2
      let sSign : ℝ := if isOut then 1 else -1
      have hmdv := hspec.hqbend v i hi isOut hr (by omega)
      dsimp only at hmdv
      have hmdv' : momDir v = qDir α θ_bend sSign (perpAxis i) 6 := by
        rw [hmdv]; congr 1; exact Fin.ext hv6
      have hqt := qBend_transport (α := α) (θ := θ_bend) (s := sSign) (w := perpAxis i)
        hspec.hsin (by cases isOut <;> simp [sSign]) (perp_norm (by omega)) perp_e0 perp_e1
      have hpv : IsPlanar (momDir v) := by
        rw [hmdv']; simp only [qDir]; exact IsPlanar.of_dir2 _
      have hlin (c : ℝ) (x : E m) : V3.refl (momDir v) (momDir w) (c • x) = c • V3.refl (momDir v) (momDir w) x := by
        unfold V3.refl
        rw [inner_smul_right,
            show 2 * (c * inner ℝ (momDir w - momDir v) x) / ‖momDir w - momDir v‖ ^ 2 =
              c * (2 * inner ℝ (momDir w - momDir v) x / ‖momDir w - momDir v‖ ^ 2) by ring]
        module
      have hneg (x : E m) : V3.refl (momDir v) (momDir w) (-x) = -V3.refl (momDir v) (momDir w) x := by
        have := hlin (-1) x; simpa using this
      have hrot0 : (-1 : ℝ) • (-rot90 (qDir (m := m) α θ_bend sSign (perpAxis i) 0)) =
          left2 (α - 3 * θ_bend) := by
        simp only [qDir, neg_one_smul, neg_neg, rot90_dir2]
      have hrot6 : left2 (m := m) (α + 3 * θ_bend) = rot90 (momDir v) := by
        rw [hmdv']; simp only [qDir, rot90_dir2]
      have hpe0 (a : Fin m) : inner ℝ (e0 (m := m)) (perpAxis a) = 0 := by
        rw [real_inner_comm]; exact perp_e0
      have hpe1 (a : Fin m) : inner ℝ (e1 (m := m)) (perpAxis a) = 0 := by
        rw [real_inner_comm]; exact perp_e1
      rw [hr] at hact hps
      change frameOf momDir θ_bend pg w k = V3.refl (momDir v) (momDir w) (frameOf momDir θ_bend pg v k)
      rw [hframe_w]
      unfold frameOf; rw [hr]; dsimp only
      rw [hv6, qBendStepRefl_six, hps.1, hw1, hps.2]
      cases isOut
      · simp only [sSign, α, sGap, Bool.false_eq_true, ↓reduceIte] at hact hqt hrot0 hrot6 ⊢
        unfold baseFrame; rw [hact.1, hact.2]; dsimp only
        have hi0 : i ≠ ⟨0, NeZero.pos m⟩ := fun h => by have := congrArg Fin.val h; dsimp only at this; omega
        by_cases hki : k = i
        · subst hki
          rw [ite_eq_left rfl, ite_eq_right hi0, ite_eq_right (by omega : k.val ≠ 0)]
          have hq := hqt.2.2.2.1
          simp only [neg_neg, one_smul] at hq
          rw [hq, hrot6, refl_rot90 hpv hplanar_w (hspec.hunit v) (hspec.hunit w) hne, one_smul]
        · by_cases hk0 : k.val = 0
          · have hk0' : k = ⟨0, NeZero.pos m⟩ := Fin.ext hk0
            rw [ite_eq_right hki, ite_eq_left hk0, ite_eq_left hk0', hrot0]
            have hq := hqt.2.2.1
            simp only [neg_one_smul] at hq
            rw [hq, hneg, refl_fix_orth_planar hpv hplanar_w (hpe0 i) (hpe1 i)]
          · have hk0' : k ≠ ⟨0, NeZero.pos m⟩ := fun h => hk0 (congrArg Fin.val h)
            rw [ite_eq_right hki, ite_eq_right hk0, ite_eq_right hk0', ite_eq_right hk0]
            have hq := hqt.2.2.2.2 (perpAxis k) (hpe0 k) (hpe1 k) (perp_orth (Ne.symm hki))
            rw [hq, refl_fix_orth_planar hpv hplanar_w (hpe0 k) (hpe1 k)]
      · simp only [sSign, α, sGap, ↓reduceIte] at hact hqt hrot0 hrot6 ⊢
        unfold baseFrame; rw [hact.1, hact.2]; dsimp only
        have hi0 : i ≠ ⟨0, NeZero.pos m⟩ := fun h => by have := congrArg Fin.val h; dsimp only at this; omega
        by_cases hk0 : k = ⟨0, NeZero.pos m⟩
        · subst hk0
          rw [ite_eq_left rfl, ite_eq_right hi0.symm, ite_eq_left rfl]
          have hq_lin (a : ℝ) : qBendRefl a θ_bend 1 (perpAxis i) (-perpAxis i) =
              -qBendRefl a θ_bend 1 (perpAxis i) (perpAxis i) := by
            have hneg_r (u1 u2 x : E m) : V3.refl u1 u2 (-x) = -V3.refl u1 u2 x := by
              unfold V3.refl; rw [inner_neg_right]; module
            unfold qBendRefl; simp_rw [hneg_r]
          have hq := hqt.2.2.2.1
          simp only [neg_one_smul] at hq
          rw [hq_lin, hq, neg_neg, hrot6, refl_rot90 hpv hplanar_w (hspec.hunit v) (hspec.hunit w) hne, one_smul]
        · have hk0' : k.val ≠ 0 := fun h => hk0 (Fin.ext h)
          by_cases hki : k = i
          · subst hki
            rw [ite_eq_right hk0, ite_eq_right hk0', ite_eq_left rfl, hrot0]
            have hq := hqt.2.2.1
            simp only [one_smul] at hq
            rw [hq, refl_fix_orth_planar hpv hplanar_w (hpe0 k) (hpe1 k)]
          · rw [ite_eq_right hk0, ite_eq_right hk0', ite_eq_right hki, ite_eq_right hk0']
            have hq := hqt.2.2.2.2 (perpAxis k) (hpe0 k) (hpe1 k) (perp_orth (Ne.symm hki))
            rw [hq, refl_fix_orth_planar hpv hplanar_w (hpe0 k) (hpe1 k)]
    | pflip s =>
      have hsc : slotCount N_lap v.1 = 2 := by unfold slotCount; rw [hr]
      have hv1 : v.2.val = 1 := by have := v.2.isLt; omega
      have hpv : IsPlanar (momDir v) := hspec.hplanar v (by rw [hr]; intro _ _ _ h; cases h)
      rw [hr] at hact hps
      change frameOf momDir θ_bend pg w k = V3.refl (momDir v) (momDir w) (frameOf momDir θ_bend pg v k)
      rw [hframe_w, hw1, hps]
      unfold frameOf; rw [hr]; dsimp only
      rw [hv1, ite_eq_right (by omega : ¬ 1 % 2 = 0)]
      have hneg_neg : planarSign v.1 = -(-planarSign v.1) := by ring
      conv_lhs => rw [hneg_neg]
      exact hrefl_base v.1 ((gridOf m).mainNext v.1) _ _ _ hact hpv hplanar_w (hspec.hunit v) (hspec.hunit w) hne
    | mark i b a =>
      have hsc : slotCount N_lap v.1 = N_lap (i, b, a) * (gridOf m).K + 1 := by unfold slotCount; rw [hr]
      have hvev : v.2.val % 2 = 0 := by
        have hv_eq : v.2.val = N_lap (i, b, a) * (gridOf m).K := by have := v.2.isLt; omega
        obtain ⟨t, ht⟩ := (gridOf m).K_even
        have hmul : N_lap (i, b, a) * (gridOf m).K = 2 * (N_lap (i, b, a) * t) := by rw [ht]; ring
        rw [hv_eq, hmul]; omega
      have hpv : IsPlanar (momDir v) := hspec.hplanar v (by rw [hr]; intro _ _ _ h; cases h)
      rw [hr] at hact hps
      have hps' : planarSign ((gridOf m).mainNext v.1) = -planarSign v.1 := by
        cases hrn : mainRole ((gridOf m).mainNext v.1) with
        | sw i' b' => exfalso; exact hnotsw i' b' (by rw [hw1]; exact hrn)
        | _ => rw [hrn] at hps; exact hps
      change frameOf momDir θ_bend pg w k = V3.refl (momDir v) (momDir w) (frameOf momDir θ_bend pg v k)
      rw [hframe_w, hw1, hps']
      unfold frameOf; rw [hr]; dsimp only
      rw [ite_eq_left hvev]
      exact hrefl_base v.1 ((gridOf m).mainNext v.1) _ _ _ hact hpv hplanar_w (hspec.hunit v) (hspec.hunit w) hne
    | sw i b =>
      have hsc : slotCount N_lap v.1 = 1 := by unfold slotCount; rw [hr]
      have hv0 : v.2.val = 0 := by have := v.2.isLt; omega
      have hpv : IsPlanar (momDir v) := hspec.hplanar v (by rw [hr]; intro _ _ _ h; cases h)
      rw [hr] at hact hps
      have hps' : planarSign ((gridOf m).mainNext v.1) = -planarSign v.1 := by
        cases hrn : mainRole ((gridOf m).mainNext v.1) with
        | sw i' b' => exfalso; exact hnotsw i' b' (by rw [hw1]; exact hrn)
        | _ => rw [hrn] at hps; exact hps
      change frameOf momDir θ_bend pg w k = V3.refl (momDir v) (momDir w) (frameOf momDir θ_bend pg v k)
      rw [hframe_w, hw1, hps']
      unfold frameOf; rw [hr]; dsimp only
      rw [hv0, ite_eq_left rfl]
      exact hrefl_base v.1 ((gridOf m).mainNext v.1) _ _ _ hact hpv hplanar_w (hspec.hunit v) (hspec.hunit w) hne
    | plain =>
      have hsc : slotCount N_lap v.1 = 1 := by unfold slotCount; rw [hr]
      have hv0 : v.2.val = 0 := by have := v.2.isLt; omega
      have hpv : IsPlanar (momDir v) := hspec.hplanar v (by rw [hr]; intro _ _ _ h; cases h)
      rw [hr] at hact hps
      have hps' : planarSign ((gridOf m).mainNext v.1) = -planarSign v.1 := by
        cases hrn : mainRole ((gridOf m).mainNext v.1) with
        | sw i' b' => exfalso; exact hnotsw i' b' (by rw [hw1]; exact hrn)
        | _ => rw [hrn] at hps; exact hps
      change frameOf momDir θ_bend pg w k = V3.refl (momDir v) (momDir w) (frameOf momDir θ_bend pg v k)
      rw [hframe_w, hw1, hps']
      unfold frameOf; rw [hr]; dsimp only
      rw [hv0, ite_eq_left rfl]
      exact hrefl_base v.1 ((gridOf m).mainNext v.1) _ _ _ hact hpv hplanar_w (hspec.hunit v) (hspec.hunit w) hne

/-- Exact frame alignment at every switch vertex `v_sw = ⟨siteIdx (swSite i b), 0⟩`. -/
theorem frameOf_switch_align {N_lap : Fin (m + 1) × Bool × Fin 7 → ℕ}
    {pg : PerturbedGrid (gridOf m)} {θ_bend : ℝ} {momDir : Vert m N_lap → E m}
    (i : Fin (m + 1)) (b : Bool)
    (hin_dir : momDir ((stepPerm N_lap).symm
        ⟨(gridOf m).siteIdx (swSite i b), ⟨0, slotCount_pos N_lap _⟩⟩) =
      pg.mainDir ((gridOf m).mainPrev ((gridOf m).siteIdx (swSite i b))))
    (hout_dir : momDir ⟨(gridOf m).siteIdx (swSite i b), ⟨0, slotCount_pos N_lap _⟩⟩ =
      pg.mainDir ((gridOf m).siteIdx (swSite i b))) :
    let v_sw : Vert m N_lap := ⟨(gridOf m).siteIdx (swSite i b), ⟨0, slotCount_pos N_lap _⟩⟩
    let β := π / ((gridOf m).P : ℝ)
    let φ := pg.mainAng ((gridOf m).siteIdx (swSite i b))
    frameOf momDir θ_bend pg ((stepPerm N_lap).symm v_sw) (coordOf i) = dir2 (φ - β) ∧
    frameOf momDir θ_bend pg v_sw (coordOf i) = (if b then (-1 : ℝ) else 1) • dir2 (φ + β) ∧
    (∀ k : Fin m, k ≠ coordOf i →
      frameOf momDir θ_bend pg ((stepPerm N_lap).symm v_sw) k = frameOf momDir θ_bend pg v_sw k ∧
      inner ℝ (e0 (m := m)) (frameOf momDir θ_bend pg v_sw k) = 0 ∧
      inner ℝ (e1 (m := m)) (frameOf momDir θ_bend pg v_sw k) = 0) := by
  intro v_sw β φ
  have hM := (gridOf m).M_ge
  have hMp := (gridOf m).M_pos
  let p_sw := (gridOf m).siteIdx (swSite i b)
  have hp_pos : 0 < p_sw.val := by
    change 0 < (17 * i.val + (if b then 9 else 1)) * (gridOf m).M
    cases b <;> (simp only [↓reduceIte, Bool.false_eq_true]; exact Nat.mul_pos (by omega) hMp)
  have hprev_val : ((gridOf m).mainPrev p_sw).val = p_sw.val - 1 :=
    (gridOf m).mainPrev_val_pos hp_pos
  have hprev_mod : ((gridOf m).mainPrev p_sw).val % (gridOf m).M = (gridOf m).M - 1 := by
    have hmul : p_sw.val = (swSite i b).val * (gridOf m).M := rfl
    have hsp : 1 ≤ (swSite i b).val := by
      simp only [swSite]; cases b <;> (simp only [↓reduceIte, Bool.false_eq_true]; omega)
    have h1 : p_sw.val - 1 = ((gridOf m).M - 1) + ((swSite i b).val - 1) * (gridOf m).M := by
      have : ((swSite i b).val - 1) * (gridOf m).M + (gridOf m).M = (swSite i b).val * (gridOf m).M := by
        calc ((swSite i b).val - 1) * (gridOf m).M + (gridOf m).M
            = ((swSite i b).val - 1 + 1) * (gridOf m).M := by ring
          _ = (swSite i b).val * (gridOf m).M := by rw [Nat.sub_add_cancel hsp]
      omega
    have hltM : (gridOf m).M - 1 < (gridOf m).M := by omega
    rw [hprev_val, h1, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hltM]
  have hprev_plain : mainRole ((gridOf m).mainPrev p_sw) = .plain :=
    mainRole_plain_of_mod_ne _ (by rw [hprev_mod]; omega) (by rw [hprev_mod]; omega)
  have hprev_eq : (stepPerm N_lap).symm v_sw = ⟨(gridOf m).mainPrev p_sw, ⟨0, slotCount_pos N_lap _⟩⟩ := by
    have hsc : slotCount N_lap ((gridOf m).mainPrev p_sw) = 1 := by unfold slotCount; rw [hprev_plain]
    change stepPrevFun N_lap v_sw = _
    unfold stepPrevFun
    rw [dite_eq_right (by change ¬ 0 < 0; omega)]
    exact vert_ext rfl (by dsimp only [v_sw, p_sw] at hsc ⊢; rw [hsc])
  have hr_sw : mainRole p_sw = .sw i b := mainRole_swSite i b
  have hray := pg.site_switch_rays (m := m) (swSite i b)
  have hss : activeSlot p_sw = coordOf i ∧ activeSlot ((gridOf m).mainPrev p_sw) = coordOf i ∧
      planarSign ((gridOf m).mainPrev p_sw) = 1 ∧
      planarSign p_sw = if b then -1 else 1 := by
    cases b
    · simpa [p_sw] using switch_false_slot_sign i
    · simpa [p_sw] using switch_true_slot_sign i
  have hfr_in (k : Fin m) : frameOf momDir θ_bend pg ((stepPerm N_lap).symm v_sw) k =
      baseFrame ((gridOf m).mainPrev p_sw) (pg.mainDir ((gridOf m).mainPrev p_sw)) 1 k := by
    rw [congrArg (fun u => frameOf momDir θ_bend pg u k) hprev_eq]
    unfold frameOf; rw [hprev_plain]; dsimp only
    rw [show momDir ⟨(gridOf m).mainPrev p_sw, ⟨0, slotCount_pos N_lap _⟩⟩ =
          momDir ((stepPerm N_lap).symm v_sw) from congrArg momDir hprev_eq.symm,
        hin_dir, ite_eq_left rfl, hss.2.2.1]
  have hfr_out (k : Fin m) : frameOf momDir θ_bend pg v_sw k =
      baseFrame p_sw (pg.mainDir p_sw) (if b then -1 else 1) k := by
    unfold frameOf; dsimp only [v_sw]; rw [hr_sw, hout_dir]; dsimp only
    rw [ite_eq_left rfl, hss.2.2.2]
  have hpe0 (a : Fin m) : inner ℝ (e0 (m := m)) (perpAxis a) = 0 := by rw [real_inner_comm]; exact perp_e0
  have hpe1 (a : Fin m) : inner ℝ (e1 (m := m)) (perpAxis a) = 0 := by rw [real_inner_comm]; exact perp_e1
  refine ⟨?_, ?_, ?_⟩
  · rw [hfr_in (coordOf i)]; unfold baseFrame; rw [hss.2.1, ite_eq_left rfl, one_smul, ← hray.2.2.2.2.1]
  · rw [hfr_out (coordOf i)]; unfold baseFrame; rw [hss.1, ite_eq_left rfl, ← hray.2.2.2.2.2]
  · intro k hk
    rw [hfr_in k, hfr_out k]; unfold baseFrame; rw [hss.1, hss.2.1]; dsimp only
    rw [ite_eq_right hk, ite_eq_right hk]
    split_ifs with hk0
    · exact ⟨rfl, by rw [inner_neg_right, hpe0 (coordOf i), neg_zero], by rw [inner_neg_right, hpe1 (coordOf i), neg_zero]⟩
    · exact ⟨rfl, hpe0 k, hpe1 k⟩

end FrameHolonomy

end MinkowskiBilliard.V4.Dual
