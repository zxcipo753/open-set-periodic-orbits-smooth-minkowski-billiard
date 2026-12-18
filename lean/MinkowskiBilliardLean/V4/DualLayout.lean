module

public import MinkowskiBilliardLean.V3.ConvexLayout

/-! Dual-parity (`ν = m + 1`, `B = 17 * (m + 1) + 2`) combinatorial layout for `V4.Theorem1`:
adds one purely planar switch block `j = m` (on coordinate `0`, with no `qbend`), flipping the
closed-orbit vertex-count parity from `m (mod 2)` to `m + 1 (mod 2)` while leaving `V3/` untouched. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
namespace MinkowskiBilliard.V4.Dual

open Real Circular Caps Assembly
open V3 hiding E gridOf bendGapIn swSite markSite flipGapMid bendGapOut flipGapFinal
  markSite_inj swSite_inj swSite_ne_markSite MainRole mainRoleAux mainRole
  mainRole_markSite mainRole_swSite mainRole_eq_mark_iff mainRole_eq_sw_iff
  mainRole_pflip_iff mainRole_qbend_iff mainRole_plain_of_mod_ne
  SpecIdx specSiteLap specSiteLap_inj specAxis specAxes reserve_special_axes
  slotCount slotCount_pos Vert vert_ext instNonemptyVert stepFun stepPrevFun stepPerm
  vertRank stepPerm_pow_zero stepPerm_isCycleOn inSwitchInterval labelOf labels_step
  Wall instFintypeWall wallOf wallOf_step_ne activeSlotAux activeSlot planarSign
  planarSign_sq switch_false_slot_sign switch_true_slot_sign

/-! ### 1. Grid Layout (`B = 17 * (m + 1) + 2`) and Role Classification -/

def gridOf (m : ℕ) : GridParams := ⟨17 * (m + 1) + 2, by omega⟩

def coordOf {m : ℕ} [NeZero m] (j : Fin (m + 1)) : Fin m :=
  if h : j.val < m then ⟨j.val, h⟩ else ⟨0, NeZero.pos m⟩

section Layout

variable {m : ℕ}

def bendGapIn (i : Fin m) : Fin (gridOf m).B :=
  ⟨17 * i.val, by change 17 * i.val < 17 * (m + 1) + 2; omega⟩

def swSite (i : Fin (m + 1)) (b : Bool) : Fin (gridOf m).B :=
  ⟨17 * i.val + (if b then 9 else 1), by
    change 17 * i.val + (if b then 9 else 1) < 17 * (m + 1) + 2
    cases b <;> (simp only [↓reduceIte, Bool.false_eq_true]; omega)⟩

def markSite (i : Fin (m + 1)) (b : Bool) (a : Fin 7) : Fin (gridOf m).B :=
  ⟨17 * i.val + (if b then 10 else 2) + a.val, by
    change 17 * i.val + (if b then 10 else 2) + a.val < 17 * (m + 1) + 2
    cases b <;> (simp; omega)⟩

def flipGapMid (i : Fin (m + 1)) : Fin (gridOf m).B :=
  ⟨17 * i.val + 8, by change 17 * i.val + 8 < 17 * (m + 1) + 2; omega⟩

def bendGapOut (i : Fin m) : Fin (gridOf m).B :=
  ⟨17 * i.val + 16, by change 17 * i.val + 16 < 17 * (m + 1) + 2; omega⟩

def flipGapFinal : Fin (gridOf m).B :=
  ⟨17 * (m + 1) + 1, by change 17 * (m + 1) + 1 < 17 * (m + 1) + 2; omega⟩

theorem markSite_inj {i₁ i₂ : Fin (m + 1)} {b₁ b₂ : Bool} {a₁ a₂ : Fin 7}
    (h : markSite i₁ b₁ a₁ = markSite i₂ b₂ a₂) : i₁ = i₂ ∧ b₁ = b₂ ∧ a₁ = a₂ := by
  have hv := congrArg Fin.val h
  simp only [markSite] at hv
  cases b₁ <;> cases b₂ <;> simp only [↓reduceIte, Bool.false_eq_true] at hv
  · exact ⟨Fin.ext (by omega), rfl, Fin.ext (by omega)⟩
  · omega
  · omega
  · exact ⟨Fin.ext (by omega), rfl, Fin.ext (by omega)⟩

theorem swSite_inj {i₁ i₂ : Fin (m + 1)} {b₁ b₂ : Bool}
    (h : swSite i₁ b₁ = swSite i₂ b₂) : i₁ = i₂ ∧ b₁ = b₂ := by
  have hv := congrArg Fin.val h
  simp only [swSite] at hv
  cases b₁ <;> cases b₂ <;> simp only [↓reduceIte, Bool.false_eq_true] at hv
  · exact ⟨Fin.ext (by omega), rfl⟩
  · omega
  · omega
  · exact ⟨Fin.ext (by omega), rfl⟩

theorem swSite_ne_markSite (i₁ : Fin (m + 1)) (b₁ : Bool) (i₂ : Fin (m + 1)) (b₂ : Bool) (a : Fin 7) :
    swSite i₁ b₁ ≠ markSite i₂ b₂ a := by
  intro h
  have hv := congrArg Fin.val h
  simp only [swSite, markSite] at hv
  cases b₁ <;> cases b₂ <;> simp only [↓reduceIte, Bool.false_eq_true] at hv <;> omega

/-- Role of each main vertex index `p : Fin (gridOf m).P`. -/
inductive MainRole (m : ℕ) where
  | mark (i : Fin (m + 1)) (b : Bool) (a : Fin 7)
  | sw (i : Fin (m + 1)) (b : Bool)
  | pflip (s : Fin (gridOf m).B)
  | qbend (i : Fin m) (hi : 0 < i.val) (isOut : Bool)
  | plain
  deriving DecidableEq

/-- Auxiliary decoder taking `(s, r) = (p / M, p % M)` explicitly to avoid dependent `rw` issues. -/
def mainRoleAux (m s r : ℕ) : MainRole m :=
  if hs : s < (gridOf m).B then
    if r = 0 then
      if hlt : s < 17 * (m + 1) then
        let i : Fin (m + 1) := ⟨s / 17, by omega⟩
        let q := s % 17
        if q = 1 then .sw i false
        else if q = 9 then .sw i true
        else if h2 : 2 ≤ q ∧ q < 9 then .mark i false ⟨q - 2, by omega⟩
        else if h10 : 10 ≤ q ∧ q < 17 then .mark i true ⟨q - 10, by omega⟩
        else .plain
      else .plain
    else if r = (gridOf m).M / 2 then
      if hlt : s < 17 * (m + 1) then
        let j : ℕ := s / 17
        let q := s % 17
        if q = 8 then .pflip ⟨s, hs⟩
        else if h0 : q = 0 ∧ 0 < j ∧ j < m then .qbend ⟨j, h0.2.2⟩ h0.2.1 false
        else if h16 : q = 16 ∧ 0 < j ∧ j < m then .qbend ⟨j, h16.2.2⟩ h16.2.1 true
        else .plain
      else if s = 17 * (m + 1) + 1 then .pflip ⟨s, hs⟩
      else .plain
    else .plain
  else .plain

/-- Decode the role of `p : Fin (gridOf m).P` cleanly from `p / M` and `p % M`. -/
def mainRole (p : Fin (gridOf m).P) : MainRole m :=
  mainRoleAux m (p.val / (gridOf m).M) (p.val % (gridOf m).M)

theorem mainRole_markSite (i : Fin (m + 1)) (b : Bool) (a : Fin 7) :
    mainRole ((gridOf m).siteIdx (markSite i b a)) = .mark i b a := by
  have hM := (gridOf m).M_pos
  have hval : ((gridOf m).siteIdx (markSite i b a)).val = (markSite i b a).val * (gridOf m).M := rfl
  have hdiv : ((gridOf m).siteIdx (markSite i b a)).val / (gridOf m).M = (markSite i b a).val := by
    rw [hval, Nat.mul_div_cancel _ hM]
  have hmod : ((gridOf m).siteIdx (markSite i b a)).val % (gridOf m).M = 0 := by
    rw [hval, Nat.mul_mod_left]
  unfold mainRole
  rw [hdiv, hmod]
  unfold mainRoleAux
  have hsB : (markSite i b a).val < (gridOf m).B := (markSite i b a).isLt
  have hlt17 : (markSite i b a).val < 17 * (m + 1) := by
    simp only [markSite]; cases b <;> (simp; omega)
  rw [dite_eq_left hsB, ite_eq_left rfl, dite_eq_left hlt17]
  cases b
  · have hq : (markSite i false a).val % 17 = 2 + a.val := by
      simp only [markSite, Bool.false_eq_true, ↓reduceIte]
      rw [show 17 * i.val + 2 + a.val = (2 + a.val) + 17 * i.val by omega, Nat.add_mul_mod_self_left]
      exact Nat.mod_eq_of_lt (by omega)
    have hi : (markSite i false a).val / 17 = i.val := by
      simp only [markSite, Bool.false_eq_true, ↓reduceIte]
      rw [show 17 * i.val + 2 + a.val = (2 + a.val) + 17 * i.val by omega,
          Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (by omega), zero_add]
    dsimp only
    rw [ite_eq_right (by omega), ite_eq_right (by omega), dite_eq_left (by omega)]
    congr 1
    · exact Fin.ext hi
    · exact Fin.ext (by dsimp only; omega)
  · have hq : (markSite i true a).val % 17 = 10 + a.val := by
      simp only [markSite, ↓reduceIte]
      rw [show 17 * i.val + 10 + a.val = (10 + a.val) + 17 * i.val by omega, Nat.add_mul_mod_self_left]
      exact Nat.mod_eq_of_lt (by omega)
    have hi : (markSite i true a).val / 17 = i.val := by
      simp only [markSite, ↓reduceIte]
      rw [show 17 * i.val + 10 + a.val = (10 + a.val) + 17 * i.val by omega,
          Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (by omega), zero_add]
    dsimp only
    rw [ite_eq_right (by omega), ite_eq_right (by omega), dite_eq_right (by omega), dite_eq_left (by omega)]
    congr 1
    · exact Fin.ext hi
    · exact Fin.ext (by dsimp only; omega)

theorem mainRole_swSite (i : Fin (m + 1)) (b : Bool) :
    mainRole ((gridOf m).siteIdx (swSite i b)) = .sw i b := by
  have hM := (gridOf m).M_pos
  have hval : ((gridOf m).siteIdx (swSite i b)).val = (swSite i b).val * (gridOf m).M := rfl
  have hdiv : ((gridOf m).siteIdx (swSite i b)).val / (gridOf m).M = (swSite i b).val := by
    rw [hval, Nat.mul_div_cancel _ hM]
  have hmod : ((gridOf m).siteIdx (swSite i b)).val % (gridOf m).M = 0 := by
    rw [hval, Nat.mul_mod_left]
  unfold mainRole
  rw [hdiv, hmod]
  unfold mainRoleAux
  have hsB : (swSite i b).val < (gridOf m).B := (swSite i b).isLt
  have hlt17 : (swSite i b).val < 17 * (m + 1) := by
    simp only [swSite]; cases b <;> (simp; omega)
  rw [dite_eq_left hsB, ite_eq_left rfl, dite_eq_left hlt17]
  cases b
  · have hq : (swSite i false).val % 17 = 1 := by
      simp only [swSite, Bool.false_eq_true, ↓reduceIte]
      rw [add_comm, Nat.add_mul_mod_self_left]
    have hi : (swSite i false).val / 17 = i.val := by
      simp only [swSite, Bool.false_eq_true, ↓reduceIte]
      rw [add_comm, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (by omega), zero_add]
    dsimp only
    rw [ite_eq_left hq]
    exact congrArg (fun j => MainRole.sw j false) (Fin.ext hi)
  · have hq : (swSite i true).val % 17 = 9 := by
      simp only [swSite, ↓reduceIte]
      rw [add_comm, Nat.add_mul_mod_self_left]
    have hi : (swSite i true).val / 17 = i.val := by
      simp only [swSite, ↓reduceIte]
      rw [add_comm, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (by omega), zero_add]
    dsimp only
    rw [ite_eq_right (by omega), ite_eq_left hq]
    exact congrArg (fun j => MainRole.sw j true) (Fin.ext hi)

theorem mainRole_eq_mark_iff (p : Fin (gridOf m).P) (i : Fin (m + 1)) (b : Bool) (a : Fin 7) :
    mainRole p = .mark i b a ↔ p = (gridOf m).siteIdx (markSite i b a) := by
  constructor
  · intro h
    unfold mainRole mainRoleAux at h
    dsimp only at h
    split_ifs at h with hs hr hlt hq1 hq9 hq2 hq10
    · cases h
      have hdiv := Nat.div_add_mod p.val (gridOf m).M
      have h17 := Nat.div_add_mod (p.val / (gridOf m).M) 17
      apply Fin.ext
      change p.val = (17 * (p.val / (gridOf m).M / 17) + 2 + (p.val / (gridOf m).M % 17 - 2)) * (gridOf m).M
      rw [hr, add_zero] at hdiv
      have hmul : (17 * (p.val / (gridOf m).M / 17) + 2 + (p.val / (gridOf m).M % 17 - 2)) =
          p.val / (gridOf m).M := by omega
      rw [hmul, mul_comm]; exact hdiv.symm
    · cases h
      have hdiv := Nat.div_add_mod p.val (gridOf m).M
      have h17 := Nat.div_add_mod (p.val / (gridOf m).M) 17
      apply Fin.ext
      change p.val = (17 * (p.val / (gridOf m).M / 17) + 10 + (p.val / (gridOf m).M % 17 - 10)) * (gridOf m).M
      rw [hr, add_zero] at hdiv
      have hmul : (17 * (p.val / (gridOf m).M / 17) + 10 + (p.val / (gridOf m).M % 17 - 10)) =
          p.val / (gridOf m).M := by omega
      rw [hmul, mul_comm]; exact hdiv.symm
  · rintro rfl; exact mainRole_markSite i b a

theorem mainRole_eq_sw_iff (p : Fin (gridOf m).P) (i : Fin (m + 1)) (b : Bool) :
    mainRole p = .sw i b ↔ p = (gridOf m).siteIdx (swSite i b) := by
  constructor
  · intro h
    unfold mainRole mainRoleAux at h
    dsimp only at h
    split_ifs at h with hs hr hlt hq1 hq9
    · cases h
      have hdiv := Nat.div_add_mod p.val (gridOf m).M
      have h17 := Nat.div_add_mod (p.val / (gridOf m).M) 17
      apply Fin.ext
      change p.val = (17 * (p.val / (gridOf m).M / 17) + 1) * (gridOf m).M
      rw [hr, add_zero] at hdiv
      have hmul : 17 * (p.val / (gridOf m).M / 17) + 1 = p.val / (gridOf m).M := by omega
      rw [hmul, mul_comm]; exact hdiv.symm
    · cases h
      have hdiv := Nat.div_add_mod p.val (gridOf m).M
      have h17 := Nat.div_add_mod (p.val / (gridOf m).M) 17
      apply Fin.ext
      change p.val = (17 * (p.val / (gridOf m).M / 17) + 9) * (gridOf m).M
      rw [hr, add_zero] at hdiv
      have hmul : 17 * (p.val / (gridOf m).M / 17) + 9 = p.val / (gridOf m).M := by omega
      rw [hmul, mul_comm]; exact hdiv.symm
  · rintro rfl; exact mainRole_swSite i b

theorem mainRole_pflip_iff (p : Fin (gridOf m).P) (s : Fin (gridOf m).B) :
    mainRole p = .pflip s ↔
      p = (gridOf m).gapLeft s ∧ (s = flipGapFinal ∨ ∃ i : Fin (m + 1), s = flipGapMid i) := by
  have hM := (gridOf m).M_ge
  have hMp := (gridOf m).M_pos
  have hB : (gridOf m).B = 17 * (m + 1) + 2 := rfl
  constructor
  · intro h
    unfold mainRole mainRoleAux at h
    dsimp only at h
    split_ifs at h with hs hr hlt hq1 hq9 hq2 hq10 hr2 hlt2 hq8 hq0 hq16 hfin
    · cases h
      have hdiv := Nat.div_add_mod p.val (gridOf m).M
      have h17 := Nat.div_add_mod (p.val / (gridOf m).M) 17
      refine ⟨Fin.ext ?_, Or.inr ⟨⟨p.val / (gridOf m).M / 17, by omega⟩, Fin.ext ?_⟩⟩
      · change p.val = p.val / (gridOf m).M * (gridOf m).M + (gridOf m).M / 2
        rw [mul_comm, ← hr2]; exact hdiv.symm
      · change p.val / (gridOf m).M = 17 * (p.val / (gridOf m).M / 17) + 8; omega
    · cases h
      have hdiv := Nat.div_add_mod p.val (gridOf m).M
      refine ⟨Fin.ext ?_, Or.inl (Fin.ext hfin)⟩
      change p.val = p.val / (gridOf m).M * (gridOf m).M + (gridOf m).M / 2
      rw [mul_comm, ← hr2]; exact hdiv.symm
  · rintro ⟨rfl, hsf | ⟨i, rfl⟩⟩
    · subst hsf
      have hval : ((gridOf m).gapLeft (flipGapFinal (m := m))).val =
          (gridOf m).M / 2 + (17 * (m + 1) + 1) * (gridOf m).M := by
        change (17 * (m + 1) + 1) * (gridOf m).M + (gridOf m).M / 2 = _; omega
      have hdiv : ((gridOf m).gapLeft (flipGapFinal (m := m))).val / (gridOf m).M = 17 * (m + 1) + 1 := by
        rw [hval, Nat.add_mul_div_right _ _ hMp, Nat.div_eq_of_lt (by omega), zero_add]
      have hmod : ((gridOf m).gapLeft (flipGapFinal (m := m))).val % (gridOf m).M = (gridOf m).M / 2 := by
        rw [hval, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
      unfold mainRole; rw [hdiv, hmod]; unfold mainRoleAux
      rw [dite_eq_left (by omega : 17 * (m + 1) + 1 < (gridOf m).B), ite_eq_right (by omega),
          ite_eq_left rfl, dite_eq_right (by omega), ite_eq_left rfl]
      rfl
    · have hval : ((gridOf m).gapLeft (flipGapMid i)).val =
          (gridOf m).M / 2 + (17 * i.val + 8) * (gridOf m).M := by
        change (17 * i.val + 8) * (gridOf m).M + (gridOf m).M / 2 = _; omega
      have hdiv : ((gridOf m).gapLeft (flipGapMid i)).val / (gridOf m).M = 17 * i.val + 8 := by
        rw [hval, Nat.add_mul_div_right _ _ hMp, Nat.div_eq_of_lt (by omega), zero_add]
      have hmod : ((gridOf m).gapLeft (flipGapMid i)).val % (gridOf m).M = (gridOf m).M / 2 := by
        rw [hval, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
      have hq : (17 * i.val + 8) % 17 = 8 := by
        rw [add_comm, Nat.add_mul_mod_self_left]
      unfold mainRole; rw [hdiv, hmod]; unfold mainRoleAux
      rw [dite_eq_left (by omega : 17 * i.val + 8 < (gridOf m).B), ite_eq_right (by omega),
          ite_eq_left rfl, dite_eq_left (by omega : 17 * i.val + 8 < 17 * (m + 1))]
      dsimp only; rw [ite_eq_left hq]; rfl

theorem mainRole_qbend_iff (p : Fin (gridOf m).P) (i : Fin m) (hi : 0 < i.val) (isOut : Bool) :
    mainRole p = .qbend i hi isOut ↔
      p = (gridOf m).gapLeft (if isOut then bendGapOut i else bendGapIn i) := by
  have hM := (gridOf m).M_ge
  have hMp := (gridOf m).M_pos
  have hB : (gridOf m).B = 17 * (m + 1) + 2 := rfl
  constructor
  · intro h
    unfold mainRole mainRoleAux at h
    dsimp only at h
    split_ifs at h with hs hr hlt hq1 hq9 hq2 hq10 hr2 hlt2 hq8 hq0 hq16 hfin
    · cases h
      have hdiv := Nat.div_add_mod p.val (gridOf m).M
      have h17 := Nat.div_add_mod (p.val / (gridOf m).M) 17
      apply Fin.ext
      change p.val = (17 * (p.val / (gridOf m).M / 17)) * (gridOf m).M + (gridOf m).M / 2
      have hm : 17 * (p.val / (gridOf m).M / 17) = p.val / (gridOf m).M := by omega
      rw [hm, mul_comm, ← hr2]; exact hdiv.symm
    · cases h
      have hdiv := Nat.div_add_mod p.val (gridOf m).M
      have h17 := Nat.div_add_mod (p.val / (gridOf m).M) 17
      apply Fin.ext
      change p.val = (17 * (p.val / (gridOf m).M / 17) + 16) * (gridOf m).M + (gridOf m).M / 2
      have hm : 17 * (p.val / (gridOf m).M / 17) + 16 = p.val / (gridOf m).M := by omega
      rw [hm, mul_comm, ← hr2]; exact hdiv.symm
  · rintro rfl
    cases isOut
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hval : ((gridOf m).gapLeft (bendGapIn i)).val = (gridOf m).M / 2 + (17 * i.val) * (gridOf m).M := by
        change (17 * i.val) * (gridOf m).M + (gridOf m).M / 2 = _; omega
      have hdiv : ((gridOf m).gapLeft (bendGapIn i)).val / (gridOf m).M = 17 * i.val := by
        rw [hval, Nat.add_mul_div_right _ _ hMp, Nat.div_eq_of_lt (by omega), zero_add]
      have hmod : ((gridOf m).gapLeft (bendGapIn i)).val % (gridOf m).M = (gridOf m).M / 2 := by
        rw [hval, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
      have hq : (17 * i.val) % 17 = 0 := Nat.mul_mod_right 17 i.val
      have hd17 : (17 * i.val) / 17 = i.val := Nat.mul_div_right i.val (by omega)
      unfold mainRole; rw [hdiv, hmod]; unfold mainRoleAux
      rw [dite_eq_left (by omega : 17 * i.val < (gridOf m).B), ite_eq_right (by omega),
          ite_eq_left rfl, dite_eq_left (by omega : 17 * i.val < 17 * (m + 1))]
      dsimp only
      rw [ite_eq_right (by omega), dite_eq_left ⟨hq, by rw [hd17]; exact hi, by rw [hd17]; exact i.isLt⟩]
      congr 1; exact Fin.ext hd17
    · simp only [↓reduceIte]
      have hval : ((gridOf m).gapLeft (bendGapOut i)).val =
          (gridOf m).M / 2 + (17 * i.val + 16) * (gridOf m).M := by
        change (17 * i.val + 16) * (gridOf m).M + (gridOf m).M / 2 = _; omega
      have hdiv : ((gridOf m).gapLeft (bendGapOut i)).val / (gridOf m).M = 17 * i.val + 16 := by
        rw [hval, Nat.add_mul_div_right _ _ hMp, Nat.div_eq_of_lt (by omega), zero_add]
      have hmod : ((gridOf m).gapLeft (bendGapOut i)).val % (gridOf m).M = (gridOf m).M / 2 := by
        rw [hval, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
      have hq : (17 * i.val + 16) % 17 = 16 := by
        rw [add_comm, Nat.add_mul_mod_self_left]
      have hd17 : (17 * i.val + 16) / 17 = i.val := by
        rw [add_comm, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (by omega), zero_add]
      unfold mainRole; rw [hdiv, hmod]; unfold mainRoleAux
      rw [dite_eq_left (by omega : 17 * i.val + 16 < (gridOf m).B), ite_eq_right (by omega),
          ite_eq_left rfl, dite_eq_left (by omega : 17 * i.val + 16 < 17 * (m + 1))]
      dsimp only
      rw [ite_eq_right (by omega), dite_eq_right (by omega), dite_eq_left ⟨hq, by rw [hd17]; exact hi, by rw [hd17]; exact i.isLt⟩]
      congr 1; exact Fin.ext hd17

theorem mainRole_plain_of_mod_ne (p : Fin (gridOf m).P)
    (h0 : p.val % (gridOf m).M ≠ 0) (h2 : p.val % (gridOf m).M ≠ (gridOf m).M / 2) :
    mainRole p = .plain := by
  unfold mainRole mainRoleAux
  split_ifs <;> rfl

end Layout

section Reserved

variable {m : ℕ}


/-- Index set of the `16 * m` altered special norm caps:
    for each `(i, b)`: `Sum.inl c` (`c : Fin 6`) is `(markSite i b (changeMark c), l = 1)`,
    and `Sum.inr t` (`t : Bool`) is `(markSite i b 3, l = if t then 2 else 1)`. -/
abbrev SpecIdx (m : ℕ) := (Fin (m + 1) × Bool) × (Fin 6 ⊕ Bool)

def specSiteLap (idx : SpecIdx m) : Fin (gridOf m).B × Fin (gridOf m).K :=
  have hK := (gridOf m).K_ge
  match idx.2 with
  | .inl c => (markSite idx.1.1 idx.1.2 (changeMark c), ⟨1, by omega⟩)
  | .inr t => (markSite idx.1.1 idx.1.2 ⟨3, by omega⟩, ⟨if t then 2 else 1, by cases t <;> (simp; omega)⟩)

theorem specSiteLap_inj : Injective (specSiteLap (m := m)) := by
  intro x y h
  rcases x with ⟨⟨i₁, b₁⟩, c₁ | t₁⟩ <;> rcases y with ⟨⟨i₂, b₂⟩, c₂ | t₂⟩
  · simp only [specSiteLap, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, ha⟩ := markSite_inj h.1
    rw [changeMark_inj ha]
  · simp only [specSiteLap, Prod.mk.injEq] at h
    obtain ⟨_, _, ha⟩ := markSite_inj h.1
    exact (changeMark_ne_three c₁ (congrArg Fin.val ha)).elim
  · simp only [specSiteLap, Prod.mk.injEq] at h
    obtain ⟨_, _, ha⟩ := markSite_inj h.1
    exact (changeMark_ne_three c₂ (congrArg Fin.val ha).symm).elim
  · simp only [specSiteLap, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, _⟩ := markSite_inj h.1
    have ht := congrArg Fin.val h.2
    cases t₁ <;> cases t₂ <;> simp_all

variable [NeZero m]

def specAxis (pg : PerturbedGrid (gridOf m)) (idx : SpecIdx m) : E m :=
  let sl := specSiteLap idx
  pg.lapDir sl.1 sl.2

theorem specAxes (pg : PerturbedGrid (gridOf m)) : Axes (specAxis pg) := by
  refine ⟨fun idx => ?_, fun idx₁ idx₂ hne => ?_⟩
  · have hsq : ‖specAxis pg idx‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq]; exact left2_norm_sq _
    nlinarith [norm_nonneg (specAxis pg idx)]
  · have hsl : specSiteLap idx₂ ≠ specSiteLap idx₁ := fun h => hne (specSiteLap_inj h).symm
    have hnp := (pg.nonparallel_all (m := m)).2.2 (specSiteLap idx₂).1 (specSiteLap idx₂).2
      (specSiteLap idx₁).1 (specSiteLap idx₁).2 hsl
    intro hmem
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp hmem
    have hnorm : |r| = 1 := by
      have h1 : ‖specAxis pg idx₁‖ = 1 := by
        have hsq : ‖specAxis pg idx₁‖ ^ 2 = 1 := by
          rw [← real_inner_self_eq_norm_sq]; exact left2_norm_sq _
        nlinarith [norm_nonneg (specAxis pg idx₁)]
      have h2 : ‖specAxis pg idx₂‖ = 1 := by
        have hsq : ‖specAxis pg idx₂‖ ^ 2 = 1 := by
          rw [← real_inner_self_eq_norm_sq]; exact left2_norm_sq _
        nlinarith [norm_nonneg (specAxis pg idx₂)]
      simpa only [norm_smul, Real.norm_eq_abs, h1, h2, mul_one] using congrArg norm hr
    dsimp only [specAxis] at hr
    rcases eq_or_eq_neg_of_abs_eq hnorm with rfl | rfl
    · rw [one_smul] at hr; exact hnp.1 hr.symm
    · rw [neg_one_smul] at hr; exact hnp.2 hr.symm

theorem reserve_special_axes (pg : PerturbedGrid (gridOf m)) :
    ∃ r : ℝ, 0 < r ∧ Separated r (specAxis pg) ∧
      (∀ p : Fin (gridOf m).P, Outside r (specAxis pg) (pg.mainDir p)) ∧
      (∀ (s : Fin (gridOf m).B) (l : Fin (gridOf m).K),
        (∀ idx : SpecIdx m, specSiteLap idx ≠ (s, l)) →
        Outside r (specAxis pg) (pg.lapDir s l)) := by
  let g := gridOf m
  let Bmain : Set (E m) := range (pg.mainDir (m := m))
  let Blap : Set (E m) := (fun p : Fin g.B × Fin g.K => pg.lapDir p.1 p.2) ''
    {p | ∀ idx : SpecIdx m, specSiteLap idx ≠ p}
  let B : Set (E m) := Bmain ∪ Blap
  have hfin : B.Finite := (Set.finite_range _).union ((Set.toFinite _).image _)
  have havoid : ∀ x ∈ B, ∀ idx : SpecIdx m, x ∉ Submodule.span ℝ {specAxis pg idx} := by
    intro x hx idx hmem
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp hmem
    have hax1 : ‖specAxis pg idx‖ = 1 := by
      have hsq : ‖specAxis pg idx‖ ^ 2 = 1 := by
        rw [← real_inner_self_eq_norm_sq]; exact left2_norm_sq _
      nlinarith [norm_nonneg (specAxis pg idx)]
    rcases hx with ⟨p, rfl⟩ | ⟨⟨s, l⟩, hsl, rfl⟩
    · have hx1 : ‖pg.mainDir (m := m) p‖ = 1 := by
        have hsq : ‖pg.mainDir (m := m) p‖ ^ 2 = 1 := by
          rw [← real_inner_self_eq_norm_sq]; exact left2_norm_sq _
        nlinarith [norm_nonneg (pg.mainDir (m := m) p)]
      have hnorm : |r| = 1 := by
        simpa only [norm_smul, Real.norm_eq_abs, hax1, hx1, mul_one] using congrArg norm hr
      have hnp := (pg.nonparallel_all (m := m)).2.1 (specSiteLap idx).1 (specSiteLap idx).2 p
      dsimp only [specAxis] at hr
      rcases eq_or_eq_neg_of_abs_eq hnorm with rfl | rfl
      · rw [one_smul] at hr; exact hnp.1 hr
      · rw [neg_one_smul] at hr; exact hnp.2 (by rw [← hr, neg_neg])
    · have hx1 : ‖pg.lapDir (m := m) s l‖ = 1 := by
        have hsq : ‖pg.lapDir (m := m) s l‖ ^ 2 = 1 := by
          rw [← real_inner_self_eq_norm_sq]; exact left2_norm_sq _
        nlinarith [norm_nonneg (pg.lapDir (m := m) s l)]
      have hnorm : |r| = 1 := by
        simpa only [norm_smul, Real.norm_eq_abs, hax1, hx1, mul_one] using congrArg norm hr
      have hnp := (pg.nonparallel_all (m := m)).2.2 s l (specSiteLap idx).1 (specSiteLap idx).2
        (Ne.symm (hsl idx))
      dsimp only [specAxis] at hr
      rcases eq_or_eq_neg_of_abs_eq hnorm with rfl | rfl
      · rw [one_smul] at hr; exact hnp.1 hr.symm
      · rw [neg_one_smul] at hr; exact hnp.2 hr.symm
  obtain ⟨r, hr, hsep, hout⟩ := reserve (specAxes pg) hfin havoid
  exact ⟨r, hr, hsep,
    fun p => hout _ (Or.inl ⟨p, rfl⟩),
    fun s l hsl => hout _ (Or.inr ⟨(s, l), hsl, rfl⟩)⟩

end Reserved


/-! ### 4. Cyclic Vertex Set `Vert`, `step`, `Labels`, `Wall`, `activeSlot`, `planarSign` -/

section CycleSkeleton

variable {m : ℕ}

def slotCount (N_lap : Fin (m + 1) × Bool × Fin 7 → ℕ) (p : Fin (gridOf m).P) : ℕ :=
  match mainRole p with
  | .mark i b a => N_lap (i, b, a) * (gridOf m).K + 1
  | .pflip _ => 2
  | .qbend _ _ _ => 7
  | .sw _ _ => 1
  | .plain => 1

theorem slotCount_pos (N_lap : Fin (m + 1) × Bool × Fin 7 → ℕ) (p : Fin (gridOf m).P) :
    0 < slotCount N_lap p := by
  unfold slotCount
  split <;> omega

abbrev Vert (m : ℕ) (N_lap : Fin (m + 1) × Bool × Fin 7 → ℕ) :=
  (p : Fin (gridOf m).P) × Fin (slotCount N_lap p)

theorem vert_ext {N_lap : Fin (m + 1) × Bool × Fin 7 → ℕ}
    {u v : Vert m N_lap} (hp : u.1 = v.1) (hk : u.2.val = v.2.val) : u = v := by
  rcases u with ⟨p₁, k₁⟩
  rcases v with ⟨p₂, k₂⟩
  dsimp only at hp hk
  subst hp
  exact congrArg (Sigma.mk p₁) (Fin.ext hk)

instance instNonemptyVert (N_lap : Fin (m + 1) × Bool × Fin 7 → ℕ) : Nonempty (Vert m N_lap) :=
  ⟨⟨⟨0, by have := (gridOf m).P_ge; omega⟩, ⟨0, slotCount_pos N_lap _⟩⟩⟩

def stepFun (N_lap : Fin (m + 1) × Bool × Fin 7 → ℕ) (v : Vert m N_lap) : Vert m N_lap :=
  if h : v.2.val + 1 < slotCount N_lap v.1 then
    ⟨v.1, ⟨v.2.val + 1, h⟩⟩
  else
    ⟨(gridOf m).mainNext v.1, ⟨0, slotCount_pos N_lap _⟩⟩

def stepPrevFun (N_lap : Fin (m + 1) × Bool × Fin 7 → ℕ) (v : Vert m N_lap) : Vert m N_lap :=
  if h : 0 < v.2.val then
    ⟨v.1, ⟨v.2.val - 1, by omega⟩⟩
  else
    let p' := (gridOf m).mainPrev v.1
    ⟨p', ⟨slotCount N_lap p' - 1, Nat.sub_lt (slotCount_pos N_lap p') Nat.one_pos⟩⟩

private theorem mainNext_mainPrev (g : GridParams) (p : Fin g.P) : g.mainNext (g.mainPrev p) = p := by
  apply Fin.ext; have hP := g.P_ge
  by_cases hp : p.val = 0
  · change ((p.val + g.P - 1) % g.P + 1) % g.P = p.val
    have h1 : g.P - 1 < g.P := by omega
    have h2 : 1 ≤ g.P := by omega
    rw [hp, zero_add, Nat.mod_eq_of_lt h1, Nat.sub_add_cancel h2, Nat.mod_self]
  · change ((p.val + g.P - 1) % g.P + 1) % g.P = p.val
    have hlt : p.val - 1 < g.P := by omega
    have hge : 1 ≤ p.val := by omega
    rw [show p.val + g.P - 1 = (p.val - 1) + g.P by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt hlt, Nat.sub_add_cancel hge, Nat.mod_eq_of_lt p.isLt]

private theorem mainPrev_mainNext (g : GridParams) (p : Fin g.P) : g.mainPrev (g.mainNext p) = p := by
  apply Fin.ext; have hP := g.P_ge
  by_cases hp : p.val + 1 < g.P
  · change ((p.val + 1) % g.P + g.P - 1) % g.P = p.val
    rw [Nat.mod_eq_of_lt hp, show p.val + 1 + g.P - 1 = p.val + g.P by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt p.isLt]
  · change ((p.val + 1) % g.P + g.P - 1) % g.P = p.val
    have hlast : p.val = g.P - 1 := by omega
    have h1 : g.P - 1 < g.P := by omega
    have h2 : 1 ≤ g.P := by omega
    rw [hlast, Nat.sub_add_cancel h2, Nat.mod_self, zero_add, Nat.mod_eq_of_lt h1]

def stepPerm (N_lap : Fin (m + 1) × Bool × Fin 7 → ℕ) : Equiv.Perm (Vert m N_lap) where
  toFun := stepFun N_lap
  invFun := stepPrevFun N_lap
  left_inv v := by
    dsimp only [stepFun]
    split_ifs with h1
    · dsimp only [stepPrevFun]
      rw [dite_eq_left (by omega : 0 < v.2.val + 1)]
      exact vert_ext rfl (by simp)
    · dsimp only [stepPrevFun]
      rw [dite_eq_right (by omega : ¬ 0 < 0)]
      have hpn := mainPrev_mainNext (gridOf m) v.1
      have hk : v.2.val = slotCount N_lap v.1 - 1 := by omega
      exact vert_ext hpn (by dsimp only; rw [hpn]; omega)
  right_inv v := by
    dsimp only [stepPrevFun]
    split_ifs with h1
    · dsimp only [stepFun]
      rw [dite_eq_left (by have := v.2.isLt; omega : v.2.val - 1 + 1 < slotCount N_lap v.1)]
      exact vert_ext rfl (by simp; omega)
    · dsimp only [stepFun]
      have hpos := slotCount_pos N_lap ((gridOf m).mainPrev v.1)
      rw [dite_eq_right (by omega : ¬ (slotCount N_lap ((gridOf m).mainPrev v.1) - 1 + 1 <
        slotCount N_lap ((gridOf m).mainPrev v.1)))]
      have hnp := mainNext_mainPrev (gridOf m) v.1
      exact vert_ext hnp (by dsimp only; omega)

/-- Total lexicographic rank of vertex `v` starting from `⟨0, 0⟩`. -/
def vertRank (N_lap : Fin (m + 1) × Bool × Fin 7 → ℕ) (v : Vert m N_lap) : ℕ :=
  (∑ p ∈ (Finset.univ : Finset (Fin (gridOf m).P)).filter (fun q => q.val < v.1.val),
    slotCount N_lap p) + v.2.val

theorem stepPerm_pow_zero (N_lap : Fin (m + 1) × Bool × Fin 7 → ℕ) (v : Vert m N_lap) :
    ((stepPerm N_lap) ^ vertRank N_lap v)
      ⟨⟨0, by have := (gridOf m).P_ge; omega⟩, ⟨0, slotCount_pos N_lap _⟩⟩ = v := by
  have hP := (gridOf m).P_ge
  let v0 : Vert m N_lap := ⟨⟨0, by omega⟩, ⟨0, slotCount_pos N_lap _⟩⟩
  have hinner : ∀ (p : Fin (gridOf m).P) (t : ℕ) (ht : t < slotCount N_lap p),
      ((stepPerm N_lap) ^ t) ⟨p, ⟨0, slotCount_pos N_lap _⟩⟩ = ⟨p, ⟨t, ht⟩⟩ := by
    intro p t
    induction t with
    | zero => intro _; rfl
    | succ k ihk =>
      intro hk
      rw [pow_succ', Equiv.Perm.mul_apply, ihk (by omega)]
      change stepFun N_lap ⟨p, ⟨k, by omega⟩⟩ = _
      unfold stepFun; rw [dite_eq_left hk]
  have hbase : ∀ (n : ℕ) (hn : n < (gridOf m).P),
      ((stepPerm N_lap) ^ (∑ q ∈ (Finset.univ : Finset (Fin (gridOf m).P)).filter (fun q => q.val < n),
        slotCount N_lap q)) v0 = ⟨⟨n, hn⟩, ⟨0, slotCount_pos N_lap _⟩⟩ := by
    intro n
    induction n with
    | zero =>
      intro hn
      have hemp : (Finset.univ : Finset (Fin (gridOf m).P)).filter (fun q => q.val < 0) = ∅ := by
        ext q; simp
      rw [hemp, Finset.sum_empty, pow_zero]; rfl
    | succ r ih =>
      intro hr
      let pr : Fin (gridOf m).P := ⟨r, by omega⟩
      have hsplit : (Finset.univ : Finset (Fin (gridOf m).P)).filter (fun q => q.val < r + 1) =
          insert pr ((Finset.univ : Finset (Fin (gridOf m).P)).filter (fun q => q.val < r)) := by
        ext q; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff, pr]; omega
      have hnot : pr ∉ (Finset.univ : Finset (Fin (gridOf m).P)).filter (fun q => q.val < r) := by simp [pr]
      rw [hsplit, Finset.sum_insert hnot, pow_add, Equiv.Perm.mul_apply, ih (by omega)]
      have hsc := slotCount_pos N_lap pr
      have hpow : (stepPerm N_lap) ^ slotCount N_lap pr =
          stepPerm N_lap * (stepPerm N_lap) ^ (slotCount N_lap pr - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel hsc]
      rw [hpow, Equiv.Perm.mul_apply, hinner pr (slotCount N_lap pr - 1) (by omega)]
      change stepFun N_lap ⟨pr, ⟨slotCount N_lap pr - 1, _⟩⟩ = _
      unfold stepFun
      rw [dite_eq_right (by omega : ¬ (slotCount N_lap pr - 1 + 1 < slotCount N_lap pr))]
      have hnxt : (gridOf m).mainNext pr = ⟨r + 1, hr⟩ := by
        apply Fin.ext; change (r + 1) % (gridOf m).P = r + 1; exact Nat.mod_eq_of_lt hr
      exact vert_ext hnxt rfl
  unfold vertRank
  rw [add_comm, pow_add, Equiv.Perm.mul_apply, hbase v.1.val v.1.isLt, hinner v.1 v.2.val v.2.isLt]

theorem stepPerm_isCycleOn (N_lap : Fin (m + 1) × Bool × Fin 7 → ℕ) :
    (stepPerm N_lap).IsCycleOn (↑(Finset.univ : Finset (Vert m N_lap))) := by
  have hP := (gridOf m).P_ge
  let v0 : Vert m N_lap := ⟨⟨0, by omega⟩, ⟨0, slotCount_pos N_lap _⟩⟩
  refine ⟨by simpa only [Finset.coe_univ] using (stepPerm N_lap).bijective.bijOn_univ,
    fun x _ y _ => ?_⟩
  have hx : ((stepPerm N_lap) ^ (vertRank N_lap x : ℤ)) v0 = x := by
    rw [zpow_natCast]; exact stepPerm_pow_zero N_lap x
  have hy : ((stepPerm N_lap) ^ (vertRank N_lap y : ℤ)) v0 = y := by
    rw [zpow_natCast]; exact stepPerm_pow_zero N_lap y
  refine ⟨(vertRank N_lap y : ℤ) - (vertRank N_lap x : ℤ), ?_⟩
  calc ((stepPerm N_lap) ^ ((vertRank N_lap y : ℤ) - (vertRank N_lap x : ℤ))) x
      = ((stepPerm N_lap) ^ ((vertRank N_lap y : ℤ) - (vertRank N_lap x : ℤ)))
          (((stepPerm N_lap) ^ (vertRank N_lap x : ℤ)) v0) := by rw [hx]
    _ = ((stepPerm N_lap) ^ (vertRank N_lap y : ℤ)) v0 := by
          rw [← Equiv.Perm.mul_apply, ← zpow_add, sub_add_cancel]
    _ = y := hy

/-- Switch interval indicator: `true` on outgoing edges inside block `i` (`17*i+1 .. 17*i+9`),
    and for `i = 0` also inside the extra planar switch block `m` (`17*m+1 .. 17*m+9`). -/
def inSwitchInterval (i : Fin m) (p : Fin (gridOf m).P) : Bool :=
  decide (((17 * i.val + 1) * (gridOf m).M ≤ p.val ∧ p.val < (17 * i.val + 9) * (gridOf m).M) ∨
    (i.val = 0 ∧ (17 * m + 1) * (gridOf m).M ≤ p.val ∧ p.val < (17 * m + 9) * (gridOf m).M))

/-- Edge-slot label assignment `Vert × K m → Circular.J m`. -/
def labelOf (N_lap : Fin (m + 1) × Bool × Fin 7 → ℕ) (vk : Vert m N_lap × K m) : Circular.J m :=
  (vk.2, !inSwitchInterval vk.2 vk.1.1)

/-- Uninterrupted-interval assignment `Vert × K m → Fin (m + 1) × Bool` (`2(m + 1)` intervals). -/
def ivOf (N_lap : Fin (m + 1) × Bool × Fin 7 → ℕ) (vk : Vert m N_lap × K m) : Fin (m + 1) × Bool :=
  if _hk : vk.2.val = 0 then
    if (17 * 0 + 1) * (gridOf m).M ≤ vk.1.1.val ∧ vk.1.1.val < (17 * 0 + 9) * (gridOf m).M then
      (⟨0, Nat.succ_pos m⟩, false)
    else if (17 * 0 + 9) * (gridOf m).M ≤ vk.1.1.val ∧ vk.1.1.val < (17 * m + 1) * (gridOf m).M then
      (⟨0, Nat.succ_pos m⟩, true)
    else if (17 * m + 1) * (gridOf m).M ≤ vk.1.1.val ∧ vk.1.1.val < (17 * m + 9) * (gridOf m).M then
      (⟨m, Nat.lt_succ_self m⟩, false)
    else
      (⟨m, Nat.lt_succ_self m⟩, true)
  else
    (⟨vk.2.val, Nat.lt_succ_of_lt vk.2.isLt⟩, !inSwitchInterval vk.2 vk.1.1)

theorem ivOf_surjective [NeZero m] (N_lap : Fin (m + 1) × Bool × Fin 7 → ℕ) :
    Surjective (ivOf N_lap) := by
  have hM := (gridOf m).M_pos
  have hm_pos : 0 < m := NeZero.pos m
  rintro ⟨j, b⟩
  by_cases hj0 : j.val = 0
  · have hj_eq : j = ⟨0, Nat.succ_pos m⟩ := Fin.ext hj0; subst hj_eq
    cases b
    · refine ⟨(⟨(gridOf m).siteIdx (swSite ⟨0, Nat.succ_pos m⟩ false), ⟨0, slotCount_pos N_lap _⟩⟩,
        ⟨0, hm_pos⟩), ?_⟩
      unfold ivOf
      have h1 : (17 * 0 + 1) * (gridOf m).M ≤ ((gridOf m).siteIdx (swSite ⟨0, Nat.succ_pos m⟩ false)).val := le_rfl
      have h2 : ((gridOf m).siteIdx (swSite ⟨0, Nat.succ_pos m⟩ false)).val < (17 * 0 + 9) * (gridOf m).M := by
        change 1 * (gridOf m).M < 9 * (gridOf m).M; exact Nat.mul_lt_mul_of_pos_right (by omega) hM
      dsimp only [Nat.mul_zero, zero_add] at h1 h2 ⊢
      rw [dite_eq_left rfl, ite_eq_left ⟨h1, h2⟩]
    · refine ⟨(⟨(gridOf m).siteIdx (swSite ⟨0, Nat.succ_pos m⟩ true), ⟨0, slotCount_pos N_lap _⟩⟩,
        ⟨0, hm_pos⟩), ?_⟩
      unfold ivOf
      have h0 : ¬ (((gridOf m).siteIdx (swSite ⟨0, Nat.succ_pos m⟩ true)).val < (17 * 0 + 9) * (gridOf m).M) := by
        change ¬ (9 * (gridOf m).M < 9 * (gridOf m).M); omega
      have h1 : (17 * 0 + 9) * (gridOf m).M ≤ ((gridOf m).siteIdx (swSite ⟨0, Nat.succ_pos m⟩ true)).val := le_rfl
      have h2 : ((gridOf m).siteIdx (swSite ⟨0, Nat.succ_pos m⟩ true)).val < (17 * m + 1) * (gridOf m).M := by
        change 9 * (gridOf m).M < (17 * m + 1) * (gridOf m).M
        exact Nat.mul_lt_mul_of_pos_right (by omega) hM
      dsimp only [Nat.mul_zero, zero_add] at h0 h1 h2 ⊢
      rw [dite_eq_left rfl, ite_eq_right (fun h => h0 h.2), ite_eq_left ⟨h1, h2⟩]
  · by_cases hjm : j.val = m
    · have hj_eq : j = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext hjm; subst hj_eq
      cases b
      · refine ⟨(⟨(gridOf m).siteIdx (swSite ⟨m, Nat.lt_succ_self m⟩ false), ⟨0, slotCount_pos N_lap _⟩⟩,
          ⟨0, hm_pos⟩), ?_⟩
        unfold ivOf
        have h1 : ¬ (((gridOf m).siteIdx (swSite ⟨m, Nat.lt_succ_self m⟩ false)).val < (17 * 0 + 9) * (gridOf m).M) := by
          change ¬ ((17 * m + 1) * (gridOf m).M < 9 * (gridOf m).M)
          have := Nat.mul_lt_mul_of_pos_right (show 9 < 17 * m + 1 by omega) hM; omega
        have h2 : ¬ (((gridOf m).siteIdx (swSite ⟨m, Nat.lt_succ_self m⟩ false)).val < (17 * m + 1) * (gridOf m).M) := by
          change ¬ ((17 * m + 1) * (gridOf m).M < (17 * m + 1) * (gridOf m).M); omega
        have h3 : (17 * m + 1) * (gridOf m).M ≤ ((gridOf m).siteIdx (swSite ⟨m, Nat.lt_succ_self m⟩ false)).val := le_rfl
        have h4 : ((gridOf m).siteIdx (swSite ⟨m, Nat.lt_succ_self m⟩ false)).val < (17 * m + 9) * (gridOf m).M := by
          change (17 * m + 1) * (gridOf m).M < (17 * m + 9) * (gridOf m).M
          exact Nat.mul_lt_mul_of_pos_right (by omega) hM
        rw [dite_eq_left rfl, ite_eq_right (fun h => h1 h.2), ite_eq_right (fun h => h2 h.2), ite_eq_left ⟨h3, h4⟩]
      · refine ⟨(⟨(gridOf m).siteIdx (swSite ⟨m, Nat.lt_succ_self m⟩ true), ⟨0, slotCount_pos N_lap _⟩⟩,
          ⟨0, hm_pos⟩), ?_⟩
        unfold ivOf
        have h1 : ¬ (((gridOf m).siteIdx (swSite ⟨m, Nat.lt_succ_self m⟩ true)).val < (17 * 0 + 9) * (gridOf m).M) := by
          change ¬ ((17 * m + 9) * (gridOf m).M < 9 * (gridOf m).M)
          have := Nat.mul_lt_mul_of_pos_right (show 9 < 17 * m + 9 by omega) hM; omega
        have h2 : ¬ (((gridOf m).siteIdx (swSite ⟨m, Nat.lt_succ_self m⟩ true)).val < (17 * m + 1) * (gridOf m).M) := by
          change ¬ ((17 * m + 9) * (gridOf m).M < (17 * m + 1) * (gridOf m).M)
          have := Nat.mul_lt_mul_of_pos_right (show 17 * m + 1 < 17 * m + 9 by omega) hM; omega
        have h3 : ¬ (((gridOf m).siteIdx (swSite ⟨m, Nat.lt_succ_self m⟩ true)).val < (17 * m + 9) * (gridOf m).M) := by
          change ¬ ((17 * m + 9) * (gridOf m).M < (17 * m + 9) * (gridOf m).M); omega
        rw [dite_eq_left rfl, ite_eq_right (fun h => h1 h.2), ite_eq_right (fun h => h2 h.2), ite_eq_right (fun h => h3 h.2)]
    · have hjlt : j.val < m := by have := j.isLt; omega
      let i : Fin m := ⟨j.val, hjlt⟩
      cases b
      · refine ⟨(⟨(gridOf m).siteIdx (swSite j false), ⟨0, slotCount_pos N_lap _⟩⟩, i), ?_⟩
        unfold ivOf inSwitchInterval
        have h1 : (17 * i.val + 1) * (gridOf m).M ≤ ((gridOf m).siteIdx (swSite j false)).val := le_rfl
        have h2 : ((gridOf m).siteIdx (swSite j false)).val < (17 * i.val + 9) * (gridOf m).M := by
          change (17 * j.val + 1) * (gridOf m).M < (17 * j.val + 9) * (gridOf m).M
          exact Nat.mul_lt_mul_of_pos_right (by omega) hM
        simp [i, hj0, h1, h2]
      · refine ⟨(⟨(gridOf m).siteIdx (swSite j true), ⟨0, slotCount_pos N_lap _⟩⟩, i), ?_⟩
        unfold ivOf inSwitchInterval
        have h2 : ¬ (((gridOf m).siteIdx (swSite j true)).val < (17 * i.val + 9) * (gridOf m).M) := by
          change ¬ ((17 * j.val + 9) * (gridOf m).M < (17 * j.val + 9) * (gridOf m).M); omega
        simp [i, hj0, h2]

theorem labels_step (N_lap : Fin (m + 1) × Bool × Fin 7 → ℕ) :
    Assembly.Labels (stepPerm N_lap) (labelOf N_lap) := by
  have hM := (gridOf m).M_pos
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨i, b⟩
    let j : Fin (m + 1) := ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
    cases b
    · refine ⟨(⟨(gridOf m).siteIdx (swSite j false), ⟨0, slotCount_pos N_lap _⟩⟩, i), ?_⟩
      unfold labelOf inSwitchInterval
      have h1 : (17 * i.val + 1) * (gridOf m).M ≤ ((gridOf m).siteIdx (swSite j false)).val := le_rfl
      have h2 : ((gridOf m).siteIdx (swSite j false)).val < (17 * i.val + 9) * (gridOf m).M := by
        change (17 * i.val + 1) * (gridOf m).M < (17 * i.val + 9) * (gridOf m).M
        exact Nat.mul_lt_mul_of_pos_right (by omega) hM
      simp [h1, h2]
    · refine ⟨(⟨(gridOf m).siteIdx (swSite j true), ⟨0, slotCount_pos N_lap _⟩⟩, i), ?_⟩
      unfold labelOf inSwitchInterval
      have h2 : ¬ (((gridOf m).siteIdx (swSite j true)).val < (17 * i.val + 9) * (gridOf m).M) := by
        change ¬ ((17 * i.val + 9) * (gridOf m).M < (17 * i.val + 9) * (gridOf m).M); omega
      have h3 : ¬ (i.val = 0 ∧ (17 * m + 1) * (gridOf m).M ≤ ((gridOf m).siteIdx (swSite j true)).val) := by
        rintro ⟨hi0, hge⟩
        have hlt : (17 * i.val + 9) * (gridOf m).M < (17 * m + 1) * (gridOf m).M :=
          Nat.mul_lt_mul_of_pos_right (by have := i.isLt; omega) hM
        change (17 * m + 1) * (gridOf m).M ≤ (17 * i.val + 9) * (gridOf m).M at hge
        omega
      refine Prod.ext rfl ?_
      dsimp only
      rw [Bool.not_eq_true', decide_eq_false_iff_not]
      rintro (⟨_, hlt⟩ | ⟨hi0, hge, _⟩)
      · exact h2 hlt
      · exact h3 ⟨hi0, hge⟩
  · intro i j k l h
    exact congrArg Prod.fst h
  · intro i
    let j : Fin (m + 1) := ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
    let vA : Vert m N_lap := ⟨(gridOf m).siteIdx (swSite j false), ⟨0, slotCount_pos N_lap _⟩⟩
    refine ⟨vA, ?_⟩
    have hprev : ((stepPerm N_lap).symm vA).1 = (gridOf m).mainPrev ((gridOf m).siteIdx (swSite j false)) := by
      change (stepPrevFun N_lap vA).1 = _
      unfold stepPrevFun; simp [vA]
    have hppos : 0 < ((gridOf m).siteIdx (swSite j false)).val := by
      change 0 < (17 * i.val + 1) * (gridOf m).M; exact Nat.mul_pos (by omega) hM
    have hprev_val : ((gridOf m).mainPrev ((gridOf m).siteIdx (swSite j false))).val =
        (17 * i.val + 1) * (gridOf m).M - 1 :=
      (gridOf m).mainPrev_val_pos hppos
    have h_in_A : inSwitchInterval i vA.1 = true := by
      unfold inSwitchInterval
      have h1 : (17 * i.val + 1) * (gridOf m).M ≤ vA.1.val := le_rfl
      have h2 : vA.1.val < (17 * i.val + 9) * (gridOf m).M := by
        change (17 * i.val + 1) * (gridOf m).M < (17 * i.val + 9) * (gridOf m).M
        exact Nat.mul_lt_mul_of_pos_right (by omega) hM
      simp [h1, h2]
    have h_in_prev : inSwitchInterval i ((stepPerm N_lap).symm vA).1 = false := by
      rw [hprev]
      unfold inSwitchInterval
      rw [hprev_val]
      have hlt : ¬ ((17 * i.val + 1) * (gridOf m).M ≤ (17 * i.val + 1) * (gridOf m).M - 1) := by
        have : 0 < (17 * i.val + 1) * (gridOf m).M := Nat.mul_pos (by omega) hM; omega
      have hlt2 : ¬ ((17 * m + 1) * (gridOf m).M ≤ (17 * i.val + 1) * (gridOf m).M - 1) := by
        have : (17 * i.val + 1) * (gridOf m).M < (17 * m + 1) * (gridOf m).M :=
          Nat.mul_lt_mul_of_pos_right (by have := i.isLt; omega) hM
        omega
      rw [decide_eq_false_iff_not]
      rintro (⟨h1, _⟩ | ⟨_, h1, _⟩)
      · exact hlt h1
      · exact hlt2 h1
    intro heq
    unfold labelOf at heq
    have h2 := congrArg Prod.snd heq
    dsimp only at h2
    rw [h_in_A, h_in_prev] at h2
    exact Bool.false_ne_true h2.symm

/-- Shared wall identifiers: every non-mark vertex and every `C_in`/`C_out` has its own wall,
    while internal lap contacts `1 ≤ k < N_lap * K` share `g.K` flat walls per mark site. -/
inductive Wall (m : ℕ) (N_lap : Fin (m + 1) × Bool × Fin 7 → ℕ) where
  | single (v : Vert m N_lap)
  | lapWall (i : Fin (m + 1)) (b : Bool) (a : Fin 7) (l : Fin (gridOf m).K)
  deriving DecidableEq

instance instFintypeWall (N_lap : Fin (m + 1) × Bool × Fin 7 → ℕ) : Fintype (Wall m N_lap) := by
  let e : Wall m N_lap ≃ Vert m N_lap ⊕ (Fin (m + 1) × Bool × Fin 7 × Fin (gridOf m).K) :=
    { toFun := fun
        | .single v => Sum.inl v
        | .lapWall i b a l => Sum.inr (i, b, a, l)
      invFun := fun
        | Sum.inl v => .single v
        | Sum.inr (i, b, a, l) => .lapWall i b a l
      left_inv := fun w => by cases w <;> rfl
      right_inv := fun x => by rcases x with v | ⟨i, b, a, l⟩ <;> rfl }
  exact Fintype.ofEquiv _ e.symm

def wallOf (N_lap : Fin (m + 1) × Bool × Fin 7 → ℕ) (v : Vert m N_lap) : Wall m N_lap :=
  match mainRole v.1 with
  | .mark i b a =>
    if v.2.val = 0 ∨ v.2.val = N_lap (i, b, a) * (gridOf m).K then .single v
    else .lapWall i b a ⟨v.2.val % (gridOf m).K, Nat.mod_lt _ (by have := (gridOf m).K_ge; omega)⟩
  | _ => .single v

private theorem wallOf_eq_single_imp (N_lap : Fin (m + 1) × Bool × Fin 7 → ℕ)
    {u v : Vert m N_lap} (h : wallOf N_lap u = .single v) : u = v := by
  unfold wallOf at h
  cases hr : mainRole u.1 <;> rw [hr] at h <;> dsimp only at h
  · split_ifs at h
    exact Wall.single.inj h
  · exact Wall.single.inj h
  · exact Wall.single.inj h
  · exact Wall.single.inj h
  · exact Wall.single.inj h

theorem wallOf_step_ne (N_lap : Fin (m + 1) × Bool × Fin 7 → ℕ) (v : Vert m N_lap) :
    wallOf N_lap (stepPerm N_lap v) ≠ wallOf N_lap v := by
  have hK := (gridOf m).K_ge
  have hP := (gridOf m).P_ge
  have hne_v : stepPerm N_lap v ≠ v := by
    intro h
    change stepFun N_lap v = v at h
    unfold stepFun at h
    split_ifs at h with hlt
    · have := congrArg (fun x => x.2.val) h; dsimp only at this; omega
    · have hp : (gridOf m).mainNext v.1 = v.1 := congrArg Sigma.fst h
      have hval := congrArg Fin.val hp
      change (v.1.val + 1) % (gridOf m).P = v.1.val at hval
      by_cases hlt' : v.1.val + 1 < (gridOf m).P
      · rw [Nat.mod_eq_of_lt hlt'] at hval; omega
      · have hlast : v.1.val = (gridOf m).P - 1 := by omega
        have h1 : 1 ≤ (gridOf m).P := by omega
        rw [hlast, Nat.sub_add_cancel h1, Nat.mod_self] at hval; omega
  cases hw : wallOf N_lap v with
  | single u =>
    have huv : v = u := wallOf_eq_single_imp N_lap hw
    subst huv
    intro hs
    exact hne_v (wallOf_eq_single_imp N_lap hs)
  | lapWall i b a l =>
    have hr : mainRole v.1 = .mark i b a := by
      unfold wallOf at hw
      cases hm : mainRole v.1 <;> rw [hm] at hw <;> dsimp only at hw
      · split_ifs at hw
        cases hw; rfl
      · cases hw
      · cases hw
      · cases hw
      · cases hw
    have hv_bounds : v.2.val ≠ 0 ∧ v.2.val ≠ N_lap (i, b, a) * (gridOf m).K ∧
        l.val = v.2.val % (gridOf m).K := by
      unfold wallOf at hw; rw [hr] at hw; dsimp only at hw
      split_ifs at hw with h0
      cases hw; exact ⟨fun h => h0 (Or.inl h), fun h => h0 (Or.inr h), rfl⟩
    have hsc : slotCount N_lap v.1 = N_lap (i, b, a) * (gridOf m).K + 1 := by
      unfold slotCount; rw [hr]
    have hlt : v.2.val + 1 < slotCount N_lap v.1 := by have := v.2.isLt; omega
    have hstep : stepPerm N_lap v = ⟨v.1, ⟨v.2.val + 1, hlt⟩⟩ := by
      change stepFun N_lap v = _; unfold stepFun; rw [dite_eq_left hlt]
    rw [hstep]
    unfold wallOf
    dsimp only
    rw [hr]
    dsimp only
    by_cases hnext : v.2.val + 1 = 0 ∨ v.2.val + 1 = N_lap (i, b, a) * (gridOf m).K
    · rw [ite_eq_left hnext]; intro h; cases h
    · rw [ite_eq_right hnext]
      intro h
      have hmod : (v.2.val + 1) % (gridOf m).K = v.2.val % (gridOf m).K := by
        cases h; exact hv_bounds.2.2
      have hltK := Nat.mod_lt v.2.val (by omega : 0 < (gridOf m).K)
      by_cases hm : v.2.val % (gridOf m).K + 1 < (gridOf m).K
      · rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < (gridOf m).K),
            Nat.mod_eq_of_lt hm] at hmod; omega
      · have heq : v.2.val % (gridOf m).K = (gridOf m).K - 1 := by omega
        have h1 : 1 ≤ (gridOf m).K := by omega
        rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < (gridOf m).K), heq,
            Nat.sub_add_cancel h1, Nat.mod_self] at hmod; omega

/-! ### 5. Closed-Form Active Slot & Planar Sign Table for Exact Identity Holonomy -/

def activeSlotAux [NeZero m] (j rem : ℕ) : Fin m :=
  if h : j < m ∧ 0 < j ∧ (gridOf m).M / 2 + 1 ≤ rem ∧ rem ≤ 16 * (gridOf m).M + (gridOf m).M / 2 then
    ⟨j, h.1⟩
  else ⟨0, NeZero.pos m⟩

/-- Which coordinate `k : Fin m` occupies the planar transverse slot on the main edge leaving `p`. -/
def activeSlot [NeZero m] (p : Fin (gridOf m).P) : Fin m :=
  activeSlotAux (p.val / (17 * (gridOf m).M)) (p.val % (17 * (gridOf m).M))

/-- Sign `∈ {+1, -1}` of the planar transverse vector `W(p, activeSlot p) = planarSign p • (-rot90 (dir p))`
    on the main edge leaving main vertex `p` (before any internal `PlanarFlip`/`QuarterBend` vertices). -/
def planarSign (p : Fin (gridOf m).P) : ℝ :=
  let base : ℝ := if p.val % 2 = 0 then 1 else -1
  if (17 * (m + 1) + 1) * (gridOf m).M + (gridOf m).M / 2 + 1 ≤ p.val then
    base
  else if p.val < 17 * (m + 1) * (gridOf m).M then
    let rem := p.val % (17 * (gridOf m).M)
    if (gridOf m).M ≤ rem ∧ rem ≤ 8 * (gridOf m).M + (gridOf m).M / 2 then base else -base
  else
    -base

theorem planarSign_sq (p : Fin (gridOf m).P) : planarSign p ^ 2 = 1 := by
  unfold planarSign
  dsimp only
  split_ifs <;> norm_num

/-- At every switch site `swSite i false` (`A_i`), incoming sign is `+1`, outgoing sign is `+1`,
    and `activeSlot` is `i` on both incoming and outgoing edges! -/
theorem switch_false_slot_sign [NeZero m] (i : Fin (m + 1)) :
    let pA := (gridOf m).siteIdx (swSite i false)
    activeSlot pA = coordOf i ∧ activeSlot ((gridOf m).mainPrev pA) = coordOf i ∧
    planarSign ((gridOf m).mainPrev pA) = 1 ∧ planarSign pA = 1 := by
  intro pA
  have hM := (gridOf m).M_ge
  have hMp := (gridOf m).M_pos
  have hMeven : (gridOf m).M % 2 = 0 := by change (1024 * ((gridOf m).B + 2)) % 2 = 0; omega
  have hpA_val : pA.val = (17 * i.val + 1) * (gridOf m).M := rfl
  have hpA_pos : 0 < pA.val := by rw [hpA_val]; exact Nat.mul_pos (by omega) hMp
  have hprev_val : ((gridOf m).mainPrev pA).val = (17 * i.val + 1) * (gridOf m).M - 1 := by
    rw [(gridOf m).mainPrev_val_pos hpA_pos, hpA_val]
  have hpA_lt : pA.val < 17 * (m + 1) * (gridOf m).M := by
    rw [hpA_val]; exact Nat.mul_lt_mul_of_pos_right (by omega) hMp
  have hprev_lt : ((gridOf m).mainPrev pA).val < 17 * (m + 1) * (gridOf m).M := by omega
  have hdistA : (17 * i.val + 1) * (gridOf m).M = (gridOf m).M + i.val * (17 * (gridOf m).M) := by ring
  have hdistP : (17 * i.val + 1) * (gridOf m).M - 1 =
      ((gridOf m).M - 1) + i.val * (17 * (gridOf m).M) := by
    rw [hdistA]; omega
  have hdivA : pA.val / (17 * (gridOf m).M) = i.val := by
    rw [hpA_val, hdistA, Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt (by omega), zero_add]
  have hmodA : pA.val % (17 * (gridOf m).M) = (gridOf m).M := by
    rw [hpA_val, hdistA, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
  have hdivP : ((gridOf m).mainPrev pA).val / (17 * (gridOf m).M) = i.val := by
    rw [hprev_val, hdistP, Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt (by omega), zero_add]
  have hmodP : ((gridOf m).mainPrev pA).val % (17 * (gridOf m).M) = (gridOf m).M - 1 := by
    rw [hprev_val, hdistP, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
  have hbig : 17 * (m + 1) * (gridOf m).M < (17 * (m + 1) + 1) * (gridOf m).M + (gridOf m).M / 2 + 1 := by
    have := Nat.mul_lt_mul_of_pos_right (show 17 * (m + 1) < 17 * (m + 1) + 1 by omega) hMp; omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold activeSlot; rw [hdivA, hmodA]; unfold activeSlotAux
    unfold coordOf
    by_cases hltm : i.val < m
    · rw [dite_eq_left hltm]
      by_cases hi : 0 < i.val
      · rw [dite_eq_left ⟨hltm, hi, by omega, by omega⟩]
      · rw [dite_eq_right (by omega)]; exact Fin.ext (by dsimp only; omega)
    · rw [dite_eq_right hltm, dite_eq_right (by omega)]
  · unfold activeSlot; rw [hdivP, hmodP]; unfold activeSlotAux
    unfold coordOf
    by_cases hltm : i.val < m
    · rw [dite_eq_left hltm]
      by_cases hi : 0 < i.val
      · rw [dite_eq_left ⟨hltm, hi, by omega, by omega⟩]
      · rw [dite_eq_right (by omega)]; exact Fin.ext (by dsimp only; omega)
    · rw [dite_eq_right hltm, dite_eq_right (by omega)]
  · unfold planarSign; dsimp only
    rw [ite_eq_right (by omega), ite_eq_left hprev_lt, hmodP, ite_eq_right (by omega)]
    have hodd : ((gridOf m).mainPrev pA).val % 2 = 1 := by
      rw [hprev_val]
      have : ((17 * i.val + 1) * (gridOf m).M) % 2 = 0 := by rw [Nat.mul_mod, hMeven]; simp
      omega
    rw [ite_eq_right (by omega)]; ring
  · unfold planarSign; dsimp only
    rw [ite_eq_right (by omega), ite_eq_left hpA_lt, hmodA, ite_eq_left ⟨le_rfl, by omega⟩]
    have heven : pA.val % 2 = 0 := by rw [hpA_val, Nat.mul_mod, hMeven]; simp
    rw [ite_eq_left heven]

/-- At every switch site `swSite i true` (`B_i`), incoming sign is `+1`, outgoing sign is `-1`,
    and `activeSlot` is `i` on both incoming and outgoing edges! -/
theorem switch_true_slot_sign [NeZero m] (i : Fin (m + 1)) :
    let pB := (gridOf m).siteIdx (swSite i true)
    activeSlot pB = coordOf i ∧ activeSlot ((gridOf m).mainPrev pB) = coordOf i ∧
    planarSign ((gridOf m).mainPrev pB) = 1 ∧ planarSign pB = -1 := by
  intro pB
  have hM := (gridOf m).M_ge
  have hMp := (gridOf m).M_pos
  have hMeven : (gridOf m).M % 2 = 0 := by change (1024 * ((gridOf m).B + 2)) % 2 = 0; omega
  have hpB_val : pB.val = (17 * i.val + 9) * (gridOf m).M := rfl
  have hpB_pos : 0 < pB.val := by rw [hpB_val]; exact Nat.mul_pos (by omega) hMp
  have hprev_val : ((gridOf m).mainPrev pB).val = (17 * i.val + 9) * (gridOf m).M - 1 := by
    rw [(gridOf m).mainPrev_val_pos hpB_pos, hpB_val]
  have hpB_lt : pB.val < 17 * (m + 1) * (gridOf m).M := by
    rw [hpB_val]; exact Nat.mul_lt_mul_of_pos_right (by omega) hMp
  have hprev_lt : ((gridOf m).mainPrev pB).val < 17 * (m + 1) * (gridOf m).M := by omega
  have hdistB : (17 * i.val + 9) * (gridOf m).M = 9 * (gridOf m).M + i.val * (17 * (gridOf m).M) := by ring
  have hdistP : (17 * i.val + 9) * (gridOf m).M - 1 =
      (9 * (gridOf m).M - 1) + i.val * (17 * (gridOf m).M) := by
    rw [hdistB]; omega
  have hdivB : pB.val / (17 * (gridOf m).M) = i.val := by
    rw [hpB_val, hdistB, Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt (by omega), zero_add]
  have hmodB : pB.val % (17 * (gridOf m).M) = 9 * (gridOf m).M := by
    rw [hpB_val, hdistB, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
  have hdivP : ((gridOf m).mainPrev pB).val / (17 * (gridOf m).M) = i.val := by
    rw [hprev_val, hdistP, Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt (by omega), zero_add]
  have hmodP : ((gridOf m).mainPrev pB).val % (17 * (gridOf m).M) = 9 * (gridOf m).M - 1 := by
    rw [hprev_val, hdistP, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
  have hbig : 17 * (m + 1) * (gridOf m).M < (17 * (m + 1) + 1) * (gridOf m).M + (gridOf m).M / 2 + 1 := by
    have := Nat.mul_lt_mul_of_pos_right (show 17 * (m + 1) < 17 * (m + 1) + 1 by omega) hMp; omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold activeSlot; rw [hdivB, hmodB]; unfold activeSlotAux
    unfold coordOf
    by_cases hltm : i.val < m
    · rw [dite_eq_left hltm]
      by_cases hi : 0 < i.val
      · rw [dite_eq_left ⟨hltm, hi, by omega, by omega⟩]
      · rw [dite_eq_right (by omega)]; exact Fin.ext (by dsimp only; omega)
    · rw [dite_eq_right hltm, dite_eq_right (by omega)]
  · unfold activeSlot; rw [hdivP, hmodP]; unfold activeSlotAux
    unfold coordOf
    by_cases hltm : i.val < m
    · rw [dite_eq_left hltm]
      by_cases hi : 0 < i.val
      · rw [dite_eq_left ⟨hltm, hi, by omega, by omega⟩]
      · rw [dite_eq_right (by omega)]; exact Fin.ext (by dsimp only; omega)
    · rw [dite_eq_right hltm, dite_eq_right (by omega)]
  · unfold planarSign; dsimp only
    rw [ite_eq_right (by omega), ite_eq_left hprev_lt, hmodP, ite_eq_right (by omega)]
    have hodd : ((gridOf m).mainPrev pB).val % 2 = 1 := by
      rw [hprev_val]
      have : ((17 * i.val + 9) * (gridOf m).M) % 2 = 0 := by rw [Nat.mul_mod, hMeven]; simp
      omega
    rw [ite_eq_right (by omega)]; ring
  · unfold planarSign; dsimp only
    rw [ite_eq_right (by omega), ite_eq_left hpB_lt, hmodB, ite_eq_right (by omega)]
    have heven : pB.val % 2 = 0 := by rw [hpB_val, Nat.mul_mod, hMeven]; simp
    rw [ite_eq_left heven]


/-- Exact vertex-count parity for `V4.Dual.Vert`: `Fintype.card (Vert m N_lap) % 2 = (m + 1) % 2`! -/
theorem card_Vert_parity (N_lap : Fin (m + 1) × Bool × Fin 7 → ℕ) :
    Fintype.card (Vert m N_lap) % 2 = (m + 1) % 2 := by
  have hP_odd : (gridOf m).P % 2 = 1 := by unfold GridParams.P; omega
  have hK_even : (gridOf m).K % 2 = 0 := by
    unfold GridParams.K; omega
  have hcard : Fintype.card (Vert m N_lap) = ∑ p : Fin (gridOf m).P, slotCount N_lap p := by
    rw [Fintype.card_sigma]; simp
  rw [hcard]
  have hsplit : ∀ p : Fin (gridOf m).P,
      slotCount N_lap p % 2 =
        (1 + if ∃ s : Fin (gridOf m).B, mainRole p = .pflip s then 1 else 0) % 2 := by
    intro p
    unfold slotCount
    cases hr : mainRole p with
    | mark i b a =>
      have hne : ¬ ∃ s : Fin (gridOf m).B, MainRole.mark i b a = .pflip s := by rintro ⟨_, h⟩; cases h
      rw [ite_eq_right hne, add_zero, Nat.add_mod, Nat.mul_mod, hK_even]; simp
    | pflip s =>
      have hex : ∃ s' : Fin (gridOf m).B, MainRole.pflip s = .pflip s' := ⟨s, rfl⟩
      rw [ite_eq_left hex]
    | qbend i hi isOut =>
      have hne : ¬ ∃ s : Fin (gridOf m).B, MainRole.qbend i hi isOut = .pflip s := by rintro ⟨_, h⟩; cases h
      rw [ite_eq_right hne]; simp
    | sw i b =>
      have hne : ¬ ∃ s : Fin (gridOf m).B, MainRole.sw i b = .pflip s := by rintro ⟨_, h⟩; cases h
      rw [ite_eq_right hne]
    | plain =>
      have hne : ¬ ∃ s : Fin (gridOf m).B, MainRole.plain = .pflip s := by rintro ⟨_, h⟩; cases h
      rw [ite_eq_right hne]
  have hsum_mod : (∑ p : Fin (gridOf m).P, slotCount N_lap p) % 2 =
      (∑ p : Fin (gridOf m).P, (1 + if ∃ s : Fin (gridOf m).B, mainRole p = .pflip s then 1 else 0)) % 2 := by
    rw [Finset.sum_nat_mod, Finset.sum_congr rfl (fun p _ => hsplit p), ← Finset.sum_nat_mod]
  rw [hsum_mod, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
  -- Count the `.pflip` main vertices: `flipGapFinal` + `flipGapMid j` (`j : Fin (m + 1)`) = `m + 2`!
  let S_pf : Finset (Fin (gridOf m).P) :=
    insert ((gridOf m).gapLeft flipGapFinal)
      (Finset.univ.image (fun j : Fin (m + 1) => (gridOf m).gapLeft (flipGapMid j)))
  have hfilt : Finset.univ.filter (fun p : Fin (gridOf m).P => ∃ s : Fin (gridOf m).B, mainRole p = .pflip s) = S_pf := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, S_pf, Finset.mem_insert, Finset.mem_image]
    constructor
    · rintro ⟨s, hs⟩
      obtain ⟨hp, rfl | ⟨j, rfl⟩⟩ := (mainRole_pflip_iff p s).mp hs
      · exact Or.inl hp
      · exact Or.inr ⟨j, hp.symm⟩
    · rintro (rfl | ⟨j, rfl⟩)
      · exact ⟨flipGapFinal, (mainRole_pflip_iff _ _).mpr ⟨rfl, Or.inl rfl⟩⟩
      · exact ⟨flipGapMid j, (mainRole_pflip_iff _ _).mpr ⟨rfl, Or.inr ⟨j, rfl⟩⟩⟩
  have hnotmem : (gridOf m).gapLeft flipGapFinal ∉
      Finset.univ.image (fun j : Fin (m + 1) => (gridOf m).gapLeft (flipGapMid j)) := by
    simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
    intro j h
    have hM := (gridOf m).M_pos
    have hv := congrArg Fin.val h
    change (17 * j.val + 8) * (gridOf m).M + (gridOf m).M / 2 =
      (17 * (m + 1) + 1) * (gridOf m).M + (gridOf m).M / 2 at hv
    have hmul : (17 * j.val + 8) * (gridOf m).M = (17 * (m + 1) + 1) * (gridOf m).M := by omega
    have h1 := Nat.eq_of_mul_eq_mul_right hM hmul
    omega
  have hinj : InjOn (fun j : Fin (m + 1) => (gridOf m).gapLeft (flipGapMid j)) (Finset.univ : Finset (Fin (m + 1))) := by
    intro j₁ _ j₂ _ h
    have hM := (gridOf m).M_pos
    have hv := congrArg Fin.val h
    change (17 * j₁.val + 8) * (gridOf m).M + (gridOf m).M / 2 =
      (17 * j₂.val + 8) * (gridOf m).M + (gridOf m).M / 2 at hv
    have hmul : (17 * j₁.val + 8) * (gridOf m).M = (17 * j₂.val + 8) * (gridOf m).M := by omega
    have h1 := Nat.eq_of_mul_eq_mul_right hM hmul
    exact Fin.ext (by omega)
  have hcard_pf : ∑ p : Fin (gridOf m).P,
      (if ∃ s : Fin (gridOf m).B, mainRole p = .pflip s then 1 else 0) = m + 2 := by
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one, hfilt]
    dsimp only [S_pf]
    rw [Finset.card_insert_of_notMem hnotmem, Finset.card_image_of_injOn hinj, Finset.card_univ, Fintype.card_fin]
  rw [hcard_pf]
  omega

end CycleSkeleton



end MinkowskiBilliard.V4.Dual
