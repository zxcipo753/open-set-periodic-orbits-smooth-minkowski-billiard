module

public import MinkowskiBilliardLean.V3.ConvexBridge

/-! Combinatorial site/gap layout, `LapGeom` extraction, `16m` reserved axes via `Caps.reserve`,
    cyclic vertex index `Vert` with `step.IsCycleOn univ`, label assignment `Assembly.Labels`,
    wall partitioning `Wall`, and closed-form active-slot / planar-sign tables for Theorem 1. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
namespace MinkowskiBilliard.V3

open Real Circular Caps Assembly

/-! ### 1. Grid Layout (`B = 17 * m + 2`) and Role Classification -/

def gridOf (m : ℕ) : GridParams := ⟨17 * m + 2, by omega⟩

section Layout

variable {m : ℕ}

def bendGapIn (i : Fin m) : Fin (gridOf m).B :=
  ⟨17 * i.val, by change 17 * i.val < 17 * m + 2; omega⟩

def swSite (i : Fin m) (b : Bool) : Fin (gridOf m).B :=
  ⟨17 * i.val + (if b then 9 else 1), by
    change 17 * i.val + (if b then 9 else 1) < 17 * m + 2
    cases b <;> (simp only [↓reduceIte, Bool.false_eq_true]; omega)⟩

def markSite (i : Fin m) (b : Bool) (a : Fin 7) : Fin (gridOf m).B :=
  ⟨17 * i.val + (if b then 10 else 2) + a.val, by
    change 17 * i.val + (if b then 10 else 2) + a.val < 17 * m + 2
    cases b <;> (simp; omega)⟩

def flipGapMid (i : Fin m) : Fin (gridOf m).B :=
  ⟨17 * i.val + 8, by change 17 * i.val + 8 < 17 * m + 2; omega⟩

def bendGapOut (i : Fin m) : Fin (gridOf m).B :=
  ⟨17 * i.val + 16, by change 17 * i.val + 16 < 17 * m + 2; omega⟩

def flipGapFinal : Fin (gridOf m).B :=
  ⟨17 * m + 1, by change 17 * m + 1 < 17 * m + 2; omega⟩

theorem markSite_inj {i₁ i₂ : Fin m} {b₁ b₂ : Bool} {a₁ a₂ : Fin 7}
    (h : markSite i₁ b₁ a₁ = markSite i₂ b₂ a₂) : i₁ = i₂ ∧ b₁ = b₂ ∧ a₁ = a₂ := by
  have hv := congrArg Fin.val h
  simp only [markSite] at hv
  cases b₁ <;> cases b₂ <;> simp only [↓reduceIte, Bool.false_eq_true] at hv
  · exact ⟨Fin.ext (by omega), rfl, Fin.ext (by omega)⟩
  · omega
  · omega
  · exact ⟨Fin.ext (by omega), rfl, Fin.ext (by omega)⟩

theorem swSite_inj {i₁ i₂ : Fin m} {b₁ b₂ : Bool}
    (h : swSite i₁ b₁ = swSite i₂ b₂) : i₁ = i₂ ∧ b₁ = b₂ := by
  have hv := congrArg Fin.val h
  simp only [swSite] at hv
  cases b₁ <;> cases b₂ <;> simp only [↓reduceIte, Bool.false_eq_true] at hv
  · exact ⟨Fin.ext (by omega), rfl⟩
  · omega
  · omega
  · exact ⟨Fin.ext (by omega), rfl⟩

theorem swSite_ne_markSite (i₁ : Fin m) (b₁ : Bool) (i₂ : Fin m) (b₂ : Bool) (a : Fin 7) :
    swSite i₁ b₁ ≠ markSite i₂ b₂ a := by
  intro h
  have hv := congrArg Fin.val h
  simp only [swSite, markSite] at hv
  cases b₁ <;> cases b₂ <;> simp only [↓reduceIte, Bool.false_eq_true] at hv <;> omega

/-- Role of each main vertex index `p : Fin (gridOf m).P`. -/
inductive MainRole (m : ℕ) where
  | mark (i : Fin m) (b : Bool) (a : Fin 7)
  | sw (i : Fin m) (b : Bool)
  | pflip (s : Fin (gridOf m).B)
  | qbend (i : Fin m) (hi : 0 < i.val) (isOut : Bool)
  | plain
  deriving DecidableEq

/-- Auxiliary decoder taking `(s, r) = (p / M, p % M)` explicitly to avoid dependent `rw` issues. -/
def mainRoleAux (m s r : ℕ) : MainRole m :=
  if hs : s < (gridOf m).B then
    if r = 0 then
      if hlt : s < 17 * m then
        let i : Fin m := ⟨s / 17, by omega⟩
        let q := s % 17
        if q = 1 then .sw i false
        else if q = 9 then .sw i true
        else if h2 : 2 ≤ q ∧ q < 9 then .mark i false ⟨q - 2, by omega⟩
        else if h10 : 10 ≤ q ∧ q < 17 then .mark i true ⟨q - 10, by omega⟩
        else .plain
      else .plain
    else if r = (gridOf m).M / 2 then
      if hlt : s < 17 * m then
        let i : Fin m := ⟨s / 17, by omega⟩
        let q := s % 17
        if q = 8 then .pflip ⟨s, hs⟩
        else if h0 : q = 0 ∧ 0 < i.val then .qbend i h0.2 false
        else if h16 : q = 16 ∧ 0 < i.val then .qbend i h16.2 true
        else .plain
      else if s = 17 * m + 1 then .pflip ⟨s, hs⟩
      else .plain
    else .plain
  else .plain

/-- Decode the role of `p : Fin (gridOf m).P` cleanly from `p / M` and `p % M`. -/
def mainRole (p : Fin (gridOf m).P) : MainRole m :=
  mainRoleAux m (p.val / (gridOf m).M) (p.val % (gridOf m).M)

theorem mainRole_markSite (i : Fin m) (b : Bool) (a : Fin 7) :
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
  have hlt17 : (markSite i b a).val < 17 * m := by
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

theorem mainRole_swSite (i : Fin m) (b : Bool) :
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
  have hlt17 : (swSite i b).val < 17 * m := by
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

theorem mainRole_eq_mark_iff (p : Fin (gridOf m).P) (i : Fin m) (b : Bool) (a : Fin 7) :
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

theorem mainRole_eq_sw_iff (p : Fin (gridOf m).P) (i : Fin m) (b : Bool) :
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
      p = (gridOf m).gapLeft s ∧ (s = flipGapFinal ∨ ∃ i : Fin m, s = flipGapMid i) := by
  have hM := (gridOf m).M_ge
  have hMp := (gridOf m).M_pos
  have hB : (gridOf m).B = 17 * m + 2 := rfl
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
          (gridOf m).M / 2 + (17 * m + 1) * (gridOf m).M := by
        change (17 * m + 1) * (gridOf m).M + (gridOf m).M / 2 = _; omega
      have hdiv : ((gridOf m).gapLeft (flipGapFinal (m := m))).val / (gridOf m).M = 17 * m + 1 := by
        rw [hval, Nat.add_mul_div_right _ _ hMp, Nat.div_eq_of_lt (by omega), zero_add]
      have hmod : ((gridOf m).gapLeft (flipGapFinal (m := m))).val % (gridOf m).M = (gridOf m).M / 2 := by
        rw [hval, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
      unfold mainRole; rw [hdiv, hmod]; unfold mainRoleAux
      rw [dite_eq_left (by omega : 17 * m + 1 < (gridOf m).B), ite_eq_right (by omega),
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
          ite_eq_left rfl, dite_eq_left (by omega : 17 * i.val + 8 < 17 * m)]
      dsimp only; rw [ite_eq_left hq]; rfl

theorem mainRole_qbend_iff (p : Fin (gridOf m).P) (i : Fin m) (hi : 0 < i.val) (isOut : Bool) :
    mainRole p = .qbend i hi isOut ↔
      p = (gridOf m).gapLeft (if isOut then bendGapOut i else bendGapIn i) := by
  have hM := (gridOf m).M_ge
  have hMp := (gridOf m).M_pos
  have hB : (gridOf m).B = 17 * m + 2 := rfl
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
          ite_eq_left rfl, dite_eq_left (by omega : 17 * i.val < 17 * m)]
      dsimp only
      rw [ite_eq_right (by omega), dite_eq_left ⟨hq, by rw [hd17]; exact hi⟩]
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
          ite_eq_left rfl, dite_eq_left (by omega : 17 * i.val + 16 < 17 * m)]
      dsimp only
      rw [ite_eq_right (by omega), dite_eq_right (by omega), dite_eq_left ⟨hq, by rw [hd17]; exact hi⟩]
      congr 1; exact Fin.ext hd17

theorem mainRole_plain_of_mod_ne (p : Fin (gridOf m).P)
    (h0 : p.val % (gridOf m).M ≠ 0) (h2 : p.val % (gridOf m).M ≠ (gridOf m).M / 2) :
    mainRole p = .plain := by
  unfold mainRole mainRoleAux
  split_ifs <;> rfl

end Layout

/-! ### 2. `PerturbedGrid` Chord, Bisector, Switch Ray, and `LapGeom` Extraction -/

section GridGeom

variable {m : ℕ} [NeZero m] {g : GridParams} (pg : PerturbedGrid g)

def PerturbedGrid.mainStepAng (pg : PerturbedGrid g) (p : Fin g.P) : ℝ :=
  (if p.val + 1 < g.P then pg.mainAng (g.mainNext p) else pg.mainAng (g.mainNext p) + 2 * π) -
    pg.mainAng p

def PerturbedGrid.lapStepAng (pg : PerturbedGrid g) (s : Fin g.B) (l : Fin g.K) : ℝ :=
  (if l.val + 1 < g.K then pg.lapAng s (g.lapNext l) else pg.lapAng s (g.lapNext l) + 2 * π) -
    pg.lapAng s l

def PerturbedGrid.mainDirAng (pg : PerturbedGrid g) (p : Fin g.P) : ℝ :=
  (pg.mainAng p + (if p.val + 1 < g.P then pg.mainAng (g.mainNext p)
    else pg.mainAng (g.mainNext p) + 2 * π)) / 2

def PerturbedGrid.lapDirAng (pg : PerturbedGrid g) (s : Fin g.B) (l : Fin g.K) : ℝ :=
  (pg.lapAng s l + (if l.val + 1 < g.K then pg.lapAng s (g.lapNext l)
    else pg.lapAng s (g.lapNext l) + 2 * π)) / 2

theorem PerturbedGrid.PK_unit (_ : PerturbedGrid g) :
    (g.P : ℝ) * (g.K : ℝ) * g.unit = 2 * π := by
  unfold GridParams.unit
  have hP0 : (g.P : ℝ) ≠ 0 := by exact_mod_cast (by have := g.P_ge; omega : g.P ≠ 0)
  have hK0 : (g.K : ℝ) ≠ 0 := by exact_mod_cast (by have := g.K_ge; omega : g.K ≠ 0)
  field_simp [hP0, hK0]

theorem PerturbedGrid.mainStepAng_bounds (p : Fin g.P) :
    0 < pg.mainStepAng p ∧ pg.mainStepAng p < π := by
  have hPK := pg.PK_unit
  have hP := g.P_gt
  have hK : (g.K : ℝ) = (g.P : ℝ) + 1 := by unfold GridParams.K; push_cast; ring
  have hH := g.H_pos
  have hBM : 0 ≤ (g.B : ℝ) * (g.M : ℝ) := by positivity
  have hP1 : (101 : ℝ) ≤ g.P := by exact_mod_cast g.P_ge
  have ho1 := abs_le.mp (g.mainOff_abs_le p.val)
  unfold PerturbedGrid.mainStepAng PerturbedGrid.mainAng GridParams.mainRaw
  split_ifs with hlt
  · rw [g.mainNext_val_lt hlt]
    have hdiff : (((p.val + 1 : ℕ) : ℝ) * (g.K : ℝ) + g.mainOff (p.val + 1)) * g.unit -
        ((p.val : ℝ) * (g.K : ℝ) + g.mainOff p.val) * g.unit =
        ((g.K : ℝ) + g.mainOff (p.val + 1) - g.mainOff p.val) * g.unit := by push_cast; ring
    rw [hdiff]
    have ho2' := abs_le.mp (g.mainOff_abs_le (p.val + 1))
    constructor
    · exact mul_pos (by linarith) g.unit_pos
    · have : ((g.K : ℝ) + g.mainOff (p.val + 1) - g.mainOff p.val) * g.unit <
          ((g.P : ℝ) * (g.K : ℝ) / 2) * g.unit :=
        mul_lt_mul_of_pos_right (by nlinarith) g.unit_pos
      linarith [hPK]
  · have hlast : p.val = g.P - 1 := by omega
    have hnxt0 : (g.mainNext p).val = 0 := by
      change (p.val + 1) % g.P = 0
      rw [hlast, Nat.sub_add_cancel (by have := g.P_ge; omega), Nat.mod_self]
    rw [hnxt0, hlast, g.mainOff_zero_at_zero, g.mainOff_zero_at_P_sub_one,
        Nat.cast_sub (by have := g.P_ge; omega), Nat.cast_one]
    have hdiff : ((0 : ℕ) * (g.K : ℝ) + 0) * g.unit + 2 * π -
        (((g.P : ℝ) - 1) * (g.K : ℝ) + 0) * g.unit = (g.K : ℝ) * g.unit := by
      push_cast; linarith [hPK]
    rw [hdiff]
    constructor
    · exact mul_pos (by linarith) g.unit_pos
    · have : (g.K : ℝ) * g.unit < ((g.P : ℝ) * (g.K : ℝ) / 2) * g.unit :=
        mul_lt_mul_of_pos_right (by nlinarith) g.unit_pos
      linarith [hPK]

theorem PerturbedGrid.mainChord_eq (p : Fin g.P) :
    pg.mainPt (m := m) (g.mainNext p) - pg.mainPt p =
      (2 * sin (pg.mainStepAng p / 2)) • pg.mainDir p ∧
    0 < 2 * sin (pg.mainStepAng p / 2) := by
  have hb := pg.mainStepAng_bounds p
  have hsin : 0 < 2 * sin (pg.mainStepAng p / 2) := by
    have : 0 < sin (pg.mainStepAng p / 2) :=
      sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [pi_pos])
    linarith
  refine ⟨?_, hsin⟩
  unfold PerturbedGrid.mainPt PerturbedGrid.mainDir PerturbedGrid.mainStepAng
  split_ifs with hlt
  · exact chord_dir (pg.mainAng p) (pg.mainAng (g.mainNext p))
  · have hper : dir2 (m := m) (pg.mainAng (g.mainNext p) + 2 * π) = dir2 (pg.mainAng (g.mainNext p)) := by
      unfold dir2; rw [cos_add_two_pi, sin_add_two_pi]
    rw [← hper]
    exact chord_dir (pg.mainAng p) (pg.mainAng (g.mainNext p) + 2 * π)

theorem PerturbedGrid.lapStepAng_eq (s : Fin g.B) (l : Fin g.K) :
    pg.lapStepAng s l = pg.lapArc s l * g.unit := by
  have hPK := pg.PK_unit
  unfold PerturbedGrid.lapStepAng PerturbedGrid.lapAng PerturbedGrid.lapArc
    PerturbedGrid.lapRawPert GridParams.lapRaw
  split_ifs with hlt
  · have hnxt : (g.lapNext l).val = l.val + 1 := by
      change (l.val + 1) % g.K = l.val + 1; exact Nat.mod_eq_of_lt hlt
    rw [hnxt]; push_cast; ring
  · have hlast : l.val = g.K - 1 := by omega
    have hnxt : (g.lapNext l).val = 0 := by
      change (l.val + 1) % g.K = 0
      rw [hlast, Nat.sub_add_cancel (by have := g.K_ge; omega), Nat.mod_self]
    rw [hnxt, hlast, Nat.cast_sub (by have := g.K_ge; omega), Nat.cast_one]
    push_cast; linarith [hPK]

theorem PerturbedGrid.lapStepAng_bounds (s : Fin g.B) (l : Fin g.K) :
    0 < pg.lapStepAng s l ∧ pg.lapStepAng s l < π := by
  rw [pg.lapStepAng_eq s l]
  have hPK := pg.PK_unit
  have hp1 := abs_lt.mp (pg.pert_abs_lt s l)
  have hp2 := abs_lt.mp (pg.pert_abs_lt s (g.lapNext l))
  have h4 := g.four_d0_lt_one
  have hP1 : (101 : ℝ) ≤ g.P := by exact_mod_cast g.P_ge
  have hK1 : (102 : ℝ) ≤ g.K := by exact_mod_cast g.K_ge
  unfold PerturbedGrid.lapArc
  constructor
  · exact mul_pos (by linarith) g.unit_pos
  · have : ((g.P : ℝ) + pg.pert s (g.lapNext l) - pg.pert s l) * g.unit <
        ((g.P : ℝ) * (g.K : ℝ) / 2) * g.unit :=
      mul_lt_mul_of_pos_right (by nlinarith) g.unit_pos
    linarith [hPK]

theorem PerturbedGrid.lapChord_eq (s : Fin g.B) (l : Fin g.K) :
    pg.lapPt (m := m) s (g.lapNext l) - pg.lapPt s l =
      (2 * sin (pg.lapStepAng s l / 2)) • pg.lapDir s l ∧
    0 < 2 * sin (pg.lapStepAng s l / 2) := by
  have hb := pg.lapStepAng_bounds s l
  have hsin : 0 < 2 * sin (pg.lapStepAng s l / 2) := by
    have : 0 < sin (pg.lapStepAng s l / 2) :=
      sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [pi_pos])
    linarith
  refine ⟨?_, hsin⟩
  unfold PerturbedGrid.lapPt PerturbedGrid.lapDir PerturbedGrid.lapStepAng
  split_ifs with hlt
  · exact chord_dir (pg.lapAng s l) (pg.lapAng s (g.lapNext l))
  · have hper : dir2 (m := m) (pg.lapAng s (g.lapNext l) + 2 * π) = dir2 (pg.lapAng s (g.lapNext l)) := by
      unfold dir2; rw [cos_add_two_pi, sin_add_two_pi]
    rw [← hper]
    exact chord_dir (pg.lapAng s l) (pg.lapAng s (g.lapNext l) + 2 * π)

/-- Exact bisector identity at every lap vertex: `lapDir (lapPrev l) - lapDir l` is a positive
    multiple of `lapNormal s l`! -/
theorem PerturbedGrid.lap_turn_eq (s : Fin g.B) (l : Fin g.K) :
    pg.lapDir (m := m) s (g.lapPrev l) - pg.lapDir s l =
      (2 * sin ((pg.lapStepAng s (g.lapPrev l) + pg.lapStepAng s l) / 4)) • pg.lapNormal s l ∧
    0 < 2 * sin ((pg.lapStepAng s (g.lapPrev l) + pg.lapStepAng s l) / 4) := by
  have hK := g.K_ge
  have hb1 := pg.lapStepAng_bounds s (g.lapPrev l)
  have hb2 := pg.lapStepAng_bounds s l
  have hsin : 0 < 2 * sin ((pg.lapStepAng s (g.lapPrev l) + pg.lapStepAng s l) / 4) := by
    have hsp : 0 < sin ((pg.lapStepAng s (g.lapPrev l) + pg.lapStepAng s l) / 4) :=
      sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [pi_pos])
    linarith
  refine ⟨?_, hsin⟩
  have hprev_next : g.lapNext (g.lapPrev l) = l := by
    apply Fin.ext
    by_cases hl : l.val = 0
    · change ((l.val + g.K - 1) % g.K + 1) % g.K = l.val
      have h1 : g.K - 1 < g.K := by omega
      have h2 : 1 ≤ g.K := by omega
      rw [hl, zero_add, Nat.mod_eq_of_lt h1, Nat.sub_add_cancel h2, Nat.mod_self]
    · change ((l.val + g.K - 1) % g.K + 1) % g.K = l.val
      have h1 : l.val + g.K - 1 = (l.val - 1) + g.K := by omega
      have hlt : l.val - 1 < g.K := by omega
      have hge : 1 ≤ l.val := by omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hlt, Nat.sub_add_cancel hge,
          Nat.mod_eq_of_lt l.isLt]
  have hdir1 : pg.lapDir (m := m) s (g.lapPrev l) =
      left2 (pg.lapAng s l - pg.lapStepAng s (g.lapPrev l) / 2) := by
    unfold PerturbedGrid.lapDir PerturbedGrid.lapStepAng
    rw [hprev_next]
    split_ifs with hlt
    · congr 1; ring
    · have harg : (pg.lapAng s (g.lapPrev l) + (pg.lapAng s l + 2 * π)) / 2 =
          (pg.lapAng s l - (pg.lapAng s l + 2 * π - pg.lapAng s (g.lapPrev l)) / 2) + 2 * π := by ring
      rw [harg]; unfold left2; rw [cos_add_two_pi, sin_add_two_pi]
  have hdir2 : pg.lapDir (m := m) s l = left2 (pg.lapAng s l + pg.lapStepAng s l / 2) := by
    unfold PerturbedGrid.lapDir PerturbedGrid.lapStepAng
    split_ifs <;> congr 1 <;> ring
  have hnorm : pg.lapNormal (m := m) s l =
      dir2 (pg.lapAng s l + (pg.lapStepAng s l - pg.lapStepAng s (g.lapPrev l)) / 4) := by
    unfold PerturbedGrid.lapNormal PerturbedGrid.lapAng PerturbedGrid.lapBias
    rw [pg.lapStepAng_eq s l, pg.lapStepAng_eq s (g.lapPrev l)]
    congr 1; ring
  rw [hdir1, hdir2, hnorm]
  exact turn_normal (pg.lapAng s l) (pg.lapStepAng s (g.lapPrev l)) (pg.lapStepAng s l)

/-- Exact `LapGeom m` extracted from site `s : Fin g.B` of `pg : PerturbedGrid g`. -/
def PerturbedGrid.toLapGeom (s : Fin g.B) : LapGeom m where
  K := g.K
  hK4 := by have := g.K_ge; omega
  hKeven := g.K_even
  V := fun l => pg.lapPt s l
  v := fun l => pg.lapDir s l
  φ := fun l => (pg.lapRawPert s l + pg.lapBias s l) * g.unit
  L := fun l => 2 * sin (pg.lapStepAng s l / 2)
  hV_planar := fun _ => IsPlanar.of_dir2 _
  hv_planar := fun _ => IsPlanar.of_left2 _
  hL_pos := fun l => (pg.lapChord_eq (m := m) s l).2
  hchord := fun l => (pg.lapChord_eq (m := m) s l).1
  hleave := fun l => by
    have h1 : dir2 (m := m) ((pg.lapRawPert s l + pg.lapBias s l) * g.unit) = pg.lapNormal s l := rfl
    rw [h1]
    have ht := pg.lap_turn_eq (m := m) s l
    have hnorm : pg.lapNormal (m := m) s l =
        dir2 (pg.lapAng s l + (pg.lapStepAng s l - pg.lapStepAng s (g.lapPrev l)) / 4) := by
      unfold PerturbedGrid.lapNormal PerturbedGrid.lapAng PerturbedGrid.lapBias
      rw [pg.lapStepAng_eq s l, pg.lapStepAng_eq s (g.lapPrev l)]; congr 1; ring
    have hdir : pg.lapDir (m := m) s l = left2 (pg.lapAng s l + pg.lapStepAng s l / 2) := by
      unfold PerturbedGrid.lapDir PerturbedGrid.lapStepAng; split_ifs <;> congr 1 <;> ring
    rw [hnorm, hdir, dir2_left2]
    have harg : (pg.lapAng s l + (pg.lapStepAng s l - pg.lapStepAng s (g.lapPrev l)) / 4) -
        (pg.lapAng s l + pg.lapStepAng s l / 2) =
        -((pg.lapStepAng s (g.lapPrev l) + pg.lapStepAng s l) / 4) := by ring
    rw [harg, sin_neg, neg_lt_zero]
    linarith [ht.2]
  hreflect := fun l => by
    let l' : Fin g.K := g.lapNext l
    have hlprev : g.lapPrev l' = l := by
      apply Fin.ext
      change ((l.val + 1) % g.K + g.K - 1) % g.K = l.val
      have hK := g.K_ge
      by_cases hl : l.val + 1 < g.K
      · rw [Nat.mod_eq_of_lt hl, show l.val + 1 + g.K - 1 = l.val + g.K by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt l.isLt]
      · have hlast : l.val = g.K - 1 := by omega
        have h1 : g.K - 1 < g.K := by omega
        have h2 : 1 ≤ g.K := by omega
        rw [hlast, Nat.sub_add_cancel h2, Nat.mod_self, zero_add, Nat.mod_eq_of_lt h1]
    have ht := pg.lap_turn_eq (m := m) s l'
    rw [hlprev] at ht
    have h1 : dir2 (m := m) ((pg.lapRawPert s l' + pg.lapBias s l') * g.unit) = pg.lapNormal s l' := rfl
    change inner ℝ (dir2 (m := m) ((pg.lapRawPert s l' + pg.lapBias s l') * g.unit)) (pg.lapDir s l) =
      -inner ℝ (dir2 (m := m) ((pg.lapRawPert s l' + pg.lapBias s l') * g.unit)) (pg.lapDir s l')
    rw [h1]
    have hsum : inner ℝ (pg.lapNormal (m := m) s l') (pg.lapDir s l + pg.lapDir s l') = 0 := by
      have hdot := congrArg (inner ℝ (pg.lapDir (m := m) s l + pg.lapDir s l')) ht.1
      rw [inner_sub_right, inner_add_left, inner_add_left,
          real_inner_comm (pg.lapDir (m := m) s l') (pg.lapDir s l),
          show inner ℝ (pg.lapDir (m := m) s l) (pg.lapDir s l) = 1 from left2_norm_sq _,
          show inner ℝ (pg.lapDir (m := m) s l') (pg.lapDir s l') = 1 from left2_norm_sq _,
          inner_smul_right, real_inner_comm (pg.lapNormal (m := m) s l')] at hdot
      have h0 : 2 * sin ((pg.lapStepAng s l + pg.lapStepAng s l') / 4) *
          inner ℝ (pg.lapNormal (m := m) s l') (pg.lapDir s l + pg.lapDir s l') = 0 := by linarith
      exact (mul_eq_zero.mp h0).resolve_left ht.2.ne'
    rw [inner_add_right] at hsum; linarith
  hnoncol := by
    have hnp := (pg.nonparallel_all (m := m)).2.2 s ⟨1, by have := g.K_ge; omega⟩ s ⟨0, by have := g.K_ge; omega⟩
      (by intro h; have := congrArg (fun x => x.2.val) h; norm_num at this)
    intro hdet
    have h1 : IsPlanar (pg.lapDir (m := m) s ⟨1, by have := g.K_ge; omega⟩) := IsPlanar.of_left2 _
    have h0 : IsPlanar (pg.lapDir (m := m) s ⟨0, by have := g.K_ge; omega⟩) := IsPlanar.of_left2 _
    set x1 := inner ℝ (e0 (m := m)) (pg.lapDir s ⟨1, by have := g.K_ge; omega⟩)
    set y1 := inner ℝ (e1 (m := m)) (pg.lapDir s ⟨1, by have := g.K_ge; omega⟩)
    set x0 := inner ℝ (e0 (m := m)) (pg.lapDir s ⟨0, by have := g.K_ge; omega⟩)
    set y0 := inner ℝ (e1 (m := m)) (pg.lapDir s ⟨0, by have := g.K_ge; omega⟩)
    have hc1 : x1 ^ 2 + y1 ^ 2 = 1 := by
      have := left2_norm_sq (m := m) (pg.lapDirAng s ⟨1, by have := g.K_ge; omega⟩)
      change inner ℝ (pg.lapDir (m := m) s ⟨1, _⟩) (pg.lapDir s ⟨1, _⟩) = 1 at this
      conv_lhs at this => rw [h1]
      rw [inner_add_left, inner_add_right, inner_add_right,
          real_inner_smul_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left,
          inner_smul_right, inner_smul_right, inner_smul_right, inner_smul_right,
          e0_e0, e1_e1, e0_e1, e1_e0] at this
      linarith
    have hc0 : x0 ^ 2 + y0 ^ 2 = 1 := by
      have := left2_norm_sq (m := m) (pg.lapDirAng s ⟨0, by have := g.K_ge; omega⟩)
      change inner ℝ (pg.lapDir (m := m) s ⟨0, _⟩) (pg.lapDir s ⟨0, _⟩) = 1 at this
      conv_lhs at this => rw [h0]
      rw [inner_add_left, inner_add_right, inner_add_right,
          real_inner_smul_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left,
          inner_smul_right, inner_smul_right, inner_smul_right, inner_smul_right,
          e0_e0, e1_e1, e0_e1, e1_e0] at this
      linarith
    have hdot_sq : (x1 * x0 + y1 * y0) ^ 2 = 1 := by
      have : (x1 * x0 + y1 * y0) ^ 2 + (x1 * y0 - y1 * x0) ^ 2 = (x1 ^ 2 + y1 ^ 2) * (x0 ^ 2 + y0 ^ 2) := by ring
      rw [hdet, hc1, hc0] at this; linarith
    have hpm : x1 * x0 + y1 * y0 = 1 ∨ x1 * x0 + y1 * y0 = -1 := sq_eq_one_iff.mp hdot_sq
    rcases hpm with hp | hm
    · apply hnp.1
      rw [h1, h0]
      change x1 • e0 + y1 • e1 = x0 • e0 + y0 • e1
      have hx : x1 = x0 := by nlinarith [sq_nonneg (x1 - x0), sq_nonneg (y1 - y0)]
      have hy : y1 = y0 := by nlinarith [sq_nonneg (x1 - x0), sq_nonneg (y1 - y0)]
      rw [hx, hy]
    · apply hnp.2
      rw [h1, h0]
      change x1 • e0 + y1 • e1 = -(x0 • e0 + y0 • e1)
      have hx : x1 = -x0 := by nlinarith [sq_nonneg (x1 + x0), sq_nonneg (y1 + y0)]
      have hy : y1 = -y0 := by nlinarith [sq_nonneg (x1 + x0), sq_nonneg (y1 + y0)]
      rw [hx, hy]; module

/-- Entry/exit/ordinary base normals satisfy the exact `LapDrift` sign conditions against `left2 (φ 0)`. -/
theorem PerturbedGrid.base_normals_signs (s : Fin g.B) :
    inner ℝ (pg.entryNormal (m := m) s) (left2 ((pg.lapRawPert s ⟨0, by have := g.K_ge; omega⟩ +
      pg.lapBias s ⟨0, by have := g.K_ge; omega⟩) * g.unit)) < 0 ∧
    0 < inner ℝ (pg.exitNormal (m := m) s) (left2 ((pg.lapRawPert s ⟨0, by have := g.K_ge; omega⟩ +
      pg.lapBias s ⟨0, by have := g.K_ge; omega⟩) * g.unit)) := by
  have hord := pg.base_biases_order s
  have h0 : pg.lapRawPert s ⟨0, by have := g.K_ge; omega⟩ = g.mainRaw (g.siteIdx s) := pg.lapRawPert_zero s
  have hord_eq : pg.lapBias s ⟨0, by have := g.K_ge; omega⟩ = pg.ordBias s := rfl
  rw [h0, hord_eq]
  have hP1 : (101 : ℝ) ≤ g.P := by exact_mod_cast g.P_ge
  have hK1 : (102 : ℝ) ≤ g.K := by exact_mod_cast g.K_ge
  have hPK := pg.PK_unit
  have hu_lt : g.unit < π / 2 := by
    have : 1 * g.unit < ((g.P : ℝ) * (g.K : ℝ) / 4) * g.unit :=
      mul_lt_mul_of_pos_right (by nlinarith) g.unit_pos
    linarith [hPK]
  constructor
  · unfold PerturbedGrid.entryNormal
    rw [dir2_left2, ← sub_mul,
        show g.mainRaw (g.siteIdx s) + pg.entryBias s - (g.mainRaw (g.siteIdx s) + pg.ordBias s) =
          pg.entryBias s - pg.ordBias s by ring]
    have hneg : (pg.entryBias s - pg.ordBias s) * g.unit ∈ Ioo (-π) 0 := by
      have h1 : pg.entryBias s - pg.ordBias s < 0 := by linarith
      have h2 : -1 < pg.entryBias s - pg.ordBias s := by linarith
      exact ⟨by nlinarith [g.unit_pos], mul_neg_of_neg_of_pos h1 g.unit_pos⟩
    have hpos : 0 < sin (-((pg.entryBias s - pg.ordBias s) * g.unit)) :=
      sin_pos_of_pos_of_lt_pi (by linarith [hneg.2]) (by linarith [hneg.1])
    rw [sin_neg] at hpos; linarith
  · unfold PerturbedGrid.exitNormal
    rw [dir2_left2, ← sub_mul,
        show g.mainRaw (g.siteIdx s) + pg.exitBias s - (g.mainRaw (g.siteIdx s) + pg.ordBias s) =
          pg.exitBias s - pg.ordBias s by ring]
    have hpos : (pg.exitBias s - pg.ordBias s) * g.unit ∈ Ioo 0 π := by
      have h1 : 0 < pg.exitBias s - pg.ordBias s := by linarith
      have h2 : pg.exitBias s - pg.ordBias s < 1 := by linarith
      exact ⟨mul_pos h1 g.unit_pos, by nlinarith [g.unit_pos]⟩
    exact sin_pos_of_pos_of_lt_pi hpos.1 hpos.2

/-- Exact switch ray alignment at every site `s : Fin g.B` with `β = π / g.P`! -/
theorem PerturbedGrid.site_switch_rays (s : Fin g.B) :
    let β := π / (g.P : ℝ)
    let p := g.siteIdx s
    let e : E m := left2 (pg.mainAng p)
    let w : E m := -dir2 (pg.mainAng p)
    0 < β ∧ β < π / 2 ∧
    pg.mainDir (m := m) (g.mainPrev p) = swRay β e w β ∧
    pg.mainDir (m := m) p = swRay β e w 0 ∧
    dir2 (m := m) (pg.mainAng p - β) = -rot90 (pg.mainDir (m := m) (g.mainPrev p)) ∧
    dir2 (m := m) (pg.mainAng p + β) = -rot90 (pg.mainDir (m := m) p) := by
  intro β p e w
  have hPge := g.P_ge
  have hP1 : (101 : ℝ) ≤ g.P := by exact_mod_cast hPge
  have hPpos : (0 : ℝ) < g.P := by linarith
  have hβ0 : 0 < β := div_pos pi_pos hPpos
  have hβ1 : β < π / 2 := by
    dsimp only [β]; rw [div_lt_div_iff₀ hPpos (by norm_num : (0 : ℝ) < 2)]; nlinarith [pi_pos]
  have h2β : 2 * β = 2 * π / (g.P : ℝ) := by dsimp only [β]; ring
  have hstep := pg.site_equal_step s
  have hout : pg.mainDir (m := m) p = left2 (pg.mainAng p + β) := by
    unfold PerturbedGrid.mainDir
    have hlt : p.val + 1 < g.P := by
      change s.val * g.M + 1 < g.P
      have : s.val * g.M < g.B * g.M := Nat.mul_lt_mul_of_pos_right s.isLt g.M_pos
      have := g.P_sub_two_ge_BM; omega
    rw [ite_eq_left hlt]
    congr 1; dsimp only [p]; linarith [hstep.1, h2β]
  have hin : pg.mainDir (m := m) (g.mainPrev p) = left2 (pg.mainAng p - β) := by
    unfold PerturbedGrid.mainDir
    have hpn : g.mainNext (g.mainPrev p) = p := by
      apply Fin.ext
      by_cases hp0 : p.val = 0
      · change ((p.val + g.P - 1) % g.P + 1) % g.P = p.val
        have h1 : g.P - 1 < g.P := by omega
        have h2 : 1 ≤ g.P := by omega
        rw [hp0, zero_add, Nat.mod_eq_of_lt h1, Nat.sub_add_cancel h2, Nat.mod_self]
      · change ((p.val + g.P - 1) % g.P + 1) % g.P = p.val
        have h1 : p.val + g.P - 1 = (p.val - 1) + g.P := by omega
        have hlt : p.val - 1 < g.P := by omega
        have hge : 1 ≤ p.val := by omega
        rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hlt, Nat.sub_add_cancel hge,
            Nat.mod_eq_of_lt p.isLt]
    rw [hpn]
    by_cases hs : 0 < s.val
    · have hppos : 0 < p.val := Nat.mul_pos hs g.M_pos
      have hprv : (g.mainPrev p).val = p.val - 1 := g.mainPrev_val_pos hppos
      rw [ite_eq_left (by omega)]
      have h2 := hstep.2; rw [ite_eq_left hs] at h2
      congr 1; dsimp only [p]; linarith [h2β]
    · have hs0 : s.val = 0 := by omega
      have hp0 : p.val = 0 := by change s.val * g.M = 0; rw [hs0, zero_mul]
      have hprv : (g.mainPrev p).val = g.P - 1 := g.mainPrev_val_zero hp0
      rw [ite_eq_right (by omega)]
      have h2 := hstep.2; rw [ite_eq_right hs] at h2
      have harg : (pg.mainAng (g.mainPrev p) + (pg.mainAng p + 2 * π)) / 2 =
          (pg.mainAng p - β) + 2 * π := by dsimp only [p]; linarith [h2β]
      rw [harg]; unfold left2; rw [cos_add_two_pi, sin_add_two_pi]
  have hsw_out : left2 (m := m) (pg.mainAng p + β) = swRay β e w 0 := by
    unfold swRay; dsimp only [e, w]
    rw [mul_zero, sub_zero, left2_add]; module
  have hsw_in : left2 (m := m) (pg.mainAng p - β) = swRay β e w β := by
    unfold swRay; dsimp only [e, w]
    rw [show β - 2 * β = -β by ring, cos_neg, sin_neg, left2_sub]; module
  refine ⟨hβ0, hβ1, hin.trans hsw_in, hout.trans hsw_out, ?_, ?_⟩
  · rw [hin, rot90_left2, neg_neg]
  · rw [hout, rot90_left2, neg_neg]

end GridGeom

/-! ### 3. The `16 * m` Reserved Special Axes via `Caps.reserve` -/

section Reserved

variable {m : ℕ}

/-- The 6 change mark indices `a ∈ {0, 1, 2, 4, 5, 6}` mapped into `Fin 7`. -/
def changeMark (c : Fin 6) : Fin 7 :=
  if h : c.val < 3 then ⟨c.val, by omega⟩ else ⟨c.val + 1, by omega⟩

theorem changeMark_ne_three (c : Fin 6) : (changeMark c).val ≠ 3 := by
  unfold changeMark; split_ifs <;> simp <;> omega

theorem changeMark_inj {c₁ c₂ : Fin 6} (h : changeMark c₁ = changeMark c₂) : c₁ = c₂ := by
  have hv := congrArg Fin.val h
  unfold changeMark at hv
  split_ifs at hv <;> apply Fin.ext <;> simp_all <;> omega

/-- Index set of the `16 * m` altered special norm caps:
    for each `(i, b)`: `Sum.inl c` (`c : Fin 6`) is `(markSite i b (changeMark c), l = 1)`,
    and `Sum.inr t` (`t : Bool`) is `(markSite i b 3, l = if t then 2 else 1)`. -/
abbrev SpecIdx (m : ℕ) := (Fin m × Bool) × (Fin 6 ⊕ Bool)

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

def slotCount (N_lap : Fin m × Bool × Fin 7 → ℕ) (p : Fin (gridOf m).P) : ℕ :=
  match mainRole p with
  | .mark i b a => N_lap (i, b, a) * (gridOf m).K + 1
  | .pflip _ => 2
  | .qbend _ _ _ => 7
  | .sw _ _ => 1
  | .plain => 1

theorem slotCount_pos (N_lap : Fin m × Bool × Fin 7 → ℕ) (p : Fin (gridOf m).P) :
    0 < slotCount N_lap p := by
  unfold slotCount
  split <;> omega

abbrev Vert (m : ℕ) (N_lap : Fin m × Bool × Fin 7 → ℕ) :=
  (p : Fin (gridOf m).P) × Fin (slotCount N_lap p)

theorem vert_ext {N_lap : Fin m × Bool × Fin 7 → ℕ}
    {u v : Vert m N_lap} (hp : u.1 = v.1) (hk : u.2.val = v.2.val) : u = v := by
  rcases u with ⟨p₁, k₁⟩
  rcases v with ⟨p₂, k₂⟩
  dsimp only at hp hk
  subst hp
  exact congrArg (Sigma.mk p₁) (Fin.ext hk)

instance instNonemptyVert (N_lap : Fin m × Bool × Fin 7 → ℕ) : Nonempty (Vert m N_lap) :=
  ⟨⟨⟨0, by have := (gridOf m).P_ge; omega⟩, ⟨0, slotCount_pos N_lap _⟩⟩⟩

def stepFun (N_lap : Fin m × Bool × Fin 7 → ℕ) (v : Vert m N_lap) : Vert m N_lap :=
  if h : v.2.val + 1 < slotCount N_lap v.1 then
    ⟨v.1, ⟨v.2.val + 1, h⟩⟩
  else
    ⟨(gridOf m).mainNext v.1, ⟨0, slotCount_pos N_lap _⟩⟩

def stepPrevFun (N_lap : Fin m × Bool × Fin 7 → ℕ) (v : Vert m N_lap) : Vert m N_lap :=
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

def stepPerm (N_lap : Fin m × Bool × Fin 7 → ℕ) : Equiv.Perm (Vert m N_lap) where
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
def vertRank (N_lap : Fin m × Bool × Fin 7 → ℕ) (v : Vert m N_lap) : ℕ :=
  (∑ p ∈ (Finset.univ : Finset (Fin (gridOf m).P)).filter (fun q => q.val < v.1.val),
    slotCount N_lap p) + v.2.val

theorem stepPerm_pow_zero (N_lap : Fin m × Bool × Fin 7 → ℕ) (v : Vert m N_lap) :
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

theorem stepPerm_isCycleOn (N_lap : Fin m × Bool × Fin 7 → ℕ) :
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

/-- Switch interval indicator: `true` on outgoing edges strictly from `A_i` up to just before `B_i`. -/
def inSwitchInterval (i : Fin m) (p : Fin (gridOf m).P) : Bool :=
  decide ((17 * i.val + 1) * (gridOf m).M ≤ p.val ∧ p.val < (17 * i.val + 9) * (gridOf m).M)

/-- Edge-slot label assignment `Vert × K m → Circular.J m`. -/
def labelOf (N_lap : Fin m × Bool × Fin 7 → ℕ) (vk : Vert m N_lap × K m) : Circular.J m :=
  (vk.2, !inSwitchInterval vk.2 vk.1.1)

theorem labels_step (N_lap : Fin m × Bool × Fin 7 → ℕ) :
    Assembly.Labels (stepPerm N_lap) (labelOf N_lap) := by
  have hM := (gridOf m).M_pos
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨i, b⟩
    cases b
    · refine ⟨(⟨(gridOf m).siteIdx (swSite i false), ⟨0, slotCount_pos N_lap _⟩⟩, i), ?_⟩
      unfold labelOf inSwitchInterval
      have h1 : (17 * i.val + 1) * (gridOf m).M ≤ ((gridOf m).siteIdx (swSite i false)).val := le_rfl
      have h2 : ((gridOf m).siteIdx (swSite i false)).val < (17 * i.val + 9) * (gridOf m).M := by
        change (17 * i.val + 1) * (gridOf m).M < (17 * i.val + 9) * (gridOf m).M
        exact Nat.mul_lt_mul_of_pos_right (by omega) hM
      simp [h1, h2]
    · refine ⟨(⟨(gridOf m).siteIdx (swSite i true), ⟨0, slotCount_pos N_lap _⟩⟩, i), ?_⟩
      unfold labelOf inSwitchInterval
      have h2 : ¬ (((gridOf m).siteIdx (swSite i true)).val < (17 * i.val + 9) * (gridOf m).M) := by
        change ¬ ((17 * i.val + 9) * (gridOf m).M < (17 * i.val + 9) * (gridOf m).M); omega
      simp [h2]
  · intro i j k l h
    exact congrArg Prod.fst h
  · intro i
    let vA : Vert m N_lap := ⟨(gridOf m).siteIdx (swSite i false), ⟨0, slotCount_pos N_lap _⟩⟩
    refine ⟨vA, ?_⟩
    have hprev : ((stepPerm N_lap).symm vA).1 = (gridOf m).mainPrev ((gridOf m).siteIdx (swSite i false)) := by
      change (stepPrevFun N_lap vA).1 = _
      unfold stepPrevFun; simp [vA]
    have hppos : 0 < ((gridOf m).siteIdx (swSite i false)).val := by
      change 0 < (17 * i.val + 1) * (gridOf m).M; exact Nat.mul_pos (by omega) hM
    have hprev_val : ((gridOf m).mainPrev ((gridOf m).siteIdx (swSite i false))).val =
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
      simp [hlt]
    intro heq
    have h2 := congrArg Prod.snd heq
    simp only [labelOf, h_in_A, h_in_prev] at h2
    contradiction

/-- Shared wall identifiers: every non-mark vertex and every `C_in`/`C_out` has its own wall,
    while internal lap contacts `1 ≤ k < N_lap * K` share `g.K` flat walls per mark site. -/
inductive Wall (m : ℕ) (N_lap : Fin m × Bool × Fin 7 → ℕ) where
  | single (v : Vert m N_lap)
  | lapWall (i : Fin m) (b : Bool) (a : Fin 7) (l : Fin (gridOf m).K)
  deriving DecidableEq

instance instFintypeWall (N_lap : Fin m × Bool × Fin 7 → ℕ) : Fintype (Wall m N_lap) := by
  let e : Wall m N_lap ≃ Vert m N_lap ⊕ (Fin m × Bool × Fin 7 × Fin (gridOf m).K) :=
    { toFun := fun
        | .single v => Sum.inl v
        | .lapWall i b a l => Sum.inr (i, b, a, l)
      invFun := fun
        | Sum.inl v => .single v
        | Sum.inr (i, b, a, l) => .lapWall i b a l
      left_inv := fun w => by cases w <;> rfl
      right_inv := fun x => by rcases x with v | ⟨i, b, a, l⟩ <;> rfl }
  exact Fintype.ofEquiv _ e.symm

def wallOf (N_lap : Fin m × Bool × Fin 7 → ℕ) (v : Vert m N_lap) : Wall m N_lap :=
  match mainRole v.1 with
  | .mark i b a =>
    if v.2.val = 0 ∨ v.2.val = N_lap (i, b, a) * (gridOf m).K then .single v
    else .lapWall i b a ⟨v.2.val % (gridOf m).K, Nat.mod_lt _ (by have := (gridOf m).K_ge; omega)⟩
  | _ => .single v

private theorem wallOf_eq_single_imp (N_lap : Fin m × Bool × Fin 7 → ℕ)
    {u v : Vert m N_lap} (h : wallOf N_lap u = .single v) : u = v := by
  unfold wallOf at h
  cases hr : mainRole u.1 <;> rw [hr] at h <;> dsimp only at h
  · split_ifs at h
    exact Wall.single.inj h
  · exact Wall.single.inj h
  · exact Wall.single.inj h
  · exact Wall.single.inj h
  · exact Wall.single.inj h

theorem wallOf_step_ne (N_lap : Fin m × Bool × Fin 7 → ℕ) (v : Vert m N_lap) :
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
  if (17 * m + 1) * (gridOf m).M + (gridOf m).M / 2 + 1 ≤ p.val then
    base
  else if p.val < 17 * m * (gridOf m).M then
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
theorem switch_false_slot_sign [NeZero m] (i : Fin m) :
    let pA := (gridOf m).siteIdx (swSite i false)
    activeSlot pA = i ∧ activeSlot ((gridOf m).mainPrev pA) = i ∧
    planarSign ((gridOf m).mainPrev pA) = 1 ∧ planarSign pA = 1 := by
  intro pA
  have hM := (gridOf m).M_ge
  have hMp := (gridOf m).M_pos
  have hMeven : (gridOf m).M % 2 = 0 := by change (1024 * ((gridOf m).B + 2)) % 2 = 0; omega
  have hpA_val : pA.val = (17 * i.val + 1) * (gridOf m).M := rfl
  have hpA_pos : 0 < pA.val := by rw [hpA_val]; exact Nat.mul_pos (by omega) hMp
  have hprev_val : ((gridOf m).mainPrev pA).val = (17 * i.val + 1) * (gridOf m).M - 1 := by
    rw [(gridOf m).mainPrev_val_pos hpA_pos, hpA_val]
  have hpA_lt : pA.val < 17 * m * (gridOf m).M := by
    rw [hpA_val]; exact Nat.mul_lt_mul_of_pos_right (by omega) hMp
  have hprev_lt : ((gridOf m).mainPrev pA).val < 17 * m * (gridOf m).M := by omega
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
  have hbig : 17 * m * (gridOf m).M < (17 * m + 1) * (gridOf m).M + (gridOf m).M / 2 + 1 := by
    have := Nat.mul_lt_mul_of_pos_right (show 17 * m < 17 * m + 1 by omega) hMp; omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold activeSlot; rw [hdivA, hmodA]; unfold activeSlotAux
    by_cases hi : 0 < i.val
    · rw [dite_eq_left ⟨i.isLt, hi, by omega, by omega⟩]
    · rw [dite_eq_right (by omega)]; exact Fin.ext (by dsimp only; omega)
  · unfold activeSlot; rw [hdivP, hmodP]; unfold activeSlotAux
    by_cases hi : 0 < i.val
    · rw [dite_eq_left ⟨i.isLt, hi, by omega, by omega⟩]
    · rw [dite_eq_right (by omega)]; exact Fin.ext (by dsimp only; omega)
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
theorem switch_true_slot_sign [NeZero m] (i : Fin m) :
    let pB := (gridOf m).siteIdx (swSite i true)
    activeSlot pB = i ∧ activeSlot ((gridOf m).mainPrev pB) = i ∧
    planarSign ((gridOf m).mainPrev pB) = 1 ∧ planarSign pB = -1 := by
  intro pB
  have hM := (gridOf m).M_ge
  have hMp := (gridOf m).M_pos
  have hMeven : (gridOf m).M % 2 = 0 := by change (1024 * ((gridOf m).B + 2)) % 2 = 0; omega
  have hpB_val : pB.val = (17 * i.val + 9) * (gridOf m).M := rfl
  have hpB_pos : 0 < pB.val := by rw [hpB_val]; exact Nat.mul_pos (by omega) hMp
  have hprev_val : ((gridOf m).mainPrev pB).val = (17 * i.val + 9) * (gridOf m).M - 1 := by
    rw [(gridOf m).mainPrev_val_pos hpB_pos, hpB_val]
  have hpB_lt : pB.val < 17 * m * (gridOf m).M := by
    rw [hpB_val]; exact Nat.mul_lt_mul_of_pos_right (by omega) hMp
  have hprev_lt : ((gridOf m).mainPrev pB).val < 17 * m * (gridOf m).M := by omega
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
  have hbig : 17 * m * (gridOf m).M < (17 * m + 1) * (gridOf m).M + (gridOf m).M / 2 + 1 := by
    have := Nat.mul_lt_mul_of_pos_right (show 17 * m < 17 * m + 1 by omega) hMp; omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold activeSlot; rw [hdivB, hmodB]; unfold activeSlotAux
    by_cases hi : 0 < i.val
    · rw [dite_eq_left ⟨i.isLt, hi, by omega, by omega⟩]
    · rw [dite_eq_right (by omega)]; exact Fin.ext (by dsimp only; omega)
  · unfold activeSlot; rw [hdivP, hmodP]; unfold activeSlotAux
    by_cases hi : 0 < i.val
    · rw [dite_eq_left ⟨i.isLt, hi, by omega, by omega⟩]
    · rw [dite_eq_right (by omega)]; exact Fin.ext (by dsimp only; omega)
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

end CycleSkeleton

end MinkowskiBilliard.V3
