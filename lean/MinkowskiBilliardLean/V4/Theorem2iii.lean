module

public import MinkowskiBilliardLean.V4.LinearTailCoeff
public import MinkowskiBilliardLean.V4.IntervalAssembly
public import MinkowskiBilliardLean.V4.SpecGate
public import MinkowskiBilliardLean.V4.NonagonReversed
public import MinkowskiBilliardLean.V4.Theorem2ii
public import MinkowskiBilliardLean.V3.Witness
public import MinkowskiBilliardLean.SwitchGraph
public import MinkowskiBilliardLean.ConvexGluing

/-! Completion of Theorem 2(iii) (`V4.LinearPeriodTails`, `V4.Theorem2iii`, `V4.Theorem2`):
Switch walls, global convex table via `ConvexGluing.glue_finite`, exact interval-wise
dependency cancellation (`V4.IntervalData.dep`) for both `ν = m` and `ν = m + 1`,
and realization via `Caps.realize_dual` + `V4.IntervalData.convex_family`. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function Real
open scoped ContDiff RealInnerProductSpace
namespace MinkowskiBilliard.V4.LinearTail

open Exchange Smoothing

namespace Spec

variable (S : Spec)

/-! ### Section 1: Parameter Package `Good` and Block/Edge Combinatorics -/

/-- Packaged concrete parameters `(θ, t)` from `exists_full_params`. -/
structure Good (S : Spec) where
  θ : ℝ
  t : ℝ
  hθ0 : 0 < θ
  hθ : θ ≤ 1 / 16
  hθβ : 2 * θ < S.β
  ht : |t| ≤ 1 / 2
  hexJ : exMap θ t (Jv0 θ) = e3
  hexE : exMap θ t e3 = Jv3 θ
  hsupp : ∀ a₁ a₂ : S.Edge, a₁ ≠ a₂ → ⟪S.wallNormal θ t a₁, S.pt θ t a₂ - S.pt θ t a₁⟫ < 0
  horig : ∀ a : S.Edge, ⟪S.wallNormal θ t a, 0 - S.pt θ t a⟫ < 0
  haxes : Caps.Axes (S.vel θ t)
  hblk : ∀ b : S.Block, 0 < S.det2 θ t b ∧ 0 < S.sTheta θ t b ∧ 0 < S.slopeInt θ t b
  hDneg : ∀ a : S.Edge, ∀ l : Fin S.m, ⟪S.DVec θ t a l, S.vel θ t a⟫ < 0
  hdual : ∀ a : S.Edge, Caps.Dual (S.vel θ t a) (S.patch θ t a)

lemma exists_good : Nonempty (Good S) := by
  obtain ⟨θ, t, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := S.exists_full_params
  exact ⟨⟨θ, t, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩⟩

abbrev Param := Fin S.m × Bool → ℝ
abbrev Radius := Ioo (0 : ℝ) (1 / 2)

def tuple (b : S.Block) (x : S.Param) : Fin S.m → ℝ :=
  fun l => x (l, S.active b l)

lemma select_eq_tuple (a : S.Edge) (x : S.Param) :
    Assembly.select S.label a x = S.tuple a.1 x := rfl

lemma step_symm_start (b : S.Block) :
    S.step.symm (S.start b) = S.lastEdge (S.nextBlock.symm b) := by
  have h1 : S.step (S.lastEdge (S.nextBlock.symm b)) = S.start b := by
    unfold step lastEdge start
    rw [Blocks.step_last S.countEdge_pos S.nextBlock, S.nextBlock.apply_symm_apply]
  rw [← h1, Equiv.symm_apply_apply]

lemma step_symm_internal (a : S.Edge) (ha : a.2.val ≠ 0) :
    S.step.symm a = ⟨a.1, ⟨a.2.val - 1, by have := a.2.isLt; omega⟩⟩ := by
  rcases a with ⟨b, ⟨k, hk⟩⟩
  dsimp only at ha ⊢
  have hlt : k - 1 + 1 < S.countEdge b := by omega
  have h1 : S.step ⟨b, ⟨k - 1, by omega⟩⟩ = ⟨b, ⟨k, hk⟩⟩ := by
    unfold step
    rw [Blocks.step_inside S.countEdge_pos S.nextBlock ⟨b, ⟨k - 1, by omega⟩⟩ hlt]
    exact Sigma.ext rfl (heq_of_eq (Fin.ext (by dsimp only; omega)))
  exact S.step.symm_apply_eq.mpr h1.symm

lemma nextBlock_symm_val (b : S.Block) :
    (S.nextBlock.symm b).val = if b.val = 0 then 2 * S.nu - 1 else b.val - 1 := by
  have hnb := S.nextBlock_val (S.nextBlock.symm b)
  rw [S.nextBlock.apply_symm_apply] at hnb
  have hlt := (S.nextBlock.symm b).isLt
  have hb := b.isLt
  have h2nu := S.two_nu_pos
  by_cases h0 : b.val = 0
  · simp only [h0, ↓reduceIte]
    by_contra hne
    have hlt2 : (S.nextBlock.symm b).val + 1 < 2 * S.nu := by omega
    rw [Nat.mod_eq_of_lt hlt2] at hnb; omega
  · simp only [h0, ↓reduceIte]
    by_cases hlast : (S.nextBlock.symm b).val + 1 = 2 * S.nu
    · rw [hlast, Nat.mod_self] at hnb; omega
    · rw [Nat.mod_eq_of_lt (by omega)] at hnb; omega

/-- Unique switch ending the uninterrupted interval starting at `ℓ : S.Block`. -/
def endBlock (ℓ : S.Block) : S.Block :=
  if hE : S.extra = true then
    if ℓ.val = 0 then ⟨2 * S.m - 1, by have := S.hm; have := S.nu_ge; omega⟩
    else if ℓ.val = 2 * S.m - 1 then ⟨2 * S.m, by unfold nu; rw [hE]; simp⟩
    else if ℓ.val = 2 * S.m then ⟨2 * S.m + 1, by unfold nu; rw [hE]; simp; omega⟩
    else if ℓ.val = 2 * S.m + 1 then ⟨0, S.two_nu_pos⟩
    else ⟨2 * S.m - 1 - ℓ.val, by have := S.nu_ge; omega⟩
  else
    ⟨2 * S.m - 1 - ℓ.val, by have := S.hm; have := S.nu_ge; omega⟩

lemma endBlock_val (ℓ : S.Block) :
    (S.endBlock ℓ).val =
      if S.extra = true then
        if ℓ.val = 0 then 2 * S.m - 1
        else if ℓ.val = 2 * S.m - 1 then 2 * S.m
        else if ℓ.val = 2 * S.m then 2 * S.m + 1
        else if ℓ.val = 2 * S.m + 1 then 0
        else 2 * S.m - 1 - ℓ.val
      else 2 * S.m - 1 - ℓ.val := by
  unfold endBlock; split_ifs <;> rfl

lemma endBlock_props (ℓ : S.Block) :
    S.act (S.endBlock ℓ) = S.act ℓ ∧
    S.isB (S.endBlock ℓ) = !(S.isB ℓ) ∧
    S.endBlock ℓ ≠ ℓ := by
  have hℓ := ℓ.isLt; have hm := S.hm
  have hev := S.endBlock_val ℓ
  rcases S.nu_cases with ⟨hE, hnu⟩ | ⟨hE, hnu⟩
  · have hℓ' : ℓ.val < 2 * S.m := by omega
    simp only [hE, Bool.false_eq_true, ↓reduceIte] at hev
    refine ⟨Fin.ext ?_, ?_, fun h => by have := congrArg Fin.val h; omega⟩
    · rw [S.act_val, S.act_val, hev]; split_ifs <;> omega
    · unfold isB; rw [hev]; split_ifs <;> first | rfl | omega
  · have hℓ' : ℓ.val < 2 * S.m + 2 := by omega
    simp only [hE, ↓reduceIte] at hev
    refine ⟨Fin.ext ?_, ?_, fun h => by have hv := congrArg Fin.val h; rw [hev] at hv; split_ifs at hv <;> omega⟩
    · rw [S.act_val, S.act_val, hev]; split_ifs <;> omega
    · unfold isB; rw [hev]; split_ifs <;> first | rfl | omega

private lemma ivBlock_val_eq (b : S.Block) (k : Fin S.m) :
    (S.ivBlock b k).val =
      if S.extra = true then
        if S.active b k then
          if b.val = 2 * S.m ∧ k.val = 0 then 2 * S.m else k.val
        else
          if k.val = 0 ∧ b.val = 2 * S.m + 1 then 2 * S.m + 1 else 2 * S.m - 1 - k.val
      else
        if S.active b k then k.val else 2 * S.m - 1 - k.val := by
  unfold ivBlock; split_ifs <;> rfl

private lemma ivBlock_val_nat (b : S.Block) (k : Fin S.m) :
    (S.ivBlock b k).val =
      if S.extra = true then
        if (if b.val < S.m then decide (k.val ≤ b.val)
            else if b.val < 2 * S.m then decide (k.val < 2 * S.m - 1 - b.val)
            else if b.val = 2 * S.m then decide (k.val = 0)
            else false) = true then
          if b.val = 2 * S.m ∧ k.val = 0 then 2 * S.m else k.val
        else
          if k.val = 0 ∧ b.val = 2 * S.m + 1 then 2 * S.m + 1 else 2 * S.m - 1 - k.val
      else
        if (if b.val < S.m then decide (k.val ≤ b.val)
            else if b.val < 2 * S.m then decide (k.val < 2 * S.m - 1 - b.val)
            else if b.val = 2 * S.m then decide (k.val = 0)
            else false) = true then k.val else 2 * S.m - 1 - k.val := by
  rw [S.ivBlock_val_eq]; rfl

private def actBool (m p k : ℕ) : Bool :=
  if p < m then decide (k ≤ p)
  else if p < 2 * m then decide (k < 2 * m - 1 - p)
  else if p = 2 * m then decide (k = 0)
  else false

private def ivNat (m : ℕ) (ex : Bool) (p k : ℕ) : ℕ :=
  if ex = true then
    if actBool m p k = true then
      if p = 2 * m ∧ k = 0 then 2 * m else k
    else
      if k = 0 ∧ p = 2 * m + 1 then 2 * m + 1 else 2 * m - 1 - k
  else
    if actBool m p k = true then k else 2 * m - 1 - k

private lemma ivNat_k0 (m : ℕ) (hm : 1 ≤ m) (p : ℕ) :
    (p = 2 * m - 2 → ivNat m true p 0 = 0) ∧
    (p = 2 * m - 1 → ivNat m true p 0 = 2 * m - 1) ∧
    (p = 2 * m → ivNat m true p 0 = 2 * m) ∧
    (p = 2 * m + 1 → ivNat m true p 0 = 2 * m + 1) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro rfl; unfold ivNat actBool
    by_cases h1 : 2 * m - 2 < m
    · simp only [h1, ↓reduceIte, Nat.zero_le, decide_true]; split_ifs <;> omega
    · simp only [h1, show 2 * m - 2 < 2 * m by omega, ↓reduceIte,
        show (0 : ℕ) < 2 * m - 1 - (2 * m - 2) by omega, decide_true]; split_ifs <;> omega
  · rintro rfl; unfold ivNat actBool
    simp only [show ¬ 2 * m - 1 < m by omega, show 2 * m - 1 < 2 * m by omega, ↓reduceIte,
      show ¬ (0 : ℕ) < 2 * m - 1 - (2 * m - 1) by omega, decide_false, Bool.false_eq_true, Nat.sub_zero]
    split_ifs <;> omega
  · rintro rfl; unfold ivNat actBool
    simp only [show ¬ 2 * m < m by omega, show ¬ 2 * m < 2 * m by omega, ↓reduceIte, decide_true, and_self]
  · rintro rfl; unfold ivNat actBool
    simp only [show ¬ 2 * m + 1 < m by omega, show ¬ 2 * m + 1 < 2 * m by omega,
      show ¬ 2 * m + 1 = 2 * m by omega, ↓reduceIte, Bool.false_eq_true, and_self]

private lemma iv_end_arith (m : ℕ) (hm : 1 ≤ m) (ex : Bool)
    (l b p k : ℕ)
    (hl : l < if ex then 2 * m + 2 else 2 * m)
    (hb : b < if ex then 2 * m + 2 else 2 * m)
    (hp : p = if b = 0 then (if ex then 2 * m + 1 else 2 * m - 1) else b - 1)
    (hk : k = if l < m then l else if l < 2 * m then 2 * m - 1 - l else 0)
    (hkb : k = if b < m then b else if b < 2 * m then 2 * m - 1 - b else 0)
    (hne : b ≠ l)
    (hprev_iv : ivNat m ex p k = l) :
    b = if ex = true then
      if l = 0 then 2 * m - 1
      else if l = 2 * m - 1 then 2 * m
      else if l = 2 * m then 2 * m + 1
      else if l = 2 * m + 1 then 0
      else 2 * m - 1 - l
    else 2 * m - 1 - l := by
  cases ex
  · simp only [Bool.false_eq_true, ↓reduceIte] at hl hb hp hprev_iv ⊢
    split_ifs at hk hkb <;> omega
  · simp only [↓reduceIte] at hl hb hp hprev_iv ⊢
    have h0 := ivNat_k0 m hm p
    by_cases hl0 : l = 0
    · have hk0 : k = 0 := by split_ifs at hk <;> omega
      subst hk0
      have hb_cases : b = 2 * m - 1 ∨ b = 2 * m ∨ b = 2 * m + 1 := by split_ifs at hkb <;> omega
      rcases hb_cases with rfl | rfl | rfl
      · split_ifs ; omega
      · have hp' : p = 2 * m - 1 := by split_ifs at hp <;> omega
        rw [h0.2.1 hp'] at hprev_iv; omega
      · have hp' : p = 2 * m := by split_ifs at hp <;> omega
        rw [h0.2.2.1 hp'] at hprev_iv; omega
    · by_cases hlm1 : l = 2 * m - 1
      · have hk0 : k = 0 := by split_ifs at hk <;> omega
        subst hk0
        have hb_cases : b = 0 ∨ b = 2 * m ∨ b = 2 * m + 1 := by split_ifs at hkb <;> omega
        rcases hb_cases with rfl | rfl | rfl
        · have hp' : p = 2 * m + 1 := by split_ifs at hp <;> omega
          rw [h0.2.2.2 hp'] at hprev_iv; omega
        · split_ifs ; omega
        · have hp' : p = 2 * m := by split_ifs at hp <;> omega
          rw [h0.2.2.1 hp'] at hprev_iv; omega
      · by_cases hl2m : l = 2 * m
        · have hk0 : k = 0 := by split_ifs at hk <;> omega
          subst hk0
          have hb_cases : b = 0 ∨ b = 2 * m - 1 ∨ b = 2 * m + 1 := by split_ifs at hkb <;> omega
          rcases hb_cases with rfl | rfl | rfl
          · have hp' : p = 2 * m + 1 := by split_ifs at hp <;> omega
            rw [h0.2.2.2 hp'] at hprev_iv; omega
          · have hp' : p = 2 * m - 2 := by split_ifs at hp <;> omega
            rw [h0.1 hp'] at hprev_iv; omega
          · split_ifs ; omega
        · by_cases hl2m1 : l = 2 * m + 1
          · have hk0 : k = 0 := by split_ifs at hk <;> omega
            subst hk0
            have hb_cases : b = 0 ∨ b = 2 * m - 1 ∨ b = 2 * m := by split_ifs at hkb <;> omega
            rcases hb_cases with rfl | rfl | rfl
            · split_ifs ; omega
            · have hp' : p = 2 * m - 2 := by split_ifs at hp <;> omega
              rw [h0.1 hp'] at hprev_iv; omega
            · have hp' : p = 2 * m - 1 := by split_ifs at hp <;> omega
              rw [h0.2.1 hp'] at hprev_iv; omega
          · split_ifs at hk hkb ⊢ <;> omega

private lemma iv_end_back_arith (m : ℕ) (hm : 1 ≤ m) (ex : Bool)
    (l b p k : ℕ)
    (hl : l < if ex then 2 * m + 2 else 2 * m)
    (hb : b = if ex = true then
        if l = 0 then 2 * m - 1
        else if l = 2 * m - 1 then 2 * m
        else if l = 2 * m then 2 * m + 1
        else if l = 2 * m + 1 then 0
        else 2 * m - 1 - l
      else 2 * m - 1 - l)
    (hp : p = if b = 0 then (if ex then 2 * m + 1 else 2 * m - 1) else b - 1)
    (hk : k = if l < m then l else if l < 2 * m then 2 * m - 1 - l else 0) :
    ivNat m ex p k = l := by
  cases ex
  · simp only [Bool.false_eq_true, ↓reduceIte] at hl hb hp ⊢
    unfold ivNat actBool; simp only [Bool.false_eq_true, ↓reduceIte]
    by_cases hlm : l < m
    · have hk' : k = l := by split_ifs at hk; omega
      have hp' : p = 2 * m - 2 - l := by split_ifs at hp <;> omega
      rw [hk', hp']
      by_cases hlt : 2 * m - 2 - l < m
      · simp only [hlt, ↓reduceIte, show l ≤ 2 * m - 2 - l by omega, decide_true]
      · simp only [hlt, show 2 * m - 2 - l < 2 * m by omega, ↓reduceIte,
          show l < 2 * m - 1 - (2 * m - 2 - l) by omega, decide_true]
    · have hk' : k = 2 * m - 1 - l := by split_ifs at hk ; omega
      rw [hk']
      by_cases hb0 : b = 0
      · have hp' : p = 2 * m - 1 := by simp [hb0] at hp; exact hp
        rw [hp']
        simp only [show ¬ 2 * m - 1 < m by omega, show 2 * m - 1 < 2 * m by omega, ↓reduceIte,
          show ¬ 2 * m - 1 - l < 2 * m - 1 - (2 * m - 1) by omega, decide_false, Bool.false_eq_true]
        omega
      · have hp' : p = 2 * m - 2 - l := by split_ifs at hp; omega
        rw [hp']
        simp only [show 2 * m - 2 - l < m by omega, ↓reduceIte,
          show ¬ 2 * m - 1 - l ≤ 2 * m - 2 - l by omega, decide_false, Bool.false_eq_true]
        omega
  · simp only [↓reduceIte] at hl hb hp ⊢
    have h0 := ivNat_k0 m hm p
    by_cases hl0 : l = 0
    · have hk0 : k = 0 := by split_ifs at hk <;> omega
      have hp' : p = 2 * m - 2 := by split_ifs at hb hp <;> omega
      rw [hk0, hl0]; exact h0.1 hp'
    · by_cases hlm1 : l = 2 * m - 1
      · have hk0 : k = 0 := by split_ifs at hk <;> omega
        have hp' : p = 2 * m - 1 := by split_ifs at hb hp <;> omega
        rw [hk0, hlm1]; exact h0.2.1 hp'
      · by_cases hl2m : l = 2 * m
        · have hk0 : k = 0 := by split_ifs at hk <;> omega
          have hp' : p = 2 * m := by split_ifs at hb hp <;> omega
          rw [hk0, hl2m]; exact h0.2.2.1 hp'
        · by_cases hl2m1 : l = 2 * m + 1
          · have hk0 : k = 0 := by split_ifs at hk <;> omega
            have hp' : p = 2 * m + 1 := by split_ifs at hb hp ; omega
            rw [hk0, hl2m1]; exact h0.2.2.2 hp'
          · have hp' : p = 2 * m - 2 - l := by split_ifs at hb hp <;> omega
            unfold ivNat actBool; simp only [↓reduceIte]
            by_cases hlm : l < m
            · have hk' : k = l := by split_ifs at hk; omega
              rw [hk', hp']
              by_cases hlt : 2 * m - 2 - l < m
              · simp only [hlt, ↓reduceIte, show l ≤ 2 * m - 2 - l by omega, decide_true]; split_ifs <;> omega
              · simp only [hlt, show 2 * m - 2 - l < 2 * m by omega, ↓reduceIte,
                  show l < 2 * m - 1 - (2 * m - 2 - l) by omega, decide_true]; split_ifs <;> omega
            · have hk' : k = 2 * m - 1 - l := by split_ifs at hk <;> omega
              rw [hk', hp']
              simp only [show 2 * m - 2 - l < m by omega, ↓reduceIte,
                show ¬ 2 * m - 1 - l ≤ 2 * m - 2 - l by omega, decide_false, Bool.false_eq_true]
              split_ifs <;> omega

lemma ivBlock_boundary (ℓ b : S.Block) :
    (S.ivBlock b (S.act ℓ) = ℓ ∧ S.ivBlock (S.nextBlock.symm b) (S.act ℓ) ≠ ℓ ↔ b = ℓ) ∧
    (S.ivBlock (S.nextBlock.symm b) (S.act ℓ) = ℓ ∧ S.ivBlock b (S.act ℓ) ≠ ℓ ↔ b = S.endBlock ℓ) := by
  have hℓ := ℓ.isLt; have hb := b.isLt; have hm := S.hm
  have hprev := S.nextBlock_symm_val b
  have hactℓ := S.act_val ℓ
  have h2nu : 2 * S.nu = if S.extra then 2 * S.m + 2 else 2 * S.m := by
    rcases S.nu_cases with ⟨hE, hnu⟩ | ⟨hE, hnu⟩ <;> simp [hE, hnu]; omega
  constructor
  · constructor
    · rintro ⟨h1, h2⟩
      by_contra hne
      apply h2
      have hact_ne : S.act ℓ ≠ S.act b := by
        intro heq
        have hself := S.ivBlock_self b; rw [← heq] at hself
        exact hne (hself.symm.trans h1)
      have hst := S.ivBlock_step_other (S.nextBlock.symm b) (S.act ℓ)
        (by rwa [S.nextBlock.apply_symm_apply])
      rw [S.nextBlock.apply_symm_apply] at hst
      exact hst.symm.trans h1
    · rintro rfl
      refine ⟨S.ivBlock_self b, fun h => ?_⟩
      have ha := congrArg (fun x => S.active x (S.act b)) h
      rw [S.ivBlock_active] at ha
      have hstep := S.active_step_self (S.nextBlock.symm b)
      rw [S.nextBlock.apply_symm_apply, ha] at hstep
      cases S.active b (S.act b) <;> simp at hstep
  · constructor
    · rintro ⟨h1, h2⟩
      have hact_eq : S.act b = S.act ℓ := by
        by_contra hne
        have hst := S.ivBlock_step_other (S.nextBlock.symm b) (S.act ℓ)
          (by rw [S.nextBlock.apply_symm_apply]; exact Ne.symm hne)
        rw [S.nextBlock.apply_symm_apply] at hst
        exact h2 (hst.trans h1)
      have hactb := S.act_val b; rw [hact_eq] at hactb
      have h2ne : b ≠ ℓ := fun he => h2 (he ▸ S.ivBlock_self ℓ)
      have h1v := congrArg Fin.val h1
      rw [S.ivBlock_val_nat] at h1v
      apply Fin.ext; rw [S.endBlock_val]
      exact iv_end_arith S.m hm S.extra ℓ.val b.val (S.nextBlock.symm b).val (S.act ℓ).val
        (by omega) (by omega)
        (by rw [hprev]; split_ifs <;> split_ifs at h2nu <;> omega)
        hactℓ hactb (fun hv => h2ne (Fin.ext hv)) h1v
    · rintro rfl
      have ⟨hact_e, _, hne_e⟩ := S.endBlock_props ℓ
      refine ⟨?_, fun h => ?_⟩
      · apply Fin.ext; rw [S.ivBlock_val_nat]
        exact iv_end_back_arith S.m hm S.extra ℓ.val (S.endBlock ℓ).val
          (S.nextBlock.symm (S.endBlock ℓ)).val (S.act ℓ).val
          (by omega) (S.endBlock_val ℓ)
          (by rw [hprev]; split_ifs <;> split_ifs at h2nu <;> omega) hactℓ
      · have hself := S.ivBlock_self (S.endBlock ℓ)
        rw [hact_e] at hself
        exact hne_e (hself.symm.trans h)

/-! ### Section 2: Switch Planes, Exact Switch Jump, and Flat Internal Jumps -/

def NVec (b : S.Block) : S.E := (-2 * S.bVal) • S.wSw (S.baseStart b)
def TVec (b : S.Block) : S.E := (S.swSign b * S.hVal) • S.eSw (S.baseStart b)

lemma NVec_TVec_ortho (b : S.Block) :
    ⟪S.NVec b, S.NVec b⟫ = 4 * S.bVal ^ 2 ∧
    ⟪S.TVec b, S.TVec b⟫ = S.hVal ^ 2 ∧
    ⟪S.NVec b, S.TVec b⟫ = 0 := by
  have ⟨hee, hww, hew⟩ := S.sw_ortho (S.baseStart b)
  have hsq := S.swSign_sq b
  refine ⟨?_, ?_, ?_⟩
  · unfold NVec; rw [real_inner_smul_left, inner_smul_right, hww]; ring
  · unfold TVec; rw [real_inner_smul_left, inner_smul_right, hee]
    linear_combination S.hVal ^ 2 * hsq
  · unfold NVec TVec; rw [real_inner_smul_left, inner_smul_right, real_inner_comm, hew]; ring

def rate (b : S.Block) (x : S.Param) : ℝ :=
  x (S.act b, false) - S.swSign b * x (S.act b, true)

def amp (b : S.Block) (x : S.Param) : ℝ :=
  1 + x (S.act b, false) + S.swSign b * x (S.act b, true)

lemma rate_smooth (b : S.Block) : ContDiff ℝ ∞ (S.rate b) := by
  have hp (j : Fin S.m × Bool) : ContDiff ℝ ∞ (fun x : S.Param => x j) :=
    contDiff_apply ℝ (fun _ : Fin S.m × Bool => ℝ) j
  unfold rate
  exact (hp _).sub (contDiff_const.mul (hp _))

lemma JuBase_prev_eq (b : S.Block) :
    S.JuBase (S.baseStart (S.nextBlock.symm b) + S.baseSides (S.nextBlock.symm b) - 1) =
      S.JuBase (S.baseStart b + S.N - 1) := by
  let bp := S.nextBlock.symm b
  have hbp : S.nextBlock bp = b := S.nextBlock.apply_symm_apply b
  have hmod : (S.baseStart bp + S.baseSides bp - 1) % S.N = (S.baseStart b + S.N - 1) % S.N := by
    have hs := S.baseStart_step bp; rw [hbp] at hs
    have hle := S.baseStart_lt_N bp; have hbs := S.baseSides_ge3 bp; have hN := S.N_ge7
    by_cases heq : S.baseStart bp + S.baseSides bp = S.N
    · rw [heq, Nat.mod_self] at hs; rw [heq, ← hs, zero_add]
    · have hlt : S.baseStart bp + S.baseSides bp < S.N := by omega
      rw [Nat.mod_eq_of_lt hlt] at hs
      rw [← hs, show S.baseStart bp + S.baseSides bp + S.N - 1 =
          (S.baseStart bp + S.baseSides bp - 1) + S.N by omega, Nat.add_mod_right]
  have hper (j : ℕ) : S.JuBase (j % S.N) = S.JuBase j := by
    have hN : (S.N : ℝ) ≠ 0 := by have := S.N_ge7; positivity
    have hdiv : (j : ℝ) = ((j % S.N : ℕ) : ℝ) + ((j / S.N : ℕ) : ℝ) * (S.N : ℝ) := by
      have := Nat.mod_add_div j S.N
      have h' : (j : ℝ) = ((j % S.N + S.N * (j / S.N) : ℕ) : ℝ) := by exact_mod_cast this.symm
      push_cast at h'; linarith
    have hang : 2 * (j : ℝ) * S.β =
        2 * ((j % S.N : ℕ) : ℝ) * S.β + ((j / S.N : ℕ) : ℝ) * (2 * Real.pi) := by
      rw [hdiv]; unfold β; field_simp
    unfold JuBase; rw [hang, Real.cos_add_nat_mul_two_pi, Real.sin_add_nat_mul_two_pi]
  rw [← hper _, hmod, hper _]

def mom (g : Good S) (a : S.Edge) (x : S.Param) : S.E :=
  S.patchVec g.θ g.t a (S.tuple a.1 x)

def jump (g : Good S) (a : S.Edge) (x : S.Param) : S.E :=
  S.mom g (S.step.symm a) x - S.mom g a x

lemma pull_apply (g : Good S) (a : S.Edge) (x : S.Param) :
    Assembly.pull S.label (S.patch g.θ g.t) a x = innerSL ℝ (S.mom g a x) := rfl

lemma jump_apply (g : Good S) (a : S.Edge) (x : S.Param) :
    Assembly.pull S.label (S.patch g.θ g.t) (S.step.symm a) x -
      Assembly.pull S.label (S.patch g.θ g.t) a x = innerSL ℝ (S.jump g a x) := by
  rw [pull_apply, pull_apply, jump, map_sub]

/-- Exact factorization of the momentum jump across switch `start b`. -/
theorem jump_start (g : Good S) (b : S.Block) (x : S.Param) :
    S.jump g (S.start b) x = S.amp b x • (S.NVec b + S.rate b x • S.TVec b) := by
  let bp := S.nextBlock.symm b
  have hbp : S.nextBlock bp = b := S.nextBlock.apply_symm_apply b
  have hsymm : S.step.symm (S.start b) = S.lastEdge bp := S.step_symm_start b
  unfold jump mom
  rw [hsymm]
  unfold patchVec
  rw [S.GVec_last, S.GVec_start, smul_zero, add_zero, smul_zero, add_zero]
  have hv_diff : S.vel g.θ g.t (S.lastEdge bp) - S.vel g.θ g.t (S.start b) = S.NVec b := by
    have := S.wallNormal_start g.θ g.t b
    unfold wallNormal at this; rw [hsymm] at this; exact this
  have hfr_diff :
      ∑ l : Fin S.m, (S.tuple bp x l • S.frame g.θ g.t (S.lastEdge bp) l -
        S.tuple b x l • S.frame g.θ g.t (S.start b) l) =
      S.tuple bp x (S.act b) • (-S.JuBase (S.baseStart b + S.N - 1)) -
        S.tuple b x (S.act b) • (S.swSign b • S.JuBase (S.baseStart b)) := by
    rw [Finset.sum_eq_single (S.act b)]
    · have hfl := S.frame_last g.hθ0 g.hθ g.hθβ g.ht g.hexJ g.hexE bp (S.act b)
      rw [hbp] at hfl; simp only [↓reduceDIte] at hfl
      have hfs : S.frame g.θ g.t (S.start b) (S.act b) = S.swSign b • S.JuBase (S.baseStart b) := by
        simp [frame, blockFrame, initFrame, start, Blocks.first]
      rw [hfl, hfs, S.JuBase_prev_eq b]
    · intro l _ hne
      have hfl := S.frame_last g.hθ0 g.hθ g.hθβ g.ht g.hexJ g.hexE bp l
      rw [hbp] at hfl; simp only [hne, ↓reduceDIte] at hfl
      have hfs : S.frame g.θ g.t (S.start b) l = S.passiveAxis (S.act b) l hne := by
        simp [frame, blockFrame, initFrame, start, Blocks.first, hne]
      have hact_eq : S.active bp l = S.active b l := by
        have := S.active_step_other bp l (by rwa [hbp]); rw [hbp] at this; exact this.symm
      rw [hfl, hfs]; unfold tuple; rw [hact_eq, sub_self]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hD_diff :
      ∑ l : Fin S.m, ((S.tuple bp x l) ^ 2 • S.DVec g.θ g.t (S.lastEdge bp) l -
        (S.tuple b x l) ^ 2 • S.DVec g.θ g.t (S.start b) l) =
      ((S.tuple bp x (S.act b)) ^ 2 - (S.tuple b x (S.act b)) ^ 2) •
        ((-2 * S.hVal) • S.eSw (S.baseStart b)) := by
    rw [Finset.sum_eq_single (S.act b)]
    · rw [S.DVec_last, hbp, S.DVec_start, ← sub_smul]
    · intro l _ hne
      rw [S.DVec_last, hbp, S.DVec_start]
      have hact_eq : S.active bp l = S.active b l := by
        have := S.active_step_other bp l (by rwa [hbp]); rw [hbp] at this; exact this.symm
      unfold tuple; rw [hact_eq, sub_self]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hsplit :
      (S.vel g.θ g.t (S.lastEdge bp) + (2 * S.rVal) • ∑ l, S.tuple bp x l • S.frame g.θ g.t (S.lastEdge bp) l +
        (1 / 2 : ℝ) • ∑ l, S.tuple bp x l ^ 2 • S.DVec g.θ g.t (S.lastEdge bp) l) -
      (S.vel g.θ g.t (S.start b) + (2 * S.rVal) • ∑ l, S.tuple b x l • S.frame g.θ g.t (S.start b) l +
        (1 / 2 : ℝ) • ∑ l, S.tuple b x l ^ 2 • S.DVec g.θ g.t (S.start b) l) =
      (S.vel g.θ g.t (S.lastEdge bp) - S.vel g.θ g.t (S.start b)) +
      (2 * S.rVal) • ∑ l, (S.tuple bp x l • S.frame g.θ g.t (S.lastEdge bp) l -
        S.tuple b x l • S.frame g.θ g.t (S.start b) l) +
      (1 / 2 : ℝ) • ∑ l, (S.tuple bp x l ^ 2 • S.DVec g.θ g.t (S.lastEdge bp) l -
        S.tuple b x l ^ 2 • S.DVec g.θ g.t (S.start b) l) := by
    simp only [Finset.sum_sub_distrib, smul_sub]; abel
  have hfl_fst : (S.lastEdge bp).1 = bp := rfl
  have hst_fst : (S.start b).1 = b := rfl
  rw [hfl_fst, hst_fst, hsplit, hv_diff, hfr_diff, hD_diff]
  -- Evaluate `tuple bp x (act b)` and `tuple b x (act b)` in terms of `(z, t)` and `isB b`!
  have hact_b : S.active b (S.act b) = !(S.isB b) := S.active_at_switch b
  have hact_bp : S.active bp (S.act b) = S.isB b := by
    have hst := S.active_step_self bp; rw [hbp, hact_b] at hst
    cases h1 : S.active bp (S.act b) <;> cases h2 : S.isB b <;> simp [h1, h2] at hst ⊢
  have hsw := S.sw_dirs (S.baseStart b)
  have h2rb : 2 * S.rVal * S.bVal = S.hVal := by
    unfold rVal hVal; field_simp [S.cVal_pos.ne']
  have h2rc : 2 * S.rVal * S.cVal = 2 * S.bVal := by
    unfold rVal; field_simp [S.cVal_pos.ne']
  unfold tuple amp rate NVec TVec swSign
  rw [hact_b, hact_bp, hsw.2.1, hsw.2.2.2]
  set z := x (S.act b, false)
  set t := x (S.act b, true)
  set e := S.eSw (S.baseStart b)
  set w := S.wSw (S.baseStart b)
  cases S.isB b
  · simp only [Bool.not_false, Bool.false_eq_true, ↓reduceIte]
    have hcoeff_e :
        (2 * S.rVal) * (z * (-S.bVal) - t * S.bVal) + (1 / 2 : ℝ) * ((z ^ 2 - t ^ 2) * (-2 * S.hVal)) =
        (1 + z + (-1) * t) * ((z - (-1) * t) * ((-1) * S.hVal)) := by
      linear_combination (-z - t) * h2rb
    have hcoeff_w :
        (-2 * S.bVal) + (2 * S.rVal) * (z * (-S.cVal) - t * (-S.cVal)) =
        (1 + z + (-1) * t) * (-2 * S.bVal) := by
      linear_combination (t - z) * h2rc
    have hlhs :
        (-2 * S.bVal) • w +
          (2 * S.rVal) • (z • -(S.bVal • e + S.cVal • w) - t • (-1 : ℝ) • ((-S.bVal) • e + S.cVal • w)) +
          (1 / 2 : ℝ) • (z ^ 2 - t ^ 2) • (-2 * S.hVal) • e =
        ((2 * S.rVal) * (z * (-S.bVal) - t * S.bVal) + (1 / 2 : ℝ) * ((z ^ 2 - t ^ 2) * (-2 * S.hVal))) • e +
        ((-2 * S.bVal) + (2 * S.rVal) * (z * (-S.cVal) - t * (-S.cVal))) • w := by module
    have hrhs :
        (1 + z + (-1 : ℝ) * t) • ((-2 * S.bVal) • w + (z - (-1 : ℝ) * t) • ((-1 : ℝ) * S.hVal) • e) =
        ((1 + z + (-1) * t) * ((z - (-1) * t) * ((-1) * S.hVal))) • e +
        ((1 + z + (-1) * t) * (-2 * S.bVal)) • w := by module
    rw [hlhs, hrhs, hcoeff_e, hcoeff_w]
  · simp only [Bool.not_true, ↓reduceIte]
    have hcoeff_e :
        (2 * S.rVal) * (t * (-S.bVal) - z * (-S.bVal)) + (1 / 2 : ℝ) * ((t ^ 2 - z ^ 2) * (-2 * S.hVal)) =
        (1 + z + 1 * t) * ((z - 1 * t) * (1 * S.hVal)) := by
      linear_combination (z - t) * h2rb
    have hcoeff_w :
        (-2 * S.bVal) + (2 * S.rVal) * (t * (-S.cVal) - z * S.cVal) =
        (1 + z + 1 * t) * (-2 * S.bVal) := by
      linear_combination (-t - z) * h2rc
    have hlhs :
        (-2 * S.bVal) • w +
          (2 * S.rVal) • (t • -(S.bVal • e + S.cVal • w) - z • (1 : ℝ) • ((-S.bVal) • e + S.cVal • w)) +
          (1 / 2 : ℝ) • (t ^ 2 - z ^ 2) • (-2 * S.hVal) • e =
        ((2 * S.rVal) * (t * (-S.bVal) - z * (-S.bVal)) + (1 / 2 : ℝ) * ((t ^ 2 - z ^ 2) * (-2 * S.hVal))) • e +
        ((-2 * S.bVal) + (2 * S.rVal) * (t * (-S.cVal) - z * S.cVal)) • w := by module
    have hrhs :
        (1 + z + (1 : ℝ) * t) • ((-2 * S.bVal) • w + (z - (1 : ℝ) * t) • ((1 : ℝ) * S.hVal) • e) =
        ((1 + z + 1 * t) * ((z - 1 * t) * (1 * S.hVal))) • e +
        ((1 + z + 1 * t) * (-2 * S.bVal)) • w := by module
    rw [hlhs, hrhs, hcoeff_e, hcoeff_w]

/-- Frame jump at every internal turn is a scalar multiple of `wallNormal`. -/
lemma frame_jump_internal (g : Good S) (a : S.Edge) (ha : a.2.val ≠ 0) (l : Fin S.m) :
    ∃ c : ℝ, S.frame g.θ g.t (S.step.symm a) l - S.frame g.θ g.t a l =
      c • S.wallNormal g.θ g.t a := by
  have hsymm := S.step_symm_internal a ha
  rcases a with ⟨b, ⟨k, hk⟩⟩
  dsimp only at ha hsymm ⊢
  obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha
  have hprev : S.step.symm ⟨b, ⟨k' + 1, hk⟩⟩ = ⟨b, ⟨k', by omega⟩⟩ := hsymm
  rw [hprev]
  have hwn : S.wallNormal g.θ g.t ⟨b, ⟨k' + 1, hk⟩⟩ =
      S.vel g.θ g.t ⟨b, ⟨k', by omega⟩⟩ - S.vel g.θ g.t ⟨b, ⟨k' + 1, hk⟩⟩ := by
    unfold wallNormal; rw [hprev]
  rw [hwn]
  have hfr : S.frame g.θ g.t ⟨b, ⟨k' + 1, hk⟩⟩ l =
      S.reflE (S.vel g.θ g.t ⟨b, ⟨k', by omega⟩⟩ - S.vel g.θ g.t ⟨b, ⟨k' + 1, hk⟩⟩)
        (S.frame g.θ g.t ⟨b, ⟨k', by omega⟩⟩ l) := rfl
  rw [hfr]; unfold reflE
  refine ⟨2 * ⟪S.vel g.θ g.t ⟨b, ⟨k', by omega⟩⟩ - S.vel g.θ g.t ⟨b, ⟨k' + 1, hk⟩⟩,
      S.frame g.θ g.t ⟨b, ⟨k', by omega⟩⟩ l⟫ /
    ⟪S.vel g.θ g.t ⟨b, ⟨k', by omega⟩⟩ - S.vel g.θ g.t ⟨b, ⟨k' + 1, hk⟩⟩,
      S.vel g.θ g.t ⟨b, ⟨k', by omega⟩⟩ - S.vel g.θ g.t ⟨b, ⟨k' + 1, hk⟩⟩⟫, ?_⟩
  abel

lemma flat_jump (g : Good S) (a : S.Edge) (ha : a.2.val ≠ 0) (x : S.Param) :
    ∃ c : ℝ, S.jump g a x = c • S.wallNormal g.θ g.t a := by
  have hsymm := S.step_symm_internal a ha
  have hblk := g.hblk a.1
  have hD (l : Fin S.m) : ∃ c : ℝ, S.DVec g.θ g.t (S.step.symm a) l - S.DVec g.θ g.t a l =
      c • S.wallNormal g.θ g.t a := by
    rcases a with ⟨b, ⟨k, hk⟩⟩
    dsimp only at ha hsymm ⊢
    obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha
    have hprev : S.step.symm ⟨b, ⟨k' + 1, hk⟩⟩ = ⟨b, ⟨k', by omega⟩⟩ := hsymm
    rw [hprev]; unfold wallNormal; rw [hprev]
    exact S.DVec_jump (g.hblk b).1.ne' (g.hblk b).2.1.ne' l k' hk
  have hG : ∃ c : ℝ, S.GVec g.θ g.t (S.step.symm a) - S.GVec g.θ g.t a =
      c • S.wallNormal g.θ g.t a := by
    rcases a with ⟨b, ⟨k, hk⟩⟩
    dsimp only at ha hsymm ⊢
    obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha
    have hprev : S.step.symm ⟨b, ⟨k' + 1, hk⟩⟩ = ⟨b, ⟨k', by omega⟩⟩ := hsymm
    rw [hprev]; unfold wallNormal; rw [hprev]
    exact S.GVec_jump (g.hblk b).1.ne' (g.hblk b).2.1.ne' k' hk
  choose cf hcf using S.frame_jump_internal g a ha
  choose cD hcD using hD
  obtain ⟨cG, hcG⟩ := hG
  have hsame : (S.step.symm a).1 = a.1 := by rw [hsymm]
  let u := S.tuple a.1 x
  refine ⟨1 + 2 * S.rVal * (∑ l, u l * cf l) + (1 / 2 : ℝ) * (∑ l, u l ^ 2 * cD l) +
      S.HWeight a.1 u * cG, ?_⟩
  unfold jump mom patchVec
  rw [hsame]
  change (S.vel g.θ g.t (S.step.symm a) + (2 * S.rVal) • ∑ l, u l • S.frame g.θ g.t (S.step.symm a) l +
      (1 / 2 : ℝ) • ∑ l, u l ^ 2 • S.DVec g.θ g.t (S.step.symm a) l +
      S.HWeight a.1 u • S.GVec g.θ g.t (S.step.symm a)) -
    (S.vel g.θ g.t a + (2 * S.rVal) • ∑ l, u l • S.frame g.θ g.t a l +
      (1 / 2 : ℝ) • ∑ l, u l ^ 2 • S.DVec g.θ g.t a l +
      S.HWeight a.1 u • S.GVec g.θ g.t a) = _
  have h1 : ∑ l : Fin S.m, u l • S.frame g.θ g.t (S.step.symm a) l -
      ∑ l : Fin S.m, u l • S.frame g.θ g.t a l =
      (∑ l, u l * cf l) • S.wallNormal g.θ g.t a := by
    rw [← Finset.sum_sub_distrib, Finset.sum_smul]
    exact Finset.sum_congr rfl fun l _ => by rw [← smul_sub, hcf l, smul_smul]
  have h2 : ∑ l : Fin S.m, u l ^ 2 • S.DVec g.θ g.t (S.step.symm a) l -
      ∑ l : Fin S.m, u l ^ 2 • S.DVec g.θ g.t a l =
      (∑ l, u l ^ 2 * cD l) • S.wallNormal g.θ g.t a := by
    rw [← Finset.sum_sub_distrib, Finset.sum_smul]
    exact Finset.sum_congr rfl fun l _ => by rw [← smul_sub, hcD l, smul_smul]
  have h3 : S.HWeight a.1 u • S.GVec g.θ g.t (S.step.symm a) -
      S.HWeight a.1 u • S.GVec g.θ g.t a = (S.HWeight a.1 u * cG) • S.wallNormal g.θ g.t a := by
    rw [← smul_sub, hcG, smul_smul]
  have h0 : S.vel g.θ g.t (S.step.symm a) - S.vel g.θ g.t a = S.wallNormal g.θ g.t a := rfl
  calc _ = (S.vel g.θ g.t (S.step.symm a) - S.vel g.θ g.t a) +
        (2 * S.rVal) • (∑ l, u l • S.frame g.θ g.t (S.step.symm a) l - ∑ l, u l • S.frame g.θ g.t a l) +
        (1 / 2 : ℝ) • (∑ l, u l ^ 2 • S.DVec g.θ g.t (S.step.symm a) l - ∑ l, u l ^ 2 • S.DVec g.θ g.t a l) +
        (S.HWeight a.1 u • S.GVec g.θ g.t (S.step.symm a) - S.HWeight a.1 u • S.GVec g.θ g.t a) := by
          simp only [smul_sub]; abel
    _ = S.wallNormal g.θ g.t a + (2 * S.rVal) • (∑ l, u l * cf l) • S.wallNormal g.θ g.t a +
        (1 / 2 : ℝ) • (∑ l, u l ^ 2 * cD l) • S.wallNormal g.θ g.t a +
        (S.HWeight a.1 u * cG) • S.wallNormal g.θ g.t a := by rw [h0, h1, h2, h3]
    _ = _ := by module

/-! ### Section 3: Switch Shifts, Convex Walls, Free Subspaces, and Convex Table -/

def arg (r : ℝ) : ℝ := (1 + r) ^ 2 - 1
def height (r : ℝ) : ℝ := r ^ 2 + 2 * r ^ 3 / 3

def shift (b : S.Block) (r : ℝ) : S.E :=
  (S.AStar / (2 * S.hVal ^ 2) * arg r) • S.TVec b -
  (S.AStar / (8 * S.bVal ^ 2) * height r) • S.NVec b

lemma shift_projections (b : S.Block) (r : ℝ) :
    ⟪S.NVec b, S.shift b r⟫ = -(S.AStar / 2) * height r ∧
    ⟪S.TVec b, S.shift b r⟫ = (S.AStar / 2) * arg r := by
  have ⟨hNN, hTT, hNT⟩ := S.NVec_TVec_ortho b
  have hb : S.bVal ≠ 0 := S.bVal_pos.ne'
  have hh : S.hVal ≠ 0 := S.hVal_pos.ne'
  refine ⟨?_, ?_⟩
  · unfold shift; rw [inner_sub_right, inner_smul_right, inner_smul_right, hNT, hNN]
    field_simp [hb]; ring
  · unfold shift; rw [inner_sub_right, inner_smul_right, inner_smul_right, real_inner_comm (S.NVec b) (S.TVec b), hNT, hTT]
    field_simp [hh]; ring

def place (g : Good S) (a : S.Edge) (x : S.Param) : S.E :=
  S.pt g.θ g.t a + if a.2.val = 0 then S.shift a.1 (S.rate a.1 x) else 0

lemma place_smooth (g : Good S) (a : S.Edge) : ContDiff ℝ ∞ (S.place g a) := by
  have hr := S.rate_smooth a.1
  unfold place
  by_cases h : a.2.val = 0
  · simp only [h, ↓reduceIte, shift, arg, height]
    exact contDiff_const.add (((contDiff_const.mul (((contDiff_const.add hr).pow 2).sub contDiff_const)).smul contDiff_const).sub
      ((contDiff_const.mul ((hr.pow 2).add ((contDiff_const.mul (hr.pow 3)).div_const 3))).smul contDiff_const))
  · simp only [h, ↓reduceIte, add_zero]; exact contDiff_const

@[simp] lemma place_zero (g : Good S) (a : S.Edge) : S.place g a 0 = S.pt g.θ g.t a := by
  simp [place, rate, shift, arg, height]

def level (δ : Radius) (b : S.Block) (y : S.E) : ℝ :=
  ⟪S.NVec b, y⟫ + (S.AStar / 2) * Smoothing.graph δ.val ((2 / S.AStar) * ⟪S.TVec b, y⟫)

lemma level_smooth (δ : Radius) (b : S.Block) : ContDiff ℝ ∞ (S.level δ b) :=
  (innerSL ℝ (S.NVec b)).contDiff.add (contDiff_const.mul
    ((graph_smooth δ.property).comp (contDiff_const.mul (innerSL ℝ (S.TVec b)).contDiff)))

lemma level_diff (δ : Radius) (b : S.Block) (y : S.E) :
    HasFDerivAt (S.level δ b)
      (innerSL ℝ (S.NVec b + rise δ.val ((2 / S.AStar) * ⟪S.TVec b, y⟫) • S.TVec b)) y := by
  have hA : S.AStar ≠ 0 := S.AStar_pos.ne'
  let L := (2 / S.AStar) • innerSL ℝ (S.TVec b)
  have hg := (graph_deriv δ.property (L y)).comp_hasFDerivAt y L.hasFDerivAt
  have hd := (innerSL ℝ (S.NVec b)).hasFDerivAt.add (hg.const_smul (S.AStar / 2))
  have he : innerSL ℝ (S.NVec b) + (S.AStar / 2) • (rise δ.val (L y) • L) =
      innerSL ℝ (S.NVec b + rise δ.val (L y) • S.TVec b) := by
    rw [map_add, map_smul]; congr 1
    rw [smul_comm, show (S.AStar / 2) • L = innerSL ℝ (S.TVec b) by
      unfold L; rw [smul_smul, show S.AStar / 2 * (2 / S.AStar) = 1 by field_simp [hA], one_smul]]
  rw [he] at hd; exact hd

lemma level_contact (δ : Radius) (b : S.Block) :
    ∀ᶠ r in 𝓝 (0 : ℝ), ∀ z : S.E, ⟪S.NVec b, z⟫ = 0 → ⟪S.TVec b, z⟫ = 0 →
      S.level δ b (S.shift b r + z) = 0 ∧
      HasFDerivAt (S.level δ b) (innerSL ℝ (S.NVec b + r • S.TVec b)) (S.shift b r + z) := by
  filter_upwards [graph_local δ.property] with r hr
  intro z hn ht
  have hA : S.AStar ≠ 0 := S.AStar_pos.ne'
  have he : (2 / S.AStar) * ⟪S.TVec b, S.shift b r + z⟫ = (1 + r) ^ 2 - 1 := by
    rw [inner_add_right, ht, add_zero, (S.shift_projections b r).2, arg]; field_simp [hA]
  constructor
  · rw [level, he, hr.2, inner_add_right, hn, add_zero, (S.shift_projections b r).1, height]; ring
  · have hd := S.level_diff δ b (S.shift b r + z); rwa [he, hr.1] at hd

def wall (g : Good S) (δ : Radius) (a : S.Edge) : S.E → ℝ :=
  if a.2.val = 0 then fun y => S.level δ a.1 (y - S.pt g.θ g.t a)
  else fun y => ⟪S.wallNormal g.θ g.t a, y - S.pt g.θ g.t a⟫

lemma wall_smooth (g : Good S) (δ : Radius) (a : S.Edge) : ContDiff ℝ ∞ (S.wall g δ a) := by
  unfold wall; split_ifs
  · exact (S.level_smooth δ a.1).comp (contDiff_id.sub contDiff_const)
  · exact (innerSL ℝ (S.wallNormal g.θ g.t a)).contDiff.comp (contDiff_id.sub contDiff_const)

def twoMap (b : S.Block) : S.E →ₗ[ℝ] ℝ × ℝ :=
  (innerSL ℝ (S.NVec b)).toLinearMap.prod (innerSL ℝ (S.TVec b)).toLinearMap

def oneMap (g : Good S) (a : S.Edge) : S.E →ₗ[ℝ] ℝ :=
  (innerSL ℝ (S.wallNormal g.θ g.t a)).toLinearMap

def free (g : Good S) (a : S.Edge) : Submodule ℝ S.E :=
  if a.2.val = 0 then LinearMap.ker (S.twoMap a.1) else LinearMap.ker (S.oneMap g a)

lemma twoMap_surj (b : S.Block) : Surjective (S.twoMap b) := by
  rintro ⟨r, s⟩
  have ⟨hNN, hTT, hNT⟩ := S.NVec_TVec_ortho b
  have hb := S.bVal_pos.ne'; have hh := S.hVal_pos.ne'
  refine ⟨(r / (4 * S.bVal ^ 2)) • S.NVec b + (s / S.hVal ^ 2) • S.TVec b, Prod.ext ?_ ?_⟩
  · simp only [twoMap, LinearMap.prod_apply, Function.prod, ContinuousLinearMap.coe_coe, innerSL_apply_apply,
      inner_add_right, inner_smul_right, hNN, hNT, mul_zero, add_zero]
    field_simp [hb]
  · simp only [twoMap, LinearMap.prod_apply, Function.prod, ContinuousLinearMap.coe_coe, innerSL_apply_apply,
      inner_add_right, inner_smul_right, real_inner_comm (S.NVec b) (S.TVec b), hTT, hNT, mul_zero, zero_add]
    field_simp [hh]

lemma wallNormal_ne_zero (g : Good S) (a : S.Edge) : S.wallNormal g.θ g.t a ≠ 0 := by
  intro h0
  have := g.horig a
  rw [h0, inner_zero_left] at this
  exact lt_irrefl _ this

lemma oneMap_surj (g : Good S) (a : S.Edge) : Surjective (S.oneMap g a) := by
  intro r
  have hne : ⟪S.wallNormal g.θ g.t a, S.wallNormal g.θ g.t a⟫ ≠ 0 :=
    fun h => S.wallNormal_ne_zero g a (inner_self_eq_zero.mp h)
  refine ⟨(r / ⟪S.wallNormal g.θ g.t a, S.wallNormal g.θ g.t a⟫) • S.wallNormal g.θ g.t a, ?_⟩
  simp only [oneMap, ContinuousLinearMap.coe_coe, innerSL_apply_apply, inner_smul_right]
  exact div_mul_cancel₀ r hne

lemma free_start (g : Good S) (b : S.Block) {z : S.E} (hz : z ∈ S.free g (S.start b)) :
    ⟪S.NVec b, z⟫ = 0 ∧ ⟪S.TVec b, z⟫ = 0 := by
  unfold free at hz; simp only [start, Blocks.first, ↓reduceIte, LinearMap.mem_ker] at hz
  exact ⟨congrArg Prod.fst hz, congrArg Prod.snd hz⟩

lemma free_flat (g : Good S) (a : S.Edge) (ha : a.2.val ≠ 0) {z : S.E} (hz : z ∈ S.free g a) :
    ⟪S.wallNormal g.θ g.t a, z⟫ = 0 := by
  unfold free at hz; simp only [ha, ↓reduceIte, LinearMap.mem_ker] at hz; exact hz

lemma dimension (g : Good S) :
    (∑ a : S.Edge, Module.finrank ℝ (S.free g a)) + Fintype.card S.Block =
      Fintype.card S.Edge * Fintype.card (Fin S.m) := by
  let defect : S.Edge → ℕ := fun a => if a.2.val = 0 then 1 else 0
  have hrank (a : S.Edge) : Module.finrank ℝ (S.free g a) + defect a = S.m := by
    by_cases h : a.2.val = 0
    · have hh := (S.twoMap a.1).finrank_range_add_finrank_ker
      rw [LinearMap.range_eq_top.mpr (S.twoMap_surj a.1), finrank_top, Module.finrank_prod,
        Module.finrank_self, show Module.finrank ℝ S.E = S.m + 1 from finrank_euclideanSpace_fin] at hh
      have hf : S.free g a = LinearMap.ker (S.twoMap a.1) := by unfold free; simp [h]
      rw [hf]; dsimp only [defect]; simp only [h, ↓reduceIte]; omega
    · have hh := (S.oneMap g a).finrank_range_add_finrank_ker
      rw [LinearMap.range_eq_top.mpr (S.oneMap_surj g a), finrank_top, Module.finrank_self,
        show Module.finrank ℝ S.E = S.m + 1 from finrank_euclideanSpace_fin] at hh
      have hf : S.free g a = LinearMap.ker (S.oneMap g a) := by unfold free; simp [h]
      rw [hf]; dsimp only [defect]; simp only [h, ↓reduceIte]; omega
  have hsum_def : ∑ a : S.Edge, defect a = Fintype.card S.Block := by
    rw [Fintype.sum_sigma]
    have hblk (b : S.Block) : ∑ k : Fin (S.countEdge b), defect ⟨b, k⟩ = 1 := by
      rw [Finset.sum_eq_single (⟨0, S.countEdge_pos b⟩ : Fin (S.countEdge b))]
      · simp [defect]
      · intro k _ hk; have hne : k.val ≠ 0 := fun h0 => hk (Fin.ext h0); simp [defect, hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    simp [hblk]
  rw [← hsum_def, ← Finset.sum_add_distrib]
  simp [hrank]

lemma wall_start_locus (g : Good S) (δ : Radius) (b : S.Block) :
    ∀ᶠ r in 𝓝 (0 : ℝ), ∀ z : S.free g (S.start b),
      S.wall g δ (S.start b) (S.pt g.θ g.t (S.start b) + S.shift b r + z.val) = 0 ∧
      fderiv ℝ (S.wall g δ (S.start b)) (S.pt g.θ g.t (S.start b) + S.shift b r + z.val) =
        innerSL ℝ (S.NVec b + r • S.TVec b) := by
  filter_upwards [S.level_contact δ b] with r hr
  intro z
  obtain ⟨hn, ht⟩ := S.free_start g b z.property
  obtain ⟨hz, hd⟩ := hr _ hn ht
  let y := S.pt g.θ g.t (S.start b) + S.shift b r + z.val
  have he : y - S.pt g.θ g.t (S.start b) = S.shift b r + z.val := by unfold y; abel
  rw [← he] at hz hd
  unfold wall; simp only [start, Blocks.first, ↓reduceIte]
  exact ⟨hz, (hd.comp y ((hasFDerivAt_id y).sub_const (S.pt g.θ g.t (S.start b)))).fderiv⟩

lemma wall_flat_locus (g : Good S) (δ : Radius) (a : S.Edge) (ha : a.2.val ≠ 0) (z : S.free g a) :
    S.wall g δ a (S.pt g.θ g.t a + z.val) = 0 ∧
    fderiv ℝ (S.wall g δ a) (S.pt g.θ g.t a + z.val) = innerSL ℝ (S.wallNormal g.θ g.t a) := by
  unfold wall; simp only [ha, ↓reduceIte]
  refine ⟨?_, ((innerSL ℝ (S.wallNormal g.θ g.t a)).hasFDerivAt.comp _
    ((hasFDerivAt_id (S.pt g.θ g.t a + z.val)).sub_const (S.pt g.θ g.t a))).fderiv⟩
  rw [add_sub_cancel_left]; exact S.free_flat g a ha z.property

lemma center_wall (g : Good S) (δ : Radius) (a : S.Edge) :
    S.wall g δ a (S.pt g.θ g.t a) = 0 ∧
    fderiv ℝ (S.wall g δ a) (S.pt g.θ g.t a) = innerSL ℝ (S.wallNormal g.θ g.t a) := by
  rcases a with ⟨b, ⟨_ | k, hk⟩⟩
  · change S.wall g δ (S.start b) (S.pt g.θ g.t (S.start b)) = 0 ∧
      fderiv ℝ (S.wall g δ (S.start b)) (S.pt g.θ g.t (S.start b)) =
        innerSL ℝ (S.wallNormal g.θ g.t (S.start b))
    rw [S.wallNormal_start]
    simpa [shift, arg, height, NVec] using (S.wall_start_locus g δ b).self_of_nhds 0
  · simpa using S.wall_flat_locus g δ ⟨b, ⟨k + 1, hk⟩⟩ (Nat.succ_ne_zero k) 0

lemma wall_convex (g : Good S) (δ : Radius) (a : S.Edge) : ConvexOn ℝ univ (S.wall g δ a) := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ u v hu hv huv
  have he : u • x + v • y - S.pt g.θ g.t a = u • (x - S.pt g.θ g.t a) + v • (y - S.pt g.θ g.t a) := by
    rw [smul_sub, smul_sub, sub_add_sub_comm, ← add_smul, huv, one_smul]
  unfold wall; split_ifs
  · let r := fun z => (2 / S.AStar) * ⟪S.TVec a.1, z - S.pt g.θ g.t a⟫
    have hh := (graph_convex δ.property).2 (mem_univ (r x)) (mem_univ (r y)) hu hv huv
    have hk := mul_le_mul_of_nonneg_left hh (show 0 ≤ S.AStar / 2 by have := S.AStar_pos; linarith)
    simp only [level, he, inner_add_right, inner_smul_right, smul_eq_mul]
    rw [show (2 / S.AStar) * (u * ⟪S.TVec a.1, x - S.pt g.θ g.t a⟫ +
        v * ⟪S.TVec a.1, y - S.pt g.θ g.t a⟫) = u * r x + v * r y by unfold r; ring]
    simp only [r, smul_eq_mul] at hk ⊢
    linear_combination hk
  · simp only [he, inner_add_right, inner_smul_right, smul_eq_mul, le_refl]

lemma wall_negative (g : Good S) (a : S.Edge) (y : S.E)
    (h : ⟪S.wallNormal g.θ g.t a, y - S.pt g.θ g.t a⟫ < 0) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ hr : r ∈ Ioo (0 : ℝ) (1 / 2), S.wall g ⟨r, hr⟩ a y < 0 := by
  by_cases ha : a.2.val = 0
  · have hn : S.NVec a.1 = S.wallNormal g.θ g.t a := by
      have hh : S.start a.1 = a := Sigma.ext rfl (heq_of_eq (Fin.ext ha.symm))
      rw [← hh, S.wallNormal_start]; rfl
    have hl := ((graph_limit ((2 / S.AStar) * ⟪S.TVec a.1, y - S.pt g.θ g.t a⟫)).const_mul
      (S.AStar / 2)).const_add ⟪S.wallNormal g.θ g.t a, y - S.pt g.θ g.t a⟫
    rw [mul_zero, add_zero] at hl
    filter_upwards [hl.eventually (gt_mem_nhds h)] with r hr hδ
    unfold wall; simp only [ha, ↓reduceIte, level, hn]; exact hr
  · exact Eventually.of_forall fun _ _ => by unfold wall; simp only [ha, ↓reduceIte]; exact h

lemma step_ne (g : Good S) (a : S.Edge) : S.step a ≠ a := by
  intro he
  have h1 := S.chord_eq g.hθ0 g.hθ g.ht a
  rw [he, sub_self] at h1
  have hpos := S.len_pos g.hθ0 g.hθ g.ht a
  have hvu := S.vel_unit g.hθ0 g.hθ g.ht a
  have hne : S.len g.θ g.t a • S.vel g.θ g.t a ≠ 0 :=
    smul_ne_zero hpos.ne' (norm_ne_zero_iff.mp (hvu.trans_ne one_ne_zero))
  exact hne h1.symm

lemma contact_data (g : Good S) (δ : Radius) :
    ContactData S.step (S.pt g.θ g.t) (S.wall g δ) := by
  refine supported_contacts (S.step_ne g) (S.wall_smooth g δ) (fun a => (S.center_wall g δ a).1) ?_
  intro i j hne
  rw [(S.center_wall g δ i).2, innerSL_apply_apply]
  exact g.hsupp i j hne

theorem build_table (g : Good S) :
    ∃ (δ : Radius) (Ω : Set S.E), Table Ω ∧ Convex ℝ Ω ∧
      ∀ a : S.Edge, Defining Ω (S.pt g.θ g.t a) (S.wall g δ a) := by
  have he : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ i j : S.Edge, ∀ hr : r ∈ Ioo (0 : ℝ) (1 / 2),
      i ≠ j → S.wall g ⟨r, hr⟩ i (S.pt g.θ g.t j) < 0 := by
    apply eventually_all.mpr; intro i; apply eventually_all.mpr; intro j
    by_cases hij : i = j
    · exact Eventually.of_forall fun _ _ h => (h hij).elim
    · filter_upwards [S.wall_negative g i _ (g.hsupp i j hij)] with r hr hδ _; exact hr hδ
  obtain ⟨r, hδ, h0, hs⟩ := ((eventually_mem_set.mpr (Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2))).and
    ((eventually_all.mpr fun i => S.wall_negative g i _ (g.horig i)).and he)).exists
  let δ : Radius := ⟨r, hδ⟩
  obtain ⟨Ω, ht, hc, hg⟩ := glue_finite (S.pt g.θ g.t) (S.wall g δ)
    (S.wall_smooth g δ) (S.wall_convex g δ) (fun i => h0 i hδ) (fun i j => hs i j hδ)
  refine ⟨δ, Ω, ht, hc, fun a => ⟨(S.center_wall g δ a).1, (S.contact_data g δ).nonzero _, ?_⟩⟩
  exact (hg a).mono fun _ h => ⟨(S.wall_smooth g δ a).contDiffAt, h⟩

theorem on_walls (g : Good S) (δ : Radius) :
    Assembly.OnWalls S.step (Assembly.pull S.label (S.patch g.θ g.t)) (S.place g) (S.free g) (S.wall g δ) := by
  constructor
  · simp only [place_zero]; exact S.contact_data g δ
  · apply eventually_all.mpr; intro a
    suffices hh : ∀ᶠ x in 𝓝 (0 : S.Param), ∀ z : S.free g a,
        S.wall g δ a (S.place g a x + z.val) = 0 ∧
        ∃ c : ℝ, innerSL ℝ (S.jump g a x) = c • fderiv ℝ (S.wall g δ a) (S.place g a x + z.val) by
      filter_upwards [hh] with x hx
      exact ⟨(S.place_smooth g a).contDiffAt, fun z => by rw [S.jump_apply]; exact hx z⟩
    by_cases ha : a.2.val = 0
    · obtain ⟨b, rfl⟩ : ∃ b, a = S.start b := ⟨a.1, Sigma.ext rfl (heq_of_eq (Fin.ext ha))⟩
      have hr : Tendsto (S.rate b) (𝓝 0) (𝓝 0) := by
        simpa [rate] using (S.rate_smooth b).continuous.tendsto 0
      filter_upwards [hr.eventually (S.wall_start_locus g δ b)] with x hx
      intro z
      have hpl : S.place g (S.start b) x = S.pt g.θ g.t (S.start b) + S.shift b (S.rate b x) := by
        unfold place; simp [start, Blocks.first]
      rw [hpl]
      exact ⟨(hx z).1, S.amp b x, by rw [S.jump_start, (hx z).2, map_smul]⟩
    · apply Eventually.of_forall; intro x z
      obtain ⟨c, hc⟩ := S.flat_jump g a ha x
      obtain ⟨hz, hd⟩ := S.wall_flat_locus g δ a ha z
      have hpl : S.place g a x = S.pt g.θ g.t a := by unfold place; simp [ha]
      rw [hpl]; exact ⟨hz, c, by rw [hc, hd, map_smul]⟩

/-! ### Section 4: Exact Interval Dependency (`V4.IntervalData.dep`) -/

def dHWeight (b : S.Block) (l : Fin S.m) (u : Fin S.m → ℝ) : ℝ :=
  if S.active b l then (4 / 3) * S.aCoeff b l * (u l) ^ 3
  else -(S.aCoeff b l * (4 * (u l) ^ 2 + (4 / 3) * (u l) ^ 3))

def colVec (g : Good S) (a : S.Edge) (l : Fin S.m) (u : Fin S.m → ℝ) : S.E :=
  (2 * S.rVal) • S.frame g.θ g.t a l +
  (u l) • S.DVec g.θ g.t a l +
  S.dHWeight a.1 l u • S.GVec g.θ g.t a

lemma col_apply (g : Good S) (a : S.Edge) (l : Fin S.m) (x : S.Param) :
    Assembly.columns S.label (S.patch g.θ g.t) a l x =
      innerSL ℝ (S.colVec g a l (S.tuple a.1 x)) := by
  let u := S.tuple a.1 x
  let e := Pi.basisFun ℝ (Fin S.m) l
  have hline : ∀ s : ℝ, S.patch g.θ g.t a (u + s • e) =
      innerSL ℝ (S.patchVec g.θ g.t a (u + s • e)) := fun _ => rfl
  have hproj (j : Fin S.m) (s : ℝ) : (u + s • e) j = u j + if j = l then s else 0 := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, e, Pi.basisFun_apply]
    by_cases hj : j = l
    · subst hj; simp
    · simp [hj]
  have hd_H : HasDerivAt (fun s : ℝ => S.HWeight a.1 (u + s • e)) (S.dHWeight a.1 l u) 0 := by
    unfold HWeight
    have hterm (j : Fin S.m) :
        HasDerivAt (fun s : ℝ => if S.active a.1 j then S.aCoeff a.1 j * (u + s • e) j ^ 4
          else -(S.aCoeff a.1 j * (4 * (u + s • e) j ^ 3 + (u + s • e) j ^ 4)))
          (if j = l then (if S.active a.1 j then 4 * S.aCoeff a.1 j * u j ^ 3
            else -(S.aCoeff a.1 j * (12 * u j ^ 2 + 4 * u j ^ 3))) else 0) 0 := by
      by_cases hj : j = l
      · subst hj
        simp only [↓reduceIte]
        have hlin : HasDerivAt (fun s : ℝ => (u + s • e) j) 1 0 := by
          have : (fun s : ℝ => (u + s • e) j) = fun s => u j + s := by
            funext s; rw [hproj]; simp
          rw [this]; simpa using (hasDerivAt_id (0 : ℝ)).const_add (u j)
        have hval : (u + (0 : ℝ) • e) j = u j := by simp
        split_ifs
        · have hp4 := (hlin.pow 4).const_mul (S.aCoeff a.1 j)
          rw [hval] at hp4
          convert hp4 using 1; ring
        · have hp3 := (hlin.pow 3).const_mul (4 : ℝ)
          have hp4 := hlin.pow 4
          have hall := ((hp3.add hp4).const_mul (S.aCoeff a.1 j)).neg
          rw [hval] at hall
          convert hall using 1; ring
      · simp only [hj, ↓reduceIte]
        have hconst : (fun s : ℝ => if S.active a.1 j then S.aCoeff a.1 j * (u + s • e) j ^ 4
            else -(S.aCoeff a.1 j * (4 * (u + s • e) j ^ 3 + (u + s • e) j ^ 4))) =
            fun _ => if S.active a.1 j then S.aCoeff a.1 j * u j ^ 4
              else -(S.aCoeff a.1 j * (4 * u j ^ 3 + u j ^ 4)) := by
          funext s; simp only [hproj j s, hj, ↓reduceIte, add_zero]
        rw [hconst]; exact hasDerivAt_const 0 _
    have hsum := (HasDerivAt.fun_sum (u := Finset.univ) fun j _ => hterm j).const_mul (1 / 3 : ℝ)
    rw [Finset.sum_ite_eq' Finset.univ l] at hsum
    simp only [Finset.mem_univ, ↓reduceIte] at hsum
    convert hsum using 1
    unfold dHWeight; split_ifs <;> ring
  have hd_lin : HasDerivAt (fun s : ℝ => ∑ j : Fin S.m, (u + s • e) j • S.frame g.θ g.t a j)
      (S.frame g.θ g.t a l) 0 := by
    have hterm (j : Fin S.m) : HasDerivAt (fun s : ℝ => (u + s • e) j • S.frame g.θ g.t a j)
        (if j = l then S.frame g.θ g.t a j else 0) 0 := by
      by_cases hj : j = l
      · subst hj; simp only [↓reduceIte]
        have : (fun s : ℝ => (u + s • e) j • S.frame g.θ g.t a j) =
            fun s => (u j + s) • S.frame g.θ g.t a j := by funext s; rw [hproj]; simp
        rw [this]
        simpa using ((hasDerivAt_id (0 : ℝ)).const_add (u j)).smul_const (S.frame g.θ g.t a j)
      · simp only [hj, ↓reduceIte]
        have : (fun s : ℝ => (u + s • e) j • S.frame g.θ g.t a j) =
            fun _ => u j • S.frame g.θ g.t a j := by funext s; rw [hproj]; simp [hj]
        rw [this]; exact hasDerivAt_const 0 _
    have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun j _ => hterm j
    rw [Finset.sum_ite_eq' Finset.univ l] at hsum; simpa using hsum
  have hd_quad : HasDerivAt (fun s : ℝ => ∑ j : Fin S.m, (u + s • e) j ^ 2 • S.DVec g.θ g.t a j)
      ((2 * u l) • S.DVec g.θ g.t a l) 0 := by
    have hterm (j : Fin S.m) : HasDerivAt (fun s : ℝ => (u + s • e) j ^ 2 • S.DVec g.θ g.t a j)
        (if j = l then (2 * u j) • S.DVec g.θ g.t a j else 0) 0 := by
      by_cases hj : j = l
      · subst hj; simp only [↓reduceIte]
        have : (fun s : ℝ => (u + s • e) j ^ 2 • S.DVec g.θ g.t a j) =
            fun s => (u j + s) ^ 2 • S.DVec g.θ g.t a j := by funext s; rw [hproj]; simp
        rw [this]
        have h0 : HasDerivAt (fun s : ℝ => u j + s) 1 0 := by
          simpa using (hasDerivAt_id (0 : ℝ)).const_add (u j)
        have h1 : HasDerivAt (fun s : ℝ => (u j + s) ^ 2) (2 * u j) 0 := by
          convert h0.fun_pow 2 using 1; ring
        exact h1.smul_const (S.DVec g.θ g.t a j)
      · simp only [hj, ↓reduceIte]
        have : (fun s : ℝ => (u + s • e) j ^ 2 • S.DVec g.θ g.t a j) =
            fun _ => u j ^ 2 • S.DVec g.θ g.t a j := by funext s; rw [hproj]; simp [hj]
        rw [this]; exact hasDerivAt_const 0 _
    have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun j _ => hterm j
    rw [Finset.sum_ite_eq' Finset.univ l] at hsum; simpa using hsum
  have hd_vec : HasDerivAt (fun s : ℝ => S.patchVec g.θ g.t a (u + s • e)) (S.colVec g a l u) 0 := by
    unfold patchVec colVec
    have hcomb := (((hasDerivAt_const (0 : ℝ) (S.vel g.θ g.t a)).add
      (hd_lin.const_smul (2 * S.rVal))).add
      (hd_quad.const_smul (1 / 2 : ℝ))).add
      (hd_H.smul_const (S.GVec g.θ g.t a))
    convert hcomb using 1
    have hhalf : (1 / 2 : ℝ) * (2 * u l) = u l := by ring
    rw [zero_add, smul_smul, hhalf]
  have hd_patch : HasDerivAt (fun s : ℝ => S.patch g.θ g.t a (u + s • e))
      (innerSL ℝ (S.colVec g a l u)) 0 :=
    (innerSL ℝ : S.E →L[ℝ] S.E →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt 0 hd_vec
  have hcomp : HasDerivAt (fun s : ℝ => S.patch g.θ g.t a (u + s • e))
      (fderiv ℝ (S.patch g.θ g.t a) u e) 0 := by
    have hp_diff : DifferentiableAt ℝ (S.patch g.θ g.t a) u :=
      (S.patch_smooth g.θ g.t a).differentiable (by simp) u
    have hlin : HasDerivAt (fun s : ℝ => u + s • e) e 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add u
    have hu0 : u + (0 : ℝ) • e = u := by simp
    have hfd : HasFDerivAt (S.patch g.θ g.t a) (fderiv ℝ (S.patch g.θ g.t a) u) (u + (0 : ℝ) • e) := by
      rw [hu0]; exact hp_diff.hasFDerivAt
    exact hfd.comp_hasDerivAt 0 hlin
  exact hcomp.unique hd_patch

lemma colVec_jump_internal (g : Good S) (a : S.Edge) (ha : a.2.val ≠ 0) (l : Fin S.m) (x : S.Param) :
    ∃ c : ℝ, S.colVec g (S.step.symm a) l (S.tuple (S.step.symm a).1 x) -
      S.colVec g a l (S.tuple a.1 x) = c • S.wallNormal g.θ g.t a := by
  have hsymm := S.step_symm_internal a ha
  have hsame : (S.step.symm a).1 = a.1 := by rw [hsymm]
  obtain ⟨cf, hcf⟩ := S.frame_jump_internal g a ha l
  have hD : ∃ c : ℝ, S.DVec g.θ g.t (S.step.symm a) l - S.DVec g.θ g.t a l =
      c • S.wallNormal g.θ g.t a := by
    rcases a with ⟨b, ⟨k, hk⟩⟩
    dsimp only at ha hsymm ⊢
    obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha
    have hprev : S.step.symm ⟨b, ⟨k' + 1, hk⟩⟩ = ⟨b, ⟨k', by omega⟩⟩ := hsymm
    rw [hprev]; unfold wallNormal; rw [hprev]
    exact S.DVec_jump (g.hblk b).1.ne' (g.hblk b).2.1.ne' l k' hk
  have hG : ∃ c : ℝ, S.GVec g.θ g.t (S.step.symm a) - S.GVec g.θ g.t a =
      c • S.wallNormal g.θ g.t a := by
    rcases a with ⟨b, ⟨k, hk⟩⟩
    dsimp only at ha hsymm ⊢
    obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha
    have hprev : S.step.symm ⟨b, ⟨k' + 1, hk⟩⟩ = ⟨b, ⟨k', by omega⟩⟩ := hsymm
    rw [hprev]; unfold wallNormal; rw [hprev]
    exact S.GVec_jump (g.hblk b).1.ne' (g.hblk b).2.1.ne' k' hk
  obtain ⟨cD, hcD⟩ := hD
  obtain ⟨cG, hcG⟩ := hG
  let u := S.tuple a.1 x
  refine ⟨2 * S.rVal * cf + u l * cD + S.dHWeight a.1 l u * cG, ?_⟩
  unfold colVec; rw [hsame]
  calc _ = (2 * S.rVal) • (S.frame g.θ g.t (S.step.symm a) l - S.frame g.θ g.t a l) +
        u l • (S.DVec g.θ g.t (S.step.symm a) l - S.DVec g.θ g.t a l) +
        S.dHWeight a.1 l u • (S.GVec g.θ g.t (S.step.symm a) - S.GVec g.θ g.t a) := by
          simp only [smul_sub]; abel
    _ = (2 * S.rVal) • (cf • S.wallNormal g.θ g.t a) +
        u l • (cD • S.wallNormal g.θ g.t a) +
        S.dHWeight a.1 l u • (cG • S.wallNormal g.θ g.t a) := by rw [hcf, hcD, hcG]
    _ = _ := by module

/-- Exact interval-wise row-sum cancellation (`V4.IntervalData.dep`) for ALL `x` and `z`! -/
theorem interval_dep (g : Good S) (x : S.Param) (z : (a : S.Edge) → S.free g a) :
    rowSums S.iv (fun r => Assembly.columns S.label (S.patch g.θ g.t) r.1 r.2 x
      ((S.place g (S.step r.1) x + (z (S.step r.1)).val) - (S.place g r.1 x + (z r.1).val))) = 0 := by
  ext ℓ
  change (∑ r : S.Edge × Fin S.m, if S.iv r = ℓ then
    Assembly.columns S.label (S.patch g.θ g.t) r.1 r.2 x
      ((S.place g (S.step r.1) x + (z (S.step r.1)).val) - (S.place g r.1 x + (z r.1).val)) else 0) = 0
  let k₀ := S.act ℓ
  -- Step 1: Collapse the double sum over `(a, k)` to `k = k₀` using `ivBlock_act`.
  rw [Fintype.sum_prod_type]
  have hcol_k (a : S.Edge) :
      (∑ k : Fin S.m, if S.iv (a, k) = ℓ then
        Assembly.columns S.label (S.patch g.θ g.t) a k x
          ((S.place g (S.step a) x + (z (S.step a)).val) - (S.place g a x + (z a).val)) else 0) =
      if S.ivBlock a.1 k₀ = ℓ then
        ⟪S.colVec g a k₀ (S.tuple a.1 x),
          (S.place g (S.step a) x + (z (S.step a)).val) - (S.place g a x + (z a).val)⟫ else 0 := by
    rw [Finset.sum_eq_single k₀]
    · rw [S.col_apply, innerSL_apply_apply]; rfl
    · intro k _ hne
      have hniv : S.iv (a, k) ≠ ℓ := fun h => hne ((S.ivBlock_act a.1 k).symm.trans (congrArg S.act h))
      simp [hniv]
    · intro h; exact absurd (Finset.mem_univ k₀) h
  simp_rw [hcol_k]
  -- Step 2: Split `place + z` into `pt` (bulk) + `yOff` (shift + z).
  let yOff : S.Edge → S.E := fun a =>
    (if a.2.val = 0 then S.shift a.1 (S.rate a.1 x) else 0) + (z a).val
  have hsplit_e (a : S.Edge) :
      (S.place g (S.step a) x + (z (S.step a)).val) - (S.place g a x + (z a).val) =
      (S.pt g.θ g.t (S.step a) - S.pt g.θ g.t a) + (yOff (S.step a) - yOff a) := by
    unfold place yOff; abel
  simp_rw [hsplit_e, inner_add_right, ite_add_zero, Finset.sum_add_distrib]
  -- Step 3: Evaluate the bulk `pt` sum.
  let s₀ := !(S.isB ℓ)
  let x₀ := x (k₀, s₀)
  have hbulk_blk (b : S.Block) (hb : S.ivBlock b k₀ = ℓ) :
      ∑ k : Fin (S.countEdge b),
        ⟪S.colVec g ⟨b, k⟩ k₀ (S.tuple b x), S.pt g.θ g.t (S.step ⟨b, k⟩) - S.pt g.θ g.t ⟨b, k⟩⟫ =
      -2 * (S.AStar / (S.ivLen ℓ : ℝ)) * x₀ +
        (if s₀ then (4 / 3) * (S.AStar / (S.ivLen ℓ : ℝ)) * x₀ ^ 3
         else -((S.AStar / (S.ivLen ℓ : ℝ)) * (4 * x₀ ^ 2 + (4 / 3) * x₀ ^ 3))) := by
    have hact : S.active b k₀ = s₀ := by
      have h1 := S.ivBlock_active b k₀; rw [hb, S.active_at_switch ℓ] at h1; exact h1.symm
    have htu : S.tuple b x k₀ = x₀ := by unfold tuple; rw [hact]
    have haC : S.aCoeff b k₀ = S.AStar / (S.ivLen ℓ : ℝ) := by unfold aCoeff; rw [hb]
    have hterm (k : Fin (S.countEdge b)) :
        ⟪S.colVec g ⟨b, k⟩ k₀ (S.tuple b x), S.pt g.θ g.t (S.step ⟨b, k⟩) - S.pt g.θ g.t ⟨b, k⟩⟫ =
        x₀ * (S.len g.θ g.t ⟨b, k⟩ * ⟪S.DVec g.θ g.t ⟨b, k⟩ k₀, S.vel g.θ g.t ⟨b, k⟩⟫) +
        S.dHWeight b k₀ (S.tuple b x) * (S.len g.θ g.t ⟨b, k⟩ * ⟪S.GVec g.θ g.t ⟨b, k⟩, S.vel g.θ g.t ⟨b, k⟩⟫) := by
      rw [S.chord_eq g.hθ0 g.hθ g.ht ⟨b, k⟩]
      unfold colVec; dsimp only
      rw [inner_smul_right, inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
        real_inner_smul_left, real_inner_comm (S.vel g.θ g.t ⟨b, k⟩) (S.frame g.θ g.t ⟨b, k⟩ k₀),
        (S.frame_ortho g.hθ0 g.hθ g.hθβ g.ht ⟨b, k⟩).1 k₀, htu]
      ring
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum,
      S.DVec_integral (g.hblk b).2.2.ne' k₀, S.GVec_integral (g.hblk b).2.2.ne']
    unfold dHWeight; rw [hact, htu, haC]; ring
  have hbulk :
      (∑ a : S.Edge, if S.ivBlock a.1 k₀ = ℓ then
        ⟪S.colVec g a k₀ (S.tuple a.1 x), S.pt g.θ g.t (S.step a) - S.pt g.θ g.t a⟫ else 0) =
      if S.isB ℓ then -S.AStar * (2 * x (k₀, false) + 4 * x (k₀, false) ^ 2 + (4 / 3) * x (k₀, false) ^ 3)
      else -S.AStar * (2 * x (k₀, true) - (4 / 3) * x (k₀, true) ^ 3) := by
    rw [Fintype.sum_sigma]
    have hsum_b : ∀ b : S.Block,
        (∑ k : Fin (S.countEdge b), if S.ivBlock b k₀ = ℓ then
          ⟪S.colVec g ⟨b, k⟩ k₀ (S.tuple b x), S.pt g.θ g.t (S.step ⟨b, k⟩) - S.pt g.θ g.t ⟨b, k⟩⟫ else 0) =
        if S.ivBlock b k₀ = ℓ then
          (-2 * (S.AStar / (S.ivLen ℓ : ℝ)) * x₀ +
            (if s₀ then (4 / 3) * (S.AStar / (S.ivLen ℓ : ℝ)) * x₀ ^ 3
             else -((S.AStar / (S.ivLen ℓ : ℝ)) * (4 * x₀ ^ 2 + (4 / 3) * x₀ ^ 3)))) else 0 := by
      intro b; by_cases hb : S.ivBlock b k₀ = ℓ
      · simp only [hb, ↓reduceIte]; exact hbulk_blk b hb
      · simp [hb]
    simp_rw [hsum_b, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hcard : (Finset.univ.filter (fun b : S.Block => S.ivBlock b k₀ = ℓ)).card = S.ivLen ℓ := rfl
    have hiv_ne : (S.ivLen ℓ : ℝ) ≠ 0 := by exact_mod_cast (S.ivLen_pos ℓ).ne'
    rw [hcard]
    dsimp only [s₀, x₀]
    by_cases hB : S.isB ℓ = true
    · simp only [hB, Bool.not_true, Bool.false_eq_true, ↓reduceIte]; field_simp [hiv_ne]; ring
    · have hBf : S.isB ℓ = false := Bool.eq_false_iff.mpr hB
      simp only [hBf, Bool.not_false, Bool.false_eq_true, ↓reduceIte]; field_simp [hiv_ne]; ring
  -- Step 4: Evaluate the `yOff` telescoping sum via `Equiv.sum_comp S.step.symm`!
  let c : S.Edge → S.E := fun a => S.colVec g a k₀ (S.tuple a.1 x)
  have htele :
      (∑ a : S.Edge, if S.ivBlock a.1 k₀ = ℓ then ⟪c a, yOff (S.step a) - yOff a⟫ else 0) =
      ∑ a : S.Edge, ⟪(if S.ivBlock (S.step.symm a).1 k₀ = ℓ then c (S.step.symm a) else 0) -
          (if S.ivBlock a.1 k₀ = ℓ then c a else 0), yOff a⟫ := by
    have h1 : (∑ a : S.Edge, if S.ivBlock a.1 k₀ = ℓ then ⟪c a, yOff (S.step a) - yOff a⟫ else 0) =
        (∑ a : S.Edge, if S.ivBlock a.1 k₀ = ℓ then ⟪c a, yOff (S.step a)⟫ else 0) -
        (∑ a : S.Edge, if S.ivBlock a.1 k₀ = ℓ then ⟪c a, yOff a⟫ else 0) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun a _ => by
        by_cases h : S.ivBlock a.1 k₀ = ℓ <;> simp [h, inner_sub_right]
    rw [h1, ← Equiv.sum_comp S.step.symm (fun a => if S.ivBlock a.1 k₀ = ℓ then ⟪c a, yOff (S.step a)⟫ else 0)]
    simp only [Equiv.apply_symm_apply, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun a _ => by
      by_cases h1' : S.ivBlock (S.step.symm a).1 k₀ = ℓ <;> by_cases h2' : S.ivBlock a.1 k₀ = ℓ <;>
        simp [h1', h2', inner_sub_left]
  -- Evaluate `colVec` at `start b` and `lastEdge (prev b)` for `b` with `act b = k₀`.
  have h2rb : 2 * S.rVal * S.bVal = S.hVal := by unfold rVal hVal; field_simp [S.cVal_pos.ne']
  have h2rc : 2 * S.rVal * S.cVal = 2 * S.bVal := by unfold rVal; field_simp [S.cVal_pos.ne']
  have hcol_start_eq (b : S.Block) (hact : S.act b = k₀) :
      c (S.start b) =
        (-S.swSign b) • S.NVec b +
        (-1 - 2 * S.swSign b * x (k₀, !(S.isB b))) • S.TVec b := by
    have hfr : S.frame g.θ g.t (S.start b) k₀ = S.swSign b • S.JuBase (S.baseStart b) := by
      simp [frame, blockFrame, initFrame, start, Blocks.first, hact]
    have hactb : S.active b k₀ = !(S.isB b) := by rw [← hact, S.active_at_switch b]
    have hsw := (S.sw_dirs (S.baseStart b)).2.1
    dsimp only [c]; unfold colVec
    rw [S.GVec_start, smul_zero, add_zero, hfr, S.DVec_start]
    dsimp only [start, Blocks.first]; unfold tuple; rw [hactb, hsw]; unfold NVec TVec
    set u := x (k₀, !(S.isB b)); set e := S.eSw (S.baseStart b); set w := S.wSw (S.baseStart b)
    have hsq := S.swSign_sq b
    have hce : (2 * S.rVal) * (S.swSign b * (-S.bVal)) + u * (-2 * S.hVal) =
        (-1 - 2 * S.swSign b * u) * (S.swSign b * S.hVal) := by
      linear_combination (-S.swSign b) * h2rb + 2 * u * S.hVal * hsq
    have hcw : (2 * S.rVal) * (S.swSign b * S.cVal) = (-S.swSign b) * (-2 * S.bVal) := by
      linear_combination S.swSign b * h2rc
    calc _ = ((2 * S.rVal) * (S.swSign b * (-S.bVal)) + u * (-2 * S.hVal)) • e +
          ((2 * S.rVal) * (S.swSign b * S.cVal)) • w := by module
      _ = ((-1 - 2 * S.swSign b * u) * (S.swSign b * S.hVal)) • e +
          ((-S.swSign b) * (-2 * S.bVal)) • w := by rw [hce, hcw]
      _ = _ := by module
  have hcol_last_eq (b : S.Block) (hact : S.act b = k₀) :
      c (S.lastEdge (S.nextBlock.symm b)) =
        S.NVec b +
        (-S.swSign b * (1 + 2 * x (k₀, S.isB b))) • S.TVec b := by
    let bp := S.nextBlock.symm b
    have hbp : S.nextBlock bp = b := S.nextBlock.apply_symm_apply b
    have hfl := S.frame_last g.hθ0 g.hθ g.hθβ g.ht g.hexJ g.hexE bp k₀
    rw [hbp, hact] at hfl; simp only [↓reduceDIte] at hfl
    have hactbp : S.active bp k₀ = S.isB b := by
      have hst := S.active_step_self bp; rw [hbp, S.active_at_switch b, hact] at hst
      cases h1 : S.active bp k₀ <;> cases h2 : S.isB b <;> simp [h1, h2] at hst ⊢
    have hsw := (S.sw_dirs (S.baseStart b)).2.2.2
    dsimp only [c]; unfold colVec
    rw [S.GVec_last, smul_zero, add_zero, hfl, S.JuBase_prev_eq b, S.DVec_last, hbp]
    dsimp only [lastEdge, Blocks.last]; unfold tuple; rw [hactbp, hsw]; unfold NVec TVec
    set u := x (k₀, S.isB b); set e := S.eSw (S.baseStart b); set w := S.wSw (S.baseStart b)
    have hsq := S.swSign_sq b
    have hce : (2 * S.rVal) * (-S.bVal) + u * (-2 * S.hVal) =
        (-S.swSign b * (1 + 2 * u)) * (S.swSign b * S.hVal) := by
      linear_combination -h2rb + (1 + 2 * u) * S.hVal * hsq
    have hcw : (2 * S.rVal) * (-S.cVal) = -2 * S.bVal := by linear_combination -h2rc
    calc _ = ((2 * S.rVal) * (-S.bVal) + u * (-2 * S.hVal)) • e +
          ((2 * S.rVal) * (-S.cVal)) • w := by module
      _ = ((-S.swSign b * (1 + 2 * u)) * (S.swSign b * S.hVal)) • e +
          (-2 * S.bVal) • w := by rw [hce, hcw]
      _ = _ := by module
  -- Step 5: Every term in `htele` vanishes EXCEPT `a = start ℓ` and `a = start (endBlock ℓ)`!
  have hterm_zero (a : S.Edge) (h1 : a ≠ S.start ℓ) (h2 : a ≠ S.start (S.endBlock ℓ)) :
      ⟪(if S.ivBlock (S.step.symm a).1 k₀ = ℓ then c (S.step.symm a) else 0) -
        (if S.ivBlock a.1 k₀ = ℓ then c a else 0), yOff a⟫ = 0 := by
    by_cases ha : a.2.val = 0
    · obtain ⟨b, rfl⟩ : ∃ b, a = S.start b := ⟨a.1, Sigma.ext rfl (heq_of_eq (Fin.ext ha))⟩
      have hb1 : b ≠ ℓ := fun h => h1 (h ▸ rfl)
      have hb2 : b ≠ S.endBlock ℓ := fun h => h2 (h ▸ rfl)
      have hsymm : S.step.symm (S.start b) = S.lastEdge (S.nextBlock.symm b) := S.step_symm_start b
      have hprev_fst : (S.step.symm (S.start b)).1 = S.nextBlock.symm b := by rw [hsymm]; rfl
      have hbd := S.ivBlock_boundary ℓ b
      have hsf : (S.start b).1 = b := rfl
      rw [hprev_fst, hsf]
      by_cases hA : S.ivBlock b k₀ = ℓ <;> by_cases hB : S.ivBlock (S.nextBlock.symm b) k₀ = ℓ
      · -- Both in `B_ℓ`: `b ≠ ℓ`, so `k₀ ≠ act b`, hence `c(lastEdge (prev b)) = c(start b)`!
        simp only [hA, hB, ↓reduceIte]
        rw [hsymm]
        have hk_ne : k₀ ≠ S.act b := by
          intro heq
          have hself := S.ivBlock_self b; rw [← heq] at hself
          exact hb1 (hself.symm.trans hA)
        let bp := S.nextBlock.symm b
        have hbp : S.nextBlock bp = b := S.nextBlock.apply_symm_apply b
        have hfl := S.frame_last g.hθ0 g.hθ g.hθβ g.ht g.hexJ g.hexE bp k₀
        rw [hbp] at hfl; simp only [hk_ne, ↓reduceDIte] at hfl
        have hfs : S.frame g.θ g.t (S.start b) k₀ = S.passiveAxis (S.act b) k₀ hk_ne := by
          simp [frame, blockFrame, initFrame, start, Blocks.first, hk_ne]
        have hact_eq : S.active bp k₀ = S.active b k₀ := by
          have := S.active_step_other bp k₀ (by rwa [hbp]); rw [hbp] at this; exact this.symm
        have heq_c : c (S.lastEdge bp) = c (S.start b) := by
          dsimp only [c]; unfold colVec
          rw [S.GVec_last, S.GVec_start, smul_zero, add_zero, smul_zero, add_zero,
            hfl, hfs, S.DVec_last, hbp, S.DVec_start]
          change (2 * S.rVal) • S.passiveAxis (S.act b) k₀ hk_ne +
              x (k₀, S.active bp k₀) • (-2 * S.hVal) • S.eSw (S.baseStart b) =
            (2 * S.rVal) • S.passiveAxis (S.act b) k₀ hk_ne +
              x (k₀, S.active b k₀) • (-2 * S.hVal) • S.eSw (S.baseStart b)
          rw [hact_eq]
        rw [heq_c, sub_self, inner_zero_left]
      · exact absurd (hbd.1.mp ⟨hA, hB⟩) hb1
      · exact absurd (hbd.2.mp ⟨hB, hA⟩) hb2
      · simp only [hA, hB, ↓reduceIte]; rw [sub_self, inner_zero_left]
    · have hsame : (S.step.symm a).1 = a.1 := by rw [S.step_symm_internal a ha]
      rw [hsame]
      by_cases hA : S.ivBlock a.1 k₀ = ℓ
      · simp only [hA, ↓reduceIte]
        obtain ⟨κ, hκ⟩ := S.colVec_jump_internal g a ha k₀ x
        have hy : yOff a = (z a).val := by unfold yOff; simp [ha]
        rw [hy]; change ⟪S.colVec g (S.step.symm a) k₀ (S.tuple (S.step.symm a).1 x) -
          S.colVec g a k₀ (S.tuple a.1 x), (z a).val⟫ = 0
        rw [hκ, real_inner_smul_left, S.free_flat g a ha (z a).property, mul_zero]
      · simp only [hA, ↓reduceIte, sub_self, inner_zero_left]
  -- Extract the 2 nonzero terms `a = start ℓ` and `a = start (endBlock ℓ)`!
  have hpair_ne : S.start ℓ ≠ S.start (S.endBlock ℓ) := fun h =>
    (S.endBlock_props ℓ).2.2 (congrArg Sigma.fst h).symm
  have htele2 :
      (∑ a : S.Edge, ⟪(if S.ivBlock (S.step.symm a).1 k₀ = ℓ then c (S.step.symm a) else 0) -
        (if S.ivBlock a.1 k₀ = ℓ then c a else 0), yOff a⟫) =
      ⟪-c (S.start ℓ), yOff (S.start ℓ)⟫ +
      ⟪c (S.lastEdge (S.nextBlock.symm (S.endBlock ℓ))), yOff (S.start (S.endBlock ℓ))⟫ := by
    have hsub : ({S.start ℓ, S.start (S.endBlock ℓ)} : Finset S.Edge) ⊆ Finset.univ := Finset.subset_univ _
    rw [← Finset.sum_subset hsub (fun a _ ha => hterm_zero a
      (fun h => ha (by simp [h]))
      (fun h => ha (by simp [h])))]
    rw [Finset.sum_pair hpair_ne]
    have hbd1 : S.ivBlock ℓ k₀ = ℓ ∧ S.ivBlock (S.nextBlock.symm ℓ) k₀ ≠ ℓ :=
      (S.ivBlock_boundary ℓ ℓ).1.mpr rfl
    have hbd2 : S.ivBlock (S.nextBlock.symm (S.endBlock ℓ)) k₀ = ℓ ∧ S.ivBlock (S.endBlock ℓ) k₀ ≠ ℓ :=
      (S.ivBlock_boundary ℓ (S.endBlock ℓ)).2.mpr rfl
    have h1f : (S.step.symm (S.start ℓ)).1 = S.nextBlock.symm ℓ := by rw [S.step_symm_start]; rfl
    have h2f : (S.step.symm (S.start (S.endBlock ℓ))).1 = S.nextBlock.symm (S.endBlock ℓ) := by
      rw [S.step_symm_start]; rfl
    have h1s : (S.start ℓ).1 = ℓ := rfl
    have h2s : (S.start (S.endBlock ℓ)).1 = S.endBlock ℓ := rfl
    congr 1
    · rw [h1f, h1s]
      simp only [hbd1.1, hbd1.2, ↓reduceIte, zero_sub]
    · rw [h2f, h2s, S.step_symm_start]
      simp only [hbd2.1, hbd2.2, ↓reduceIte, sub_zero]
  -- Evaluate the 2 boundary inner products using `shift_projections` and `free_start`!
  have ⟨hact_e, hisB_e, _⟩ := S.endBlock_props ℓ
  have hsw_e : S.swSign (S.endBlock ℓ) = -S.swSign ℓ := by
    unfold swSign; rw [hisB_e]; cases S.isB ℓ <;> norm_num
  have hrate_e : S.rate (S.endBlock ℓ) x = x (k₀, false) + S.swSign ℓ * x (k₀, true) := by
    unfold rate; rw [hact_e, hsw_e]; ring
  have hterm1 : ⟪-c (S.start ℓ), yOff (S.start ℓ)⟫ =
      (S.AStar / 2) * ((-S.swSign ℓ) * height (S.rate ℓ x) -
        (-1 - 2 * S.swSign ℓ * x (k₀, !(S.isB ℓ))) * arg (S.rate ℓ x)) := by
    have hy : yOff (S.start ℓ) = S.shift ℓ (S.rate ℓ x) + (z (S.start ℓ)).val := by
      unfold yOff; simp [start, Blocks.first]
    have ⟨hzN, hzT⟩ := S.free_start g ℓ (z (S.start ℓ)).property
    have ⟨hshN, hshT⟩ := S.shift_projections ℓ (S.rate ℓ x)
    rw [hy, inner_neg_left, hcol_start_eq ℓ rfl, inner_add_left, real_inner_smul_left,
      real_inner_smul_left, inner_add_right, inner_add_right, hzN, hzT, add_zero, add_zero, hshN, hshT]
    ring
  have hterm2 : ⟪c (S.lastEdge (S.nextBlock.symm (S.endBlock ℓ))), yOff (S.start (S.endBlock ℓ))⟫ =
      (S.AStar / 2) * (-height (S.rate (S.endBlock ℓ) x) +
        (S.swSign ℓ * (1 + 2 * x (k₀, !(S.isB ℓ)))) * arg (S.rate (S.endBlock ℓ) x)) := by
    have hy : yOff (S.start (S.endBlock ℓ)) =
        S.shift (S.endBlock ℓ) (S.rate (S.endBlock ℓ) x) + (z (S.start (S.endBlock ℓ))).val := by
      unfold yOff; simp [start, Blocks.first]
    have ⟨hzN, hzT⟩ := S.free_start g (S.endBlock ℓ) (z (S.start (S.endBlock ℓ))).property
    have ⟨hshN, hshT⟩ := S.shift_projections (S.endBlock ℓ) (S.rate (S.endBlock ℓ) x)
    rw [hy, hcol_last_eq (S.endBlock ℓ) hact_e, hisB_e, hsw_e, inner_add_left, inner_add_right,
      real_inner_smul_left, inner_add_right, hzN, hzT, add_zero, add_zero, hshN, hshT]
    ring
  -- Step 6: Combine bulk + 2 boundary terms -> exact zero!
  rw [hbulk, htele, htele2, hterm1, hterm2, hrate_e]
  unfold rate arg height swSign
  change (if S.isB ℓ then _ else _) + _ = 0
  set zv := x (k₀, false)
  set tv := x (k₀, true)
  cases S.isB ℓ
  · simp only [Bool.not_false, Bool.false_eq_true, ↓reduceIte]; ring
  · simp only [Bool.not_true, ↓reduceIte]; ring

/-! ### Section 5: Realization and Main Theorems `linear_period_tails`, `theorem_2iii`, `theorem_2` -/

theorem realize :
    ∃ F : Gauge (S.m + 1), SmoothNorm F ∧ ∃ Ω, V3.Domain Ω ∧
      OpenFamily F Ω (13 * S.m - 4 + 9 * (S.nu - S.m) + 2 * S.h) := by
  obtain ⟨g⟩ := S.exists_good
  obtain ⟨δ, Ω, hT, hC, hdef⟩ := S.build_table g
  obtain ⟨F, N, hF, hn⟩ := Caps.realize_dual g.haxes (S.patch g.θ g.t) g.hdual
  let : Nonempty S.Edge := ⟨S.start ⟨0, S.two_nu_pos⟩⟩
  have hdata : IntervalData S.step S.label S.iv (S.vel g.θ g.t) (S.patch g.θ g.t)
      (S.place g) (S.free g) (S.wall g δ) := by
    refine ⟨S.labels_valid, S.iv_surjective, S.step_cycle, g.hdual, S.on_walls g δ,
      by simp [mul_comm], S.dimension g, ?_, Eventually.of_forall fun x z => S.interval_dep g x z⟩
    intro a
    rw [S.place_zero, S.place_zero]
    exact ⟨S.len g.θ g.t a, S.len_pos g.hθ0 g.hθ g.ht a, S.chord_eq g.hθ0 g.hθ g.ht a⟩
  have hfam := hdata.convex_family (by have := S.hm; omega : 2 ≤ S.m + 1) hF
    (fun a => (hn a).1) (fun a => (hn a).2) ⟨hT, hC⟩ (fun a => by rw [S.place_zero]; exact hdef a)
  rw [S.card_edge] at hfam
  exact ⟨F, hF, Ω, ⟨hT, hC⟩, hfam⟩

end Spec
end LinearTail

/-- **Linear period tails (`v4.0.0`, Theorem 2(iii) part 1)**:
For every `d ≥ 2` (`m = d - 1 ≥ 1`), every period `q ≥ 13m + 4` and every period
`q ≥ 13m - 4` with `q ≡ m (mod 2)` is realized on a smooth bounded convex table. -/
theorem linear_period_tails : LinearPeriodTails := by
  intro d hd
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 := ⟨d - 1, by omega⟩
  have hm : 1 ≤ m := by omega
  change (∀ q ≥ 13 * m + 4, ∃ F : Gauge (m + 1), SmoothNorm F ∧ ∃ Ω, V3.Domain Ω ∧ OpenFamily F Ω q) ∧
    (∀ q ≥ 13 * m - 4, q % 2 = m % 2 →
      ∃ F : Gauge (m + 1), SmoothNorm F ∧ ∃ Ω, V3.Domain Ω ∧ OpenFamily F Ω q)
  constructor
  · intro q hq
    by_cases hpar : q % 2 = m % 2
    · let S : LinearTail.Spec := ⟨m, hm, false, (q - (13 * m - 4)) / 2⟩
      obtain ⟨F, hF, Ω, hΩ, hfam⟩ := S.realize
      refine ⟨F, hF, Ω, hΩ, ?_⟩
      rwa [show 13 * S.m - 4 + 9 * (S.nu - S.m) + 2 * S.h = q by
        dsimp only [S, LinearTail.Spec.nu]; simp only [Bool.false_eq_true, ↓reduceIte]; omega] at hfam
    · let S : LinearTail.Spec := ⟨m, hm, true, (q - (13 * m + 5)) / 2⟩
      obtain ⟨F, hF, Ω, hΩ, hfam⟩ := S.realize
      refine ⟨F, hF, Ω, hΩ, ?_⟩
      rwa [show 13 * S.m - 4 + 9 * (S.nu - S.m) + 2 * S.h = q by
        dsimp only [S, LinearTail.Spec.nu]; simp only [↓reduceIte]; omega] at hfam
  · intro q hq hpar
    let S : LinearTail.Spec := ⟨m, hm, false, (q - (13 * m - 4)) / 2⟩
    obtain ⟨F, hF, Ω, hΩ, hfam⟩ := S.realize
    refine ⟨F, hF, Ω, hΩ, ?_⟩
    rwa [show 13 * S.m - 4 + 9 * (S.nu - S.m) + 2 * S.h = q by
      dsimp only [S, LinearTail.Spec.nu]; simp only [Bool.false_eq_true, ↓reduceIte]; omega] at hfam

/-- **Theorem 2(iii) (`v4.0.0`)**: Linear period tails + exact 44-flight witness. -/
theorem theorem_2iii : Theorem2iii := ⟨linear_period_tails, V3.Poly.exact_witness⟩

/-- **Theorem 2 (`v4.0.0`)**: Combined 18-branch > 1/650, all odd `q ≥ 9` in `C^2`,
linear period tails `q ≥ 13m + 4` & `q ≥ 13m - 4` (`q ≡ m (mod 2)`), and 44-flight witness. -/
theorem theorem_2 : Theorem2 := ⟨theorem_2i, theorem_2ii, theorem_2iii⟩

end MinkowskiBilliard.V4
