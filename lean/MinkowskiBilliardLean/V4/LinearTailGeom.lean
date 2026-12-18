module

public import MinkowskiBilliardLean.V4.ExchangeBend
public import MinkowskiBilliardLean.CycleSubdivision
public import MinkowskiBilliardLean.AxisCones
public import MinkowskiBilliardLean.PatchClosure

/-! Section 6 (`v4.0.0`, `LinearPeriodTails`):
Combinatorics, regular `(6ν + 1)`-gon base polygon, three small-angle replacement
templates (planar turn chain, 3-turn spatial exchange `S`, 1+3-turn `DS`),
transported orthonormal frames matching across all switches, strict convex support
of every vertex, and distinctness modulo sign (`Caps.Axes`). -/

@[expose] public section
noncomputable section
open Set Filter Topology Function Real
open scoped RealInnerProductSpace
namespace MinkowskiBilliard.V4.LinearTail

open Exchange

/-! ### Part 1: Combinatorial Parameters, Switch List, and Block/Edge Cycle -/

structure Spec where
  m : ℕ
  hm : 1 ≤ m
  extra : Bool
  h : ℕ

namespace Spec

variable (S : Spec)

def nu : ℕ := S.m + if S.extra then 1 else 0

lemma nu_pos : 0 < S.nu := by unfold nu; have := S.hm; split_ifs <;> omega

lemma nu_ge : S.m ≤ S.nu := by unfold nu; split_ifs <;> omega

def N : ℕ := 6 * S.nu + 1

lemma N_ge7 : 7 ≤ S.N := by unfold N; have := S.nu_pos; omega

lemma two_nu_pos : 0 < 2 * S.nu := by have := S.nu_pos; omega

instance : NeZero (2 * S.nu) := ⟨S.two_nu_pos.ne'⟩

abbrev Block := Fin (2 * S.nu)

def nextBlock : Equiv.Perm S.Block := Equiv.addRight 1

lemma nextBlock_val (b : S.Block) :
    (S.nextBlock b).val = (b.val + 1) % (2 * S.nu) := by
  change ((b + (1 : S.Block)).val) = _
  have h1 : (1 : S.Block).val = 1 := by
    have hgt : 1 < 2 * S.nu := by have := S.nu_pos; omega
    exact Nat.mod_eq_of_lt hgt
  rw [Fin.val_add, h1]

lemma nextBlock_cycle : S.nextBlock.IsCycleOn (↑(Finset.univ : Finset S.Block)) := by
  refine ⟨⟨fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _),
    fun _ _ _ _ h => S.nextBlock.injective h,
    fun y _ => ⟨S.nextBlock.symm y, Finset.mem_coe.mpr (Finset.mem_univ _), S.nextBlock.apply_symm_apply y⟩⟩,
    fun x _ y _ => ?_⟩
  have hpow : ∀ n : ℕ, (S.nextBlock ^ n) x = x + Fin.ofNat (2 * S.nu) n := by
    intro n; induction n with
    | zero => ext; simp [Fin.ofNat]
    | succ n ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, ih, nextBlock, Equiv.coe_addRight]; dsimp only; rw [add_assoc]
      congr 1; ext
      simp [Fin.val_add, Fin.ofNat, Nat.add_mod]
  refine ⟨((y - x).val : ℤ), ?_⟩
  change (S.nextBlock ^ (y - x).val) x = y
  rw [hpow]
  have hcast : Fin.ofNat (2 * S.nu) (y - x).val = y - x := by
    ext; simp [Fin.ofNat, Nat.mod_eq_of_lt (y - x).isLt]
  rw [hcast, add_sub_cancel]

lemma nu_cases : (S.extra = false ∧ S.nu = S.m) ∨ (S.extra = true ∧ S.nu = S.m + 1) := by
  unfold nu; cases hE : S.extra <;> simp

/-- Active coordinate `0 .. m-1` switched at the start of block `b`. -/
def act (b : S.Block) : Fin S.m :=
  if h1 : b.val < S.m then ⟨b.val, h1⟩
  else if h2 : b.val < 2 * S.m then ⟨2 * S.m - 1 - b.val, by omega⟩
  else ⟨0, S.hm⟩

/-- `false` for switch `A_i` (`σ = -1`, `z_i → t_i`), `true` for switch `B_i` (`σ = +1`, `t_i → z_i`). -/
def isB (b : S.Block) : Bool :=
  if b.val < S.m then false
  else if b.val < 2 * S.m then true
  else if b.val = 2 * S.m then false
  else true

def swSign (b : S.Block) : ℝ := if S.isB b then 1 else -1

lemma swSign_sq (b : S.Block) : S.swSign b ^ 2 = 1 := by
  unfold swSign; cases S.isB b <;> norm_num

/-- Four block types: `up` (`A_i → A_{i+1}`), `down` (`B_{i+1} → B_i`),
`sameAB` (`A_i → B_i`), `sameBA` (`B_1 → A_1`). -/
inductive Kind
  | up (i : ℕ) (hi : i + 1 < S.m)
  | down (i : ℕ) (hi : i + 1 < S.m)
  | sameAB
  | sameBA

def blockKind (b : S.Block) : S.Kind :=
  if h1 : b.val + 1 < S.m then .up b.val h1
  else if h1' : b.val + 1 = S.m then .sameAB
  else if h2 : b.val + 1 < 2 * S.m then .down (2 * S.m - 2 - b.val) (by omega)
  else if b.val + 1 = 2 * S.m then .sameBA
  else if b.val = 2 * S.m then .sameAB
  else .sameBA

/-- Number of base polygon sides in block `b`: `4` on `A_m → B_m`, `3` on all others. -/
def baseSides (b : S.Block) : ℕ :=
  if b.val + 1 = S.m then 4 else 3

lemma baseSides_le4 (b : S.Block) : S.baseSides b ≤ 4 := by
  unfold baseSides; split_ifs <;> omega

lemma baseSides_ge3 (b : S.Block) : 3 ≤ S.baseSides b := by
  unfold baseSides; split_ifs <;> omega

/-- Starting base-polygon side index of block `b` in `0 .. 6ν`. -/
def baseStart (b : S.Block) : ℕ :=
  3 * b.val + if S.m ≤ b.val then 1 else 0

lemma baseStart_lt_N (b : S.Block) : S.baseStart b + S.baseSides b ≤ S.N := by
  unfold baseStart baseSides N
  have hb := b.isLt; have hm := S.hm
  rcases S.nu_cases with ⟨_, hnu⟩ | ⟨_, hnu⟩ <;> (split_ifs <;> omega)

lemma baseStart_step (b : S.Block) :
    (S.baseStart b + S.baseSides b) % S.N = S.baseStart (S.nextBlock b) := by
  unfold baseStart baseSides N
  rw [nextBlock_val]
  have hb := b.isLt; have hm := S.hm; have hnu := S.nu_ge
  by_cases hlast : b.val + 1 = 2 * S.nu
  · have hsum : 3 * b.val + (if S.m ≤ b.val then 1 else 0) + (if b.val + 1 = S.m then 4 else 3) = 6 * S.nu + 1 := by
      split_ifs <;> omega
    rw [hsum, hlast, Nat.mod_self, Nat.mod_self]; simp [show ¬ S.m ≤ 0 by omega]
  · have hlt : b.val + 1 < 2 * S.nu := by omega
    rw [Nat.mod_eq_of_lt hlt]
    have hsum : 3 * b.val + (if S.m ≤ b.val then 1 else 0) + (if b.val + 1 = S.m then 4 else 3) =
        3 * (b.val + 1) + if S.m ≤ b.val + 1 then 1 else 0 := by
      split_ifs <;> omega
    rw [hsum, Nat.mod_eq_of_lt (by split_ifs <;> omega)]

/-- Number of replacement edges on side `s_1` of block `b` (always `≥ 2`). -/
def repCount (b : S.Block) : ℕ :=
  match S.blockKind b with
  | .up _ _ => 4
  | .down _ _ => 5
  | .sameAB => if b.val + 1 = S.m then 2 else 3
  | .sameBA => if b.val + 1 = 2 * S.m then 2 + 2 * S.h else 2

lemma repCount_ge2 (b : S.Block) : 2 ≤ S.repCount b := by
  unfold repCount
  cases hk : S.blockKind b with
  | up _ _ => simp
  | down _ _ => simp
  | sameAB => simp; split_ifs <;> omega
  | sameBA => simp; split_ifs <;> omega

/-- Total number of flights in block `b`:
`1` (side `s_0`) + `repCount b` (replaced side `s_1`) + (`baseSides b - 2`) (remaining base sides). -/
def countEdge (b : S.Block) : ℕ := S.repCount b + S.baseSides b - 1

lemma countEdge_pos (b : S.Block) : 0 < S.countEdge b := by
  unfold countEdge; have := S.repCount_ge2 b; have := S.baseSides_ge3 b; omega

lemma countEdge_ge4 (b : S.Block) : 4 ≤ S.countEdge b := by
  unfold countEdge; have := S.repCount_ge2 b; have := S.baseSides_ge3 b; omega

lemma countEdge_formula (b : S.Block) :
    S.countEdge b =
      if b.val + 1 < S.m then 6
      else if b.val + 1 = S.m then 5
      else if b.val + 1 < 2 * S.m then 7
      else if b.val + 1 = 2 * S.m then 4 + 2 * S.h
      else if b.val = 2 * S.m then 5
      else 4 := by
  unfold countEdge repCount baseSides blockKind
  have hb := b.isLt; have hm := S.hm
  rcases S.nu_cases with ⟨_, hnu⟩ | ⟨_, hnu⟩ <;> (split_ifs <;> dsimp only <;> omega)

abbrev Edge := Blocks.Pieces S.countEdge

def step : Equiv.Perm S.Edge := Blocks.subdivide S.countEdge_pos S.nextBlock

lemma step_cycle : S.step.IsCycleOn (↑(Finset.univ : Finset S.Edge)) :=
  Blocks.subdivide_cycle S.countEdge_pos S.nextBlock S.nextBlock_cycle

def start (b : S.Block) : S.Edge := Blocks.first S.countEdge_pos b

def lastEdge (b : S.Block) : S.Edge := Blocks.last S.countEdge_pos b

/-- Exact total flight count `13m - 4 + 9(ν - m) + 2h`! -/
theorem card_edge :
    Fintype.card S.Edge = 13 * S.m - 4 + 9 * (S.nu - S.m) + 2 * S.h := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  have hsum : ∀ n ≤ 2 * S.nu,
      (∑ b ∈ Finset.univ.filter (fun b : S.Block => b.val < n), S.countEdge b) =
        if n ≤ S.m - 1 then 6 * n
        else if n = S.m then 6 * (S.m - 1) + 5
        else if n ≤ 2 * S.m - 1 then 6 * (S.m - 1) + 5 + 7 * (n - S.m)
        else if n = 2 * S.m then 13 * S.m - 4 + 2 * S.h
        else if n = 2 * S.m + 1 then 13 * S.m - 4 + 2 * S.h + 5
        else 13 * S.m - 4 + 2 * S.h + 9 := by
    intro n hn
    induction n with
    | zero => simp
    | succ k ih =>
      have hk : k < 2 * S.nu := by omega
      have hfil : Finset.univ.filter (fun b : S.Block => b.val < k + 1) =
          insert ⟨k, hk⟩ (Finset.univ.filter (fun b : S.Block => b.val < k)) := by
        ext b; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
        omega
      have hnot : (⟨k, hk⟩ : S.Block) ∉ Finset.univ.filter (fun b : S.Block => b.val < k) := by simp
      rw [hfil, Finset.sum_insert hnot, ih (by omega), countEdge_formula]
      dsimp only
      have hm := S.hm
      have hnu_le : 2 * S.nu ≤ 2 * S.m + 2 := by
        rcases S.nu_cases with ⟨_, hnu⟩ | ⟨_, hnu⟩ <;> omega
      let f : ℕ → ℕ := fun n =>
        if n ≤ S.m - 1 then 6 * n
        else if n = S.m then 6 * (S.m - 1) + 5
        else if n ≤ 2 * S.m - 1 then 6 * (S.m - 1) + 5 + 7 * (n - S.m)
        else if n = 2 * S.m then 13 * S.m - 4 + 2 * S.h
        else if n = 2 * S.m + 1 then 13 * S.m - 4 + 2 * S.h + 5
        else 13 * S.m - 4 + 2 * S.h + 9
      change (if k + 1 < S.m then 6 else if k + 1 = S.m then 5 else if k + 1 < 2 * S.m then 7
          else if k + 1 = 2 * S.m then 4 + 2 * S.h else if k = 2 * S.m then 5 else 4) + f k = f (k + 1)
      have hf_eq (n : ℕ) : f n =
          if n ≤ S.m - 1 then 6 * n
          else if n = S.m then 6 * (S.m - 1) + 5
          else if n ≤ 2 * S.m - 1 then 6 * (S.m - 1) + 5 + 7 * (n - S.m)
          else if n = 2 * S.m then 13 * S.m - 4 + 2 * S.h
          else if n = 2 * S.m + 1 then 13 * S.m - 4 + 2 * S.h + 5
          else 13 * S.m - 4 + 2 * S.h + 9 := rfl
      by_cases h1 : k + 1 < S.m
      · have hc : (if k + 1 < S.m then 6 else if k + 1 = S.m then 5 else if k + 1 < 2 * S.m then 7
            else if k + 1 = 2 * S.m then 4 + 2 * S.h else if k = 2 * S.m then 5 else 4) = 6 := by split_ifs; rfl
        have ha : f k = 6 * k := by rw [hf_eq]; split_ifs <;> omega
        have hb : f (k + 1) = 6 * (k + 1) := by rw [hf_eq]; split_ifs <;> omega
        omega
      · by_cases h2 : k + 1 = S.m
        · have hc : (if k + 1 < S.m then 6 else if k + 1 = S.m then 5 else if k + 1 < 2 * S.m then 7
              else if k + 1 = 2 * S.m then 4 + 2 * S.h else if k = 2 * S.m then 5 else 4) = 5 := by split_ifs; rfl
          have ha : f k = 6 * k := by rw [hf_eq]; split_ifs <;> omega
          have hb : f (k + 1) = 6 * (S.m - 1) + 5 := by rw [hf_eq]; split_ifs <;> omega
          omega
        · by_cases h3 : k + 1 < 2 * S.m
          · have hc : (if k + 1 < S.m then 6 else if k + 1 = S.m then 5 else if k + 1 < 2 * S.m then 7
                else if k + 1 = 2 * S.m then 4 + 2 * S.h else if k = 2 * S.m then 5 else 4) = 7 := by split_ifs; rfl
            have ha : f k = 6 * (S.m - 1) + 5 + 7 * (k - S.m) := by rw [hf_eq]; split_ifs <;> omega
            have hb : f (k + 1) = 6 * (S.m - 1) + 5 + 7 * (k + 1 - S.m) := by rw [hf_eq]; split_ifs <;> omega
            omega
          · by_cases h4 : k + 1 = 2 * S.m
            · have hc : (if k + 1 < S.m then 6 else if k + 1 = S.m then 5 else if k + 1 < 2 * S.m then 7
                  else if k + 1 = 2 * S.m then 4 + 2 * S.h else if k = 2 * S.m then 5 else 4) = 4 + 2 * S.h := by split_ifs; rfl
              have ha : f k = 6 * (S.m - 1) + 5 + 7 * (k - S.m) := by rw [hf_eq]; split_ifs <;> omega
              have hb : f (k + 1) = 13 * S.m - 4 + 2 * S.h := by rw [hf_eq]; split_ifs <;> omega
              omega
            · by_cases h5 : k = 2 * S.m
              · have hc : (if k + 1 < S.m then 6 else if k + 1 = S.m then 5 else if k + 1 < 2 * S.m then 7
                    else if k + 1 = 2 * S.m then 4 + 2 * S.h else if k = 2 * S.m then 5 else 4) = 5 := by split_ifs; rfl
                have ha : f k = 13 * S.m - 4 + 2 * S.h := by rw [hf_eq]; split_ifs <;> omega
                have hb : f (k + 1) = 13 * S.m - 4 + 2 * S.h + 5 := by rw [hf_eq]; split_ifs <;> omega
                omega
              · have hc : (if k + 1 < S.m then 6 else if k + 1 = S.m then 5 else if k + 1 < 2 * S.m then 7
                    else if k + 1 = 2 * S.m then 4 + 2 * S.h else if k = 2 * S.m then 5 else 4) = 4 := by split_ifs; rfl
                have ha : f k = 13 * S.m - 4 + 2 * S.h + 5 := by rw [hf_eq]; split_ifs <;> omega
                have hb : f (k + 1) = 13 * S.m - 4 + 2 * S.h + 9 := by rw [hf_eq]; split_ifs <;> omega
                omega
  have hall : (Finset.univ : Finset S.Block) = Finset.univ.filter (fun b : S.Block => b.val < 2 * S.nu) := by
    ext b; simp
  rw [hall, hsum (2 * S.nu) le_rfl]
  have hm := S.hm
  rcases S.nu_cases with ⟨_, hnu⟩ | ⟨_, hnu⟩ <;> (rw [hnu]; split_ifs <;> omega)

/-! ### Uninterrupted Intervals of Use and Labels -/

/-- Whether coordinate `k : Fin m` uses `t_k` (`true`) or `z_k` (`false`) inside block `b`. -/
def active (b : S.Block) (k : Fin S.m) : Bool :=
  if b.val < S.m then decide (k.val ≤ b.val)
  else if b.val < 2 * S.m then decide (k.val < 2 * S.m - 1 - b.val)
  else if b.val = 2 * S.m then decide (k.val = 0)
  else false

lemma act_val (b : S.Block) :
    (S.act b).val = if b.val < S.m then b.val else if b.val < 2 * S.m then 2 * S.m - 1 - b.val else 0 := by
  unfold act; split_ifs <;> rfl

lemma active_at_switch (b : S.Block) :
    S.active b (S.act b) = !(S.isB b) := by
  unfold active isB; rw [S.act_val]
  have hb := b.isLt; have hm := S.hm
  rcases S.nu_cases with ⟨_, hnu⟩ | ⟨_, hnu⟩
  · have hb' : b.val < 2 * S.m := by omega
    split_ifs <;> simp_all
  · have hb' : b.val < 2 * S.m + 2 := by omega
    split_ifs <;> simp_all

lemma active_step_self (b : S.Block) :
    S.active (S.nextBlock b) (S.act (S.nextBlock b)) = !(S.active b (S.act (S.nextBlock b))) := by
  rw [active_at_switch]
  unfold active isB; rw [S.act_val, S.nextBlock_val]
  have hb := b.isLt; have hm := S.hm
  by_cases hlast : b.val + 1 = 2 * S.nu
  · rw [hlast, Nat.mod_self]
    rcases S.nu_cases with ⟨_, hnu⟩ | ⟨_, hnu⟩ <;> (split_ifs <;> simp_all <;> omega)
  · rw [Nat.mod_eq_of_lt (by omega)]
    rcases S.nu_cases with ⟨_, hnu⟩ | ⟨_, hnu⟩ <;> (split_ifs <;> simp_all <;> omega)

lemma active_step_other (b : S.Block) (k : Fin S.m) (hk : k ≠ S.act (S.nextBlock b)) :
    S.active (S.nextBlock b) k = S.active b k := by
  have hk' : k.val ≠ (S.act (S.nextBlock b)).val := fun h => hk (Fin.ext h)
  rw [S.act_val, S.nextBlock_val] at hk'
  unfold active; rw [S.nextBlock_val]
  have hb := b.isLt; have hm := S.hm; have hklt := k.isLt
  by_cases hlast : b.val + 1 = 2 * S.nu
  · rw [hlast, Nat.mod_self] at hk' ⊢
    rcases S.nu_cases with ⟨_, hnu⟩ | ⟨_, hnu⟩ <;> (split_ifs at hk' ⊢ <;> simp_all; all_goals omega)
  · rw [Nat.mod_eq_of_lt (by omega)] at hk' ⊢
    rcases S.nu_cases with ⟨_, hnu⟩ | ⟨_, hnu⟩ <;> (split_ifs at hk' ⊢ <;> simp_all <;> omega)

/-- The unique switch `b₀ : Block` where the current uninterrupted interval of use of coordinate `k`
containing block `b` began! -/
def ivBlock (b : S.Block) (k : Fin S.m) : S.Block :=
  if hE : S.extra = true then
    if S.active b k then
      if b.val = 2 * S.m ∧ k.val = 0 then ⟨2 * S.m, by unfold nu; rw [hE]; simp⟩
      else ⟨k.val, by have := k.isLt; have := S.nu_ge; omega⟩
    else
      if k.val = 0 ∧ b.val = 2 * S.m + 1 then ⟨2 * S.m + 1, by unfold nu; rw [hE]; simp; omega⟩
      else ⟨2 * S.m - 1 - k.val, by have := k.isLt; have := S.nu_ge; omega⟩
  else
    if S.active b k then ⟨k.val, by have := k.isLt; have := S.nu_ge; omega⟩
    else ⟨2 * S.m - 1 - k.val, by have := k.isLt; have := S.nu_ge; omega⟩

lemma ivBlock_self (b : S.Block) : S.ivBlock b (S.act b) = b := by
  have hb := b.isLt; have hm := S.hm
  have hval : (S.act b).val = if b.val < S.m then b.val else if b.val < 2 * S.m then 2 * S.m - 1 - b.val else 0 :=
    S.act_val b
  generalize hk : S.act b = k at hval ⊢
  apply Fin.ext
  unfold ivBlock active
  rcases S.nu_cases with ⟨hE, hnu⟩ | ⟨hE, hnu⟩
  · have hb' : b.val < 2 * S.m := by omega
    clear hb hnu hk
    simp only [hE, Bool.false_eq_true, ↓reduceDIte]
    split_ifs at hval ⊢ <;> simp_all; all_goals omega
  · have hb' : b.val < 2 * S.m + 2 := by omega
    clear hb hnu hk
    simp only [hE, ↓reduceDIte]
    split_ifs at hval ⊢ <;> simp_all; all_goals omega

lemma ivBlock_act (b : S.Block) (k : Fin S.m) : S.act (S.ivBlock b k) = k := by
  have hb := b.isLt; have hm := S.hm; have hk := k.isLt
  apply Fin.ext; rw [S.act_val]
  unfold ivBlock active
  rcases S.nu_cases with ⟨hE, hnu⟩ | ⟨hE, hnu⟩
  · have hb' : b.val < 2 * S.m := by omega
    clear hb hnu
    simp only [hE, Bool.false_eq_true, ↓reduceDIte]
    split_ifs <;> simp_all <;> omega
  · have hb' : b.val < 2 * S.m + 2 := by omega
    clear hb hnu
    simp only [hE, ↓reduceDIte]
    split_ifs <;> simp_all <;> omega

lemma ivBlock_active (b : S.Block) (k : Fin S.m) :
    S.active (S.ivBlock b k) k = S.active b k := by
  have h1 : S.active (S.ivBlock b k) (S.act (S.ivBlock b k)) = !(S.isB (S.ivBlock b k)) :=
    S.active_at_switch (S.ivBlock b k)
  rw [S.ivBlock_act] at h1; rw [h1]
  have hb := b.isLt; have hm := S.hm; have hk := k.isLt
  unfold ivBlock isB active
  rcases S.nu_cases with ⟨hE, hnu⟩ | ⟨hE, hnu⟩
  · have hb' : b.val < 2 * S.m := by omega
    clear hb hnu
    simp only [hE, Bool.false_eq_true, ↓reduceDIte]
    split_ifs <;> simp_all <;> omega
  · have hb' : b.val < 2 * S.m + 2 := by omega
    clear hb hnu
    simp only [hE, ↓reduceDIte]
    split_ifs <;> simp_all <;> omega

lemma ivBlock_step_other (b : S.Block) (k : Fin S.m) (hk : k ≠ S.act (S.nextBlock b)) :
    S.ivBlock (S.nextBlock b) k = S.ivBlock b k := by
  have hact := S.active_step_other b k hk
  have hk' : k.val ≠ (S.act (S.nextBlock b)).val := fun h => hk (Fin.ext h)
  rw [S.act_val, S.nextBlock_val] at hk'
  unfold ivBlock
  rw [hact, S.nextBlock_val]
  have hb := b.isLt; have hm := S.hm; have hklt := k.isLt
  rcases S.nu_cases with ⟨hE, hnu⟩ | ⟨hE, hnu⟩
  · simp only [hE, Bool.false_eq_true, ↓reduceDIte]
  · simp only [hE, ↓reduceDIte]
    have hb' : b.val < 2 * S.m + 2 := by omega
    by_cases hlast : b.val + 1 = 2 * S.nu
    · rw [hlast, Nat.mod_self] at hk' ⊢
      have hbl : b.val = 2 * S.m + 1 := by omega
      clear hb hnu hlast
      apply Fin.ext; split_ifs at hk' ⊢ <;> simp_all [active]
    · rw [Nat.mod_eq_of_lt (by omega)] at hk' ⊢
      have hbl : b.val + 1 < 2 * S.m + 2 := by omega
      clear hb hnu hlast
      apply Fin.ext; split_ifs at hk' ⊢ <;> simp_all [active]; all_goals omega

/-- Number of blocks in the uninterrupted interval starting at switch `ℓ : Block`. -/
def ivLen (ℓ : S.Block) : ℕ :=
  (Finset.univ.filter (fun b : S.Block => S.ivBlock b (S.act ℓ) = ℓ)).card

lemma ivLen_pos (ℓ : S.Block) : 0 < S.ivLen ℓ := by
  unfold ivLen
  exact Finset.card_pos.mpr ⟨ℓ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, S.ivBlock_self ℓ⟩⟩

lemma ivLen_lt_two_nu (ℓ : S.Block) : S.ivLen ℓ ≤ 2 * S.nu - 1 := by
  unfold ivLen
  let k := S.act ℓ
  let b' : S.Block := if S.isB ℓ then ⟨k.val, by have := k.isLt; have := S.nu_ge; omega⟩
    else ⟨2 * S.m - 1 - k.val, by have := k.isLt; have := S.nu_ge; omega⟩
  have hne : S.ivBlock b' k ≠ ℓ := by
    intro heq
    have ha := congrArg (fun x => S.active x k) heq
    rw [S.ivBlock_active] at ha
    have h1 : S.active ℓ k = !(S.isB ℓ) := S.active_at_switch ℓ
    have h2 : S.active b' k = S.isB ℓ := by
      dsimp only [b', k]; unfold active
      have hklt := (S.act ℓ).isLt; have hm := S.hm
      cases hB : S.isB ℓ <;> simp only [↓reduceIte, Bool.false_eq_true] <;> split_ifs <;> simp_all <;> omega
    rw [h1, h2] at ha; cases S.isB ℓ <;> simp at ha
  have hss : Finset.univ.filter (fun b : S.Block => S.ivBlock b k = ℓ) ⊆ Finset.univ.erase b' := by
    intro b hb
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
    exact Finset.mem_erase.mpr ⟨fun hbb' => hne (hbb' ▸ hb), Finset.mem_univ _⟩
  have hle := Finset.card_le_card hss
  rw [Finset.card_erase_of_mem (Finset.mem_univ b'), Finset.card_univ, Fintype.card_fin] at hle
  exact hle

/-- Label assignment `Edge × Fin m → Fin m × Bool`. -/
def label (r : S.Edge × Fin S.m) : Fin S.m × Bool := (r.2, S.active r.1.1 r.2)

/-- Interval assignment `Edge × Fin m → Block`. -/
def iv (r : S.Edge × Fin S.m) : S.Block := S.ivBlock r.1.1 r.2

lemma iv_surjective : Surjective S.iv := fun ℓ =>
  ⟨(S.start ℓ, S.act ℓ), S.ivBlock_self ℓ⟩

lemma labels_valid : Assembly.Labels S.step S.label := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨k, s⟩
    let b : S.Block := if s then ⟨k.val, by have := k.isLt; have := S.nu_ge; omega⟩
      else ⟨2 * S.m - 1 - k.val, by have := k.isLt; have := S.nu_ge; omega⟩
    refine ⟨(S.start b, k), ?_⟩
    unfold label start Blocks.first; dsimp only [b]
    congr 1; unfold active; have hk := k.isLt; have hm := S.hm
    cases s <;> simp only [↓reduceIte, Bool.false_eq_true] <;> split_ifs <;> simp_all <;> omega
  · intro i j k l h
    exact congrArg Prod.fst h
  · intro k
    let b : S.Block := ⟨k.val, by have := k.isLt; have := S.nu_ge; omega⟩
    have hb_act : S.act b = k := by
      unfold act; dsimp only [b]; simp only [k.isLt, ↓reduceDIte]
    let b_prev : S.Block := S.nextBlock.symm b
    have hnb : S.nextBlock b_prev = b := S.nextBlock.apply_symm_apply b
    have hstep_last : S.step (S.lastEdge b_prev) = S.start b := by
      unfold step lastEdge start
      rw [Blocks.step_last S.countEdge_pos S.nextBlock b_prev, hnb]
    refine ⟨S.start b, ?_⟩
    have hsymm : S.step.symm (S.start b) = S.lastEdge b_prev := by
      rw [← hstep_last, Equiv.symm_apply_apply]
    rw [hsymm]
    intro heq
    have h2 := congrArg Prod.snd heq
    unfold label start lastEdge Blocks.first Blocks.last at h2
    dsimp only at h2
    have hch := S.active_step_self b_prev
    rw [hnb, hb_act] at hch
    rw [hch] at h2
    cases S.active b_prev k <;> simp at h2

/-! ### Part 2: Regular `(6ν + 1)`-gon Geometry in `V (m + 1)` -/

abbrev E := V (S.m + 1)

def e0 : S.E := EuclideanSpace.single ⟨0, by omega⟩ 1
def e1 : S.E := EuclideanSpace.single ⟨1, by have := S.hm; omega⟩ 1

def extraAxis (r : ℕ) (hr : r + 1 < S.m) : S.E :=
  EuclideanSpace.single ⟨r + 2, by omega⟩ 1

def passiveAxis (i k : Fin S.m) (_hk : k ≠ i) : S.E :=
  if hlt : k.val < i.val then EuclideanSpace.single ⟨k.val + 2, by have := i.isLt; omega⟩ 1
  else EuclideanSpace.single ⟨k.val + 1, by have := k.isLt; omega⟩ 1

private lemma single_inner (i j : Fin (S.m + 1)) :
    ⟪EuclideanSpace.single i (1 : ℝ), EuclideanSpace.single j (1 : ℝ)⟫ = if i = j then 1 else 0 := by
  rw [EuclideanSpace.inner_single_left]
  simp [EuclideanSpace.single, PiLp.single_apply]

lemma e0_e1_ortho :
    ⟪S.e0, S.e0⟫ = 1 ∧ ⟪S.e1, S.e1⟫ = 1 ∧ ⟪S.e0, S.e1⟫ = 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [e0, e1, S.single_inner, Fin.ext_iff]

lemma extraAxis_ortho (r : ℕ) (hr : r + 1 < S.m) :
    ⟪S.extraAxis r hr, S.extraAxis r hr⟫ = 1 ∧
    ⟪S.extraAxis r hr, S.e0⟫ = 0 ∧ ⟪S.extraAxis r hr, S.e1⟫ = 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [extraAxis, e0, e1, S.single_inner, Fin.ext_iff]

lemma passiveAxis_ortho (i k : Fin S.m) (hk : k ≠ i) :
    ⟪S.passiveAxis i k hk, S.passiveAxis i k hk⟫ = 1 ∧
    ⟪S.passiveAxis i k hk, S.e0⟫ = 0 ∧ ⟪S.passiveAxis i k hk, S.e1⟫ = 0 := by
  unfold passiveAxis
  by_cases hlt : k.val < i.val
  · simp only [hlt, ↓reduceDIte]
    refine ⟨?_, ?_, ?_⟩ <;> simp [e0, e1, S.single_inner, Fin.ext_iff]
  · simp only [hlt, ↓reduceDIte]
    have hkpos : 0 < k.val := by have : k.val ≠ i.val := fun h => hk (Fin.ext h); omega
    refine ⟨?_, ?_, ?_⟩
    · simp
    · simp [e0, S.single_inner]
    · simp [e1, S.single_inner, Fin.ext_iff]; omega

lemma passiveAxis_inner (i k₁ k₂ : Fin S.m) (hk₁ : k₁ ≠ i) (hk₂ : k₂ ≠ i) :
    ⟪S.passiveAxis i k₁ hk₁, S.passiveAxis i k₂ hk₂⟫ = if k₁ = k₂ then 1 else 0 := by
  unfold passiveAxis
  by_cases h1 : k₁.val < i.val <;> by_cases h2 : k₂.val < i.val
  · simp only [h1, h2, ↓reduceDIte, S.single_inner]
    by_cases heq : k₁ = k₂
    · subst heq; simp
    · have hne : k₁.val ≠ k₂.val := fun h => heq (Fin.ext h)
      simp [heq, Fin.ext_iff, hne]
  · simp only [h1, h2, ↓reduceDIte, S.single_inner]
    have hne : k₁ ≠ k₂ := fun h => by subst h; exact h2 h1
    have hne2 : k₁.val + 2 ≠ k₂.val + 1 := by omega
    simp only [hne, ↓reduceIte, Fin.ext_iff, hne2]
  · simp only [h1, h2, ↓reduceDIte, S.single_inner]
    have hne : k₁ ≠ k₂ := fun h => by subst h; exact h1 h2
    have hne2 : k₁.val + 1 ≠ k₂.val + 2 := by omega
    simp only [hne, ↓reduceIte, Fin.ext_iff, hne2]
  · simp only [h1, h2, ↓reduceDIte, S.single_inner]
    by_cases heq : k₁ = k₂
    · subst heq; simp
    · have hne : k₁.val ≠ k₂.val := fun h => heq (Fin.ext h)
      simp [heq, Fin.ext_iff, hne]

def planeVec (x y : ℝ) : S.E := x • S.e0 + y • S.e1

lemma planeVec_inner (x₁ y₁ x₂ y₂ : ℝ) :
    ⟪S.planeVec x₁ y₁, S.planeVec x₂ y₂⟫ = x₁ * x₂ + y₁ * y₂ := by
  have ⟨h00, h11, h01⟩ := S.e0_e1_ortho
  have h10 : ⟪S.e1, S.e0⟫ = 0 := by rw [real_inner_comm]; exact h01
  simp only [planeVec, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    h00, h11, h01, h10]
  ring

lemma planeVec_norm_sq (x y : ℝ) : ‖S.planeVec x y‖ ^ 2 = x ^ 2 + y ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, planeVec_inner]; ring

lemma planeVec_extra_inner (x y : ℝ) (r : ℕ) (hr : r + 1 < S.m) :
    ⟪S.planeVec x y, S.extraAxis r hr⟫ = 0 := by
  have h := S.extraAxis_ortho r hr
  simp only [planeVec, inner_add_left, real_inner_smul_left]
  rw [real_inner_comm _ S.e0, real_inner_comm _ S.e1, h.2.1, h.2.2]
  ring

lemma planeVec_passive_inner (x y : ℝ) (i k : Fin S.m) (hk : k ≠ i) :
    ⟪S.planeVec x y, S.passiveAxis i k hk⟫ = 0 := by
  have h := S.passiveAxis_ortho i k hk
  simp only [planeVec, inner_add_left, real_inner_smul_left]
  rw [real_inner_comm _ S.e0, real_inner_comm _ S.e1, h.2.1, h.2.2]
  ring

def β : ℝ := Real.pi / (S.N : ℝ)
def bVal : ℝ := Real.sin S.β
def cVal : ℝ := Real.cos S.β
def rVal : ℝ := S.bVal / S.cVal
def hVal : ℝ := 2 * S.bVal ^ 2 / S.cVal
def kVal : ℝ := 4 * S.bVal ^ 2
def RVal : ℝ := 1 / (2 * S.bVal)

lemma β_pos : 0 < S.β := div_pos Real.pi_pos (by have := S.N_ge7; positivity)

lemma β_le : S.β ≤ Real.pi / 7 := by
  unfold β
  exact div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) (by exact_mod_cast S.N_ge7)

lemma bVal_pos : 0 < S.bVal :=
  Real.sin_pos_of_pos_of_lt_pi S.β_pos (S.β_le.trans_lt (by linarith [Real.pi_pos]))

lemma cVal_pos : 0 < S.cVal :=
  Real.cos_pos_of_mem_Ioo ⟨by linarith [S.β_pos, Real.pi_pos], S.β_le.trans_lt (by linarith [Real.pi_pos])⟩

lemma kVal_pos : 0 < S.kVal := by unfold kVal; have := S.bVal_pos; positivity
lemma hVal_pos : 0 < S.hVal := by unfold hVal; have := S.bVal_pos; have := S.cVal_pos; positivity
lemma rVal_pos : 0 < S.rVal := by unfold rVal; have := S.bVal_pos; have := S.cVal_pos; positivity
lemma RVal_pos : 0 < S.RVal := by unfold RVal; have := S.bVal_pos; positivity

/-- Base regular `N`-gon edge direction `u_base j` (`j : ℕ`, periodic mod `N`). -/
def uBase (j : ℕ) : S.E := S.planeVec (Real.cos (2 * (j : ℝ) * S.β)) (Real.sin (2 * (j : ℝ) * S.β))

/-- Inward normal `J (u_base j)`. -/
def JuBase (j : ℕ) : S.E := S.planeVec (-Real.sin (2 * (j : ℝ) * S.β)) (Real.cos (2 * (j : ℝ) * S.β))

/-- Base regular `N`-gon vertex `P_base j`. -/
def PBase (j : ℕ) : S.E :=
  S.RVal • S.planeVec (Real.sin ((2 * (j : ℝ) - 1) * S.β)) (-Real.cos ((2 * (j : ℝ) - 1) * S.β))

/-- Switch tangent `e_j` and inward normal `w_j = J e_j` at base vertex `j`. -/
def eSw (j : ℕ) : S.E := S.planeVec (Real.cos ((2 * (j : ℝ) - 1) * S.β)) (Real.sin ((2 * (j : ℝ) - 1) * S.β))
def wSw (j : ℕ) : S.E := S.planeVec (-Real.sin ((2 * (j : ℝ) - 1) * S.β)) (Real.cos ((2 * (j : ℝ) - 1) * S.β))

lemma uBase_periodic (j : ℕ) : S.uBase (j % S.N) = S.uBase j := by
  have hN : (S.N : ℝ) ≠ 0 := by have := S.N_ge7; positivity
  have hdiv : (j : ℝ) = ((j % S.N : ℕ) : ℝ) + ((j / S.N : ℕ) : ℝ) * (S.N : ℝ) := by
    have := Nat.mod_add_div j S.N
    have h' : (j : ℝ) = ((j % S.N + S.N * (j / S.N) : ℕ) : ℝ) := by exact_mod_cast this.symm
    push_cast at h'; linarith
  have hang : 2 * (j : ℝ) * S.β = 2 * ((j % S.N : ℕ) : ℝ) * S.β + ((j / S.N : ℕ) : ℝ) * (2 * Real.pi) := by
    rw [hdiv]; unfold β; field_simp
  unfold uBase
  rw [hang, Real.cos_add_nat_mul_two_pi, Real.sin_add_nat_mul_two_pi]

lemma PBase_periodic (j : ℕ) : S.PBase (j % S.N) = S.PBase j := by
  have hN : (S.N : ℝ) ≠ 0 := by have := S.N_ge7; positivity
  have hdiv : (j : ℝ) = ((j % S.N : ℕ) : ℝ) + ((j / S.N : ℕ) : ℝ) * (S.N : ℝ) := by
    have := Nat.mod_add_div j S.N
    have h' : (j : ℝ) = ((j % S.N + S.N * (j / S.N) : ℕ) : ℝ) := by exact_mod_cast this.symm
    push_cast at h'; linarith
  have hang : (2 * (j : ℝ) - 1) * S.β =
      (2 * ((j % S.N : ℕ) : ℝ) - 1) * S.β + ((j / S.N : ℕ) : ℝ) * (2 * Real.pi) := by
    rw [hdiv]; unfold β; field_simp; ring
  unfold PBase
  rw [hang, Real.sin_add_nat_mul_two_pi, Real.cos_add_nat_mul_two_pi]

lemma PBase_step (j : ℕ) : S.PBase (j + 1) - S.PBase j = S.uBase j := by
  unfold PBase uBase RVal planeVec
  have hb : S.bVal ≠ 0 := S.bVal_pos.ne'
  have hs : Real.sin ((2 * ((j + 1 : ℕ) : ℝ) - 1) * S.β) - Real.sin ((2 * (j : ℝ) - 1) * S.β) =
      2 * S.bVal * Real.cos (2 * (j : ℝ) * S.β) := by
    push_cast
    have h1 : (2 * ((j : ℝ) + 1) - 1) * S.β = 2 * (j : ℝ) * S.β + S.β := by ring
    have h2 : (2 * (j : ℝ) - 1) * S.β = 2 * (j : ℝ) * S.β - S.β := by ring
    rw [h1, h2, Real.sin_add, Real.sin_sub]; unfold bVal; ring
  have hc : -Real.cos ((2 * ((j + 1 : ℕ) : ℝ) - 1) * S.β) - (-Real.cos ((2 * (j : ℝ) - 1) * S.β)) =
      2 * S.bVal * Real.sin (2 * (j : ℝ) * S.β) := by
    push_cast
    have h1 : (2 * ((j : ℝ) + 1) - 1) * S.β = 2 * (j : ℝ) * S.β + S.β := by ring
    have h2 : (2 * (j : ℝ) - 1) * S.β = 2 * (j : ℝ) * S.β - S.β := by ring
    rw [h1, h2, Real.cos_add, Real.cos_sub]; unfold bVal; ring
  rw [← smul_sub, add_sub_add_comm, ← sub_smul, ← sub_smul, hs, hc, smul_add, smul_smul, smul_smul]
  have h1 : 1 / (2 * S.bVal) * (2 * S.bVal * Real.cos (2 * (j : ℝ) * S.β)) = Real.cos (2 * (j : ℝ) * S.β) := by
    field_simp
  have h2 : 1 / (2 * S.bVal) * (2 * S.bVal * Real.sin (2 * (j : ℝ) * S.β)) = Real.sin (2 * (j : ℝ) * S.β) := by
    field_simp
  rw [h1, h2]

lemma uBase_ortho (j : ℕ) :
    ⟪S.uBase j, S.uBase j⟫ = 1 ∧ ⟪S.JuBase j, S.JuBase j⟫ = 1 ∧ ⟪S.uBase j, S.JuBase j⟫ = 0 := by
  simp only [uBase, JuBase, planeVec_inner]
  refine ⟨?_, ?_, ?_⟩
  · linear_combination Real.cos_sq_add_sin_sq (2 * (j : ℝ) * S.β)
  · linear_combination Real.cos_sq_add_sin_sq (2 * (j : ℝ) * S.β)
  · ring

lemma uBase_norm (j : ℕ) : ‖S.uBase j‖ = 1 := by
  have h := (S.uBase_ortho j).1
  rw [real_inner_self_eq_norm_sq] at h
  nlinarith [norm_nonneg (S.uBase j)]

lemma sw_ortho (j : ℕ) :
    ⟪S.eSw j, S.eSw j⟫ = 1 ∧ ⟪S.wSw j, S.wSw j⟫ = 1 ∧ ⟪S.eSw j, S.wSw j⟫ = 0 := by
  simp only [eSw, wSw, planeVec_inner]
  refine ⟨?_, ?_, ?_⟩
  · linear_combination Real.cos_sq_add_sin_sq ((2 * (j : ℝ) - 1) * S.β)
  · linear_combination Real.cos_sq_add_sin_sq ((2 * (j : ℝ) - 1) * S.β)
  · ring

lemma sw_dirs (j : ℕ) :
    S.uBase j = S.cVal • S.eSw j + S.bVal • S.wSw j ∧
    S.JuBase j = (-S.bVal) • S.eSw j + S.cVal • S.wSw j ∧
    S.uBase (j + S.N - 1) = S.cVal • S.eSw j - S.bVal • S.wSw j ∧
    S.JuBase (j + S.N - 1) = S.bVal • S.eSw j + S.cVal • S.wSw j := by
  have hN : (S.N : ℝ) ≠ 0 := by have := S.N_ge7; positivity
  have hN1 : 1 ≤ S.N := by have := S.N_ge7; omega
  have hang_p : 2 * (j : ℝ) * S.β = (2 * (j : ℝ) - 1) * S.β + S.β := by ring
  have hang_m : 2 * ((j + S.N - 1 : ℕ) : ℝ) * S.β =
      ((2 * (j : ℝ) - 1) * S.β - S.β) + 2 * Real.pi := by
    have hcast : ((j + S.N - 1 : ℕ) : ℝ) = (j : ℝ) + (S.N : ℝ) - 1 := by
      have : 1 ≤ j + S.N := by omega
      rw [Nat.cast_sub this, Nat.cast_add, Nat.cast_one]
    rw [hcast]; unfold β; field_simp; ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold uBase eSw wSw planeVec cVal bVal
    rw [hang_p, Real.cos_add, Real.sin_add, smul_add, smul_add, smul_smul, smul_smul, smul_smul, smul_smul]
    rw [add_add_add_comm, ← add_smul, ← add_smul]; congr 1 <;> ring_nf
  · unfold JuBase eSw wSw planeVec cVal bVal
    rw [hang_p, Real.cos_add, Real.sin_add, smul_add, smul_add, smul_smul, smul_smul, smul_smul, smul_smul]
    rw [add_add_add_comm, ← add_smul, ← add_smul]; congr 1 <;> ring_nf
  · unfold uBase eSw wSw planeVec cVal bVal
    rw [hang_m, Real.cos_add_two_pi, Real.sin_add_two_pi, Real.cos_sub, Real.sin_sub]
    rw [smul_add, smul_add, smul_smul, smul_smul, smul_smul, smul_smul]
    rw [add_sub_add_comm, ← sub_smul, ← sub_smul]; congr 1 <;> ring_nf
  · unfold JuBase eSw wSw planeVec cVal bVal
    rw [hang_m, Real.cos_add_two_pi, Real.sin_add_two_pi, Real.cos_sub, Real.sin_sub]
    rw [smul_add, smul_add, smul_smul, smul_smul, smul_smul, smul_smul]
    rw [add_add_add_comm, ← add_smul, ← add_smul]; congr 1 <;> ring_nf

lemma uBase_inner (i j : ℕ) :
    ⟪S.uBase i, S.uBase j⟫ = Real.cos (2 * ((i : ℝ) - (j : ℝ)) * S.β) := by
  unfold uBase; rw [planeVec_inner]
  have h : 2 * ((i : ℝ) - (j : ℝ)) * S.β = 2 * (i : ℝ) * S.β - 2 * (j : ℝ) * S.β := by ring
  rw [h, Real.cos_sub]

/-- Because `N = 6ν + 1` is odd, distinct base directions have `|⟪uBase i, uBase j⟫| ≤ cos β < 1`! -/
lemma uBase_distinct_mod_sign {i j : ℕ} (hi : i < S.N) (hj : j < S.N) (hne : i ≠ j) :
    |⟪S.uBase i, S.uBase j⟫| ≤ S.cVal := by
  rw [uBase_inner]
  wlog hlt : j < i generalizing i j
  · have hlt' : i < j := by omega
    have hcos : Real.cos (2 * ((i : ℝ) - (j : ℝ)) * S.β) = Real.cos (2 * ((j : ℝ) - (i : ℝ)) * S.β) := by
      rw [← Real.cos_neg]; congr 1; ring
    rw [hcos]; exact this hj hi hne.symm hlt'
  set k : ℕ := i - j
  have hk1 : 1 ≤ k := by omega
  have hkN : k ≤ S.N - 1 := by omega
  have hdiff : 2 * ((i : ℝ) - (j : ℝ)) * S.β = 2 * (k : ℝ) * S.β := by
    have : (k : ℝ) = (i : ℝ) - (j : ℝ) := by exact_mod_cast Nat.cast_sub hlt.le
    rw [this]
  rw [hdiff]
  -- `2kβ ∈ [2β, 2π - 2β]` and `2k ≠ N` (since `N = 6ν + 1` is odd!), so `|2kβ - π| ≥ β`!
  have hNodd : 2 * k ≠ S.N := by unfold N; omega
  unfold cVal
  by_cases hle : 2 * k < S.N
  · -- `2k ≤ N - 1`, so `2kβ ∈ [2β, π - β]`!
    have h1 : S.β ≤ 2 * (k : ℝ) * S.β := by
      have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
      nlinarith [S.β_pos]
    have h2 : 2 * (k : ℝ) * S.β ≤ Real.pi - S.β := by
      have hkn : (2 * k + 1 : ℝ) ≤ (S.N : ℝ) := by exact_mod_cast (by omega : 2 * k + 1 ≤ S.N)
      have hNpos : (0 : ℝ) < (S.N : ℝ) := by have := S.N_ge7; positivity
      unfold β; rw [le_sub_iff_add_le]; field_simp; nlinarith [Real.pi_pos]
    rw [abs_le]
    refine ⟨?_, ?_⟩
    · rw [← Real.cos_pi_sub]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith [S.β_pos]) (by linarith [S.β_pos]) h2
    · exact Real.cos_le_cos_of_nonneg_of_le_pi S.β_pos.le (by linarith [S.β_pos]) h1
  · -- `2k ≥ N + 1`, so `2kβ ∈ [π + β, 2π - 2β]` -> mirror across `2π`!
    have hge : S.N + 1 ≤ 2 * k := by omega
    have hcos2 : Real.cos (2 * (k : ℝ) * S.β) = Real.cos (2 * Real.pi - 2 * (k : ℝ) * S.β) := by
      rw [Real.cos_two_pi_sub]
    rw [hcos2]
    have h1 : S.β ≤ 2 * Real.pi - 2 * (k : ℝ) * S.β := by
      have hkn : (2 * k + 1 : ℝ) ≤ (2 * S.N : ℝ) := by exact_mod_cast (by omega : 2 * k + 1 ≤ 2 * S.N)
      have hNpos : (0 : ℝ) < (S.N : ℝ) := by have := S.N_ge7; positivity
      unfold β; rw [le_sub_iff_add_le]; field_simp; nlinarith [Real.pi_pos]
    have h2 : 2 * Real.pi - 2 * (k : ℝ) * S.β ≤ Real.pi - S.β := by
      have hkn : (S.N + 1 : ℝ) ≤ (2 * k : ℝ) := by exact_mod_cast hge
      have hNpos : (0 : ℝ) < (S.N : ℝ) := by have := S.N_ge7; positivity
      unfold β; field_simp; nlinarith [Real.pi_pos]
    rw [abs_le]
    refine ⟨?_, ?_⟩
    · rw [← Real.cos_pi_sub]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith [S.β_pos]) (by linarith [S.β_pos]) h2
    · exact Real.cos_le_cos_of_nonneg_of_le_pi S.β_pos.le (by linarith [S.β_pos]) h1

/-- Strict support of base polygon vertices by outward vertex normals `-wSw i` and outward side normals `-JuBase j`! -/
lemma PBase_dot_neg_wSw (i j : ℕ) :
    ⟪-S.wSw i, S.PBase j⟫ = S.RVal * Real.cos (2 * ((j : ℝ) - (i : ℝ)) * S.β) := by
  unfold wSw PBase
  rw [inner_neg_left, real_inner_smul_right, planeVec_inner]
  have h : 2 * ((j : ℝ) - (i : ℝ)) * S.β = (2 * (j : ℝ) - 1) * S.β - (2 * (i : ℝ) - 1) * S.β := by ring
  rw [h, Real.cos_sub]; ring

lemma PBase_dot_neg_JuBase (j k : ℕ) :
    ⟪-S.JuBase j, S.PBase k⟫ = S.RVal * Real.cos ((2 * ((k : ℝ) - (j : ℝ)) - 1) * S.β) := by
  unfold JuBase PBase
  rw [inner_neg_left, real_inner_smul_right, planeVec_inner]
  have h : (2 * ((k : ℝ) - (j : ℝ)) - 1) * S.β = (2 * (k : ℝ) - 1) * S.β - 2 * (j : ℝ) * S.β := by ring
  rw [h, Real.cos_sub]; ring

lemma base_vertex_support_gap :
    ∃ γ > 0, ∀ i j : ℕ, i < S.N → j < S.N → i ≠ j →
      ⟪-S.wSw i, S.PBase j - S.PBase i⟫ ≤ -γ := by
  have hcos_lt : Real.cos (2 * S.β) < 1 := by
    have h1 : 0 < 2 * S.β := by linarith [S.β_pos]
    have h2 : 2 * S.β ≤ Real.pi := by linarith [S.β_le, Real.pi_pos]
    exact (Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨h1.le, h2⟩ h1).trans_eq Real.cos_zero
  refine ⟨S.RVal * (1 - Real.cos (2 * S.β)), mul_pos S.RVal_pos (by linarith), ?_⟩
  intro i j hi hj hne
  rw [inner_sub_right, S.PBase_dot_neg_wSw i j, S.PBase_dot_neg_wSw i i]
  have h0 : 2 * ((i : ℝ) - (i : ℝ)) * S.β = 0 := by ring
  rw [h0, Real.cos_zero, mul_one]
  clear h0
  -- Show `cos (2(j - i)β) ≤ cos (2β)`!
  have hle : Real.cos (2 * ((j : ℝ) - (i : ℝ)) * S.β) ≤ Real.cos (2 * S.β) := by
    wlog hlt : i < j generalizing i j
    · have hlt' : j < i := by omega
      have hcos_sym : Real.cos (2 * ((j : ℝ) - (i : ℝ)) * S.β) = Real.cos (2 * ((i : ℝ) - (j : ℝ)) * S.β) := by
        rw [← Real.cos_neg]; congr 1; ring
      rw [hcos_sym]; exact this j i hj hi hne.symm hlt'
    set d : ℕ := j - i
    have hd1 : 1 ≤ d := by omega
    have hdN : d ≤ S.N - 1 := by omega
    have hdiff : 2 * ((j : ℝ) - (i : ℝ)) * S.β = 2 * (d : ℝ) * S.β := by
      have : (d : ℝ) = (j : ℝ) - (i : ℝ) := by exact_mod_cast Nat.cast_sub hlt.le
      rw [this]
    rw [hdiff]
    by_cases hhalf : 2 * d ≤ S.N
    · have h1 : 2 * S.β ≤ 2 * (d : ℝ) * S.β := by
        have : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd1
        nlinarith [S.β_pos]
      have h2 : 2 * (d : ℝ) * S.β ≤ Real.pi := by
        have hdn : (2 * d : ℝ) ≤ (S.N : ℝ) := by exact_mod_cast hhalf
        have hNpos : (0 : ℝ) < (S.N : ℝ) := by have := S.N_ge7; positivity
        unfold β; field_simp; nlinarith [Real.pi_pos]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith [S.β_pos]) h2 h1
    · rw [← Real.cos_two_pi_sub]
      have h1 : 2 * S.β ≤ 2 * Real.pi - 2 * (d : ℝ) * S.β := by
        have hdn : (2 * d + 2 : ℝ) ≤ (2 * S.N : ℝ) := by exact_mod_cast (by omega : 2 * d + 2 ≤ 2 * S.N)
        have hNpos : (0 : ℝ) < (S.N : ℝ) := by have := S.N_ge7; positivity
        unfold β; field_simp; nlinarith [Real.pi_pos]
      have h2 : 2 * Real.pi - 2 * (d : ℝ) * S.β ≤ Real.pi := by
        have hdn : (S.N : ℝ) ≤ (2 * d : ℝ) := by exact_mod_cast (by omega : S.N ≤ 2 * d)
        have hNpos : (0 : ℝ) < (S.N : ℝ) := by have := S.N_ge7; positivity
        unfold β; field_simp; nlinarith [Real.pi_pos]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith [S.β_pos]) h2 h1
  nlinarith [S.RVal_pos]

lemma base_side_support_gap :
    ∃ γ > 0, ∀ j k : ℕ, j < S.N → k < S.N → k ≠ j → k ≠ (j + 1) % S.N →
      ⟪-S.JuBase j, S.PBase k - S.PBase j⟫ ≤ -γ := by
  have h3β_le : 3 * S.β ≤ Real.pi := by linarith [S.β_le, Real.pi_pos]
  have hcos_lt : Real.cos (3 * S.β) < S.cVal := by
    unfold cVal
    exact Real.strictAntiOn_cos ⟨S.β_pos.le, by linarith [S.β_le, Real.pi_pos]⟩
      ⟨by linarith [S.β_pos], h3β_le⟩ (by linarith [S.β_pos])
  refine ⟨S.RVal * (S.cVal - Real.cos (3 * S.β)), mul_pos S.RVal_pos (by linarith), ?_⟩
  intro j k hj hk hkj hkj1
  rw [inner_sub_right, S.PBase_dot_neg_JuBase j k, S.PBase_dot_neg_JuBase j j]
  have h0 : (2 * ((j : ℝ) - (j : ℝ)) - 1) * S.β = -S.β := by ring
  rw [h0, Real.cos_neg]
  change S.RVal * Real.cos ((2 * ((k : ℝ) - (j : ℝ)) - 1) * S.β) - S.RVal * S.cVal ≤ _
  -- Reduce `(k - j) mod N`: let `d ∈ {2, ..., N - 1}`!
  set d : ℕ := (k + S.N - j) % S.N
  have hd_ge2 : 2 ≤ d := by
    have hlt : d < S.N := Nat.mod_lt _ (by have := S.N_ge7; omega)
    have h0' : d ≠ 0 := by
      intro hd0; dsimp only [d] at hd0
      by_cases hkj' : j ≤ k
      · rw [show k + S.N - j = (k - j) + S.N by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hd0
        exact hkj (by omega)
      · rw [Nat.mod_eq_of_lt (by omega)] at hd0; omega
    have h1' : d ≠ 1 := by
      intro hd1; dsimp only [d] at hd1
      by_cases hkj' : j ≤ k
      · rw [show k + S.N - j = (k - j) + S.N by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hd1
        exact hkj1 (by rw [Nat.mod_eq_of_lt (by omega)]; omega)
      · rw [Nat.mod_eq_of_lt (by omega)] at hd1
        have hj1 : j + 1 = S.N := by omega
        exact hkj1 (by rw [hj1, Nat.mod_self]; omega)
    omega
  have hd_le : d ≤ S.N - 1 := by
    have hlt : d < S.N := Nat.mod_lt _ (by have := S.N_ge7; omega)
    omega
  have hcos_eq : Real.cos ((2 * ((k : ℝ) - (j : ℝ)) - 1) * S.β) = Real.cos ((2 * (d : ℝ) - 1) * S.β) := by
    have hN : (S.N : ℝ) ≠ 0 := by have := S.N_ge7; positivity
    by_cases hkj' : j ≤ k
    · have hd_eq : d = k - j := by
        dsimp only [d]; rw [show k + S.N - j = (k - j) + S.N by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [hd_eq, Nat.cast_sub hkj']
    · have hd_eq : d = k + S.N - j := by dsimp only [d]; exact Nat.mod_eq_of_lt (by omega)
      have hd_cast : (d : ℝ) = (k : ℝ) + (S.N : ℝ) - (j : ℝ) := by
        rw [hd_eq, Nat.cast_sub (by omega), Nat.cast_add]
      have hang : (2 * (d : ℝ) - 1) * S.β = (2 * ((k : ℝ) - (j : ℝ)) - 1) * S.β + 2 * Real.pi := by
        rw [hd_cast]; unfold β; field_simp; ring
      rw [hang, Real.cos_add_two_pi]
  rw [hcos_eq]
  have hle : Real.cos ((2 * (d : ℝ) - 1) * S.β) ≤ Real.cos (3 * S.β) := by
    by_cases hhalf : 2 * d - 1 ≤ S.N
    · have h1 : 3 * S.β ≤ (2 * (d : ℝ) - 1) * S.β := by
        have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd_ge2
        nlinarith [S.β_pos]
      have h2 : (2 * (d : ℝ) - 1) * S.β ≤ Real.pi := by
        have hdn : (2 * d - 1 : ℝ) ≤ (S.N : ℝ) := by
          have h' : ((2 * d - 1 : ℕ) : ℝ) ≤ (S.N : ℝ) := by exact_mod_cast hhalf
          rw [Nat.cast_sub (by omega)] at h'; exact_mod_cast h'
        have hNpos : (0 : ℝ) < (S.N : ℝ) := by have := S.N_ge7; positivity
        unfold β; field_simp; nlinarith [Real.pi_pos]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith [S.β_pos]) h2 h1
    · rw [← Real.cos_two_pi_sub]
      have h1 : 3 * S.β ≤ 2 * Real.pi - (2 * (d : ℝ) - 1) * S.β := by
        have hdn : (2 * d + 2 : ℝ) ≤ (2 * S.N : ℝ) := by exact_mod_cast (by omega : 2 * d + 2 ≤ 2 * S.N)
        have hNpos : (0 : ℝ) < (S.N : ℝ) := by have := S.N_ge7; positivity
        unfold β; field_simp; nlinarith [Real.pi_pos]
      have h2 : 2 * Real.pi - (2 * (d : ℝ) - 1) * S.β ≤ Real.pi := by
        have hdn : (S.N : ℝ) ≤ (2 * d - 1 : ℝ) := by
          have h' : (S.N : ℝ) ≤ ((2 * d - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : S.N ≤ 2 * d - 1)
          rw [Nat.cast_sub (by omega)] at h'; exact_mod_cast h'
        have hNpos : (0 : ℝ) < (S.N : ℝ) := by have := S.N_ge7; positivity
        unfold β; field_simp; nlinarith [Real.pi_pos]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith [S.β_pos]) h2 h1
  nlinarith [S.RVal_pos]

/-! ### Part 3: Local Replacement Templates (Planar, 3-turn Exchange `S`, 1+3-turn `DS`) -/

/-- Elementary quadratic bounds on `cos θ` and `aVal θ t` for `0 < θ ≤ 1/16`, `|t| ≤ 1/2`. -/
lemma cos_quad_bounds {θ : ℝ} (hθ0 : 0 < θ) (hθ : θ ≤ 1 / 16) :
    let s := Real.sin θ
    0 < s ∧ s ≤ 1 / 16 ∧
    1 - s ^ 2 / 2 - s ^ 4 ≤ Real.cos θ ∧ Real.cos θ ≤ 1 - s ^ 2 / 2 := by
  intro s
  have hs0 : 0 < s := Real.sin_pos_of_pos_of_lt_pi hθ0 (by linarith [Real.two_le_pi])
  have hsle : s ≤ 1 / 16 := (Real.sin_le hθ0.le).trans hθ
  have hc0 : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.two_le_pi], by linarith [Real.two_le_pi]⟩
  have hsc : Real.cos θ ^ 2 = 1 - s ^ 2 := by linear_combination Real.cos_sq_add_sin_sq θ
  have hsq1 : (1 - s ^ 2 / 2) ^ 2 ≥ 1 - s ^ 2 := by nlinarith [sq_nonneg (s ^ 2)]
  have hsq2 : (1 - s ^ 2 / 2 - s ^ 4) ^ 2 ≤ 1 - s ^ 2 := by
    have hs2 : s ^ 2 ≤ 1 / 256 := by nlinarith
    have hs4 : s ^ 4 ≤ 1 / 65536 := by nlinarith
    nlinarith [sq_nonneg s, sq_nonneg (s ^ 2)]
  refine ⟨hs0, hsle, ?_, ?_⟩
  · nlinarith
  · nlinarith

lemma aVal_quad_bounds {θ t : ℝ} (hθ0 : 0 < θ) (hθ : θ ≤ 1 / 16) (ht : |t| ≤ 1 / 2) :
    let s := Real.sin θ
    let lam := (1 + t ^ 2) / 4
    1 - lam * s ^ 2 / 2 - s ^ 4 ≤ aVal θ t ∧ aVal θ t ≤ 1 - lam * s ^ 2 / 2 := by
  intro s lam
  have hs0 : 0 < s := Real.sin_pos_of_pos_of_lt_pi hθ0 (by linarith [Real.two_le_pi])
  have hsle : s ≤ 1 / 16 := (Real.sin_le hθ0.le).trans hθ
  have hθ' : |θ| ≤ 1 / 4 := by rw [abs_of_pos hθ0]; linarith
  have ha0 : 0 < aVal θ t := aVal_pos hθ' ht
  have hasq : aVal θ t ^ 2 = 1 - lam * s ^ 2 := by
    rw [aVal_sq hθ' ht]; dsimp only [lam, s]; ring
  have ht2 : t ^ 2 ≤ 1 / 4 := by nlinarith [abs_le.mp ht]
  have hlam1 : 1 / 4 ≤ lam := by dsimp only [lam]; nlinarith [sq_nonneg t]
  have hlam2 : lam ≤ 5 / 16 := by dsimp only [lam]; nlinarith
  have hs2 : s ^ 2 ≤ 1 / 256 := by nlinarith
  have hs4 : s ^ 4 ≤ 1 / 65536 := by nlinarith
  have hup : (1 - lam * s ^ 2 / 2) ^ 2 ≥ 1 - lam * s ^ 2 := by nlinarith [sq_nonneg (lam * s ^ 2)]
  have hlo : (1 - lam * s ^ 2 / 2 - s ^ 4) ^ 2 ≤ 1 - lam * s ^ 2 := by
    have h1 : lam ^ 2 ≤ 25 / 256 := by nlinarith
    have h2 : lam * s ^ 2 ≤ 1 / 256 := by nlinarith
    nlinarith [sq_nonneg s, sq_nonneg (s ^ 2), sq_nonneg (s ^ 4)]
  refine ⟨by nlinarith, by nlinarith⟩

/-- Symmetric planar chain of `q ≥ 2` directions (`r = q - 1 ≥ 1` internal turns) in `R3` (zero `e3`-comp). -/
def planarAng (q : ℕ) (θ : ℝ) (k : ℕ) : ℝ :=
  ((2 * (k : ℝ) - ((q - 1 : ℕ) : ℝ)) / ((q - 1 : ℕ) : ℝ)) * θ

def planarDir (q : ℕ) (θ : ℝ) (k : ℕ) : R3 :=
  ![Real.cos (planarAng q θ k), Real.sin (planarAng q θ k), 0]

def planarLen (q : ℕ) (θ : ℝ) : ℝ :=
  1 / (∑ k : Fin q, Real.cos (planarAng q θ k.val))

lemma planarDir_unit (q : ℕ) (θ : ℝ) (k : ℕ) : dot3 (planarDir q θ k) (planarDir q θ k) = 1 := by
  unfold dot3 planarDir; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  linear_combination Real.cos_sq_add_sin_sq (planarAng q θ k)

lemma planar_ang_bounds {q : ℕ} (hq : 2 ≤ q) {θ : ℝ} (hθ0 : 0 < θ) (k : Fin q) :
    |planarAng q θ k.val| ≤ θ := by
  unfold planarAng
  have hr : (0 : ℝ) < ((q - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < q - 1)
  have hk : (k.val : ℝ) ≤ ((q - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : k.val ≤ q - 1)
  rw [abs_mul, abs_of_pos hθ0, abs_div, abs_of_pos hr]
  have habs : |2 * (k.val : ℝ) - ((q - 1 : ℕ) : ℝ)| ≤ ((q - 1 : ℕ) : ℝ) := by
    rw [abs_le]; constructor <;> linarith [Nat.cast_nonneg (α := ℝ) k.val]
  have hle1 : |2 * (k.val : ℝ) - ((q - 1 : ℕ) : ℝ)| / ((q - 1 : ℕ) : ℝ) ≤ 1 := (div_le_one hr).mpr habs
  nlinarith

lemma planarLen_pos {q : ℕ} (hq : 2 ≤ q) {θ : ℝ} (hθ0 : 0 < θ) (hθ : θ ≤ 1 / 4) :
    0 < planarLen q θ ∧ planarLen q θ ≤ 2 / (q : ℝ) := by
  have hterm (k : Fin q) : 1 / 2 < Real.cos (planarAng q θ k.val) :=
    cos_pos_small ((planar_ang_bounds hq hθ0 k).trans hθ)
  have hsum : (q : ℝ) / 2 < ∑ k : Fin q, Real.cos (planarAng q θ k.val) := by
    have hlt := Finset.sum_lt_sum_of_nonempty (s := Finset.univ)
      (Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩) (fun k _ => hterm k)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hlt
    linarith
  have hq0 : (0 : ℝ) < (q : ℝ) := by positivity
  have hs0 : 0 < ∑ k : Fin q, Real.cos (planarAng q θ k.val) := by linarith
  refine ⟨div_pos one_pos hs0, ?_⟩
  unfold planarLen
  rw [div_le_div_iff₀ hs0 hq0]; linarith

lemma planar_disp {q : ℕ} (hq : 2 ≤ q) {θ : ℝ} (hθ0 : 0 < θ) (hθ : θ ≤ 1 / 4) :
    (∑ k : Fin q, planarLen q θ * (planarDir q θ k.val 0)) = 1 ∧
    (∑ k : Fin q, planarLen q θ * (planarDir q θ k.val 1)) = 0 ∧
    (∑ k : Fin q, planarLen q θ * (planarDir q θ k.val 2)) = 0 := by
  have hden_pos : 0 < ∑ k : Fin q, Real.cos (planarAng q θ k.val) := by
    have hlt := Finset.sum_lt_sum_of_nonempty (s := Finset.univ)
      (Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩)
      (fun k _ => cos_pos_small ((planar_ang_bounds hq hθ0 k).trans hθ))
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hlt
    have : (0 : ℝ) < (q : ℝ) := by positivity
    linarith
  refine ⟨?_, ?_, ?_⟩
  · simp only [planarDir, Matrix.cons_val_zero, ← Finset.mul_sum, planarLen]
    exact one_div_mul_cancel hden_pos.ne'
  · simp only [planarDir, Matrix.cons_val_one, Matrix.cons_val_zero, ← Finset.mul_sum]
    have hsin0 : ∑ k : Fin q, Real.sin (planarAng q θ k.val) = 0 := by
      have hrev : (∑ k : Fin q, Real.sin (planarAng q θ k.val)) =
          ∑ k : Fin q, Real.sin (planarAng q θ (Fin.rev k).val) :=
        (Equiv.sum_comp (Equiv.ofBijective Fin.rev (Fin.rev_involutive.bijective))
          (fun k : Fin q => Real.sin (planarAng q θ k.val))).symm
      have hneg (k : Fin q) : Real.sin (planarAng q θ (Fin.rev k).val) = -Real.sin (planarAng q θ k.val) := by
        rw [← Real.sin_neg]; congr 1; unfold planarAng
        have hr : (Fin.rev k).val = q - 1 - k.val := by simp [Fin.rev]; omega
        have hcast : (((Fin.rev k).val : ℕ) : ℝ) = ((q - 1 : ℕ) : ℝ) - (k.val : ℝ) := by
          rw [hr, Nat.cast_sub (by omega)]
        rw [hcast]; ring
      simp_rw [hneg, Finset.sum_neg_distrib] at hrev
      linarith
    rw [hsin0, mul_zero]
  · simp [planarDir]

/-- Strict chain-vertex support for `planarDir`: for `1 ≤ k < q`, `dot3 (w_{k-1} - w_k) w_j` is
`> 0` for `j < k` and `< 0` for `j ≥ k`! -/
lemma planar_chain_dot_sign {q : ℕ} (hq : 2 ≤ q) {θ : ℝ} (hθ0 : 0 < θ) (hθ : θ ≤ 1 / 4)
    {k j : ℕ} (hk1 : 1 ≤ k) (hkq : k < q) (hjq : j < q) :
    let n : R3 := fun c => planarDir q θ (k - 1) c - planarDir q θ k c
    (j < k → 0 < dot3 n (planarDir q θ j)) ∧ (k ≤ j → dot3 n (planarDir q θ j) < 0) := by
  intro n
  have hdot : dot3 n (planarDir q θ j) =
      Real.cos (planarAng q θ (k - 1) - planarAng q θ j) - Real.cos (planarAng q θ k - planarAng q θ j) := by
    unfold dot3 n planarDir; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [Real.cos_sub, Real.cos_sub]; ring
  have hr : (0 : ℝ) < ((q - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < q - 1)
  have hmono : ∀ a b : ℕ, a < b → planarAng q θ a < planarAng q θ b := by
    intro a b hab; unfold planarAng
    have hab' : (a : ℝ) < (b : ℝ) := by exact_mod_cast hab
    exact mul_lt_mul_of_pos_right (div_lt_div_of_pos_right (by linarith) hr) hθ0
  have hdiff_le (a b : Fin q) : |planarAng q θ a.val - planarAng q θ b.val| ≤ 2 * θ := by
    calc |planarAng q θ a.val - planarAng q θ b.val|
        ≤ |planarAng q θ a.val| + |planarAng q θ b.val| := abs_sub _ _
      _ ≤ θ + θ := add_le_add (planar_ang_bounds hq hθ0 a) (planar_ang_bounds hq hθ0 b)
      _ = 2 * θ := by ring
  rw [hdot]
  refine ⟨fun hjk => ?_, fun hkj => ?_⟩
  · have h1 : 0 ≤ planarAng q θ (k - 1) - planarAng q θ j := by
      by_cases hje : j = k - 1
      · rw [hje, sub_self]
      · exact (sub_pos.mpr (hmono j (k - 1) (by omega))).le
    have h2 : planarAng q θ (k - 1) - planarAng q θ j < planarAng q θ k - planarAng q θ j :=
      sub_lt_sub_right (hmono (k - 1) k (by omega)) _
    have h3 : planarAng q θ k - planarAng q θ j ≤ Real.pi :=
      (le_abs_self _).trans ((hdiff_le ⟨k, hkq⟩ ⟨j, hjq⟩).trans (by linarith [Real.two_le_pi]))
    exact sub_pos.mpr (Real.strictAntiOn_cos ⟨h1, h2.le.trans h3⟩ ⟨h1.trans h2.le, h3⟩ h2)
  · rw [← Real.cos_neg (planarAng q θ (k - 1) - planarAng q θ j),
        ← Real.cos_neg (planarAng q θ k - planarAng q θ j), neg_sub, neg_sub]
    have h1 : 0 ≤ planarAng q θ j - planarAng q θ k := by
      by_cases hje : j = k
      · rw [hje, sub_self]
      · exact (sub_pos.mpr (hmono k j (by omega))).le
    have h2 : planarAng q θ j - planarAng q θ k < planarAng q θ j - planarAng q θ (k - 1) :=
      sub_lt_sub_left (hmono (k - 1) k (by omega)) _
    have h3 : planarAng q θ j - planarAng q θ (k - 1) ≤ Real.pi :=
      (le_abs_self _).trans ((hdiff_le ⟨j, hjq⟩ ⟨k - 1, by omega⟩).trans (by linarith [Real.two_le_pi]))
    exact sub_neg.mpr (Real.strictAntiOn_cos ⟨h1, h2.le.trans h3⟩ ⟨h1.trans h2.le, h3⟩ h2)

/-- 4-edge spatial exchange chain (`exDir θ t 0..3`) and 5-edge `DS` chain (`w_pre` + `exDir θ t 0..3`). -/
def exchLen (θ t : ℝ) : ℝ := 1 / (2 * Real.cos θ + 2 * aVal θ t)

def dsDir (θ t : ℝ) : Fin 5 → R3
  | 0 => ![Real.cos (2 * θ), -Real.sin (2 * θ), 0]
  | 1 => exDir θ t 0
  | 2 => exDir θ t 1
  | 3 => exDir θ t 2
  | 4 => exDir θ t 3

def dsScale (θ t : ℝ) : ℝ :=
  1 / (Real.cos (2 * θ) + 2 * Real.cos θ + 2 * Real.cos θ ^ 2 + 2 * aVal θ t)

def dsLen (θ t : ℝ) : Fin 5 → ℝ
  | 0 => dsScale θ t
  | 1 => dsScale θ t
  | 2 => dsScale θ t
  | 3 => dsScale θ t
  | 4 => (1 + 2 * Real.cos θ) * dsScale θ t

lemma dsDir_unit {θ t : ℝ} (hθ : |θ| ≤ 1 / 4) (ht : |t| ≤ 1 / 2) (k : Fin 5) :
    dot3 (dsDir θ t k) (dsDir θ t k) = 1 := by
  fin_cases k
  · unfold dsDir dot3; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    linear_combination Real.cos_sq_add_sin_sq (2 * θ)
  · exact exDir_unit hθ ht 0
  · exact exDir_unit hθ ht 1
  · exact exDir_unit hθ ht 2
  · exact exDir_unit hθ ht 3

lemma exchLen_pos {θ t : ℝ} (hθ : |θ| ≤ 1 / 4) (ht : |t| ≤ 1 / 2) :
    0 < exchLen θ t ∧ exchLen θ t ≤ 1 / 2 := by
  have hc := cos_pos_small hθ
  have ha : 1 / 2 < aVal θ t := by
    have hsq := aVal_sq hθ ht; have hrad := aVal_radicand_pos hθ ht; have ha0 := aVal_pos hθ ht
    nlinarith
  have hd : 2 < 2 * Real.cos θ + 2 * aVal θ t := by linarith
  refine ⟨div_pos one_pos (by linarith), ?_⟩
  unfold exchLen; rw [div_le_div_iff₀ (by linarith) two_pos]; linarith

lemma exch_disp {θ t : ℝ} (hθ : |θ| ≤ 1 / 4) (ht : |t| ≤ 1 / 2) :
    (∑ k : Fin 4, exchLen θ t * exDir θ t k 0) = 1 ∧
    (∑ k : Fin 4, exchLen θ t * exDir θ t k 1) = 0 ∧
    (∑ k : Fin 4, exchLen θ t * exDir θ t k 2) = 0 := by
  have hd : 2 * Real.cos θ + 2 * aVal θ t ≠ 0 := by
    have := cos_pos_small hθ; have := aVal_pos hθ ht; linarith
  have hd2 : Real.cos θ + aVal θ t ≠ 0 := by have := cos_pos_small hθ; have := aVal_pos hθ ht; linarith
  refine ⟨?_, ?_, ?_⟩ <;>
    simp only [Fin.sum_univ_four, exDir, exchLen, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  · field
  · ring
  · ring

lemma dsLen_pos {θ t : ℝ} (hθ0 : 0 < θ) (hθ : θ ≤ 1 / 16) (ht : |t| ≤ 1 / 2) (k : Fin 5) :
    0 < dsLen θ t k ∧ dsLen θ t k ≤ 1 := by
  have hθ' : |θ| ≤ 1 / 4 := by rw [abs_of_pos hθ0]; linarith
  have hc := cos_pos_small hθ'
  have hc2 := cos_pos_small (show |2 * θ| ≤ 1 / 4 by rw [abs_of_pos (by linarith)]; linarith)
  have ha := aVal_pos hθ' ht
  have ha2 : 1 / 2 < aVal θ t := by have := aVal_sq hθ' ht; have := aVal_radicand_pos hθ' ht; nlinarith
  have hden : 3 < Real.cos (2 * θ) + 2 * Real.cos θ + 2 * Real.cos θ ^ 2 + 2 * aVal θ t := by nlinarith
  have hsc_pos : 0 < dsScale θ t := div_pos one_pos (by linarith)
  have hsc_le : dsScale θ t ≤ 1 / 3 := by
    unfold dsScale; rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  have hcle1 : Real.cos θ ≤ 1 := Real.cos_le_one θ
  fin_cases k <;> simp only [dsLen]
  · exact ⟨hsc_pos, by linarith⟩
  · exact ⟨hsc_pos, by linarith⟩
  · exact ⟨hsc_pos, by linarith⟩
  · exact ⟨hsc_pos, by linarith⟩
  · exact ⟨mul_pos (by linarith) hsc_pos, by nlinarith⟩

lemma ds_disp {θ t : ℝ} (hθ0 : 0 < θ) (hθ : θ ≤ 1 / 16) (ht : |t| ≤ 1 / 2) :
    (∑ k : Fin 5, dsLen θ t k * dsDir θ t k 0) = 1 ∧
    (∑ k : Fin 5, dsLen θ t k * dsDir θ t k 1) = 0 ∧
    (∑ k : Fin 5, dsLen θ t k * dsDir θ t k 2) = 0 := by
  have hθ' : |θ| ≤ 1 / 4 := by rw [abs_of_pos hθ0]; linarith
  have hc := cos_pos_small hθ'
  have hc2 := cos_pos_small (show |2 * θ| ≤ 1 / 4 by rw [abs_of_pos (by linarith)]; linarith)
  have ha := aVal_pos hθ' ht
  have hden : Real.cos (2 * θ) + 2 * Real.cos θ + 2 * Real.cos θ ^ 2 + 2 * aVal θ t ≠ 0 := by nlinarith
  refine ⟨?_, ?_, ?_⟩ <;>
    simp only [Fin.sum_univ_five, dsDir, dsLen, dsScale, exDir,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  · field_simp; ring
  · rw [Real.sin_two_mul]; ring
  · ring

private lemma ds_chain_bounds {θ t : ℝ} (hθ0 : 0 < θ) (hθ : θ ≤ 1 / 16) (ht : |t| ≤ 1 / 2) :
    let s := Real.sin θ
    let c := Real.cos θ
    let a := aVal θ t
    0 < s ^ 2 ∧ s ^ 2 ≤ 1 / 256 ∧ s ^ 4 ≤ s ^ 2 / 256 ∧
    t ^ 2 * s ^ 2 ≤ s ^ 2 / 4 ∧ 0 ≤ t ^ 2 * s ^ 2 ∧
    c ^ 2 = 1 - s ^ 2 ∧ a ^ 2 = 1 - (1 + t ^ 2) * s ^ 2 / 4 ∧
    Real.cos (2 * θ) = 1 - 2 * s ^ 2 ∧ Real.sin (2 * θ) = 2 * s * c ∧
    a * c ≤ 1 - (5 + t ^ 2) / 8 * s ^ 2 + s ^ 4 ∧
    1 - (5 + t ^ 2) / 8 * s ^ 2 - 3 * s ^ 4 ≤ a * c ∧
    c * (1 - 2 * s ^ 2) ≤ 1 - 5 / 2 * s ^ 2 + s ^ 4 ∧
    1 - 5 / 2 * s ^ 2 - 2 * s ^ 4 ≤ c * (1 - 2 * s ^ 2) ∧
    a * (1 - 2 * s ^ 2) ≤ 1 - (17 + t ^ 2) / 8 * s ^ 2 + s ^ 4 ∧
    1 - (17 + t ^ 2) / 8 * s ^ 2 - 2 * s ^ 4 ≤ a * (1 - 2 * s ^ 2) ∧
    c * s ^ 2 ≤ s ^ 2 ∧ s ^ 2 - s ^ 4 ≤ c * s ^ 2 := by
  have ⟨hs0, hsle, hclo, hchi⟩ := cos_quad_bounds hθ0 hθ
  have ⟨halo, hahi⟩ := aVal_quad_bounds hθ0 hθ ht
  set s := Real.sin θ
  set c := Real.cos θ
  set a := aVal θ t
  have hs2_pos : 0 < s ^ 2 := sq_pos_of_pos hs0
  have hs2_le : s ^ 2 ≤ 1 / 256 := by nlinarith [hs0, hsle]
  have hs4_le : s ^ 4 ≤ s ^ 2 / 256 := by nlinarith [hs2_pos, hs2_le]
  have ht2 : t ^ 2 ≤ 1 / 4 := by nlinarith [abs_le.mp ht]
  have ht2_nn : 0 ≤ t ^ 2 := sq_nonneg t
  have hts2_le : t ^ 2 * s ^ 2 ≤ s ^ 2 / 4 := by nlinarith [ht2, hs2_pos]
  have hts2_nn : 0 ≤ t ^ 2 * s ^ 2 := mul_nonneg ht2_nn hs2_pos.le
  have hts4_nn : 0 ≤ t ^ 2 * s ^ 4 := by positivity
  have hts4_le : t ^ 2 * s ^ 4 ≤ s ^ 4 / 4 := by nlinarith [ht2, sq_nonneg (s ^ 2)]
  have hθ' : |θ| ≤ 1 / 4 := by rw [abs_of_pos hθ0]; linarith
  have hc2 : c ^ 2 = 1 - s ^ 2 := by linear_combination Real.cos_sq_add_sin_sq θ
  have ha2 : a ^ 2 = 1 - (1 + t ^ 2) * s ^ 2 / 4 := aVal_sq hθ' ht
  have hc2θ : Real.cos (2 * θ) = 1 - 2 * s ^ 2 := by rw [Real.cos_two_mul]; linarith
  have hs2θ : Real.sin (2 * θ) = 2 * s * c := Real.sin_two_mul θ
  have h2c : 0 < c := by linarith [cos_pos_small hθ']
  have hc_le1 : c ≤ 1 := Real.cos_le_one θ
  have h2a : 0 < a := aVal_pos hθ' ht
  have h1m2s2_nn : 0 ≤ 1 - 2 * s ^ 2 := by linarith
  have hac_hi : a * c ≤ 1 - (5 + t ^ 2) / 8 * s ^ 2 + s ^ 4 := by
    have hmul : a * c ≤ (1 - (1 + t ^ 2) / 4 * s ^ 2 / 2) * (1 - s ^ 2 / 2) :=
      mul_le_mul hahi hchi h2c.le (by linarith [hts2_le, hs2_le])
    have hexp : (1 - (1 + t ^ 2) / 4 * s ^ 2 / 2) * (1 - s ^ 2 / 2) =
        1 - (5 + t ^ 2) / 8 * s ^ 2 + (s ^ 4 + t ^ 2 * s ^ 4) / 16 := by ring
    linarith [sq_nonneg (s ^ 2), hts4_le]
  have hac_lo : 1 - (5 + t ^ 2) / 8 * s ^ 2 - 3 * s ^ 4 ≤ a * c := by
    have h2 : 0 ≤ 1 - s ^ 2 / 2 - s ^ 4 := by linarith [hs2_le, hs4_le]
    have hmul : (1 - (1 + t ^ 2) / 4 * s ^ 2 / 2 - s ^ 4) * (1 - s ^ 2 / 2 - s ^ 4) ≤ a * c :=
      mul_le_mul halo hclo h2 h2a.le
    have hs6_le : s ^ 6 ≤ s ^ 4 / 256 := by nlinarith [hs2_le, sq_nonneg (s ^ 2)]
    have hts6_nn : 0 ≤ t ^ 2 * s ^ 6 := mul_nonneg ht2_nn (by positivity)
    have hexp : (1 - (1 + t ^ 2) / 4 * s ^ 2 / 2 - s ^ 4) * (1 - s ^ 2 / 2 - s ^ 4) =
        1 - (5 + t ^ 2) / 8 * s ^ 2 - 2 * s ^ 4 + (s ^ 4 + t ^ 2 * s ^ 4) / 16 +
        (5 + t ^ 2) / 8 * s ^ 6 + s ^ 8 := by ring
    have hs8_nn : 0 ≤ s ^ 8 := by positivity
    have hs6_nn : 0 ≤ s ^ 6 := by positivity
    linarith [sq_nonneg (s ^ 2), hts4_nn, hs6_nn, hts6_nn, hs8_nn]
  have hc_c2_hi : c * (1 - 2 * s ^ 2) ≤ 1 - 5 / 2 * s ^ 2 + s ^ 4 := by
    have hmul := mul_le_mul_of_nonneg_right hchi h1m2s2_nn
    have hexp : (1 - s ^ 2 / 2) * (1 - 2 * s ^ 2) = 1 - 5 / 2 * s ^ 2 + s ^ 4 := by ring
    linarith
  have hc_c2_lo : 1 - 5 / 2 * s ^ 2 - 2 * s ^ 4 ≤ c * (1 - 2 * s ^ 2) := by
    have hmul := mul_le_mul_of_nonneg_right hclo h1m2s2_nn
    have hexp : (1 - s ^ 2 / 2 - s ^ 4) * (1 - 2 * s ^ 2) = 1 - 5 / 2 * s ^ 2 + 2 * s ^ 6 := by ring
    have hs6_nn : 0 ≤ s ^ 6 := by positivity
    linarith [sq_nonneg (s ^ 2)]
  have ha_c2_hi : a * (1 - 2 * s ^ 2) ≤ 1 - (17 + t ^ 2) / 8 * s ^ 2 + s ^ 4 := by
    have hmul := mul_le_mul_of_nonneg_right hahi h1m2s2_nn
    have hexp : (1 - (1 + t ^ 2) / 4 * s ^ 2 / 2) * (1 - 2 * s ^ 2) =
        1 - (17 + t ^ 2) / 8 * s ^ 2 + (s ^ 4 + t ^ 2 * s ^ 4) / 4 := by ring
    linarith [sq_nonneg (s ^ 2), hts4_le]
  have ha_c2_lo : 1 - (17 + t ^ 2) / 8 * s ^ 2 - 2 * s ^ 4 ≤ a * (1 - 2 * s ^ 2) := by
    have hmul := mul_le_mul_of_nonneg_right halo h1m2s2_nn
    have hexp : (1 - (1 + t ^ 2) / 4 * s ^ 2 / 2 - s ^ 4) * (1 - 2 * s ^ 2) =
        1 - (17 + t ^ 2) / 8 * s ^ 2 - 3 / 4 * s ^ 4 + t ^ 2 * s ^ 4 / 4 + 2 * s ^ 6 := by ring
    have hs6_nn : 0 ≤ s ^ 6 := by positivity
    linarith [sq_nonneg (s ^ 2), hts4_nn]
  have hcs2_hi : c * s ^ 2 ≤ s ^ 2 := by nlinarith [hc_le1, hs2_pos]
  have hcs2_lo : s ^ 2 - s ^ 4 ≤ c * s ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_right hclo hs2_pos.le
    have hs6_le : s ^ 6 ≤ s ^ 4 / 2 := by nlinarith [hs2_le, sq_nonneg (s ^ 2)]
    have hexp : (1 - s ^ 2 / 2 - s ^ 4) * s ^ 2 = s ^ 2 - s ^ 4 / 2 - s ^ 6 := by ring
    linarith [sq_nonneg (s ^ 2)]
  exact ⟨hs2_pos, hs2_le, hs4_le, hts2_le, hts2_nn, hc2, ha2, hc2θ, hs2θ,
    hac_hi, hac_lo, hc_c2_hi, hc_c2_lo, ha_c2_hi, ha_c2_lo, hcs2_hi, hcs2_lo⟩

private lemma ds_chain_dot_k1 {θ t : ℝ} (hθ0 : 0 < θ) (hθ : θ ≤ 1 / 16) (ht : |t| ≤ 1 / 2) (j : Fin 5) :
    let n : R3 := fun c => dsDir θ t 0 c - dsDir θ t 1 c
    (j.val < 1 → 0 < dot3 n (dsDir θ t j)) ∧ (1 ≤ j.val → dot3 n (dsDir θ t j) < 0) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17⟩ :=
    ds_chain_bounds hθ0 hθ ht
  intro n
  have ⟨_, _, _, hchi⟩ := cos_quad_bounds hθ0 hθ
  fin_cases j
  · refine ⟨fun _ => ?_, fun h => by simp at h⟩
    unfold dot3 n dsDir exDir; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, h8, h9]
    have heq : (1 - 2 * Real.sin θ ^ 2 - Real.cos θ) * (1 - 2 * Real.sin θ ^ 2) +
        (-(2 * Real.sin θ * Real.cos θ) - -Real.sin θ) * -(2 * Real.sin θ * Real.cos θ) + (0 - 0) * 0 =
        1 - Real.cos θ := by linear_combination 4 * Real.sin θ ^ 2 * Real.cos_sq_add_sin_sq θ
    linarith
  · refine ⟨fun h => by simp at h, fun _ => ?_⟩
    unfold dot3 n dsDir exDir; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, h8, h9]
    have heq : (1 - 2 * Real.sin θ ^ 2 - Real.cos θ) * Real.cos θ +
        (-(2 * Real.sin θ * Real.cos θ) - -Real.sin θ) * -Real.sin θ + (0 - 0) * 0 =
        -(1 - Real.cos θ) := by linear_combination -Real.cos_sq_add_sin_sq θ
    linarith
  · refine ⟨fun h => by simp at h, fun _ => ?_⟩
    unfold dot3 n dsDir exDir; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, h8, h9]; linarith
  · refine ⟨fun h => by simp at h, fun _ => ?_⟩
    unfold dot3 n dsDir exDir; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, h8, h9]; linarith
  · refine ⟨fun h => by simp at h, fun _ => ?_⟩
    unfold dot3 n dsDir exDir; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, h8, h9]; linarith

private lemma ds_chain_dot_k2 {θ t : ℝ} (hθ0 : 0 < θ) (hθ : θ ≤ 1 / 16) (ht : |t| ≤ 1 / 2) (j : Fin 5) :
    let n : R3 := fun c => dsDir θ t 1 c - dsDir θ t 2 c
    (j.val < 2 → 0 < dot3 n (dsDir θ t j)) ∧ (2 ≤ j.val → dot3 n (dsDir θ t j) < 0) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17⟩ :=
    ds_chain_bounds hθ0 hθ ht
  intro n
  fin_cases j
  · refine ⟨fun _ => ?_, fun h => by simp at h⟩
    unfold dot3 n dsDir exDir; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, h8, h9]; linarith
  · refine ⟨fun _ => ?_, fun h => by simp at h⟩
    unfold dot3 n dsDir exDir; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; linarith
  · refine ⟨fun h => by simp at h, fun _ => ?_⟩
    unfold dot3 n dsDir exDir; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; linarith
  · refine ⟨fun h => by simp at h, fun _ => ?_⟩
    unfold dot3 n dsDir exDir; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; linarith
  · refine ⟨fun h => by simp at h, fun _ => ?_⟩
    unfold dot3 n dsDir exDir; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; linarith

private lemma ds_chain_dot_k3 {θ t : ℝ} (hθ0 : 0 < θ) (hθ : θ ≤ 1 / 16) (ht : |t| ≤ 1 / 2) (j : Fin 5) :
    let n : R3 := fun c => dsDir θ t 2 c - dsDir θ t 3 c
    (j.val < 3 → 0 < dot3 n (dsDir θ t j)) ∧ (3 ≤ j.val → dot3 n (dsDir θ t j) < 0) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17⟩ :=
    ds_chain_bounds hθ0 hθ ht
  intro n
  fin_cases j
  · refine ⟨fun _ => ?_, fun h => by simp at h⟩
    unfold dot3 n dsDir exDir; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, h8, h9]; linarith
  · refine ⟨fun _ => ?_, fun h => by simp at h⟩
    unfold dot3 n dsDir exDir; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; linarith
  · refine ⟨fun _ => ?_, fun h => by simp at h⟩
    unfold dot3 n dsDir exDir; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; linarith
  · refine ⟨fun h => by simp at h, fun _ => ?_⟩
    unfold dot3 n dsDir exDir; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; linarith
  · refine ⟨fun h => by simp at h, fun _ => ?_⟩
    unfold dot3 n dsDir exDir; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; linarith

private lemma ds_chain_dot_k4 {θ t : ℝ} (hθ0 : 0 < θ) (hθ : θ ≤ 1 / 16) (ht : |t| ≤ 1 / 2) (j : Fin 5) :
    let n : R3 := fun c => dsDir θ t 3 c - dsDir θ t 4 c
    (j.val < 4 → 0 < dot3 n (dsDir θ t j)) ∧ (4 ≤ j.val → dot3 n (dsDir θ t j) < 0) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17⟩ :=
    ds_chain_bounds hθ0 hθ ht
  intro n
  fin_cases j
  · refine ⟨fun _ => ?_, fun h => by simp at h⟩
    unfold dot3 n dsDir exDir; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, h8, h9]; linarith
  · refine ⟨fun _ => ?_, fun h => by simp at h⟩
    unfold dot3 n dsDir exDir; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; linarith
  · refine ⟨fun _ => ?_, fun h => by simp at h⟩
    unfold dot3 n dsDir exDir; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; linarith
  · refine ⟨fun _ => ?_, fun h => by simp at h⟩
    unfold dot3 n dsDir exDir; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; linarith
  · refine ⟨fun h => by simp at h, fun _ => ?_⟩
    unfold dot3 n dsDir exDir; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; linarith

/-- All 20 chain-vertex support inequalities for `dsDir` (and hence also for `exDir`, indices `1..4`!)
proved cleanly from the quadratic bounds on `cos θ` and `aVal θ t`! -/
lemma ds_chain_dot_sign {θ t : ℝ} (hθ0 : 0 < θ) (hθ : θ ≤ 1 / 16) (ht : |t| ≤ 1 / 2)
    (k j : Fin 5) (hk : 1 ≤ k.val) :
    let n : R3 := fun c => dsDir θ t ⟨k.val - 1, by omega⟩ c - dsDir θ t k c
    (j.val < k.val → 0 < dot3 n (dsDir θ t j)) ∧ (k.val ≤ j.val → dot3 n (dsDir θ t j) < 0) := by
  fin_cases k
  · simp at hk
  · exact ds_chain_dot_k1 hθ0 hθ ht j
  · exact ds_chain_dot_k2 hθ0 hθ ht j
  · exact ds_chain_dot_k3 hθ0 hθ ht j
  · exact ds_chain_dot_k4 hθ0 hθ ht j

/-! ### Part 4: Global Replaced Polygon, Transported Frames, Strict Support, and `Axes` -/

/-- Embed a local `R3` vector into `S.E` along `(uBase j, JuBase j, aux)` where `aux` is
`extraAxis r hr` (for exchange blocks) or `0` (for planar blocks). -/
def lift3 (j : ℕ) (aux : S.E) (w : R3) : S.E :=
  w 0 • S.uBase j + w 1 • S.JuBase j + w 2 • aux

lemma lift3_inner {j : ℕ} {aux : S.E} (haux_u : ⟪aux, S.uBase j⟫ = 0)
    (haux_Ju : ⟪aux, S.JuBase j⟫ = 0) (haux_norm : ⟪aux, aux⟫ = 1) (w₁ w₂ : R3) :
    ⟪S.lift3 j aux w₁, S.lift3 j aux w₂⟫ = dot3 w₁ w₂ := by
  have ⟨hu, hJu, huJu⟩ := S.uBase_ortho j
  have hJuu : ⟪S.JuBase j, S.uBase j⟫ = 0 := by rw [real_inner_comm]; exact huJu
  have hu_aux : ⟪S.uBase j, aux⟫ = 0 := by rw [real_inner_comm]; exact haux_u
  have hJu_aux : ⟪S.JuBase j, aux⟫ = 0 := by rw [real_inner_comm]; exact haux_Ju
  simp only [lift3, dot3, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    hu, hJu, huJu, hJuu, haux_u, haux_Ju, hu_aux, hJu_aux, haux_norm]
  ring

lemma lift3_inner_planar {j : ℕ} (w₁ w₂ : R3) :
    ⟪S.lift3 j 0 w₁, S.lift3 j 0 w₂⟫ = w₁ 0 * w₂ 0 + w₁ 1 * w₂ 1 := by
  have ⟨hu, hJu, huJu⟩ := S.uBase_ortho j
  have hJuu : ⟪S.JuBase j, S.uBase j⟫ = 0 := by rw [real_inner_comm]; exact huJu
  simp only [lift3, smul_zero, add_zero, inner_add_left, inner_add_right,
    real_inner_smul_left, real_inner_smul_right, hu, hJu, huJu, hJuu]
  ring

/-- Auxiliary third axis of block `b` (`extraAxis i hi` on `up i` / `down i`, `0` on planar blocks). -/
def blockAux (b : S.Block) : S.E :=
  match S.blockKind b with
  | .up i hi => S.extraAxis i hi
  | .down i hi => S.extraAxis i hi
  | .sameAB => 0
  | .sameBA => 0

/-- Local direction `w : R3` of replacement edge `r : Fin (repCount b)` on side `s_1` of block `b`. -/
def repLocalDir (b : S.Block) (θ t : ℝ) (r : Fin (S.repCount b)) : R3 :=
  match hk : S.blockKind b with
  | .up _ _ =>
    have hrc : S.repCount b = 4 := by unfold repCount; rw [hk]
    exDir θ t ⟨r.val, by have := r.isLt; omega⟩
  | .down _ _ =>
    have hrc : S.repCount b = 5 := by unfold repCount; rw [hk]
    dsDir θ t ⟨r.val, by have := r.isLt; omega⟩
  | .sameAB => planarDir (S.repCount b) θ r.val
  | .sameBA => planarDir (S.repCount b) θ r.val

/-- Positive length of replacement edge `r : Fin (repCount b)` on side `s_1` of block `b`. -/
def repLocalLen (b : S.Block) (θ t : ℝ) (r : Fin (S.repCount b)) : ℝ :=
  match hk : S.blockKind b with
  | .up _ _ => exchLen θ t
  | .down _ _ =>
    have hrc : S.repCount b = 5 := by unfold repCount; rw [hk]
    dsLen θ t ⟨r.val, by have := r.isLt; omega⟩
  | .sameAB => planarLen (S.repCount b) θ
  | .sameBA => planarLen (S.repCount b) θ

lemma repLocalDir_up {b : S.Block} {i : ℕ} {hi : i + 1 < S.m} (hk : S.blockKind b = .up i hi)
    (θ t : ℝ) (r : Fin (S.repCount b)) :
    S.repLocalDir b θ t r = exDir θ t ⟨r.val, by have := r.isLt; have hrc : S.repCount b = 4 := (by unfold repCount; rw [hk]); omega⟩ := by
  unfold repLocalDir; split <;> (first | rfl | (rename_i heq; rw [hk] at heq; cases heq))

lemma repLocalDir_down {b : S.Block} {i : ℕ} {hi : i + 1 < S.m} (hk : S.blockKind b = .down i hi)
    (θ t : ℝ) (r : Fin (S.repCount b)) :
    S.repLocalDir b θ t r = dsDir θ t ⟨r.val, by have := r.isLt; have hrc : S.repCount b = 5 := (by unfold repCount; rw [hk]); omega⟩ := by
  unfold repLocalDir; split <;> (first | rfl | (rename_i heq; rw [hk] at heq; cases heq))

lemma repLocalDir_sameAB {b : S.Block} (hk : S.blockKind b = .sameAB)
    (θ t : ℝ) (r : Fin (S.repCount b)) :
    S.repLocalDir b θ t r = planarDir (S.repCount b) θ r.val := by
  unfold repLocalDir; split <;> simp_all

lemma repLocalDir_sameBA {b : S.Block} (hk : S.blockKind b = .sameBA)
    (θ t : ℝ) (r : Fin (S.repCount b)) :
    S.repLocalDir b θ t r = planarDir (S.repCount b) θ r.val := by
  unfold repLocalDir; split <;> simp_all

lemma repLocalLen_up {b : S.Block} {i : ℕ} {hi : i + 1 < S.m} (hk : S.blockKind b = .up i hi)
    (θ t : ℝ) (r : Fin (S.repCount b)) :
    S.repLocalLen b θ t r = exchLen θ t := by
  unfold repLocalLen; split <;> simp_all

lemma repLocalLen_down {b : S.Block} {i : ℕ} {hi : i + 1 < S.m} (hk : S.blockKind b = .down i hi)
    (θ t : ℝ) (r : Fin (S.repCount b)) :
    S.repLocalLen b θ t r = dsLen θ t ⟨r.val, by have := r.isLt; have hrc : S.repCount b = 5 := (by unfold repCount; rw [hk]); omega⟩ := by
  unfold repLocalLen; split <;> simp_all

lemma repLocalLen_sameAB {b : S.Block} (hk : S.blockKind b = .sameAB)
    (θ t : ℝ) (r : Fin (S.repCount b)) :
    S.repLocalLen b θ t r = planarLen (S.repCount b) θ := by
  unfold repLocalLen; split <;> simp_all

lemma repLocalLen_sameBA {b : S.Block} (hk : S.blockKind b = .sameBA)
    (θ t : ℝ) (r : Fin (S.repCount b)) :
    S.repLocalLen b θ t r = planarLen (S.repCount b) θ := by
  unfold repLocalLen; split <;> simp_all

/-- Global unit velocity of edge `a = ⟨b, k⟩ : Edge` for parameters `(θ, t)`:
- `k = 0`: base side `baseStart b`
- `1 ≤ k ≤ repCount b`: replacement edge `k - 1` on base side `baseStart b + 1`
- `k > repCount b`: remaining base side `baseStart b + 1 + (k - repCount b)`. -/
def vel (θ t : ℝ) (a : S.Edge) : S.E :=
  let b := a.1
  let k := a.2.val
  if h0 : k = 0 then S.uBase (S.baseStart b)
  else if hr : k ≤ S.repCount b then
    S.lift3 (S.baseStart b + 1) (S.blockAux b) (S.repLocalDir b θ t ⟨k - 1, by omega⟩)
  else
    S.uBase (S.baseStart b + 1 + (k - S.repCount b))

/-- Global positive length of edge `a = ⟨b, k⟩ : Edge`. -/
def len (θ t : ℝ) (a : S.Edge) : ℝ :=
  let b := a.1
  let k := a.2.val
  if h0 : k = 0 then 1
  else if hr : k ≤ S.repCount b then
    S.repLocalLen b θ t ⟨k - 1, by omega⟩
  else 1

/-- Global vertex position of edge `a = ⟨b, k⟩ : Edge`. -/
def pt (θ t : ℝ) (a : S.Edge) : S.E :=
  let b := a.1
  let k := a.2.val
  if _h0 : k = 0 then S.PBase (S.baseStart b)
  else if _hr : k ≤ S.repCount b then
    S.PBase (S.baseStart b + 1) +
      ∑ r ∈ Finset.univ.filter (fun r : Fin (S.repCount b) => r.val < k - 1),
        S.repLocalLen b θ t r • S.lift3 (S.baseStart b + 1) (S.blockAux b) (S.repLocalDir b θ t r)
  else
    S.PBase (S.baseStart b + 1 + (k - S.repCount b))

/-- Outward reflection normal at vertex `a`: `vel (step.symm a) - vel a`. -/
def wallNormal (θ t : ℝ) (a : S.Edge) : S.E :=
  S.vel θ t (S.step.symm a) - S.vel θ t a

lemma vel_start (θ t : ℝ) (b : S.Block) : S.vel θ t (S.start b) = S.uBase (S.baseStart b) := by
  simp [vel, start, Blocks.first]

lemma pt_start (θ t : ℝ) (b : S.Block) : S.pt θ t (S.start b) = S.PBase (S.baseStart b) := by
  simp [pt, start, Blocks.first]

lemma vel_last (θ t : ℝ) (b : S.Block) :
    S.vel θ t (S.lastEdge b) = S.uBase (S.baseStart b + S.baseSides b - 1) := by
  unfold vel lastEdge Blocks.last
  dsimp only
  have hge := S.countEdge_ge4 b
  have hrc := S.repCount_ge2 b
  have hbs := S.baseSides_ge3 b
  have hce : S.countEdge b = S.repCount b + S.baseSides b - 1 := rfl
  have hne0 : S.countEdge b - 1 ≠ 0 := by omega
  have hgt : ¬ S.countEdge b - 1 ≤ S.repCount b := by omega
  simp only [hne0, hgt, ↓reduceDIte]
  congr 1; omega

lemma wallNormal_start (θ t : ℝ) (b : S.Block) :
    S.wallNormal θ t (S.start b) = (-2 * S.bVal) • S.wSw (S.baseStart b) := by
  unfold wallNormal
  let bp := S.nextBlock.symm b
  have hbp : S.nextBlock bp = b := S.nextBlock.apply_symm_apply b
  have hsymm : S.step.symm (S.start b) = S.lastEdge bp := by
    have h1 : S.step (S.lastEdge bp) = S.start b := by
      unfold step lastEdge start
      rw [Blocks.step_last S.countEdge_pos S.nextBlock bp, hbp]
    rw [← h1, Equiv.symm_apply_apply]
  rw [hsymm, vel_last, vel_start]
  have hmod : (S.baseStart bp + S.baseSides bp - 1) % S.N = (S.baseStart b + S.N - 1) % S.N := by
    have hs := S.baseStart_step bp; rw [hbp] at hs
    have hle := S.baseStart_lt_N bp
    have hbs := S.baseSides_ge3 bp
    have hN := S.N_ge7
    by_cases heq : S.baseStart bp + S.baseSides bp = S.N
    · rw [heq, Nat.mod_self] at hs
      rw [heq, ← hs, zero_add]
    · have hlt : S.baseStart bp + S.baseSides bp < S.N := by omega
      rw [Nat.mod_eq_of_lt hlt] at hs
      rw [← hs, show S.baseStart bp + S.baseSides bp + S.N - 1 = (S.baseStart bp + S.baseSides bp - 1) + S.N by omega,
        Nat.add_mod_right]
  rw [← S.uBase_periodic (S.baseStart bp + S.baseSides bp - 1), hmod, S.uBase_periodic]
  have hsw := S.sw_dirs (S.baseStart b)
  rw [hsw.2.2.1, hsw.1]
  rw [sub_add_eq_sub_sub, sub_sub_cancel_left, ← neg_smul, ← sub_smul]
  have : -S.bVal - S.bVal = -2 * S.bVal := by ring
  rw [this]

lemma rep_sum_disp (b : S.Block) {θ t : ℝ} (hθ0 : 0 < θ) (hθ : θ ≤ 1 / 16) (ht : |t| ≤ 1 / 2) :
    (∑ r : Fin (S.repCount b),
      S.repLocalLen b θ t r • S.lift3 (S.baseStart b + 1) (S.blockAux b) (S.repLocalDir b θ t r)) =
    S.uBase (S.baseStart b + 1) := by
  have hθ' : |θ| ≤ 1 / 4 := by rw [abs_of_pos hθ0]; linarith
  have hsplit : (∑ r : Fin (S.repCount b),
      S.repLocalLen b θ t r • S.lift3 (S.baseStart b + 1) (S.blockAux b) (S.repLocalDir b θ t r)) =
      (∑ r : Fin (S.repCount b), S.repLocalLen b θ t r * S.repLocalDir b θ t r 0) • S.uBase (S.baseStart b + 1) +
      (∑ r : Fin (S.repCount b), S.repLocalLen b θ t r * S.repLocalDir b θ t r 1) • S.JuBase (S.baseStart b + 1) +
      (∑ r : Fin (S.repCount b), S.repLocalLen b θ t r * S.repLocalDir b θ t r 2) • S.blockAux b := by
    simp only [lift3, smul_add, smul_smul, Finset.sum_add_distrib, ← Finset.sum_smul]
  rw [hsplit]
  have h012 :
      (∑ r : Fin (S.repCount b), S.repLocalLen b θ t r * S.repLocalDir b θ t r 0) = 1 ∧
      (∑ r : Fin (S.repCount b), S.repLocalLen b θ t r * S.repLocalDir b θ t r 1) = 0 ∧
      (∑ r : Fin (S.repCount b), S.repLocalLen b θ t r * S.repLocalDir b θ t r 2) = 0 := by
    cases hk : S.blockKind b with
    | up i hi =>
      have hrc : S.repCount b = 4 := by unfold repCount; rw [hk]
      simp_rw [S.repLocalLen_up hk, S.repLocalDir_up hk]
      refine ⟨?_, ?_, ?_⟩ <;>
        (let e : Fin (S.repCount b) ≃ Fin 4 := finCongr hrc
         rw [← Equiv.sum_comp e.symm])
      · simpa [e] using (exch_disp hθ' ht).1
      · simpa [e] using (exch_disp hθ' ht).2.1
      · simpa [e] using (exch_disp hθ' ht).2.2
    | down i hi =>
      have hrc : S.repCount b = 5 := by unfold repCount; rw [hk]
      simp_rw [S.repLocalLen_down hk, S.repLocalDir_down hk]
      refine ⟨?_, ?_, ?_⟩ <;>
        (let e : Fin (S.repCount b) ≃ Fin 5 := finCongr hrc
         rw [← Equiv.sum_comp e.symm])
      · simpa [e] using (ds_disp hθ0 hθ ht).1
      · simpa [e] using (ds_disp hθ0 hθ ht).2.1
      · simpa [e] using (ds_disp hθ0 hθ ht).2.2
    | sameAB =>
      simp_rw [S.repLocalLen_sameAB hk, S.repLocalDir_sameAB hk]
      exact planar_disp (S.repCount_ge2 b) hθ0 (by linarith)
    | sameBA =>
      simp_rw [S.repLocalLen_sameBA hk, S.repLocalDir_sameBA hk]
      exact planar_disp (S.repCount_ge2 b) hθ0 (by linarith)
  rw [h012.1, h012.2.1, h012.2.2, one_smul, zero_smul, zero_smul, add_zero, add_zero]

lemma len_pos {θ t : ℝ} (hθ0 : 0 < θ) (hθ : θ ≤ 1 / 16) (ht : |t| ≤ 1 / 2) (a : S.Edge) :
    0 < S.len θ t a := by
  have hθ' : |θ| ≤ 1 / 4 := by rw [abs_of_pos hθ0]; linarith
  unfold len; dsimp only
  split_ifs with h0 hr
  · exact one_pos
  · unfold repLocalLen
    split
    · exact (exchLen_pos hθ' ht).1
    · exact (dsLen_pos hθ0 hθ ht _).1
    · exact (planarLen_pos (S.repCount_ge2 a.1) hθ0 (by linarith)).1
    · exact (planarLen_pos (S.repCount_ge2 a.1) hθ0 (by linarith)).1
  · exact one_pos

lemma vel_unit {θ t : ℝ} (hθ0 : 0 < θ) (hθ : θ ≤ 1 / 16) (ht : |t| ≤ 1 / 2) (a : S.Edge) :
    ‖S.vel θ t a‖ = 1 := by
  have hθ' : |θ| ≤ 1 / 4 := by rw [abs_of_pos hθ0]; linarith
  have hsq : ⟪S.vel θ t a, S.vel θ t a⟫ = 1 := by
    unfold vel; dsimp only
    split_ifs with h0 hr
    · exact (S.uBase_ortho _).1
    · cases hk : S.blockKind a.1 with
      | up i hi =>
        simp only [blockAux, hk, S.repLocalDir_up hk]
        have hao := S.extraAxis_ortho i hi
        rw [S.lift3_inner (by rw [real_inner_comm]; exact S.planeVec_extra_inner _ _ i hi)
          (by rw [real_inner_comm]; exact S.planeVec_extra_inner _ _ i hi) hao.1]
        exact exDir_unit hθ' ht _
      | down i hi =>
        simp only [blockAux, hk, S.repLocalDir_down hk]
        have hao := S.extraAxis_ortho i hi
        rw [S.lift3_inner (by rw [real_inner_comm]; exact S.planeVec_extra_inner _ _ i hi)
          (by rw [real_inner_comm]; exact S.planeVec_extra_inner _ _ i hi) hao.1]
        exact dsDir_unit hθ' ht _
      | sameAB =>
        simp only [blockAux, hk, S.repLocalDir_sameAB hk]
        rw [S.lift3_inner_planar]
        have h := planarDir_unit (S.repCount a.1) θ (a.2.val - 1)
        unfold dot3 planarDir at h; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h
        unfold planarDir; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; linarith
      | sameBA =>
        simp only [blockAux, hk, S.repLocalDir_sameBA hk]
        rw [S.lift3_inner_planar]
        have h := planarDir_unit (S.repCount a.1) θ (a.2.val - 1)
        unfold dot3 planarDir at h; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h
        unfold planarDir; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; linarith
    · exact (S.uBase_ortho _).1
  rw [real_inner_self_eq_norm_sq] at hsq
  nlinarith [norm_nonneg (S.vel θ t a)]

lemma chord_eq {θ t : ℝ} (hθ0 : 0 < θ) (hθ : θ ≤ 1 / 16) (ht : |t| ≤ 1 / 2) (a : S.Edge) :
    S.pt θ t (S.step a) - S.pt θ t a = S.len θ t a • S.vel θ t a := by
  rcases a with ⟨b, ⟨k, hk⟩⟩
  by_cases hlast : k + 1 = S.countEdge b
  · have hstep : S.step ⟨b, ⟨k, hk⟩⟩ = S.start (S.nextBlock b) :=
      Blocks.step_end S.countEdge_pos S.nextBlock ⟨b, ⟨k, hk⟩⟩ hlast
    rw [hstep, pt_start]
    have hce : S.countEdge b = S.repCount b + S.baseSides b - 1 := rfl
    have hrc := S.repCount_ge2 b; have hbs := S.baseSides_ge3 b
    have hne0 : k ≠ 0 := by omega
    have hgt : ¬ k ≤ S.repCount b := by omega
    unfold pt len vel; dsimp only
    simp only [hne0, hgt, ↓reduceDIte, one_smul]
    have hidx : S.baseStart b + 1 + (k - S.repCount b) = S.baseStart b + S.baseSides b - 1 := by omega
    have hnext : S.PBase (S.baseStart (S.nextBlock b)) = S.PBase (S.baseStart b + S.baseSides b) := by
      rw [← S.baseStart_step b, S.PBase_periodic]
    rw [hnext, hidx]
    have hstep' := S.PBase_step (S.baseStart b + S.baseSides b - 1)
    rw [show S.baseStart b + S.baseSides b - 1 + 1 = S.baseStart b + S.baseSides b by omega] at hstep'
    exact hstep'
  · have hlt : k + 1 < S.countEdge b := by omega
    have hstep : S.step ⟨b, ⟨k, hk⟩⟩ = ⟨b, ⟨k + 1, hlt⟩⟩ :=
      Blocks.step_inside S.countEdge_pos S.nextBlock ⟨b, ⟨k, hk⟩⟩ hlt
    rw [hstep]
    by_cases hk0 : k = 0
    · subst hk0
      unfold pt len vel; dsimp only
      have hrc := S.repCount_ge2 b
      simp only [↓reduceDIte, Nat.add_eq_zero_iff, one_ne_zero, and_false,
        show 0 + 1 ≤ S.repCount b by omega, Nat.sub_self, Nat.not_lt_zero, Finset.filter_false,
        Finset.sum_empty, add_zero, one_smul]
      exact S.PBase_step (S.baseStart b)
    · by_cases hkr : k < S.repCount b
      · unfold pt len vel; dsimp only
        have hk1_ne0 : k + 1 ≠ 0 := by omega
        have hk1_le : k + 1 ≤ S.repCount b := by omega
        have hk_le : k ≤ S.repCount b := by omega
        simp only [hk0, hk1_ne0, hk1_le, hk_le, ↓reduceDIte]
        rw [add_sub_add_left_eq_sub]
        let r0 : Fin (S.repCount b) := ⟨k - 1, by omega⟩
        have hfil : Finset.univ.filter (fun r : Fin (S.repCount b) => r.val < k + 1 - 1) =
            insert r0 (Finset.univ.filter (fun r : Fin (S.repCount b) => r.val < k - 1)) := by
          ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff, r0]
          omega
        have hnot : r0 ∉ Finset.univ.filter (fun r : Fin (S.repCount b) => r.val < k - 1) := by simp [r0]
        rw [hfil, Finset.sum_insert hnot, add_sub_cancel_right]
      · by_cases hkeq : k = S.repCount b
        · unfold pt len vel; dsimp only
          have hk1_ne0 : k + 1 ≠ 0 := by omega
          have hk1_gt : ¬ (k + 1 ≤ S.repCount b) := by omega
          have hk_le : k ≤ S.repCount b := by omega
          simp only [hk0, hk1_ne0, hk1_gt, hk_le, ↓reduceDIte]
          have hidx : S.baseStart b + 1 + (k + 1 - S.repCount b) = (S.baseStart b + 1) + 1 := by omega
          rw [hidx]
          let rlast : Fin (S.repCount b) := ⟨k - 1, by omega⟩
          have hall : (Finset.univ : Finset (Fin (S.repCount b))) =
              insert rlast (Finset.univ.filter (fun r : Fin (S.repCount b) => r.val < k - 1)) := by
            ext r; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and, Fin.ext_iff, true_iff]
            dsimp only [rlast]; have := r.isLt; omega
          have hnot : rlast ∉ Finset.univ.filter (fun r : Fin (S.repCount b) => r.val < k - 1) := by simp [rlast]
          have hdisp := S.rep_sum_disp b hθ0 hθ ht
          have hsub : S.PBase ((S.baseStart b + 1) + 1) - S.PBase (S.baseStart b + 1) = S.uBase (S.baseStart b + 1) :=
            S.PBase_step (S.baseStart b + 1)
          rw [← hdisp, hall, Finset.sum_insert hnot] at hsub
          have hsub2 : S.PBase ((S.baseStart b + 1) + 1) -
              (S.PBase (S.baseStart b + 1) +
                ∑ r ∈ Finset.univ.filter (fun r : Fin (S.repCount b) => r.val < k - 1),
                  S.repLocalLen b θ t r • S.lift3 (S.baseStart b + 1) (S.blockAux b) (S.repLocalDir b θ t r)) =
              S.repLocalLen b θ t rlast • S.lift3 (S.baseStart b + 1) (S.blockAux b) (S.repLocalDir b θ t rlast) := by
            rw [← sub_sub, hsub, add_sub_cancel_right]
          exact hsub2
        · unfold pt len vel; dsimp only
          have hk1_ne0 : k + 1 ≠ 0 := by omega
          have hk1_gt : ¬ (k + 1 ≤ S.repCount b) := by omega
          have hk_gt : ¬ (k ≤ S.repCount b) := by omega
          simp only [hk0, hk1_ne0, hk1_gt, hk_gt, ↓reduceDIte, one_smul]
          have hidx : S.baseStart b + 1 + (k + 1 - S.repCount b) = (S.baseStart b + 1 + (k - S.repCount b)) + 1 := by omega
          rw [hidx, S.PBase_step]

/-! ### Reflection-Transported Orthonormal Frames Across Every Block -/

/-- Householder reflection in `S.E` across `n^⊥`. -/
def reflE (n w : S.E) : S.E := w - (2 * ⟪n, w⟫ / ⟪n, n⟫) • n

lemma reflE_inner {n : S.E} (hn : ⟪n, n⟫ ≠ 0) (u v : S.E) :
    ⟪S.reflE n u, S.reflE n v⟫ = ⟪u, v⟫ := by
  unfold reflE
  simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right]
  rw [real_inner_comm u n, real_inner_comm v n]
  field_simp [hn]; ring

lemma reflE_self_vel {u v : S.E} (hu : ⟪u, u⟫ = 1) (hv : ⟪v, v⟫ = 1) (hne : ⟪u - v, u - v⟫ ≠ 0) :
    S.reflE (u - v) u = v := by
  have hnn : ⟪u - v, u - v⟫ = 2 - 2 * ⟪u, v⟫ := by
    simp only [inner_sub_left, inner_sub_right, hu, hv, real_inner_comm v u]; ring
  have hnu : ⟪u - v, u⟫ = 1 - ⟪u, v⟫ := by
    simp only [inner_sub_left, hu, real_inner_comm v u]
  unfold reflE; rw [hnu, hnn]
  have h2 : 2 - 2 * ⟪u, v⟫ ≠ 0 := by rwa [← hnn]
  have h1 : 1 - ⟪u, v⟫ ≠ 0 := by intro h; apply h2; linarith
  have hf : 2 * (1 - ⟪u, v⟫) / (2 - 2 * ⟪u, v⟫) = 1 := by field_simp [h1, h2]
  rw [hf, one_smul]; abel

lemma reflE_ortho_fix {n w : S.E} (h : ⟪n, w⟫ = 0) : S.reflE n w = w := by
  unfold reflE; rw [h, mul_zero, zero_div, zero_smul, sub_zero]

lemma reflE_plane_J {α₁ α₂ : ℝ} (hne : ⟪S.planeVec (Real.cos α₁) (Real.sin α₁) - S.planeVec (Real.cos α₂) (Real.sin α₂),
    S.planeVec (Real.cos α₁) (Real.sin α₁) - S.planeVec (Real.cos α₂) (Real.sin α₂)⟫ ≠ 0) :
    S.reflE (S.planeVec (Real.cos α₁) (Real.sin α₁) - S.planeVec (Real.cos α₂) (Real.sin α₂))
      (S.planeVec (-Real.sin α₁) (Real.cos α₁)) = -S.planeVec (-Real.sin α₂) (Real.cos α₂) := by
  set u₁ := S.planeVec (Real.cos α₁) (Real.sin α₁)
  set u₂ := S.planeVec (Real.cos α₂) (Real.sin α₂)
  set J₁ := S.planeVec (-Real.sin α₁) (Real.cos α₁)
  set J₂ := S.planeVec (-Real.sin α₂) (Real.cos α₂)
  have hnn : ⟪u₁ - u₂, u₁ - u₂⟫ = 2 - 2 * (Real.cos α₁ * Real.cos α₂ + Real.sin α₁ * Real.sin α₂) := by
    simp only [inner_sub_left, inner_sub_right, u₁, u₂, planeVec_inner]
    linear_combination Real.cos_sq_add_sin_sq α₁ + Real.cos_sq_add_sin_sq α₂
  have hnJ : ⟪u₁ - u₂, J₁⟫ = Real.cos α₂ * Real.sin α₁ - Real.sin α₂ * Real.cos α₁ := by
    simp only [inner_sub_left, u₁, u₂, J₁, planeVec_inner]; ring
  unfold reflE; rw [hnJ, hnn]
  have h2 : 2 - 2 * (Real.cos α₁ * Real.cos α₂ + Real.sin α₁ * Real.sin α₂) ≠ 0 := by rwa [← hnn]
  simp only [u₁, u₂, J₁, J₂, planeVec]
  rw [add_sub_add_comm, ← sub_smul, ← sub_smul, smul_add, smul_smul, smul_smul,
    add_sub_add_comm, ← sub_smul, ← sub_smul, neg_add, ← neg_smul, ← neg_smul]
  congr 1
  · congr 1
    rw [div_mul_eq_mul_div, sub_eq_iff_eq_add, neg_neg]
    have hgoal : (2 * (Real.cos α₂ * Real.sin α₁ - Real.sin α₂ * Real.cos α₁) * (Real.cos α₁ - Real.cos α₂)) /
        (2 - 2 * (Real.cos α₁ * Real.cos α₂ + Real.sin α₁ * Real.sin α₂)) = -(Real.sin α₁ + Real.sin α₂) := by
      rw [div_eq_iff h2]
      linear_combination (-2 * Real.sin α₂) * Real.cos_sq_add_sin_sq α₁ +
        (-2 * Real.sin α₁) * Real.cos_sq_add_sin_sq α₂
    linarith
  · congr 1
    rw [div_mul_eq_mul_div, sub_eq_iff_eq_add]
    have hgoal : (2 * (Real.cos α₂ * Real.sin α₁ - Real.sin α₂ * Real.cos α₁) * (Real.sin α₁ - Real.sin α₂)) /
        (2 - 2 * (Real.cos α₁ * Real.cos α₂ + Real.sin α₁ * Real.sin α₂)) = Real.cos α₁ + Real.cos α₂ := by
      rw [div_eq_iff h2]
      linear_combination (2 * Real.cos α₂) * Real.cos_sq_add_sin_sq α₁ +
        (2 * Real.cos α₁) * Real.cos_sq_add_sin_sq α₂
    linarith

lemma reflE_lift3 {j : ℕ} {aux : S.E} (haux_u : ⟪aux, S.uBase j⟫ = 0)
    (haux_Ju : ⟪aux, S.JuBase j⟫ = 0) (haux_norm : ⟪aux, aux⟫ = 1) (n w : R3) :
    S.reflE (S.lift3 j aux n) (S.lift3 j aux w) = S.lift3 j aux (refl3 n w) := by
  unfold reflE refl3
  rw [S.lift3_inner haux_u haux_Ju haux_norm, S.lift3_inner haux_u haux_Ju haux_norm]
  unfold lift3
  simp only [sub_smul, smul_add, mul_smul]
  abel

/-- Initial outgoing frame `W_out b : Fin m → S.E` at `start b`:
- active col `act b`: `swSign b • JuBase (baseStart b)` (`-Jv` at `A`, `+Jv` at `B`),
- passive cols `k ≠ act b`: `passiveAxis (act b) k hk`. -/
def initFrame (b : S.Block) (k : Fin S.m) : S.E :=
  if hk : k = S.act b then S.swSign b • S.JuBase (S.baseStart b)
  else S.passiveAxis (S.act b) k hk

/-- Transport `initFrame b` step-by-step across internal turns `1 .. k` of block `b`. -/
def blockFrame (S : Spec) (θ t : ℝ) (b : S.Block) : ∀ k : ℕ, k < S.countEdge b → Fin S.m → S.E
  | 0, _, l => S.initFrame b l
  | k + 1, hk, l =>
    let prev := blockFrame S θ t b k (by omega) l
    let n := S.vel θ t ⟨b, ⟨k, by omega⟩⟩ - S.vel θ t ⟨b, ⟨k + 1, hk⟩⟩
    S.reflE n prev

def frame (θ t : ℝ) (a : S.Edge) (l : Fin S.m) : S.E :=
  blockFrame S θ t a.1 a.2.val a.2.isLt l

lemma initFrame_ortho (b : S.Block) :
    (∀ l, ⟪S.uBase (S.baseStart b), S.initFrame b l⟫ = 0) ∧
    (∀ l₁ l₂, ⟪S.initFrame b l₁, S.initFrame b l₂⟫ = if l₁ = l₂ then 1 else 0) := by
  constructor
  · intro l; unfold initFrame; split_ifs with hl
    · rw [real_inner_smul_right, (S.uBase_ortho _).2.2, mul_zero]
    · exact S.planeVec_passive_inner _ _ _ _ _
  · intro l₁ l₂; unfold initFrame
    by_cases h1 : l₁ = S.act b <;> by_cases h2 : l₂ = S.act b
    · subst h1; subst h2
      simp only [↓reduceDIte, ↓reduceIte, real_inner_smul_left, real_inner_smul_right, (S.uBase_ortho _).2.1, mul_one, ← sq, S.swSign_sq]
    · have hne : S.act b ≠ l₂ := fun heq => h2 heq.symm
      simp only [h1, h2, ↓reduceDIte, hne, ↓reduceIte, real_inner_smul_left]
      unfold JuBase; rw [S.planeVec_passive_inner, mul_zero]
    · simp only [h1, h2, ↓reduceDIte, ↓reduceIte, real_inner_smul_right]
      unfold JuBase; rw [real_inner_comm, S.planeVec_passive_inner, mul_zero]
    · simp only [h1, h2, ↓reduceDIte]
      exact S.passiveAxis_inner (S.act b) l₁ l₂ h1 h2

/-- Existence of exact exchange parameter `t(θ) ∈ [-2/5, -1/5]` plus strict support,
distinctness mod sign (`Caps.Axes`), and exact frame closure across ALL `2ν` switches for small `θ`! -/
lemma wallNormal_ne_zero_internal {θ t : ℝ} (hθ0 : 0 < θ) (hθ : θ ≤ 1 / 16) (hθβ : 2 * θ < S.β)
    (ht : |t| ≤ 1 / 2) (b : S.Block) {k : ℕ} (hk : k + 1 < S.countEdge b) :
    ⟪S.vel θ t ⟨b, ⟨k, by omega⟩⟩ - S.vel θ t ⟨b, ⟨k + 1, hk⟩⟩,
     S.vel θ t ⟨b, ⟨k, by omega⟩⟩ - S.vel θ t ⟨b, ⟨k + 1, hk⟩⟩⟫ ≠ 0 := by
  intro h0
  rw [real_inner_self_eq_norm_sq, sq_eq_zero_iff, norm_eq_zero, sub_eq_zero] at h0
  -- Compare projections or `dot3` of adjacent edges!
  have hrc := S.repCount_ge2 b; have hbs := S.baseSides_ge3 b
  by_cases hk0 : k = 0
  · subst hk0
    unfold vel at h0; dsimp only at h0
    simp only [↓reduceDIte, Nat.add_eq_zero_iff, one_ne_zero, and_false, show 0 + 1 ≤ S.repCount b by omega] at h0
    -- `uBase s = lift3 (s+1) aux w_0`: take inner product with `uBase (s+1)`:
    have hdot := congrArg (fun x => ⟪S.uBase (S.baseStart b + 1), x⟫) h0
    have hlhs : ⟪S.uBase (S.baseStart b + 1), S.uBase (S.baseStart b)⟫ = Real.cos (2 * S.β) := by
      rw [S.uBase_inner]; congr 1; push_cast; ring
    have hrhs : ⟪S.uBase (S.baseStart b + 1),
        S.lift3 (S.baseStart b + 1) (S.blockAux b) (S.repLocalDir b θ t ⟨0, by omega⟩)⟫ =
        S.repLocalDir b θ t ⟨0, by omega⟩ 0 := by
      unfold lift3; simp only [inner_add_right, real_inner_smul_right, (S.uBase_ortho _).1, (S.uBase_ortho _).2.2]
      have haux0 : ⟪S.uBase (S.baseStart b + 1), S.blockAux b⟫ = 0 := by
        unfold blockAux; split
        · exact S.planeVec_extra_inner _ _ _ _
        · exact S.planeVec_extra_inner _ _ _ _
        · simp
        · simp
      rw [haux0]; ring
    rw [hlhs, hrhs] at hdot
    have hw0 : Real.cos (2 * S.β) < S.repLocalDir b θ t ⟨0, by omega⟩ 0 := by
      have hcos_lt : Real.cos (2 * S.β) < Real.cos (2 * θ) :=
        Real.strictAntiOn_cos ⟨by linarith, by linarith [S.β_le, Real.pi_pos]⟩
          ⟨by linarith [S.β_pos], by linarith [S.β_le, Real.pi_pos]⟩ (by linarith)
      have hcos_t : Real.cos (2 * θ) < Real.cos θ :=
        Real.strictAntiOn_cos ⟨hθ0.le, by linarith [Real.two_le_pi]⟩
          ⟨by linarith, by linarith [Real.two_le_pi]⟩ (by linarith)
      cases hk' : S.blockKind b with
      | up i hi => rw [S.repLocalDir_up hk']; simp only [exDir, Matrix.cons_val_zero]; linarith
      | down i hi => rw [S.repLocalDir_down hk']; simp only [dsDir, Matrix.cons_val_zero]; exact hcos_lt
      | sameAB =>
        rw [S.repLocalDir_sameAB hk']; simp only [planarDir, Matrix.cons_val_zero]
        have heq : planarAng (S.repCount b) θ 0 = -θ := by
          unfold planarAng; have hr : ((S.repCount b - 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : S.repCount b - 1 ≠ 0)
          simp only [Nat.cast_zero, mul_zero, zero_sub]; field_simp
        rw [heq, Real.cos_neg]; linarith
      | sameBA =>
        rw [S.repLocalDir_sameBA hk']; simp only [planarDir, Matrix.cons_val_zero]
        have heq : planarAng (S.repCount b) θ 0 = -θ := by
          unfold planarAng; have hr : ((S.repCount b - 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : S.repCount b - 1 ≠ 0)
          simp only [Nat.cast_zero, mul_zero, zero_sub]; field_simp
        rw [heq, Real.cos_neg]; linarith
    linarith
  · by_cases hkr : k < S.repCount b
    · unfold vel at h0; dsimp only at h0
      simp only [hk0, show k + 1 ≠ 0 by omega, show k ≤ S.repCount b by omega, show k + 1 ≤ S.repCount b by omega, ↓reduceDIte, Nat.add_sub_cancel] at h0
      have hd0 : ⟪S.lift3 (S.baseStart b + 1) (S.blockAux b) (S.repLocalDir b θ t ⟨k - 1, by omega⟩) -
          S.lift3 (S.baseStart b + 1) (S.blockAux b) (S.repLocalDir b θ t ⟨k, by omega⟩),
          S.lift3 (S.baseStart b + 1) (S.blockAux b) (S.repLocalDir b θ t ⟨k - 1, by omega⟩)⟫ = 0 := by
        rw [h0, sub_self, inner_zero_left]
      have hsub_lift (w₁ w₂ : R3) (aux : S.E) :
          S.lift3 (S.baseStart b + 1) aux w₁ - S.lift3 (S.baseStart b + 1) aux w₂ =
          S.lift3 (S.baseStart b + 1) aux (fun c => w₁ c - w₂ c) := by
        unfold lift3; simp only [sub_smul]; abel
      rw [hsub_lift] at hd0
      cases hk' : S.blockKind b with
      | up i hi =>
        have hrc4 : S.repCount b = 4 := by unfold repCount; rw [hk']
        simp only [blockAux, hk', S.repLocalDir_up hk'] at hd0
        have hao := S.extraAxis_ortho i hi
        rw [S.lift3_inner (by rw [real_inner_comm]; exact S.planeVec_extra_inner _ _ i hi)
          (by rw [real_inner_comm]; exact S.planeVec_extra_inner _ _ i hi) hao.1] at hd0
        have hpos := (ds_chain_dot_sign hθ0 hθ ht ⟨k + 1, by omega⟩
          ⟨k, by omega⟩ (by dsimp only; omega)).1 (by dsimp only; omega)
        have hsame : (fun c => dsDir θ t ⟨k, by omega⟩ c - dsDir θ t ⟨k + 1, by omega⟩ c) =
            (fun c => exDir θ t ⟨k - 1, by omega⟩ c - exDir θ t ⟨k, by omega⟩ c) := by
          have hk1 : k = 1 ∨ k = 2 ∨ k = 3 := by omega
          rcases hk1 with rfl | rfl | rfl <;> rfl
        have hsame2 : dsDir θ t ⟨k, by omega⟩ = exDir θ t ⟨k - 1, by omega⟩ := by
          have hk1 : k = 1 ∨ k = 2 ∨ k = 3 := by omega
          rcases hk1 with rfl | rfl | rfl <;> rfl
        simp only [Nat.add_sub_cancel] at hpos; rw [hsame, hsame2] at hpos; linarith
      | down i hi =>
        have hrc5 : S.repCount b = 5 := by unfold repCount; rw [hk']
        simp only [blockAux, hk', S.repLocalDir_down hk'] at hd0
        have hao := S.extraAxis_ortho i hi
        rw [S.lift3_inner (by rw [real_inner_comm]; exact S.planeVec_extra_inner _ _ i hi)
          (by rw [real_inner_comm]; exact S.planeVec_extra_inner _ _ i hi) hao.1] at hd0
        have hpos := (ds_chain_dot_sign hθ0 hθ ht ⟨k, by omega⟩
          ⟨k - 1, by omega⟩ (by dsimp only; omega)).1 (by dsimp only; omega)
        linarith
      | sameAB =>
        simp only [blockAux, hk', S.repLocalDir_sameAB hk'] at hd0
        rw [S.lift3_inner_planar] at hd0
        have hpos := (planar_chain_dot_sign hrc hθ0 (by linarith) (k := k) (j := k - 1) (by omega) hkr (by omega)).1 (by omega)
        unfold dot3 planarDir at hpos; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hpos
        unfold planarDir at hd0; simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hd0
        linarith
      | sameBA =>
        simp only [blockAux, hk', S.repLocalDir_sameBA hk'] at hd0
        rw [S.lift3_inner_planar] at hd0
        have hpos := (planar_chain_dot_sign hrc hθ0 (by linarith) (k := k) (j := k - 1) (by omega) hkr (by omega)).1 (by omega)
        unfold dot3 planarDir at hpos; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hpos
        unfold planarDir at hd0; simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hd0
        linarith
    · by_cases hkeq : k = S.repCount b
      · unfold vel at h0; dsimp only at h0
        simp only [hk0, show k + 1 ≠ 0 by omega, show k ≤ S.repCount b by omega, show ¬ (k + 1 ≤ S.repCount b) by omega, ↓reduceDIte] at h0
        have hidx : S.baseStart b + 1 + (k + 1 - S.repCount b) = S.baseStart b + 2 := by omega
        rw [hidx] at h0
        have hdot := congrArg (fun x => ⟪S.uBase (S.baseStart b + 1), x⟫) h0
        have hrhs : ⟪S.uBase (S.baseStart b + 1), S.uBase (S.baseStart b + 2)⟫ = Real.cos (2 * S.β) := by
          rw [S.uBase_inner, ← Real.cos_neg]; congr 1; push_cast; ring
        have hlhs : ⟪S.uBase (S.baseStart b + 1),
            S.lift3 (S.baseStart b + 1) (S.blockAux b) (S.repLocalDir b θ t ⟨k - 1, by omega⟩)⟫ =
            S.repLocalDir b θ t ⟨k - 1, by omega⟩ 0 := by
          unfold lift3; simp only [inner_add_right, real_inner_smul_right, (S.uBase_ortho _).1, (S.uBase_ortho _).2.2]
          have haux0 : ⟪S.uBase (S.baseStart b + 1), S.blockAux b⟫ = 0 := by
            unfold blockAux; split
            · exact S.planeVec_extra_inner _ _ _ _
            · exact S.planeVec_extra_inner _ _ _ _
            · simp
            · simp
          rw [haux0]; ring
        rw [hlhs, hrhs] at hdot
        have hcos_lt : Real.cos (2 * S.β) < Real.cos θ :=
          Real.strictAntiOn_cos ⟨hθ0.le, by linarith [Real.two_le_pi]⟩
            ⟨by linarith [S.β_pos], by linarith [S.β_le, Real.pi_pos]⟩ (by linarith)
        have hwlast : S.repLocalDir b θ t ⟨k - 1, by omega⟩ 0 = Real.cos θ := by
          cases hk' : S.blockKind b with
          | up i hi =>
            rw [S.repLocalDir_up hk']
            have hrc' : S.repCount b = 4 := by unfold repCount; rw [hk']
            have : k - 1 = 3 := by omega
            simp [this, exDir]
          | down i hi =>
            rw [S.repLocalDir_down hk']
            have hrc' : S.repCount b = 5 := by unfold repCount; rw [hk']
            have : k - 1 = 4 := by omega
            simp [this, dsDir, exDir]
          | sameAB =>
            rw [S.repLocalDir_sameAB hk']; simp only [planarDir, Matrix.cons_val_zero]
            have heq : planarAng (S.repCount b) θ (k - 1) = θ := by
              unfold planarAng; rw [hkeq]
              have hr : ((S.repCount b - 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : S.repCount b - 1 ≠ 0)
              field_simp; ring
            rw [heq]
          | sameBA =>
            rw [S.repLocalDir_sameBA hk']; simp only [planarDir, Matrix.cons_val_zero]
            have heq : planarAng (S.repCount b) θ (k - 1) = θ := by
              unfold planarAng; rw [hkeq]
              have hr : ((S.repCount b - 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : S.repCount b - 1 ≠ 0)
              field_simp; ring
            rw [heq]
        linarith
      · unfold vel at h0; dsimp only at h0
        simp only [hk0, show k + 1 ≠ 0 by omega, show ¬ (k ≤ S.repCount b) by omega, show ¬ (k + 1 ≤ S.repCount b) by omega, ↓reduceDIte] at h0
        have hdot := congrArg (fun x => ⟪S.uBase (S.baseStart b + 1 + (k - S.repCount b)), x⟫) h0
        rw [(S.uBase_ortho _).1, S.uBase_inner] at hdot
        have hidx : S.baseStart b + 1 + (k + 1 - S.repCount b) = (S.baseStart b + 1 + (k - S.repCount b)) + 1 := by omega
        rw [hidx] at hdot
        have hang : 2 * (((S.baseStart b + 1 + (k - S.repCount b) : ℕ) : ℝ) -
            ((S.baseStart b + 1 + (k - S.repCount b) + 1 : ℕ) : ℝ)) * S.β = -(2 * S.β) := by push_cast; ring
        rw [hang, Real.cos_neg] at hdot
        have hlt : Real.cos (2 * S.β) < 1 :=
          (Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨by linarith [S.β_pos], by linarith [S.β_le, Real.pi_pos]⟩
            (by linarith [S.β_pos])).trans_eq Real.cos_zero
        linarith

lemma frame_ortho {θ t : ℝ} (hθ0 : 0 < θ) (hθ : θ ≤ 1 / 16) (hθβ : 2 * θ < S.β) (ht : |t| ≤ 1 / 2)
    (a : S.Edge) :
    (∀ l, ⟪S.vel θ t a, S.frame θ t a l⟫ = 0) ∧
    (∀ l₁ l₂, ⟪S.frame θ t a l₁, S.frame θ t a l₂⟫ = if l₁ = l₂ then 1 else 0) := by
  rcases a with ⟨b, ⟨k, hk⟩⟩
  induction k with
  | zero =>
    have hvel : S.vel θ t ⟨b, ⟨0, hk⟩⟩ = S.uBase (S.baseStart b) := by simp [vel]
    have hfr (l : Fin S.m) : S.frame θ t ⟨b, ⟨0, hk⟩⟩ l = S.initFrame b l := rfl
    simp_rw [hvel, hfr]
    exact S.initFrame_ortho b
  | succ k ih =>
    obtain ⟨ihv, ihf⟩ := ih (by omega)
    let a0 : S.Edge := ⟨b, ⟨k, by omega⟩⟩
    let a1 : S.Edge := ⟨b, ⟨k + 1, hk⟩⟩
    have hn : ⟪S.vel θ t a0 - S.vel θ t a1, S.vel θ t a0 - S.vel θ t a1⟫ ≠ 0 :=
      S.wallNormal_ne_zero_internal hθ0 hθ hθβ ht b hk
    have hu0 : ⟪S.vel θ t a0, S.vel θ t a0⟫ = 1 := by
      rw [real_inner_self_eq_norm_sq, S.vel_unit hθ0 hθ ht a0, one_pow]
    have hu1 : ⟪S.vel θ t a1, S.vel θ t a1⟫ = 1 := by
      rw [real_inner_self_eq_norm_sq, S.vel_unit hθ0 hθ ht a1, one_pow]
    have hrefl_v : S.reflE (S.vel θ t a0 - S.vel θ t a1) (S.vel θ t a0) = S.vel θ t a1 :=
      S.reflE_self_vel hu0 hu1 hn
    constructor
    · intro l
      change ⟪S.vel θ t a1, S.reflE (S.vel θ t a0 - S.vel θ t a1) (S.frame θ t a0 l)⟫ = 0
      rw [show ⟪S.vel θ t a1, S.reflE (S.vel θ t a0 - S.vel θ t a1) (S.frame θ t a0 l)⟫ =
        ⟪S.reflE (S.vel θ t a0 - S.vel θ t a1) (S.vel θ t a0),
         S.reflE (S.vel θ t a0 - S.vel θ t a1) (S.frame θ t a0 l)⟫ by rw [hrefl_v]]
      rw [S.reflE_inner hn, ihv l]
    · intro l₁ l₂
      change ⟪S.reflE (S.vel θ t a0 - S.vel θ t a1) (S.frame θ t a0 l₁),
        S.reflE (S.vel θ t a0 - S.vel θ t a1) (S.frame θ t a0 l₂)⟫ = _
      rw [S.reflE_inner hn, ihf l₁ l₂]

end Spec
end MinkowskiBilliard.V4.LinearTail
