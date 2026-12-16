module

public import MinkowskiBilliardLean.V3.ConvexWalls

/-! Stage maps, block frames, change patches, label invariance on non-switch vertices,
    and exact switch jump + action-shift identities for Theorem 1 (`d = m + 1 ≥ 2`). -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff
namespace MinkowskiBilliard.V3

open Real Circular Caps Assembly

section MarkFramesAndChange

variable {m : ℕ} [NeZero m]

/-! ### 1. `N_lap`-Independent Mark Frames and Change Patches -/

/-- Orthonormal frame on internal lap edge `l` of mark `(i, b, a)`, independent of `N_lap` and lap index `r`. -/
def markFrame (pg : PerturbedGrid (gridOf m)) (i : Fin m) (b : Bool) (a : Fin 7)
    (l : Fin (gridOf m).K) : Fin m → E m :=
  let p := (gridOf m).siteIdx (markSite i b a)
  baseFrame p (pg.lapDir (markSite i b a) l)
    (if l.val % 2 = 0 then planarSign p else -planarSign p)

theorem activeSlot_markSite (i : Fin m) (b : Bool) (a : Fin 7) :
    activeSlot ((gridOf m).siteIdx (markSite i b a)) = i := by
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
  unfold activeSlot; rw [hdiv, hmod]; unfold activeSlotAux
  by_cases hi : 0 < i.val
  · rw [dite_eq_left ⟨i.isLt, hi, hlo, hhi⟩]
  · rw [dite_eq_right (by omega)]; exact Fin.ext (by dsimp only; omega)

theorem markFrame_ortho (pg : PerturbedGrid (gridOf m)) (i : Fin m) (b : Bool) (a : Fin 7)
    (l : Fin (gridOf m).K) :
    OrthoFrame (pg.lapDir (markSite i b a) l) (markFrame pg i b a l) := by
  unfold markFrame
  have hsq : (if l.val % 2 = 0 then planarSign ((gridOf m).siteIdx (markSite i b a))
      else -planarSign ((gridOf m).siteIdx (markSite i b a))) ^ 2 = 1 := by
    split_ifs <;> simp [planarSign_sq]
  exact baseFrame_ortho _ (IsPlanar.of_left2 _) (left2_norm_sq _) hsq

theorem markFrame_i_planar (pg : PerturbedGrid (gridOf m)) (i : Fin m) (b : Bool) (a : Fin 7)
    (l : Fin (gridOf m).K) :
    IsPlanar (markFrame pg i b a l i) := by
  unfold markFrame baseFrame
  dsimp only
  rw [activeSlot_markSite, ite_eq_left rfl, show -(rot90 (pg.lapDir (m := m) (markSite i b a) l)) =
    (-1 : ℝ) • rot90 (pg.lapDir (markSite i b a) l) by module]
  exact ((rot90_planar _).smul _).smul _

theorem markFrame_transport (pg : PerturbedGrid (gridOf m)) (i : Fin m) (b : Bool) (a : Fin 7)
    (l : Fin (gridOf m).K) (hl : l.val + 1 < (gridOf m).K) :
    markFrame pg i b a ⟨l.val + 1, hl⟩ =
      fun k => refl (pg.lapDir (markSite i b a) l)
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
    have hlin (c : ℝ) (x : E m) : refl v1 v2 (c • x) = c • refl v1 v2 x := by
      unfold refl; rw [inner_smul_right]; module
    have hneg (x : E m) : refl v1 v2 (-x) = -refl v1 v2 x := by
      unfold refl; rw [inner_neg_right]; module
    rw [hlin, hneg, refl_rot90 hv1p hv2p hv1u hv2u hne]; module
  · rw [ite_eq_right hki, ite_eq_right hki]
    split_ifs
    · have hneg (x : E m) : refl v1 v2 (-x) = -refl v1 v2 x := by
        unfold refl; rw [inner_neg_right]; module
      rw [hneg, refl_fix_orth_planar hv1p hv2p (hpe0 _) (hpe1 _)]
    · rw [refl_fix_orth_planar hv1p hv2p (hpe0 k) (hpe1 k)]

theorem frameOf_eq_markFrame {pg : PerturbedGrid (gridOf m)} {r : ℝ} (pi : PolyInput pg r)
    (v : Vert m pi.N_lap) (i : Fin m) (b : Bool) (a : Fin 7)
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

/-- The move assigned to each of the 6 change-mark indices `c : Fin 6`:
    forward `0, 1, 2` -> `.grow, .bend, .shrink`; reverse `3, 4, 5` -> `.shrink, .bend, .grow`. -/
def changeMove (c : Fin 6) : Move :=
  match c.val with
  | 0 => .grow
  | 1 => .bend
  | 2 => .shrink
  | 3 => .shrink
  | 4 => .bend
  | _ => .grow

/-- The `12 * m` change-cap patches parameterized by `Control` (`p → U m → E m`), independent of `N_lap` and `M_0`. -/
def changePatch (pg : PerturbedGrid (gridOf m)) (β : ℝ) (hβ0 : 0 < β) (hβ1 : β < π / 2)
    (i : Fin m) (b : Bool) (c : Fin 6) : Control → U m → E m :=
  have hK := (gridOf m).K_ge
  let a := changeMark c
  let s := markSite i b a
  let v0 := pg.lapDir (m := m) s ⟨0, by omega⟩
  let v1 := pg.lapDir (m := m) s ⟨1, by omega⟩
  let v2 := pg.lapDir (m := m) s ⟨2, by omega⟩
  let W0 := markFrame pg i b a ⟨0, by omega⟩
  let W1 := markFrame pg i b a ⟨1, by omega⟩
  let W2 := markFrame pg i b a ⟨2, by omega⟩
  let Ψ := swChangeSlot (m := m) β hβ0 hβ1 i b (changeMove c)
  if c.val < 3 then sphModFwd v0 v1 v2 W1 W2 Ψ
  else sphModRev v0 v1 v2 W0 W1 Ψ

theorem changePatch_deform (pg : PerturbedGrid (gridOf m)) {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < π / 2)
    (i : Fin m) (b : Bool) (c : Fin 6) :
    Deform (pg.lapDir (markSite i b (changeMark c)) ⟨1, by have := (gridOf m).K_ge; omega⟩)
      (changePatch pg β hβ0 hβ1 i b c) := by
  have hK := (gridOf m).K_ge
  unfold changePatch
  dsimp only
  have hF1 := markFrame_ortho pg i b (changeMark c) ⟨1, by omega⟩
  have hsm := swChange_near (m := m) hβ0 hβ1 i b (changeMove c)
  have hz : swChangeSlot (m := m) β hβ0 hβ1 i b (changeMove c) 0 0 = 0 := adjust_zero _ _
  have hid := swChange_identity (m := m) hβ0 hβ1 i b (changeMove c)
  split_ifs
  · exact sphModFwd_deform hF1 hsm hz hid
  · exact sphModRev_deform hF1 hsm hz hid

theorem changePatch_normal_planar (pg : PerturbedGrid (gridOf m)) {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < π / 2)
    (i : Fin m) (b : Bool) (c : Fin 6) {p : Control}
    (hmult : ContDiffAt ℝ ∞ (swMult (m := m) β hβ0 hβ1 i b (changeMove c) p) 0)
    (himm : Immersed (changePatch pg β hβ0 hβ1 i b c p)
      (normal (pg.lapDir (markSite i b (changeMark c)) ⟨1, by have := (gridOf m).K_ge; omega⟩)
        (changePatch pg β hβ0 hβ1 i b c p))) :
    IsPlanar (normal (pg.lapDir (markSite i b (changeMark c)) ⟨1, by have := (gridOf m).K_ge; omega⟩)
      (changePatch pg β hβ0 hβ1 i b c p) 0) := by
  have hK := (gridOf m).K_ge
  have hF1 := markFrame_ortho pg i b (changeMark c) ⟨1, by omega⟩
  have hv1 := IsPlanar.of_left2 (m := m) (pg.lapDirAng (markSite i b (changeMark c)) ⟨1, by omega⟩)
  have hW1i := markFrame_i_planar pg i b (changeMark c) ⟨1, by omega⟩
  unfold changePatch at himm ⊢
  split_ifs at himm ⊢
  · exact sphModFwd_normal_planar hF1 hv1 hW1i hmult himm
  · exact sphModRev_normal_planar hF1 hv1 hW1i hmult himm

/-! ### 2. Explicit Stage Maps `stageOf` and Exact Cycle Transport -/

def swIter (β : ℝ) (hβ0 : 0 < β) (hβ1 : β < π / 2) (i : Fin m) (b : Bool)
    (w : Move) (p : Control) (k : ℕ) : U m → U m :=
  (swChangeSlot β hβ0 hβ1 i b w p)^[k]

def stageMid (β : ℝ) (hβ0 : 0 < β) (hβ1 : β < π / 2) (i : Fin m) (b : Bool)
    (h : ℕ) (p : Control) : U m → U m :=
  swIter β hβ0 hβ1 i b .shrink p h ∘ swChangeSlot β hβ0 hβ1 i b .bend p ∘
    swIter β hβ0 hβ1 i b .grow p h

def stageAfterMark (β : ℝ) (hβ0 : 0 < β) (hβ1 : β < π / 2) (i : Fin m) (b : Bool)
    (h : ℕ) (p : Control) (a : ℕ) : U m → U m :=
  if a = 0 then swIter β hβ0 hβ1 i b .grow p h
  else if a = 1 then swChangeSlot β hβ0 hβ1 i b .bend p ∘ swIter β hβ0 hβ1 i b .grow p h
  else if a = 2 then stageMid β hβ0 hβ1 i b h p
  else if a = 3 then stageMid β hβ0 hβ1 i b h p
  else if a = 4 then swChangeSlot β hβ0 hβ1 i b .bend p ∘ swIter β hβ0 hβ1 i b .grow p h
  else if a = 5 then swIter β hβ0 hβ1 i b .grow p h
  else id

/-- Fixed lap counts for the `12 * m` change marks (`h, 1, h, _, h, 1, h`), leaving `a = 3` free (`N_mid`). -/
def markLapCount (h : ℕ) (N_mid : Fin m × Bool → ℕ) : Fin m × Bool × Fin 7 → ℕ
  | (i, b, a) =>
    if a.val = 1 ∨ a.val = 5 then 1
    else if a.val = 3 then N_mid (i, b)
    else h

/-- Explicit regular tuple-stage map on every vertex `v : Vert m (markLapCount h N_mid)`. -/
def stageOf (β : ℝ) (hβ0 : 0 < β) (hβ1 : β < π / 2) (h : ℕ) (p : Control)
    (N_mid : Fin m × Bool → ℕ) (v : Vert m (markLapCount h N_mid)) : U m → U m :=
  let N_lap := markLapCount h N_mid
  match mainRole v.1 with
  | .mark i b a =>
    if v.2.val = N_lap (i, b, a) * (gridOf m).K then
      stageAfterMark β hβ0 hβ1 i b h p a.val
    else
      let r := v.2.val / (gridOf m).K
      let l := v.2.val % (gridOf m).K
      if a.val = 0 then swIter β hβ0 hβ1 i b .grow p (if l < 2 then r else r + 1)
      else if a.val = 1 then
        if l < 2 then swIter β hβ0 hβ1 i b .grow p h
        else swChangeSlot β hβ0 hβ1 i b .bend p ∘ swIter β hβ0 hβ1 i b .grow p h
      else if a.val = 2 then
        swIter β hβ0 hβ1 i b .shrink p (if l < 2 then r else r + 1) ∘
          swChangeSlot β hβ0 hβ1 i b .bend p ∘ swIter β hβ0 hβ1 i b .grow p h
      else if a.val = 3 then stageMid β hβ0 hβ1 i b h p
      else if a.val = 4 then
        swIter β hβ0 hβ1 i b .shrink p (if l = 0 then h - r else h - 1 - r) ∘
          swChangeSlot β hβ0 hβ1 i b .bend p ∘ swIter β hβ0 hβ1 i b .grow p h
      else if a.val = 5 then
        if l = 0 then swChangeSlot β hβ0 hβ1 i b .bend p ∘ swIter β hβ0 hβ1 i b .grow p h
        else swIter β hβ0 hβ1 i b .grow p h
      else swIter β hβ0 hβ1 i b .grow p (if l = 0 then h - r else h - 1 - r)
  | _ =>
    let j := v.1.val / (17 * (gridOf m).M)
    let rem := (v.1.val % (17 * (gridOf m).M)) / (gridOf m).M
    if hj : j < m then
      if 2 ≤ rem ∧ rem ≤ 7 then stageAfterMark β hβ0 hβ1 ⟨j, hj⟩ false h p (rem - 2)
      else if 10 ≤ rem ∧ rem ≤ 15 then stageAfterMark β hβ0 hβ1 ⟨j, hj⟩ true h p (rem - 10)
      else id
    else id

omit [NeZero m] in
private theorem regular_iterate {f : U m → U m} (hf : Regular f) : ∀ k : ℕ, Regular (f^[k])
  | 0 => reg_id
  | k + 1 => by
    have heq : f^[k + 1] = f ∘ f^[k] := by funext u; exact Function.iterate_succ_apply' f k u
    rw [heq]
    exact hf.comp (regular_iterate hf k)

omit [NeZero m] in
theorem stageOf_regular {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < π / 2) {h : ℕ} {p : Control}
    {N_mid : Fin m × Bool → ℕ}
    (hreg : ∀ i b w, Regular (swChangeSlot (m := m) β hβ0 hβ1 i b w p))
    (v : Vert m (markLapCount h N_mid)) :
    Regular (stageOf β hβ0 hβ1 h p N_mid v) := by
  have hiter (i b w k) : Regular (swIter (m := m) β hβ0 hβ1 i b w p k) :=
    regular_iterate (hreg i b w) k
  have hmid (i b) : Regular (stageMid (m := m) β hβ0 hβ1 i b h p) :=
    (hiter i b .shrink h).comp ((hreg i b .bend).comp (hiter i b .grow h))
  have hafter (i b a) : Regular (stageAfterMark (m := m) β hβ0 hβ1 i b h p a) := by
    unfold stageAfterMark; split_ifs
    · exact hiter i b .grow h
    · exact (hreg i b .bend).comp (hiter i b .grow h)
    · exact hmid i b
    · exact hmid i b
    · exact (hreg i b .bend).comp (hiter i b .grow h)
    · exact hiter i b .grow h
    · exact reg_id
  unfold stageOf
  cases mainRole v.1 with
  | mark i b a =>
    dsimp only
    repeat (split_ifs <;>
      first
        | exact hafter _ _ _
        | exact hmid _ _
        | exact hiter _ _ _ _
        | exact (hreg _ _ _).comp (hiter _ _ _ _)
        | exact (hiter _ _ _ _).comp ((hreg _ _ _).comp (hiter _ _ _ _)))
  | _ =>
    dsimp only
    split_ifs
    · exact hafter _ _ _
    · exact hafter _ _ _
    · exact reg_id
    · exact reg_id

omit [NeZero m] in
/-- Non-mark stage depends only on `p.val / M` (the site-block index). -/
private theorem stageOf_nonmark {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < π / 2) (h : ℕ) (p : Control)
    (N_mid : Fin m × Bool → ℕ) (v : Vert m (markLapCount h N_mid))
    (hnm : ∀ i b a, mainRole v.1 ≠ .mark i b a) :
    stageOf β hβ0 hβ1 h p N_mid v =
      let j := v.1.val / (17 * (gridOf m).M)
      let rem := (v.1.val % (17 * (gridOf m).M)) / (gridOf m).M
      if hj : j < m then
        if 2 ≤ rem ∧ rem ≤ 7 then stageAfterMark β hβ0 hβ1 ⟨j, hj⟩ false h p (rem - 2)
        else if 10 ≤ rem ∧ rem ≤ 15 then stageAfterMark β hβ0 hβ1 ⟨j, hj⟩ true h p (rem - 10)
        else id
      else id := by
  unfold stageOf
  cases hr : mainRole v.1 with
  | mark i b a => exact absurd hr (hnm i b a)
  | _ => rfl

omit [NeZero m] in
/-- Exact characterization of `stageOf` on `a = 3` and its incoming connecting chord `v_in`. -/
theorem stageOf_a3 {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < π / 2) (h : ℕ) (p : Control)
    (N_mid : Fin m × Bool → ℕ) (i : Fin m) (b : Bool) :
    (∀ v : Vert m (markLapCount h N_mid), mainRole v.1 = .mark i b ⟨3, by omega⟩ →
      stageOf β hβ0 hβ1 h p N_mid v = stageMid β hβ0 hβ1 i b h p) ∧
    (stageOf β hβ0 hβ1 h p N_mid
      ⟨(gridOf m).mainPrev ((gridOf m).siteIdx (markSite i b ⟨3, by omega⟩)),
        ⟨0, slotCount_pos _ _⟩⟩ = stageMid β hβ0 hβ1 i b h p) := by
  have hM := (gridOf m).M_ge
  have hMp := (gridOf m).M_pos
  constructor
  · intro v hr
    unfold stageOf; rw [hr]; dsimp only
    by_cases hlast : v.2.val = markLapCount h N_mid (i, b, ⟨3, by omega⟩) * (gridOf m).K
    · rw [ite_eq_left hlast]; simp [stageAfterMark]
    · rw [ite_eq_right hlast]; simp only [OfNat.ofNat_ne_zero, Nat.reduceEqDiff, ↓reduceIte]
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
    change stageOf β hβ0 hβ1 h p N_mid ⟨q, ⟨0, slotCount_pos _ _⟩⟩ = _
    rw [stageOf_nonmark hβ0 hβ1 h p N_mid ⟨q, ⟨0, slotCount_pos _ _⟩⟩ hnm]
    dsimp only
    have hdiv : q.val / (17 * (gridOf m).M) = i.val := by
      rw [hd_eq, Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hlt17, zero_add]
    have hrem : (q.val % (17 * (gridOf m).M)) / (gridOf m).M = d := by
      rw [hd_eq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt17, add_comm,
          Nat.add_mul_div_right _ _ hMp, Nat.div_eq_of_lt (by omega), zero_add]
    rw [hdiv, hrem, dite_eq_left i.isLt]
    cases b
    · simp only [d, Bool.false_eq_true, ↓reduceIte]
      rw [ite_eq_left (by omega : 2 ≤ 4 ∧ 4 ≤ 7)]; simp [stageAfterMark]
    · simp only [d, ↓reduceIte]
      rw [ite_eq_right (by omega : ¬ (2 ≤ 12 ∧ 12 ≤ 7)), ite_eq_left (by omega : 10 ≤ 12 ∧ 12 ≤ 15)]
      simp [stageAfterMark]

omit [NeZero m] in
/-- At every switch vertex `v_sw` and its predecessor, `stageOf` is `id`. -/
theorem stageOf_switch {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < π / 2) (h : ℕ) (p : Control)
    (N_mid : Fin m × Bool → ℕ) (i : Fin m) (b : Bool) :
    let v_sw : Vert m (markLapCount h N_mid) := ⟨(gridOf m).siteIdx (swSite i b), ⟨0, slotCount_pos _ _⟩⟩
    stageOf β hβ0 hβ1 h p N_mid v_sw = id ∧
    stageOf β hβ0 hβ1 h p N_mid ((stepPerm (markLapCount h N_mid)).symm v_sw) = id := by
  intro v_sw
  have hM := (gridOf m).M_ge
  have hMp := (gridOf m).M_pos
  have hsw_val : v_sw.1.val = (17 * i.val + (if b then 9 else 1)) * (gridOf m).M := rfl
  have hsw_pos : 0 < v_sw.1.val := by
    rw [hsw_val]; cases b <;> (simp only [↓reduceIte, Bool.false_eq_true]; exact Nat.mul_pos (by omega) hMp)
  have hprev_eq : ((stepPerm (markLapCount h N_mid)).symm v_sw).1 = (gridOf m).mainPrev v_sw.1 := by
    change (stepPrevFun _ v_sw).1 = _; unfold stepPrevFun; simp [v_sw]
  have hprev_val : ((stepPerm (markLapCount h N_mid)).symm v_sw).1.val = v_sw.1.val - 1 := by
    rw [hprev_eq]; exact (gridOf m).mainPrev_val_pos hsw_pos
  have hprev_modM : ((stepPerm (markLapCount h N_mid)).symm v_sw).1.val % (gridOf m).M = (gridOf m).M - 1 := by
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
  have hnm2 : ∀ i' b' a', mainRole ((stepPerm (markLapCount h N_mid)).symm v_sw).1 ≠ .mark i' b' a' := by
    intro i' b' a' hm
    have hpl := mainRole_plain_of_mod_ne _ (by rw [hprev_modM]; omega) (by rw [hprev_modM]; omega)
    rw [hpl] at hm; cases hm
  constructor
  · rw [stageOf_nonmark hβ0 hβ1 h p N_mid v_sw hnm1]; dsimp only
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
    cases b
    · simp only [d, Bool.false_eq_true, ↓reduceIte]; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    · simp only [d, ↓reduceIte]; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  · rw [stageOf_nonmark hβ0 hβ1 h p N_mid _ hnm2]; dsimp only
    let d : ℕ := if b then 8 else 0
    have hsplit : ((stepPerm (markLapCount h N_mid)).symm v_sw).1.val =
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
    have hdiv : ((stepPerm (markLapCount h N_mid)).symm v_sw).1.val / (17 * (gridOf m).M) = i.val := by
      rw [hsplit, Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hdlt, zero_add]
    have hrem : (((stepPerm (markLapCount h N_mid)).symm v_sw).1.val % (17 * (gridOf m).M)) / (gridOf m).M = d := by
      rw [hsplit, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hdlt, add_comm,
          Nat.add_mul_div_right _ _ hMp, Nat.div_eq_of_lt (by omega), zero_add]
    rw [hdiv, hrem, dite_eq_left i.isLt]
    cases b
    · simp only [d, Bool.false_eq_true, ↓reduceIte]; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    · simp only [d, ↓reduceIte]; rw [ite_eq_right (by omega), ite_eq_right (by omega)]

omit [NeZero m] in
/-- Exact step theorem for `stageOf` across EVERY transition `v → stepPerm v` of the entire cycle! -/
theorem stageOf_step {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < π / 2) {h : ℕ} (hh : 1 ≤ h) (p : Control)
    {N_mid : Fin m × Bool → ℕ} (hN_mid : ∀ ib, 1 ≤ N_mid ib)
    (v : Vert m (markLapCount h N_mid)) :
    let N_lap := markLapCount h N_mid
    let w := stepPerm N_lap v
    let st := stageOf β hβ0 hβ1 h p N_mid
    (∀ (i : Fin m) (b : Bool) (c : Fin 6),
      mainRole v.1 = .mark i b (changeMark c) →
      v.2.val < N_lap (i, b, changeMark c) * (gridOf m).K →
      c.val < 3 → v.2.val % (gridOf m).K = 1 →
      st w = swChangeSlot β hβ0 hβ1 i b (changeMove c) p ∘ st v) ∧
    (∀ (i : Fin m) (b : Bool) (c : Fin 6),
      mainRole v.1 = .mark i b (changeMark c) →
      v.2.val < N_lap (i, b, changeMark c) * (gridOf m).K →
      3 ≤ c.val → v.2.val % (gridOf m).K = 0 →
      st v = swChangeSlot β hβ0 hβ1 i b (changeMove c) p ∘ st w) ∧
    ((∀ (i : Fin m) (b : Bool) (c : Fin 6),
      mainRole v.1 = .mark i b (changeMark c) →
      v.2.val < N_lap (i, b, changeMark c) * (gridOf m).K →
      (c.val < 3 → v.2.val % (gridOf m).K ≠ 1) ∧
      (3 ≤ c.val → v.2.val % (gridOf m).K ≠ 0)) →
      st w = st v) := by
  intro N_lap w st
  have hK := (gridOf m).K_ge
  have hKpos : 0 < (gridOf m).K := by omega
  have hM := (gridOf m).M_ge
  have hMp := (gridOf m).M_pos
  have hiter_succ (i b mv k) :
      swIter (m := m) β hβ0 hβ1 i b mv p (k + 1) =
        swChangeSlot β hβ0 hβ1 i b mv p ∘ swIter β hβ0 hβ1 i b mv p k := by
    funext u; exact Function.iterate_succ_apply' _ k u
  have hN_pos (t : Fin m × Bool × Fin 7) : 1 ≤ N_lap t := by
    rcases t with ⟨i, b, a⟩
    fin_cases a
    · exact hh
    · exact le_rfl
    · exact hh
    · exact hN_mid (i, b)
    · exact hh
    · exact le_rfl
    · exact hh
  -- Helper: compute `st` at the first vertex of a non-mark `p'`, or when entering a mark at slot `0`
  have hmod_div_step (n : ℕ) (hwrap : n % (gridOf m).K + 1 < (gridOf m).K) :
      (n + 1) / (gridOf m).K = n / (gridOf m).K ∧ (n + 1) % (gridOf m).K = n % (gridOf m).K + 1 := by
    have hd := Nat.div_add_mod n (gridOf m).K
    have heq : n + 1 = (n % (gridOf m).K + 1) + (n / (gridOf m).K) * (gridOf m).K := by rw [mul_comm]; omega
    constructor
    · rw [heq, Nat.add_mul_div_right _ _ hKpos, Nat.div_eq_of_lt hwrap, zero_add]
    · rw [heq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hwrap]
  have hmod_div_wrap (n : ℕ) (hwrap : n % (gridOf m).K + 1 = (gridOf m).K) :
      (n + 1) / (gridOf m).K = n / (gridOf m).K + 1 ∧ (n + 1) % (gridOf m).K = 0 := by
    have hd := Nat.div_add_mod n (gridOf m).K
    have heq : n + 1 = (n / (gridOf m).K + 1) * (gridOf m).K := by rw [add_mul, one_mul, mul_comm]; omega
    exact ⟨by rw [heq, Nat.mul_div_cancel _ hKpos], by rw [heq, Nat.mul_mod_left]⟩
  refine ⟨?_, ?_, ?_⟩
  · -- Case 1: Forward mark `a ∈ {0, 1, 2}`, `l = 1`
    intro i b c hr hlt hc3 hmod1
    have hsc : slotCount N_lap v.1 = N_lap (i, b, changeMark c) * (gridOf m).K + 1 := by unfold slotCount; rw [hr]
    have hstay : v.2.val + 1 < slotCount N_lap v.1 := by omega
    have hw_eq : w = ⟨v.1, ⟨v.2.val + 1, hstay⟩⟩ := by
      change stepFun N_lap v = _; unfold stepFun; rw [dite_eq_left hstay]
    have ⟨hdiv, hmod⟩ := hmod_div_step v.2.val (by omega)
    have hlt' : v.2.val + 1 < N_lap (i, b, changeMark c) * (gridOf m).K := by
      by_contra hge
      have heq : v.2.val + 1 = N_lap (i, b, changeMark c) * (gridOf m).K := by omega
      have h0 : (v.2.val + 1) % (gridOf m).K = 0 := by rw [heq, Nat.mul_mod_left]
      omega
    have hcm : (changeMark c).val = c.val := by unfold changeMark; rw [dite_eq_left hc3]
    dsimp only [st]; rw [hw_eq]; unfold stageOf; dsimp only; rw [hr]; dsimp only
    rw [ite_eq_right hlt.ne, ite_eq_right hlt'.ne, hdiv, hmod, hmod1]
    have hc_cases : c.val = 0 ∨ c.val = 1 ∨ c.val = 2 := by omega
    rcases hc_cases with h0 | h1 | h2
    · rw [hcm, h0]; unfold changeMove; rw [h0]; simp only [↓reduceIte,
        show (1 : ℕ) < 2 by omega, show ¬ (1 + 1 < 2) by omega]
      exact hiter_succ i b .grow _
    · rw [hcm, h1]; unfold changeMove; rw [h1]; simp only [show (1 : ℕ) ≠ 0 by omega,
        show (1 : ℕ) < 2 by omega, show ¬ (1 + 1 < 2) by omega, ↓reduceIte]
    · rw [hcm, h2]; unfold changeMove; rw [h2]; simp only [show (2 : ℕ) ≠ 0 by omega,
        show (2 : ℕ) ≠ 1 by omega, show (1 : ℕ) < 2 by omega, show ¬ (1 + 1 < 2) by omega, ↓reduceIte]
      rw [hiter_succ i b .shrink _]; rfl
  · -- Case 2: Reverse mark `a ∈ {4, 5, 6}`, `l = 0`
    intro i b c hr hlt hc3 hmod0
    have hsc : slotCount N_lap v.1 = N_lap (i, b, changeMark c) * (gridOf m).K + 1 := by unfold slotCount; rw [hr]
    have hstay : v.2.val + 1 < slotCount N_lap v.1 := by omega
    have hw_eq : w = ⟨v.1, ⟨v.2.val + 1, hstay⟩⟩ := by
      change stepFun N_lap v = _; unfold stepFun; rw [dite_eq_left hstay]
    have ⟨hdiv, hmod⟩ := hmod_div_step v.2.val (by omega)
    have hlt' : v.2.val + 1 < N_lap (i, b, changeMark c) * (gridOf m).K := by
      by_contra hge
      have heq : v.2.val + 1 = N_lap (i, b, changeMark c) * (gridOf m).K := by omega
      have h0 : (v.2.val + 1) % (gridOf m).K = 0 := by rw [heq, Nat.mul_mod_left]
      omega
    have hcm : (changeMark c).val = c.val + 1 := by unfold changeMark; rw [dite_eq_right (by omega)]
    have hr_lt : v.2.val / (gridOf m).K < N_lap (i, b, changeMark c) :=
      Nat.div_lt_of_lt_mul (by rwa [mul_comm])
    dsimp only [st]; rw [hw_eq]; unfold stageOf; dsimp only; rw [hr]; dsimp only
    rw [ite_eq_right hlt.ne, ite_eq_right hlt'.ne, hdiv, hmod, hmod0]
    have hc_cases : c.val = 3 ∨ c.val = 4 ∨ c.val = 5 := by have := c.isLt; omega
    rcases hc_cases with h3 | h4 | h5
    · have hN_eq : N_lap (i, b, changeMark c) = h := by dsimp only [N_lap, markLapCount]; rw [hcm, h3]; norm_num
      have hr_lth : v.2.val / (gridOf m).K < h := by rwa [hN_eq] at hr_lt
      rw [hcm, h3]; unfold changeMove; rw [h3]; norm_num
      have hsub : h - v.2.val / (gridOf m).K = (h - 1 - v.2.val / (gridOf m).K) + 1 := by omega
      rw [hsub, hiter_succ i b .shrink _]; rfl
    · rw [hcm, h4]; unfold changeMove; rw [h4]; norm_num
    · have hN_eq : N_lap (i, b, changeMark c) = h := by dsimp only [N_lap, markLapCount]; rw [hcm, h5]; norm_num
      have hr_lth : v.2.val / (gridOf m).K < h := by rwa [hN_eq] at hr_lt
      rw [hcm, h5]; unfold changeMove; rw [h5]; norm_num
      have hsub : h - v.2.val / (gridOf m).K = (h - 1 - v.2.val / (gridOf m).K) + 1 := by omega
      rw [hsub, hiter_succ i b .grow _]
  · -- Case 3: Every other transition preserves `st`!
    intro hother
    by_cases hstay : v.2.val + 1 < slotCount N_lap v.1
    · have hw_eq : w = ⟨v.1, ⟨v.2.val + 1, hstay⟩⟩ := by
        change stepFun N_lap v = _; unfold stepFun; rw [dite_eq_left hstay]
      cases hr : mainRole v.1 with
      | mark i b a =>
        have hsc : slotCount N_lap v.1 = N_lap (i, b, a) * (gridOf m).K + 1 := by unfold slotCount; rw [hr]
        have hvlt : v.2.val < N_lap (i, b, a) * (gridOf m).K := by omega
        have hr_lt : v.2.val / (gridOf m).K < N_lap (i, b, a) := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
        have hltK := Nat.mod_lt v.2.val hKpos
        -- Check whether v.2.val + 1 = N_lap * K (last lap edge -> C_out) or < N_lap * K
        by_cases hlast : v.2.val + 1 = N_lap (i, b, a) * (gridOf m).K
        · have hdiv_last : v.2.val / (gridOf m).K = N_lap (i, b, a) - 1 := by
            have heq : v.2.val = ((gridOf m).K - 1) + (N_lap (i, b, a) - 1) * (gridOf m).K := by
              have hN1 := hN_pos (i, b, a)
              have : (N_lap (i, b, a) - 1 + 1) * (gridOf m).K = N_lap (i, b, a) * (gridOf m).K := by
                rw [Nat.sub_add_cancel hN1]
              rw [add_mul, one_mul] at this; omega
            rw [heq, Nat.add_mul_div_right _ _ hKpos, Nat.div_eq_of_lt (by omega), zero_add]
          have hmod_last : v.2.val % (gridOf m).K = (gridOf m).K - 1 := by
            have heq : v.2.val = ((gridOf m).K - 1) + (N_lap (i, b, a) - 1) * (gridOf m).K := by
              have hN1 := hN_pos (i, b, a)
              have : (N_lap (i, b, a) - 1 + 1) * (gridOf m).K = N_lap (i, b, a) * (gridOf m).K := by
                rw [Nat.sub_add_cancel hN1]
              rw [add_mul, one_mul] at this; omega
            rw [heq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
          dsimp only [st]; rw [hw_eq]; unfold stageOf; dsimp only; rw [hr]; dsimp only
          rw [ite_eq_left hlast, ite_eq_right hvlt.ne, hdiv_last, hmod_last]
          fin_cases a <;> simp only [N_lap, markLapCount, stageAfterMark,
            Nat.reduceEqDiff, or_self, ↓reduceIte]
          · rw [ite_eq_right (by omega), Nat.sub_add_cancel hh]
          · rw [ite_eq_right (by omega)]
          · rw [ite_eq_right (by omega), Nat.sub_add_cancel hh]; rfl
          · rw [ite_eq_right (by omega), show h - 1 - (h - 1) = 0 by omega]; rfl
          · rw [ite_eq_right (by omega)]
          · rw [ite_eq_right (by omega), show h - 1 - (h - 1) = 0 by omega]; rfl
        · have hvlt' : v.2.val + 1 < N_lap (i, b, a) * (gridOf m).K := by omega
          dsimp only [st]; rw [hw_eq]; unfold stageOf; dsimp only; rw [hr]; dsimp only
          rw [ite_eq_right hvlt.ne, ite_eq_right hvlt'.ne]
          by_cases hwrap : v.2.val % (gridOf m).K + 1 < (gridOf m).K
          · obtain ⟨hdiv, hmod⟩ := hmod_div_step v.2.val hwrap
            rw [hdiv, hmod]
            fin_cases a <;> simp only [Nat.reduceEqDiff, ↓reduceIte]
            · have hne1 : v.2.val % (gridOf m).K ≠ 1 := (hother i b (0 : Fin 6) hr hvlt).1 (by decide)
              by_cases h0 : v.2.val % (gridOf m).K = 0
              · rw [h0, ite_eq_left (by omega), ite_eq_left (by omega)]
              · rw [ite_eq_right (show ¬ (v.2.val % (gridOf m).K + 1 < 2) by omega),
                    ite_eq_right (show ¬ (v.2.val % (gridOf m).K < 2) by omega)]
            · have hne1 : v.2.val % (gridOf m).K ≠ 1 := (hother i b (1 : Fin 6) hr hvlt).1 (by decide)
              by_cases h0 : v.2.val % (gridOf m).K = 0
              · rw [h0, ite_eq_left (by omega), ite_eq_left (by omega)]
              · rw [ite_eq_right (show ¬ (v.2.val % (gridOf m).K + 1 < 2) by omega),
                    ite_eq_right (show ¬ (v.2.val % (gridOf m).K < 2) by omega)]
            · have hne1 : v.2.val % (gridOf m).K ≠ 1 := (hother i b (2 : Fin 6) hr hvlt).1 (by decide)
              by_cases h0 : v.2.val % (gridOf m).K = 0
              · rw [h0, ite_eq_left (by omega), ite_eq_left (by omega)]
              · rw [ite_eq_right (show ¬ (v.2.val % (gridOf m).K + 1 < 2) by omega),
                    ite_eq_right (show ¬ (v.2.val % (gridOf m).K < 2) by omega)]
            · have hne0 : v.2.val % (gridOf m).K ≠ 0 := (hother i b (3 : Fin 6) hr hvlt).2 (by decide)
              rw [ite_eq_right hne0]
            · have hne0 : v.2.val % (gridOf m).K ≠ 0 := (hother i b (4 : Fin 6) hr hvlt).2 (by decide)
              rw [ite_eq_right hne0]
            · have hne0 : v.2.val % (gridOf m).K ≠ 0 := (hother i b (5 : Fin 6) hr hvlt).2 (by decide)
              rw [ite_eq_right hne0]
          · obtain ⟨hdiv, hmod⟩ := hmod_div_wrap v.2.val (by omega)
            rw [hdiv, hmod]
            fin_cases a <;> simp only [Nat.reduceEqDiff, ↓reduceIte]
            · rw [ite_eq_left (by omega), ite_eq_right (show ¬ (v.2.val % (gridOf m).K < 2) by omega)]
            · have hN1 : N_lap (i, b, ⟨1, by omega⟩) = 1 := by simp [N_lap, markLapCount]
              have : v.2.val + 1 = (gridOf m).K := by
                have := Nat.div_add_mod v.2.val (gridOf m).K
                rw [hN1] at hr_lt; have hz := Nat.lt_one_iff.mp hr_lt
                rw [hz, mul_zero, zero_add] at this; omega
              rw [hN1, one_mul] at hvlt'; omega
            · rw [ite_eq_left (by omega), ite_eq_right (show ¬ (v.2.val % (gridOf m).K < 2) by omega)]
            · rw [ite_eq_right (show v.2.val % (gridOf m).K ≠ 0 by omega)]
              congr 2; omega
            · have hN5 : N_lap (i, b, ⟨5, by omega⟩) = 1 := by simp [N_lap, markLapCount]
              have : v.2.val + 1 = (gridOf m).K := by
                have := Nat.div_add_mod v.2.val (gridOf m).K
                rw [hN5] at hr_lt; have hz := Nat.lt_one_iff.mp hr_lt
                rw [hz, mul_zero, zero_add] at this; omega
              rw [hN5, one_mul] at hvlt'; omega
            · rw [ite_eq_right (show v.2.val % (gridOf m).K ≠ 0 by omega)]
              congr 1; omega
      | pflip _ => dsimp only [st]; rw [hw_eq]; unfold stageOf; dsimp only; rw [hr]
      | qbend _ _ _ => dsimp only [st]; rw [hw_eq]; unfold stageOf; dsimp only; rw [hr]
      | sw _ _ =>
        have hsc : slotCount N_lap v.1 = 1 := by unfold slotCount; rw [hr]
        omega
      | plain =>
        have hsc : slotCount N_lap v.1 = 1 := by unfold slotCount; rw [hr]
        omega
    · -- Exiting v.1 to `⟨mainNext v.1, 0⟩`!
      have hw_eq : w = ⟨(gridOf m).mainNext v.1, ⟨0, slotCount_pos N_lap _⟩⟩ := by
        change stepFun N_lap v = _; unfold stepFun; rw [dite_eq_right hstay]
      -- Compute `st` on `v` (at its LAST slot!) and on `w` (at slot 0 of `mainNext v.1`)
      have hdiv_step (p' : Fin (gridOf m).P) :
          let j := p'.val / (17 * (gridOf m).M)
          let rem := (p'.val % (17 * (gridOf m).M)) / (gridOf m).M
          let q := (gridOf m).mainNext p'
          (∀ i b a, mainRole p' ≠ .mark i b a) →
          (∀ i b a, mainRole q ≠ .mark i b a) →
          (if hj : j < m then
            if 2 ≤ rem ∧ rem ≤ 7 then stageAfterMark β hβ0 hβ1 ⟨j, hj⟩ false h p (rem - 2)
            else if 10 ≤ rem ∧ rem ≤ 15 then stageAfterMark β hβ0 hβ1 ⟨j, hj⟩ true h p (rem - 10)
            else id
          else id) =
          (let j' := q.val / (17 * (gridOf m).M)
           let rem' := (q.val % (17 * (gridOf m).M)) / (gridOf m).M
           if hj' : j' < m then
            if 2 ≤ rem' ∧ rem' ≤ 7 then stageAfterMark β hβ0 hβ1 ⟨j', hj'⟩ false h p (rem' - 2)
            else if 10 ≤ rem' ∧ rem' ≤ 15 then stageAfterMark β hβ0 hβ1 ⟨j', hj'⟩ true h p (rem' - 10)
            else id
          else id) := by
        intro j rem q hnp hnq
        by_cases hlast : p'.val + 1 < (gridOf m).P
        · have hqval : q.val = p'.val + 1 := (gridOf m).mainNext_val_lt hlast
          have hdivM := Nat.div_add_mod p'.val (gridOf m).M
          by_cases hcross : p'.val % (gridOf m).M + 1 < (gridOf m).M
          · -- Same `p'.val / M`, so same `j` and same `rem`!
            have h17_same : q.val / (17 * (gridOf m).M) = j ∧
                (q.val % (17 * (gridOf m).M)) / (gridOf m).M = rem := by
              have hdiv17 := Nat.div_add_mod p'.val (17 * (gridOf m).M)
              have hrem_lt : p'.val % (17 * (gridOf m).M) < 17 * (gridOf m).M := Nat.mod_lt _ (by positivity)
              have hsubmod : (p'.val % (17 * (gridOf m).M)) % (gridOf m).M = p'.val % (gridOf m).M := by
                have heq : p'.val = p'.val % (17 * (gridOf m).M) + (17 * j) * (gridOf m).M := by
                  dsimp only [j]; linarith
                conv_rhs => rw [heq]
                rw [Nat.add_mul_mod_self_right]
              have hrem1_lt : p'.val % (17 * (gridOf m).M) + 1 < 17 * (gridOf m).M := by
                have hdm := Nat.div_add_mod (p'.val % (17 * (gridOf m).M)) (gridOf m).M
                have hq_le : (p'.val % (17 * (gridOf m).M)) / (gridOf m).M ≤ 16 := by
                  have hlt' : (p'.val % (17 * (gridOf m).M)) / (gridOf m).M < 17 :=
                    Nat.div_lt_of_lt_mul (by linarith)
                  omega
                have h16 : ((p'.val % (17 * (gridOf m).M)) / (gridOf m).M) * (gridOf m).M ≤ 16 * (gridOf m).M :=
                  Nat.mul_le_mul_right _ hq_le
                rw [hsubmod, mul_comm] at hdm; omega
              have hq17 : q.val = (p'.val % (17 * (gridOf m).M) + 1) + j * (17 * (gridOf m).M) := by
                rw [mul_comm] at hdiv17; dsimp only [j] at hdiv17 ⊢; omega
              have hdj : q.val / (17 * (gridOf m).M) = j := by
                rw [hq17, Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hrem1_lt, zero_add]
              have hmj : q.val % (17 * (gridOf m).M) = p'.val % (17 * (gridOf m).M) + 1 := by
                rw [hq17, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hrem1_lt]
              have hdrem : (p'.val % (17 * (gridOf m).M) + 1) / (gridOf m).M = rem := by
                have hdm := Nat.div_add_mod (p'.val % (17 * (gridOf m).M)) (gridOf m).M
                rw [hsubmod] at hdm
                have heq : p'.val % (17 * (gridOf m).M) + 1 =
                    (p'.val % (gridOf m).M + 1) + rem * (gridOf m).M := by dsimp only [rem]; linarith
                rw [heq, Nat.add_mul_div_right _ _ hMp, Nat.div_eq_of_lt hcross, zero_add]
              exact ⟨hdj, by rw [hmj, hdrem]⟩
            dsimp only; rw [h17_same.1, h17_same.2]
          · -- Crossing a multiple of `M`, so `q.val % M = 0`!
            have hdiv17 := Nat.div_add_mod p'.val (17 * (gridOf m).M)
            have hsubmod : (p'.val % (17 * (gridOf m).M)) % (gridOf m).M = p'.val % (gridOf m).M := by
              have heq : p'.val = p'.val % (17 * (gridOf m).M) + (17 * j) * (gridOf m).M := by
                dsimp only [j]; linarith
              conv_rhs => rw [heq]; rw [Nat.add_mul_mod_self_right]
            have hdm' := Nat.div_add_mod (p'.val % (17 * (gridOf m).M)) (gridOf m).M
            rw [hsubmod] at hdm'
            have hrem_lt17 : rem < 17 := by
              have := Nat.mod_lt p'.val (by positivity : 0 < 17 * (gridOf m).M)
              dsimp only [rem]; exact Nat.div_lt_of_lt_mul (by linarith)
            have hp_eq : p'.val = (rem * (gridOf m).M + ((gridOf m).M - 1)) + j * (17 * (gridOf m).M) := by
              have : p'.val % (gridOf m).M = (gridOf m).M - 1 := by have := Nat.mod_lt p'.val hMp; omega
              rw [mul_comm] at hdiv17 hdm'; dsimp only [j, rem] at hdiv17 hdm' ⊢; omega
            have hnot_mark (j0 : Fin m) (b0 : Bool) (a0 : Fin 7) :
                q.val ≠ (17 * j0.val + (if b0 then 10 else 2) + a0.val) * (gridOf m).M := by
              intro hqeq
              apply hnq j0 b0 a0
              rw [mainRole_eq_mark_iff]; exact Fin.ext hqeq
            by_cases hrem16 : rem < 16
            · have hq_eq : q.val = (rem + 1) * (gridOf m).M + j * (17 * (gridOf m).M) := by
                rw [hqval, hp_eq, add_mul, one_mul]; omega
              have hdj : q.val / (17 * (gridOf m).M) = j := by
                rw [hq_eq, Nat.add_mul_div_right _ _ (by positivity),
                    Nat.div_eq_of_lt (Nat.mul_lt_mul_of_pos_right (by omega : rem + 1 < 17) hMp), zero_add]
              have hrem' : (q.val % (17 * (gridOf m).M)) / (gridOf m).M = rem + 1 := by
                rw [hq_eq, Nat.add_mul_mod_self_right,
                    Nat.mod_eq_of_lt (Nat.mul_lt_mul_of_pos_right (by omega : rem + 1 < 17) hMp),
                    Nat.mul_div_cancel _ hMp]
              dsimp only; rw [hdj, hrem']
              by_cases hj : j < m
              · rw [dite_eq_left hj, dite_eq_left hj]
                have hnot1 : ¬ (2 ≤ rem + 1 ∧ rem + 1 ≤ 8) := by
                  intro h28
                  apply hnot_mark ⟨j, hj⟩ false ⟨rem + 1 - 2, by omega⟩
                  rw [hq_eq]; simp only [Bool.false_eq_true, ↓reduceIte]
                  have : 2 + (rem + 1 - 2) = rem + 1 := by omega
                  have hlin : (rem + 1) * (gridOf m).M + j * (17 * (gridOf m).M) = (17 * j + (rem + 1)) * (gridOf m).M := by ring
                  rw [hlin]; congr 1; omega
                have hnot2 : ¬ (10 ≤ rem + 1 ∧ rem + 1 ≤ 16) := by
                  intro h1016
                  apply hnot_mark ⟨j, hj⟩ true ⟨rem + 1 - 10, by omega⟩
                  rw [hq_eq]; simp only [↓reduceIte]
                  have : 10 + (rem + 1 - 10) = rem + 1 := by omega
                  have hlin : (rem + 1) * (gridOf m).M + j * (17 * (gridOf m).M) = (17 * j + (rem + 1)) * (gridOf m).M := by ring
                  rw [hlin]; congr 1; omega
                rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
              · rw [dite_eq_right hj, dite_eq_right hj]
            · -- `rem = 16`, so `q` wraps to `(j + 1, 0)`! Both sides are `id`!
              have hrem_eq : rem = 16 := by omega
              have hq_eq : q.val = (j + 1) * (17 * (gridOf m).M) := by
                rw [hqval, hp_eq, hrem_eq]; ring_nf; omega
              have hdj : q.val / (17 * (gridOf m).M) = j + 1 := by
                rw [hq_eq, Nat.mul_div_cancel _ (by positivity)]
              have hrem' : (q.val % (17 * (gridOf m).M)) / (gridOf m).M = 0 := by
                rw [hq_eq, Nat.mul_mod_left, Nat.zero_div]
              dsimp only; rw [hdj, hrem', hrem_eq]
              split_ifs <;> first | rfl | omega
        · -- `p'.val = P - 1`, `q.val = 0`: both sides are `id`!
          have hP := (gridOf m).P_ge
          have hBM := (gridOf m).P_sub_two_ge_BM
          have hp_last : p'.val = (gridOf m).P - 1 := by have := p'.isLt; omega
          have hq0 : q.val = 0 := (gridOf m).mainNext_val_last (by omega)
          have hj_ge : m ≤ j := by
            by_contra hlt; push Not at hlt
            have hdiv := Nat.div_add_mod p'.val (17 * (gridOf m).M)
            have hmod := Nat.mod_lt p'.val (by positivity : 0 < 17 * (gridOf m).M)
            have h1 : (j + 1) * (17 * (gridOf m).M) ≤ m * (17 * (gridOf m).M) := Nat.mul_le_mul_right _ hlt
            have h2 : (17 * m) * (gridOf m).M ≤ (gridOf m).B * (gridOf m).M :=
              Nat.mul_le_mul_right _ (by change 17 * m ≤ 17 * m + 2; omega)
            have h3 : (j + 1) * (17 * (gridOf m).M) = 17 * (gridOf m).M * j + 17 * (gridOf m).M := by ring
            have h4 : m * (17 * (gridOf m).M) = (17 * m) * (gridOf m).M := by ring
            dsimp only [j] at h1 h3; omega
          dsimp only; rw [hq0, Nat.zero_div, Nat.zero_mod, Nat.zero_div, dite_eq_right (by omega)]
          split_ifs <;> first | rfl | omega
      -- Now split on `mainRole v.1` and `mainRole ((gridOf m).mainNext v.1)`!
      cases hr : mainRole v.1 with
      | mark i b a =>
        have hsc : slotCount N_lap v.1 = N_lap (i, b, a) * (gridOf m).K + 1 := by unfold slotCount; rw [hr]
        have hvN : v.2.val = N_lap (i, b, a) * (gridOf m).K := by
          have hvlt : v.2.val < slotCount N_lap v.1 := v.2.isLt; omega
        have hp : v.1 = (gridOf m).siteIdx (markSite i b a) := (mainRole_eq_mark_iff v.1 i b a).mp hr
        have hpval : v.1.val = (17 * i.val + (if b then 10 else 2) + a.val) * (gridOf m).M := by rw [hp]; rfl
        have hBM := (gridOf m).P_sub_two_ge_BM
        have hltP : v.1.val + 1 < (gridOf m).P := by
          have : (markSite i b a).val * (gridOf m).M < (gridOf m).B * (gridOf m).M :=
            Nat.mul_lt_mul_of_pos_right (markSite i b a).isLt hMp
          rw [hp]; change (markSite i b a).val * (gridOf m).M + 1 < (gridOf m).P; omega
        have hqval : ((gridOf m).mainNext v.1).val = v.1.val + 1 := (gridOf m).mainNext_val_lt hltP
        have hqmodM : ((gridOf m).mainNext v.1).val % (gridOf m).M = 1 := by
          rw [hqval, hpval, Nat.mul_comm, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt (by omega)]
        have hq_nm : ∀ i' b' a', mainRole ((gridOf m).mainNext v.1) ≠ .mark i' b' a' := by
          intro i' b' a' hmk
          have hpl := mainRole_plain_of_mod_ne _ (by rw [hqmodM]; omega) (by rw [hqmodM]; omega)
          rw [hpl] at hmk; cases hmk
        let d : ℕ := (if b then 10 else 2) + a.val
        have hd_b : d ≤ 16 := by cases b <;> (simp only [d, ↓reduceIte, Bool.false_eq_true]; omega)
        have hqsplit : ((gridOf m).mainNext v.1).val = (d * (gridOf m).M + 1) + i.val * (17 * (gridOf m).M) := by
          rw [hqval, hpval]; dsimp only [d]; ring
        have hlt17 : d * (gridOf m).M + 1 < 17 * (gridOf m).M := by
          have : d * (gridOf m).M ≤ 16 * (gridOf m).M := Nat.mul_le_mul_right _ hd_b; omega
        have hdiv : ((gridOf m).mainNext v.1).val / (17 * (gridOf m).M) = i.val := by
          rw [hqsplit, Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hlt17, zero_add]
        have hrem : (((gridOf m).mainNext v.1).val % (17 * (gridOf m).M)) / (gridOf m).M = d := by
          rw [hqsplit, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt17, add_comm,
              Nat.add_mul_div_right _ _ hMp, Nat.div_eq_of_lt (by omega), zero_add]
        dsimp only [st]
        rw [hw_eq, stageOf_nonmark hβ0 hβ1 h p N_mid _ hq_nm]
        unfold stageOf; rw [hr]; dsimp only
        rw [ite_eq_left hvN, hdiv, hrem, dite_eq_left i.isLt]
        cases b
        · simp only [d, Bool.false_eq_true, ↓reduceIte]
          by_cases ha6 : a.val = 6
          · rw [ite_eq_right (by omega), ite_eq_right (by omega), ha6]; rfl
          · rw [ite_eq_left (by omega : 2 ≤ 2 + a.val ∧ 2 + a.val ≤ 7)]
            simp only [show 2 + a.val - 2 = a.val by omega]
        · simp only [d, ↓reduceIte]
          by_cases ha6 : a.val = 6
          · rw [ite_eq_right (by omega), ite_eq_right (by omega), ha6]; rfl
          · rw [ite_eq_right (by omega), ite_eq_left (by omega : 10 ≤ 10 + a.val ∧ 10 + a.val ≤ 15)]
            simp only [show 10 + a.val - 10 = a.val by omega]
      | _ =>
        have hv_nm : ∀ i b a, mainRole v.1 ≠ .mark i b a := by intro i b a h; rw [hr] at h; cases h
        cases hrn : mainRole ((gridOf m).mainNext v.1) with
        | mark i b a =>
          -- Entering mark `(i, b, a)` at slot 0 from `mainPrev (siteIdx (markSite i b a))`!
          have hpnext : (gridOf m).mainNext v.1 = (gridOf m).siteIdx (markSite i b a) :=
            (mainRole_eq_mark_iff _ i b a).mp hrn
          have hvp : v.1 = (gridOf m).mainPrev ((gridOf m).siteIdx (markSite i b a)) := by
            rw [← hpnext]
            apply Fin.ext
            have hP := (gridOf m).P_ge
            by_cases hlt : v.1.val + 1 < (gridOf m).P
            · have h1 := (gridOf m).mainNext_val_lt hlt
              rw [(gridOf m).mainPrev_val_pos (by omega), h1]; omega
            · have h1 := (gridOf m).mainNext_val_last (i := v.1) (by have := v.1.isLt; omega)
              rw [(gridOf m).mainPrev_val_zero h1]; have := v.1.isLt; omega
          have hppos : 0 < ((gridOf m).siteIdx (markSite i b a)).val := by
            change 0 < (17 * i.val + (if b then 10 else 2) + a.val) * (gridOf m).M
            cases b <;> (simp only [↓reduceIte, Bool.false_eq_true]; exact Nat.mul_pos (by omega) hMp)
          let d : ℕ := (if b then 9 else 1) + a.val
          have hvsplit : v.1.val = (d * (gridOf m).M + ((gridOf m).M - 1)) + i.val * (17 * (gridOf m).M) := by
            rw [hvp, (gridOf m).mainPrev_val_pos hppos]
            change (17 * i.val + (if b then 10 else 2) + a.val) * (gridOf m).M - 1 = _
            cases b
            · simp only [d, Bool.false_eq_true, ↓reduceIte]
              have h2 : (17 * i.val + 2 + a.val) * (gridOf m).M =
                  ((1 + a.val) * (gridOf m).M + (gridOf m).M) + i.val * (17 * (gridOf m).M) := by ring
              omega
            · simp only [d, ↓reduceIte]
              have h1 : (17 * i.val + 10 + a.val) * (gridOf m).M =
                  ((9 + a.val) * (gridOf m).M + (gridOf m).M) + i.val * (17 * (gridOf m).M) := by ring
              omega
          have hlt17 : d * (gridOf m).M + ((gridOf m).M - 1) < 17 * (gridOf m).M := by
            have hd_le : d ≤ 15 := by cases b <;> (simp only [d, ↓reduceIte, Bool.false_eq_true]; omega)
            have : d * (gridOf m).M ≤ 15 * (gridOf m).M := Nat.mul_le_mul_right _ hd_le
            omega
          have hdiv : v.1.val / (17 * (gridOf m).M) = i.val := by
            rw [hvsplit, Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hlt17, zero_add]
          have hrem : (v.1.val % (17 * (gridOf m).M)) / (gridOf m).M = d := by
            rw [hvsplit, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt17, add_comm,
                Nat.add_mul_div_right _ _ hMp, Nat.div_eq_of_lt (by omega), zero_add]
          have hNpos : 0 < markLapCount h N_mid (i, b, a) * (gridOf m).K := Nat.mul_pos (hN_pos (i, b, a)) hKpos
          dsimp only [st]
          rw [stageOf_nonmark hβ0 hβ1 h p N_mid v hv_nm, hw_eq]
          unfold stageOf; dsimp only; rw [hrn]; dsimp only
          rw [ite_eq_right hNpos.ne, Nat.zero_div, Nat.zero_mod, hdiv, hrem, dite_eq_left i.isLt]
          cases b
          · simp only [d, Bool.false_eq_true, ↓reduceIte]
            fin_cases a <;> simp [stageAfterMark, stageMid, swIter]
          · simp only [d, ↓reduceIte]
            fin_cases a <;> simp [stageAfterMark, stageMid, swIter]
        | _ =>
          have hq_nm : ∀ i b a, mainRole ((gridOf m).mainNext v.1) ≠ .mark i b a := by
            intro i b a h; rw [hrn] at h; cases h
          dsimp only [st]
          rw [stageOf_nonmark hβ0 hβ1 h p N_mid v hv_nm, hw_eq, stageOf_nonmark hβ0 hβ1 h p N_mid _ hq_nm]
          exact (hdiv_step v.1 hv_nm hq_nm).symm

/-! ### 3. Label Partitioning, Block Tuples, and Exact Switch Jump + Action Shift -/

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
  rcases lt_or_gt_of_ne hval with hlt | hgt
  · have : (17 * i₁.val + 9) * (gridOf m).M ≤ (17 * i₂.val + 1) * (gridOf m).M :=
      Nat.mul_le_mul_right _ (by omega)
    omega
  · have : (17 * i₂.val + 9) * (gridOf m).M ≤ (17 * i₁.val + 1) * (gridOf m).M :=
      Nat.mul_le_mul_right _ (by omega)
    omega

omit [NeZero m] in
theorem select_labelOf_in {N_lap : Fin m × Bool × Fin 7 → ℕ} {v : Vert m N_lap} {i : Fin m}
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
theorem select_labelOf_out {N_lap : Fin m × Bool × Fin 7 → ℕ} {v : Vert m N_lap}
    (hout : ∀ i : Fin m, inSwitchInterval i v.1 = false) (x : Circular.Param m) :
    select (labelOf N_lap) v x = uTrue x := by
  ext k
  change x (labelOf N_lap (v, k)) = x (k, true)
  unfold labelOf; simp [hout k]

omit [NeZero m] in
theorem inSwitchInterval_markSite (i : Fin m) (b : Bool) (a : Fin 7) :
    (b = false → inSwitchInterval i ((gridOf m).siteIdx (markSite i b a)) = true) ∧
    (b = true → ∀ k : Fin m, inSwitchInterval k ((gridOf m).siteIdx (markSite i b a)) = false) := by
  have hMp := (gridOf m).M_pos
  have ha := a.isLt
  constructor
  · intro hb; subst hb; unfold inSwitchInterval; simp only [decide_eq_true_eq]
    change (17 * i.val + 1) * (gridOf m).M ≤ (17 * i.val + 2 + a.val) * (gridOf m).M ∧
      (17 * i.val + 2 + a.val) * (gridOf m).M < (17 * i.val + 9) * (gridOf m).M
    exact ⟨Nat.mul_le_mul_right _ (by omega), Nat.mul_lt_mul_of_pos_right (by omega) hMp⟩
  · intro hb k; subst hb; unfold inSwitchInterval; simp only [decide_eq_false_iff_not]
    change ¬ ((17 * k.val + 1) * (gridOf m).M ≤ (17 * i.val + 10 + a.val) * (gridOf m).M ∧
      (17 * i.val + 10 + a.val) * (gridOf m).M < (17 * k.val + 9) * (gridOf m).M)
    rintro ⟨h1, h2⟩
    have h1' : 17 * k.val + 1 ≤ 17 * i.val + 10 + a.val := Nat.le_of_mul_le_mul_right h1 hMp
    have h2' : 17 * i.val + 10 + a.val < 17 * k.val + 9 := Nat.lt_of_mul_lt_mul_right h2
    omega

omit [NeZero m] in
theorem select_labelOf_nonSwitch {N_lap : Fin m × Bool × Fin 7 → ℕ} {v : Vert m N_lap}
    (hnsw : ∀ i b, mainRole v.1 ≠ .sw i b) (x : Circular.Param m) :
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
    have hnotA : v.1.val ≠ (17 * k.val + 1) * (gridOf m).M := by
      intro heq; apply hnsw k false; rw [mainRole_eq_sw_iff]; exact Fin.ext heq
    have hnotB : v.1.val ≠ (17 * k.val + 9) * (gridOf m).M := by
      intro heq; apply hnsw k true; rw [mainRole_eq_sw_iff]; exact Fin.ext heq
    by_cases hv0 : v.1.val = 0
    · have hpr : ((gridOf m).mainPrev v.1).val = (gridOf m).P - 1 := (gridOf m).mainPrev_val_zero hv0
      have hBM := (gridOf m).P_sub_two_ge_BM
      have hge : (17 * k.val + 9) * (gridOf m).M ≤ (gridOf m).P - 1 := by
        have : (17 * k.val + 9) * (gridOf m).M < (gridOf m).B * (gridOf m).M :=
          Nat.mul_lt_mul_of_pos_right (by change 17 * k.val + 9 < 17 * m + 2; omega) hMp
        omega
      have hposA : 0 < (17 * k.val + 1) * (gridOf m).M := Nat.mul_pos (by omega) hMp
      rw [hv0, hpr]; congr 1; apply decide_eq_decide.mpr; constructor <;> rintro ⟨h1, h2⟩ <;> omega
    · have hpr : ((gridOf m).mainPrev v.1).val = v.1.val - 1 := (gridOf m).mainPrev_val_pos (by omega)
      rw [hpr]; congr 1; apply decide_eq_decide.mpr; constructor <;> rintro ⟨h1, h2⟩ <;> omega

omit [NeZero m] in
theorem select_labelOf_switch {N_lap : Fin m × Bool × Fin 7 → ℕ} (i : Fin m) (b : Bool)
    (x : Circular.Param m) :
    let v_sw : Vert m N_lap := ⟨(gridOf m).siteIdx (swSite i b), ⟨0, slotCount_pos N_lap _⟩⟩
    select (labelOf N_lap) ((stepPerm N_lap).symm v_sw) x = (if b then uBlock i false x else uTrue x) ∧
    select (labelOf N_lap) v_sw x = (if b then uTrue x else uBlock i false x) := by
  intro v_sw
  have hMp := (gridOf m).M_pos
  have hsw_val : v_sw.1.val = (17 * i.val + (if b then 9 else 1)) * (gridOf m).M := rfl
  have hsw_pos : 0 < v_sw.1.val := by
    rw [hsw_val]; cases b <;> (simp only [↓reduceIte, Bool.false_eq_true]; exact Nat.mul_pos (by omega) hMp)
  have hprev_val : ((stepPerm N_lap).symm v_sw).1.val = v_sw.1.val - 1 := by
    have h1 : ((stepPerm N_lap).symm v_sw).1 = (gridOf m).mainPrev v_sw.1 := by
      change (stepPrevFun N_lap v_sw).1 = _; unfold stepPrevFun; simp [v_sw]
    rw [h1]; exact (gridOf m).mainPrev_val_pos hsw_pos
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte] at hsw_val ⊢
    constructor
    · apply select_labelOf_out; intro k; unfold inSwitchInterval; simp only [decide_eq_false_iff_not]
      rw [hprev_val, hsw_val]
      rintro ⟨h1, h2⟩
      have h1' : (17 * k.val + 1) * (gridOf m).M < (17 * i.val + 1) * (gridOf m).M := by omega
      have hk_lt : k.val < i.val := by have := Nat.lt_of_mul_lt_mul_right h1'; omega
      have h2' : (17 * k.val + 9) * (gridOf m).M ≤ (17 * i.val + 1) * (gridOf m).M - 1 := by
        have : (17 * k.val + 9 + 1) * (gridOf m).M ≤ (17 * i.val + 1) * (gridOf m).M :=
          Nat.mul_le_mul_right _ (by omega)
        rw [add_mul, one_mul] at this; omega
      omega
    · apply select_labelOf_in; unfold inSwitchInterval; simp only [decide_eq_true_eq]
      rw [hsw_val]; exact ⟨le_rfl, Nat.mul_lt_mul_of_pos_right (by omega) hMp⟩
  · simp only [↓reduceIte] at hsw_val ⊢
    constructor
    · apply select_labelOf_in; unfold inSwitchInterval; simp only [decide_eq_true_eq]
      rw [hprev_val, hsw_val]
      have hle : (17 * i.val + 1) * (gridOf m).M ≤ (17 * i.val + 9) * (gridOf m).M - 1 := by
        have : (17 * i.val + 1 + 1) * (gridOf m).M ≤ (17 * i.val + 9) * (gridOf m).M :=
          Nat.mul_le_mul_right _ (by omega)
        rw [add_mul, one_mul] at this; omega
      exact ⟨hle, by omega⟩
    · apply select_labelOf_out; intro k; unfold inSwitchInterval; simp only [decide_eq_false_iff_not]
      rw [hsw_val]
      rintro ⟨h1, h2⟩
      have h1' : 17 * k.val + 1 ≤ 17 * i.val + 9 := Nat.le_of_mul_le_mul_right h1 hMp
      have h2' : 17 * i.val + 9 < 17 * k.val + 9 := Nat.lt_of_mul_lt_mul_right h2
      omega

/-- Switch wall angle `U_sw i b x` (`= β + z_i + t_i` for `b = false`, `= β + z_i - t_i` for `b = true`). -/
def swAngleOf (β : ℝ) (i : Fin m) (b : Bool) (x : Circular.Param m) : ℝ :=
  if b then β + angle i (uTrue x) - angle i (uBlock i false x)
  else β + angle i (uTrue x) + angle i (uBlock i false x)

omit [NeZero m] in
@[simp] theorem swAngleOf_zero (β : ℝ) (i : Fin m) (b : Bool) : swAngleOf (m := m) β i b 0 = β := by
  unfold swAngleOf
  have ht : uTrue (m := m) 0 = 0 := by ext k; rfl
  have hf : uBlock (m := m) i false 0 = 0 := uBlock_zero i false
  rw [ht, hf, angle_zero]; cases b <;> simp

omit [NeZero m] in
theorem swAngleOf_smooth (β : ℝ) (i : Fin m) (b : Bool) :
    ∀ᶠ x in 𝓝 (0 : Circular.Param m), ContDiffAt ℝ ∞ (swAngleOf β i b) x := by
  have h1 : Tendsto (uTrue (m := m)) (𝓝 0) (𝓝 0) := uTrue_tendsto
  have h2 : Tendsto (uBlock (m := m) i false) (𝓝 0) (𝓝 0) := uBlock_tendsto i false
  have hs1 : ContDiff ℝ ∞ (uTrue (m := m)) :=
    contDiff_pi.mpr fun k => (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Circular.J m => ℝ) (k, true)).contDiff
  have hs2 : ContDiff ℝ ∞ (uBlock (m := m) i false) := by
    apply contDiff_pi.mpr; intro k
    unfold uBlock uTrue uFalse; simp only [Bool.false_eq_true, ↓reduceIte]
    by_cases hki : k = i
    · subst hki; simp only [Function.update_self]
      exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Circular.J m => ℝ) (k, false)).contDiff
    · simp only [Function.update_of_ne hki]
      exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Circular.J m => ℝ) (k, true)).contDiff
  filter_upwards [h1.eventually (angle_near i), h2.eventually (angle_near i)] with x hx1 hx2
  unfold swAngleOf
  have ha1 : ContDiffAt ℝ ∞ (fun y => angle i (uTrue y)) x := hx1.1.comp x hs1.contDiffAt
  have ha2 : ContDiffAt ℝ ∞ (fun y => angle i (uBlock i false y)) x := hx2.1.comp x hs2.contDiffAt
  cases b
  · exact (contDiffAt_const.add ha1).add ha2
  · exact (contDiffAt_const.add ha1).sub ha2

/-- Exact switch momentum jump (parallel to `swNormal`) AND exact action-shift pairing `swH`! -/
theorem switch_jump_and_shift {pg : PerturbedGrid (gridOf m)} {r : ℝ} (pi : PolyInput pg r)
    (i : Fin m) :
    let β := π / ((gridOf m).P : ℝ)
    let vA : Vert m pi.N_lap := ⟨(gridOf m).siteIdx (swSite i false), ⟨0, slotCount_pos _ _⟩⟩
    let vB : Vert m pi.N_lap := ⟨(gridOf m).siteIdx (swSite i true), ⟨0, slotCount_pos _ _⟩⟩
    let pEdge (v : Vert m pi.N_lap) (x : Circular.Param m) : E m :=
      sphChart (pi.momDir v) (frameOf pi.momDir pi.bc.θ pg v) (select (labelOf pi.N_lap) v x)
    ∀ᶠ x in 𝓝 (0 : Circular.Param m),
      (let φA := pg.mainAng ((gridOf m).siteIdx (swSite i false))
       let eA : E m := left2 φA; let wA : E m := -dir2 φA
       pEdge ((stepPerm pi.N_lap).symm vA) x - pEdge vA x =
         (rho i (uTrue x) * (2 * sin (β + angle i (uTrue x) - angle i (uBlock i false x)))) •
           swNormal β eA wA (-1) (swAngleOf β i false x)) ∧
      (let φB := pg.mainAng ((gridOf m).siteIdx (swSite i true))
       let eB : E m := left2 φB; let wB : E m := -dir2 φB
       pEdge ((stepPerm pi.N_lap).symm vB) x - pEdge vB x =
         (rho i (uTrue x) * (2 * sin (β + angle i (uBlock i false x) + angle i (uTrue x)))) •
           swNormal β eB wB 1 (swAngleOf β i true x)) ∧
      (let φA := pg.mainAng ((gridOf m).siteIdx (swSite i false))
       let φB := pg.mainAng ((gridOf m).siteIdx (swSite i true))
       inner ℝ (pEdge ((stepPerm pi.N_lap).symm vA) x - pEdge vA x)
         (pi.c_sw • swShift β (left2 φA) (-dir2 φA) (-1) (swAngleOf β i false x)) +
       inner ℝ (pEdge ((stepPerm pi.N_lap).symm vB) x - pEdge vB x)
         (pi.c_sw • swShift β (left2 φB) (-dir2 φB) 1 (swAngleOf β i true x)) =
       pi.c_sw * rho i (uTrue x) * swH β (angle i (uBlock i false x)) (β + angle i (uTrue x))) := by
  intro β vA vB pEdge
  have h1 : Tendsto (uTrue (m := m)) (𝓝 0) (𝓝 0) := uTrue_tendsto
  have h2 : Tendsto (uBlock (m := m) i false) (𝓝 0) (𝓝 0) := uBlock_tendsto i false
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
  filter_upwards [h1.eventually (angle_near i), h2.eventually (angle_near i)] with x hx1 hx2
  have hrho_eq : rho i (uBlock i false x) = rho i (uTrue x) :=
    rho_same i fun j hj => by unfold uBlock; simp [hj]
  have hpass_eq (k : Fin m) (hk : k ≠ i) : uBlock i false x k = uTrue x k := by
    unfold uBlock; simp [hk]
  set z := angle i (uTrue x)
  set t := angle i (uBlock i false x)
  have hA : pEdge ((stepPerm pi.N_lap).symm vA) x - pEdge vA x =
      (rho i (uTrue x) * (2 * sin (β + z - t))) •
        swNormal β (left2 (pg.mainAng ((gridOf m).siteIdx (swSite i false))))
          (-dir2 (pg.mainAng ((gridOf m).siteIdx (swSite i false)))) (-1) (swAngleOf β i false x) := by
    let φA := pg.mainAng ((gridOf m).siteIdx (swSite i false))
    have hsel := select_labelOf_switch (N_lap := pi.N_lap) i false x
    dsimp only [pEdge, sphChart]
    rw [hsel.1, hsel.2]; simp only [Bool.false_eq_true, ↓reduceIte]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    have hsum_eq : ∑ k ∈ Finset.univ.erase i, uTrue x k • frameOf pi.momDir pi.bc.θ pg ((stepPerm pi.N_lap).symm vA) k =
        ∑ k ∈ Finset.univ.erase i, uBlock i false x k • frameOf pi.momDir pi.bc.θ pg vA k := by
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
      (rho i (uTrue x) * (2 * sin (β + t + z))) •
        swNormal β (left2 (pg.mainAng ((gridOf m).siteIdx (swSite i true))))
          (-dir2 (pg.mainAng ((gridOf m).siteIdx (swSite i true)))) 1 (swAngleOf β i true x) := by
    let φB := pg.mainAng ((gridOf m).siteIdx (swSite i true))
    have hsel := select_labelOf_switch (N_lap := pi.N_lap) i true x
    dsimp only [pEdge, sphChart]
    rw [hsel.1, hsel.2]; simp only [↓reduceIte]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    have hsum_eq : ∑ k ∈ Finset.univ.erase i, uBlock i false x k • frameOf pi.momDir pi.bc.θ pg ((stepPerm pi.N_lap).symm vB) k =
        ∑ k ∈ Finset.univ.erase i, uTrue x k • frameOf pi.momDir pi.bc.θ pg vB k := by
      apply Finset.sum_congr rfl; intro k hk
      have hki := (Finset.mem_erase.mp hk).1
      rw [hpass_eq k hki, (halB.2.2 k hki).1]
    rw [hsum_eq, ← add_assoc, ← add_assoc, add_sub_add_right_eq_sub, hdirB_in, hdirB_out, halB.1, halB.2.1]
    simp only [↓reduceIte, neg_one_smul]
    rw [← hx1.2.2, ← hx1.2.1, ← hx2.2.2, ← hx2.2.1, hrho_eq, mul_smul, mul_smul, mul_smul, mul_smul,
        ← smul_add, ← smul_add, ← smul_sub, hrot_left, hrot_left_neg, hleft_swRay_in,
        hleft_swRay_out_neg, swJump_true, smul_smul]
    rfl
  refine ⟨hA, hB, ?_⟩
  dsimp only
  rw [hA, hB, real_inner_smul_left, inner_smul_right, real_inner_smul_left, inner_smul_right]
  have hsup (φ σ : ℝ) (hσ : σ ^ 2 = 1) (U : ℝ) :
      inner ℝ (swNormal β (left2 (m := m) φ) (-dir2 φ) σ U)
        (swShift β (left2 φ) (-dir2 φ) σ U) = swF β U :=
    swSupport (left2_norm_sq φ) (by rw [inner_neg_left, inner_neg_right, neg_neg, dir2_norm_sq])
      (by rw [inner_neg_right, real_inner_comm, dir2_left2, sub_self, sin_zero, neg_zero]) hσ β U
  rw [hsup _ (-1) (by norm_num), hsup _ 1 (by norm_num)]
  unfold swH swAngleOf
  simp only [Bool.false_eq_true, ↓reduceIte]
  have h1' : β + t + z = β + z + t := by ring
  rw [h1']; ring

end MarkFramesAndChange

end MinkowskiBilliard.V3
