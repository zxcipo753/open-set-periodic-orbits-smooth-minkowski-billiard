module

public import MinkowskiBilliardLean.V4.DualFrame
public import MinkowskiBilliardLean.V3.ConvexBend

/-! Fixed-angle `BendChoice` for the dual-parity `ν = m + 1` layout, reusing all generic
    `PerturbedGrid` and `qBend` lemmas from `V3.ConvexBend`. -/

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
  activeSlot_mainNext planarSign_mainNext baseFrame frameOf MomDirSpec
  frameOf_ortho frameOf_transport frameOf_switch_align
  qbendGap qbendSign Anchor anchorPt anchorLim anchorLim_isPlanar anchorPt_tendsto
  anchorLim_pflip_eq anchorLim_qbend_eq mainOutDir mainInDir mainOutDir_tendsto
  mainInDir_tendsto anchorAtMain anchorAtLap BendChoice exists_bend_choice

open Real Circular Caps

section BendSkeleton

variable {m : ℕ} [NeZero m]

/-- Helper: gap site for a `qbend` role. -/
def qbendGap (i : Fin m) (isOut : Bool) : Fin (gridOf m).B :=
  if isOut then bendGapOut i else bendGapIn i

def qbendSign (isOut : Bool) : ℝ := if isOut then 1 else -1

/-- Anchor point index (independent of `N_lap`!): every main vertex, every lap vertex `(s, l)`,
    every active `PlanarFlip` midpoint, and every active `QuarterBend` internal vertex `1..6`. -/
inductive Anchor (m : ℕ) where
  | main (p : Fin (gridOf m).P)
  | lap (s : Fin (gridOf m).B) (l : Fin (gridOf m).K)
  | pflipMid (s : Fin (gridOf m).B) (hs : mainRole ((gridOf m).gapLeft s) = .pflip s)
  | qbendInt (i : Fin m) (hi : 0 < i.val) (isOut : Bool) (k : Fin 6)
  deriving DecidableEq

/-- Anchor point coordinates at bending angle `θ`. -/
def anchorPt (pg : PerturbedGrid (gridOf m)) (θ : ℝ) : Anchor m → E m
  | .main p => pg.mainPt p
  | .lap s l => pg.lapPt s l
  | .pflipMid s _ =>
    let p := (gridOf m).gapLeft s
    let α := pg.mainDirAng p + π / 2
    let L := 2 * sin (pg.mainStepAng p / 2)
    pFlipMid (pg.mainPt p) α L θ
  | .qbendInt i _ isOut k =>
    let s := qbendGap i isOut
    let p := (gridOf m).gapLeft s
    let α := pg.mainDirAng p + π / 2
    let L := 2 * sin (pg.mainStepAng p / 2)
    qBendPt (pg.mainPt p) α L θ (qbendSign isOut) (perpAxis i) k.succ

/-- Limiting planar point of `anchorPt pg θ a` as `θ → 0+`. -/
def anchorLim (pg : PerturbedGrid (gridOf m)) : Anchor m → E m
  | .main p => pg.mainPt p
  | .lap s l => pg.lapPt s l
  | .pflipMid s _ =>
    let p := (gridOf m).gapLeft s
    let L := 2 * sin (pg.mainStepAng p / 2)
    pg.mainPt p + (L / 2) • pg.mainDir p
  | .qbendInt i _ isOut k =>
    let s := qbendGap i isOut
    let p := (gridOf m).gapLeft s
    let L := 2 * sin (pg.mainStepAng p / 2)
    pg.mainPt p + (qFrac k.succ * L) • pg.mainDir p

theorem anchorLim_isPlanar (pg : PerturbedGrid (gridOf m)) (a : Anchor m) :
    IsPlanar (anchorLim pg a) := by
  cases a with
  | main p => exact IsPlanar.of_dir2 _
  | lap s l => exact IsPlanar.of_dir2 _
  | pflipMid s _ => exact (IsPlanar.of_dir2 _).add ((IsPlanar.of_left2 _).smul _)
  | qbendInt i hi isOut k => exact (IsPlanar.of_dir2 _).add ((IsPlanar.of_left2 _).smul _)

theorem anchorPt_tendsto (pg : PerturbedGrid (gridOf m)) (a : Anchor m) :
    Tendsto (fun θ => anchorPt pg θ a) (𝓝[>] 0) (𝓝 (anchorLim pg a)) := by
  cases a with
  | main p => exact tendsto_const_nhds
  | lap s l => exact tendsto_const_nhds
  | pflipMid s _ =>
    have hdir := (pg.gapNormal_eq_neg_left2 (m := m) s).1
    simpa only [anchorPt, anchorLim, hdir] using
      pFlip_mid_tendsto (m := m) (pg.mainPt ((gridOf m).gapLeft s))
        (pg.mainDirAng ((gridOf m).gapLeft s) + π / 2) (2 * sin (pg.mainStepAng ((gridOf m).gapLeft s) / 2))
  | qbendInt i hi isOut k =>
    have hdir := (pg.gapNormal_eq_neg_left2 (m := m) (qbendGap i isOut)).1
    simpa only [anchorPt, anchorLim, hdir] using
      qBendPt_tendsto (m := m) (pg.mainPt ((gridOf m).gapLeft (qbendGap i isOut)))
        (pg.mainDirAng ((gridOf m).gapLeft (qbendGap i isOut)) + π / 2)
        (2 * sin (pg.mainStepAng ((gridOf m).gapLeft (qbendGap i isOut)) / 2))
        (qbendSign isOut) (perpAxis i) k.succ

theorem anchorLim_pflip_eq (pg : PerturbedGrid (gridOf m)) (s : Fin (gridOf m).B)
    (hs : mainRole ((gridOf m).gapLeft s) = .pflip s) :
    anchorLim pg (.pflipMid s hs) =
      (1 - (1 / 2 : ℝ)) • pg.mainPt ((gridOf m).gapLeft s) + (1 / 2 : ℝ) • pg.mainPt ((gridOf m).gapRight s) := by
  have hlt := (gridOf m).gapJ_add_one_lt_P s
  have hmn : (gridOf m).mainNext ((gridOf m).gapLeft s) = (gridOf m).gapRight s :=
    Fin.ext ((gridOf m).mainNext_val_lt hlt)
  have hc := (pg.mainChord_eq (m := m) ((gridOf m).gapLeft s)).1
  rw [hmn] at hc
  unfold anchorLim; dsimp only
  rw [show (2 * sin (pg.mainStepAng ((gridOf m).gapLeft s) / 2) / 2) • pg.mainDir ((gridOf m).gapLeft s) =
      (1 / 2 : ℝ) • ((2 * sin (pg.mainStepAng ((gridOf m).gapLeft s) / 2)) • pg.mainDir ((gridOf m).gapLeft s)) by
        rw [smul_smul]; congr 1; ring, ← hc]
  module

theorem anchorLim_qbend_eq (pg : PerturbedGrid (gridOf m)) (i : Fin m) (hi : 0 < i.val)
    (isOut : Bool) (k : Fin 6) :
    let s := qbendGap i isOut
    anchorLim pg (.qbendInt i hi isOut k) =
      (1 - qFrac k.succ) • pg.mainPt ((gridOf m).gapLeft s) +
        qFrac k.succ • pg.mainPt ((gridOf m).gapRight s) := by
  intro s
  have hlt := (gridOf m).gapJ_add_one_lt_P s
  have hmn : (gridOf m).mainNext ((gridOf m).gapLeft s) = (gridOf m).gapRight s :=
    Fin.ext ((gridOf m).mainNext_val_lt hlt)
  have hc := (pg.mainChord_eq (m := m) ((gridOf m).gapLeft s)).1
  rw [hmn] at hc
  unfold anchorLim; dsimp only
  rw [mul_smul, ← hc]
  module

/-- Exact momentum direction leaving `p` at index `0` (for `gapLeft`) or arriving at `p` from `mainPrev p` (for `gapRight`). -/
def mainOutDir (pg : PerturbedGrid (gridOf m)) (θ : ℝ) (p : Fin (gridOf m).P) : E m :=
  match mainRole p with
  | .pflip s => pFlipDir (pg.mainDirAng ((gridOf m).gapLeft s) + π / 2) θ 0
  | .qbend i _ isOut =>
    let s := qbendGap i isOut
    qDir (pg.mainDirAng ((gridOf m).gapLeft s) + π / 2) θ (qbendSign isOut) (perpAxis i) 0
  | _ => pg.mainDir p

def mainInDir (pg : PerturbedGrid (gridOf m)) (θ : ℝ) (p : Fin (gridOf m).P) : E m :=
  let q := (gridOf m).mainPrev p
  match mainRole q with
  | .pflip s => pFlipDir (pg.mainDirAng ((gridOf m).gapLeft s) + π / 2) θ 1
  | .qbend i _ isOut =>
    let s := qbendGap i isOut
    qDir (pg.mainDirAng ((gridOf m).gapLeft s) + π / 2) θ (qbendSign isOut) (perpAxis i) 6
  | _ => pg.mainDir q

theorem mainOutDir_tendsto (pg : PerturbedGrid (gridOf m)) (p : Fin (gridOf m).P) :
    Tendsto (fun θ => mainOutDir pg θ p) (𝓝[>] 0) (𝓝 (pg.mainDir p)) := by
  cases hr : mainRole p with
  | pflip s =>
    have hfun : (fun θ => mainOutDir pg θ p) = fun θ => pFlipDir (pg.mainDirAng ((gridOf m).gapLeft s) + π / 2) θ 0 := by
      funext θ; unfold mainOutDir; rw [hr]
    rw [hfun]
    have hp : p = (gridOf m).gapLeft s := ((mainRole_pflip_iff p s).mp hr).1
    subst hp
    have hdir := (pg.gapNormal_eq_neg_left2 (m := m) s).1
    have hc : Continuous (fun θ : ℝ => dir2 (m := m) (pg.mainDirAng ((gridOf m).gapLeft s) + π / 2 - θ)) := by
      unfold dir2; fun_prop
    simpa only [pFlipDir, Fin.val_zero, ↓reduceIte, sub_zero, hdir] using
      (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  | qbend i hi isOut =>
    have hfun : (fun θ => mainOutDir pg θ p) = fun θ =>
        qDir (pg.mainDirAng ((gridOf m).gapLeft (qbendGap i isOut)) + π / 2) θ (qbendSign isOut) (perpAxis i) 0 := by
      funext θ; unfold mainOutDir; rw [hr]
    rw [hfun]
    have hp : p = (gridOf m).gapLeft (qbendGap i isOut) := (mainRole_qbend_iff p i hi isOut).mp hr
    subst hp
    have hdir := (pg.gapNormal_eq_neg_left2 (m := m) (qbendGap i isOut)).1
    simpa only [hdir] using
      qDir_tendsto_dir2 (m := m) (pg.mainDirAng ((gridOf m).gapLeft (qbendGap i isOut)) + π / 2)
        (qbendSign isOut) (perpAxis i) 0
  | mark _ _ _ =>
    have hfun : (fun θ => mainOutDir pg θ p) = fun _ => pg.mainDir p := by funext θ; unfold mainOutDir; rw [hr]
    rw [hfun]; exact tendsto_const_nhds
  | sw _ _ =>
    have hfun : (fun θ => mainOutDir pg θ p) = fun _ => pg.mainDir p := by funext θ; unfold mainOutDir; rw [hr]
    rw [hfun]; exact tendsto_const_nhds
  | plain =>
    have hfun : (fun θ => mainOutDir pg θ p) = fun _ => pg.mainDir p := by funext θ; unfold mainOutDir; rw [hr]
    rw [hfun]; exact tendsto_const_nhds

theorem mainInDir_tendsto (pg : PerturbedGrid (gridOf m)) (p : Fin (gridOf m).P) :
    Tendsto (fun θ => mainInDir pg θ p) (𝓝[>] 0) (𝓝 (pg.mainDir ((gridOf m).mainPrev p))) := by
  cases hr : mainRole ((gridOf m).mainPrev p) with
  | pflip s =>
    have hfun : (fun θ => mainInDir pg θ p) = fun θ => pFlipDir (pg.mainDirAng ((gridOf m).gapLeft s) + π / 2) θ 1 := by
      funext θ; unfold mainInDir; dsimp only; rw [hr]
    rw [hfun]
    have hp : (gridOf m).mainPrev p = (gridOf m).gapLeft s := ((mainRole_pflip_iff _ s).mp hr).1
    rw [hp]
    have hdir := (pg.gapNormal_eq_neg_left2 (m := m) s).1
    have hc : Continuous (fun θ : ℝ => dir2 (m := m) (pg.mainDirAng ((gridOf m).gapLeft s) + π / 2 + θ)) := by
      unfold dir2; fun_prop
    simpa only [pFlipDir, Fin.val_one, one_ne_zero, ↓reduceIte, add_zero, hdir] using
      (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  | qbend i hi isOut =>
    have hfun : (fun θ => mainInDir pg θ p) = fun θ =>
        qDir (pg.mainDirAng ((gridOf m).gapLeft (qbendGap i isOut)) + π / 2) θ (qbendSign isOut) (perpAxis i) 6 := by
      funext θ; unfold mainInDir; dsimp only; rw [hr]
    rw [hfun]
    have hp : (gridOf m).mainPrev p = (gridOf m).gapLeft (qbendGap i isOut) := (mainRole_qbend_iff _ i hi isOut).mp hr
    rw [hp]
    have hdir := (pg.gapNormal_eq_neg_left2 (m := m) (qbendGap i isOut)).1
    simpa only [hdir] using
      qDir_tendsto_dir2 (m := m) (pg.mainDirAng ((gridOf m).gapLeft (qbendGap i isOut)) + π / 2)
        (qbendSign isOut) (perpAxis i) 6
  | mark _ _ _ =>
    have hfun : (fun θ => mainInDir pg θ p) = fun _ => pg.mainDir ((gridOf m).mainPrev p) := by
      funext θ; unfold mainInDir; dsimp only; rw [hr]
    rw [hfun]; exact tendsto_const_nhds
  | sw _ _ =>
    have hfun : (fun θ => mainInDir pg θ p) = fun _ => pg.mainDir ((gridOf m).mainPrev p) := by
      funext θ; unfold mainInDir; dsimp only; rw [hr]
    rw [hfun]; exact tendsto_const_nhds
  | plain =>
    have hfun : (fun θ => mainInDir pg θ p) = fun _ => pg.mainDir ((gridOf m).mainPrev p) := by
      funext θ; unfold mainInDir; dsimp only; rw [hr]
    rw [hfun]; exact tendsto_const_nhds

/-- Whether anchor `a` represents the same limiting circle point as `(main p)` or `(lap s l)`. -/
def anchorAtMain (p : Fin (gridOf m).P) : Anchor m → Prop
  | .main q => q = p
  | .lap s l => l.val = 0 ∧ (gridOf m).siteIdx s = p
  | _ => False

def anchorAtLap (s : Fin (gridOf m).B) (l : Fin (gridOf m).K) : Anchor m → Prop
  | .main p => l.val = 0 ∧ p = (gridOf m).siteIdx s
  | .lap t r => t = s ∧ r = l
  | _ => False

/-- Fixed-angle bending parameters `θ_bend > 0` with ALL anchor support margins, `Outside r`
    preservation, and distinct adjacent directions (100% independent of `N_lap`, `M_0`, `c_sw`). -/
structure BendChoice (pg : PerturbedGrid (gridOf m)) (r : ℝ) where
  θ : ℝ
  hθ_pos : 0 < θ
  hθ_lt : θ < π / 8
  hsin : sin θ ≠ 0
  hcos : 0 < cos θ
  hqScale : 0 < qScale θ
  hpflip_out : ∀ (s : Fin (gridOf m).B) (j : Fin 2),
    Outside r (specAxis pg) (pFlipDir (pg.mainDirAng ((gridOf m).gapLeft s) + π / 2) θ j)
  hqbend_out : ∀ (i : Fin m) (_hi : 0 < i.val) (isOut : Bool) (j : Fin 7),
    let s := qbendGap i isOut
    Outside r (specAxis pg) (qDir (pg.mainDirAng ((gridOf m).gapLeft s) + π / 2) θ (qbendSign isOut) (perpAxis i) j)
  hmain_adj_ne : ∀ p : Fin (gridOf m).P, mainInDir pg θ p ≠ mainOutDir pg θ p
  hpflip_adj_ne : ∀ s : Fin (gridOf m).B,
    pFlipDir (m := m) (pg.mainDirAng ((gridOf m).gapLeft s) + π / 2) θ 0 ≠
      pFlipDir (pg.mainDirAng ((gridOf m).gapLeft s) + π / 2) θ 1
  hqbend_adj_ne : ∀ (i : Fin m) (_hi : 0 < i.val) (isOut : Bool) (k : Fin 6),
    let s := qbendGap i isOut
    qDir (pg.mainDirAng ((gridOf m).gapLeft s) + π / 2) θ (qbendSign isOut) (perpAxis i) k.castSucc ≠
      qDir (pg.mainDirAng ((gridOf m).gapLeft s) + π / 2) θ (qbendSign isOut) (perpAxis i) k.succ
  hmain_sup_0 : ∀ p : Fin (gridOf m).P,
    inner ℝ (mainInDir pg θ p - mainOutDir pg θ p) (0 - pg.mainPt p) < 0
  hmain_sup_anc : ∀ (p : Fin (gridOf m).P) (a : Anchor m), ¬ anchorAtMain p a →
    inner ℝ (mainInDir pg θ p - mainOutDir pg θ p) (anchorPt pg θ a - pg.mainPt p) < 0
  hsite_rad_0 : ∀ s : Fin (gridOf m).B,
    inner ℝ (pg.mainNormal (m := m) ((gridOf m).siteIdx s)) (0 - pg.mainPt ((gridOf m).siteIdx s)) < 0
  hsite_rad_anc : ∀ (s : Fin (gridOf m).B) (a : Anchor m), ¬ anchorAtMain ((gridOf m).siteIdx s) a →
    inner ℝ (pg.mainNormal (m := m) ((gridOf m).siteIdx s))
      (anchorPt pg θ a - pg.mainPt ((gridOf m).siteIdx s)) < 0
  hlap_sup_0 : ∀ (s : Fin (gridOf m).B) (l : Fin (gridOf m).K),
    inner ℝ (pg.lapNormal (m := m) s l) (0 - pg.lapPt s l) < 0
  hlap_sup_anc : ∀ (s : Fin (gridOf m).B) (l : Fin (gridOf m).K) (a : Anchor m), ¬ anchorAtLap s l a →
    inner ℝ (pg.lapNormal (m := m) s l) (anchorPt pg θ a - pg.lapPt s l) < 0
  hentry_sup_0 : ∀ s : Fin (gridOf m).B,
    inner ℝ (pg.entryNormal (m := m) s) (0 - pg.mainPt ((gridOf m).siteIdx s)) < 0
  hentry_sup_anc : ∀ (s : Fin (gridOf m).B) (a : Anchor m), ¬ anchorAtMain ((gridOf m).siteIdx s) a →
    inner ℝ (pg.entryNormal (m := m) s) (anchorPt pg θ a - pg.mainPt ((gridOf m).siteIdx s)) < 0
  hexit_sup_0 : ∀ s : Fin (gridOf m).B,
    inner ℝ (pg.exitNormal (m := m) s) (0 - pg.mainPt ((gridOf m).siteIdx s)) < 0
  hexit_sup_anc : ∀ (s : Fin (gridOf m).B) (a : Anchor m), ¬ anchorAtMain ((gridOf m).siteIdx s) a →
    inner ℝ (pg.exitNormal (m := m) s) (anchorPt pg θ a - pg.mainPt ((gridOf m).siteIdx s)) < 0
  hpflip_sup_0 : ∀ (s : Fin (gridOf m).B) (hs : mainRole ((gridOf m).gapLeft s) = .pflip s),
    let α := pg.mainDirAng ((gridOf m).gapLeft s) + π / 2
    inner ℝ (pFlipDir (m := m) α θ 0 - pFlipDir α θ 1) (0 - anchorPt pg θ (.pflipMid s hs)) < 0
  hpflip_sup_anc : ∀ (s : Fin (gridOf m).B) (hs : mainRole ((gridOf m).gapLeft s) = .pflip s) (a : Anchor m),
    a ≠ .pflipMid s hs →
    let α := pg.mainDirAng ((gridOf m).gapLeft s) + π / 2
    inner ℝ (pFlipDir (m := m) α θ 0 - pFlipDir α θ 1)
      (anchorPt pg θ a - anchorPt pg θ (.pflipMid s hs)) < 0
  hqbend_sup_0 : ∀ (i : Fin m) (hi : 0 < i.val) (isOut : Bool) (k : Fin 6),
    let s := qbendGap i isOut
    let α := pg.mainDirAng ((gridOf m).gapLeft s) + π / 2
    inner ℝ (qDir α θ (qbendSign isOut) (perpAxis i) k.castSucc -
        qDir α θ (qbendSign isOut) (perpAxis i) k.succ)
      (0 - anchorPt pg θ (.qbendInt i hi isOut k)) < 0
  hqbend_sup_anc : ∀ (i : Fin m) (hi : 0 < i.val) (isOut : Bool) (k : Fin 6) (a : Anchor m),
    a ≠ .qbendInt i hi isOut k →
    let s := qbendGap i isOut
    let α := pg.mainDirAng ((gridOf m).gapLeft s) + π / 2
    inner ℝ (qDir α θ (qbendSign isOut) (perpAxis i) k.castSucc -
        qDir α θ (qbendSign isOut) (perpAxis i) k.succ)
      (anchorPt pg θ a - anchorPt pg θ (.qbendInt i hi isOut k)) < 0

omit [NeZero m] in
private theorem inner_convex_neg {n A B P : E m} {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hA : inner ℝ n (A - P) ≤ 0) (hB : inner ℝ n (B - P) ≤ 0)
    (hstrict : (t < 1 ∧ inner ℝ n (A - P) < 0) ∨ (0 < t ∧ inner ℝ n (B - P) < 0)) :
    inner ℝ n (((1 - t) • A + t • B) - P) < 0 := by
  have hsub : ((1 - t) • A + t • B) - P = (1 - t) • (A - P) + t • (B - P) := by module
  rw [hsub, inner_add_right, inner_smul_right, inner_smul_right]
  rcases hstrict with ⟨hlt, hAs⟩ | ⟨hgt, hBs⟩
  · have h1 : (1 - t) * inner ℝ n (A - P) < 0 := mul_neg_of_pos_of_neg (by linarith) hAs
    have h2 : t * inner ℝ n (B - P) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ht0 hB
    linarith
  · have h1 : (1 - t) * inner ℝ n (A - P) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) hA
    have h2 : t * inner ℝ n (B - P) < 0 := mul_neg_of_pos_of_neg hgt hBs
    linarith

omit [NeZero m] in
private theorem gap_ne_site (s t : Fin (gridOf m).B) :
    (gridOf m).gapLeft s ≠ (gridOf m).siteIdx t ∧ (gridOf m).gapRight s ≠ (gridOf m).siteIdx t := by
  have hM := (gridOf m).M_eq
  have hL := (gridOf m).L_ge
  have h1 : (gridOf m).gapJ s = s.val * (gridOf m).M + 4 * (gridOf m).L := by
    unfold GridParams.gapJ; omega
  have hmod1 : ((gridOf m).gapLeft s).val % (gridOf m).M = 4 * (gridOf m).L := by
    change (gridOf m).gapJ s % (gridOf m).M = 4 * (gridOf m).L
    rw [h1, Nat.mul_comm, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  have hmod2 : ((gridOf m).gapRight s).val % (gridOf m).M = 4 * (gridOf m).L + 1 := by
    change ((gridOf m).gapJ s + 1) % (gridOf m).M = 4 * (gridOf m).L + 1
    rw [h1, add_assoc, Nat.mul_comm, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  have hmodt : ((gridOf m).siteIdx t).val % (gridOf m).M = 0 := by
    change (t.val * (gridOf m).M) % (gridOf m).M = 0; exact Nat.mul_mod_left _ _
  constructor
  · intro h; have := congrArg (fun x : Fin (gridOf m).P => x.val % (gridOf m).M) h
    rw [hmod1, hmodt] at this; omega
  · intro h; have := congrArg (fun x : Fin (gridOf m).P => x.val % (gridOf m).M) h
    rw [hmod2, hmodt] at this; omega

omit [NeZero m] in
private theorem gap_endpoints_disjoint {s1 s2 : Fin (gridOf m).B} (hne : s1 ≠ s2) :
    (gridOf m).gapLeft s1 ≠ (gridOf m).gapLeft s2 ∧
    (gridOf m).gapLeft s1 ≠ (gridOf m).gapRight s2 ∧
    (gridOf m).gapRight s1 ≠ (gridOf m).gapLeft s2 ∧
    (gridOf m).gapRight s1 ≠ (gridOf m).gapRight s2 := by
  have hM := (gridOf m).M_eq
  have hL := (gridOf m).L_ge
  have h1 (s : Fin (gridOf m).B) : (gridOf m).gapJ s = s.val * (gridOf m).M + 4 * (gridOf m).L := by
    unfold GridParams.gapJ; omega
  have hdiv1 (s : Fin (gridOf m).B) : ((gridOf m).gapLeft s).val / (gridOf m).M = s.val := by
    change (gridOf m).gapJ s / (gridOf m).M = s.val
    rw [h1 s, Nat.mul_comm, Nat.mul_add_div (gridOf m).M_pos, Nat.div_eq_of_lt (by omega), add_zero]
  have hdiv2 (s : Fin (gridOf m).B) : ((gridOf m).gapRight s).val / (gridOf m).M = s.val := by
    change ((gridOf m).gapJ s + 1) / (gridOf m).M = s.val
    rw [h1 s, add_assoc, Nat.mul_comm, Nat.mul_add_div (gridOf m).M_pos, Nat.div_eq_of_lt (by omega), add_zero]
  refine ⟨fun h => hne (Fin.ext (by have := congrArg (fun x : Fin (gridOf m).P => x.val / (gridOf m).M) h; rwa [hdiv1, hdiv1] at this)),
    fun h => hne (Fin.ext (by have := congrArg (fun x : Fin (gridOf m).P => x.val / (gridOf m).M) h; rwa [hdiv1, hdiv2] at this)),
    fun h => hne (Fin.ext (by have := congrArg (fun x : Fin (gridOf m).P => x.val / (gridOf m).M) h; rwa [hdiv2, hdiv1] at this)),
    fun h => hne (Fin.ext (by have := congrArg (fun x : Fin (gridOf m).P => x.val / (gridOf m).M) h; rwa [hdiv2, hdiv2] at this))⟩

omit [NeZero m] in
private theorem qbendGap_inj {i1 i2 : Fin m} {isOut1 isOut2 : Bool}
    (h : qbendGap i1 isOut1 = qbendGap i2 isOut2) : i1 = i2 ∧ isOut1 = isOut2 := by
  have hv := congrArg Fin.val h
  unfold qbendGap bendGapIn bendGapOut at hv
  cases isOut1 <;> cases isOut2 <;> simp only [↓reduceIte, Bool.false_eq_true] at hv
  · exact ⟨Fin.ext (by omega), rfl⟩
  · omega
  · omega
  · exact ⟨Fin.ext (by omega), rfl⟩

omit [NeZero m] in
private theorem pflip_ne_qbendGap {s : Fin (gridOf m).B}
    (hs : mainRole ((gridOf m).gapLeft s) = .pflip s)
    (i : Fin m) (hi : 0 < i.val) (isOut : Bool) : qbendGap i isOut ≠ s := by
  intro heq
  have hr : mainRole ((gridOf m).gapLeft (qbendGap i isOut)) = .qbend i hi isOut :=
    (mainRole_qbend_iff _ i hi isOut).mpr rfl
  rw [heq, hs] at hr
  cases hr

instance instFintypeAnchor : Fintype (Anchor m) := by
  let e : Anchor m ≃ Fin (gridOf m).P ⊕ (Fin (gridOf m).B × Fin (gridOf m).K) ⊕
      { s : Fin (gridOf m).B // mainRole ((gridOf m).gapLeft s) = .pflip s } ⊕
      ({ i : Fin m // 0 < i.val } × Bool × Fin 6) :=
    { toFun := fun
        | .main p => Sum.inl p
        | .lap s l => Sum.inr (Sum.inl (s, l))
        | .pflipMid s hs => Sum.inr (Sum.inr (Sum.inl ⟨s, hs⟩))
        | .qbendInt i hi isOut k => Sum.inr (Sum.inr (Sum.inr (⟨i, hi⟩, isOut, k)))
      invFun := fun
        | Sum.inl p => .main p
        | Sum.inr (Sum.inl (s, l)) => .lap s l
        | Sum.inr (Sum.inr (Sum.inl ⟨s, hs⟩)) => .pflipMid s hs
        | Sum.inr (Sum.inr (Sum.inr (⟨i, hi⟩, isOut, k))) => .qbendInt i hi isOut k
      left_inv := fun a => by cases a <;> rfl
      right_inv := fun x => by rcases x with p | (⟨s, l⟩ | (⟨s, hs⟩ | ⟨⟨i, hi⟩, isOut, k⟩)) <;> rfl }
  exact Fintype.ofEquiv _ e.symm

private theorem anchorLim_sup_normal {pg : PerturbedGrid (gridOf m)} {n P : E m}
    (hmain : ∀ q : Fin (gridOf m).P, (∃ s : Fin (gridOf m).B, q = (gridOf m).gapLeft s ∨ q = (gridOf m).gapRight s) →
      inner ℝ n (pg.mainPt q - P) ≤ 0)
    (hmain_strict : ∀ s : Fin (gridOf m).B,
      inner ℝ n (pg.mainPt ((gridOf m).gapLeft s) - P) < 0 ∨
      inner ℝ n (pg.mainPt ((gridOf m).gapRight s) - P) < 0) :
    (∀ s hs, inner ℝ n (anchorLim pg (.pflipMid s hs) - P) < 0) ∧
    (∀ (i : Fin m) (hi : 0 < i.val) (isOut : Bool) (k : Fin 6),
      inner ℝ n (anchorLim pg (.qbendInt i hi isOut k) - P) < 0) := by
  constructor
  · intro s hs
    rw [anchorLim_pflip_eq]
    apply inner_convex_neg (by norm_num) (by norm_num)
      (hmain _ ⟨s, Or.inl rfl⟩) (hmain _ ⟨s, Or.inr rfl⟩)
    rcases hmain_strict s with h | h
    · exact Or.inl ⟨by norm_num, h⟩
    · exact Or.inr ⟨by norm_num, h⟩
  · intro i hi isOut k
    rw [anchorLim_qbend_eq]
    have hq := qFrac_mem_Ioo (k := k.succ) (by simp)
    apply inner_convex_neg hq.1.le hq.2.le
      (hmain _ ⟨qbendGap i isOut, Or.inl rfl⟩) (hmain _ ⟨qbendGap i isOut, Or.inr rfl⟩)
    rcases hmain_strict (qbendGap i isOut) with h | h
    · exact Or.inl ⟨hq.2, h⟩
    · exact Or.inr ⟨hq.1, h⟩

/-- Existence of a single fixed `BendChoice pg r` for any `PerturbedGrid (gridOf m)` and reserved radius `r > 0`. -/
theorem exists_bend_choice (pg : PerturbedGrid (gridOf m)) {r : ℝ}
    (hmain_out : ∀ p : Fin (gridOf m).P, Outside r (specAxis pg) (pg.mainDir p)) :
    Nonempty (BendChoice pg r) := by
  have hθ_small : ∀ᶠ θ in 𝓝[>] (0 : ℝ), 0 < θ ∧ θ < π / 8 ∧ sin θ ≠ 0 ∧ 0 < cos θ ∧ 0 < qScale θ := by
    have h1 : ∀ᶠ θ in 𝓝[>] (0 : ℝ), 0 < θ ∧ θ < π / 8 :=
      Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < π / 8)
    have hq : ∀ᶠ θ in 𝓝[>] (0 : ℝ), 0 < qScale θ :=
      (qScale_limit.mono_left nhdsWithin_le_nhds).eventually (lt_mem_nhds (by norm_num))
    filter_upwards [h1, hq] with θ ⟨h0, hlt⟩ hqs
    exact ⟨h0, hlt, (sin_pos_of_pos_of_lt_pi h0 (by linarith [pi_pos])).ne',
      cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith [pi_pos]⟩, hqs⟩
  -- 1. Outside r for all pflip and qbend directions
  have hpflip_out : ∀ᶠ θ in 𝓝[>] (0 : ℝ), ∀ (s : Fin (gridOf m).B) (j : Fin 2),
      Outside r (specAxis pg) (pFlipDir (pg.mainDirAng ((gridOf m).gapLeft s) + π / 2) θ j) := by
    rw [eventually_all]; intro s; rw [eventually_all]; intro j
    have hdir := (pg.gapNormal_eq_neg_left2 (m := m) s).1
    have ht : Tendsto (fun θ => pFlipDir (m := m) (pg.mainDirAng ((gridOf m).gapLeft s) + π / 2) θ j)
        (𝓝[>] 0) (𝓝 (pg.mainDir ((gridOf m).gapLeft s))) := by
      fin_cases j
      · have hc : Continuous (fun θ : ℝ => dir2 (m := m) (pg.mainDirAng ((gridOf m).gapLeft s) + π / 2 - θ)) := by
          unfold dir2; fun_prop
        simpa only [pFlipDir, Fin.val_zero, ↓reduceIte, sub_zero, hdir] using
          (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
      · have hc : Continuous (fun θ : ℝ => dir2 (m := m) (pg.mainDirAng ((gridOf m).gapLeft s) + π / 2 + θ)) := by
          unfold dir2; fun_prop
        simpa only [pFlipDir, Fin.val_one, one_ne_zero, ↓reduceIte, add_zero, hdir] using
          (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
    exact ht.eventually (outside_eventually (hmain_out ((gridOf m).gapLeft s)))
  have hqbend_out : ∀ᶠ θ in 𝓝[>] (0 : ℝ), ∀ (i : Fin m) (hi : 0 < i.val) (isOut : Bool) (j : Fin 7),
      let s := qbendGap i isOut
      Outside r (specAxis pg) (qDir (pg.mainDirAng ((gridOf m).gapLeft s) + π / 2) θ (qbendSign isOut) (perpAxis i) j) := by
    rw [eventually_all]; intro i
    by_cases hi : 0 < i.val
    · simp only [hi, forall_true_left]
      rw [eventually_all]; intro isOut; rw [eventually_all]; intro j
      have hdir := (pg.gapNormal_eq_neg_left2 (m := m) (qbendGap i isOut)).1
      have ht : Tendsto (fun θ => qDir (pg.mainDirAng ((gridOf m).gapLeft (qbendGap i isOut)) + π / 2)
          θ (qbendSign isOut) (perpAxis i) j) (𝓝[>] 0) (𝓝 (pg.mainDir ((gridOf m).gapLeft (qbendGap i isOut)))) := by
        simpa only [hdir] using qDir_tendsto_dir2 (pg.mainDirAng ((gridOf m).gapLeft (qbendGap i isOut)) + π / 2)
          (qbendSign isOut) (perpAxis i) j
      exact ht.eventually (outside_eventually (hmain_out ((gridOf m).gapLeft (qbendGap i isOut))))
    · exact Eventually.of_forall fun _ h => absurd h hi
  -- 2. Distinct adjacent directions
  have hmain_adj_ne : ∀ᶠ θ in 𝓝[>] (0 : ℝ), ∀ p : Fin (gridOf m).P, mainInDir pg θ p ≠ mainOutDir pg θ p := by
    rw [eventually_all]; intro p
    have hne : pg.mainDir (m := m) ((gridOf m).mainPrev p) ≠ pg.mainDir p := by
      have hp : (gridOf m).mainPrev p ≠ p := by
        intro h
        have hv := congrArg Fin.val h
        by_cases hp0 : p.val = 0
        · rw [(gridOf m).mainPrev_val_zero hp0, hp0] at hv; have := (gridOf m).P_ge; omega
        · rw [(gridOf m).mainPrev_val_pos (by omega)] at hv; omega
      exact ((pg.nonparallel_all (m := m)).1 _ _ hp).1
    have ht := (mainInDir_tendsto pg p).sub (mainOutDir_tendsto pg p)
    exact (ht.eventually (isOpen_ne.mem_nhds (sub_ne_zero.mpr hne))).mono fun _ h heq => h (sub_eq_zero.mpr heq)
  have hpflip_adj_ne : ∀ᶠ θ in 𝓝[>] (0 : ℝ), ∀ s : Fin (gridOf m).B,
      pFlipDir (m := m) (pg.mainDirAng ((gridOf m).gapLeft s) + π / 2) θ 0 ≠
        pFlipDir (pg.mainDirAng ((gridOf m).gapLeft s) + π / 2) θ 1 := by
    filter_upwards [hθ_small] with θ ⟨_, _, hsin, _, _⟩ s heq
    have hsub := pFlip_normal (m := m) (pg.mainDirAng ((gridOf m).gapLeft s) + π / 2) θ
    rw [heq, sub_self] at hsub
    have hdot := congrArg (inner ℝ (left2 (m := m) (pg.mainDirAng ((gridOf m).gapLeft s) + π / 2))) hsub.symm
    rw [inner_smul_right, inner_neg_right, left2_norm_sq, inner_zero_right] at hdot
    exact hsin (by linarith)
  have hqbend_adj_ne : ∀ᶠ θ in 𝓝[>] (0 : ℝ), ∀ (i : Fin m) (hi : 0 < i.val) (isOut : Bool) (k : Fin 6),
      let s := qbendGap i isOut
      qDir (pg.mainDirAng ((gridOf m).gapLeft s) + π / 2) θ (qbendSign isOut) (perpAxis i) k.castSucc ≠
        qDir (pg.mainDirAng ((gridOf m).gapLeft s) + π / 2) θ (qbendSign isOut) (perpAxis i) k.succ := by
    filter_upwards [hθ_small] with θ ⟨_, _, hsin, _, _⟩ i hi isOut k
    dsimp only; intro heq
    have hs2 : qbendSign isOut ^ 2 = 1 := by cases isOut <;> simp [qbendSign]
    have hqt := qBend_transport (α := pg.mainDirAng ((gridOf m).gapLeft (qbendGap i isOut)) + π / 2)
      (θ := θ) (s := qbendSign isOut) (w := perpAxis i) hsin hs2 (perp_norm (by omega)) perp_e0 perp_e1
    exact hqt.1 k heq
  -- 3. Strict support of main vertices (mainInDir - mainOutDir → c * mainNormal p)
  have hmain_sup_0 : ∀ᶠ θ in 𝓝[>] (0 : ℝ), ∀ p : Fin (gridOf m).P,
      inner ℝ (mainInDir pg θ p - mainOutDir pg θ p) (0 - pg.mainPt p) < 0 := by
    rw [eventually_all]; intro p
    have ht := ((mainInDir_tendsto pg p).sub (mainOutDir_tendsto pg p)).inner (𝕜 := ℝ)
      (tendsto_const_nhds (x := (0 : E m) - pg.mainPt p))
    have hturn := pg.main_turn_eq (m := m) p
    have hlim : inner ℝ (pg.mainDir (m := m) ((gridOf m).mainPrev p) - pg.mainDir p) (0 - pg.mainPt p) < 0 := by
      rw [hturn.1, real_inner_smul_left]
      exact mul_neg_of_pos_of_neg hturn.2 (pg.main_support_zero p)
    exact ht.eventually (gt_mem_nhds hlim)
  have hmain_sup_anc : ∀ᶠ θ in 𝓝[>] (0 : ℝ), ∀ (p : Fin (gridOf m).P) (a : Anchor m), ¬ anchorAtMain p a →
      inner ℝ (mainInDir pg θ p - mainOutDir pg θ p) (anchorPt pg θ a - pg.mainPt p) < 0 := by
    rw [eventually_all]; intro p; rw [eventually_all]; intro a
    by_cases hat : anchorAtMain p a
    · exact Eventually.of_forall fun _ h => absurd hat h
    · simp only [hat, not_false_eq_true, forall_true_left]
      have ht := ((mainInDir_tendsto pg p).sub (mainOutDir_tendsto pg p)).inner (𝕜 := ℝ)
        ((anchorPt_tendsto pg a).sub (tendsto_const_nhds (x := pg.mainPt p)))
      have hturn := pg.main_turn_eq (m := m) p
      have hsup_bend := anchorLim_sup_normal (pg := pg) (n := pg.mainNormal (m := m) p) (P := pg.mainPt p)
        (fun q _ => by
          by_cases hqp : q = p
          · subst hqp; rw [sub_self, inner_zero_right]
          · exact (pg.main_support_main (Ne.symm hqp)).le)
        (fun s => by
          by_cases h1 : (gridOf m).gapLeft s = p
          · right; apply pg.main_support_main
            intro h2; rw [← h1] at h2
            have := congrArg Fin.val h2; change (gridOf m).gapJ s = (gridOf m).gapJ s + 1 at this; omega
          · left; exact pg.main_support_main (Ne.symm h1))
      have hlim_n : inner ℝ (pg.mainNormal (m := m) p) (anchorLim pg a - pg.mainPt p) < 0 := by
        cases a with
        | main q => exact pg.main_support_main (Ne.symm (by simpa [anchorAtMain] using hat))
        | lap s l =>
          apply pg.main_support_lap p s l
          by_cases hl : l.val = 0
          · right; intro heq; apply hat; exact ⟨hl, Fin.ext heq.symm⟩
          · exact Or.inl hl
        | pflipMid s hs => exact hsup_bend.1 s hs
        | qbendInt i hi isOut k => exact hsup_bend.2 i hi isOut k
      have hlim : inner ℝ (pg.mainDir (m := m) ((gridOf m).mainPrev p) - pg.mainDir p)
          (anchorLim pg a - pg.mainPt p) < 0 := by
        rw [hturn.1, real_inner_smul_left]; exact mul_neg_of_pos_of_neg hturn.2 hlim_n
      exact ht.eventually (gt_mem_nhds hlim)
  -- 4. Strict support of site radial normal, lap normal, entry normal, exit normal
  have hsite_rad_anc : ∀ᶠ θ in 𝓝[>] (0 : ℝ), ∀ (s : Fin (gridOf m).B) (a : Anchor m),
      ¬ anchorAtMain ((gridOf m).siteIdx s) a →
      inner ℝ (pg.mainNormal (m := m) ((gridOf m).siteIdx s))
        (anchorPt pg θ a - pg.mainPt ((gridOf m).siteIdx s)) < 0 := by
    rw [eventually_all]; intro s; rw [eventually_all]; intro a
    by_cases hat : anchorAtMain ((gridOf m).siteIdx s) a
    · exact Eventually.of_forall fun _ h => absurd hat h
    · simp only [hat, not_false_eq_true, forall_true_left]
      have ht := (tendsto_const_nhds (x := pg.mainNormal (m := m) ((gridOf m).siteIdx s))).inner (𝕜 := ℝ)
        ((anchorPt_tendsto pg a).sub (tendsto_const_nhds (x := pg.mainPt ((gridOf m).siteIdx s))))
      have hsup_bend := anchorLim_sup_normal (pg := pg)
        (n := pg.mainNormal (m := m) ((gridOf m).siteIdx s)) (P := pg.mainPt ((gridOf m).siteIdx s))
        (fun q ⟨t, hqt⟩ => by
          rcases hqt with rfl | rfl
          · exact (pg.main_support_main (gap_ne_site t s).1.symm).le
          · exact (pg.main_support_main (gap_ne_site t s).2.symm).le)
        (fun t => Or.inl (pg.main_support_main (gap_ne_site t s).1.symm))
      have hlim : inner ℝ (pg.mainNormal (m := m) ((gridOf m).siteIdx s))
          (anchorLim pg a - pg.mainPt ((gridOf m).siteIdx s)) < 0 := by
        cases a with
        | main q => exact pg.main_support_main (Ne.symm (by simpa [anchorAtMain] using hat))
        | lap t l =>
          apply pg.main_support_lap ((gridOf m).siteIdx s) t l
          by_cases hl : l.val = 0
          · right; intro heq; apply hat; exact ⟨hl, Fin.ext heq.symm⟩
          · exact Or.inl hl
        | pflipMid t ht' => exact hsup_bend.1 t ht'
        | qbendInt i hi isOut k => exact hsup_bend.2 i hi isOut k
      exact ht.eventually (gt_mem_nhds hlim)
  have hlap_sup_anc : ∀ᶠ θ in 𝓝[>] (0 : ℝ), ∀ (s : Fin (gridOf m).B) (l : Fin (gridOf m).K) (a : Anchor m),
      ¬ anchorAtLap s l a →
      inner ℝ (pg.lapNormal (m := m) s l) (anchorPt pg θ a - pg.lapPt s l) < 0 := by
    rw [eventually_all]; intro s; rw [eventually_all]; intro l; rw [eventually_all]; intro a
    by_cases hat : anchorAtLap s l a
    · exact Eventually.of_forall fun _ h => absurd hat h
    · simp only [hat, not_false_eq_true, forall_true_left]
      have ht := (tendsto_const_nhds (x := pg.lapNormal (m := m) s l)).inner (𝕜 := ℝ)
        ((anchorPt_tendsto pg a).sub (tendsto_const_nhds (x := pg.lapPt s l)))
      have hl_main (q : Fin (gridOf m).P) (hq : l.val ≠ 0 ∨ q ≠ (gridOf m).siteIdx s) :
          inner ℝ (pg.lapNormal (m := m) s l) (pg.mainPt q - pg.lapPt s l) < 0 := by
        by_cases hl0 : l.val = 0
        · have hl' : l = ⟨0, by have := (gridOf m).K_ge; omega⟩ := Fin.ext hl0
          rw [hl']
          have hord : pg.lapNormal (m := m) s ⟨0, by have := (gridOf m).K_ge; omega⟩ =
              dir2 (((gridOf m).mainRaw ((gridOf m).siteIdx s) + pg.ordBias s) * (gridOf m).unit) := by
            unfold PerturbedGrid.lapNormal PerturbedGrid.ordBias; rw [pg.lapRawPert_zero s]
          have hpt : pg.lapPt (m := m) s ⟨0, by have := (gridOf m).K_ge; omega⟩ =
              pg.mainPt ((gridOf m).siteIdx s) := by
            unfold PerturbedGrid.lapPt PerturbedGrid.mainPt; rw [pg.lapAng_zero s]
          have hbo := pg.base_biases_order s
          have hbs := pg.base_bias_support (m := m) s (b := pg.ordBias s) (by rw [abs_lt]; constructor <;> linarith)
          rw [hord, hpt]; exact hbs.1 q (hq.resolve_left (by omega))
        · exact pg.lap_support_main s l hl0 q
      have hsup_bend := anchorLim_sup_normal (pg := pg)
        (n := pg.lapNormal (m := m) s l) (P := pg.lapPt s l)
        (fun q ⟨t, hqt⟩ => by
          rcases hqt with rfl | rfl
          · exact (hl_main _ (Or.inr (gap_ne_site t s).1)).le
          · exact (hl_main _ (Or.inr (gap_ne_site t s).2)).le)
        (fun t => Or.inl (hl_main _ (Or.inr (gap_ne_site t s).1)))
      have hlim : inner ℝ (pg.lapNormal (m := m) s l) (anchorLim pg a - pg.lapPt s l) < 0 := by
        cases a with
        | main q =>
          apply hl_main q
          by_cases hl0 : l.val = 0
          · exact Or.inr fun h => hat ⟨hl0, h⟩
          · exact Or.inl hl0
        | lap t r =>
          apply pg.lap_support_lap s l t r
          intro heq; apply hat; exact ⟨(congrArg Prod.fst heq).symm, (congrArg Prod.snd heq).symm⟩
        | pflipMid t ht' => exact hsup_bend.1 t ht'
        | qbendInt i hi isOut k => exact hsup_bend.2 i hi isOut k
      exact ht.eventually (gt_mem_nhds hlim)
  have hbase_anc (isExit : Bool) : ∀ᶠ θ in 𝓝[>] (0 : ℝ), ∀ (s : Fin (gridOf m).B) (a : Anchor m),
      ¬ anchorAtMain ((gridOf m).siteIdx s) a →
      inner ℝ (if isExit then pg.exitNormal (m := m) s else pg.entryNormal (m := m) s)
        (anchorPt pg θ a - pg.mainPt ((gridOf m).siteIdx s)) < 0 := by
    rw [eventually_all]; intro s; rw [eventually_all]; intro a
    by_cases hat : anchorAtMain ((gridOf m).siteIdx s) a
    · exact Eventually.of_forall fun _ h => absurd hat h
    · simp only [hat, not_false_eq_true, forall_true_left]
      have ht := (tendsto_const_nhds (x := if isExit then pg.exitNormal (m := m) s else pg.entryNormal (m := m) s)).inner (𝕜 := ℝ)
        ((anchorPt_tendsto pg a).sub (tendsto_const_nhds (x := pg.mainPt ((gridOf m).siteIdx s))))
      have hbo := pg.base_biases_order s
      have hbs : (∀ q : Fin (gridOf m).P, q ≠ (gridOf m).siteIdx s →
          inner ℝ (if isExit then pg.exitNormal (m := m) s else pg.entryNormal (m := m) s)
            (pg.mainPt q - pg.mainPt ((gridOf m).siteIdx s)) < 0) ∧
          (∀ t r, (t, r) ≠ (s, ⟨0, by have := (gridOf m).K_ge; omega⟩) →
            inner ℝ (if isExit then pg.exitNormal (m := m) s else pg.entryNormal (m := m) s)
              (pg.lapPt t r - pg.mainPt ((gridOf m).siteIdx s)) < 0) := by
        cases isExit
        · have h := pg.base_bias_support (m := m) s (b := pg.entryBias s) (by rw [abs_lt]; constructor <;> linarith)
          exact ⟨h.1, h.2.1⟩
        · have h := pg.base_bias_support (m := m) s (b := pg.exitBias s) (by rw [abs_lt]; constructor <;> linarith)
          exact ⟨h.1, h.2.1⟩
      have hsup_bend := anchorLim_sup_normal (pg := pg)
        (n := if isExit then pg.exitNormal (m := m) s else pg.entryNormal (m := m) s)
        (P := pg.mainPt ((gridOf m).siteIdx s))
        (fun q ⟨t, hqt⟩ => by
          rcases hqt with rfl | rfl
          · exact (hbs.1 _ (gap_ne_site t s).1).le
          · exact (hbs.1 _ (gap_ne_site t s).2).le)
        (fun t => Or.inl (hbs.1 _ (gap_ne_site t s).1))
      have hlim : inner ℝ (if isExit then pg.exitNormal (m := m) s else pg.entryNormal (m := m) s)
          (anchorLim pg a - pg.mainPt ((gridOf m).siteIdx s)) < 0 := by
        cases a with
        | main q => exact hbs.1 q (by simpa [anchorAtMain] using hat)
        | lap t r =>
          apply hbs.2 t r
          intro heq; apply hat
          have h1 := congrArg Prod.fst heq
          have h2 := congrArg (fun x => x.2.val) heq
          dsimp only at h1 h2; rw [h1]; exact ⟨h2, rfl⟩
        | pflipMid t ht' => exact hsup_bend.1 t ht'
        | qbendInt i hi isOut k => exact hsup_bend.2 i hi isOut k
      exact ht.eventually (gt_mem_nhds hlim)
  -- Helper: gapNormal s strictly supports 0 and every anchor NOT on gap s
  have hgap_lim_sup (s : Fin (gridOf m).B) (P : E m)
      (hP : inner ℝ (pg.gapNormal (m := m) s) (P - pg.mainPt ((gridOf m).gapLeft s)) = 0) :
      inner ℝ (pg.gapNormal (m := m) s) (0 - P) < 0 ∧
      (∀ q : Fin (gridOf m).P, q ≠ (gridOf m).gapLeft s → q ≠ (gridOf m).gapRight s →
        inner ℝ (pg.gapNormal (m := m) s) (pg.mainPt q - P) < 0) ∧
      (∀ t l, inner ℝ (pg.gapNormal (m := m) s) (pg.lapPt t l - P) < 0) ∧
      (∀ t ht, t ≠ s →
        inner ℝ (pg.gapNormal (m := m) s) (anchorLim pg (.pflipMid t ht) - P) < 0) ∧
      (∀ (i : Fin m) (hi : 0 < i.val) (isOut : Bool) (k : Fin 6), qbendGap i isOut ≠ s →
        inner ℝ (pg.gapNormal (m := m) s) (anchorLim pg (.qbendInt i hi isOut k) - P) < 0) := by
    have hshift (X : E m) : inner ℝ (pg.gapNormal (m := m) s) (X - P) =
        inner ℝ (pg.gapNormal (m := m) s) (X - pg.mainPt ((gridOf m).gapLeft s)) := by
      have : X - P = (X - pg.mainPt ((gridOf m).gapLeft s)) - (P - pg.mainPt ((gridOf m).gapLeft s)) := by abel
      rw [this, inner_sub_right, hP, sub_zero]
    have hgs := pg.gap_support (m := m) s
    refine ⟨by rw [hshift]; exact hgs.2.2,
      fun q h1 h2 => by rw [hshift]; exact hgs.1 q h1 h2,
      fun t l => by rw [hshift]; exact hgs.2.1 t l, ?_, ?_⟩
    · intro t ht hts
      rw [anchorLim_pflip_eq]
      have hd := gap_endpoints_disjoint hts
      apply inner_convex_neg (by norm_num) (by norm_num)
        (by rw [hshift]; exact (hgs.1 _ hd.1 hd.2.1).le)
        (by rw [hshift]; exact (hgs.1 _ hd.2.2.1 hd.2.2.2).le)
      exact Or.inl ⟨by norm_num, by rw [hshift]; exact hgs.1 _ hd.1 hd.2.1⟩
    · intro i hi isOut k hts
      rw [anchorLim_qbend_eq]
      have hd := gap_endpoints_disjoint hts
      have hq := qFrac_mem_Ioo (k := k.succ) (by simp)
      apply inner_convex_neg hq.1.le hq.2.le
        (by rw [hshift]; exact (hgs.1 _ hd.1 hd.2.1).le)
        (by rw [hshift]; exact (hgs.1 _ hd.2.2.1 hd.2.2.2).le)
      exact Or.inl ⟨hq.2, by rw [hshift]; exact hgs.1 _ hd.1 hd.2.1⟩
  -- 5. Strict support of PlanarFlip internal vertex `pflipMid s hs`
  have hpflip_sup_0 : ∀ᶠ θ in 𝓝[>] (0 : ℝ),
      ∀ (s : Fin (gridOf m).B) (hs : mainRole ((gridOf m).gapLeft s) = .pflip s),
      let α := pg.mainDirAng ((gridOf m).gapLeft s) + π / 2
      inner ℝ (pFlipDir (m := m) α θ 0 - pFlipDir α θ 1) (0 - anchorPt pg θ (.pflipMid s hs)) < 0 := by
    rw [eventually_all]; intro s
    by_cases hs : mainRole ((gridOf m).gapLeft s) = .pflip s
    · simp only [hs, forall_true_left]
      have hneg := (pg.gapNormal_eq_neg_left2 (m := m) s).2
      have hdir := (pg.gapNormal_eq_neg_left2 (m := m) s).1
      have hperp : inner ℝ (pg.gapNormal (m := m) s) (anchorLim pg (.pflipMid s hs) - pg.mainPt ((gridOf m).gapLeft s)) = 0 := by
        unfold anchorLim; dsimp only; rw [add_sub_cancel_left, inner_smul_right, ← hneg, ← hdir,
          inner_neg_left, real_inner_comm, dir2_left2, sub_self, sin_zero, neg_zero, mul_zero]
      have hlim := (hgap_lim_sup s _ hperp).1
      have ht := (tendsto_const_nhds (x := pg.gapNormal (m := m) s)).inner (𝕜 := ℝ)
        ((tendsto_const_nhds (x := (0 : E m))).sub (anchorPt_tendsto pg (.pflipMid s hs)))
      filter_upwards [hθ_small, ht.eventually (gt_mem_nhds hlim)] with θ ⟨h0, hlt, _, _, _⟩ hv
      have hsp : 0 < 2 * sin θ := by linarith [sin_pos_of_pos_of_lt_pi h0 (by linarith [pi_pos])]
      rw [pFlip_normal, hneg, real_inner_smul_left]
      exact mul_neg_of_pos_of_neg hsp hv
    · exact Eventually.of_forall fun _ h => absurd h hs
  have hpflip_sup_anc : ∀ᶠ θ in 𝓝[>] (0 : ℝ),
      ∀ (s : Fin (gridOf m).B) (hs : mainRole ((gridOf m).gapLeft s) = .pflip s) (a : Anchor m),
      a ≠ .pflipMid s hs →
      let α := pg.mainDirAng ((gridOf m).gapLeft s) + π / 2
      inner ℝ (pFlipDir (m := m) α θ 0 - pFlipDir α θ 1)
        (anchorPt pg θ a - anchorPt pg θ (.pflipMid s hs)) < 0 := by
    rw [eventually_all]; intro s
    by_cases hs : mainRole ((gridOf m).gapLeft s) = .pflip s
    · simp only [hs, forall_true_left]
      rw [eventually_all]; intro a
      by_cases hsame : a = .pflipMid s hs
      · exact Eventually.of_forall fun _ h => absurd hsame h
      · simp only [ne_eq, hsame, not_false_eq_true, forall_true_left]
        have hneg := (pg.gapNormal_eq_neg_left2 (m := m) s).2
        have hdir := (pg.gapNormal_eq_neg_left2 (m := m) s).1
        have hLpos := (pg.mainChord_eq (m := m) ((gridOf m).gapLeft s)).2
        have hlt_s := (gridOf m).gapJ_add_one_lt_P s
        have hmn_s : (gridOf m).mainNext ((gridOf m).gapLeft s) = (gridOf m).gapRight s :=
          Fin.ext ((gridOf m).mainNext_val_lt hlt_s)
        by_cases hleft : a = .main ((gridOf m).gapLeft s)
        · subst hleft
          filter_upwards [hθ_small] with θ ⟨h0, hlt, _, hcos, _⟩
          have hsp : 0 < sin θ := sin_pos_of_pos_of_lt_pi h0 (by linarith [pi_pos])
          have hlen : 0 < pFlipLen (2 * sin (pg.mainStepAng ((gridOf m).gapLeft s) / 2)) θ :=
            div_pos hLpos (by linarith)
          rw [pFlip_normal, real_inner_smul_left]
          apply mul_neg_of_pos_of_neg (by linarith)
          change inner ℝ (-left2 (pg.mainDirAng ((gridOf m).gapLeft s) + π / 2))
            (pg.mainPt ((gridOf m).gapLeft s) - pFlipMid (pg.mainPt ((gridOf m).gapLeft s)) _ _ θ) < 0
          unfold pFlipMid
          rw [sub_add_cancel_left, inner_neg_left, inner_neg_right, neg_neg, inner_smul_right,
              real_inner_comm, dir2_left2, sub_sub_cancel_left, sin_neg]
          nlinarith
        · by_cases hright : a = .main ((gridOf m).gapRight s)
          · subst hright
            filter_upwards [hθ_small] with θ ⟨h0, hlt, _, hcos, _⟩
            have hsp : 0 < sin θ := sin_pos_of_pos_of_lt_pi h0 (by linarith [pi_pos])
            have hlen : 0 < pFlipLen (2 * sin (pg.mainStepAng ((gridOf m).gapLeft s) / 2)) θ :=
              div_pos hLpos (by linarith)
            rw [pFlip_normal, real_inner_smul_left]
            apply mul_neg_of_pos_of_neg (by linarith)
            have hB : pg.mainPt (m := m) ((gridOf m).gapRight s) =
                pg.mainPt ((gridOf m).gapLeft s) + (2 * sin (pg.mainStepAng ((gridOf m).gapLeft s) / 2)) •
                  dir2 (pg.mainDirAng ((gridOf m).gapLeft s) + π / 2) := by
              rw [hdir]; have hc := (pg.mainChord_eq (m := m) ((gridOf m).gapLeft s)).1; rw [hmn_s] at hc
              rw [← hc]; abel
            have hstep := pFlip_sum (pg.mainPt (m := m) ((gridOf m).gapLeft s))
              (pg.mainDirAng ((gridOf m).gapLeft s) + π / 2)
              (2 * sin (pg.mainStepAng ((gridOf m).gapLeft s) / 2)) θ hcos.ne'
            change inner ℝ (-left2 (pg.mainDirAng ((gridOf m).gapLeft s) + π / 2))
              (pg.mainPt ((gridOf m).gapRight s) - pFlipMid _ _ _ θ) < 0
            rw [hB, ← hstep, add_sub_cancel_left, inner_neg_left, inner_smul_right,
                real_inner_comm, dir2_left2, add_sub_cancel_left]
            nlinarith
          · have hperp : inner ℝ (pg.gapNormal (m := m) s) (anchorLim pg (.pflipMid s hs) - pg.mainPt ((gridOf m).gapLeft s)) = 0 := by
              unfold anchorLim; dsimp only; rw [add_sub_cancel_left, inner_smul_right, ← hneg, ← hdir,
                inner_neg_left, real_inner_comm, dir2_left2, sub_self, sin_zero, neg_zero, mul_zero]
            have hgs := hgap_lim_sup s _ hperp
            have hlim : inner ℝ (pg.gapNormal (m := m) s) (anchorLim pg a - anchorLim pg (.pflipMid s hs)) < 0 := by
              cases a with
              | main q => exact hgs.2.1 q (fun h => hleft (by rw [h])) (fun h => hright (by rw [h]))
              | lap t l => exact hgs.2.2.1 t l
              | pflipMid t ht' => exact hgs.2.2.2.1 t ht' (fun h => hsame (by subst h; rfl))
              | qbendInt i hi isOut k => exact hgs.2.2.2.2 i hi isOut k (pflip_ne_qbendGap hs i hi isOut)
            have ht := (tendsto_const_nhds (x := pg.gapNormal (m := m) s)).inner (𝕜 := ℝ)
              ((anchorPt_tendsto pg a).sub (anchorPt_tendsto pg (.pflipMid s hs)))
            filter_upwards [hθ_small, ht.eventually (gt_mem_nhds hlim)] with θ ⟨h0, hlt, _, _, _⟩ hv
            have hsp : 0 < 2 * sin θ := by linarith [sin_pos_of_pos_of_lt_pi h0 (by linarith [pi_pos])]
            rw [pFlip_normal, hneg, real_inner_smul_left]
            exact mul_neg_of_pos_of_neg hsp hv
    · exact Eventually.of_forall fun _ h => absurd h hs
  -- 6. Strict support of QuarterBend internal vertices `qbendInt i hi isOut k`
  have hqbend_sup_0 : ∀ᶠ θ in 𝓝[>] (0 : ℝ),
      ∀ (i : Fin m) (hi : 0 < i.val) (isOut : Bool) (k : Fin 6),
      let s := qbendGap i isOut
      let α := pg.mainDirAng ((gridOf m).gapLeft s) + π / 2
      inner ℝ (qDir α θ (qbendSign isOut) (perpAxis i) k.castSucc -
          qDir α θ (qbendSign isOut) (perpAxis i) k.succ)
        (0 - anchorPt pg θ (.qbendInt i hi isOut k)) < 0 := by
    rw [eventually_all]; intro i
    by_cases hi : 0 < i.val
    · simp only [hi, forall_true_left]
      rw [eventually_all]; intro isOut; rw [eventually_all]; intro k
      let s := qbendGap i isOut
      let α := pg.mainDirAng ((gridOf m).gapLeft s) + π / 2
      have hneg := (pg.gapNormal_eq_neg_left2 (m := m) s).2
      have hdir := (pg.gapNormal_eq_neg_left2 (m := m) s).1
      have hperp : inner ℝ (pg.gapNormal (m := m) s) (anchorLim pg (.qbendInt i hi isOut k) - pg.mainPt ((gridOf m).gapLeft s)) = 0 := by
        unfold anchorLim; dsimp only [s]; rw [add_sub_cancel_left, inner_smul_right, ← hneg, ← hdir,
          inner_neg_left, real_inner_comm, dir2_left2, sub_self, sin_zero, neg_zero, mul_zero]
      have hpl : IsPlanar (0 - anchorLim pg (.qbendInt i hi isOut k)) :=
        IsPlanar.zero.sub (anchorLim_isPlanar pg _)
      have hlim_orth : inner ℝ (perpAxis i) (0 - anchorLim pg (.qbendInt i hi isOut k)) = 0 := by
        conv_lhs => rw [hpl]
        rw [inner_add_right, inner_smul_right, inner_smul_right, perp_e0, perp_e1]; ring
      have hlim : inner ℝ (qLimNormal α (qbendSign isOut) (perpAxis i) k)
          (0 - anchorLim pg (.qbendInt i hi isOut k)) < 0 := by
        unfold qLimNormal
        rw [inner_add_left, real_inner_smul_left, hlim_orth, mul_zero, add_zero, hneg]
        exact (hgap_lim_sup s _ hperp).1
      have ht := (qNormal_limit (α := α) (s := qbendSign isOut) (w := perpAxis i) k).inner (𝕜 := ℝ)
        ((tendsto_const_nhds (x := (0 : E m))).sub (anchorPt_tendsto pg (.qbendInt i hi isOut k)))
      filter_upwards [hθ_small, ht.eventually (gt_mem_nhds hlim)] with θ ⟨h0, hlt, _, _, _⟩ hv
      have hsp : 0 < sin θ := sin_pos_of_pos_of_lt_pi h0 (by linarith [pi_pos])
      rw [real_inner_smul_left] at hv
      have := mul_neg_of_pos_of_neg hsp hv
      rwa [← mul_assoc, mul_inv_cancel₀ hsp.ne', one_mul] at this
    · exact Eventually.of_forall fun _ h => absurd h hi
  have hqbend_sup_anc : ∀ᶠ θ in 𝓝[>] (0 : ℝ),
      ∀ (i : Fin m) (hi : 0 < i.val) (isOut : Bool) (k : Fin 6) (a : Anchor m),
      a ≠ .qbendInt i hi isOut k →
      let s := qbendGap i isOut
      let α := pg.mainDirAng ((gridOf m).gapLeft s) + π / 2
      inner ℝ (qDir α θ (qbendSign isOut) (perpAxis i) k.castSucc -
          qDir α θ (qbendSign isOut) (perpAxis i) k.succ)
        (anchorPt pg θ a - anchorPt pg θ (.qbendInt i hi isOut k)) < 0 := by
    rw [eventually_all]; intro i
    by_cases hi : 0 < i.val
    · simp only [hi, forall_true_left]
      rw [eventually_all]; intro isOut; rw [eventually_all]; intro k; rw [eventually_all]; intro a
      by_cases hsame : a = .qbendInt i hi isOut k
      · exact Eventually.of_forall fun _ h => absurd hsame h
      · simp only [ne_eq, hsame, not_false_eq_true, forall_true_left]
        let s := qbendGap i isOut
        let α := pg.mainDirAng ((gridOf m).gapLeft s) + π / 2
        let L := 2 * sin (pg.mainStepAng ((gridOf m).gapLeft s) / 2)
        have hneg := (pg.gapNormal_eq_neg_left2 (m := m) s).2
        have hdir := (pg.gapNormal_eq_neg_left2 (m := m) s).1
        have hLpos : 0 < L := (pg.mainChord_eq (m := m) ((gridOf m).gapLeft s)).2
        have hs2 : qbendSign isOut ^ 2 = 1 := by cases isOut <;> simp [qbendSign]
        have hlt_s := (gridOf m).gapJ_add_one_lt_P s
        have hmn_s : (gridOf m).mainNext ((gridOf m).gapLeft s) = (gridOf m).gapRight s :=
          Fin.ext ((gridOf m).mainNext_val_lt hlt_s)
        have hB : pg.mainPt (m := m) ((gridOf m).gapRight s) = pg.mainPt ((gridOf m).gapLeft s) + L • dir2 α := by
          rw [hdir]; have hc := (pg.mainChord_eq (m := m) ((gridOf m).gapLeft s)).1; rw [hmn_s] at hc
          rw [← hc]; abel
        have hint := qBend_internal_support (A := pg.mainPt ((gridOf m).gapLeft s)) (α := α) (L := L)
          (s := qbendSign isOut) (w := perpAxis i) hLpos hs2 (perp_norm (by omega)) perp_e0 perp_e1
        by_cases hleft : a = .main ((gridOf m).gapLeft s)
        · subst hleft
          filter_upwards [hint] with θ hθ
          have := (hθ k).2 ⟨0, by omega⟩ (by intro h; have := congrArg Fin.val h; simp at this)
          simpa only [anchorPt, qBendPt_zero] using this
        · by_cases hright : a = .main ((gridOf m).gapRight s)
          · subst hright
            filter_upwards [hint] with θ hθ
            have := (hθ k).1
            simpa only [anchorPt, hB] using this
          · by_cases hsameGap : ∃ k2 : Fin 6, a = .qbendInt i hi isOut k2
            · obtain ⟨k2, rfl⟩ := hsameGap
              have hk_ne : k2.succ ≠ k.succ := fun h => hsame (by congr 1; exact Fin.ext (by simpa using congrArg Fin.val h))
              filter_upwards [hint] with θ hθ
              exact (hθ k).2 k2.succ hk_ne
            · have hperp : inner ℝ (pg.gapNormal (m := m) s) (anchorLim pg (.qbendInt i hi isOut k) - pg.mainPt ((gridOf m).gapLeft s)) = 0 := by
                unfold anchorLim; dsimp only [s]; rw [add_sub_cancel_left, inner_smul_right, ← hneg, ← hdir,
                  inner_neg_left, real_inner_comm, dir2_left2, sub_self, sin_zero, neg_zero, mul_zero]
              have hgs := hgap_lim_sup s _ hperp
              have hlim_gap : inner ℝ (pg.gapNormal (m := m) s) (anchorLim pg a - anchorLim pg (.qbendInt i hi isOut k)) < 0 := by
                cases a with
                | main q => exact hgs.2.1 q (fun h => hleft (by rw [h])) (fun h => hright (by rw [h]))
                | lap t l => exact hgs.2.2.1 t l
                | pflipMid t ht' => exact hgs.2.2.2.1 t ht' (Ne.symm (pflip_ne_qbendGap ht' i hi isOut))
                | qbendInt i2 hi2 isOut2 k2 =>
                  apply hgs.2.2.2.2 i2 hi2 isOut2 k2
                  intro heq
                  obtain ⟨rfl, rfl⟩ := qbendGap_inj heq
                  exact hsameGap ⟨k2, rfl⟩
              have hpl : IsPlanar (anchorLim pg a - anchorLim pg (.qbendInt i hi isOut k)) :=
                (anchorLim_isPlanar pg a).sub (anchorLim_isPlanar pg _)
              have hlim_orth : inner ℝ (perpAxis i) (anchorLim pg a - anchorLim pg (.qbendInt i hi isOut k)) = 0 := by
                conv_lhs => rw [hpl]
                rw [inner_add_right, inner_smul_right, inner_smul_right, perp_e0, perp_e1]; ring
              have hlim : inner ℝ (qLimNormal α (qbendSign isOut) (perpAxis i) k)
                  (anchorLim pg a - anchorLim pg (.qbendInt i hi isOut k)) < 0 := by
                unfold qLimNormal
                rw [inner_add_left, real_inner_smul_left, hlim_orth, mul_zero, add_zero, hneg]
                exact hlim_gap
              have ht := (qNormal_limit (α := α) (s := qbendSign isOut) (w := perpAxis i) k).inner (𝕜 := ℝ)
                ((anchorPt_tendsto pg a).sub (anchorPt_tendsto pg (.qbendInt i hi isOut k)))
              filter_upwards [hθ_small, ht.eventually (gt_mem_nhds hlim)] with θ ⟨h0, hlt, _, _, _⟩ hv
              have hsp : 0 < sin θ := sin_pos_of_pos_of_lt_pi h0 (by linarith [pi_pos])
              rw [real_inner_smul_left] at hv
              have := mul_neg_of_pos_of_neg hsp hv
              rwa [← mul_assoc, mul_inv_cancel₀ hsp.ne', one_mul] at this
    · exact Eventually.of_forall fun _ h => absurd h hi
  -- Combine all finitely many `eventually` filters and extract a single `θ_bend`!
  have hall := hθ_small.and (hpflip_out.and (hqbend_out.and (hmain_adj_ne.and (hpflip_adj_ne.and
    (hqbend_adj_ne.and (hmain_sup_0.and (hmain_sup_anc.and (hsite_rad_anc.and (hlap_sup_anc.and
    ((hbase_anc false).and ((hbase_anc true).and (hpflip_sup_0.and (hpflip_sup_anc.and
    (hqbend_sup_0.and hqbend_sup_anc))))))))))))))
  obtain ⟨θ, ⟨hθ0, hθlt, hsin, hcos, hqs⟩, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ := hall.exists
  refine ⟨{
    θ := θ, hθ_pos := hθ0, hθ_lt := hθlt, hsin := hsin, hcos := hcos, hqScale := hqs,
    hpflip_out := h1, hqbend_out := h2, hmain_adj_ne := h3, hpflip_adj_ne := h4, hqbend_adj_ne := h5,
    hmain_sup_0 := h6, hmain_sup_anc := h7,
    hsite_rad_0 := fun s => pg.main_support_zero ((gridOf m).siteIdx s),
    hsite_rad_anc := h8,
    hlap_sup_0 := fun s l => pg.lap_support_zero s l,
    hlap_sup_anc := h9,
    hentry_sup_0 := fun s => by
      have hbo := pg.base_biases_order s
      exact (pg.base_bias_support (m := m) s (b := pg.entryBias s) (by rw [abs_lt]; constructor <;> linarith)).2.2,
    hentry_sup_anc := fun s a ha => by simpa only [Bool.false_eq_true, ↓reduceIte] using h10 s a ha,
    hexit_sup_0 := fun s => by
      have hbo := pg.base_biases_order s
      exact (pg.base_bias_support (m := m) s (b := pg.exitBias s) (by rw [abs_lt]; constructor <;> linarith)).2.2,
    hexit_sup_anc := fun s a ha => by simpa only [↓reduceIte] using h11 s a ha,
    hpflip_sup_0 := h12, hpflip_sup_anc := h13, hqbend_sup_0 := h14, hqbend_sup_anc := h15
  }⟩

end BendSkeleton

end MinkowskiBilliard.V4.Dual
