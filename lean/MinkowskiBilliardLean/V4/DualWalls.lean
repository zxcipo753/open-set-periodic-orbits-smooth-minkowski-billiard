module

public import MinkowskiBilliardLean.V4.DualPolygon

/-! Global billiard polygon `Q0`, reference momentum directions `momDir`, actual chord
    velocities `velDir`, lengths `lenOf`, flat & scaled-switch walls `G`, tangent subspaces `B`,
    and full verification of ALL geometric hypotheses of `build_convex_family` and `ConvexFrame`. -/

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
  activeSlot_mainNext planarSign_mainNext baseFrame frameOf MomDirSpec
  frameOf_ortho frameOf_transport frameOf_switch_align
  qbendGap qbendSign Anchor anchorPt anchorLim anchorLim_isPlanar anchorPt_tendsto
  anchorLim_pflip_eq anchorLim_qbend_eq mainOutDir mainInDir mainOutDir_tendsto
  mainInDir_tendsto anchorAtMain anchorAtLap BendChoice exists_bend_choice

open Real Circular Caps

section GlobalPolygon

variable {m : ℕ} [NeZero m]

/-- Bundled geometric inputs for constructing the global convex billiard polygon and walls. -/
structure PolyInput (pg : PerturbedGrid (gridOf m)) (r : ℝ) where
  bc : BendChoice pg r
  mm : MarkMargin bc
  hmain_out : ∀ p : Fin (gridOf m).P, Outside r (specAxis pg) (pg.mainDir p)
  hlap_out : ∀ (s : Fin (gridOf m).B) (l : Fin (gridOf m).K),
    (∀ idx : SpecIdx m, specSiteLap idx ≠ (s, l)) → Outside r (specAxis pg) (pg.lapDir s l)
  N_lap : Fin (m + 1) × Bool × Fin 7 → ℕ
  w_mark : (Fin (m + 1) × Bool × Fin 7) → Fin (gridOf m).K → E m
  mr : ∀ t, MarkRealization pg (markSite t.1 t.2.1 t.2.2) (N_lap t) (w_mark t) mm.δ
  c_sw : ℝ
  hc_sw : 0 < c_sw

namespace PolyInput

variable {pg : PerturbedGrid (gridOf m)} {r : ℝ} (pi : PolyInput pg r)

/-! ### 1. Core Definitions: `Q0`, `momDir`, `velDir`, `lenOf`, `anchorOf` -/

def Q0 (v : Vert m pi.N_lap) : E m :=
  match mainRole v.1 with
  | .mark i b a =>
    let t := (i, b, a)
    let s := markSite i b a
    if v.2.val = 0 then (pi.mr t).Cin
    else if v.2.val = pi.N_lap t * (gridOf m).K then (pi.mr t).Cout
    else (pg.toLapGeom (m := m) s).hitPt (pi.w_mark t) (pi.mr t).h0
      ((pi.mr t).u (v.2.val / (gridOf m).K)) (v.2.val % (gridOf m).K)
  | .pflip s =>
    if v.2.val = 0 then pg.mainPt v.1
    else
      let p := (gridOf m).gapLeft s
      pFlipMid (pg.mainPt p) (pg.mainDirAng p + π / 2)
        (2 * sin (pg.mainStepAng p / 2)) pi.bc.θ
  | .qbend i _ isOut =>
    let s := qbendGap i isOut
    let p := (gridOf m).gapLeft s
    if h7 : v.2.val < 7 then
      qBendPt (pg.mainPt p) (pg.mainDirAng p + π / 2)
        (2 * sin (pg.mainStepAng p / 2)) pi.bc.θ (qbendSign isOut) (perpAxis i) ⟨v.2.val, h7⟩
    else pg.mainPt v.1
  | .sw _ _ => pg.mainPt v.1
  | .plain => pg.mainPt v.1

def momDir (v : Vert m pi.N_lap) : E m :=
  match mainRole v.1 with
  | .mark i b a =>
    let t := (i, b, a)
    if v.2.val = pi.N_lap t * (gridOf m).K then (pi.mr t).dirOut
    else pg.lapDir (markSite i b a)
      ⟨v.2.val % (gridOf m).K, Nat.mod_lt _ (by have := (gridOf m).K_ge; omega)⟩
  | .pflip s =>
    let p := (gridOf m).gapLeft s
    pFlipDir (pg.mainDirAng p + π / 2) pi.bc.θ ⟨v.2.val % 2, Nat.mod_lt _ (by omega)⟩
  | .qbend i _ isOut =>
    let s := qbendGap i isOut
    let p := (gridOf m).gapLeft s
    qDir (pg.mainDirAng p + π / 2) pi.bc.θ (qbendSign isOut) (perpAxis i)
      ⟨v.2.val % 7, Nat.mod_lt _ (by omega)⟩
  | .sw _ _ => pg.mainDir v.1
  | .plain =>
    match mainRole ((gridOf m).mainNext v.1) with
    | .mark i b a => (pi.mr (i, b, a)).dirIn
    | _ => pg.mainDir v.1

def velDir (v : Vert m pi.N_lap) : E m :=
  match mainRole v.1 with
  | .mark i b a =>
    let t := (i, b, a)
    if v.2.val = pi.N_lap t * (gridOf m).K then (pi.mr t).dirOut
    else pi.w_mark t ⟨v.2.val % (gridOf m).K, Nat.mod_lt _ (by have := (gridOf m).K_ge; omega)⟩
  | _ => pi.momDir v

def lenOf (v : Vert m pi.N_lap) : ℝ :=
  match mainRole v.1 with
  | .mark i b a =>
    let t := (i, b, a)
    if v.2.val = pi.N_lap t * (gridOf m).K then (pi.mr t).lenOut
    else (pi.mr t).lapEdgeLen v.2.val
  | .pflip s =>
    pFlipLen (2 * sin (pg.mainStepAng ((gridOf m).gapLeft s) / 2)) pi.bc.θ
  | .qbend i _ isOut =>
    qBendLen (2 * sin (pg.mainStepAng ((gridOf m).gapLeft (qbendGap i isOut)) / 2)) pi.bc.θ
      ⟨v.2.val % 7, Nat.mod_lt _ (by omega)⟩
  | .sw _ _ => 2 * sin (pg.mainStepAng v.1 / 2)
  | .plain =>
    match mainRole ((gridOf m).mainNext v.1) with
    | .mark i b a => (pi.mr (i, b, a)).lenIn
    | _ => 2 * sin (pg.mainStepAng v.1 / 2)

def anchorOf (v : Vert m pi.N_lap) : Anchor m :=
  match mainRole v.1 with
  | .mark i b a =>
    let t := (i, b, a)
    if v.2.val = 0 ∨ v.2.val = pi.N_lap t * (gridOf m).K then .main v.1
    else .lap (markSite i b a) ⟨v.2.val % (gridOf m).K, Nat.mod_lt _ (by have := (gridOf m).K_ge; omega)⟩
  | .pflip s =>
    if h : v.2.val ≠ 0 ∧ mainRole ((gridOf m).gapLeft s) = .pflip s then .pflipMid s h.2
    else .main v.1
  | .qbend i hi isOut =>
    if h : 0 < v.2.val ∧ v.2.val < 7 then .qbendInt i hi isOut ⟨v.2.val - 1, by omega⟩
    else .main v.1
  | .sw _ _ => .main v.1
  | .plain => .main v.1

/-! ### 2. Structural Neighbor Lemmas for `mainRole` -/

omit [NeZero m] in
private theorem mainPrev_mainNext (p : Fin (gridOf m).P) :
    (gridOf m).mainPrev ((gridOf m).mainNext p) = p := by
  apply Fin.ext
  have hP := (gridOf m).P_ge
  have hlt := p.isLt
  by_cases hp : p.val + 1 < (gridOf m).P
  · have h1 := (gridOf m).mainNext_val_lt hp
    rw [(gridOf m).mainPrev_val_pos (by omega), h1]; omega
  · have h1 := (gridOf m).mainNext_val_last (i := p) (by omega)
    rw [(gridOf m).mainPrev_val_zero h1]; omega

omit [NeZero m] in
private theorem mod_of_mark {p : Fin (gridOf m).P} {i : Fin (m + 1)} {b : Bool} {a : Fin 7}
    (hr : mainRole p = .mark i b a) :
    p = (gridOf m).siteIdx (markSite i b a) ∧
    0 < p.val ∧ p.val % (gridOf m).M = 0 ∧
    ((gridOf m).mainPrev p).val % (gridOf m).M = (gridOf m).M - 1 ∧
    ((gridOf m).mainNext p).val % (gridOf m).M = 1 := by
  have hp : p = (gridOf m).siteIdx (markSite i b a) := (mainRole_eq_mark_iff p i b a).mp hr
  have hM := (gridOf m).M_ge
  have hMp := (gridOf m).M_pos
  have hBM := (gridOf m).P_sub_two_ge_BM
  have hs_pos : 0 < (markSite i b a).val := by
    unfold markSite; cases b <;> (simp only [↓reduceIte, Bool.false_eq_true]; omega)
  have hsM : (markSite i b a).val * (gridOf m).M < (gridOf m).B * (gridOf m).M :=
    Nat.mul_lt_mul_of_pos_right (markSite i b a).isLt hMp
  have hpval : p.val = (markSite i b a).val * (gridOf m).M := by rw [hp]; rfl
  have hppos : 0 < p.val := by rw [hpval]; exact Nat.mul_pos hs_pos hMp
  have hprev : ((gridOf m).mainPrev p).val = p.val - 1 := (gridOf m).mainPrev_val_pos hppos
  have hnext : ((gridOf m).mainNext p).val = p.val + 1 :=
    (gridOf m).mainNext_val_lt (by rw [hpval]; omega)
  have hheq : (markSite i b a).val * (gridOf m).M - 1 =
      ((gridOf m).M - 1) + ((markSite i b a).val - 1) * (gridOf m).M := by
    have : ((markSite i b a).val - 1 + 1) * (gridOf m).M = (markSite i b a).val * (gridOf m).M := by
      rw [Nat.sub_add_cancel hs_pos]
    rw [add_mul, one_mul] at this; omega
  refine ⟨hp, hppos, by rw [hpval, Nat.mul_mod_left], ?_, ?_⟩
  · rw [hprev, hpval, hheq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
  · rw [hnext, hpval, Nat.mul_comm, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt (by omega)]

omit [NeZero m] in
private theorem role_prev_of_mark {p : Fin (gridOf m).P} {i : Fin (m + 1)} {b : Bool} {a : Fin 7}
    (hr : mainRole p = .mark i b a) :
    mainRole ((gridOf m).mainPrev p) = .plain ∧
    mainRole ((gridOf m).mainPrev ((gridOf m).mainPrev p)) = .plain ∧
    mainRole ((gridOf m).mainNext p) = .plain ∧
    (∀ i' b' a', mainRole ((gridOf m).mainNext ((gridOf m).mainNext p)) ≠ .mark i' b' a') := by
  obtain ⟨hp, hppos, _, hmodP, hmodN⟩ := mod_of_mark hr
  have hM := (gridOf m).M_ge
  have hMp := (gridOf m).M_pos
  have hBM := (gridOf m).P_sub_two_ge_BM
  have hs_pos : 0 < (markSite i b a).val := by
    unfold markSite; cases b <;> (simp only [↓reduceIte, Bool.false_eq_true]; omega)
  have hsM : (markSite i b a).val * (gridOf m).M < (gridOf m).B * (gridOf m).M :=
    Nat.mul_lt_mul_of_pos_right (markSite i b a).isLt hMp
  have hpval : p.val = (markSite i b a).val * (gridOf m).M := by rw [hp]; rfl
  have hprev1 : ((gridOf m).mainPrev p).val = p.val - 1 := (gridOf m).mainPrev_val_pos hppos
  have hpos1 : 0 < ((gridOf m).mainPrev p).val := by
    rw [hprev1, hpval]; have : 1 * (gridOf m).M ≤ (markSite i b a).val * (gridOf m).M :=
      Nat.mul_le_mul_right _ hs_pos; omega
  have hprev2 : ((gridOf m).mainPrev ((gridOf m).mainPrev p)).val = p.val - 2 := by
    rw [(gridOf m).mainPrev_val_pos hpos1, hprev1]; omega
  have hheq2 : (markSite i b a).val * (gridOf m).M - 2 =
      ((gridOf m).M - 2) + ((markSite i b a).val - 1) * (gridOf m).M := by
    have : ((markSite i b a).val - 1 + 1) * (gridOf m).M = (markSite i b a).val * (gridOf m).M := by
      rw [Nat.sub_add_cancel hs_pos]
    rw [add_mul, one_mul] at this; omega
  have hmodPP : ((gridOf m).mainPrev ((gridOf m).mainPrev p)).val % (gridOf m).M = (gridOf m).M - 2 := by
    rw [hprev2, hpval, hheq2, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
  have hnext1 : ((gridOf m).mainNext p).val = p.val + 1 := (gridOf m).mainNext_val_lt (by rw [hpval]; omega)
  have hnext2 : ((gridOf m).mainNext ((gridOf m).mainNext p)).val = p.val + 2 := by
    rw [(gridOf m).mainNext_val_lt (by rw [hnext1, hpval]; omega), hnext1]
  have hmodNN : ((gridOf m).mainNext ((gridOf m).mainNext p)).val % (gridOf m).M = 2 := by
    rw [hnext2, hpval, Nat.mul_comm, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  refine ⟨mainRole_plain_of_mod_ne _ (by omega) (by omega),
    mainRole_plain_of_mod_ne _ (by omega) (by omega),
    mainRole_plain_of_mod_ne _ (by omega) (by omega), ?_⟩
  intro i' b' a' hmk
  have h0 := (mod_of_mark hmk).2.2.1
  omega

omit [NeZero m] in
private theorem mod_of_nonplain {p : Fin (gridOf m).P} (h : mainRole p ≠ .plain) :
    p.val % (gridOf m).M = 0 ∨ p.val % (gridOf m).M = (gridOf m).M / 2 := by
  by_contra hc; push Not at hc
  exact h (mainRole_plain_of_mod_ne p hc.1 hc.2)

omit [NeZero m] in
private theorem next_not_mark_of_nonplain {p : Fin (gridOf m).P} (h : mainRole p ≠ .plain)
    (i : Fin (m + 1)) (b : Bool) (a : Fin 7) :
    mainRole ((gridOf m).mainNext p) ≠ .mark i b a := by
  intro hm
  have hp := (role_prev_of_mark hm).1
  rw [mainPrev_mainNext] at hp
  exact h hp

omit [NeZero m] in
private theorem prev_plain_of_sw (i : Fin (m + 1)) (b : Bool) :
    let p := (gridOf m).siteIdx (swSite i b)
    mainRole ((gridOf m).mainPrev p) = .plain ∧
    mainRole ((gridOf m).mainNext ((gridOf m).mainPrev p)) = .sw i b := by
  intro p
  have hM := (gridOf m).M_ge
  have hMp := (gridOf m).M_pos
  have hs_pos : 0 < (swSite i b).val := by
    unfold swSite; cases b <;> (simp only [↓reduceIte, Bool.false_eq_true]; omega)
  have hpval : p.val = (swSite i b).val * (gridOf m).M := rfl
  have hppos : 0 < p.val := by rw [hpval]; exact Nat.mul_pos hs_pos hMp
  have hprev : ((gridOf m).mainPrev p).val = p.val - 1 := (gridOf m).mainPrev_val_pos hppos
  have hheq : (swSite i b).val * (gridOf m).M - 1 =
      ((gridOf m).M - 1) + ((swSite i b).val - 1) * (gridOf m).M := by
    have : ((swSite i b).val - 1 + 1) * (gridOf m).M = (swSite i b).val * (gridOf m).M := by
      rw [Nat.sub_add_cancel hs_pos]
    rw [add_mul, one_mul] at this; omega
  have hmod : ((gridOf m).mainPrev p).val % (gridOf m).M = (gridOf m).M - 1 := by
    rw [hprev, hpval, hheq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
  refine ⟨mainRole_plain_of_mod_ne _ (by omega) (by omega), ?_⟩
  rw [(gridOf m).mainNext_mainPrev p]
  exact mainRole_swSite i b

/-! ### 3. Closeness to Anchors, `MomDirSpec`, Chords, `Outside r`, Switch Alignment -/

theorem Q0_close_anchor (v : Vert m pi.N_lap) :
    ‖pi.Q0 v - anchorPt pg pi.bc.θ (pi.anchorOf v)‖ < pi.mm.δ := by
  have hK := (gridOf m).K_ge
  unfold Q0 anchorOf
  cases hr : mainRole v.1 with
  | mark i b a =>
    dsimp only
    have hsc : slotCount pi.N_lap v.1 = pi.N_lap (i, b, a) * (gridOf m).K + 1 := by unfold slotCount; rw [hr]
    have hvle : v.2.val ≤ pi.N_lap (i, b, a) * (gridOf m).K := by have := v.2.isLt; omega
    have hp : v.1 = (gridOf m).siteIdx (markSite i b a) := (mainRole_eq_mark_iff v.1 i b a).mp hr
    by_cases h0 : v.2.val = 0
    · rw [ite_eq_left h0, ite_eq_left (Or.inl h0)]
      simpa only [anchorPt, hp, MarkRealization.Cin] using (pi.mr (i, b, a)).hCin_close
    · by_cases hN : v.2.val = pi.N_lap (i, b, a) * (gridOf m).K
      · rw [ite_eq_right h0, ite_eq_left hN, ite_eq_left (Or.inr hN)]
        simpa only [anchorPt, hp, MarkRealization.Cout] using (pi.mr (i, b, a)).hCout_close
      · rw [ite_eq_right h0, ite_eq_right hN, ite_eq_right (by tauto)]
        have hlt : v.2.val < pi.N_lap (i, b, a) * (gridOf m).K := by omega
        have hr_lt : v.2.val / (gridOf m).K < pi.N_lap (i, b, a) :=
          Nat.div_lt_of_lt_mul (by rwa [mul_comm])
        have hm_lt : v.2.val % (gridOf m).K < (gridOf m).K := Nat.mod_lt _ (by omega)
        have hclose := (pi.mr (i, b, a)).hhit_close (v.2.val / (gridOf m).K) hr_lt
          (v.2.val % (gridOf m).K) hm_lt
        have hidx : (pg.toLapGeom (m := m) (markSite i b a)).idx (v.2.val % (gridOf m).K) =
            ⟨v.2.val % (gridOf m).K, by change v.2.val % (gridOf m).K < (gridOf m).K; exact hm_lt⟩ := by
          apply Fin.ext; change (v.2.val % (gridOf m).K) % (gridOf m).K = v.2.val % (gridOf m).K
          exact Nat.mod_eq_of_lt hm_lt
        rw [hidx] at hclose
        exact hclose
  | pflip s =>
    dsimp only
    have hs' : mainRole ((gridOf m).gapLeft s) = .pflip s := by
      have hp := ((mainRole_pflip_iff v.1 s).mp hr).1; rwa [← hp]
    by_cases h0 : v.2.val = 0
    · rw [ite_eq_left h0, dite_eq_right (by tauto)]; simp [anchorPt, pi.mm.hδ_pos]
    · rw [ite_eq_right h0, dite_eq_left ⟨h0, hs'⟩]; simp [anchorPt, pi.mm.hδ_pos]
  | qbend i hi isOut =>
    dsimp only
    have hsc : slotCount pi.N_lap v.1 = 7 := by unfold slotCount; rw [hr]
    have hv7 : v.2.val < 7 := hsc ▸ v.2.isLt
    rw [dite_eq_left hv7]
    by_cases h0 : v.2.val = 0
    · rw [dite_eq_right (by omega)]
      have hp : v.1 = (gridOf m).gapLeft (qbendGap i isOut) := (mainRole_qbend_iff v.1 i hi isOut).mp hr
      have hfin : (⟨v.2.val, hv7⟩ : Fin 7) = ⟨0, by omega⟩ := Fin.ext h0
      rw [hfin, qBendPt_zero, hp]; simp [anchorPt, pi.mm.hδ_pos]
    · rw [dite_eq_left ⟨by omega, hv7⟩]
      have hfin : (⟨v.2.val, hv7⟩ : Fin 7) = (⟨v.2.val - 1, by omega⟩ : Fin 6).succ :=
        Fin.ext (by simp; omega)
      rw [hfin]; simp [anchorPt, pi.mm.hδ_pos]
  | sw _ _ => dsimp only; simp [anchorPt, pi.mm.hδ_pos]
  | plain => dsimp only; simp [anchorPt, pi.mm.hδ_pos]

/-- Exact formula for `momDir ((stepPerm pi.N_lap).symm v)` at every `v : Vert m pi.N_lap`. -/
theorem stepPerm_symm_eq (v : Vert m pi.N_lap) :
    (stepPerm pi.N_lap).symm v =
      if h : 0 < v.2.val then ⟨v.1, ⟨v.2.val - 1, by have := v.2.isLt; omega⟩⟩
      else ⟨(gridOf m).mainPrev v.1, ⟨slotCount pi.N_lap ((gridOf m).mainPrev v.1) - 1,
        by have := slotCount_pos pi.N_lap ((gridOf m).mainPrev v.1); omega⟩⟩ := rfl

theorem momDir_unit (v : Vert m pi.N_lap) : inner ℝ (pi.momDir v) (pi.momDir v) = 1 := by
  have hK := (gridOf m).K_ge
  unfold momDir
  cases hr : mainRole v.1 with
  | mark i b a =>
    dsimp only
    by_cases hN : v.2.val = pi.N_lap (i, b, a) * (gridOf m).K
    · rw [ite_eq_left hN]
      have hne := pi.mm.hchord_out_ne (markSite i b a) (pi.mr (i, b, a)).Cout (pi.mr (i, b, a)).hCout_close
      exact (unitChord_self_eq hne).2.2
    · rw [ite_eq_right hN]; exact left2_norm_sq _
  | pflip s =>
    dsimp only; unfold pFlipDir; split_ifs <;> exact dir2_norm_sq _
  | qbend i hi isOut =>
    dsimp only
    have hs2 : qbendSign isOut ^ 2 = 1 := by cases isOut <;> simp [qbendSign]
    exact qDir_unit hs2 (perp_norm (by omega)) perp_e0 perp_e1 _
  | sw _ _ => dsimp only; exact left2_norm_sq _
  | plain =>
    dsimp only
    cases hrn : mainRole ((gridOf m).mainNext v.1) with
    | mark i b a =>
      have hne := pi.mm.hchord_in_ne (markSite i b a) (pi.mr (i, b, a)).Cin (pi.mr (i, b, a)).hCin_close
      exact (unitChord_self_eq hne).2.2
    | _ => exact left2_norm_sq _

theorem momDir_planar (v : Vert m pi.N_lap)
    (h : ∀ i hi isOut, mainRole v.1 ≠ .qbend i hi isOut) : IsPlanar (pi.momDir v) := by
  unfold momDir
  cases hr : mainRole v.1 with
  | qbend i hi isOut => exact absurd hr (h i hi isOut)
  | mark i b a =>
    dsimp only
    by_cases hN : v.2.val = pi.N_lap (i, b, a) * (gridOf m).K
    · rw [ite_eq_left hN]
      exact unitChord_isPlanar (pi.mr (i, b, a)).Cout_isPlanar (IsPlanar.of_dir2 _)
    · rw [ite_eq_right hN]; exact IsPlanar.of_left2 _
  | pflip s =>
    dsimp only; unfold pFlipDir; split_ifs <;> exact IsPlanar.of_dir2 _
  | sw _ _ => dsimp only; exact IsPlanar.of_left2 _
  | plain =>
    dsimp only
    cases hrn : mainRole ((gridOf m).mainNext v.1) with
    | mark i b a =>
      exact unitChord_isPlanar (IsPlanar.of_dir2 _) (pi.mr (i, b, a)).Cin_isPlanar
    | _ => exact IsPlanar.of_left2 _

set_option maxRecDepth 4096 in
theorem momDir_step_ne (v : Vert m pi.N_lap) :
    pi.momDir v ≠ pi.momDir (stepPerm pi.N_lap v) := by
  have hK := (gridOf m).K_ge
  let w := stepPerm pi.N_lap v
  by_cases hstay : v.2.val + 1 < slotCount pi.N_lap v.1
  · have hw_eq : w = ⟨v.1, ⟨v.2.val + 1, hstay⟩⟩ := by
      change stepFun pi.N_lap v = _; unfold stepFun; rw [dite_eq_left hstay]
    cases hr : mainRole v.1 with
    | mark i b a =>
      have hsc : slotCount pi.N_lap v.1 = pi.N_lap (i, b, a) * (gridOf m).K + 1 := by unfold slotCount; rw [hr]
      have hvlt : v.2.val < pi.N_lap (i, b, a) * (gridOf m).K := by omega
      have hmv : pi.momDir v = pg.lapDir (markSite i b a) ⟨v.2.val % (gridOf m).K, Nat.mod_lt _ (by omega)⟩ := by
        unfold momDir; rw [hr]; dsimp only; rw [ite_eq_right (by omega)]
      by_cases hlast : v.2.val + 1 = pi.N_lap (i, b, a) * (gridOf m).K
      · have hmw : pi.momDir w = (pi.mr (i, b, a)).dirOut := by
          rw [hw_eq]; unfold momDir; dsimp only; rw [hr]; dsimp only; rw [ite_eq_left hlast]
        have hmod : v.2.val % (gridOf m).K = (gridOf m).K - 1 := by
          have hN := (pi.mr (i, b, a)).hN
          have heq : v.2.val = ((gridOf m).K - 1) + (pi.N_lap (i, b, a) - 1) * (gridOf m).K := by
            have : (pi.N_lap (i, b, a) - 1 + 1) * (gridOf m).K = pi.N_lap (i, b, a) * (gridOf m).K := by
              rw [Nat.sub_add_cancel hN]
            rw [add_mul, one_mul] at this; omega
          rw [heq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
        rw [hmv, hmw, show (⟨v.2.val % (gridOf m).K, Nat.mod_lt _ (by omega)⟩ : Fin (gridOf m).K) =
            ⟨(gridOf m).K - 1, by omega⟩ from Fin.ext hmod]
        exact Ne.symm (pi.mm.hdir_out_adj (markSite i b a) (pi.mr (i, b, a)).Cout (pi.mr (i, b, a)).hCout_close).1
      · have hmw : pi.momDir w = pg.lapDir (markSite i b a)
            ⟨(v.2.val + 1) % (gridOf m).K, Nat.mod_lt _ (by omega)⟩ := by
          rw [hw_eq]; unfold momDir; dsimp only; rw [hr]; dsimp only; rw [ite_eq_right hlast]
        rw [hmv, hmw]
        have hne_l : (⟨v.2.val % (gridOf m).K, Nat.mod_lt _ (by omega)⟩ : Fin (gridOf m).K) ≠
            ⟨(v.2.val + 1) % (gridOf m).K, Nat.mod_lt _ (by omega)⟩ := by
          intro h; have := congrArg Fin.val h; dsimp only at this
          have hltK := Nat.mod_lt v.2.val (by omega : 0 < (gridOf m).K)
          by_cases hm : v.2.val % (gridOf m).K + 1 < (gridOf m).K
          · rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < (gridOf m).K), Nat.mod_eq_of_lt hm] at this; omega
          · have heq : v.2.val % (gridOf m).K = (gridOf m).K - 1 := by omega
            rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < (gridOf m).K), heq,
                Nat.sub_add_cancel (by omega), Nat.mod_self] at this; omega
        exact ((pg.nonparallel_all (m := m)).2.2 _ _ _ _ (by intro h; exact hne_l (congrArg Prod.snd h))).1
    | pflip s =>
      have hsc : slotCount pi.N_lap v.1 = 2 := by unfold slotCount; rw [hr]
      have hv0 : v.2.val = 0 := by omega
      have hmv : pi.momDir v = pFlipDir (pg.mainDirAng ((gridOf m).gapLeft s) + π / 2) pi.bc.θ 0 := by
        unfold momDir; rw [hr]; dsimp only; congr 1; exact Fin.ext (by dsimp only; rw [hv0]; rfl)
      have hmw : pi.momDir w = pFlipDir (pg.mainDirAng ((gridOf m).gapLeft s) + π / 2) pi.bc.θ 1 := by
        rw [hw_eq]; unfold momDir; dsimp only; rw [hr]; dsimp only; congr 1; exact Fin.ext (by dsimp only; rw [hv0]; rfl)
      rw [hmv, hmw]; exact pi.bc.hpflip_adj_ne s
    | qbend i hi isOut =>
      have hsc : slotCount pi.N_lap v.1 = 7 := by unfold slotCount; rw [hr]
      have hv6 : v.2.val < 6 := by omega
      let k : Fin 6 := ⟨v.2.val, hv6⟩
      have hmv : pi.momDir v = qDir (pg.mainDirAng ((gridOf m).gapLeft (qbendGap i isOut)) + π / 2)
          pi.bc.θ (qbendSign isOut) (perpAxis i) k.castSucc := by
        unfold momDir; rw [hr]; dsimp only; congr 1; exact Fin.ext (Nat.mod_eq_of_lt (by omega))
      have hmw : pi.momDir w = qDir (pg.mainDirAng ((gridOf m).gapLeft (qbendGap i isOut)) + π / 2)
          pi.bc.θ (qbendSign isOut) (perpAxis i) k.succ := by
        rw [hw_eq]; unfold momDir; dsimp only; rw [hr]; dsimp only
        congr 1; exact Fin.ext (Nat.mod_eq_of_lt (by omega))
      rw [hmv, hmw]; exact pi.bc.hqbend_adj_ne i hi isOut k
    | sw _ _ =>
      have hsc : slotCount pi.N_lap v.1 = 1 := by unfold slotCount; rw [hr]
      omega
    | plain =>
      have hsc : slotCount pi.N_lap v.1 = 1 := by unfold slotCount; rw [hr]
      omega
  · have hw_eq : w = ⟨(gridOf m).mainNext v.1, ⟨0, slotCount_pos pi.N_lap _⟩⟩ := by
      change stepFun pi.N_lap v = _; unfold stepFun; rw [dite_eq_right hstay]
    have hprev_w : (gridOf m).mainPrev ((gridOf m).mainNext v.1) = v.1 := mainPrev_mainNext v.1
    -- Case split on whether v.1 or mainNext v.1 is a mark!
    cases hr : mainRole v.1 with
    | mark i b a =>
      have hsc : slotCount pi.N_lap v.1 = pi.N_lap (i, b, a) * (gridOf m).K + 1 := by unfold slotCount; rw [hr]
      have hvN : v.2.val = pi.N_lap (i, b, a) * (gridOf m).K := by have := v.2.isLt; omega
      have hmv : pi.momDir v = (pi.mr (i, b, a)).dirOut := by
        unfold momDir; rw [hr]; dsimp only; rw [ite_eq_left hvN]
      have hnr := role_prev_of_mark hr
      have hmw : pi.momDir w = pg.mainDir ((gridOf m).mainNext v.1) := by
        rw [hw_eq]; unfold momDir; dsimp only; rw [hnr.2.2.1]; dsimp only
        cases hrnn : mainRole ((gridOf m).mainNext ((gridOf m).mainNext v.1)) with
        | mark i' b' a' => exact absurd hrnn (hnr.2.2.2 i' b' a')
        | _ => rfl
      rw [hmv, hmw, (mainRole_eq_mark_iff v.1 i b a).mp hr]
      exact (pi.mm.hdir_out_adj (markSite i b a) (pi.mr (i, b, a)).Cout (pi.mr (i, b, a)).hCout_close).2
    | plain =>
      cases hrn : mainRole ((gridOf m).mainNext v.1) with
      | mark i b a =>
        have hmv : pi.momDir v = (pi.mr (i, b, a)).dirIn := by
          unfold momDir; rw [hr]; dsimp only; rw [hrn]
        have hN := (pi.mr (i, b, a)).hN
        have hmw : pi.momDir w = pg.lapDir (markSite i b a) ⟨0, by omega⟩ := by
          rw [hw_eq]; unfold momDir; dsimp only; rw [hrn]; dsimp only
          rw [ite_eq_right (by have : 0 < pi.N_lap (i, b, a) * (gridOf m).K := Nat.mul_pos (by omega) (by omega); omega)]
          rfl
        rw [hmv, hmw]
        exact (pi.mm.hdir_in_adj (markSite i b a) (pi.mr (i, b, a)).Cin (pi.mr (i, b, a)).hCin_close).2
      | _ =>
        have hmv : pi.momDir v = mainInDir pg pi.bc.θ ((gridOf m).mainNext v.1) := by
          unfold momDir mainInDir; dsimp only; rw [hprev_w, hr]; dsimp only; rw [hrn]
        cases hrnn : mainRole ((gridOf m).mainNext ((gridOf m).mainNext v.1)) with
        | mark i' b' a' =>
          have hnext_plain : mainRole ((gridOf m).mainNext v.1) = .plain := by
            have := (role_prev_of_mark hrnn).1; rwa [mainPrev_mainNext] at this
          have hmw : pi.momDir w = (pi.mr (i', b', a')).dirIn := by
            rw [hw_eq]; unfold momDir; dsimp only; rw [hnext_plain]; dsimp only; rw [hrnn]
          have hmv' : pi.momDir v = pg.mainDir v.1 := by unfold momDir; rw [hr]; dsimp only; rw [hrn]
          have hp_eq : v.1 = (gridOf m).mainPrev ((gridOf m).mainPrev ((gridOf m).siteIdx (markSite i' b' a'))) := by
            have h1 := (mainRole_eq_mark_iff _ i' b' a').mp hrnn
            rw [← h1, mainPrev_mainNext, mainPrev_mainNext]
          rw [hmv', hmw, hp_eq]
          exact Ne.symm (pi.mm.hdir_in_adj (markSite i' b' a') (pi.mr (i', b', a')).Cin (pi.mr (i', b', a')).hCin_close).1
        | _ =>
          have hmw : pi.momDir w = mainOutDir pg pi.bc.θ ((gridOf m).mainNext v.1) := by
            rw [hw_eq]; unfold momDir mainOutDir; dsimp only; rw [hrn]
            all_goals (dsimp only; first | rw [hrnn] | congr 1)
          rw [hmv, hmw]; exact pi.bc.hmain_adj_ne ((gridOf m).mainNext v.1)
    | pflip s =>
      have hsc : slotCount pi.N_lap v.1 = 2 := by unfold slotCount; rw [hr]
      have hv1 : v.2.val = 1 := by have := v.2.isLt; omega
      have hmv : pi.momDir v = mainInDir pg pi.bc.θ ((gridOf m).mainNext v.1) := by
        unfold momDir mainInDir; dsimp only; rw [hprev_w, hr]; dsimp only; congr 1; exact Fin.ext (by dsimp only; rw [hv1]; rfl)
      have hnotm : ∀ i b a, mainRole ((gridOf m).mainNext v.1) ≠ .mark i b a :=
        next_not_mark_of_nonplain (by rw [hr]; intro h; cases h)
      have hnotmm : ∀ i b a, mainRole ((gridOf m).mainNext ((gridOf m).mainNext v.1)) ≠ .mark i b a := by
        intro i b a hmk
        have hpp := (role_prev_of_mark hmk).2.1
        rw [mainPrev_mainNext, mainPrev_mainNext, hr] at hpp; cases hpp
      have hmw : pi.momDir w = mainOutDir pg pi.bc.θ ((gridOf m).mainNext v.1) := by
        rw [hw_eq]; unfold momDir mainOutDir; dsimp only
        cases hrn : mainRole ((gridOf m).mainNext v.1) with
        | mark i b a => exact absurd hrn (hnotm i b a)
        | plain =>
          dsimp only
          cases hrnn : mainRole ((gridOf m).mainNext ((gridOf m).mainNext v.1)) with
          | mark i b a => exact absurd hrnn (hnotmm i b a)
          | _ => rfl
        | _ => rfl
      rw [hmv, hmw]; exact pi.bc.hmain_adj_ne ((gridOf m).mainNext v.1)
    | qbend i hi isOut =>
      have hsc : slotCount pi.N_lap v.1 = 7 := by unfold slotCount; rw [hr]
      have hv6 : v.2.val = 6 := by have := v.2.isLt; omega
      have hmv : pi.momDir v = mainInDir pg pi.bc.θ ((gridOf m).mainNext v.1) := by
        unfold momDir mainInDir; dsimp only; rw [hprev_w, hr]; dsimp only; congr 1; exact Fin.ext (by dsimp only; rw [hv6]; rfl)
      have hnotm : ∀ i' b' a', mainRole ((gridOf m).mainNext v.1) ≠ .mark i' b' a' :=
        next_not_mark_of_nonplain (by rw [hr]; intro h; cases h)
      have hnotmm : ∀ i' b' a', mainRole ((gridOf m).mainNext ((gridOf m).mainNext v.1)) ≠ .mark i' b' a' := by
        intro i' b' a' hmk
        have hpp := (role_prev_of_mark hmk).2.1
        rw [mainPrev_mainNext, mainPrev_mainNext, hr] at hpp; cases hpp
      have hmw : pi.momDir w = mainOutDir pg pi.bc.θ ((gridOf m).mainNext v.1) := by
        rw [hw_eq]; unfold momDir mainOutDir; dsimp only
        cases hrn : mainRole ((gridOf m).mainNext v.1) with
        | mark i' b' a' => exact absurd hrn (hnotm i' b' a')
        | plain =>
          dsimp only
          cases hrnn : mainRole ((gridOf m).mainNext ((gridOf m).mainNext v.1)) with
          | mark i' b' a' => exact absurd hrnn (hnotmm i' b' a')
          | _ => rfl
        | _ => rfl
      rw [hmv, hmw]; exact pi.bc.hmain_adj_ne ((gridOf m).mainNext v.1)
    | sw i b =>
      have hmv : pi.momDir v = mainInDir pg pi.bc.θ ((gridOf m).mainNext v.1) := by
        unfold momDir mainInDir; dsimp only; rw [hprev_w, hr]
      have hnotm : ∀ i' b' a', mainRole ((gridOf m).mainNext v.1) ≠ .mark i' b' a' :=
        next_not_mark_of_nonplain (by rw [hr]; intro h; cases h)
      have hnotmm : ∀ i' b' a', mainRole ((gridOf m).mainNext ((gridOf m).mainNext v.1)) ≠ .mark i' b' a' := by
        intro i' b' a' hmk
        have hpp := (role_prev_of_mark hmk).2.1
        rw [mainPrev_mainNext, mainPrev_mainNext, hr] at hpp; cases hpp
      have hmw : pi.momDir w = mainOutDir pg pi.bc.θ ((gridOf m).mainNext v.1) := by
        rw [hw_eq]; unfold momDir mainOutDir; dsimp only
        cases hrn : mainRole ((gridOf m).mainNext v.1) with
        | mark i' b' a' => exact absurd hrn (hnotm i' b' a')
        | plain =>
          dsimp only
          cases hrnn : mainRole ((gridOf m).mainNext ((gridOf m).mainNext v.1)) with
          | mark i' b' a' => exact absurd hrnn (hnotmm i' b' a')
          | _ => rfl
        | _ => rfl
      rw [hmv, hmw]; exact pi.bc.hmain_adj_ne ((gridOf m).mainNext v.1)

theorem momDirSpec : MomDirSpec pg pi.bc.θ pi.momDir where
  hsin := pi.bc.hsin
  hunit := pi.momDir_unit
  hne := pi.momDir_step_ne
  hplanar := pi.momDir_planar
  hqbend := fun v i hi isOut hr hv7 => by
    unfold momDir; rw [hr]; dsimp only
    congr 1; exact Fin.ext (Nat.mod_eq_of_lt hv7)

theorem switch_dirs (i : Fin (m + 1)) (b : Bool) :
    let v_sw : Vert m pi.N_lap := ⟨(gridOf m).siteIdx (swSite i b), ⟨0, slotCount_pos pi.N_lap _⟩⟩
    pi.momDir ((stepPerm pi.N_lap).symm v_sw) = pg.mainDir ((gridOf m).mainPrev ((gridOf m).siteIdx (swSite i b))) ∧
    pi.momDir v_sw = pg.mainDir ((gridOf m).siteIdx (swSite i b)) := by
  intro v_sw
  have hp := prev_plain_of_sw (m := m) i b
  have hsc : slotCount pi.N_lap ((gridOf m).mainPrev ((gridOf m).siteIdx (swSite i b))) = 1 := by
    unfold slotCount; rw [hp.1]
  have hsymm : (stepPerm pi.N_lap).symm v_sw =
      ⟨(gridOf m).mainPrev ((gridOf m).siteIdx (swSite i b)), ⟨0, slotCount_pos pi.N_lap _⟩⟩ := by
    rw [stepPerm_symm_eq]; rw [dite_eq_right (by change ¬ 0 < 0; omega)]
    exact vert_ext rfl (by dsimp only [v_sw] at hsc ⊢; rw [hsc])
  constructor
  · rw [hsymm]; unfold momDir; dsimp only; rw [hp.1]; dsimp only; rw [hp.2]
  · unfold momDir; dsimp only [v_sw]; rw [mainRole_swSite i b]

theorem outside_nonSpec (v : Vert m pi.N_lap)
    (hns : ∀ (i : Fin (m + 1)) (b : Bool) (a : Fin 7), mainRole v.1 = .mark i b a →
      v.2.val < pi.N_lap (i, b, a) * (gridOf m).K →
      ∀ idx : SpecIdx m, specSiteLap idx ≠
        (markSite i b a, ⟨v.2.val % (gridOf m).K, Nat.mod_lt _ (by have := (gridOf m).K_ge; omega)⟩)) :
    Outside r (specAxis pg) (pi.momDir v) := by
  have hK := (gridOf m).K_ge
  unfold momDir
  cases hr : mainRole v.1 with
  | mark i b a =>
    dsimp only
    have hsc : slotCount pi.N_lap v.1 = pi.N_lap (i, b, a) * (gridOf m).K + 1 := by unfold slotCount; rw [hr]
    by_cases hN : v.2.val = pi.N_lap (i, b, a) * (gridOf m).K
    · rw [ite_eq_left hN]
      exact pi.mm.hdir_out_out (markSite i b a) (pi.mr (i, b, a)).Cout (pi.mr (i, b, a)).hCout_close
    · rw [ite_eq_right hN]
      have hvlt : v.2.val < pi.N_lap (i, b, a) * (gridOf m).K := by have := v.2.isLt; omega
      exact pi.hlap_out (markSite i b a) _ (hns i b a hr hvlt)
  | pflip s => dsimp only; exact pi.bc.hpflip_out s _
  | qbend i hi isOut => dsimp only; exact pi.bc.hqbend_out i hi isOut _
  | sw _ _ => dsimp only; exact pi.hmain_out v.1
  | plain =>
    dsimp only
    cases hrn : mainRole ((gridOf m).mainNext v.1) with
    | mark i b a =>
      exact pi.mm.hdir_in_out (markSite i b a) (pi.mr (i, b, a)).Cin (pi.mr (i, b, a)).hCin_close
    | _ => exact pi.hmain_out v.1

theorem chord_eq (v : Vert m pi.N_lap) :
    0 < pi.lenOf v ∧ pi.Q0 (stepPerm pi.N_lap v) - pi.Q0 v = pi.lenOf v • pi.velDir v := by
  have hK := (gridOf m).K_ge
  have hKpos : 0 < (gridOf m).K := by omega
  let w := stepPerm pi.N_lap v
  by_cases hstay : v.2.val + 1 < slotCount pi.N_lap v.1
  · have hw_eq : w = ⟨v.1, ⟨v.2.val + 1, hstay⟩⟩ := by
      change stepFun pi.N_lap v = _; unfold stepFun; rw [dite_eq_left hstay]
    cases hr : mainRole v.1 with
    | mark i b a =>
      let t := (i, b, a)
      let s := markSite i b a
      let lg := pg.toLapGeom (m := m) s
      have hsc : slotCount pi.N_lap v.1 = pi.N_lap t * (gridOf m).K + 1 := by unfold slotCount; rw [hr]
      have hvlt : v.2.val < pi.N_lap t * (gridOf m).K := by omega
      have hN := (pi.mr t).hN
      have hNK_ge : 2 ≤ pi.N_lap t * (gridOf m).K := by nlinarith
      have hlen : pi.lenOf v = (pi.mr t).lapEdgeLen v.2.val := by
        unfold lenOf; rw [hr]; dsimp only; rw [ite_eq_right (by dsimp only [t] at hvlt; omega)]
      have hvel : pi.velDir v = pi.w_mark t ⟨v.2.val % (gridOf m).K, Nat.mod_lt _ hKpos⟩ := by
        unfold velDir; rw [hr]; dsimp only; rw [ite_eq_right (by dsimp only [t] at hvlt; omega)]
      rw [hlen, hvel]
      by_cases h0 : v.2.val = 0
      · have hl0 : (pi.mr t).lapEdgeLen v.2.val = (pi.mr t).t_first := by
          unfold MarkRealization.lapEdgeLen; rw [ite_eq_left h0]
        rw [hl0]
        refine ⟨(pi.mr t).ht_first_pos, ?_⟩
        have hQv : pi.Q0 v = (pi.mr t).Cin := by unfold Q0; rw [hr]; dsimp only; rw [ite_eq_left h0]
        have hQw : pi.Q0 w = lg.hitPt (pi.w_mark t) (pi.mr t).h0 ((pi.mr t).u 0) 1 := by
          rw [hw_eq]; unfold Q0; dsimp only; rw [hr]; dsimp only
          rw [ite_eq_right (by omega), ite_eq_right (by dsimp only [t] at hNK_ge; omega), h0, zero_add,
              Nat.div_eq_of_lt (by omega : 1 < (gridOf m).K), Nat.mod_eq_of_lt (by omega : 1 < (gridOf m).K)]
        have hm0 : (⟨v.2.val % (gridOf m).K, Nat.mod_lt _ hKpos⟩ : Fin (gridOf m).K) = ⟨0, hKpos⟩ :=
          Fin.ext (by dsimp only; rw [h0, Nat.zero_mod])
        rw [hQv, hQw, hm0]
        exact (pi.mr t).hflight_first
      · by_cases hlast : v.2.val = pi.N_lap t * (gridOf m).K - 1
        · have hlK : (pi.mr t).lapEdgeLen v.2.val = (pi.mr t).t_last := by
            unfold MarkRealization.lapEdgeLen; rw [ite_eq_right h0, ite_eq_left hlast]
          rw [hlK]
          refine ⟨(pi.mr t).ht_last_pos, ?_⟩
          have hdiv : v.2.val / (gridOf m).K = pi.N_lap t - 1 := by
            have heq : v.2.val = ((gridOf m).K - 1) + (pi.N_lap t - 1) * (gridOf m).K := by
              have : (pi.N_lap t - 1 + 1) * (gridOf m).K = pi.N_lap t * (gridOf m).K := by
                rw [Nat.sub_add_cancel hN]
              rw [add_mul, one_mul] at this; omega
            rw [heq, Nat.add_mul_div_right _ _ hKpos, Nat.div_eq_of_lt (by omega), zero_add]
          have hmod : v.2.val % (gridOf m).K = (gridOf m).K - 1 := by
            have heq : v.2.val = ((gridOf m).K - 1) + (pi.N_lap t - 1) * (gridOf m).K := by
              have : (pi.N_lap t - 1 + 1) * (gridOf m).K = pi.N_lap t * (gridOf m).K := by
                rw [Nat.sub_add_cancel hN]
              rw [add_mul, one_mul] at this; omega
            rw [heq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
          have hQv : pi.Q0 v = lg.hitPt (pi.w_mark t) (pi.mr t).h0 ((pi.mr t).u (pi.N_lap t - 1)) ((gridOf m).K - 1) := by
            unfold Q0; rw [hr]; dsimp only; rw [ite_eq_right h0, ite_eq_right (by dsimp only [t] at hvlt; omega), hdiv, hmod]
          have hQw : pi.Q0 w = (pi.mr t).Cout := by
            rw [hw_eq]; unfold Q0; dsimp only; rw [hr]; dsimp only
            rw [ite_eq_right (by omega), ite_eq_left (by dsimp only [t] at hlast hNK_ge; omega)]
          rw [hQv, hQw, show (⟨v.2.val % (gridOf m).K, Nat.mod_lt _ hKpos⟩ : Fin (gridOf m).K) =
              ⟨(gridOf m).K - 1, by omega⟩ from Fin.ext hmod]
          exact (pi.mr t).hflight_last
        · have hlmid : (pi.mr t).lapEdgeLen v.2.val =
              lg.ftime (pi.w_mark t) (pi.mr t).h0 ((pi.mr t).u (v.2.val / (gridOf m).K)) (v.2.val % (gridOf m).K) := by
            unfold MarkRealization.lapEdgeLen; rw [ite_eq_right h0, ite_eq_right hlast]
          rw [hlmid]
          have hr_lt : v.2.val / (gridOf m).K < pi.N_lap t := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
          have hm_lt : v.2.val % (gridOf m).K < (gridOf m).K := Nat.mod_lt _ hKpos
          refine ⟨(pi.mr t).ht_mid_pos _ hr_lt _ hm_lt, ?_⟩
          have hQv : pi.Q0 v = lg.hitPt (pi.w_mark t) (pi.mr t).h0
              ((pi.mr t).u (v.2.val / (gridOf m).K)) (v.2.val % (gridOf m).K) := by
            unfold Q0; rw [hr]; dsimp only; rw [ite_eq_right h0, ite_eq_right (by dsimp only [t] at hvlt; omega)]
          have hstep := lg.hitPt_step (pi.mr t).hw_adm (pi.mr t).h0
            ((pi.mr t).u (v.2.val / (gridOf m).K)) (v.2.val % (gridOf m).K)
          have hidx_eq : lg.idx (v.2.val % (gridOf m).K) =
              ⟨v.2.val % (gridOf m).K, by change v.2.val % (gridOf m).K < (gridOf m).K; exact hm_lt⟩ :=
            Fin.ext (Nat.mod_eq_of_lt hm_lt)
          have hQw : pi.Q0 w = lg.hitPt (pi.w_mark t) (pi.mr t).h0
              ((pi.mr t).u (v.2.val / (gridOf m).K)) (v.2.val % (gridOf m).K + 1) := by
            rw [hw_eq]; unfold Q0; dsimp only; rw [hr]; dsimp only
            rw [ite_eq_right (by omega), ite_eq_right (by dsimp only [t] at hlast hvlt; omega)]
            by_cases hwrap : v.2.val % (gridOf m).K + 1 < (gridOf m).K
            · have hdiv : (v.2.val + 1) / (gridOf m).K = v.2.val / (gridOf m).K := by
                have hd := Nat.div_add_mod v.2.val (gridOf m).K
                have heq : v.2.val + 1 = (v.2.val % (gridOf m).K + 1) + (v.2.val / (gridOf m).K) * (gridOf m).K := by
                  rw [mul_comm]; omega
                rw [heq, Nat.add_mul_div_right _ _ hKpos, Nat.div_eq_of_lt hwrap, zero_add]
              have hmod : (v.2.val + 1) % (gridOf m).K = v.2.val % (gridOf m).K + 1 := by
                rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < (gridOf m).K), Nat.mod_eq_of_lt hwrap]
              rw [hdiv, hmod]
            · have hmodK : v.2.val % (gridOf m).K + 1 = (gridOf m).K := by omega
              have hdiv : (v.2.val + 1) / (gridOf m).K = v.2.val / (gridOf m).K + 1 := by
                have hd := Nat.div_add_mod v.2.val (gridOf m).K
                have heq : v.2.val + 1 = (v.2.val / (gridOf m).K + 1) * (gridOf m).K := by
                  rw [add_mul, one_mul, mul_comm]; omega
                rw [heq, Nat.mul_div_cancel _ hKpos]
              have hmod0 : (v.2.val + 1) % (gridOf m).K = 0 := by
                have hd := Nat.div_add_mod v.2.val (gridOf m).K
                have heq : v.2.val + 1 = (v.2.val / (gridOf m).K + 1) * (gridOf m).K := by
                  rw [add_mul, one_mul, mul_comm]; omega
                rw [heq, Nat.mul_mod_left]
              rw [hdiv, hmod0, hmodK]
              have hret := (pi.mr t).hreturn (v.2.val / (gridOf m).K) hr_lt
              dsimp only [LapGeom.hitPt, LapGeom.trace]
              have hidxK : lg.idx (gridOf m).K = lg.idx 0 := Fin.ext (by change (gridOf m).K % (gridOf m).K = 0 % (gridOf m).K; rw [Nat.mod_self, Nat.zero_mod])
              have hshK : lg.shiftAt (pi.mr t).h0 (gridOf m).K = lg.shiftAt (pi.mr t).h0 0 := by
                unfold LapGeom.shiftAt; change (if (gridOf m).K % (gridOf m).K = 1 then _ else _) =
                  (if 0 % (gridOf m).K = 1 then _ else _); rw [Nat.mod_self, Nat.zero_mod]
              rw [hidxK, hshK, hret]
          rw [hQv, hQw, ← hstep, add_sub_cancel_left]
          congr 1; exact congrArg (pi.w_mark t) hidx_eq
    | pflip s =>
      have hsc : slotCount pi.N_lap v.1 = 2 := by unfold slotCount; rw [hr]
      have hv0 : v.2.val = 0 := by omega
      have hp : v.1 = (gridOf m).gapLeft s := ((mainRole_pflip_iff v.1 s).mp hr).1
      have hL := (pg.mainChord_eq (m := m) ((gridOf m).gapLeft s)).2
      refine ⟨by unfold lenOf; rw [hr]; exact div_pos hL (by linarith [pi.bc.hcos]), ?_⟩
      change pi.Q0 w - pi.Q0 v = pi.lenOf v • pi.velDir v
      rw [hw_eq]; unfold Q0 lenOf velDir momDir; dsimp only; rw [hr]; dsimp only
      rw [ite_eq_left hv0, ite_eq_right (by omega)]
      have hmod0 : (⟨v.2.val % 2, Nat.mod_lt _ (by omega)⟩ : Fin 2) = 0 := Fin.ext (by dsimp only; rw [hv0]; rfl)
      rw [hmod0, hp]
      unfold pFlipMid pFlipDir; simp only [Fin.val_zero, ↓reduceIte, add_sub_cancel_left]
    | qbend i hi isOut =>
      have hsc : slotCount pi.N_lap v.1 = 7 := by unfold slotCount; rw [hr]
      have hv6 : v.2.val < 6 := by omega
      have hL := (pg.mainChord_eq (m := m) ((gridOf m).gapLeft (qbendGap i isOut))).2
      have hqw_all : ∀ idx : Fin 7, 0 < qWeight idx := fun idx => by fin_cases idx <;> norm_num [qWeight]
      have hqw : 0 < qWeight ⟨v.2.val % 7, Nat.mod_lt _ (by omega)⟩ := hqw_all _
      refine ⟨by unfold lenOf; rw [hr]; exact div_pos (mul_pos hL hqw) pi.bc.hqScale, ?_⟩
      change pi.Q0 w - pi.Q0 v = pi.lenOf v • pi.velDir v
      rw [hw_eq]; unfold Q0 lenOf velDir momDir; dsimp only; rw [hr]; dsimp only
      rw [dite_eq_left (by omega : v.2.val + 1 < 7), dite_eq_left (by omega : v.2.val < 7)]
      have hm : (⟨v.2.val % 7, Nat.mod_lt _ (by omega)⟩ : Fin 7) = (⟨v.2.val, hv6⟩ : Fin 6).castSucc :=
        Fin.ext (Nat.mod_eq_of_lt (by omega))
      rw [hm]
      exact qBendPt_step _ _ _ _ _ _ ⟨v.2.val, hv6⟩
    | sw _ _ =>
      have hsc : slotCount pi.N_lap v.1 = 1 := by unfold slotCount; rw [hr]
      omega
    | plain =>
      have hsc : slotCount pi.N_lap v.1 = 1 := by unfold slotCount; rw [hr]
      omega
  · have hw_eq : w = ⟨(gridOf m).mainNext v.1, ⟨0, slotCount_pos pi.N_lap _⟩⟩ := by
      change stepFun pi.N_lap v = _; unfold stepFun; rw [dite_eq_right hstay]
    have hQw_nonmark : (∀ i b a, mainRole ((gridOf m).mainNext v.1) ≠ .mark i b a) →
        pi.Q0 w = pg.mainPt ((gridOf m).mainNext v.1) := by
      intro hnm
      rw [hw_eq]; unfold Q0; dsimp only
      cases hrn : mainRole ((gridOf m).mainNext v.1) with
      | mark i b a => exact absurd hrn (hnm i b a)
      | pflip s => dsimp only; simp
      | qbend i hi isOut =>
        dsimp only; rw [dite_eq_left (by omega : 0 < 7), qBendPt_zero, (mainRole_qbend_iff _ i hi isOut).mp hrn]; rfl
      | sw _ _ => rfl
      | plain => rfl
    cases hr : mainRole v.1 with
    | mark i b a =>
      have hsc : slotCount pi.N_lap v.1 = pi.N_lap (i, b, a) * (gridOf m).K + 1 := by unfold slotCount; rw [hr]
      have hvN : v.2.val = pi.N_lap (i, b, a) * (gridOf m).K := by have := v.2.isLt; omega
      have hN := (pi.mr (i, b, a)).hN
      have hQv : pi.Q0 v = (pi.mr (i, b, a)).Cout := by
        unfold Q0; rw [hr]; dsimp only
        rw [ite_eq_right (by have : 0 < pi.N_lap (i, b, a) * (gridOf m).K := Nat.mul_pos (by omega) hKpos; omega),
            ite_eq_left hvN]
      have hQw : pi.Q0 w = pg.mainPt ((gridOf m).mainNext v.1) := by
        apply hQw_nonmark; intro i' b' a' hmk; rw [(role_prev_of_mark hr).2.2.1] at hmk; cases hmk
      have hlen : pi.lenOf v = (pi.mr (i, b, a)).lenOut := by unfold lenOf; rw [hr]; dsimp only; rw [ite_eq_left hvN]
      have hvel : pi.velDir v = (pi.mr (i, b, a)).dirOut := by unfold velDir; rw [hr]; dsimp only; rw [ite_eq_left hvN]
      have hp : v.1 = (gridOf m).siteIdx (markSite i b a) := (mainRole_eq_mark_iff v.1 i b a).mp hr
      rw [hQv, hQw, hlen, hvel, hp]
      have hne := pi.mm.hchord_out_ne (markSite i b a) (pi.mr (i, b, a)).Cout (pi.mr (i, b, a)).hCout_close
      exact ⟨(unitChord_self_eq hne).1, (unitChord_self_eq hne).2.1⟩
    | pflip s =>
      have hsc : slotCount pi.N_lap v.1 = 2 := by unfold slotCount; rw [hr]
      have hv1 : v.2.val = 1 := by have := v.2.isLt; omega
      have hp : v.1 = (gridOf m).gapLeft s := ((mainRole_pflip_iff v.1 s).mp hr).1
      have hL := (pg.mainChord_eq (m := m) ((gridOf m).gapLeft s)).2
      have hQw : pi.Q0 w = pg.mainPt ((gridOf m).mainNext v.1) :=
        hQw_nonmark (next_not_mark_of_nonplain (by rw [hr]; intro h; cases h))
      refine ⟨by unfold lenOf; rw [hr]; exact div_pos hL (by linarith [pi.bc.hcos]), ?_⟩
      rw [hQw]; unfold Q0 lenOf velDir momDir; dsimp only; rw [hr]; dsimp only
      rw [ite_eq_right (by omega : v.2.val ≠ 0)]
      have hmod1 : (⟨v.2.val % 2, Nat.mod_lt _ (by omega)⟩ : Fin 2) = 1 := Fin.ext (by dsimp only; rw [hv1]; rfl)
      rw [hmod1]
      have hB : pg.mainPt (m := m) ((gridOf m).mainNext v.1) =
          pg.mainPt ((gridOf m).gapLeft s) + (2 * sin (pg.mainStepAng ((gridOf m).gapLeft s) / 2)) •
            dir2 (pg.mainDirAng ((gridOf m).gapLeft s) + π / 2) := by
        rw [hp, (pg.gapNormal_eq_neg_left2 (m := m) s).1, ← (pg.mainChord_eq (m := m) ((gridOf m).gapLeft s)).1]; abel
      have hsum := pFlip_sum (pg.mainPt (m := m) ((gridOf m).gapLeft s))
        (pg.mainDirAng ((gridOf m).gapLeft s) + π / 2)
        (2 * sin (pg.mainStepAng ((gridOf m).gapLeft s) / 2)) pi.bc.θ pi.bc.hcos.ne'
      unfold pFlipDir; simp only [Fin.val_one, one_ne_zero, ↓reduceIte]
      rw [hB, ← hsum, add_sub_cancel_left]
    | qbend i hi isOut =>
      have hsc : slotCount pi.N_lap v.1 = 7 := by unfold slotCount; rw [hr]
      have hv6 : v.2.val = 6 := by have := v.2.isLt; omega
      have hp : v.1 = (gridOf m).gapLeft (qbendGap i isOut) := (mainRole_qbend_iff v.1 i hi isOut).mp hr
      have hL := (pg.mainChord_eq (m := m) ((gridOf m).gapLeft (qbendGap i isOut))).2
      have hQw : pi.Q0 w = pg.mainPt ((gridOf m).mainNext v.1) :=
        hQw_nonmark (next_not_mark_of_nonplain (by rw [hr]; intro h; cases h))
      have hqw : 0 < qWeight ⟨6, by omega⟩ := by norm_num [qWeight]
      have hmod6 : (⟨v.2.val % 7, Nat.mod_lt _ (by omega)⟩ : Fin 7) = ⟨6, by omega⟩ := Fin.ext (by dsimp only; rw [hv6])
      refine ⟨by unfold lenOf; rw [hr]; dsimp only; rw [hmod6]; exact div_pos (mul_pos hL hqw) pi.bc.hqScale, ?_⟩
      rw [hQw]; unfold Q0 lenOf velDir momDir; dsimp only; rw [hr]; dsimp only
      rw [dite_eq_left (by omega : v.2.val < 7)]
      have hfin : (⟨v.2.val, by omega⟩ : Fin 7) = ⟨6, by omega⟩ := Fin.ext hv6
      rw [hfin, hmod6]
      have hB : pg.mainPt (m := m) ((gridOf m).mainNext v.1) =
          pg.mainPt ((gridOf m).gapLeft (qbendGap i isOut)) +
            (2 * sin (pg.mainStepAng ((gridOf m).gapLeft (qbendGap i isOut)) / 2)) •
              dir2 (pg.mainDirAng ((gridOf m).gapLeft (qbendGap i isOut)) + π / 2) := by
        rw [hp, (pg.gapNormal_eq_neg_left2 (m := m) (qbendGap i isOut)).1,
            ← (pg.mainChord_eq (m := m) ((gridOf m).gapLeft (qbendGap i isOut))).1]; abel
      rw [hB]
      exact qBendPt_last _ _ _ _ _ _ pi.bc.hqScale.ne'
    | sw i b =>
      have hQw : pi.Q0 w = pg.mainPt ((gridOf m).mainNext v.1) :=
        hQw_nonmark (next_not_mark_of_nonplain (by rw [hr]; intro h; cases h))
      rw [hQw]; unfold Q0 lenOf velDir momDir; rw [hr]; dsimp only
      exact ⟨(pg.mainChord_eq (m := m) v.1).2, (pg.mainChord_eq (m := m) v.1).1⟩
    | plain =>
      cases hrn : mainRole ((gridOf m).mainNext v.1) with
      | mark i b a =>
        have hQw : pi.Q0 w = (pi.mr (i, b, a)).Cin := by
          rw [hw_eq]; unfold Q0; dsimp only; rw [hrn]; dsimp only; rw [ite_eq_left rfl]
        have hp : v.1 = (gridOf m).mainPrev ((gridOf m).siteIdx (markSite i b a)) := by
          rw [← (mainRole_eq_mark_iff _ i b a).mp hrn, mainPrev_mainNext]
        rw [hQw]; unfold Q0 lenOf velDir momDir; rw [hr]; dsimp only; rw [hrn]; dsimp only; rw [hp]
        have hne := pi.mm.hchord_in_ne (markSite i b a) (pi.mr (i, b, a)).Cin (pi.mr (i, b, a)).hCin_close
        exact ⟨(unitChord_self_eq hne).1, (unitChord_self_eq hne).2.1⟩
      | _ =>
        have hQw : pi.Q0 w = pg.mainPt ((gridOf m).mainNext v.1) :=
          hQw_nonmark (by intro i' b' a' h; rw [hrn] at h; cases h)
        rw [hQw]; unfold Q0 lenOf velDir momDir; rw [hr]; dsimp only; rw [hrn]; dsimp only
        exact ⟨(pg.mainChord_eq (m := m) v.1).2, (pg.mainChord_eq (m := m) v.1).1⟩

/-! ### 4. Wall Normals, Flat & Scaled Switch Walls `G`, Subspaces `B`, and All Support Proofs -/

def wallNormal : Wall m pi.N_lap → E m
  | .single v => pi.momDir ((stepPerm pi.N_lap).symm v) - pi.momDir v
  | .lapWall i b a l => pg.lapNormal (markSite i b a) l

def lapBasePt (i : Fin (m + 1)) (b : Bool) (a : Fin 7) (l : Fin (gridOf m).K) : E m :=
  let s := markSite i b a
  let lg := pg.toLapGeom (m := m) s
  lg.V l + lg.shiftAt (pi.mr (i, b, a)).h0 l.val • dir2 (lg.φ l)

theorem lapBasePt_close (i : Fin (m + 1)) (b : Bool) (a : Fin 7) (l : Fin (gridOf m).K) :
    ‖pi.lapBasePt i b a l - pg.lapPt (markSite i b a) l‖ < pi.mm.δ := by
  let s := markSite i b a
  let lg := pg.toLapGeom (m := m) s
  unfold lapBasePt; dsimp only
  change ‖lg.V l + lg.shiftAt (pi.mr (i, b, a)).h0 l.val • dir2 (lg.φ l) - lg.V l‖ < pi.mm.δ
  rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
  have hnd : ‖dir2 (m := m) (lg.φ l)‖ = 1 := by
    have hsq : ‖dir2 (m := m) (lg.φ l)‖ ^ 2 = 1 := by rw [← real_inner_self_eq_norm_sq, dir2_norm_sq]
    nlinarith [norm_nonneg (dir2 (m := m) (lg.φ l))]
  rw [hnd, mul_one]
  unfold LapGeom.shiftAt
  split_ifs
  · exact (pi.mr (i, b, a)).hh0_lt
  · rw [abs_zero]; exact pi.mm.hδ_pos

/-- Switch wall strict support of `0` and every `Q0 u` (`u ≠ v_sw`) by radial normal `-w = mainNormal (siteIdx (swSite i b))`. -/
theorem switch_radial_support (i : Fin (m + 1)) (b : Bool) :
    let v_sw : Vert m pi.N_lap := ⟨(gridOf m).siteIdx (swSite i b), ⟨0, slotCount_pos pi.N_lap _⟩⟩
    let w : E m := -dir2 (pg.mainAng ((gridOf m).siteIdx (swSite i b)))
    inner ℝ (-w) (0 - pi.Q0 v_sw) < 0 ∧
    ∀ u : Vert m pi.N_lap, u ≠ v_sw → inner ℝ (-w) (pi.Q0 u - pi.Q0 v_sw) < 0 := by
  intro v_sw w
  have hnw : -w = pg.mainNormal (m := m) ((gridOf m).siteIdx (swSite i b)) := by
    dsimp only [w]; rw [neg_neg, pg.site_mainNormal_eq]
  have hQ : pi.Q0 v_sw = pg.mainPt ((gridOf m).siteIdx (swSite i b)) := by
    unfold Q0; dsimp only [v_sw]; rw [mainRole_swSite i b]
  rw [hnw, hQ]
  refine ⟨pi.bc.hsite_rad_0 (swSite i b), fun u hu => ?_⟩
  have hnot : ¬ anchorAtMain ((gridOf m).siteIdx (swSite i b)) (pi.anchorOf u) := by
    unfold anchorOf
    cases hr : mainRole u.1 with
    | mark i' b' a' =>
      dsimp only
      have hne_s : (gridOf m).siteIdx (markSite i' b' a') ≠ (gridOf m).siteIdx (swSite i b) := by
        intro h
        have h1 := mainRole_markSite i' b' a'
        rw [h, mainRole_swSite] at h1; cases h1
      have hp := (mainRole_eq_mark_iff u.1 i' b' a').mp hr
      split_ifs <;> simp [anchorAtMain, hp, hne_s]
    | pflip s =>
      dsimp only
      have hne_p : u.1 ≠ (gridOf m).siteIdx (swSite i b) := by
        intro h; rw [h, mainRole_swSite] at hr; cases hr
      split_ifs <;> simp [anchorAtMain, hne_p]
    | qbend i' hi' isOut =>
      dsimp only
      have hne_p : u.1 ≠ (gridOf m).siteIdx (swSite i b) := by
        intro h; rw [h, mainRole_swSite] at hr; cases hr
      split_ifs <;> simp [anchorAtMain, hne_p]
    | sw i' b' =>
      dsimp only; simp only [anchorAtMain]
      intro h
      have hsc : slotCount pi.N_lap u.1 = 1 := by unfold slotCount; rw [hr]
      exact hu (vert_ext h (by have := u.2.isLt; dsimp only [v_sw]; omega))
    | plain =>
      dsimp only; simp only [anchorAtMain]
      intro h; rw [h, mainRole_swSite] at hr; cases hr
  exact pi.mm.hsite_rad_anc (swSite i b) (pi.anchorOf u) hnot (pi.Q0 u) (pi.Q0_close_anchor u)

/-- Strict support of every flat wall (`.lapWall` or non-switch `.single`) against `0` and all non-member vertices. -/
theorem flat_wall_support :
    (∀ i b a l,
      inner ℝ (pi.wallNormal (.lapWall i b a l)) (0 - pi.lapBasePt i b a l) < 0 ∧
      ∀ u : Vert m pi.N_lap, wallOf pi.N_lap u ≠ .lapWall i b a l →
        inner ℝ (pi.wallNormal (.lapWall i b a l)) (pi.Q0 u - pi.lapBasePt i b a l) < 0) ∧
    (∀ v : Vert m pi.N_lap, (∀ i b, mainRole v.1 ≠ .sw i b) →
      (∀ i b a, mainRole v.1 = .mark i b a → v.2.val = 0 ∨ v.2.val = pi.N_lap (i, b, a) * (gridOf m).K) →
      inner ℝ (pi.wallNormal (.single v)) (0 - pi.Q0 v) < 0 ∧
      ∀ u : Vert m pi.N_lap, u ≠ v →
        inner ℝ (pi.wallNormal (.single v)) (pi.Q0 u - pi.Q0 v) < 0) := by
  have hK := (gridOf m).K_ge
  have hKpos : 0 < (gridOf m).K := by omega
  constructor
  · intro i b a l
    let s := markSite i b a
    let lg := pg.toLapGeom (m := m) s
    change inner ℝ (pg.lapNormal (m := m) s l) (0 - pi.lapBasePt i b a l) < 0 ∧ _
    refine ⟨pi.mm.hlap_0 s l (pi.lapBasePt i b a l) (pi.lapBasePt_close i b a l), fun u hu => ?_⟩
    by_cases hat : anchorAtLap s l (pi.anchorOf u)
    · -- Same anchor! Can ONLY happen when l.val = 0 and u is C_in or C_out of mark (i, b, a)!
      have hu_mark : mainRole u.1 = .mark i b a ∧ (u.2.val = 0 ∨ u.2.val = pi.N_lap (i, b, a) * (gridOf m).K) ∧ l.val = 0 := by
        unfold anchorOf at hat
        cases hr : mainRole u.1 with
        | mark i' b' a' =>
          rw [hr] at hat; dsimp only at hat
          by_cases h0N : u.2.val = 0 ∨ u.2.val = pi.N_lap (i', b', a') * (gridOf m).K
          · rw [ite_eq_left h0N] at hat
            simp only [anchorAtLap] at hat
            have hsite : (gridOf m).siteIdx (markSite i' b' a') = (gridOf m).siteIdx (markSite i b a) := by
              rw [← (mainRole_eq_mark_iff u.1 i' b' a').mp hr, hat.2]
            have hmeq : mainRole ((gridOf m).siteIdx (markSite i' b' a')) =
                mainRole ((gridOf m).siteIdx (markSite i b a)) := congrArg mainRole hsite
            rw [mainRole_markSite, mainRole_markSite] at hmeq
            cases hmeq
            exact ⟨rfl, h0N, hat.1⟩
          · rw [ite_eq_right h0N] at hat
            simp only [anchorAtLap] at hat
            obtain ⟨rfl, rfl, rfl⟩ := markSite_inj hat.1
            exfalso; apply hu; unfold wallOf; rw [hr]; dsimp only
            rw [ite_eq_right h0N]; congr 1; exact hat.2
        | pflip t =>
          rw [hr] at hat; dsimp only at hat
          split_ifs at hat
          · simp [anchorAtLap] at hat
          · simp only [anchorAtLap] at hat
            have h1 := mainRole_markSite i b a; rw [← hat.2, hr] at h1; cases h1
        | qbend i' hi' isOut =>
          rw [hr] at hat; dsimp only at hat
          split_ifs at hat
          · simp [anchorAtLap] at hat
          · simp only [anchorAtLap] at hat
            have h1 := mainRole_markSite i b a; rw [← hat.2, hr] at h1; cases h1
        | sw i' b' =>
          rw [hr] at hat; dsimp only at hat; simp only [anchorAtLap] at hat
          have h1 := mainRole_markSite i b a; rw [← hat.2, hr] at h1; cases h1
        | plain =>
          rw [hr] at hat; dsimp only at hat; simp only [anchorAtLap] at hat
          have h1 := mainRole_markSite i b a; rw [← hat.2, hr] at h1; cases h1
      have hl0 : l = ⟨0, hKpos⟩ := Fin.ext hu_mark.2.2
      subst hl0
      have hbase0 : pi.lapBasePt i b a ⟨0, hKpos⟩ = lg.V ⟨0, by have := lg.hK4; omega⟩ := by
        unfold lapBasePt LapGeom.shiftAt; dsimp only
        rw [Nat.zero_mod, ite_eq_right (by omega), zero_smul, add_zero]; rfl
      rw [hbase0]
      have hN := (pi.mr (i, b, a)).hN
      rcases hu_mark.2.1 with h0 | hN'
      · have hQu : pi.Q0 u = (pi.mr (i, b, a)).Cin := by
          unfold Q0; rw [hu_mark.1]; dsimp only; rw [ite_eq_left h0]
        rw [hQu]; exact (pi.mr (i, b, a)).hCin_ord
      · have hQu : pi.Q0 u = (pi.mr (i, b, a)).Cout := by
          unfold Q0; rw [hu_mark.1]; dsimp only
          rw [ite_eq_right (by have : 0 < pi.N_lap (i, b, a) * (gridOf m).K := Nat.mul_pos (by omega) hKpos; omega),
              ite_eq_left hN']
        rw [hQu]; exact (pi.mr (i, b, a)).hCout_ord
    · exact pi.mm.hlap_anc s l (pi.anchorOf u) hat (pi.Q0 u) (pi.lapBasePt i b a l)
        (pi.Q0_close_anchor u) (pi.lapBasePt_close i b a l)
  · intro v hnsw hmk_end
    change inner ℝ (pi.momDir ((stepPerm pi.N_lap).symm v) - pi.momDir v) (0 - pi.Q0 v) < 0 ∧
      ∀ u : Vert m pi.N_lap, u ≠ v →
        inner ℝ (pi.momDir ((stepPerm pi.N_lap).symm v) - pi.momDir v) (pi.Q0 u - pi.Q0 v) < 0
    cases hr : mainRole v.1 with
    | sw i b => exact absurd hr (hnsw i b)
    | mark i b a =>
      let t := (i, b, a)
      let s := markSite i b a
      let lg := pg.toLapGeom (m := m) s
      have hp : v.1 = (gridOf m).siteIdx s := (mainRole_eq_mark_iff v.1 i b a).mp hr
      have hN := (pi.mr t).hN
      have hNK_pos : 0 < pi.N_lap t * (gridOf m).K := Nat.mul_pos (by omega) hKpos
      have hpn := role_prev_of_mark hr
      rcases hmk_end i b a hr with hv0 | hvN
      · -- Entry vertex C_in!
        have hQv : pi.Q0 v = (pi.mr t).Cin := by unfold Q0; rw [hr]; dsimp only; rw [ite_eq_left hv0]
        have hsymm : (stepPerm pi.N_lap).symm v =
            ⟨(gridOf m).mainPrev v.1, ⟨0, slotCount_pos pi.N_lap _⟩⟩ := by
          rw [stepPerm_symm_eq, dite_eq_right (by omega)]
          have hsc : slotCount pi.N_lap ((gridOf m).mainPrev v.1) = 1 := by unfold slotCount; rw [hpn.1]
          exact vert_ext rfl (by dsimp only; rw [hsc])
        have hmin : pi.momDir ((stepPerm pi.N_lap).symm v) = (pi.mr t).dirIn := by
          rw [hsymm]; unfold momDir; dsimp only; rw [hpn.1]; dsimp only
          rw [(gridOf m).mainNext_mainPrev, hr]
        have hmout : pi.momDir v = pg.lapDir s ⟨0, hKpos⟩ := by
          unfold momDir; rw [hr]; dsimp only; rw [ite_eq_right (by dsimp only [t] at hNK_pos; omega)]
          congr 1; exact Fin.ext (by dsimp only; rw [hv0, Nat.zero_mod])
        rw [hQv, hmin, hmout]
        refine ⟨pi.mm.hentry_0 s (pi.mr t).Cin (pi.mr t).hCin_close, fun u hu => ?_⟩
        by_cases hat : anchorAtMain ((gridOf m).siteIdx s) (pi.anchorOf u)
        · -- u is either C_out or an ordinary return `hitPt r 0` (1 ≤ r < N_lap t) of the SAME mark (i, b, a)!
          let l0 : Fin (gridOf m).K := ⟨0, hKpos⟩
          let cIn := 2 * sin ((pg.mainStepAng ((gridOf m).mainPrev ((gridOf m).siteIdx s)) + pg.lapStepAng s l0) / 4)
          have hcIn_pos : 0 < cIn := (pg.entry_turn_eq (m := m) s).2
          let N' := cIn⁻¹ • ((pi.mr t).dirIn - pg.lapDir s l0)
          have hscale (x : E m) : inner ℝ ((pi.mr t).dirIn - pg.lapDir s ⟨0, hKpos⟩) x = cIn * inner ℝ N' x := by
            dsimp only [N', l0]; rw [real_inner_smul_left, ← mul_assoc, mul_inv_cancel₀ hcIn_pos.ne', one_mul]
          rw [hscale]
          apply mul_neg_of_pos_of_neg hcIn_pos
          have hcone := pi.mm.hcone_in s (pi.mr t).Cin (pi.mr t).hCin_close
          have hsign := (pg.base_normals_signs (m := m) s).1
          -- Identify u inside mark (i, b, a)
          have hu_in : mainRole u.1 = .mark i b a ∧ (u.2.val = pi.N_lap t * (gridOf m).K ∨
              (1 ≤ u.2.val / (gridOf m).K ∧ u.2.val / (gridOf m).K < pi.N_lap t ∧ u.2.val % (gridOf m).K = 0)) := by
            unfold anchorOf at hat
            cases hru : mainRole u.1 with
            | mark i' b' a' =>
              rw [hru] at hat; dsimp only at hat
              by_cases h0N : u.2.val = 0 ∨ u.2.val = pi.N_lap (i', b', a') * (gridOf m).K
              · rw [ite_eq_left h0N] at hat; simp only [anchorAtMain] at hat
                have hmeq : mainRole u.1 = mainRole ((gridOf m).siteIdx s) := congrArg mainRole hat
                rw [hru, mainRole_markSite] at hmeq; cases hmeq
                rcases h0N with hu0 | huN
                · exfalso; exact hu (vert_ext (by rw [hat, hp]) (by omega))
                · exact ⟨rfl, Or.inl huN⟩
              · rw [ite_eq_right h0N] at hat; simp only [anchorAtMain] at hat
                have hmeq := congrArg mainRole hat.2
                rw [mainRole_markSite, mainRole_markSite] at hmeq; cases hmeq
                have hsc : slotCount pi.N_lap u.1 = pi.N_lap t * (gridOf m).K + 1 := by unfold slotCount; rw [hru]
                have hult : u.2.val < pi.N_lap t * (gridOf m).K := by have := u.2.isLt; dsimp only [t] at hsc ⊢; omega
                have hdiv_lt : u.2.val / (gridOf m).K < pi.N_lap t := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
                have hdiv_ge : 1 ≤ u.2.val / (gridOf m).K := by
                  have hd := Nat.div_add_mod u.2.val (gridOf m).K; rw [hat.1, add_zero] at hd
                  have hu0 : u.2.val ≠ 0 := fun h => h0N (Or.inl h)
                  by_contra hlt'; push Not at hlt'
                  have hz := Nat.lt_one_iff.mp hlt'
                  rw [hz, mul_zero] at hd; exact hu0 hd.symm
                exact ⟨rfl, Or.inr ⟨hdiv_ge, hdiv_lt, hat.1⟩⟩
            | pflip q =>
              rw [hru] at hat; dsimp only at hat; split_ifs at hat
              · simp [anchorAtMain] at hat
              · simp only [anchorAtMain] at hat; rw [hat, mainRole_markSite] at hru; cases hru
            | qbend i' hi' isOut =>
              rw [hru] at hat; dsimp only at hat; split_ifs at hat
              · simp [anchorAtMain] at hat
              · simp only [anchorAtMain] at hat; rw [hat, mainRole_markSite] at hru; cases hru
            | sw i' b' =>
              rw [hru] at hat; dsimp only at hat; simp only [anchorAtMain] at hat
              rw [hat, mainRole_markSite] at hru; cases hru
            | plain =>
              rw [hru] at hat; dsimp only at hat; simp only [anchorAtMain] at hat
              rw [hat, mainRole_markSite] at hru; cases hru
          rcases hu_in.2 with huN | ⟨hr1, hr2, hmod0⟩
          · have hQu : pi.Q0 u = (pi.mr t).Cout := by
              unfold Q0; rw [hu_in.1]; dsimp only; rw [ite_eq_right (by omega), ite_eq_left huN]
            have hdiff : (pi.mr t).Cout - (pi.mr t).Cin = (2 * (pi.mr t).τ) • left2 (lg.φ ⟨0, by have := lg.hK4; omega⟩) := by
              unfold MarkRealization.Cout MarkRealization.Cin; module
            rw [hQu, hdiff, inner_smul_right]
            have hN'_l : inner ℝ N' (left2 (m := m) (lg.φ ⟨0, by have := lg.hK4; omega⟩)) ≤
                inner ℝ (pg.entryNormal (m := m) s) (left2 (lg.φ ⟨0, by have := lg.hK4; omega⟩)) / 2 := by
              have hnl : ‖left2 (m := m) (lg.φ ⟨0, by have := lg.hK4; omega⟩)‖ = 1 := by
                have hsq : ‖left2 (m := m) (lg.φ ⟨0, by have := lg.hK4; omega⟩)‖ ^ 2 = 1 := by
                  rw [← real_inner_self_eq_norm_sq, left2_norm_sq]
                nlinarith [norm_nonneg (left2 (m := m) (lg.φ ⟨0, by have := lg.hK4; omega⟩))]
              have hcs := real_inner_le_norm (N' - pg.entryNormal s) (left2 (m := m) (lg.φ ⟨0, by have := lg.hK4; omega⟩))
              rw [inner_sub_left, hnl, mul_one] at hcs
              have hbd : ‖N' - pg.entryNormal s‖ < -inner ℝ (pg.entryNormal (m := m) s) (left2 (lg.φ ⟨0, by have := lg.hK4; omega⟩)) / 2 :=
                hcone.trans_le (min_le_left _ _)
              linarith
            have hsign' : inner ℝ (pg.entryNormal (m := m) s) (left2 (lg.φ ⟨0, by have := lg.hK4; omega⟩)) < 0 := hsign
            exact mul_neg_of_pos_of_neg (by linarith [(pi.mr t).hτ_pos]) (by linarith)
          · have hQu : pi.Q0 u = lg.hitPt (pi.w_mark t) (pi.mr t).h0 ((pi.mr t).u (u.2.val / (gridOf m).K)) 0 := by
              unfold Q0; rw [hu_in.1]; dsimp only
              have hsc : slotCount pi.N_lap u.1 = pi.N_lap t * (gridOf m).K + 1 := by unfold slotCount; rw [hu_in.1]
              have hult : u.2.val < pi.N_lap t * (gridOf m).K := by
                have := Nat.div_add_mod u.2.val (gridOf m).K; nlinarith
              have hupos : u.2.val ≠ 0 := by
                have := Nat.div_add_mod u.2.val (gridOf m).K; nlinarith
              rw [ite_eq_right hupos, ite_eq_right hult.ne, hmod0]
            have hdiff : lg.hitPt (pi.w_mark t) (pi.mr t).h0 ((pi.mr t).u (u.2.val / (gridOf m).K)) 0 - (pi.mr t).Cin =
                ((pi.mr t).u (u.2.val / (gridOf m).K) + (pi.mr t).τ) • left2 (lg.φ ⟨0, by have := lg.hK4; omega⟩) +
                (pi.mr t).η • dir2 (lg.φ ⟨0, by have := lg.hK4; omega⟩) := by
              dsimp only [LapGeom.hitPt, LapGeom.trace, MarkRealization.Cin]
              have hi0 : lg.idx 0 = ⟨0, by have := lg.hK4; omega⟩ := Fin.ext (Nat.zero_mod _)
              have hsh : lg.shiftAt (pi.mr t).h0 0 = 0 := by
                unfold LapGeom.shiftAt; rw [ite_eq_right (by rw [Nat.zero_mod]; have := lg.hK4; omega)]
              rw [hi0, hsh, zero_smul, add_zero]; module
            rw [hQu, hdiff]
            exact cone_domination_in hsign (pi.mr t).hη_pos hcone ((pi.mr t).hbase_sep _ hr1 hr2).1
        · exact pi.mm.hentry_anc s (pi.anchorOf u) hat (pi.mr t).Cin (pi.Q0 u)
            (pi.mr t).hCin_close (pi.Q0_close_anchor u)
      · -- Exit vertex C_out!
        have hQv : pi.Q0 v = (pi.mr t).Cout := by
          unfold Q0; rw [hr]; dsimp only; rw [ite_eq_right (by dsimp only [t] at hNK_pos; omega), ite_eq_left hvN]
        have hsymm : (stepPerm pi.N_lap).symm v =
            ⟨v.1, ⟨v.2.val - 1, by have := v.2.isLt; omega⟩⟩ := by
          rw [stepPerm_symm_eq, dite_eq_left (by dsimp only [t] at hNK_pos; omega)]
        have hmod_prev : (v.2.val - 1) % (gridOf m).K = (gridOf m).K - 1 := by
          dsimp only [t] at hN hNK_pos
          have heq : v.2.val - 1 = ((gridOf m).K - 1) + (pi.N_lap (i, b, a) - 1) * (gridOf m).K := by
            have : (pi.N_lap (i, b, a) - 1 + 1) * (gridOf m).K = pi.N_lap (i, b, a) * (gridOf m).K := by
              rw [Nat.sub_add_cancel hN]
            rw [add_mul, one_mul] at this; omega
          rw [heq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
        have hmin : pi.momDir ((stepPerm pi.N_lap).symm v) = pg.lapDir s ⟨(gridOf m).K - 1, by omega⟩ := by
          rw [hsymm]; unfold momDir; dsimp only; rw [hr]; dsimp only
          rw [ite_eq_right (by dsimp only [t] at hvN hNK_pos; omega)]; congr 1; exact Fin.ext hmod_prev
        have hmout : pi.momDir v = (pi.mr t).dirOut := by
          unfold momDir; rw [hr]; dsimp only; rw [ite_eq_left hvN]
        rw [hQv, hmin, hmout]
        refine ⟨pi.mm.hexit_0 s (pi.mr t).Cout (pi.mr t).hCout_close, fun u hu => ?_⟩
        by_cases hat : anchorAtMain ((gridOf m).siteIdx s) (pi.anchorOf u)
        · let lK : Fin (gridOf m).K := ⟨(gridOf m).K - 1, by omega⟩
          let l0 : Fin (gridOf m).K := ⟨0, hKpos⟩
          let cOut := 2 * sin ((pg.lapStepAng s lK + pg.mainStepAng ((gridOf m).siteIdx s)) / 4)
          have hcOut_pos : 0 < cOut := (pg.exit_turn_eq (m := m) s).2
          let N' := cOut⁻¹ • (pg.lapDir s lK - (pi.mr t).dirOut)
          have hscale (x : E m) : inner ℝ (pg.lapDir s ⟨(gridOf m).K - 1, by omega⟩ - (pi.mr t).dirOut) x = cOut * inner ℝ N' x := by
            dsimp only [N', lK]; rw [real_inner_smul_left, ← mul_assoc, mul_inv_cancel₀ hcOut_pos.ne', one_mul]
          rw [hscale]
          apply mul_neg_of_pos_of_neg hcOut_pos
          have hcone := pi.mm.hcone_out s (pi.mr t).Cout (pi.mr t).hCout_close
          have hsign := (pg.base_normals_signs (m := m) s).2
          have hu_in : mainRole u.1 = .mark i b a ∧ (u.2.val = 0 ∨
              (1 ≤ u.2.val / (gridOf m).K ∧ u.2.val / (gridOf m).K < pi.N_lap t ∧ u.2.val % (gridOf m).K = 0)) := by
            unfold anchorOf at hat
            cases hru : mainRole u.1 with
            | mark i' b' a' =>
              rw [hru] at hat; dsimp only at hat
              by_cases h0N : u.2.val = 0 ∨ u.2.val = pi.N_lap (i', b', a') * (gridOf m).K
              · rw [ite_eq_left h0N] at hat; simp only [anchorAtMain] at hat
                have hmeq : mainRole u.1 = mainRole ((gridOf m).siteIdx s) := congrArg mainRole hat
                rw [hru, mainRole_markSite] at hmeq; cases hmeq
                rcases h0N with hu0 | huN
                · exact ⟨rfl, Or.inl hu0⟩
                · exfalso; exact hu (vert_ext (by rw [hat, hp]) (by omega))
              · rw [ite_eq_right h0N] at hat; simp only [anchorAtMain] at hat
                have hmeq := congrArg mainRole hat.2
                rw [mainRole_markSite, mainRole_markSite] at hmeq; cases hmeq
                have hsc : slotCount pi.N_lap u.1 = pi.N_lap t * (gridOf m).K + 1 := by unfold slotCount; rw [hru]
                have hult : u.2.val < pi.N_lap t * (gridOf m).K := by have := u.2.isLt; dsimp only [t] at hsc ⊢; omega
                have hdiv_lt : u.2.val / (gridOf m).K < pi.N_lap t := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
                have hdiv_ge : 1 ≤ u.2.val / (gridOf m).K := by
                  have hd := Nat.div_add_mod u.2.val (gridOf m).K; rw [hat.1, add_zero] at hd
                  have hu0 : u.2.val ≠ 0 := fun h => h0N (Or.inl h)
                  by_contra hlt'; push Not at hlt'
                  have hz := Nat.lt_one_iff.mp hlt'
                  rw [hz, mul_zero] at hd; exact hu0 hd.symm
                exact ⟨rfl, Or.inr ⟨hdiv_ge, hdiv_lt, hat.1⟩⟩
            | pflip q =>
              rw [hru] at hat; dsimp only at hat; split_ifs at hat
              · simp [anchorAtMain] at hat
              · simp only [anchorAtMain] at hat; rw [hat, mainRole_markSite] at hru; cases hru
            | qbend i' hi' isOut =>
              rw [hru] at hat; dsimp only at hat; split_ifs at hat
              · simp [anchorAtMain] at hat
              · simp only [anchorAtMain] at hat; rw [hat, mainRole_markSite] at hru; cases hru
            | sw i' b' =>
              rw [hru] at hat; dsimp only at hat; simp only [anchorAtMain] at hat
              rw [hat, mainRole_markSite] at hru; cases hru
            | plain =>
              rw [hru] at hat; dsimp only at hat; simp only [anchorAtMain] at hat
              rw [hat, mainRole_markSite] at hru; cases hru
          rcases hu_in.2 with hu0 | ⟨hr1, hr2, hmod0⟩
          · have hQu : pi.Q0 u = (pi.mr t).Cin := by
              unfold Q0; rw [hu_in.1]; dsimp only; rw [ite_eq_left hu0]
            have hdiff : (pi.mr t).Cin - (pi.mr t).Cout = (-2 * (pi.mr t).τ) • left2 (lg.φ ⟨0, by have := lg.hK4; omega⟩) := by
              unfold MarkRealization.Cin MarkRealization.Cout; module
            rw [hQu, hdiff, inner_smul_right]
            have hN'_l : inner ℝ (pg.exitNormal (m := m) s) (left2 (lg.φ ⟨0, by have := lg.hK4; omega⟩)) / 2 ≤
                inner ℝ N' (left2 (m := m) (lg.φ ⟨0, by have := lg.hK4; omega⟩)) := by
              have hnl : ‖left2 (m := m) (lg.φ ⟨0, by have := lg.hK4; omega⟩)‖ = 1 := by
                have hsq : ‖left2 (m := m) (lg.φ ⟨0, by have := lg.hK4; omega⟩)‖ ^ 2 = 1 := by
                  rw [← real_inner_self_eq_norm_sq, left2_norm_sq]
                nlinarith [norm_nonneg (left2 (m := m) (lg.φ ⟨0, by have := lg.hK4; omega⟩))]
              have hcs := real_inner_le_norm (pg.exitNormal s - N') (left2 (m := m) (lg.φ ⟨0, by have := lg.hK4; omega⟩))
              rw [inner_sub_left, norm_sub_rev, hnl, mul_one] at hcs
              have hbd : ‖N' - pg.exitNormal s‖ < inner ℝ (pg.exitNormal (m := m) s) (left2 (lg.φ ⟨0, by have := lg.hK4; omega⟩)) / 2 :=
                hcone.trans_le (min_le_left _ _)
              linarith
            have hsign' : 0 < inner ℝ (pg.exitNormal (m := m) s) (left2 (lg.φ ⟨0, by have := lg.hK4; omega⟩)) := hsign
            exact mul_neg_of_neg_of_pos (by linarith [(pi.mr t).hτ_pos]) (by linarith)
          · have hQu : pi.Q0 u = lg.hitPt (pi.w_mark t) (pi.mr t).h0 ((pi.mr t).u (u.2.val / (gridOf m).K)) 0 := by
              unfold Q0; rw [hu_in.1]; dsimp only
              have hult : u.2.val < pi.N_lap t * (gridOf m).K := by
                have := Nat.div_add_mod u.2.val (gridOf m).K; nlinarith
              have hupos : u.2.val ≠ 0 := by
                have := Nat.div_add_mod u.2.val (gridOf m).K; nlinarith
              rw [ite_eq_right hupos, ite_eq_right hult.ne, hmod0]
            have hdiff : lg.hitPt (pi.w_mark t) (pi.mr t).h0 ((pi.mr t).u (u.2.val / (gridOf m).K)) 0 - (pi.mr t).Cout =
                ((pi.mr t).u (u.2.val / (gridOf m).K) - (pi.mr t).τ) • left2 (lg.φ ⟨0, by have := lg.hK4; omega⟩) +
                (pi.mr t).η • dir2 (lg.φ ⟨0, by have := lg.hK4; omega⟩) := by
              dsimp only [LapGeom.hitPt, LapGeom.trace, MarkRealization.Cout]
              have hi0 : lg.idx 0 = ⟨0, by have := lg.hK4; omega⟩ := Fin.ext (Nat.zero_mod _)
              have hsh : lg.shiftAt (pi.mr t).h0 0 = 0 := by
                unfold LapGeom.shiftAt; rw [ite_eq_right (by rw [Nat.zero_mod]; have := lg.hK4; omega)]
              rw [hi0, hsh, zero_smul, add_zero]; module
            rw [hQu, hdiff]
            exact cone_domination_out hsign (pi.mr t).hη_pos hcone ((pi.mr t).hbase_sep _ hr1 hr2).2
        · exact pi.mm.hexit_anc s (pi.anchorOf u) hat (pi.mr t).Cout (pi.Q0 u)
            (pi.mr t).hCout_close (pi.Q0_close_anchor u)
    | pflip s =>
      have hsc : slotCount pi.N_lap v.1 = 2 := by unfold slotCount; rw [hr]
      have hp : v.1 = (gridOf m).gapLeft s := ((mainRole_pflip_iff v.1 s).mp hr).1
      by_cases hv0 : v.2.val = 0
      · have hQv : pi.Q0 v = pg.mainPt v.1 := by unfold Q0; rw [hr]; dsimp only; rw [ite_eq_left hv0]
        have hnotm_prev : ∀ i b a, mainRole ((gridOf m).mainPrev v.1) ≠ .mark i b a := by
          intro i b a hm
          have hn := (role_prev_of_mark hm).2.2.1; rw [(gridOf m).mainNext_mainPrev, hr] at hn; cases hn
        have hmin : pi.momDir ((stepPerm pi.N_lap).symm v) = mainInDir pg pi.bc.θ v.1 := by
          rw [stepPerm_symm_eq, dite_eq_right (by omega)]
          unfold momDir mainInDir; dsimp only
          cases hrp : mainRole ((gridOf m).mainPrev v.1) with
          | mark i b a => exact absurd hrp (hnotm_prev i b a)
          | plain =>
            dsimp only; rw [(gridOf m).mainNext_mainPrev, hr]
          | pflip t =>
            have hsc' : slotCount pi.N_lap ((gridOf m).mainPrev v.1) = 2 := by unfold slotCount; rw [hrp]
            dsimp only; congr 1; exact Fin.ext (by change (slotCount pi.N_lap ((gridOf m).mainPrev v.1) - 1) % 2 = 1; rw [hsc'])
          | qbend i hi isOut =>
            have hsc' : slotCount pi.N_lap ((gridOf m).mainPrev v.1) = 7 := by unfold slotCount; rw [hrp]
            dsimp only; congr 1; exact Fin.ext (by change (slotCount pi.N_lap ((gridOf m).mainPrev v.1) - 1) % 7 = 6; rw [hsc'])
          | sw _ _ => rfl
        have hmout : pi.momDir v = mainOutDir pg pi.bc.θ v.1 := by
          unfold momDir mainOutDir; rw [hr]; dsimp only; congr 1; exact Fin.ext (by dsimp only; rw [hv0]; rfl)
        rw [hQv, hmin, hmout]
        refine ⟨pi.bc.hmain_sup_0 v.1, fun u hu => ?_⟩
        apply pi.mm.hmain_anc v.1 (pi.anchorOf u) _ (pi.Q0 u) (pi.Q0_close_anchor u)
        unfold anchorOf
        cases hru : mainRole u.1 with
        | mark i b a =>
          dsimp only; split_ifs <;> simp only [anchorAtMain]
          · intro h; rw [h, hr] at hru; cases hru
          · rintro ⟨_, h⟩; have h1 := mainRole_markSite i b a; rw [h, hr] at h1; cases h1
        | pflip t =>
          dsimp only; split_ifs with hpf
          · simp [anchorAtMain]
          · simp only [anchorAtMain]; intro h
            have hst : mainRole ((gridOf m).gapLeft t) = .pflip t := by
              have hpt := ((mainRole_pflip_iff u.1 t).mp hru).1; rwa [← hpt]
            have hu0 : u.2.val = 0 := by tauto
            exact hu (vert_ext h (by omega))
        | qbend i hi isOut =>
          dsimp only; split_ifs
          · simp [anchorAtMain]
          · simp only [anchorAtMain]; intro h; rw [h, hr] at hru; cases hru
        | sw _ _ => dsimp only; simp only [anchorAtMain]; intro h; rw [h, hr] at hru; cases hru
        | plain => dsimp only; simp only [anchorAtMain]; intro h; rw [h, hr] at hru; cases hru
      · have hv1 : v.2.val = 1 := by have := v.2.isLt; omega
        have hs' : mainRole ((gridOf m).gapLeft s) = .pflip s := by rwa [← hp]
        have hQv : pi.Q0 v = anchorPt pg pi.bc.θ (.pflipMid s hs') := by
          unfold Q0 anchorPt; rw [hr]; dsimp only; rw [ite_eq_right hv0]
        have hsymm : (stepPerm pi.N_lap).symm v = ⟨v.1, ⟨0, by rw [hsc]; omega⟩⟩ := by
          rw [stepPerm_symm_eq, dite_eq_left (by omega)]; exact vert_ext rfl (by dsimp only; omega)
        have hmin : pi.momDir ((stepPerm pi.N_lap).symm v) =
            pFlipDir (pg.mainDirAng ((gridOf m).gapLeft s) + π / 2) pi.bc.θ 0 := by
          rw [hsymm]; unfold momDir; dsimp only; rw [hr]; rfl
        have hmout : pi.momDir v = pFlipDir (pg.mainDirAng ((gridOf m).gapLeft s) + π / 2) pi.bc.θ 1 := by
          unfold momDir; rw [hr]; dsimp only; congr 1; exact Fin.ext (by dsimp only; rw [hv1]; rfl)
        rw [hQv, hmin, hmout]
        refine ⟨pi.bc.hpflip_sup_0 s hs', fun u hu => ?_⟩
        apply pi.mm.hpflip_anc s hs' (pi.anchorOf u) _ (pi.Q0 u) (pi.Q0_close_anchor u)
        unfold anchorOf
        cases hru : mainRole u.1 with
        | pflip t =>
          dsimp only; split_ifs with hpf
          · intro h; cases h
            have hpu : u.1 = v.1 := by rw [((mainRole_pflip_iff u.1 s).mp hru).1, ← hp]
            have hscu : slotCount pi.N_lap u.1 = 2 := by unfold slotCount; rw [hru]
            exact hu (vert_ext hpu (by have := u.2.isLt; have := hpf.1; omega))
          · intro h; cases h
        | mark _ _ _ => dsimp only; split_ifs <;> (intro h; cases h)
        | qbend _ _ _ => dsimp only; split_ifs <;> (intro h; cases h)
        | sw _ _ => dsimp only; intro h; cases h
        | plain => dsimp only; intro h; cases h
    | qbend i hi isOut =>
      have hsc : slotCount pi.N_lap v.1 = 7 := by unfold slotCount; rw [hr]
      have hp : v.1 = (gridOf m).gapLeft (qbendGap i isOut) := (mainRole_qbend_iff v.1 i hi isOut).mp hr
      by_cases hv0 : v.2.val = 0
      · have hQv : pi.Q0 v = pg.mainPt v.1 := by
          unfold Q0; rw [hr]; dsimp only; rw [dite_eq_left (by omega : v.2.val < 7)]
          rw [show (⟨v.2.val, by omega⟩ : Fin 7) = ⟨0, by omega⟩ from Fin.ext hv0, qBendPt_zero, hp]
        have hnotm_prev : ∀ i' b' a', mainRole ((gridOf m).mainPrev v.1) ≠ .mark i' b' a' := by
          intro i' b' a' hm
          have hn := (role_prev_of_mark hm).2.2.1; rw [(gridOf m).mainNext_mainPrev, hr] at hn; cases hn
        have hmin : pi.momDir ((stepPerm pi.N_lap).symm v) = mainInDir pg pi.bc.θ v.1 := by
          rw [stepPerm_symm_eq, dite_eq_right (by omega)]
          unfold momDir mainInDir; dsimp only
          cases hrp : mainRole ((gridOf m).mainPrev v.1) with
          | mark i' b' a' => exact absurd hrp (hnotm_prev i' b' a')
          | plain => dsimp only; rw [(gridOf m).mainNext_mainPrev, hr]
          | pflip t =>
            have hsc' : slotCount pi.N_lap ((gridOf m).mainPrev v.1) = 2 := by unfold slotCount; rw [hrp]
            dsimp only; congr 1; exact Fin.ext (by change (slotCount pi.N_lap ((gridOf m).mainPrev v.1) - 1) % 2 = 1; rw [hsc'])
          | qbend i' hi' isOut' =>
            have hsc' : slotCount pi.N_lap ((gridOf m).mainPrev v.1) = 7 := by unfold slotCount; rw [hrp]
            dsimp only; congr 1; exact Fin.ext (by change (slotCount pi.N_lap ((gridOf m).mainPrev v.1) - 1) % 7 = 6; rw [hsc'])
          | sw _ _ => rfl
        have hmout : pi.momDir v = mainOutDir pg pi.bc.θ v.1 := by
          unfold momDir mainOutDir; rw [hr]; dsimp only; congr 1; exact Fin.ext (by dsimp only; rw [hv0]; rfl)
        rw [hQv, hmin, hmout]
        refine ⟨pi.bc.hmain_sup_0 v.1, fun u hu => ?_⟩
        apply pi.mm.hmain_anc v.1 (pi.anchorOf u) _ (pi.Q0 u) (pi.Q0_close_anchor u)
        unfold anchorOf
        cases hru : mainRole u.1 with
        | mark i' b' a' =>
          dsimp only; split_ifs <;> simp only [anchorAtMain]
          · intro h; rw [h, hr] at hru; cases hru
          · rintro ⟨_, h⟩; have h1 := mainRole_markSite i' b' a'; rw [h, hr] at h1; cases h1
        | pflip t =>
          dsimp only; split_ifs
          · simp [anchorAtMain]
          · simp only [anchorAtMain]; intro h; rw [h, hr] at hru; cases hru
        | qbend i' hi' isOut' =>
          dsimp only; split_ifs with hlt
          · simp [anchorAtMain]
          · simp only [anchorAtMain]; intro h
            have hscu : slotCount pi.N_lap u.1 = 7 := by unfold slotCount; rw [hru]
            have hu0 : u.2.val = 0 := by have := u.2.isLt; omega
            exact hu (vert_ext h (by omega))
        | sw _ _ => dsimp only; simp only [anchorAtMain]; intro h; rw [h, hr] at hru; cases hru
        | plain => dsimp only; simp only [anchorAtMain]; intro h; rw [h, hr] at hru; cases hru
      · have hv7 : v.2.val < 7 := hsc ▸ v.2.isLt
        let k : Fin 6 := ⟨v.2.val - 1, by omega⟩
        have hQv : pi.Q0 v = anchorPt pg pi.bc.θ (.qbendInt i hi isOut k) := by
          unfold Q0 anchorPt; rw [hr]; dsimp only; rw [dite_eq_left hv7]
          congr 1; exact Fin.ext (by simp [k]; omega)
        have hsymm : (stepPerm pi.N_lap).symm v = ⟨v.1, ⟨v.2.val - 1, by omega⟩⟩ := by
          rw [stepPerm_symm_eq, dite_eq_left (by omega)]
        have hmin : pi.momDir ((stepPerm pi.N_lap).symm v) =
            qDir (pg.mainDirAng ((gridOf m).gapLeft (qbendGap i isOut)) + π / 2) pi.bc.θ
              (qbendSign isOut) (perpAxis i) k.castSucc := by
          rw [hsymm]; unfold momDir; dsimp only; rw [hr]; dsimp only
          congr 1; exact Fin.ext (by simp [k, Nat.mod_eq_of_lt (by omega : v.2.val - 1 < 7)])
        have hmout : pi.momDir v =
            qDir (pg.mainDirAng ((gridOf m).gapLeft (qbendGap i isOut)) + π / 2) pi.bc.θ
              (qbendSign isOut) (perpAxis i) k.succ := by
          unfold momDir; rw [hr]; dsimp only
          congr 1; exact Fin.ext (by simp [k, Nat.mod_eq_of_lt hv7]; omega)
        rw [hQv, hmin, hmout]
        refine ⟨pi.bc.hqbend_sup_0 i hi isOut k, fun u hu => ?_⟩
        apply pi.mm.hqbend_anc i hi isOut k (pi.anchorOf u) _ (pi.Q0 u) (pi.Q0_close_anchor u)
        unfold anchorOf
        cases hru : mainRole u.1 with
        | qbend i' hi' isOut' =>
          dsimp only; split_ifs with hlt
          · intro h
            injection h with hi' his' hkeq
            subst hi'; subst his'
            have hv_eq : u.2.val - 1 = v.2.val - 1 := congrArg Fin.val hkeq
            have hpu : u.1 = v.1 := by rw [(mainRole_qbend_iff u.1 i' hi' isOut').mp hru, hp]; rfl
            exact hu (vert_ext hpu (by omega))
          · intro h; cases h
        | mark _ _ _ => dsimp only; split_ifs <;> (intro h; cases h)
        | pflip _ => dsimp only; split_ifs <;> (intro h; cases h)
        | sw _ _ => dsimp only; intro h; cases h
        | plain => dsimp only; intro h; cases h
    | plain =>
      have hsc : slotCount pi.N_lap v.1 = 1 := by unfold slotCount; rw [hr]
      have hv0 : v.2.val = 0 := by have := v.2.isLt; omega
      have hQv : pi.Q0 v = pg.mainPt v.1 := by unfold Q0; rw [hr]
      have hnot_at (u : Vert m pi.N_lap) (hu : u ≠ v) : ¬ anchorAtMain v.1 (pi.anchorOf u) := by
        unfold anchorOf
        cases hru : mainRole u.1 with
        | mark i b a =>
          dsimp only; split_ifs <;> simp only [anchorAtMain]
          · intro h; rw [h, hr] at hru; cases hru
          · rintro ⟨_, h⟩; have h1 := mainRole_markSite i b a; rw [h, hr] at h1; cases h1
        | pflip t =>
          dsimp only; split_ifs
          · simp [anchorAtMain]
          · simp only [anchorAtMain]; intro h; rw [h, hr] at hru; cases hru
        | qbend i hi isOut =>
          dsimp only; split_ifs
          · simp [anchorAtMain]
          · simp only [anchorAtMain]; intro h; rw [h, hr] at hru; cases hru
        | sw _ _ => dsimp only; simp only [anchorAtMain]; intro h; rw [h, hr] at hru; cases hru
        | plain =>
          dsimp only; simp only [anchorAtMain]; intro h
          have hscu : slotCount pi.N_lap u.1 = 1 := by unfold slotCount; rw [hru]
          exact hu (vert_ext h (by have := u.2.isLt; omega))
      -- Split on whether mainNext v.1 is a mark, mainPrev v.1 is a mark, or neither!
      by_cases hnext_mk : ∃ i b a, mainRole ((gridOf m).mainNext v.1) = .mark i b a
      · obtain ⟨i, b, a, hrn⟩ := hnext_mk
        have hpn := role_prev_of_mark hrn
        have hprev_eq : (gridOf m).mainPrev ((gridOf m).mainNext v.1) = v.1 := mainPrev_mainNext v.1
        rw [hprev_eq] at hpn
        have hp : v.1 = (gridOf m).mainPrev ((gridOf m).siteIdx (markSite i b a)) := by
          rw [← (mainRole_eq_mark_iff _ i b a).mp hrn, mainPrev_mainNext]
        have hsymm : (stepPerm pi.N_lap).symm v =
            ⟨(gridOf m).mainPrev v.1, ⟨0, slotCount_pos pi.N_lap _⟩⟩ := by
          rw [stepPerm_symm_eq, dite_eq_right (by omega)]
          have hsc' : slotCount pi.N_lap ((gridOf m).mainPrev v.1) = 1 := by unfold slotCount; rw [hpn.2.1]
          exact vert_ext rfl (by dsimp only; rw [hsc'])
        have hmin : pi.momDir ((stepPerm pi.N_lap).symm v) = pg.mainDir ((gridOf m).mainPrev v.1) := by
          rw [hsymm]; unfold momDir; dsimp only; rw [hpn.2.1]; dsimp only
          rw [(gridOf m).mainNext_mainPrev, hr]
        have hmout : pi.momDir v = (pi.mr (i, b, a)).dirIn := by
          unfold momDir; rw [hr]; dsimp only; rw [hrn]
        rw [hQv, hmin, hmout, hp]
        refine ⟨pi.mm.hprev_0 (markSite i b a) (pi.mr (i, b, a)).Cin (pi.mr (i, b, a)).hCin_close,
          fun u hu => pi.mm.hprev_anc (markSite i b a) (pi.anchorOf u) (hp ▸ hnot_at u hu)
            (pi.mr (i, b, a)).Cin (pi.Q0 u) (pi.mr (i, b, a)).hCin_close (pi.Q0_close_anchor u)⟩
      · have hnot_next : ∀ i b a, mainRole ((gridOf m).mainNext v.1) ≠ .mark i b a := by
          intro i b a h; exact hnext_mk ⟨i, b, a, h⟩
        have hmout_pg : pi.momDir v = pg.mainDir v.1 := by
          unfold momDir; rw [hr]; dsimp only
          cases hrn : mainRole ((gridOf m).mainNext v.1) with
          | mark i b a => exact absurd hrn (hnot_next i b a)
          | _ => rfl
        cases hrp : mainRole ((gridOf m).mainPrev v.1) with
        | mark i b a =>
          have hp : v.1 = (gridOf m).mainNext ((gridOf m).siteIdx (markSite i b a)) := by
            rw [← (mainRole_eq_mark_iff _ i b a).mp hrp, (gridOf m).mainNext_mainPrev]
          have hsc' : slotCount pi.N_lap ((gridOf m).mainPrev v.1) = pi.N_lap (i, b, a) * (gridOf m).K + 1 := by
            unfold slotCount; rw [hrp]
          have hmin : pi.momDir ((stepPerm pi.N_lap).symm v) = (pi.mr (i, b, a)).dirOut := by
            rw [stepPerm_symm_eq, dite_eq_right (by omega)]; unfold momDir; dsimp only; rw [hrp]; dsimp only
            rw [ite_eq_left (by rw [hsc']; omega)]
          rw [hQv, hmin, hmout_pg, hp]
          refine ⟨pi.mm.hnext_0 (markSite i b a) (pi.mr (i, b, a)).Cout (pi.mr (i, b, a)).hCout_close,
            fun u hu => pi.mm.hnext_anc (markSite i b a) (pi.anchorOf u) (hp ▸ hnot_at u hu)
              (pi.mr (i, b, a)).Cout (pi.Q0 u) (pi.mr (i, b, a)).hCout_close (pi.Q0_close_anchor u)⟩
        | pflip t =>
          have hmin : pi.momDir ((stepPerm pi.N_lap).symm v) = mainInDir pg pi.bc.θ v.1 := by
            rw [stepPerm_symm_eq, dite_eq_right (by omega)]; unfold momDir mainInDir; dsimp only; rw [hrp]; dsimp only
            have hsc' : slotCount pi.N_lap ((gridOf m).mainPrev v.1) = 2 := by unfold slotCount; rw [hrp]
            congr 1; exact Fin.ext (by change (slotCount pi.N_lap ((gridOf m).mainPrev v.1) - 1) % 2 = 1; rw [hsc'])
          have hmout : pi.momDir v = mainOutDir pg pi.bc.θ v.1 := by rw [hmout_pg]; unfold mainOutDir; rw [hr]
          rw [hQv, hmin, hmout]
          exact ⟨pi.bc.hmain_sup_0 v.1, fun u hu => pi.mm.hmain_anc v.1 (pi.anchorOf u)
            (hnot_at u hu) (pi.Q0 u) (pi.Q0_close_anchor u)⟩
        | qbend i' hi' isOut' =>
          have hmin : pi.momDir ((stepPerm pi.N_lap).symm v) = mainInDir pg pi.bc.θ v.1 := by
            rw [stepPerm_symm_eq, dite_eq_right (by omega)]; unfold momDir mainInDir; dsimp only; rw [hrp]; dsimp only
            have hsc' : slotCount pi.N_lap ((gridOf m).mainPrev v.1) = 7 := by unfold slotCount; rw [hrp]
            congr 1; exact Fin.ext (by change (slotCount pi.N_lap ((gridOf m).mainPrev v.1) - 1) % 7 = 6; rw [hsc'])
          have hmout : pi.momDir v = mainOutDir pg pi.bc.θ v.1 := by rw [hmout_pg]; unfold mainOutDir; rw [hr]
          rw [hQv, hmin, hmout]
          exact ⟨pi.bc.hmain_sup_0 v.1, fun u hu => pi.mm.hmain_anc v.1 (pi.anchorOf u)
            (hnot_at u hu) (pi.Q0 u) (pi.Q0_close_anchor u)⟩
        | sw _ _ =>
          have hmin : pi.momDir ((stepPerm pi.N_lap).symm v) = mainInDir pg pi.bc.θ v.1 := by
            rw [stepPerm_symm_eq, dite_eq_right (by omega)]; unfold momDir mainInDir; dsimp only; rw [hrp]
          have hmout : pi.momDir v = mainOutDir pg pi.bc.θ v.1 := by rw [hmout_pg]; unfold mainOutDir; rw [hr]
          rw [hQv, hmin, hmout]
          exact ⟨pi.bc.hmain_sup_0 v.1, fun u hu => pi.mm.hmain_anc v.1 (pi.anchorOf u)
            (hnot_at u hu) (pi.Q0 u) (pi.Q0_close_anchor u)⟩
        | plain =>
          have hmin : pi.momDir ((stepPerm pi.N_lap).symm v) = mainInDir pg pi.bc.θ v.1 := by
            rw [stepPerm_symm_eq, dite_eq_right (by omega)]; unfold momDir mainInDir; dsimp only; rw [hrp]; dsimp only
            rw [(gridOf m).mainNext_mainPrev, hr]
          have hmout : pi.momDir v = mainOutDir pg pi.bc.θ v.1 := by rw [hmout_pg]; unfold mainOutDir; rw [hr]
          rw [hQv, hmin, hmout]
          exact ⟨pi.bc.hmain_sup_0 v.1, fun u hu => pi.mm.hmain_anc v.1 (pi.anchorOf u)
            (hnot_at u hu) (pi.Q0 u) (pi.Q0_close_anchor u)⟩

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
/-- Construct all wall defining functions `G`, tangent subspaces `B`, and verify EVERY geometric
    hypothesis required by `build_convex_family`! -/
theorem build_walls :
    ∃ (G : Wall m pi.N_lap → E m → ℝ) (B : Vert m pi.N_lap → Submodule ℝ (E m)),
      (∀ wall, ContDiff ℝ ∞ (G wall)) ∧
      (∀ wall, ConvexOn ℝ univ (G wall)) ∧
      (∀ wall, G wall 0 < 0) ∧
      (∀ wall u, wallOf pi.N_lap u ≠ wall → G wall (pi.Q0 u) < 0) ∧
      Injective pi.Q0 ∧
      (∀ v, G (wallOf pi.N_lap v) (pi.Q0 v) = 0) ∧
      (∀ u v, fderiv ℝ (G (wallOf pi.N_lap u)) (pi.Q0 u) (pi.Q0 v - pi.Q0 u) ≤ 0) ∧
      (∀ u v, wallOf pi.N_lap v ≠ wallOf pi.N_lap u →
        fderiv ℝ (G (wallOf pi.N_lap u)) (pi.Q0 u) (pi.Q0 v - pi.Q0 u) < 0) ∧
      ((∑ v : Vert m pi.N_lap, Module.finrank ℝ (B v)) + Fintype.card (Fin (m + 1) × Bool) =
        Fintype.card (Vert m pi.N_lap) * m) ∧
      (∀ v, (∀ i b, mainRole v.1 ≠ .sw i b) →
        (∃ c : ℝ, pi.momDir ((stepPerm pi.N_lap).symm v) - pi.momDir v = c • pi.wallNormal (wallOf pi.N_lap v)) ∧
        ∀ z : B v, G (wallOf pi.N_lap v) (pi.Q0 v + z.val) = 0 ∧
          fderiv ℝ (G (wallOf pi.N_lap v)) (pi.Q0 v + z.val) = innerSL ℝ (pi.wallNormal (wallOf pi.N_lap v))) ∧
      (∀ (i : Fin (m + 1)) (b : Bool),
        let v_sw : Vert m pi.N_lap := ⟨(gridOf m).siteIdx (swSite i b), ⟨0, slotCount_pos pi.N_lap _⟩⟩
        let β := π / ((gridOf m).P : ℝ)
        let φ := pg.mainAng ((gridOf m).siteIdx (swSite i b))
        let e : E m := left2 φ
        let w : E m := -dir2 φ
        let σ : ℝ := if b then 1 else -1
        ∀ᶠ U in 𝓝 β, ∀ z : B v_sw,
          G (wallOf pi.N_lap v_sw) (pi.Q0 v_sw + pi.c_sw • swShift β e w σ U + z.val) = 0 ∧
          fderiv ℝ (G (wallOf pi.N_lap v_sw)) (pi.Q0 v_sw + pi.c_sw • swShift β e w σ U + z.val) =
            (cos (U - β))⁻¹ • innerSL ℝ (swNormal β e w σ U)) := by
  classical
  have hK := (gridOf m).K_ge
  have hKpos : 0 < (gridOf m).K := by omega
  -- 1. Build scaled convex switch wall for each (i, b) via `swWall_scaled`
  have hsw_ex (i : Fin (m + 1)) (b : Bool) :
      let v_sw : Vert m pi.N_lap := ⟨(gridOf m).siteIdx (swSite i b), ⟨0, slotCount_pos pi.N_lap _⟩⟩
      let β := π / ((gridOf m).P : ℝ)
      let φ := pg.mainAng ((gridOf m).siteIdx (swSite i b))
      let e : E m := left2 φ
      let w : E m := -dir2 φ
      let σ : ℝ := if b then 1 else -1
      ∃ W : E m → ℝ,
        ContDiff ℝ ∞ W ∧ ConvexOn ℝ univ W ∧
        W (pi.Q0 v_sw) = 0 ∧ fderiv ℝ W (pi.Q0 v_sw) = innerSL ℝ (-w) ∧
        W 0 < 0 ∧ (∀ u : Vert m pi.N_lap, u ≠ v_sw → W (pi.Q0 u) < 0) ∧
        ∀ᶠ U in 𝓝 β, ∀ z : E m, inner ℝ e z = 0 → inner ℝ w z = 0 →
          W (pi.Q0 v_sw + pi.c_sw • swShift β e w σ U + z) = 0 ∧
          fderiv ℝ W (pi.Q0 v_sw + pi.c_sw • swShift β e w σ U + z) =
            (cos (U - β))⁻¹ • innerSL ℝ (swNormal β e w σ U) := by
    intro v_sw β φ e w σ
    have hray := pg.site_switch_rays (m := m) (swSite i b)
    have hrad := pi.switch_radial_support i b
    have hee : inner ℝ e e = 1 := left2_norm_sq φ
    have hww : inner ℝ w w = 1 := by dsimp only [w]; rw [inner_neg_left, inner_neg_right, neg_neg, dir2_norm_sq]
    have hew : inner ℝ e w = 0 := by
      dsimp only [e, w]; rw [inner_neg_right, real_inner_comm, dir2_left2, sub_self, sin_zero, neg_zero]
    have hσ : σ ^ 2 = 1 := by cases b <;> simp [σ]
    let S_ne : Finset (Vert m pi.N_lap) := Finset.univ.filter (fun u => u ≠ v_sw)
    let pts : Finset (E m) := S_ne.image pi.Q0
    have hpts : ∀ p ∈ pts, inner ℝ (-w) (p - pi.Q0 v_sw) < 0 := by
      intro p hp
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hp
      exact hrad.2 u (Finset.mem_filter.mp hu).2
    obtain ⟨W, h1, h2, h3, h4, h5, h6, h7⟩ :=
      swWall_scaled pi.hc_sw hray.1 hray.2.1 hσ hee hww hew hrad.1 hpts
    refine ⟨W, h1, h2, h3, h4, h5, fun u hu => h6 (pi.Q0 u)
      (Finset.mem_image_of_mem pi.Q0 (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu⟩)), h7⟩
  choose Wsw hWsw using hsw_ex
  -- 2. Define G wall and B v
  let flatG (n base : E m) (y : E m) : ℝ := inner ℝ n (y - base)
  let G : Wall m pi.N_lap → E m → ℝ := fun wall =>
    match wall with
    | .lapWall i b a l => flatG (pi.wallNormal (.lapWall i b a l)) (pi.lapBasePt i b a l)
    | .single v =>
      match mainRole v.1 with
      | .sw i b => Wsw i b
      | .mark i b a =>
        if v.2.val = 0 ∨ v.2.val = pi.N_lap (i, b, a) * (gridOf m).K then
          flatG (pi.wallNormal (.single v)) (pi.Q0 v)
        else fun _ => (-1 : ℝ)
      | _ => flatG (pi.wallNormal (.single v)) (pi.Q0 v)
  let B : Vert m pi.N_lap → Submodule ℝ (E m) := fun v =>
    match mainRole v.1 with
    | .sw i b =>
      let φ := pg.mainAng ((gridOf m).siteIdx (swSite i b))
      LinearMap.ker (innerSL ℝ (left2 (m := m) φ)).toLinearMap ⊓
        LinearMap.ker (innerSL ℝ (-dir2 (m := m) φ)).toLinearMap
    | _ => LinearMap.ker (innerSL ℝ (pi.wallNormal (wallOf pi.N_lap v))).toLinearMap
  -- Flat affine helper lemmas
  have hflat_sm (n base : E m) : ContDiff ℝ ∞ (flatG n base) :=
    (innerSL ℝ n).contDiff.comp (contDiff_id.sub contDiff_const)
  have hflat_conv (n base : E m) : ConvexOn ℝ univ (flatG n base) := by
    refine ⟨convex_univ, fun x _ y _ a b _ _ hab => ?_⟩
    unfold flatG; simp only [smul_eq_mul]
    have h1 : a • x + b • y - base = a • (x - base) + b • (y - base) := by
      calc a • x + b • y - base = a • x + b • y - (a + b) • base := by rw [hab, one_smul]
        _ = a • (x - base) + b • (y - base) := by module
    rw [h1, inner_add_right, inner_smul_right, inner_smul_right]
  have hflat_fderiv (n base x : E m) : fderiv ℝ (flatG n base) x = innerSL ℝ n := by
    have hd : HasFDerivAt (flatG n base) ((innerSL ℝ n).comp (ContinuousLinearMap.id ℝ (E m))) x :=
      (innerSL ℝ n).hasFDerivAt.comp x ((hasFDerivAt_id (𝕜 := ℝ) x).sub_const base)
    simpa using hd.fderiv
  have hflat_sup := pi.flat_wall_support
  -- Helper: if wallOf u = .single v, then u = v and v is NOT an internal mark vertex
  have hwall_single_imp {u v : Vert m pi.N_lap} (h : wallOf pi.N_lap u = .single v) :
      u = v ∧ ∀ i b a, mainRole v.1 = .mark i b a →
        v.2.val = 0 ∨ v.2.val = pi.N_lap (i, b, a) * (gridOf m).K := by
    unfold wallOf at h
    cases hr : mainRole u.1 <;> rw [hr] at h <;> dsimp only at h
    · split_ifs at h with h0N
      cases h; exact ⟨rfl, fun i' b' a' hr' => by rw [hr] at hr'; cases hr'; exact h0N⟩
    · cases h; exact ⟨rfl, fun _ _ _ hr' => by rw [hr] at hr'; cases hr'⟩
    · cases h; exact ⟨rfl, fun _ _ _ hr' => by rw [hr] at hr'; cases hr'⟩
    · cases h; exact ⟨rfl, fun _ _ _ hr' => by rw [hr] at hr'; cases hr'⟩
    · cases h; exact ⟨rfl, fun _ _ _ hr' => by rw [hr] at hr'; cases hr'⟩
  -- Helper: G (wallOf v) (Q0 v) = 0
  have hW_z (v : Vert m pi.N_lap) : G (wallOf pi.N_lap v) (pi.Q0 v) = 0 := by
    unfold wallOf
    cases hr : mainRole v.1 with
    | mark i b a =>
      dsimp only
      by_cases h0N : v.2.val = 0 ∨ v.2.val = pi.N_lap (i, b, a) * (gridOf m).K
      · rw [ite_eq_left h0N]; dsimp only [G]; rw [hr]; dsimp only; rw [ite_eq_left h0N]
        unfold flatG; rw [sub_self, inner_zero_right]
      · rw [ite_eq_right h0N]; dsimp only [G, flatG, wallNormal, lapBasePt]
        have hQv : pi.Q0 v = (pg.toLapGeom (m := m) (markSite i b a)).hitPt (pi.w_mark (i, b, a))
            (pi.mr (i, b, a)).h0 ((pi.mr (i, b, a)).u (v.2.val / (gridOf m).K)) (v.2.val % (gridOf m).K) := by
          unfold Q0; rw [hr]; dsimp only; rw [ite_eq_right (fun h => h0N (Or.inl h)), ite_eq_right (fun h => h0N (Or.inr h))]
        rw [hQv]; dsimp only [LapGeom.hitPt]
        let s := markSite i b a
        let lg := pg.toLapGeom (m := m) s
        let l : Fin (gridOf m).K := ⟨v.2.val % (gridOf m).K, Nat.mod_lt _ hKpos⟩
        have hidx : lg.idx (v.2.val % (gridOf m).K) = l := Fin.ext (Nat.mod_eq_of_lt (Nat.mod_lt _ hKpos))
        have hsh : lg.shiftAt (pi.mr (i, b, a)).h0 (v.2.val % (gridOf m).K) =
            lg.shiftAt (pi.mr (i, b, a)).h0 l.val := rfl
        change inner ℝ (dir2 (m := m) (lg.φ l))
          ((lg.V (lg.idx (v.2.val % (gridOf m).K)) + lg.shiftAt (pi.mr (i, b, a)).h0 (v.2.val % (gridOf m).K) • dir2 (lg.φ (lg.idx (v.2.val % (gridOf m).K))) +
            lg.trace (pi.w_mark (i, b, a)) (pi.mr (i, b, a)).h0 ((pi.mr (i, b, a)).u (v.2.val / (gridOf m).K)) (v.2.val % (gridOf m).K) •
              left2 (lg.φ (lg.idx (v.2.val % (gridOf m).K)))) -
            (lg.V l + lg.shiftAt (pi.mr (i, b, a)).h0 l.val • dir2 (lg.φ l))) = 0
        rw [hidx, hsh, add_sub_cancel_left, inner_smul_right, dir2_left2, sub_self, sin_zero, mul_zero]
    | sw i b =>
      dsimp only [G]; rw [hr]; dsimp only
      have hp : v.1 = (gridOf m).siteIdx (swSite i b) := (mainRole_eq_sw_iff v.1 i b).mp hr
      have hsc : slotCount pi.N_lap v.1 = 1 := by unfold slotCount; rw [hr]
      have hv_eq : v = ⟨(gridOf m).siteIdx (swSite i b), ⟨0, slotCount_pos pi.N_lap _⟩⟩ :=
        vert_ext hp (by have := v.2.isLt; dsimp only; omega)
      rw [hv_eq]; exact (hWsw i b).2.2.1
    | pflip _ => dsimp only [G]; rw [hr]; dsimp only; unfold flatG; rw [sub_self, inner_zero_right]
    | qbend _ _ _ => dsimp only [G]; rw [hr]; dsimp only; unfold flatG; rw [sub_self, inner_zero_right]
    | plain => dsimp only [G]; rw [hr]; dsimp only; unfold flatG; rw [sub_self, inner_zero_right]
  -- Helper: hW_sep
  have hW_sep (wall : Wall m pi.N_lap) (u : Vert m pi.N_lap) (hu : wallOf pi.N_lap u ≠ wall) :
      G wall (pi.Q0 u) < 0 := by
    cases wall with
    | lapWall i b a l => exact (hflat_sup.1 i b a l).2 u hu
    | single v =>
      dsimp only [G]
      cases hr : mainRole v.1 with
      | sw i b =>
        dsimp only
        have hp : v.1 = (gridOf m).siteIdx (swSite i b) := (mainRole_eq_sw_iff v.1 i b).mp hr
        have hsc : slotCount pi.N_lap v.1 = 1 := by unfold slotCount; rw [hr]
        have hv_eq : v = ⟨(gridOf m).siteIdx (swSite i b), ⟨0, slotCount_pos pi.N_lap _⟩⟩ :=
          vert_ext hp (by have := v.2.isLt; dsimp only; omega)
        have hne : u ≠ ⟨(gridOf m).siteIdx (swSite i b), ⟨0, slotCount_pos pi.N_lap _⟩⟩ := by
          intro h; apply hu; rw [h, ← hv_eq]; unfold wallOf; rw [hr]
        exact (hWsw i b).2.2.2.2.2.1 u hne
      | mark i b a =>
        dsimp only
        by_cases h0N : v.2.val = 0 ∨ v.2.val = pi.N_lap (i, b, a) * (gridOf m).K
        · rw [ite_eq_left h0N]
          have hne : u ≠ v := by
            intro h; subst h; apply hu; unfold wallOf; rw [hr]; dsimp only; rw [ite_eq_left h0N]
          exact (hflat_sup.2 v (by intro _ _ h; rw [hr] at h; cases h)
            (fun i' b' a' hr' => by rw [hr] at hr'; cases hr'; exact h0N)).2 u hne
        · rw [ite_eq_right h0N]; norm_num
      | pflip _ =>
        have hne : u ≠ v := by intro h; subst h; apply hu; unfold wallOf; rw [hr]
        exact (hflat_sup.2 v (by intro _ _ h; rw [hr] at h; cases h) (fun _ _ _ hr' => by rw [hr] at hr'; cases hr')).2 u hne
      | qbend _ _ _ =>
        have hne : u ≠ v := by intro h; subst h; apply hu; unfold wallOf; rw [hr]
        exact (hflat_sup.2 v (by intro _ _ h; rw [hr] at h; cases h) (fun _ _ _ hr' => by rw [hr] at hr'; cases hr')).2 u hne
      | plain =>
        have hne : u ≠ v := by intro h; subst h; apply hu; unfold wallOf; rw [hr]
        exact (hflat_sup.2 v (by intro _ _ h; rw [hr] at h; cases h) (fun _ _ _ hr' => by rw [hr] at hr'; cases hr')).2 u hne
  -- Smoothness, convexity, origin negativity
  have hW_sm (wall : Wall m pi.N_lap) : ContDiff ℝ ∞ (G wall) := by
    cases wall with
    | lapWall i b a l => exact hflat_sm _ _
    | single v =>
      dsimp only [G]
      cases hr : mainRole v.1 with
      | sw i b => exact (hWsw i b).1
      | mark i b a =>
        dsimp only; split_ifs
        · exact hflat_sm _ _
        · exact contDiff_const
      | _ => exact hflat_sm _ _
  have hW_conv (wall : Wall m pi.N_lap) : ConvexOn ℝ univ (G wall) := by
    cases wall with
    | lapWall i b a l => exact hflat_conv _ _
    | single v =>
      dsimp only [G]
      cases hr : mainRole v.1 with
      | sw i b => exact (hWsw i b).2.1
      | mark i b a =>
        dsimp only; split_ifs
        · exact hflat_conv _ _
        · exact convexOn_const (-1 : ℝ) convex_univ
      | _ => exact hflat_conv _ _
  have hW_0 (wall : Wall m pi.N_lap) : G wall 0 < 0 := by
    cases wall with
    | lapWall i b a l => exact (hflat_sup.1 i b a l).1
    | single v =>
      dsimp only [G]
      cases hr : mainRole v.1 with
      | sw i b => exact (hWsw i b).2.2.2.2.1
      | mark i b a =>
        dsimp only
        by_cases h0N : v.2.val = 0 ∨ v.2.val = pi.N_lap (i, b, a) * (gridOf m).K
        · rw [ite_eq_left h0N]
          exact (hflat_sup.2 v (by intro _ _ h; rw [hr] at h; cases h)
            (fun i' b' a' hr' => by rw [hr] at hr'; cases hr'; exact h0N)).1
        · rw [ite_eq_right h0N]; norm_num
      | pflip _ =>
        exact (hflat_sup.2 v (by intro _ _ h; rw [hr] at h; cases h)
          (fun _ _ _ hr' => by rw [hr] at hr'; cases hr')).1
      | qbend _ _ _ =>
        exact (hflat_sup.2 v (by intro _ _ h; rw [hr] at h; cases h)
          (fun _ _ _ hr' => by rw [hr] at hr'; cases hr')).1
      | plain =>
        exact (hflat_sup.2 v (by intro _ _ h; rw [hr] at h; cases h)
          (fun _ _ _ hr' => by rw [hr] at hr'; cases hr')).1
  -- Injectivity of Q0
  have hQ_inj : Injective pi.Q0 := by
    intro u v hQ
    by_contra hne
    by_cases hw : wallOf pi.N_lap u = wallOf pi.N_lap v
    · cases hwu : wallOf pi.N_lap u with
      | single w =>
        have hu := (hwall_single_imp hwu).1
        have hv := (hwall_single_imp (hw.symm.trans hwu)).1
        exact hne (hu.trans hv.symm)
      | lapWall i b a l =>
        have hlap_vert (x : Vert m pi.N_lap) (hx : wallOf pi.N_lap x = .lapWall i b a l) :
            mainRole x.1 = .mark i b a ∧ x.2.val ≠ 0 ∧
            x.2.val ≠ pi.N_lap (i, b, a) * (gridOf m).K ∧ x.2.val % (gridOf m).K = l.val := by
          unfold wallOf at hx
          cases hr : mainRole x.1 <;> rw [hr] at hx <;> dsimp only at hx
          · split_ifs at hx with h0N
            cases hx
            exact ⟨rfl, fun h => h0N (Or.inl h), fun h => h0N (Or.inr h), rfl⟩
          · cases hx
          · cases hx
          · cases hx
          · cases hx
        obtain ⟨hru, hu0, huN, hum⟩ := hlap_vert u hwu
        obtain ⟨hrv, hv0, hvN, hvm⟩ := hlap_vert v (hw.symm.trans hwu)
        have hscu : slotCount pi.N_lap u.1 = pi.N_lap (i, b, a) * (gridOf m).K + 1 := by
          unfold slotCount; rw [hru]
        have hscv : slotCount pi.N_lap v.1 = pi.N_lap (i, b, a) * (gridOf m).K + 1 := by
          unfold slotCount; rw [hrv]
        have hpu : u.1 = (gridOf m).siteIdx (markSite i b a) := (mainRole_eq_mark_iff u.1 i b a).mp hru
        have hpv : v.1 = (gridOf m).siteIdx (markSite i b a) := (mainRole_eq_mark_iff v.1 i b a).mp hrv
        have hdiv_ne : u.2.val / (gridOf m).K ≠ v.2.val / (gridOf m).K := by
          intro hdiv
          apply hne
          exact vert_ext (hpu.trans hpv.symm) (by
            have h1 := Nat.div_add_mod u.2.val (gridOf m).K
            have h2 := Nat.div_add_mod v.2.val (gridOf m).K
            rw [hdiv, hum, ← hvm] at h1; omega)
        have hQu : pi.Q0 u = (pg.toLapGeom (m := m) (markSite i b a)).hitPt (pi.w_mark (i, b, a))
            (pi.mr (i, b, a)).h0 ((pi.mr (i, b, a)).u (u.2.val / (gridOf m).K)) l.val := by
          unfold Q0; rw [hru]; dsimp only; rw [ite_eq_right hu0, ite_eq_right huN, hum]
        have hQv : pi.Q0 v = (pg.toLapGeom (m := m) (markSite i b a)).hitPt (pi.w_mark (i, b, a))
            (pi.mr (i, b, a)).h0 ((pi.mr (i, b, a)).u (v.2.val / (gridOf m).K)) l.val := by
          unfold Q0; rw [hrv]; dsimp only; rw [ite_eq_right hv0, ite_eq_right hvN, hvm]
        have hu_div : u.2.val / (gridOf m).K < pi.N_lap (i, b, a) :=
          Nat.div_lt_of_lt_mul (by rw [mul_comm]; have := u.2.isLt; omega)
        have hv_div : v.2.val / (gridOf m).K < pi.N_lap (i, b, a) :=
          Nat.div_lt_of_lt_mul (by rw [mul_comm]; have := v.2.isLt; omega)
        exact (pi.mr (i, b, a)).hinj_wall l.val l.isLt _ hu_div _ hv_div hdiv_ne
          (hQu.symm.trans (hQ.trans hQv))
    · have hneg := hW_sep (wallOf pi.N_lap v) u hw
      rw [hQ, hW_z v] at hneg
      exact lt_irrefl _ hneg
  -- First-order convex support inequality -> hW_le and hW_lt
  have hconv_le {f : E m → ℝ} (hsm : ContDiff ℝ ∞ f) (hconv : ConvexOn ℝ univ f) (x y : E m) :
      fderiv ℝ f x (y - x) ≤ f y - f x := by
    let g : ℝ → ℝ := fun t => f (x + t • (y - x))
    have hdg : HasDerivAt g (fderiv ℝ f x (y - x)) 0 := by
      have h1 : HasDerivAt (fun t : ℝ => x + t • (y - x)) (y - x) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (y - x)).const_add x
      have hf : HasFDerivAt f (fderiv ℝ f x) (x + (0 : ℝ) • (y - x)) := by
        rw [zero_smul, add_zero]; exact (hsm.contDiffAt.differentiableAt (by simp)).hasFDerivAt
      exact hf.comp_hasDerivAt 0 h1
    have hslope : Tendsto (fun t : ℝ => (g t - g 0) / t) (𝓝[>] 0) (𝓝 (fderiv ℝ f x (y - x))) := by
      simpa [slope_def_field, div_eq_inv_mul, g] using hdg.tendsto_slope_zero_right
    have hle : ∀ᶠ t : ℝ in 𝓝[>] 0, (g t - g 0) / t ≤ f y - f x := by
      filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with t ht
      have hlin : x + t • (y - x) = (1 - t) • x + t • y := by module
      have hc := hconv.2 (mem_univ x) (mem_univ y) (show 0 ≤ 1 - t by linarith [ht.2]) (le_of_lt ht.1) (by ring)
      simp only [smul_eq_mul] at hc
      have hgt : g t ≤ (1 - t) * f x + t * f y := by simpa [g, hlin] using hc
      have hg0 : g 0 = f x := by simp [g]
      rw [hg0, div_le_iff₀ ht.1]; linarith
    exact le_of_tendsto hslope hle
  have hW_le (u v : Vert m pi.N_lap) :
      fderiv ℝ (G (wallOf pi.N_lap u)) (pi.Q0 u) (pi.Q0 v - pi.Q0 u) ≤ 0 := by
    have h := hconv_le (hW_sm (wallOf pi.N_lap u)) (hW_conv (wallOf pi.N_lap u)) (pi.Q0 u) (pi.Q0 v)
    rw [hW_z u, sub_zero] at h
    by_cases hw : wallOf pi.N_lap v = wallOf pi.N_lap u
    · have hz : G (wallOf pi.N_lap u) (pi.Q0 v) = 0 := by rw [← hw]; exact hW_z v
      rw [hz] at h; exact h
    · exact h.trans (le_of_lt (hW_sep (wallOf pi.N_lap u) v hw))
  have hW_lt (u v : Vert m pi.N_lap) (huv : wallOf pi.N_lap v ≠ wallOf pi.N_lap u) :
      fderiv ℝ (G (wallOf pi.N_lap u)) (pi.Q0 u) (pi.Q0 v - pi.Q0 u) < 0 := by
    have h := hconv_le (hW_sm (wallOf pi.N_lap u)) (hW_conv (wallOf pi.N_lap u)) (pi.Q0 u) (pi.Q0 v)
    rw [hW_z u, sub_zero] at h
    exact h.trans_lt (hW_sep (wallOf pi.N_lap u) v huv)
  -- Flat walls: affine vanishing & fderiv along B v
  have hFlat_G (v : Vert m pi.N_lap) (hnsw : ∀ i b, mainRole v.1 ≠ .sw i b) (z : B v) :
      G (wallOf pi.N_lap v) (pi.Q0 v + z.val) = 0 ∧
      fderiv ℝ (G (wallOf pi.N_lap v)) (pi.Q0 v + z.val) =
        innerSL ℝ (pi.wallNormal (wallOf pi.N_lap v)) := by
    have hB_eq : B v = LinearMap.ker (innerSL ℝ (pi.wallNormal (wallOf pi.N_lap v))).toLinearMap := by
      dsimp only [B]
      cases hr : mainRole v.1 with
      | sw i b => exact absurd hr (hnsw i b)
      | _ => rfl
    have hmem : inner ℝ (pi.wallNormal (wallOf pi.N_lap v)) z.val = 0 := by
      let zv : E m := z.val
      have hz : zv ∈ B v := z.property
      rw [hB_eq] at hz
      exact hz
    have hG_flat : ∃ base : E m, G (wallOf pi.N_lap v) = flatG (pi.wallNormal (wallOf pi.N_lap v)) base := by
      unfold wallOf
      cases hr : mainRole v.1 with
      | sw i b => exact absurd hr (hnsw i b)
      | mark i b a =>
        dsimp only
        by_cases h0N : v.2.val = 0 ∨ v.2.val = pi.N_lap (i, b, a) * (gridOf m).K
        · rw [ite_eq_left h0N]; refine ⟨pi.Q0 v, ?_⟩
          dsimp only [G]; rw [hr]; dsimp only; rw [ite_eq_left h0N]
        · rw [ite_eq_right h0N]; exact ⟨pi.lapBasePt i b a _, rfl⟩
      | pflip _ => exact ⟨pi.Q0 v, by dsimp only [G]; rw [hr]⟩
      | qbend _ _ _ => exact ⟨pi.Q0 v, by dsimp only [G]; rw [hr]⟩
      | plain => exact ⟨pi.Q0 v, by dsimp only [G]; rw [hr]⟩
    obtain ⟨base, hGeq⟩ := hG_flat
    refine ⟨?_, ?_⟩
    · have hz0 := hW_z v
      rw [hGeq] at hz0 ⊢
      unfold flatG at hz0 ⊢
      have hadd : pi.Q0 v + z.val - base = (pi.Q0 v - base) + z.val := by abel
      rw [hadd, inner_add_right, hz0, hmem, add_zero]
    · rw [hGeq]; exact hflat_fderiv _ _ _
  -- Flat walls: momentum jump parallel to wallNormal
  have hFlat_parallel (v : Vert m pi.N_lap) (hnsw : ∀ i b, mainRole v.1 ≠ .sw i b) :
      ∃ c : ℝ, pi.momDir ((stepPerm pi.N_lap).symm v) - pi.momDir v =
        c • pi.wallNormal (wallOf pi.N_lap v) := by
    cases hwu : wallOf pi.N_lap v with
    | single w =>
      have hv := (hwall_single_imp hwu).1
      subst hv
      exact ⟨1, by unfold wallNormal; rw [one_smul]⟩
    | lapWall i b a l =>
      have hv_lap : mainRole v.1 = .mark i b a ∧ v.2.val ≠ 0 ∧
          v.2.val ≠ pi.N_lap (i, b, a) * (gridOf m).K ∧ v.2.val % (gridOf m).K = l.val := by
        unfold wallOf at hwu
        cases hr : mainRole v.1 <;> rw [hr] at hwu <;> dsimp only at hwu
        · split_ifs at hwu with h0N
          cases hwu
          exact ⟨rfl, fun h => h0N (Or.inl h), fun h => h0N (Or.inr h), rfl⟩
        · cases hwu
        · cases hwu
        · cases hwu
        · cases hwu
      obtain ⟨hr, hv0, hvN, hmod⟩ := hv_lap
      have hsc : slotCount pi.N_lap v.1 = pi.N_lap (i, b, a) * (gridOf m).K + 1 := by
        unfold slotCount; rw [hr]
      have hprev_v : (stepPerm pi.N_lap).symm v = ⟨v.1, ⟨v.2.val - 1, by have := v.2.isLt; omega⟩⟩ := by
        rw [stepPerm_symm_eq, dite_eq_left (by omega)]
      have hmod_prev : (⟨(v.2.val - 1) % (gridOf m).K, Nat.mod_lt _ hKpos⟩ : Fin (gridOf m).K) =
          (gridOf m).lapPrev l := by
        apply Fin.ext
        change (v.2.val - 1) % (gridOf m).K = (l.val + (gridOf m).K - 1) % (gridOf m).K
        have hdiv := Nat.div_add_mod v.2.val (gridOf m).K
        by_cases h0 : v.2.val % (gridOf m).K = 0
        · have hdiv' : (v.2.val / (gridOf m).K) * (gridOf m).K = v.2.val := by rw [mul_comm]; omega
          have hq : 1 ≤ v.2.val / (gridOf m).K := by
            by_contra hlt'; push Not at hlt'
            have hz := Nat.lt_one_iff.mp hlt'
            rw [hz, zero_mul] at hdiv'; exact hv0 hdiv'.symm
          have heq : v.2.val - 1 = ((gridOf m).K - 1) + (v.2.val / (gridOf m).K - 1) * (gridOf m).K := by
            have : (v.2.val / (gridOf m).K - 1 + 1) * (gridOf m).K = (v.2.val / (gridOf m).K) * (gridOf m).K := by
              rw [Nat.sub_add_cancel hq]
            rw [add_mul, one_mul, hdiv'] at this; omega
          rw [heq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega), ← hmod, h0, zero_add,
              Nat.mod_eq_of_lt (by omega)]
        · have heq : v.2.val - 1 = (v.2.val % (gridOf m).K - 1) + (v.2.val / (gridOf m).K) * (gridOf m).K := by
            rw [mul_comm]; omega
          have heq2 : l.val + (gridOf m).K - 1 = (v.2.val % (gridOf m).K - 1) + 1 * (gridOf m).K := by
            rw [← hmod, one_mul]; omega
          rw [heq, heq2, Nat.add_mul_mod_self_right, Nat.add_mul_mod_self_right]
      have hm_out : pi.momDir v = pg.lapDir (markSite i b a) l := by
        unfold momDir; rw [hr]; dsimp only; rw [ite_eq_right hvN]
        exact congrArg (pg.lapDir (markSite i b a)) (Fin.ext hmod)
      have hm_in : pi.momDir ((stepPerm pi.N_lap).symm v) = pg.lapDir (markSite i b a) ((gridOf m).lapPrev l) := by
        rw [hprev_v]; unfold momDir; dsimp only; rw [hr]; dsimp only
        rw [ite_eq_right (by have := v.2.isLt; omega)]
        exact congrArg (pg.lapDir (markSite i b a)) hmod_prev
      rw [hm_in, hm_out]
      exact ⟨_, (pg.lap_turn_eq (m := m) (markSite i b a) l).1⟩
  -- Dimension count: ∑ finrank (B v) + |J m| = |Vert| * m
  have hdim : (∑ v : Vert m pi.N_lap, Module.finrank ℝ (B v)) + Fintype.card (Fin (m + 1) × Bool) =
      Fintype.card (Vert m pi.N_lap) * m := by
    have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr (NeZero.ne m)
    let isSw : Vert m pi.N_lap → Prop := fun v => ∃ i b, mainRole v.1 = .sw i b
    let S : Finset (Vert m pi.N_lap) := Finset.univ.filter isSw
    have hfr (v : Vert m pi.N_lap) :
        Module.finrank ℝ (B v) + (if v ∈ S then 1 else 0) = m := by
      by_cases hvs : v ∈ S
      · obtain ⟨i, b, hr⟩ := (Finset.mem_filter.mp hvs).2
        rw [ite_eq_left hvs]
        have hBv : B v = LinearMap.ker (innerSL ℝ (left2 (m := m) (pg.mainAng ((gridOf m).siteIdx (swSite i b))))).toLinearMap ⊓
            LinearMap.ker (innerSL ℝ (-dir2 (m := m) (pg.mainAng ((gridOf m).siteIdx (swSite i b))))).toLinearMap := by
          dsimp only [B]; rw [hr]
        rw [hBv, ker_switch_finrank (left2_norm_sq _)
          (by rw [inner_neg_left, inner_neg_right, neg_neg, dir2_norm_sq])
          (by rw [inner_neg_right, real_inner_comm, dir2_left2, sub_self, sin_zero, neg_zero])]
        omega
      · rw [ite_eq_right hvs]
        have hnsw : ∀ i b, mainRole v.1 ≠ .sw i b := fun i b h =>
          hvs (Finset.mem_filter.mpr ⟨Finset.mem_univ _, i, b, h⟩)
        have hBv : B v = LinearMap.ker (innerSL ℝ (pi.wallNormal (wallOf pi.N_lap v))).toLinearMap := by
          dsimp only [B]
          cases hr : mainRole v.1 with
          | sw i b => exact absurd hr (hnsw i b)
          | _ => rfl
        have hne0 : pi.wallNormal (wallOf pi.N_lap v) ≠ 0 := by
          intro h0
          have hlt := hW_lt v (stepPerm pi.N_lap v) (wallOf_step_ne pi.N_lap v)
          have hfd := (hFlat_G v hnsw 0).2
          change fderiv ℝ (G (wallOf pi.N_lap v)) (pi.Q0 v + 0) = _ at hfd
          rw [add_zero, h0, map_zero] at hfd
          rw [hfd, zero_apply] at hlt
          exact lt_irrefl _ hlt
        rw [hBv, ker_innerSL_finrank hne0, add_zero]
    have hsum : (∑ v : Vert m pi.N_lap, Module.finrank ℝ (B v)) + S.card =
        Fintype.card (Vert m pi.N_lap) * m := by
      have h1 : ∑ v : Vert m pi.N_lap, (Module.finrank ℝ (B v) + (if v ∈ S then 1 else 0)) =
          ∑ _v : Vert m pi.N_lap, m := Finset.sum_congr rfl (fun v _ => hfr v)
      rw [Finset.sum_add_distrib, Finset.sum_boole, Nat.cast_id, Finset.filter_mem_eq_inter,
          Finset.univ_inter, Finset.sum_const, Finset.card_univ, smul_eq_mul] at h1
      exact h1
    have hScard : S.card = Fintype.card (Fin (m + 1) × Bool) := by
      let f : Fin (m + 1) × Bool → Vert m pi.N_lap := fun p =>
        ⟨(gridOf m).siteIdx (swSite p.1 p.2), ⟨0, slotCount_pos pi.N_lap _⟩⟩
      have hS_eq : S = Finset.univ.image f := by
        ext v
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, isSw]
        constructor
        · rintro ⟨i, b, hr⟩
          refine ⟨(i, b), ?_⟩
          have hp := (mainRole_eq_sw_iff v.1 i b).mp hr
          have hsc : slotCount pi.N_lap v.1 = 1 := by unfold slotCount; rw [hr]
          exact vert_ext hp.symm (by have := v.2.isLt; dsimp only [f]; omega)
        · rintro ⟨⟨i, b⟩, rfl⟩
          exact ⟨i, b, mainRole_swSite i b⟩
      have hf_inj : Injective f := by
        intro ⟨i₁, b₁⟩ ⟨i₂, b₂⟩ h
        have h1 : (gridOf m).siteIdx (swSite i₁ b₁) = (gridOf m).siteIdx (swSite i₂ b₂) := congrArg Sigma.fst h
        have hm := congrArg mainRole h1
        rw [mainRole_swSite, mainRole_swSite] at hm
        cases hm; rfl
      rw [hS_eq, Finset.card_image_of_injective _ hf_inj, Finset.card_univ]
    rw [← hScard]; exact hsum
  -- Switch walls: exact `G` and `fderiv` along `B v_sw`
  have hSw_G (i : Fin (m + 1)) (b : Bool) :
      let v_sw : Vert m pi.N_lap := ⟨(gridOf m).siteIdx (swSite i b), ⟨0, slotCount_pos pi.N_lap _⟩⟩
      let β := π / ((gridOf m).P : ℝ)
      let φ := pg.mainAng ((gridOf m).siteIdx (swSite i b))
      let e : E m := left2 φ
      let w : E m := -dir2 φ
      let σ : ℝ := if b then 1 else -1
      ∀ᶠ U in 𝓝 β, ∀ z : B v_sw,
        G (wallOf pi.N_lap v_sw) (pi.Q0 v_sw + pi.c_sw • swShift β e w σ U + z.val) = 0 ∧
        fderiv ℝ (G (wallOf pi.N_lap v_sw)) (pi.Q0 v_sw + pi.c_sw • swShift β e w σ U + z.val) =
          (cos (U - β))⁻¹ • innerSL ℝ (swNormal β e w σ U) := by
    intro v_sw β φ e w σ
    have hwall_sw : G (wallOf pi.N_lap v_sw) = Wsw i b := by
      unfold wallOf; dsimp only [v_sw]; rw [mainRole_swSite i b]; dsimp only [G]; rw [mainRole_swSite i b]
    have hB_sw : B v_sw = LinearMap.ker (innerSL ℝ e).toLinearMap ⊓
        LinearMap.ker (innerSL ℝ w).toLinearMap := by
      dsimp only [B, v_sw]; rw [mainRole_swSite i b]
    rw [hwall_sw]
    filter_upwards [(hWsw i b).2.2.2.2.2.2] with U hU z
    let zv : E m := z.val
    have hz : zv ∈ B v_sw := z.property
    rw [hB_sw] at hz
    exact hU zv hz.1 hz.2
  exact ⟨G, B, hW_sm, hW_conv, hW_0, hW_sep, hQ_inj, hW_z, hW_le, hW_lt, hdim,
    fun v hnsw => ⟨hFlat_parallel v hnsw, hFlat_G v hnsw⟩, hSw_G⟩

end PolyInput

end GlobalPolygon

end MinkowskiBilliard.V4.Dual
