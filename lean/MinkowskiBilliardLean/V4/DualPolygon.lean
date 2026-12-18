module

public import MinkowskiBilliardLean.V4.DualBend

/-! Global convex billiard polygon `Q0`, reference momentum directions `momDir`,
    actual chord velocities `velDir`, flat & scaled switch walls `G`, tangent subspaces `B`,
    uniform `MarkMargin` (independent of `N_lap`, `M_0`, `c_sw`), and full geometric
    verification feeding directly into `build_convex_family` and `ConvexFrame`. -/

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

open Real Circular Caps

/-! ### 1. Unit Chord & Continuity Perturbation Helpers -/

section PerturbHelpers

variable {m : ℕ}

def unitChord (A B : E m) : E m := ‖B - A‖⁻¹ • (B - A)

theorem unitChord_self_eq {A B : E m} (h : A ≠ B) :
    0 < ‖B - A‖ ∧ B - A = ‖B - A‖ • unitChord A B ∧
    inner ℝ (unitChord A B) (unitChord A B) = 1 := by
  have hpos : 0 < ‖B - A‖ := norm_pos_iff.mpr (sub_ne_zero.mpr h.symm)
  refine ⟨hpos, ?_, ?_⟩
  · unfold unitChord; rw [smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]
  · unfold unitChord
    rw [real_inner_smul_left, inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp [hpos.ne']

theorem unitChord_eq_of_smul {A B u : E m} {L : ℝ} (hL : 0 < L)
    (hu : inner ℝ u u = 1) (h : B - A = L • u) : unitChord A B = u := by
  have hun : ‖u‖ = 1 := by
    have hsq : ‖u‖ ^ 2 = 1 := by rw [← real_inner_self_eq_norm_sq, hu]
    nlinarith [norm_nonneg u]
  have hn : ‖B - A‖ = L := by
    rw [h, norm_smul, Real.norm_eq_abs, abs_of_pos hL, hun, mul_one]
  unfold unitChord
  rw [hn, h, smul_smul, inv_mul_cancel₀ hL.ne', one_smul]

theorem unitChord_continuousAt_right {A B : E m} (h : A ≠ B) :
    ContinuousAt (unitChord A) B := by
  have hne : ‖B - A‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr h.symm)
  unfold unitChord
  exact ((continuous_id.sub continuous_const).norm.continuousAt.inv₀ hne).smul
    (continuous_id.sub continuous_const).continuousAt

theorem unitChord_continuousAt_left {A B : E m} (h : A ≠ B) :
    ContinuousAt (fun X => unitChord X B) A := by
  have hne : ‖B - A‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr h.symm)
  unfold unitChord
  exact ((continuous_const.sub continuous_id).norm.continuousAt.inv₀ hne).smul
    (continuous_const.sub continuous_id).continuousAt

theorem unitChord_isPlanar [NeZero m] {A B : E m} (hA : IsPlanar A) (hB : IsPlanar B) :
    IsPlanar (unitChord A B) :=
  (hB.sub hA).smul _

theorem inner_perturb_ball {n0 x0 y0 : E m} (h : inner ℝ n0 (x0 - y0) < 0) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ x y : E m, ‖x - x0‖ < δ → ‖y - y0‖ < δ →
      inner ℝ n0 (x - y) < 0 := by
  have hc : Continuous (fun p : E m × E m => inner ℝ n0 (p.1 - p.2)) :=
    continuous_const.inner (continuous_fst.sub continuous_snd)
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp
    ((hc.continuousAt (x := (x0, y0))).eventually (gt_mem_nhds h))
  filter_upwards [Ioo_mem_nhdsGT hr] with δ hδ x y hx hy
  apply hball (y := (x, y))
  rw [Prod.dist_eq, max_lt_iff, dist_eq_norm, dist_eq_norm]
  exact ⟨hx.trans hδ.2, hy.trans hδ.2⟩

theorem inner_perturb_fn {N : E m → E m} {C0 x0 y0 : E m} (hN : ContinuousAt N C0)
    (h : inner ℝ (N C0) (x0 - y0) < 0) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ C x : E m, ‖C - C0‖ < δ → ‖x - x0‖ < δ →
      inner ℝ (N C) (x - y0) < 0 := by
  have hc : ContinuousAt (fun p : E m × E m => inner ℝ (N p.1) (p.2 - y0)) (C0, x0) :=
    (hN.comp continuousAt_fst).inner (continuousAt_snd.sub continuousAt_const)
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp (hc.eventually (gt_mem_nhds h))
  filter_upwards [Ioo_mem_nhdsGT hr] with δ hδ C x hC hx
  apply hball (y := (C, x))
  rw [Prod.dist_eq, max_lt_iff, dist_eq_norm, dist_eq_norm]
  exact ⟨hC.trans hδ.2, hx.trans hδ.2⟩

theorem inner_perturb_self {N : E m → E m} {C0 x0 : E m} (hN : ContinuousAt N C0)
    (h : inner ℝ (N C0) (x0 - C0) < 0) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ C x : E m, ‖C - C0‖ < δ → ‖x - x0‖ < δ →
      inner ℝ (N C) (x - C) < 0 := by
  have hc : ContinuousAt (fun p : E m × E m => inner ℝ (N p.1) (p.2 - p.1)) (C0, x0) :=
    (hN.comp continuousAt_fst).inner (continuousAt_snd.sub continuousAt_fst)
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp (hc.eventually (gt_mem_nhds h))
  filter_upwards [Ioo_mem_nhdsGT hr] with δ hδ C x hC hx
  apply hball (y := (C, x))
  rw [Prod.dist_eq, max_lt_iff, dist_eq_norm, dist_eq_norm]
  exact ⟨hC.trans hδ.2, hx.trans hδ.2⟩

end PerturbHelpers

/-! ### 2. `MarkRealization` and `LapDrift` Extraction (General & Middle-Lap) -/

section MarkReal

variable {m : ℕ} [NeZero m]

structure MarkRealization (pg : PerturbedGrid (gridOf m)) (s : Fin (gridOf m).B)
    (N_lap : ℕ) (w : Fin (gridOf m).K → E m) (δ : ℝ) where
  hN : 1 ≤ N_lap
  hw_planar : ∀ l, IsPlanar (w l)
  hw_adm : (pg.toLapGeom s).Admissible w
  hw0 : w ⟨0, by have := (gridOf m).K_ge; omega⟩ = pg.lapDir s ⟨0, by have := (gridOf m).K_ge; omega⟩
  hwK : w ⟨(gridOf m).K - 1, by have := (gridOf m).K_ge; omega⟩ =
    pg.lapDir s ⟨(gridOf m).K - 1, by have := (gridOf m).K_ge; omega⟩
  τ : ℝ
  η : ℝ
  h0 : ℝ
  t_first : ℝ
  t_last : ℝ
  u : ℕ → ℝ
  hτ_pos : 0 < τ
  hη_pos : 0 < η
  hη_lt : η < δ
  hh0_lt : |h0| < δ
  hu_strict : ∀ r < N_lap, u r < u (r + 1)
  hreturn : ∀ r < N_lap, (pg.toLapGeom s).trace w h0 (u r) (gridOf m).K = u (r + 1)
  ht_first_pos : 0 < t_first
  ht_last_pos : 0 < t_last
  hflight_first : (pg.toLapGeom (m := m) s).hitPt w h0 (u 0) 1 -
      ((pg.toLapGeom (m := m) s).V ⟨0, by have := (pg.toLapGeom (m := m) s).hK4; omega⟩ -
        τ • left2 ((pg.toLapGeom (m := m) s).φ ⟨0, by have := (pg.toLapGeom (m := m) s).hK4; omega⟩) -
        η • dir2 ((pg.toLapGeom (m := m) s).φ ⟨0, by have := (pg.toLapGeom (m := m) s).hK4; omega⟩)) =
    t_first • w ⟨0, by have := (gridOf m).K_ge; omega⟩
  hflight_last : ((pg.toLapGeom (m := m) s).V ⟨0, by have := (pg.toLapGeom (m := m) s).hK4; omega⟩ +
        τ • left2 ((pg.toLapGeom (m := m) s).φ ⟨0, by have := (pg.toLapGeom (m := m) s).hK4; omega⟩) -
        η • dir2 ((pg.toLapGeom (m := m) s).φ ⟨0, by have := (pg.toLapGeom (m := m) s).hK4; omega⟩)) -
      (pg.toLapGeom (m := m) s).hitPt w h0 (u (N_lap - 1)) ((gridOf m).K - 1) =
    t_last • w ⟨(gridOf m).K - 1, by have := (gridOf m).K_ge; omega⟩
  ht_mid_pos : ∀ r < N_lap, ∀ j < (gridOf m).K, 0 < (pg.toLapGeom (m := m) s).ftime w h0 (u r) j
  ht_mid_close : ∀ r < N_lap, ∀ j < (gridOf m).K,
    |(pg.toLapGeom (m := m) s).ftime w h0 (u r) j - (pg.toLapGeom (m := m) s).L ((pg.toLapGeom (m := m) s).idx j)| < δ
  ht_first_close : |t_first - (pg.toLapGeom (m := m) s).L ⟨0, by have := (pg.toLapGeom (m := m) s).hK4; omega⟩| < δ
  ht_last_close : |t_last - (pg.toLapGeom (m := m) s).L ⟨(gridOf m).K - 1, by have := (gridOf m).K_ge; change (gridOf m).K - 1 < (gridOf m).K; omega⟩| < δ
  hinj_wall : ∀ j < (gridOf m).K, ∀ r1 < N_lap, ∀ r2 < N_lap, r1 ≠ r2 →
    (pg.toLapGeom (m := m) s).hitPt w h0 (u r1) j ≠ (pg.toLapGeom (m := m) s).hitPt w h0 (u r2) j
  hCin_close : ‖((pg.toLapGeom (m := m) s).V ⟨0, by have := (pg.toLapGeom (m := m) s).hK4; omega⟩ -
      τ • left2 ((pg.toLapGeom (m := m) s).φ ⟨0, by have := (pg.toLapGeom (m := m) s).hK4; omega⟩) -
      η • dir2 ((pg.toLapGeom (m := m) s).φ ⟨0, by have := (pg.toLapGeom (m := m) s).hK4; omega⟩)) -
      pg.mainPt ((gridOf m).siteIdx s)‖ < δ
  hCout_close : ‖((pg.toLapGeom (m := m) s).V ⟨0, by have := (pg.toLapGeom (m := m) s).hK4; omega⟩ +
      τ • left2 ((pg.toLapGeom (m := m) s).φ ⟨0, by have := (pg.toLapGeom (m := m) s).hK4; omega⟩) -
      η • dir2 ((pg.toLapGeom (m := m) s).φ ⟨0, by have := (pg.toLapGeom (m := m) s).hK4; omega⟩)) -
      pg.mainPt ((gridOf m).siteIdx s)‖ < δ
  hhit_close : ∀ r < N_lap, ∀ j < (gridOf m).K,
    ‖(pg.toLapGeom (m := m) s).hitPt w h0 (u r) j - (pg.toLapGeom (m := m) s).V ((pg.toLapGeom (m := m) s).idx j)‖ < δ
  hCin_ord : inner ℝ (dir2 (m := m) ((pg.toLapGeom (m := m) s).φ ⟨0, by have := (pg.toLapGeom (m := m) s).hK4; omega⟩))
    (((pg.toLapGeom (m := m) s).V ⟨0, by have := (pg.toLapGeom (m := m) s).hK4; omega⟩ -
      τ • left2 ((pg.toLapGeom (m := m) s).φ ⟨0, by have := (pg.toLapGeom (m := m) s).hK4; omega⟩) -
      η • dir2 ((pg.toLapGeom (m := m) s).φ ⟨0, by have := (pg.toLapGeom (m := m) s).hK4; omega⟩)) -
      (pg.toLapGeom (m := m) s).V ⟨0, by have := (pg.toLapGeom (m := m) s).hK4; omega⟩) < 0
  hCout_ord : inner ℝ (dir2 (m := m) ((pg.toLapGeom (m := m) s).φ ⟨0, by have := (pg.toLapGeom (m := m) s).hK4; omega⟩))
    (((pg.toLapGeom (m := m) s).V ⟨0, by have := (pg.toLapGeom (m := m) s).hK4; omega⟩ +
      τ • left2 ((pg.toLapGeom (m := m) s).φ ⟨0, by have := (pg.toLapGeom (m := m) s).hK4; omega⟩) -
      η • dir2 ((pg.toLapGeom (m := m) s).φ ⟨0, by have := (pg.toLapGeom (m := m) s).hK4; omega⟩)) -
      (pg.toLapGeom (m := m) s).V ⟨0, by have := (pg.toLapGeom (m := m) s).hK4; omega⟩) < 0
  hbase_sep : ∀ r, 1 ≤ r → r < N_lap →
    inner ℝ (worstInNormal ((pg.toLapGeom (m := m) s).φ ⟨0, by have := (pg.toLapGeom (m := m) s).hK4; omega⟩)
        (pg.entryNormal (m := m) s))
      ((u r + τ) • left2 ((pg.toLapGeom (m := m) s).φ ⟨0, by have := (pg.toLapGeom (m := m) s).hK4; omega⟩) +
        η • dir2 ((pg.toLapGeom (m := m) s).φ ⟨0, by have := (pg.toLapGeom (m := m) s).hK4; omega⟩)) < 0 ∧
    inner ℝ (worstOutNormal ((pg.toLapGeom (m := m) s).φ ⟨0, by have := (pg.toLapGeom (m := m) s).hK4; omega⟩)
        (pg.exitNormal (m := m) s))
      ((u r - τ) • left2 ((pg.toLapGeom (m := m) s).φ ⟨0, by have := (pg.toLapGeom (m := m) s).hK4; omega⟩) +
        η • dir2 ((pg.toLapGeom (m := m) s).φ ⟨0, by have := (pg.toLapGeom (m := m) s).hK4; omega⟩)) < 0

namespace MarkRealization

variable {pg : PerturbedGrid (gridOf m)} {s : Fin (gridOf m).B}
  {N_lap : ℕ} {w : Fin (gridOf m).K → E m} {δ : ℝ}

def Cin (mr : MarkRealization pg s N_lap w δ) : E m :=
  (pg.toLapGeom (m := m) s).V ⟨0, by have := (pg.toLapGeom (m := m) s).hK4; omega⟩ -
    mr.τ • left2 ((pg.toLapGeom (m := m) s).φ ⟨0, by have := (pg.toLapGeom (m := m) s).hK4; omega⟩) -
    mr.η • dir2 ((pg.toLapGeom (m := m) s).φ ⟨0, by have := (pg.toLapGeom (m := m) s).hK4; omega⟩)

def Cout (mr : MarkRealization pg s N_lap w δ) : E m :=
  (pg.toLapGeom (m := m) s).V ⟨0, by have := (pg.toLapGeom (m := m) s).hK4; omega⟩ +
    mr.τ • left2 ((pg.toLapGeom (m := m) s).φ ⟨0, by have := (pg.toLapGeom (m := m) s).hK4; omega⟩) -
    mr.η • dir2 ((pg.toLapGeom (m := m) s).φ ⟨0, by have := (pg.toLapGeom (m := m) s).hK4; omega⟩)

theorem Cin_isPlanar (mr : MarkRealization pg s N_lap w δ) : IsPlanar mr.Cin :=
  ((IsPlanar.of_dir2 _).sub ((IsPlanar.of_left2 _).smul _)).sub ((IsPlanar.of_dir2 _).smul _)

theorem Cout_isPlanar (mr : MarkRealization pg s N_lap w δ) : IsPlanar mr.Cout :=
  ((IsPlanar.of_dir2 _).add ((IsPlanar.of_left2 _).smul _)).sub ((IsPlanar.of_dir2 _).smul _)

def lenIn (mr : MarkRealization pg s N_lap w δ) : ℝ :=
  ‖mr.Cin - pg.mainPt ((gridOf m).mainPrev ((gridOf m).siteIdx s))‖

def dirIn (mr : MarkRealization pg s N_lap w δ) : E m :=
  unitChord (pg.mainPt ((gridOf m).mainPrev ((gridOf m).siteIdx s))) mr.Cin

def lenOut (mr : MarkRealization pg s N_lap w δ) : ℝ :=
  ‖pg.mainPt ((gridOf m).mainNext ((gridOf m).siteIdx s)) - mr.Cout‖

def dirOut (mr : MarkRealization pg s N_lap w δ) : E m :=
  unitChord mr.Cout (pg.mainPt ((gridOf m).mainNext ((gridOf m).siteIdx s)))

def lapEdgeLen (mr : MarkRealization pg s N_lap w δ) (k : ℕ) : ℝ :=
  if k = 0 then mr.t_first
  else if k = N_lap * (gridOf m).K - 1 then mr.t_last
  else (pg.toLapGeom s).ftime w mr.h0 (mr.u (k / (gridOf m).K)) (k % (gridOf m).K)

def totalLapLen (mr : MarkRealization pg s N_lap w δ) : ℝ :=
  ∑ k ∈ Finset.range (N_lap * (gridOf m).K), mr.lapEdgeLen k

end MarkRealization

/-- Existence of a `MarkRealization` for ANY `w` near `pg.lapDir s` and ANY `N_lap ≥ 1`. -/
theorem exists_mark_realization (pg : PerturbedGrid (gridOf m)) (s : Fin (gridOf m).B)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε_w > 0,
      ∀ (w : Fin (gridOf m).K → E m),
        (∀ l, IsPlanar (w l)) →
        w ⟨0, by have := (gridOf m).K_ge; omega⟩ = pg.lapDir s ⟨0, by have := (gridOf m).K_ge; omega⟩ →
        w ⟨(gridOf m).K - 1, by have := (gridOf m).K_ge; omega⟩ =
          pg.lapDir s ⟨(gridOf m).K - 1, by have := (gridOf m).K_ge; omega⟩ →
        (∀ l, ‖w l - pg.lapDir s l‖ < ε_w) →
      ∀ (N_lap : ℕ), 1 ≤ N_lap → Nonempty (MarkRealization pg s N_lap w δ) := by
  let lg := pg.toLapGeom (m := m) s
  have hK := (gridOf m).K_ge
  have hK4 := lg.hK4
  obtain ⟨ε_1, hε1, τ_lim, hτ_lim, hreal⟩ := lg.exists_realization δ hδ
  -- Also require `w` close enough to `lg.v` for `lg.Admissible w`
  have hadm_nhds : ∀ᶠ w : Fin lg.K → E m in 𝓝 lg.v,
      (∀ l, inner ℝ (dir2 (m := m) (lg.φ l)) (w l) < 0) ∧
      (∀ l, 0 < inner ℝ (dir2 (m := m) (lg.φ (lg.nxt l))) (w l)) ∧
      (inner ℝ (e0 (m := m)) (w ⟨1, by omega⟩) * inner ℝ (e1 (m := m)) (w ⟨0, by omega⟩) -
        inner ℝ (e1 (m := m)) (w ⟨1, by omega⟩) * inner ℝ (e0 (m := m)) (w ⟨0, by omega⟩) ≠ 0) := by
    have h1 : ∀ᶠ w : Fin lg.K → E m in 𝓝 lg.v, ∀ l, inner ℝ (dir2 (m := m) (lg.φ l)) (w l) < 0 := by
      rw [eventually_all]; intro l
      have hc : Continuous (fun w : Fin lg.K → E m => inner ℝ (dir2 (m := m) (lg.φ l)) (w l)) :=
        continuous_const.inner (continuous_apply l)
      exact hc.continuousAt.eventually (gt_mem_nhds (lg.hleave l))
    have h2 : ∀ᶠ w : Fin lg.K → E m in 𝓝 lg.v, ∀ l, 0 < inner ℝ (dir2 (m := m) (lg.φ (lg.nxt l))) (w l) := by
      rw [eventually_all]; intro l
      have hc : Continuous (fun w : Fin lg.K → E m => inner ℝ (dir2 (m := m) (lg.φ (lg.nxt l))) (w l)) :=
        continuous_const.inner (continuous_apply l)
      exact hc.continuousAt.eventually (lt_mem_nhds (lg.hhit l))
    have h3 : ∀ᶠ w : Fin lg.K → E m in 𝓝 lg.v,
        inner ℝ (e0 (m := m)) (w ⟨1, by omega⟩) * inner ℝ (e1 (m := m)) (w ⟨0, by omega⟩) -
          inner ℝ (e1 (m := m)) (w ⟨1, by omega⟩) * inner ℝ (e0 (m := m)) (w ⟨0, by omega⟩) ≠ 0 := by
      have hc : Continuous (fun w : Fin lg.K → E m =>
          inner ℝ (e0 (m := m)) (w ⟨1, by omega⟩) * inner ℝ (e1 (m := m)) (w ⟨0, by omega⟩) -
          inner ℝ (e1 (m := m)) (w ⟨1, by omega⟩) * inner ℝ (e0 (m := m)) (w ⟨0, by omega⟩)) :=
        ((continuous_const.inner (continuous_apply _)).mul (continuous_const.inner (continuous_apply _))).sub
          ((continuous_const.inner (continuous_apply _)).mul (continuous_const.inner (continuous_apply _)))
      exact hc.continuousAt.eventually_ne lg.hnoncol
    exact h1.and (h2.and h3)
  obtain ⟨ε_2, hε2, hball2⟩ := Metric.eventually_nhds_iff.mp hadm_nhds
  refine ⟨min ε_1 ε_2, lt_min hε1 hε2, fun w hwpl hw0 hwK hwclose N_lap hN => ?_⟩
  have hwadm : lg.Admissible w := by
    let w' : Fin lg.K → E m := w
    have hdist : dist w' lg.v < ε_2 := by
      rw [dist_pi_lt_iff hε2]; intro l; rw [dist_eq_norm]
      exact (hwclose l).trans_le (min_le_right _ _)
    obtain ⟨a, b, c⟩ := hball2 hdist
    exact ⟨hwpl, a, b, c⟩
  have hbs := pg.base_normals_signs (m := m) s
  have hNin : inner ℝ (worstInNormal (lg.φ ⟨0, by omega⟩) (pg.entryNormal s))
      (left2 (m := m) (lg.φ ⟨0, by omega⟩)) < 0 := by
    rw [worstInNormal_inner_left2]; exact div_neg_of_neg_of_pos hbs.1 (by norm_num)
  have hNout : 0 < inner ℝ (worstOutNormal (lg.φ ⟨0, by omega⟩) (pg.exitNormal s))
      (left2 (m := m) (lg.φ ⟨0, by omega⟩)) := by
    rw [worstOutNormal_inner_left2]; exact div_pos hbs.2 (by norm_num)
  let τ := τ_lim / 2
  have hτ0 : 0 < τ := by dsimp only [τ]; linarith
  have hτlt : τ < τ_lim := by dsimp only [τ]; linarith
  obtain ⟨η, h0, t_first, t_last, u, hη0, hηlt, hh0lt, hust, hret, htf0, htl0, hff, hfl,
      hmidp, hmidc, htfc, htlc, hinjw, hCinC, hCoutC, hhitC, hCinO, hCoutO, _, _, hbsep⟩ :=
    hreal w hwpl hw0 hwK (fun l => (hwclose l).trans_le (min_le_left _ _)) N_lap hN τ hτ0 hτlt
      (worstInNormal (lg.φ ⟨0, by omega⟩) (pg.entryNormal s))
      (worstOutNormal (lg.φ ⟨0, by omega⟩) (pg.exitNormal s)) hNin hNout
  have hV0_eq : lg.V ⟨0, by omega⟩ = pg.mainPt ((gridOf m).siteIdx s) := by
    change pg.lapPt s ⟨0, by omega⟩ = pg.mainPt ((gridOf m).siteIdx s)
    unfold PerturbedGrid.lapPt PerturbedGrid.mainPt; rw [pg.lapAng_zero s]
  refine ⟨{
    hN := hN, hw_planar := hwpl, hw_adm := hwadm, hw0 := hw0, hwK := hwK,
    τ := τ, η := η, h0 := h0, t_first := t_first, t_last := t_last, u := u,
    hτ_pos := hτ0, hη_pos := hη0, hη_lt := hηlt, hh0_lt := hh0lt,
    hu_strict := hust, hreturn := hret, ht_first_pos := htf0, ht_last_pos := htl0,
    hflight_first := hff, hflight_last := hfl, ht_mid_pos := hmidp, ht_mid_close := hmidc,
    ht_first_close := htfc, ht_last_close := htlc, hinj_wall := hinjw,
    hCin_close := by rw [← hV0_eq]; exact hCinC,
    hCout_close := by rw [← hV0_eq]; exact hCoutC,
    hhit_close := hhitC,
    hCin_ord := hCinO, hCout_ord := hCoutO,
    hbase_sep := fun r hr1 hr2 => ?_
  }⟩
  have hsh : lg.shiftAt h0 0 = 0 := by unfold LapGeom.shiftAt; rw [ite_eq_right (by rw [Nat.zero_mod]; omega)]
  have hi0 : lg.idx 0 = ⟨0, by omega⟩ := Fin.ext (Nat.zero_mod _)
  have hhit0 : lg.hitPt w h0 (u r) 0 = lg.V ⟨0, by omega⟩ + u r • left2 (lg.φ ⟨0, by omega⟩) := by
    dsimp only [LapGeom.hitPt, LapGeom.trace]; rw [hi0, hsh, zero_smul, add_zero]
  have h1 : lg.hitPt w h0 (u r) 0 -
      (lg.V ⟨0, by omega⟩ - τ • left2 (lg.φ ⟨0, by omega⟩) - η • dir2 (lg.φ ⟨0, by omega⟩)) =
      (u r + τ) • left2 (lg.φ ⟨0, by omega⟩) + η • dir2 (lg.φ ⟨0, by omega⟩) := by rw [hhit0]; module
  have h2 : lg.hitPt w h0 (u r) 0 -
      (lg.V ⟨0, by omega⟩ + τ • left2 (lg.φ ⟨0, by omega⟩) - η • dir2 (lg.φ ⟨0, by omega⟩)) =
      (u r - τ) • left2 (lg.φ ⟨0, by omega⟩) + η • dir2 (lg.φ ⟨0, by omega⟩) := by rw [hhit0]; module
  rw [← h1, ← h2]
  exact hbsep r hr1 hr2

private theorem lap_total_close_aux (lg : LapGeom m) {N_lap : ℕ} (hN : 1 ≤ N_lap)
    {δ' τ_len : ℝ} (hδ'_le_τ : δ' ≤ τ_len) (hδ'_le_q : δ' ≤ 1 / 4)
    {h0 η t_first t_last : ℝ} {u : ℕ → ℝ}
    (hh0_lt : |h0| < δ') (hη_pos : 0 < η) (hη_lt : η < δ')
    (hlen : ∀ (h0' : ℝ) (u' : ℕ → ℝ) (η' : ℝ),
      |h0'| < τ_len → |η'| < τ_len → (∀ r < N_lap, |u' r| < τ_len) →
      |∑ r ∈ Finset.range N_lap, ∑ j ∈ Finset.range lg.K, lg.ftime lg.v h0' (u' r) j -
        (N_lap : ℝ) * ∑ l : Fin lg.K, lg.L l| < 1)
    (hhit0 : ∀ r < N_lap, ‖lg.hitPt lg.v h0 (u r) 0 - lg.V (lg.idx 0)‖ < δ')
    (ht_first_close : |t_first - lg.L ⟨0, by have := lg.hK4; omega⟩| < δ')
    (ht_last_close : |t_last - lg.L ⟨lg.K - 1, by have := lg.hK4; omega⟩| < δ')
    (ht_mid_close : ∀ r < N_lap, ∀ j < lg.K,
      |lg.ftime lg.v h0 (u r) j - lg.L (lg.idx j)| < δ') :
    |∑ k ∈ Finset.range (N_lap * lg.K),
      (if k = 0 then t_first
       else if k = N_lap * lg.K - 1 then t_last
       else lg.ftime lg.v h0 (u (k / lg.K)) (k % lg.K)) -
      (N_lap : ℝ) * ∑ l : Fin lg.K, lg.L l| < 2 := by
  have hK4 := lg.hK4
  have hKpos : 0 < lg.K := by omega
  have hu_lt (r : ℕ) (hr : r < N_lap) : |u r| < τ_len := by
    have hh0 := hhit0 r hr
    let p0 : Fin lg.K := ⟨0, hKpos⟩
    have hdiff : lg.hitPt lg.v h0 (u r) 0 - lg.V (lg.idx 0) = u r • left2 (lg.φ p0) := by
      dsimp only [LapGeom.hitPt, LapGeom.trace]
      have hi0' : lg.idx 0 = p0 := Fin.ext (Nat.zero_mod _)
      have hsh' : lg.shiftAt h0 0 = 0 := by
        unfold LapGeom.shiftAt; rw [ite_eq_right (by rw [Nat.zero_mod]; omega)]
      rw [hi0', hsh', zero_smul, add_zero, add_sub_cancel_left]
    have hnorm_l : ‖left2 (m := m) (lg.φ p0)‖ = 1 := by
      have hsq : ‖left2 (m := m) (lg.φ p0)‖ ^ 2 = 1 := by
        rw [← real_inner_self_eq_norm_sq, left2_norm_sq]
      nlinarith [norm_nonneg (left2 (m := m) (lg.φ p0))]
    rw [hdiff, norm_smul, Real.norm_eq_abs, hnorm_l, mul_one] at hh0
    exact hh0.trans_le hδ'_le_τ
  have hsum_close := hlen h0 u η (hh0_lt.trans_le hδ'_le_τ)
    (by rw [abs_of_pos hη_pos]; exact hη_lt.trans_le hδ'_le_τ) hu_lt
  have hdouble_gen (f : ℕ → ℕ → ℝ) (N : ℕ) :
      ∑ k ∈ Finset.range (N * lg.K), f (k / lg.K) (k % lg.K) =
      ∑ r ∈ Finset.range N, ∑ j ∈ Finset.range lg.K, f r j := by
    induction N with
    | zero => simp
    | succ n ih =>
      rw [Nat.succ_mul, Finset.sum_range_add, Finset.sum_range_succ, ih]
      congr 1
      apply Finset.sum_congr rfl; intro j hj
      have hlt : j < lg.K := Finset.mem_range.mp hj
      rw [Nat.mul_comm n, Nat.mul_add_div hKpos, Nat.div_eq_of_lt hlt, add_zero,
          Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
  let f_ft : ℕ → ℕ → ℝ := fun r j => lg.ftime lg.v h0 (u r) j
  let edgeLen : ℕ → ℝ := fun k =>
    if k = 0 then t_first else if k = N_lap * lg.K - 1 then t_last else f_ft (k / lg.K) (k % lg.K)
  have hdouble := hdouble_gen f_ft N_lap
  have hNK_ge : 2 ≤ N_lap * lg.K := by nlinarith
  have hdiff_tot : ∑ k ∈ Finset.range (N_lap * lg.K), edgeLen k -
      ∑ r ∈ Finset.range N_lap, ∑ j ∈ Finset.range lg.K, f_ft r j =
      (t_first - f_ft 0 0) + (t_last - f_ft (N_lap - 1) (lg.K - 1)) := by
    rw [← hdouble, ← Finset.sum_sub_distrib]
    have hlast_div : (N_lap * lg.K - 1) / lg.K = N_lap - 1 := by
      have heq : N_lap * lg.K - 1 = lg.K - 1 + (N_lap - 1) * lg.K := by
        have : (N_lap - 1 + 1) * lg.K = N_lap * lg.K := by rw [Nat.sub_add_cancel hN]
        rw [add_mul, one_mul] at this; omega
      rw [heq, Nat.add_mul_div_right _ _ hKpos, Nat.div_eq_of_lt (by omega), zero_add]
    have hlast_mod : (N_lap * lg.K - 1) % lg.K = lg.K - 1 := by
      have heq : N_lap * lg.K - 1 = lg.K - 1 + (N_lap - 1) * lg.K := by
        have : (N_lap - 1 + 1) * lg.K = N_lap * lg.K := by rw [Nat.sub_add_cancel hN]
        rw [add_mul, one_mul] at this; omega
      rw [heq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
    have hpair : ∑ k ∈ Finset.range (N_lap * lg.K), (edgeLen k - f_ft (k / lg.K) (k % lg.K)) =
        ∑ k ∈ ({0, N_lap * lg.K - 1} : Finset ℕ), (edgeLen k - f_ft (k / lg.K) (k % lg.K)) := by
      symm; apply Finset.sum_subset
      · intro k hk
        simp only [Finset.mem_insert, Finset.mem_singleton] at hk
        rcases hk with rfl | rfl <;> exact Finset.mem_range.mpr (by omega)
      · intro k _ hk
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
        dsimp only [edgeLen]
        rw [ite_eq_right hk.1, ite_eq_right hk.2]; exact sub_self _
    rw [hpair, Finset.sum_pair (by omega)]
    dsimp only [edgeLen]
    rw [ite_eq_left rfl, ite_eq_right (by omega), ite_eq_left rfl, Nat.zero_div, Nat.zero_mod,
        hlast_div, hlast_mod]
  have h1 : |t_first - f_ft 0 0| < 2 * δ' := by
    let p0 : Fin lg.K := ⟨0, hKpos⟩
    have hb : |f_ft 0 0 - lg.L (lg.idx 0)| < δ' := ht_mid_close 0 (by omega) 0 hKpos
    have hi0 : lg.idx 0 = p0 := Fin.ext (Nat.zero_mod _)
    rw [hi0] at hb
    have htri := abs_sub_le t_first (lg.L p0) (f_ft 0 0)
    rw [abs_sub_comm (lg.L p0)] at htri
    linarith
  have h2 : |t_last - f_ft (N_lap - 1) (lg.K - 1)| < 2 * δ' := by
    let pK : Fin lg.K := ⟨lg.K - 1, by omega⟩
    have hb : |f_ft (N_lap - 1) (lg.K - 1) - lg.L (lg.idx (lg.K - 1))| < δ' :=
      ht_mid_close (N_lap - 1) (by omega) (lg.K - 1) (by omega)
    have hiK : lg.idx (lg.K - 1) = pK := Fin.ext (Nat.mod_eq_of_lt (by omega))
    rw [hiK] at hb
    have htri := abs_sub_le t_last (lg.L pK) (f_ft (N_lap - 1) (lg.K - 1))
    rw [abs_sub_comm (lg.L pK)] at htri
    linarith
  have h3 : |∑ k ∈ Finset.range (N_lap * lg.K), edgeLen k -
      ∑ r ∈ Finset.range N_lap, ∑ j ∈ Finset.range lg.K, f_ft r j| < 1 := by
    rw [hdiff_tot]
    have htri := abs_add_le (t_first - f_ft 0 0) (t_last - f_ft (N_lap - 1) (lg.K - 1))
    linarith
  have htri := abs_sub_le (∑ k ∈ Finset.range (N_lap * lg.K), edgeLen k)
    (∑ r ∈ Finset.range N_lap, ∑ j ∈ Finset.range lg.K, f_ft r j)
    ((N_lap : ℝ) * ∑ l : Fin lg.K, lg.L l)
  linarith

/-- Middle-lap (`a = 3`, un-tilted `w = pg.lapDir s`) realization with uniform total length error `< 2`! -/
theorem exists_mark_realization_mid (pg : PerturbedGrid (gridOf m)) (s : Fin (gridOf m).B)
    {δ : ℝ} (hδ : 0 < δ) {N_lap : ℕ} (hN : 1 ≤ N_lap) :
    ∃ mr : MarkRealization pg s N_lap (pg.lapDir s) δ,
      |mr.totalLapLen - (N_lap : ℝ) * ∑ l : Fin (gridOf m).K, (pg.toLapGeom (m := m) s).L l| < 2 := by
  let lg := pg.toLapGeom (m := m) s
  let wv : Fin (gridOf m).K → E m := pg.lapDir s
  obtain ⟨τ_len, hτ_len, hlen⟩ := lg.total_length_v_close 1 one_pos N_lap
  let δ' := min δ (min τ_len (1 / 4))
  have hδ' : 0 < δ' := lt_min hδ (lt_min hτ_len (by norm_num))
  obtain ⟨ε_w, hεw, hmk⟩ := exists_mark_realization pg s hδ'
  obtain ⟨mr'⟩ := hmk wv lg.hv_planar rfl rfl (fun l => by simpa [wv] using hεw) N_lap hN
  have hle_δ : δ' ≤ δ := min_le_left _ _
  have hle_τ : δ' ≤ τ_len := (min_le_right _ _).trans (min_le_left _ _)
  have hle_q : δ' ≤ 1 / 4 := (min_le_right _ _).trans (min_le_right _ _)
  let mr : MarkRealization pg s N_lap (pg.lapDir s) δ := {
    hN := mr'.hN, hw_planar := mr'.hw_planar, hw_adm := mr'.hw_adm, hw0 := mr'.hw0, hwK := mr'.hwK,
    τ := mr'.τ, η := mr'.η, h0 := mr'.h0, t_first := mr'.t_first, t_last := mr'.t_last, u := mr'.u,
    hτ_pos := mr'.hτ_pos, hη_pos := mr'.hη_pos,
    hη_lt := mr'.hη_lt.trans_le hle_δ, hh0_lt := mr'.hh0_lt.trans_le hle_δ,
    hu_strict := mr'.hu_strict, hreturn := mr'.hreturn,
    ht_first_pos := mr'.ht_first_pos, ht_last_pos := mr'.ht_last_pos,
    hflight_first := mr'.hflight_first, hflight_last := mr'.hflight_last,
    ht_mid_pos := mr'.ht_mid_pos,
    ht_mid_close := fun r hr j hj => (mr'.ht_mid_close r hr j hj).trans_le hle_δ,
    ht_first_close := mr'.ht_first_close.trans_le hle_δ,
    ht_last_close := mr'.ht_last_close.trans_le hle_δ,
    hinj_wall := mr'.hinj_wall,
    hCin_close := mr'.hCin_close.trans_le hle_δ, hCout_close := mr'.hCout_close.trans_le hle_δ,
    hhit_close := fun r hr j hj => (mr'.hhit_close r hr j hj).trans_le hle_δ,
    hCin_ord := mr'.hCin_ord, hCout_ord := mr'.hCout_ord, hbase_sep := mr'.hbase_sep
  }
  refine ⟨mr, ?_⟩
  exact lap_total_close_aux (pg.toLapGeom (m := m) s) hN hle_τ hle_q
    mr'.hh0_lt mr'.hη_pos mr'.hη_lt hlen
    (fun r hr => mr'.hhit_close r hr 0 (by have := (gridOf m).K_ge; omega))
    mr'.ht_first_close mr'.ht_last_close mr'.ht_mid_close

end MarkReal

/-! ### 3. Uniform `MarkMargin` (`δ_geom > 0` Fixed Once Independent of `N_lap`, `M_0`, `c_sw`) -/

section UniformMargin

variable {m : ℕ} [NeZero m]

/-- Uniform perturbation threshold `δ > 0` depending ONLY on `bc : BendChoice pg r`
    (100% independent of `N_lap`, `M_0`, `c_sw`), guaranteeing ALL cross-anchor support
    inequalities, cone domination, `Outside r`, and non-parallel adjacent directions
    for ANY mark realizations with error `< δ`! -/
structure MarkMargin {pg : PerturbedGrid (gridOf m)} {r : ℝ} (bc : BendChoice pg r) where
  δ : ℝ
  hδ_pos : 0 < δ
  hδ_lt_quarter : δ < 1 / 4
  hδ_lt_lapL : ∀ (s : Fin (gridOf m).B) (l : Fin (gridOf m).K), δ < (pg.toLapGeom (m := m) s).L l / 2
  -- Perturbed connecting chords `dirIn`, `dirOut` at every site `s`
  hchord_in_ne : ∀ (s : Fin (gridOf m).B) (C : E m), ‖C - pg.mainPt ((gridOf m).siteIdx s)‖ < δ →
    pg.mainPt ((gridOf m).mainPrev ((gridOf m).siteIdx s)) ≠ C
  hchord_out_ne : ∀ (s : Fin (gridOf m).B) (C : E m), ‖C - pg.mainPt ((gridOf m).siteIdx s)‖ < δ →
    C ≠ pg.mainPt ((gridOf m).mainNext ((gridOf m).siteIdx s))
  hdir_in_out : ∀ (s : Fin (gridOf m).B) (C : E m), ‖C - pg.mainPt ((gridOf m).siteIdx s)‖ < δ →
    Outside r (specAxis pg) (unitChord (pg.mainPt ((gridOf m).mainPrev ((gridOf m).siteIdx s))) C)
  hdir_out_out : ∀ (s : Fin (gridOf m).B) (C : E m), ‖C - pg.mainPt ((gridOf m).siteIdx s)‖ < δ →
    Outside r (specAxis pg) (unitChord C (pg.mainPt ((gridOf m).mainNext ((gridOf m).siteIdx s))))
  hdir_in_adj : ∀ (s : Fin (gridOf m).B) (C : E m), ‖C - pg.mainPt ((gridOf m).siteIdx s)‖ < δ →
    let p := (gridOf m).siteIdx s
    let dIn := unitChord (pg.mainPt ((gridOf m).mainPrev p)) C
    dIn ≠ pg.mainDir ((gridOf m).mainPrev ((gridOf m).mainPrev p)) ∧
    dIn ≠ pg.lapDir s ⟨0, by have := (gridOf m).K_ge; omega⟩
  hdir_out_adj : ∀ (s : Fin (gridOf m).B) (C : E m), ‖C - pg.mainPt ((gridOf m).siteIdx s)‖ < δ →
    let p := (gridOf m).siteIdx s
    let dOut := unitChord C (pg.mainPt ((gridOf m).mainNext p))
    dOut ≠ pg.lapDir s ⟨(gridOf m).K - 1, by have := (gridOf m).K_ge; omega⟩ ∧
    dOut ≠ pg.mainDir ((gridOf m).mainNext p)
  -- Cone domination bounds for `c_in⁻¹ • (dirIn - lapDir s 0)` and `c_out⁻¹ • (lapDir s (K-1) - dirOut)`
  hcone_in : ∀ (s : Fin (gridOf m).B) (C : E m), ‖C - pg.mainPt ((gridOf m).siteIdx s)‖ < δ →
    let p := (gridOf m).siteIdx s
    let l0 : Fin (gridOf m).K := ⟨0, by have := (gridOf m).K_ge; omega⟩
    let cIn := 2 * sin ((pg.mainStepAng ((gridOf m).mainPrev p) + pg.lapStepAng s l0) / 4)
    let N' := cIn⁻¹ • (unitChord (pg.mainPt ((gridOf m).mainPrev p)) C - pg.lapDir s l0)
    ‖N' - pg.entryNormal s‖ < min (-inner ℝ (pg.entryNormal (m := m) s) (left2 ((pg.toLapGeom (m := m) s).φ l0)) / 2) 1
  hcone_out : ∀ (s : Fin (gridOf m).B) (C : E m), ‖C - pg.mainPt ((gridOf m).siteIdx s)‖ < δ →
    let p := (gridOf m).siteIdx s
    let lK : Fin (gridOf m).K := ⟨(gridOf m).K - 1, by have := (gridOf m).K_ge; omega⟩
    let l0 : Fin (gridOf m).K := ⟨0, by have := (gridOf m).K_ge; omega⟩
    let cOut := 2 * sin ((pg.lapStepAng s lK + pg.mainStepAng p) / 4)
    let N' := cOut⁻¹ • (pg.lapDir s lK - unitChord C (pg.mainPt ((gridOf m).mainNext p)))
    ‖N' - pg.exitNormal s‖ < min (inner ℝ (pg.exitNormal (m := m) s) (left2 ((pg.toLapGeom (m := m) s).φ l0)) / 2) 1
  -- Strict support of perturbed walls (`C_in`, `C_out`, `mainPrev (siteIdx s)`, `mainNext (siteIdx s)`)
  hentry_0 : ∀ (s : Fin (gridOf m).B) (C : E m), ‖C - pg.mainPt ((gridOf m).siteIdx s)‖ < δ →
    let p := (gridOf m).siteIdx s
    let l0 : Fin (gridOf m).K := ⟨0, by have := (gridOf m).K_ge; omega⟩
    inner ℝ (unitChord (pg.mainPt ((gridOf m).mainPrev p)) C - pg.lapDir s l0) (0 - C) < 0
  hentry_anc : ∀ (s : Fin (gridOf m).B) (a : Anchor m), ¬ anchorAtMain ((gridOf m).siteIdx s) a →
    ∀ (C x : E m), ‖C - pg.mainPt ((gridOf m).siteIdx s)‖ < δ → ‖x - anchorPt pg bc.θ a‖ < δ →
    let p := (gridOf m).siteIdx s
    let l0 : Fin (gridOf m).K := ⟨0, by have := (gridOf m).K_ge; omega⟩
    inner ℝ (unitChord (pg.mainPt ((gridOf m).mainPrev p)) C - pg.lapDir s l0) (x - C) < 0
  hexit_0 : ∀ (s : Fin (gridOf m).B) (C : E m), ‖C - pg.mainPt ((gridOf m).siteIdx s)‖ < δ →
    let p := (gridOf m).siteIdx s
    let lK : Fin (gridOf m).K := ⟨(gridOf m).K - 1, by have := (gridOf m).K_ge; omega⟩
    inner ℝ (pg.lapDir s lK - unitChord C (pg.mainPt ((gridOf m).mainNext p))) (0 - C) < 0
  hexit_anc : ∀ (s : Fin (gridOf m).B) (a : Anchor m), ¬ anchorAtMain ((gridOf m).siteIdx s) a →
    ∀ (C x : E m), ‖C - pg.mainPt ((gridOf m).siteIdx s)‖ < δ → ‖x - anchorPt pg bc.θ a‖ < δ →
    let p := (gridOf m).siteIdx s
    let lK : Fin (gridOf m).K := ⟨(gridOf m).K - 1, by have := (gridOf m).K_ge; omega⟩
    inner ℝ (pg.lapDir s lK - unitChord C (pg.mainPt ((gridOf m).mainNext p))) (x - C) < 0
  hprev_0 : ∀ (s : Fin (gridOf m).B) (C : E m), ‖C - pg.mainPt ((gridOf m).siteIdx s)‖ < δ →
    let p := (gridOf m).siteIdx s
    let pP := (gridOf m).mainPrev p
    inner ℝ (pg.mainDir ((gridOf m).mainPrev pP) - unitChord (pg.mainPt pP) C) (0 - pg.mainPt pP) < 0
  hprev_anc : ∀ (s : Fin (gridOf m).B) (a : Anchor m), ¬ anchorAtMain ((gridOf m).mainPrev ((gridOf m).siteIdx s)) a →
    ∀ (C x : E m), ‖C - pg.mainPt ((gridOf m).siteIdx s)‖ < δ → ‖x - anchorPt pg bc.θ a‖ < δ →
    let p := (gridOf m).siteIdx s
    let pP := (gridOf m).mainPrev p
    inner ℝ (pg.mainDir ((gridOf m).mainPrev pP) - unitChord (pg.mainPt pP) C) (x - pg.mainPt pP) < 0
  hnext_0 : ∀ (s : Fin (gridOf m).B) (C : E m), ‖C - pg.mainPt ((gridOf m).siteIdx s)‖ < δ →
    let p := (gridOf m).siteIdx s
    let pN := (gridOf m).mainNext p
    inner ℝ (unitChord C (pg.mainPt pN) - pg.mainDir pN) (0 - pg.mainPt pN) < 0
  hnext_anc : ∀ (s : Fin (gridOf m).B) (a : Anchor m), ¬ anchorAtMain ((gridOf m).mainNext ((gridOf m).siteIdx s)) a →
    ∀ (C x : E m), ‖C - pg.mainPt ((gridOf m).siteIdx s)‖ < δ → ‖x - anchorPt pg bc.θ a‖ < δ →
    let p := (gridOf m).siteIdx s
    let pN := (gridOf m).mainNext p
    inner ℝ (unitChord C (pg.mainPt pN) - pg.mainDir pN) (x - pg.mainPt pN) < 0
  -- Strict support of unperturbed walls against perturbed vertices `x` within `δ` of anchor `a`
  hmain_anc : ∀ (p : Fin (gridOf m).P) (a : Anchor m), ¬ anchorAtMain p a →
    ∀ x : E m, ‖x - anchorPt pg bc.θ a‖ < δ →
    inner ℝ (mainInDir pg bc.θ p - mainOutDir pg bc.θ p) (x - pg.mainPt p) < 0
  hsite_rad_anc : ∀ (s : Fin (gridOf m).B) (a : Anchor m), ¬ anchorAtMain ((gridOf m).siteIdx s) a →
    ∀ x : E m, ‖x - anchorPt pg bc.θ a‖ < δ →
    inner ℝ (pg.mainNormal (m := m) ((gridOf m).siteIdx s)) (x - pg.mainPt ((gridOf m).siteIdx s)) < 0
  hlap_0 : ∀ (s : Fin (gridOf m).B) (l : Fin (gridOf m).K) (y : E m), ‖y - pg.lapPt s l‖ < δ →
    inner ℝ (pg.lapNormal (m := m) s l) (0 - y) < 0
  hlap_anc : ∀ (s : Fin (gridOf m).B) (l : Fin (gridOf m).K) (a : Anchor m), ¬ anchorAtLap s l a →
    ∀ (x y : E m), ‖x - anchorPt pg bc.θ a‖ < δ → ‖y - pg.lapPt s l‖ < δ →
    inner ℝ (pg.lapNormal (m := m) s l) (x - y) < 0
  hpflip_anc : ∀ (s : Fin (gridOf m).B) (hs : mainRole ((gridOf m).gapLeft s) = .pflip s) (a : Anchor m),
    a ≠ .pflipMid s hs → ∀ x : E m, ‖x - anchorPt pg bc.θ a‖ < δ →
    let α := pg.mainDirAng ((gridOf m).gapLeft s) + π / 2
    inner ℝ (pFlipDir (m := m) α bc.θ 0 - pFlipDir α bc.θ 1) (x - anchorPt pg bc.θ (.pflipMid s hs)) < 0
  hqbend_anc : ∀ (i : Fin m) (hi : 0 < i.val) (isOut : Bool) (k : Fin 6) (a : Anchor m),
    a ≠ .qbendInt i hi isOut k → ∀ x : E m, ‖x - anchorPt pg bc.θ a‖ < δ →
    let s := qbendGap i isOut
    let α := pg.mainDirAng ((gridOf m).gapLeft s) + π / 2
    inner ℝ (qDir α bc.θ (qbendSign isOut) (perpAxis i) k.castSucc -
        qDir α bc.θ (qbendSign isOut) (perpAxis i) k.succ)
      (x - anchorPt pg bc.θ (.qbendInt i hi isOut k)) < 0

/-- Helper: site neighbors `mainPrev (siteIdx s)` and `mainNext (siteIdx s)` are plain, and
    `mainInDir`/`mainOutDir` at them equal unbent `pg.mainDir`. -/
private theorem site_neighbors_unbent (pg : PerturbedGrid (gridOf m)) (θ : ℝ) (s : Fin (gridOf m).B) :
    let p := (gridOf m).siteIdx s
    mainInDir pg θ ((gridOf m).mainPrev p) = pg.mainDir ((gridOf m).mainPrev ((gridOf m).mainPrev p)) ∧
    mainOutDir pg θ ((gridOf m).mainPrev p) = pg.mainDir ((gridOf m).mainPrev p) ∧
    mainInDir pg θ ((gridOf m).mainNext p) = pg.mainDir p ∧
    mainOutDir pg θ ((gridOf m).mainNext p) = pg.mainDir ((gridOf m).mainNext p) := by
  intro p
  have hM := (gridOf m).M_ge
  have hMp := (gridOf m).M_pos
  have hP := (gridOf m).P_ge
  have hBM := (gridOf m).P_sub_two_ge_BM
  have hsM : s.val * (gridOf m).M < (gridOf m).B * (gridOf m).M :=
    Nat.mul_lt_mul_of_pos_right s.isLt hMp
  have hrole_p_not_gap : ∀ t, mainRole p ≠ .pflip t := by
    intro t h
    have hp := ((mainRole_pflip_iff p t).mp h).1
    have hval := congrArg Fin.val hp
    change s.val * (gridOf m).M = t.val * (gridOf m).M + (gridOf m).M / 2 at hval
    have hmod := congrArg (· % (gridOf m).M) hval
    rw [Nat.mul_mod_left, Nat.mul_comm, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt (by omega)] at hmod
    omega
  have hrole_p_not_qb : ∀ i hi isOut, mainRole p ≠ .qbend i hi isOut := by
    intro i hi isOut h
    have hp := (mainRole_qbend_iff p i hi isOut).mp h
    have hval := congrArg Fin.val hp
    change s.val * (gridOf m).M = (if isOut then bendGapOut i else bendGapIn i).val * (gridOf m).M + (gridOf m).M / 2 at hval
    have hmod := congrArg (· % (gridOf m).M) hval
    rw [Nat.mul_mod_left, Nat.mul_comm, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt (by omega)] at hmod
    omega
  have hp_prev_plain : mainRole ((gridOf m).mainPrev p) = .plain := by
    by_cases hs : 0 < s.val
    · have hppos : 0 < p.val := Nat.mul_pos hs hMp
      have hval : ((gridOf m).mainPrev p).val = s.val * (gridOf m).M - 1 := (gridOf m).mainPrev_val_pos hppos
      have hheq : s.val * (gridOf m).M - 1 = ((gridOf m).M - 1) + (s.val - 1) * (gridOf m).M := by
        have : (s.val - 1 + 1) * (gridOf m).M = s.val * (gridOf m).M := by rw [Nat.sub_add_cancel hs]
        rw [add_mul, one_mul] at this; omega
      have hmod : ((gridOf m).mainPrev p).val % (gridOf m).M = (gridOf m).M - 1 := by
        rw [hval, hheq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
      exact mainRole_plain_of_mod_ne _ (by rw [hmod]; omega) (by rw [hmod]; omega)
    · have hs0 : s.val = 0 := by omega
      have hp0 : p.val = 0 := by change s.val * (gridOf m).M = 0; rw [hs0, zero_mul]
      have hval : ((gridOf m).mainPrev p).val = (gridOf m).P - 1 := (gridOf m).mainPrev_val_zero hp0
      have hgeB : (gridOf m).B ≤ ((gridOf m).mainPrev p).val / (gridOf m).M := by
        rw [hval]; exact (Nat.le_div_iff_mul_le hMp).mpr (by omega)
      unfold mainRole mainRoleAux; rw [dite_eq_right (by omega)]
  have hp_pprev_plain : mainRole ((gridOf m).mainPrev ((gridOf m).mainPrev p)) = .plain := by
    by_cases hs : 0 < s.val
    · have hppos : 0 < p.val := Nat.mul_pos hs hMp
      have hval1 : ((gridOf m).mainPrev p).val = s.val * (gridOf m).M - 1 := (gridOf m).mainPrev_val_pos hppos
      have hpos1 : 0 < ((gridOf m).mainPrev p).val := by rw [hval1]; have : 1 * (gridOf m).M ≤ s.val * (gridOf m).M := Nat.mul_le_mul_right _ hs; omega
      have hval2 : ((gridOf m).mainPrev ((gridOf m).mainPrev p)).val = s.val * (gridOf m).M - 2 := by
        rw [(gridOf m).mainPrev_val_pos hpos1, hval1]; omega
      have hheq : s.val * (gridOf m).M - 2 = ((gridOf m).M - 2) + (s.val - 1) * (gridOf m).M := by
        have : (s.val - 1 + 1) * (gridOf m).M = s.val * (gridOf m).M := by rw [Nat.sub_add_cancel hs]
        rw [add_mul, one_mul] at this; omega
      have hmod : ((gridOf m).mainPrev ((gridOf m).mainPrev p)).val % (gridOf m).M = (gridOf m).M - 2 := by
        rw [hval2, hheq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
      exact mainRole_plain_of_mod_ne _ (by rw [hmod]; omega) (by rw [hmod]; omega)
    · have hs0 : s.val = 0 := by omega
      have hp0 : p.val = 0 := by change s.val * (gridOf m).M = 0; rw [hs0, zero_mul]
      have hval1 : ((gridOf m).mainPrev p).val = (gridOf m).P - 1 := (gridOf m).mainPrev_val_zero hp0
      have hval2 : ((gridOf m).mainPrev ((gridOf m).mainPrev p)).val = (gridOf m).P - 2 := by
        rw [(gridOf m).mainPrev_val_pos (by rw [hval1]; omega), hval1]; omega
      have hgeB : (gridOf m).B ≤ ((gridOf m).mainPrev ((gridOf m).mainPrev p)).val / (gridOf m).M := by
        rw [hval2]; exact (Nat.le_div_iff_mul_le hMp).mpr (by omega)
      unfold mainRole mainRoleAux; rw [dite_eq_right (by omega)]
  have hp_next_plain : mainRole ((gridOf m).mainNext p) = .plain := by
    have hlt : p.val + 1 < (gridOf m).P := by change s.val * (gridOf m).M + 1 < (gridOf m).P; omega
    have hval : ((gridOf m).mainNext p).val = s.val * (gridOf m).M + 1 := (gridOf m).mainNext_val_lt hlt
    have hmod : ((gridOf m).mainNext p).val % (gridOf m).M = 1 := by
      rw [hval, Nat.mul_comm, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    exact mainRole_plain_of_mod_ne _ (by rw [hmod]; omega) (by rw [hmod]; omega)
  have hprev_next : (gridOf m).mainPrev ((gridOf m).mainNext p) = p := by
    apply Fin.ext
    have hlt : p.val + 1 < (gridOf m).P := by change s.val * (gridOf m).M + 1 < (gridOf m).P; omega
    have h1 := (gridOf m).mainNext_val_lt hlt
    rw [(gridOf m).mainPrev_val_pos (by omega), h1]; omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold mainInDir; dsimp only; rw [hp_pprev_plain]
  · unfold mainOutDir; rw [hp_prev_plain]
  · unfold mainInDir; dsimp only; rw [hprev_next]
    cases hr : mainRole p with
    | pflip t => exact absurd hr (hrole_p_not_gap t)
    | qbend i hi isOut => exact absurd hr (hrole_p_not_qb i hi isOut)
    | _ => rfl
  · unfold mainOutDir; rw [hp_next_plain]

/-- Existence of a uniform `MarkMargin bc` (100% independent of `N_lap`, `M_0`, `c_sw`)! -/
theorem exists_mark_margin {pg : PerturbedGrid (gridOf m)} {r : ℝ} (bc : BendChoice pg r)
    (hmain_out : ∀ p : Fin (gridOf m).P, Outside r (specAxis pg) (pg.mainDir p)) :
    Nonempty (MarkMargin bc) := by
  have hK := (gridOf m).K_ge
  -- Helper: at each site s, pg.mainPt (mainPrev p) ≠ pg.mainPt p and pg.mainPt p ≠ pg.mainPt (mainNext p)
  have hsite_in_eq (s : Fin (gridOf m).B) :
      let p := (gridOf m).siteIdx s
      pg.mainPt (m := m) ((gridOf m).mainPrev p) ≠ pg.mainPt p ∧
      unitChord (pg.mainPt (m := m) ((gridOf m).mainPrev p)) (pg.mainPt p) =
        pg.mainDir ((gridOf m).mainPrev p) := by
    intro p
    have hc := pg.mainChord_eq (m := m) ((gridOf m).mainPrev p)
    rw [(gridOf m).mainNext_mainPrev p] at hc
    have hu : inner ℝ (pg.mainDir (m := m) ((gridOf m).mainPrev p))
        (pg.mainDir ((gridOf m).mainPrev p)) = 1 := left2_norm_sq _
    have hne : pg.mainPt (m := m) ((gridOf m).mainPrev p) ≠ pg.mainPt p := by
      intro h; have h0 : pg.mainPt (m := m) p - pg.mainPt ((gridOf m).mainPrev p) = 0 := by rw [h, sub_self]
      rw [hc.1] at h0
      have hdot := congrArg (inner ℝ (pg.mainDir (m := m) ((gridOf m).mainPrev p))) h0
      rw [inner_smul_right, hu, inner_zero_right, mul_one] at hdot
      exact hc.2.ne' hdot
    exact ⟨hne, unitChord_eq_of_smul hc.2 hu hc.1⟩
  have hsite_out_eq (s : Fin (gridOf m).B) :
      let p := (gridOf m).siteIdx s
      pg.mainPt (m := m) p ≠ pg.mainPt ((gridOf m).mainNext p) ∧
      unitChord (pg.mainPt (m := m) p) (pg.mainPt ((gridOf m).mainNext p)) = pg.mainDir p := by
    intro p
    have hc := pg.mainChord_eq (m := m) p
    have hu : inner ℝ (pg.mainDir (m := m) p) (pg.mainDir p) = 1 := left2_norm_sq _
    have hne : pg.mainPt (m := m) p ≠ pg.mainPt ((gridOf m).mainNext p) := by
      intro h; have h0 : pg.mainPt (m := m) ((gridOf m).mainNext p) - pg.mainPt p = 0 := by rw [h, sub_self]
      rw [hc.1] at h0
      have hdot := congrArg (inner ℝ (pg.mainDir (m := m) p)) h0
      rw [inner_smul_right, hu, inner_zero_right, mul_one] at hdot
      exact hc.2.ne' hdot
    exact ⟨hne, unitChord_eq_of_smul hc.2 hu hc.1⟩
  have h0 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < δ ∧ δ < 1 / 4 ∧
      ∀ (s : Fin (gridOf m).B) (l : Fin (gridOf m).K), δ < (pg.toLapGeom (m := m) s).L l / 2 := by
    have ha : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < δ ∧ δ < 1 / 4 := Ioo_mem_nhdsGT (by norm_num)
    have hb : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ (s : Fin (gridOf m).B) (l : Fin (gridOf m).K),
        δ < (pg.toLapGeom (m := m) s).L l / 2 := by
      rw [eventually_all]; intro s; rw [eventually_all]; intro l
      exact mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (by linarith [(pg.toLapGeom (m := m) s).hL_pos l]))
    filter_upwards [ha, hb] with δ ⟨h1, h2⟩ h3; exact ⟨h1, h2, h3⟩
  -- Perturbed chords ne, Outside r, adj ne, cone bounds
  have hchord_in_ne : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ (s : Fin (gridOf m).B) (C : E m),
      ‖C - pg.mainPt ((gridOf m).siteIdx s)‖ < δ →
      pg.mainPt ((gridOf m).mainPrev ((gridOf m).siteIdx s)) ≠ C := by
    rw [eventually_all]; intro s
    have hpos : 0 < ‖pg.mainPt (m := m) ((gridOf m).siteIdx s) -
        pg.mainPt ((gridOf m).mainPrev ((gridOf m).siteIdx s))‖ :=
      norm_pos_iff.mpr (sub_ne_zero.mpr (hsite_in_eq s).1.symm)
    filter_upwards [Ioo_mem_nhdsGT hpos] with δ hδ C hC heq
    rw [← heq, norm_sub_rev] at hC; linarith [hδ.2]
  have hchord_out_ne : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ (s : Fin (gridOf m).B) (C : E m),
      ‖C - pg.mainPt ((gridOf m).siteIdx s)‖ < δ →
      C ≠ pg.mainPt ((gridOf m).mainNext ((gridOf m).siteIdx s)) := by
    rw [eventually_all]; intro s
    have hpos : 0 < ‖pg.mainPt (m := m) ((gridOf m).mainNext ((gridOf m).siteIdx s)) -
        pg.mainPt ((gridOf m).siteIdx s)‖ :=
      norm_pos_iff.mpr (sub_ne_zero.mpr (hsite_out_eq s).1.symm)
    filter_upwards [Ioo_mem_nhdsGT hpos] with δ hδ C hC heq
    rw [heq] at hC; linarith [hδ.2]
  have hdir_in_out : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ (s : Fin (gridOf m).B) (C : E m),
      ‖C - pg.mainPt ((gridOf m).siteIdx s)‖ < δ →
      Outside r (specAxis pg) (unitChord (pg.mainPt ((gridOf m).mainPrev ((gridOf m).siteIdx s))) C) := by
    rw [eventually_all]; intro s
    have hcont := unitChord_continuousAt_right (hsite_in_eq s).1
    have hout : Outside r (specAxis pg)
        (unitChord (pg.mainPt (m := m) ((gridOf m).mainPrev ((gridOf m).siteIdx s)))
          (pg.mainPt ((gridOf m).siteIdx s))) := by
      rw [(hsite_in_eq s).2]; exact hmain_out _
    obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff.mp (hcont.eventually (outside_eventually hout))
    filter_upwards [Ioo_mem_nhdsGT hρ] with δ hδ C hC
    exact hball (by rw [dist_eq_norm]; exact hC.trans hδ.2)
  have hdir_out_out : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ (s : Fin (gridOf m).B) (C : E m),
      ‖C - pg.mainPt ((gridOf m).siteIdx s)‖ < δ →
      Outside r (specAxis pg) (unitChord C (pg.mainPt ((gridOf m).mainNext ((gridOf m).siteIdx s)))) := by
    rw [eventually_all]; intro s
    have hcont := unitChord_continuousAt_left (hsite_out_eq s).1
    have hout : Outside r (specAxis pg)
        (unitChord (pg.mainPt (m := m) ((gridOf m).siteIdx s))
          (pg.mainPt ((gridOf m).mainNext ((gridOf m).siteIdx s)))) := by
      rw [(hsite_out_eq s).2]; exact hmain_out _
    obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff.mp (hcont.eventually (outside_eventually hout))
    filter_upwards [Ioo_mem_nhdsGT hρ] with δ hδ C hC
    exact hball (by rw [dist_eq_norm]; exact hC.trans hδ.2)
  have hdir_in_adj : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ (s : Fin (gridOf m).B) (C : E m),
      ‖C - pg.mainPt ((gridOf m).siteIdx s)‖ < δ →
      let p := (gridOf m).siteIdx s
      let dIn := unitChord (pg.mainPt ((gridOf m).mainPrev p)) C
      dIn ≠ pg.mainDir ((gridOf m).mainPrev ((gridOf m).mainPrev p)) ∧
      dIn ≠ pg.lapDir s ⟨0, by omega⟩ := by
    rw [eventually_all]; intro s
    let p := (gridOf m).siteIdx s
    have hcont := unitChord_continuousAt_right (hsite_in_eq s).1
    have hne1 : unitChord (pg.mainPt (m := m) ((gridOf m).mainPrev p)) (pg.mainPt p) ≠
        pg.mainDir ((gridOf m).mainPrev ((gridOf m).mainPrev p)) := by
      rw [(hsite_in_eq s).2]
      have hpp : (gridOf m).mainPrev p ≠ (gridOf m).mainPrev ((gridOf m).mainPrev p) := by
        intro h
        have h1 := congrArg (gridOf m).mainNext h
        rw [(gridOf m).mainNext_mainPrev, (gridOf m).mainNext_mainPrev] at h1
        have hv := congrArg Fin.val h1
        by_cases hp0 : p.val = 0
        · rw [(gridOf m).mainPrev_val_zero hp0, hp0] at hv; have := (gridOf m).P_ge; omega
        · rw [(gridOf m).mainPrev_val_pos (by omega)] at hv; omega
      exact ((pg.nonparallel_all (m := m)).1 _ _ hpp).1
    have hne2 : unitChord (pg.mainPt (m := m) ((gridOf m).mainPrev p)) (pg.mainPt p) ≠
        pg.lapDir s ⟨0, by omega⟩ := by
      rw [(hsite_in_eq s).2]
      exact Ne.symm ((pg.nonparallel_all (m := m)).2.1 s ⟨0, by omega⟩ ((gridOf m).mainPrev p)).1
    obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff.mp
      ((hcont.eventually_ne hne1).and (hcont.eventually_ne hne2))
    filter_upwards [Ioo_mem_nhdsGT hρ] with δ hδ C hC
    exact hball (by rw [dist_eq_norm]; exact hC.trans hδ.2)
  have hdir_out_adj : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ (s : Fin (gridOf m).B) (C : E m),
      ‖C - pg.mainPt ((gridOf m).siteIdx s)‖ < δ →
      let p := (gridOf m).siteIdx s
      let dOut := unitChord C (pg.mainPt ((gridOf m).mainNext p))
      dOut ≠ pg.lapDir s ⟨(gridOf m).K - 1, by omega⟩ ∧
      dOut ≠ pg.mainDir ((gridOf m).mainNext p) := by
    rw [eventually_all]; intro s
    let p := (gridOf m).siteIdx s
    have hcont := unitChord_continuousAt_left (hsite_out_eq s).1
    have hne1 : unitChord (pg.mainPt (m := m) p) (pg.mainPt ((gridOf m).mainNext p)) ≠
        pg.lapDir s ⟨(gridOf m).K - 1, by omega⟩ := by
      rw [(hsite_out_eq s).2]
      exact Ne.symm ((pg.nonparallel_all (m := m)).2.1 s ⟨(gridOf m).K - 1, by omega⟩ p).1
    have hne2 : unitChord (pg.mainPt (m := m) p) (pg.mainPt ((gridOf m).mainNext p)) ≠
        pg.mainDir ((gridOf m).mainNext p) := by
      rw [(hsite_out_eq s).2]
      have hpn : p ≠ (gridOf m).mainNext p := by
        intro h; have hv := congrArg Fin.val h
        have hlt : p.val + 1 < (gridOf m).P := by
          have := (gridOf m).P_sub_two_ge_BM
          have : s.val * (gridOf m).M < (gridOf m).B * (gridOf m).M :=
            Nat.mul_lt_mul_of_pos_right s.isLt (gridOf m).M_pos
          change s.val * (gridOf m).M + 1 < (gridOf m).P; omega
        rw [(gridOf m).mainNext_val_lt hlt] at hv; omega
      exact ((pg.nonparallel_all (m := m)).1 _ _ hpn).1
    obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff.mp
      ((hcont.eventually_ne hne1).and (hcont.eventually_ne hne2))
    filter_upwards [Ioo_mem_nhdsGT hρ] with δ hδ C hC
    exact hball (by rw [dist_eq_norm]; exact hC.trans hδ.2)
  have hcone_in : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ (s : Fin (gridOf m).B) (C : E m),
      ‖C - pg.mainPt ((gridOf m).siteIdx s)‖ < δ →
      let p := (gridOf m).siteIdx s
      let l0 : Fin (gridOf m).K := ⟨0, by omega⟩
      let cIn := 2 * sin ((pg.mainStepAng ((gridOf m).mainPrev p) + pg.lapStepAng s l0) / 4)
      let N' := cIn⁻¹ • (unitChord (pg.mainPt ((gridOf m).mainPrev p)) C - pg.lapDir s l0)
      ‖N' - pg.entryNormal s‖ < min (-inner ℝ (pg.entryNormal (m := m) s) (left2 ((pg.toLapGeom (m := m) s).φ l0)) / 2) 1 := by
    rw [eventually_all]; intro s
    let p := (gridOf m).siteIdx s
    let l0 : Fin (gridOf m).K := ⟨0, by omega⟩
    let cIn := 2 * sin ((pg.mainStepAng ((gridOf m).mainPrev p) + pg.lapStepAng s l0) / 4)
    have ht := pg.entry_turn_eq (m := m) s
    have hval : cIn⁻¹ • (unitChord (pg.mainPt (m := m) ((gridOf m).mainPrev p)) (pg.mainPt p) - pg.lapDir s l0) =
        pg.entryNormal s := by
      rw [(hsite_in_eq s).2, ht.1, smul_smul, inv_mul_cancel₀ ht.2.ne', one_smul]
    have hcont : ContinuousAt (fun C : E m =>
        cIn⁻¹ • (unitChord (pg.mainPt ((gridOf m).mainPrev p)) C - pg.lapDir s l0)) (pg.mainPt p) :=
      ((unitChord_continuousAt_right (hsite_in_eq s).1).sub continuousAt_const).const_smul cIn⁻¹
    have hsign : inner ℝ (pg.entryNormal (m := m) s) (left2 ((pg.toLapGeom (m := m) s).φ l0)) < 0 :=
      (pg.base_normals_signs (m := m) s).1
    have hrad : 0 < min (-inner ℝ (pg.entryNormal (m := m) s) (left2 ((pg.toLapGeom (m := m) s).φ l0)) / 2) 1 :=
      lt_min (by linarith) one_pos
    obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff.mp
      (hcont.eventually (by dsimp only; rw [hval]; exact Metric.ball_mem_nhds (pg.entryNormal s) hrad))
    filter_upwards [Ioo_mem_nhdsGT hρ] with δ hδ C hC
    have h := hball (by rw [dist_eq_norm]; exact hC.trans hδ.2)
    rwa [dist_eq_norm] at h
  have hcone_out : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ (s : Fin (gridOf m).B) (C : E m),
      ‖C - pg.mainPt ((gridOf m).siteIdx s)‖ < δ →
      let p := (gridOf m).siteIdx s
      let lK : Fin (gridOf m).K := ⟨(gridOf m).K - 1, by omega⟩
      let l0 : Fin (gridOf m).K := ⟨0, by omega⟩
      let cOut := 2 * sin ((pg.lapStepAng s lK + pg.mainStepAng p) / 4)
      let N' := cOut⁻¹ • (pg.lapDir s lK - unitChord C (pg.mainPt ((gridOf m).mainNext p)))
      ‖N' - pg.exitNormal s‖ < min (inner ℝ (pg.exitNormal (m := m) s) (left2 ((pg.toLapGeom (m := m) s).φ l0)) / 2) 1 := by
    rw [eventually_all]; intro s
    let p := (gridOf m).siteIdx s
    let lK : Fin (gridOf m).K := ⟨(gridOf m).K - 1, by omega⟩
    let l0 : Fin (gridOf m).K := ⟨0, by omega⟩
    let cOut := 2 * sin ((pg.lapStepAng s lK + pg.mainStepAng p) / 4)
    have ht := pg.exit_turn_eq (m := m) s
    have hval : cOut⁻¹ • (pg.lapDir s lK - unitChord (pg.mainPt (m := m) p) (pg.mainPt ((gridOf m).mainNext p))) =
        pg.exitNormal s := by
      rw [(hsite_out_eq s).2, ht.1, smul_smul, inv_mul_cancel₀ ht.2.ne', one_smul]
    have hcont : ContinuousAt (fun C : E m =>
        cOut⁻¹ • (pg.lapDir s lK - unitChord C (pg.mainPt ((gridOf m).mainNext p)))) (pg.mainPt p) :=
      (continuousAt_const.sub (unitChord_continuousAt_left (hsite_out_eq s).1)).const_smul cOut⁻¹
    have hsign : 0 < inner ℝ (pg.exitNormal (m := m) s) (left2 ((pg.toLapGeom (m := m) s).φ l0)) :=
      (pg.base_normals_signs (m := m) s).2
    have hrad : 0 < min (inner ℝ (pg.exitNormal (m := m) s) (left2 ((pg.toLapGeom (m := m) s).φ l0)) / 2) 1 :=
      lt_min (by linarith) one_pos
    obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff.mp
      (hcont.eventually (by dsimp only; rw [hval]; exact Metric.ball_mem_nhds (pg.exitNormal s) hrad))
    filter_upwards [Ioo_mem_nhdsGT hρ] with δ hδ C hC
    have h := hball (by rw [dist_eq_norm]; exact hC.trans hδ.2)
    rwa [dist_eq_norm] at h
  -- Strict support of perturbed walls
  have hentry_0 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ (s : Fin (gridOf m).B) (C : E m),
      ‖C - pg.mainPt ((gridOf m).siteIdx s)‖ < δ →
      let p := (gridOf m).siteIdx s
      let l0 : Fin (gridOf m).K := ⟨0, by omega⟩
      inner ℝ (unitChord (pg.mainPt ((gridOf m).mainPrev p)) C - pg.lapDir s l0) (0 - C) < 0 := by
    rw [eventually_all]; intro s
    let p := (gridOf m).siteIdx s
    let l0 : Fin (gridOf m).K := ⟨0, by omega⟩
    have hN : ContinuousAt (fun C : E m => unitChord (pg.mainPt ((gridOf m).mainPrev p)) C - pg.lapDir s l0)
        (pg.mainPt p) := (unitChord_continuousAt_right (hsite_in_eq s).1).sub continuousAt_const
    have hneg : inner ℝ (unitChord (pg.mainPt (m := m) ((gridOf m).mainPrev p)) (pg.mainPt p) - pg.lapDir s l0)
        (0 - pg.mainPt p) < 0 := by
      rw [(hsite_in_eq s).2, (pg.entry_turn_eq s).1, real_inner_smul_left]
      exact mul_neg_of_pos_of_neg (pg.entry_turn_eq (m := m) s).2 (bc.hentry_sup_0 s)
    filter_upwards [inner_perturb_self hN hneg, Ioo_mem_nhdsGT one_pos] with δ hδ ⟨h0', _⟩ C hC
    exact hδ C 0 hC (by simpa using h0')
  have hentry_anc : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ (s : Fin (gridOf m).B) (a : Anchor m),
      ¬ anchorAtMain ((gridOf m).siteIdx s) a →
      ∀ (C x : E m), ‖C - pg.mainPt ((gridOf m).siteIdx s)‖ < δ → ‖x - anchorPt pg bc.θ a‖ < δ →
      let p := (gridOf m).siteIdx s
      let l0 : Fin (gridOf m).K := ⟨0, by omega⟩
      inner ℝ (unitChord (pg.mainPt ((gridOf m).mainPrev p)) C - pg.lapDir s l0) (x - C) < 0 := by
    rw [eventually_all]; intro s; rw [eventually_all]; intro a
    by_cases hat : anchorAtMain ((gridOf m).siteIdx s) a
    · exact Eventually.of_forall fun _ h => absurd hat h
    · simp only [hat, not_false_eq_true, forall_true_left]
      let p := (gridOf m).siteIdx s
      let l0 : Fin (gridOf m).K := ⟨0, by omega⟩
      have hN : ContinuousAt (fun C : E m => unitChord (pg.mainPt ((gridOf m).mainPrev p)) C - pg.lapDir s l0)
          (pg.mainPt p) := (unitChord_continuousAt_right (hsite_in_eq s).1).sub continuousAt_const
      have hneg : inner ℝ (unitChord (pg.mainPt (m := m) ((gridOf m).mainPrev p)) (pg.mainPt p) - pg.lapDir s l0)
          (anchorPt pg bc.θ a - pg.mainPt p) < 0 := by
        rw [(hsite_in_eq s).2, (pg.entry_turn_eq s).1, real_inner_smul_left]
        exact mul_neg_of_pos_of_neg (pg.entry_turn_eq (m := m) s).2 (bc.hentry_sup_anc s a hat)
      exact inner_perturb_self hN hneg
  have hexit_0 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ (s : Fin (gridOf m).B) (C : E m),
      ‖C - pg.mainPt ((gridOf m).siteIdx s)‖ < δ →
      let p := (gridOf m).siteIdx s
      let lK : Fin (gridOf m).K := ⟨(gridOf m).K - 1, by omega⟩
      inner ℝ (pg.lapDir s lK - unitChord C (pg.mainPt ((gridOf m).mainNext p))) (0 - C) < 0 := by
    rw [eventually_all]; intro s
    let p := (gridOf m).siteIdx s
    let lK : Fin (gridOf m).K := ⟨(gridOf m).K - 1, by omega⟩
    have hN : ContinuousAt (fun C : E m => pg.lapDir s lK - unitChord C (pg.mainPt ((gridOf m).mainNext p)))
        (pg.mainPt p) := continuousAt_const.sub (unitChord_continuousAt_left (hsite_out_eq s).1)
    have hneg : inner ℝ (pg.lapDir s lK - unitChord (pg.mainPt (m := m) p) (pg.mainPt ((gridOf m).mainNext p)))
        (0 - pg.mainPt p) < 0 := by
      rw [(hsite_out_eq s).2, (pg.exit_turn_eq s).1, real_inner_smul_left]
      exact mul_neg_of_pos_of_neg (pg.exit_turn_eq (m := m) s).2 (bc.hexit_sup_0 s)
    filter_upwards [inner_perturb_self hN hneg, Ioo_mem_nhdsGT one_pos] with δ hδ ⟨h0', _⟩ C hC
    exact hδ C 0 hC (by simpa using h0')
  have hexit_anc : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ (s : Fin (gridOf m).B) (a : Anchor m),
      ¬ anchorAtMain ((gridOf m).siteIdx s) a →
      ∀ (C x : E m), ‖C - pg.mainPt ((gridOf m).siteIdx s)‖ < δ → ‖x - anchorPt pg bc.θ a‖ < δ →
      let p := (gridOf m).siteIdx s
      let lK : Fin (gridOf m).K := ⟨(gridOf m).K - 1, by omega⟩
      inner ℝ (pg.lapDir s lK - unitChord C (pg.mainPt ((gridOf m).mainNext p))) (x - C) < 0 := by
    rw [eventually_all]; intro s; rw [eventually_all]; intro a
    by_cases hat : anchorAtMain ((gridOf m).siteIdx s) a
    · exact Eventually.of_forall fun _ h => absurd hat h
    · simp only [hat, not_false_eq_true, forall_true_left]
      let p := (gridOf m).siteIdx s
      let lK : Fin (gridOf m).K := ⟨(gridOf m).K - 1, by omega⟩
      have hN : ContinuousAt (fun C : E m => pg.lapDir s lK - unitChord C (pg.mainPt ((gridOf m).mainNext p)))
          (pg.mainPt p) := continuousAt_const.sub (unitChord_continuousAt_left (hsite_out_eq s).1)
      have hneg : inner ℝ (pg.lapDir s lK - unitChord (pg.mainPt (m := m) p) (pg.mainPt ((gridOf m).mainNext p)))
          (anchorPt pg bc.θ a - pg.mainPt p) < 0 := by
        rw [(hsite_out_eq s).2, (pg.exit_turn_eq s).1, real_inner_smul_left]
        exact mul_neg_of_pos_of_neg (pg.exit_turn_eq (m := m) s).2 (bc.hexit_sup_anc s a hat)
      exact inner_perturb_self hN hneg
  have hprev_0 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ (s : Fin (gridOf m).B) (C : E m),
      ‖C - pg.mainPt ((gridOf m).siteIdx s)‖ < δ →
      let p := (gridOf m).siteIdx s
      let pP := (gridOf m).mainPrev p
      inner ℝ (pg.mainDir ((gridOf m).mainPrev pP) - unitChord (pg.mainPt pP) C) (0 - pg.mainPt pP) < 0 := by
    rw [eventually_all]; intro s
    let p := (gridOf m).siteIdx s
    let pP := (gridOf m).mainPrev p
    have hu := site_neighbors_unbent pg bc.θ s
    have hN : ContinuousAt (fun C : E m => pg.mainDir ((gridOf m).mainPrev pP) - unitChord (pg.mainPt pP) C)
        (pg.mainPt p) := continuousAt_const.sub (unitChord_continuousAt_right (hsite_in_eq s).1)
    have hneg : inner ℝ (pg.mainDir ((gridOf m).mainPrev pP) - unitChord (pg.mainPt (m := m) pP) (pg.mainPt p))
        (0 - pg.mainPt pP) < 0 := by
      rw [(hsite_in_eq s).2, ← hu.1, ← hu.2.1]; exact bc.hmain_sup_0 pP
    filter_upwards [inner_perturb_fn hN hneg, Ioo_mem_nhdsGT one_pos] with δ hδ ⟨h0', _⟩ C hC
    exact hδ C 0 hC (by simpa using h0')
  have hprev_anc : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ (s : Fin (gridOf m).B) (a : Anchor m),
      ¬ anchorAtMain ((gridOf m).mainPrev ((gridOf m).siteIdx s)) a →
      ∀ (C x : E m), ‖C - pg.mainPt ((gridOf m).siteIdx s)‖ < δ → ‖x - anchorPt pg bc.θ a‖ < δ →
      let p := (gridOf m).siteIdx s
      let pP := (gridOf m).mainPrev p
      inner ℝ (pg.mainDir ((gridOf m).mainPrev pP) - unitChord (pg.mainPt pP) C) (x - pg.mainPt pP) < 0 := by
    rw [eventually_all]; intro s; rw [eventually_all]; intro a
    by_cases hat : anchorAtMain ((gridOf m).mainPrev ((gridOf m).siteIdx s)) a
    · exact Eventually.of_forall fun _ h => absurd hat h
    · simp only [hat, not_false_eq_true, forall_true_left]
      let p := (gridOf m).siteIdx s
      let pP := (gridOf m).mainPrev p
      have hu := site_neighbors_unbent pg bc.θ s
      have hN : ContinuousAt (fun C : E m => pg.mainDir ((gridOf m).mainPrev pP) - unitChord (pg.mainPt pP) C)
          (pg.mainPt p) := continuousAt_const.sub (unitChord_continuousAt_right (hsite_in_eq s).1)
      have hneg : inner ℝ (pg.mainDir ((gridOf m).mainPrev pP) - unitChord (pg.mainPt (m := m) pP) (pg.mainPt p))
          (anchorPt pg bc.θ a - pg.mainPt pP) < 0 := by
        rw [(hsite_in_eq s).2, ← hu.1, ← hu.2.1]; exact bc.hmain_sup_anc pP a hat
      exact inner_perturb_fn hN hneg
  have hnext_0 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ (s : Fin (gridOf m).B) (C : E m),
      ‖C - pg.mainPt ((gridOf m).siteIdx s)‖ < δ →
      let p := (gridOf m).siteIdx s
      let pN := (gridOf m).mainNext p
      inner ℝ (unitChord C (pg.mainPt pN) - pg.mainDir pN) (0 - pg.mainPt pN) < 0 := by
    rw [eventually_all]; intro s
    let p := (gridOf m).siteIdx s
    let pN := (gridOf m).mainNext p
    have hu := site_neighbors_unbent pg bc.θ s
    have hN : ContinuousAt (fun C : E m => unitChord C (pg.mainPt pN) - pg.mainDir pN)
        (pg.mainPt p) := (unitChord_continuousAt_left (hsite_out_eq s).1).sub continuousAt_const
    have hneg : inner ℝ (unitChord (pg.mainPt (m := m) p) (pg.mainPt pN) - pg.mainDir pN)
        (0 - pg.mainPt pN) < 0 := by
      rw [(hsite_out_eq s).2, ← hu.2.2.1, ← hu.2.2.2]; exact bc.hmain_sup_0 pN
    filter_upwards [inner_perturb_fn hN hneg, Ioo_mem_nhdsGT one_pos] with δ hδ ⟨h0', _⟩ C hC
    exact hδ C 0 hC (by simpa using h0')
  have hnext_anc : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ (s : Fin (gridOf m).B) (a : Anchor m),
      ¬ anchorAtMain ((gridOf m).mainNext ((gridOf m).siteIdx s)) a →
      ∀ (C x : E m), ‖C - pg.mainPt ((gridOf m).siteIdx s)‖ < δ → ‖x - anchorPt pg bc.θ a‖ < δ →
      let p := (gridOf m).siteIdx s
      let pN := (gridOf m).mainNext p
      inner ℝ (unitChord C (pg.mainPt pN) - pg.mainDir pN) (x - pg.mainPt pN) < 0 := by
    rw [eventually_all]; intro s; rw [eventually_all]; intro a
    by_cases hat : anchorAtMain ((gridOf m).mainNext ((gridOf m).siteIdx s)) a
    · exact Eventually.of_forall fun _ h => absurd hat h
    · simp only [hat, not_false_eq_true, forall_true_left]
      let p := (gridOf m).siteIdx s
      let pN := (gridOf m).mainNext p
      have hu := site_neighbors_unbent pg bc.θ s
      have hN : ContinuousAt (fun C : E m => unitChord C (pg.mainPt pN) - pg.mainDir pN)
          (pg.mainPt p) := (unitChord_continuousAt_left (hsite_out_eq s).1).sub continuousAt_const
      have hneg : inner ℝ (unitChord (pg.mainPt (m := m) p) (pg.mainPt pN) - pg.mainDir pN)
          (anchorPt pg bc.θ a - pg.mainPt pN) < 0 := by
        rw [(hsite_out_eq s).2, ← hu.2.2.1, ← hu.2.2.2]; exact bc.hmain_sup_anc pN a hat
      exact inner_perturb_fn hN hneg
  -- Unperturbed walls against perturbed vertices
  have hmain_anc : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ (p : Fin (gridOf m).P) (a : Anchor m), ¬ anchorAtMain p a →
      ∀ x : E m, ‖x - anchorPt pg bc.θ a‖ < δ →
      inner ℝ (mainInDir pg bc.θ p - mainOutDir pg bc.θ p) (x - pg.mainPt p) < 0 := by
    rw [eventually_all]; intro p; rw [eventually_all]; intro a
    by_cases hat : anchorAtMain p a
    · exact Eventually.of_forall fun _ h => absurd hat h
    · simp only [hat, not_false_eq_true, forall_true_left]
      filter_upwards [inner_perturb_ball (bc.hmain_sup_anc p a hat), Ioo_mem_nhdsGT one_pos] with δ hδ ⟨h0', _⟩ x hx
      exact hδ x (pg.mainPt p) hx (by simpa using h0')
  have hsite_rad_anc : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ (s : Fin (gridOf m).B) (a : Anchor m),
      ¬ anchorAtMain ((gridOf m).siteIdx s) a →
      ∀ x : E m, ‖x - anchorPt pg bc.θ a‖ < δ →
      inner ℝ (pg.mainNormal (m := m) ((gridOf m).siteIdx s)) (x - pg.mainPt ((gridOf m).siteIdx s)) < 0 := by
    rw [eventually_all]; intro s; rw [eventually_all]; intro a
    by_cases hat : anchorAtMain ((gridOf m).siteIdx s) a
    · exact Eventually.of_forall fun _ h => absurd hat h
    · simp only [hat, not_false_eq_true, forall_true_left]
      filter_upwards [inner_perturb_ball (bc.hsite_rad_anc s a hat), Ioo_mem_nhdsGT one_pos] with δ hδ ⟨h0', _⟩ x hx
      exact hδ x (pg.mainPt ((gridOf m).siteIdx s)) hx (by simpa using h0')
  have hlap_0 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ (s : Fin (gridOf m).B) (l : Fin (gridOf m).K) (y : E m),
      ‖y - pg.lapPt s l‖ < δ → inner ℝ (pg.lapNormal (m := m) s l) (0 - y) < 0 := by
    rw [eventually_all]; intro s; rw [eventually_all]; intro l
    filter_upwards [inner_perturb_ball (bc.hlap_sup_0 s l), Ioo_mem_nhdsGT one_pos] with δ hδ ⟨h0', _⟩ y hy
    exact hδ 0 y (by simpa using h0') hy
  have hlap_anc : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ (s : Fin (gridOf m).B) (l : Fin (gridOf m).K) (a : Anchor m),
      ¬ anchorAtLap s l a → ∀ (x y : E m), ‖x - anchorPt pg bc.θ a‖ < δ → ‖y - pg.lapPt s l‖ < δ →
      inner ℝ (pg.lapNormal (m := m) s l) (x - y) < 0 := by
    rw [eventually_all]; intro s; rw [eventually_all]; intro l; rw [eventually_all]; intro a
    by_cases hat : anchorAtLap s l a
    · exact Eventually.of_forall fun _ h => absurd hat h
    · simp only [hat, not_false_eq_true, forall_true_left]
      exact inner_perturb_ball (bc.hlap_sup_anc s l a hat)
  have hpflip_anc : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      ∀ (s : Fin (gridOf m).B) (hs : mainRole ((gridOf m).gapLeft s) = .pflip s) (a : Anchor m),
      a ≠ .pflipMid s hs → ∀ x : E m, ‖x - anchorPt pg bc.θ a‖ < δ →
      let α := pg.mainDirAng ((gridOf m).gapLeft s) + π / 2
      inner ℝ (pFlipDir (m := m) α bc.θ 0 - pFlipDir α bc.θ 1) (x - anchorPt pg bc.θ (.pflipMid s hs)) < 0 := by
    rw [eventually_all]; intro s
    by_cases hs : mainRole ((gridOf m).gapLeft s) = .pflip s
    · simp only [hs, forall_true_left]; rw [eventually_all]; intro a
      by_cases hsame : a = .pflipMid s hs
      · exact Eventually.of_forall fun _ h => absurd hsame h
      · simp only [ne_eq, hsame, not_false_eq_true, forall_true_left]
        filter_upwards [inner_perturb_ball (bc.hpflip_sup_anc s hs a hsame), Ioo_mem_nhdsGT one_pos] with δ hδ ⟨h0', _⟩ x hx
        exact hδ x (anchorPt pg bc.θ (.pflipMid s hs)) hx (by simpa using h0')
    · exact Eventually.of_forall fun _ h => absurd h hs
  have hqbend_anc : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      ∀ (i : Fin m) (hi : 0 < i.val) (isOut : Bool) (k : Fin 6) (a : Anchor m),
      a ≠ .qbendInt i hi isOut k → ∀ x : E m, ‖x - anchorPt pg bc.θ a‖ < δ →
      let s := qbendGap i isOut
      let α := pg.mainDirAng ((gridOf m).gapLeft s) + π / 2
      inner ℝ (qDir α bc.θ (qbendSign isOut) (perpAxis i) k.castSucc -
          qDir α bc.θ (qbendSign isOut) (perpAxis i) k.succ)
        (x - anchorPt pg bc.θ (.qbendInt i hi isOut k)) < 0 := by
    rw [eventually_all]; intro i
    by_cases hi : 0 < i.val
    · simp only [hi, forall_true_left]
      rw [eventually_all]; intro isOut; rw [eventually_all]; intro k; rw [eventually_all]; intro a
      by_cases hsame : a = .qbendInt i hi isOut k
      · exact Eventually.of_forall fun _ h => absurd hsame h
      · simp only [ne_eq, hsame, not_false_eq_true, forall_true_left]
        filter_upwards [inner_perturb_ball (bc.hqbend_sup_anc i hi isOut k a hsame), Ioo_mem_nhdsGT one_pos] with δ hδ ⟨h0', _⟩ x hx
        exact hδ x (anchorPt pg bc.θ (.qbendInt i hi isOut k)) hx (by simpa using h0')
    · exact Eventually.of_forall fun _ h => absurd h hi
  have hall := h0.and (hchord_in_ne.and (hchord_out_ne.and (hdir_in_out.and (hdir_out_out.and
    (hdir_in_adj.and (hdir_out_adj.and (hcone_in.and (hcone_out.and (hentry_0.and (hentry_anc.and
    (hexit_0.and (hexit_anc.and (hprev_0.and (hprev_anc.and (hnext_0.and (hnext_anc.and
    (hmain_anc.and (hsite_rad_anc.and (hlap_0.and (hlap_anc.and (hpflip_anc.and hqbend_anc)))))))))))))))))))))
  obtain ⟨δ, ⟨hδ0, hδq, hδL⟩, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22⟩ :=
    hall.exists
  exact ⟨{
    δ := δ, hδ_pos := hδ0, hδ_lt_quarter := hδq, hδ_lt_lapL := hδL,
    hchord_in_ne := h1, hchord_out_ne := h2, hdir_in_out := h3, hdir_out_out := h4,
    hdir_in_adj := h5, hdir_out_adj := h6, hcone_in := h7, hcone_out := h8,
    hentry_0 := h9, hentry_anc := h10, hexit_0 := h11, hexit_anc := h12,
    hprev_0 := h13, hprev_anc := h14, hnext_0 := h15, hnext_anc := h16,
    hmain_anc := h17, hsite_rad_anc := h18, hlap_0 := h19, hlap_anc := h20,
    hpflip_anc := h21, hqbend_anc := h22
  }⟩

end UniformMargin

end MinkowskiBilliard.V4.Dual
