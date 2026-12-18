module

public import MinkowskiBilliardLean.V3.Theorem1
public import MinkowskiBilliardLean.V4.FractionalFlow

/-! Copy 0 (`V3`, primal-parity `ν = m`) fractional-lap `flowStage` transitions and
    vertex-count parity theorem (`Fintype.card (V3.Vert m N_lap) % 2 = m % 2`). -/

@[expose] public section
noncomputable section
open Set Filter Topology Function Metric
open scoped ContDiff
namespace MinkowskiBilliard.V4.Copy0

open Real Circular Caps Assembly Shear V3 V4

section Parity0

variable {m : ℕ} [NeZero m]

omit [NeZero m] in
theorem card_Vert_parity (N_lap : Fin m × Bool × Fin 7 → ℕ) :
    Fintype.card (Vert m N_lap) % 2 = m % 2 := by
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
  -- Count the `.pflip` main vertices: `flipGapFinal` + `flipGapMid j` (`j : Fin m`) = `m + 1`!
  let S_pf : Finset (Fin (gridOf m).P) :=
    insert ((gridOf m).gapLeft flipGapFinal)
      (Finset.univ.image (fun j : Fin m => (gridOf m).gapLeft (flipGapMid j)))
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
      Finset.univ.image (fun j : Fin m => (gridOf m).gapLeft (flipGapMid j)) := by
    simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
    intro j h
    have hM := (gridOf m).M_pos
    have hv := congrArg Fin.val h
    change (17 * j.val + 8) * (gridOf m).M + (gridOf m).M / 2 =
      (17 * m + 1) * (gridOf m).M + (gridOf m).M / 2 at hv
    have hmul : (17 * j.val + 8) * (gridOf m).M = (17 * m + 1) * (gridOf m).M := by omega
    have h1 := Nat.eq_of_mul_eq_mul_right hM hmul
    omega
  have hinj : InjOn (fun j : Fin m => (gridOf m).gapLeft (flipGapMid j)) (Finset.univ : Finset (Fin m)) := by
    intro j₁ _ j₂ _ h
    have hM := (gridOf m).M_pos
    have hv := congrArg Fin.val h
    change (17 * j₁.val + 8) * (gridOf m).M + (gridOf m).M / 2 =
      (17 * j₂.val + 8) * (gridOf m).M + (gridOf m).M / 2 at hv
    have hmul : (17 * j₁.val + 8) * (gridOf m).M = (17 * j₂.val + 8) * (gridOf m).M := by omega
    have h1 := Nat.eq_of_mul_eq_mul_right hM hmul
    exact Fin.ext (by omega)
  have hcard_pf : ∑ p : Fin (gridOf m).P,
      (if ∃ s : Fin (gridOf m).B, mainRole p = .pflip s then 1 else 0) = m + 1 := by
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one, hfilt]
    dsimp only [S_pf]
    rw [Finset.card_insert_of_notMem hnotmem, Finset.card_image_of_injOn hinj, Finset.card_univ, Fintype.card_fin]
  rw [hcard_pf]
  omega


end Parity0

section FlowStages0

variable {m : ℕ} [NeZero m]

def flowLapCount (N : ℕ) (N_mid : Fin m × Bool → ℕ) : Fin m × Bool × Fin 7 → ℕ :=
  fun t => if t.2.2.val = 0 ∨ t.2.2.val = 4 then N else if t.2.2.val = 3 then N_mid (t.1, t.2.1) else 1

/-- 1-parameter forward change patch at mark `(i, b, a)` (`a = 0` with `flow τ`, `a = 4` with `flow (-τ)`). -/
def flowPatchFwd (pg : PerturbedGrid (gridOf m)) (i : Fin m) (b : Bool) (a : Fin 7)
    (Ψ : ℝ → U m → U m) (τ : ℝ) (u : U m) : Circular.E m :=
  let s := markSite i b a
  have hK := (gridOf m).K_ge
  sphModFwd (pg.lapDir s ⟨0, by omega⟩) (pg.lapDir s ⟨1, by omega⟩) (pg.lapDir s ⟨2, by omega⟩)
    (markFrame pg i b a ⟨1, by omega⟩) (markFrame pg i b a ⟨2, by omega⟩) Ψ τ u

theorem flowPatchFwd_deform (pg : PerturbedGrid (gridOf m)) (i : Fin m) (b : Bool) (a : Fin 7)
    {Ψ : ℝ → U m → U m}
    (hΨ_sm : ∀ᶠ p : ℝ × U m in 𝓝 (0, 0), ContDiffAt ℝ ∞ (fun q : ℝ × U m => Ψ q.1 q.2) p)
    (hΨ_0 : Ψ 0 0 = 0)
    (hΨ_id : ∀ᶠ u in 𝓝 (0 : U m), Ψ 0 u = u) :
    Deform (pg.lapDir (markSite i b a) ⟨1, by have := (gridOf m).K_ge; omega⟩)
      (flowPatchFwd pg i b a Ψ) := by
  have hK := (gridOf m).K_ge
  exact sphModFwd_deform (markFrame_ortho pg i b a ⟨1, by omega⟩) hΨ_sm hΨ_0 hΨ_id

theorem flowPatchFwd_normal_planar (pg : PerturbedGrid (gridOf m)) (i : Fin m) (b : Bool) (a : Fin 7)
    {mult : ℝ → U m → ℝ} {τ : ℝ}
    (hmult : ContDiffAt ℝ ∞ (mult τ) 0)
    (himm : Immersed (flowPatchFwd pg i b a (fun t => adjust i (mult t)) τ)
      (normal (pg.lapDir (markSite i b a) ⟨1, by have := (gridOf m).K_ge; omega⟩)
        (flowPatchFwd pg i b a (fun t => adjust i (mult t)) τ))) :
    IsPlanar (normal (pg.lapDir (markSite i b a) ⟨1, by have := (gridOf m).K_ge; omega⟩)
      (flowPatchFwd pg i b a (fun t => adjust i (mult t)) τ) 0) := by
  have hK := (gridOf m).K_ge
  have hF1 := markFrame_ortho pg i b a ⟨1, by omega⟩
  have hv1 := IsPlanar.of_left2 (m := m) (pg.lapDirAng (markSite i b a) ⟨1, by omega⟩)
  have hW1i := markFrame_i_planar pg i b a ⟨1, by omega⟩
  exact sphModFwd_normal_planar hF1 hv1 hW1i hmult himm

/-- Stage map at every vertex `v` for `V3` with `N` fractional laps at `a ∈ {0, 4}`. -/
def flowStage {β : ℝ} {hβ0 : 0 < β} {hβ1 : β < π / 2} {r_tgt : ℝ}
    (fl : ∀ (i : Fin m) (b : Bool), SwFlowData (m := m) hβ0 hβ1 i b r_tgt)
    (N : ℕ) (N_mid : Fin m × Bool → ℕ)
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
    if hj : j < m then
      if 2 ≤ rem ∧ rem ≤ 5 then (fl ⟨j, hj⟩ false).flow 1
      else if 10 ≤ rem ∧ rem ≤ 13 then (fl ⟨j, hj⟩ true).flow 1
      else id
    else id


omit [NeZero m] in
private theorem flowStage_mark_eq {β : ℝ} {hβ0 : 0 < β} {hβ1 : β < π / 2} {r_tgt : ℝ}
    (fl : ∀ (i : Fin m) (b : Bool), SwFlowData (m := m) hβ0 hβ1 i b r_tgt)
    (N : ℕ) (N_mid : Fin m × Bool → ℕ) (v : Vert m (flowLapCount N N_mid))
    {i : Fin m} {b : Bool} {a : Fin 7} (hr : mainRole v.1 = .mark i b a) (u : U m) :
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

omit [NeZero m] in
private theorem flowStage_nonmark {β : ℝ} {hβ0 : 0 < β} {hβ1 : β < π / 2} {r_tgt : ℝ}
    (fl : ∀ (i : Fin m) (b : Bool), SwFlowData (m := m) hβ0 hβ1 i b r_tgt)
    (N : ℕ) (N_mid : Fin m × Bool → ℕ) (v : Vert m (flowLapCount N N_mid))
    (hnm : ∀ i b a, mainRole v.1 ≠ .mark i b a) :
    flowStage fl N N_mid v =
      let j := v.1.val / (17 * (gridOf m).M)
      let rem := (v.1.val % (17 * (gridOf m).M)) / (gridOf m).M
      if hj : j < m then
        if 2 ≤ rem ∧ rem ≤ 5 then (fl ⟨j, hj⟩ false).flow 1
        else if 10 ≤ rem ∧ rem ≤ 13 then (fl ⟨j, hj⟩ true).flow 1
        else id
      else id := by
  unfold flowStage
  cases hr : mainRole v.1 with
  | mark i b a => exact absurd hr (hnm i b a)
  | _ => rfl

omit [NeZero m] in
theorem flowStage_a3 {β : ℝ} {hβ0 : 0 < β} {hβ1 : β < π / 2} {r_tgt : ℝ}
    (fl : ∀ (i : Fin m) (b : Bool), SwFlowData (m := m) hβ0 hβ1 i b r_tgt)
    (N : ℕ) (N_mid : Fin m × Bool → ℕ) (i : Fin m) (b : Bool) :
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

omit [NeZero m] in
theorem flowStage_switch {β : ℝ} {hβ0 : 0 < β} {hβ1 : β < π / 2} {r_tgt : ℝ}
    (fl : ∀ (i : Fin m) (b : Bool), SwFlowData (m := m) hβ0 hβ1 i b r_tgt)
    (N : ℕ) (N_mid : Fin m × Bool → ℕ) (i : Fin m) (b : Bool) :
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
    (fl : ∀ (i : Fin m) (b : Bool), SwFlowData (m := m) hβ0 hβ1 i b r_tgt)
    (p : Fin (gridOf m).P)
    (hnm_p : ∀ i b a, mainRole p ≠ .mark i b a)
    (u : U m) :
    (let j := p.val / (17 * (gridOf m).M)
     let rem := (p.val % (17 * (gridOf m).M)) / (gridOf m).M
     if hj : j < m then
       if 2 ≤ rem ∧ rem ≤ 5 then (fl ⟨j, hj⟩ false).flow 1
       else if 10 ≤ rem ∧ rem ≤ 13 then (fl ⟨j, hj⟩ true).flow 1
       else id
     else id) u =
    (let p' := (gridOf m).mainPrev p
     let j := p'.val / (17 * (gridOf m).M)
     let rem := (p'.val % (17 * (gridOf m).M)) / (gridOf m).M
     if hj : j < m then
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
    have hp'_ge : m * (17 * (gridOf m).M) ≤ p'.val := by
      rw [hp'_val]
      have hB : (gridOf m).B = 17 * m + 2 := rfl
      have h1 : m * (17 * (gridOf m).M) ≤ (gridOf m).B * (gridOf m).M := by
        rw [hB, ← mul_assoc, mul_comm m 17]
        exact Nat.mul_le_mul_right _ (by omega)
      have hBM := (gridOf m).P_sub_two_ge_BM
      omega
    have hdv : p.val / (17 * (gridOf m).M) = 0 := by rw [hp0]; simp
    have hrv : (p.val % (17 * (gridOf m).M)) / (gridOf m).M = 0 := by rw [hp0]; simp
    have hdp : ¬ p'.val / (17 * (gridOf m).M) < m := by
      intro hlt
      have h1 := Nat.lt_mul_of_div_lt hlt (by positivity : 0 < 17 * (gridOf m).M)
      omega
    rw [hdv, hrv, dite_eq_left (NeZero.pos m), dite_eq_right hdp]; simp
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
        by_cases hj : j < m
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
        by_cases hj1 : j + 1 < m
        · rw [dite_eq_left hj1, dite_eq_left (by omega : j < m)]; simp
        · rw [dite_eq_right hj1]
          by_cases hj : j < m
          · rw [dite_eq_left hj]; simp
          · rw [dite_eq_right hj]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
/-- Exact stage transition law along `stepPerm` near `0`. -/
theorem flowStage_step {β : ℝ} {hβ0 : 0 < β} {hβ1 : β < π / 2} {r_tgt : ℝ}
    (fl : ∀ (i : Fin m) (b : Bool), SwFlowData (m := m) hβ0 hβ1 i b r_tgt)
    {N : ℕ} (hN : 1 ≤ N) (N_mid : Fin m × Bool → ℕ)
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
  have hall_ball : ∀ᶠ u in 𝓝 (0 : U m), ∀ (i : Fin m) (b : Bool), u ∈ Metric.ball (0 : U m) (fl i b).δ :=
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
            have h1 : (17 * i.val + (if b then 10 else 2) + a.val) < 17 * m + 2 := by
              have := i.isLt; have := a.isLt; cases b <;> simp <;> omega
            have h2 : ((gridOf m).siteIdx (markSite i b a)).val < (17 * m + 2) * (gridOf m).M :=
              Nat.mul_lt_mul_of_pos_right h1 hMp
            have hP_ge : (17 * m + 2) * (gridOf m).M + 1 < (gridOf m).P := by
              have hB : (gridOf m).B = 17 * m + 2 := rfl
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


end FlowStages0

end MinkowskiBilliard.V4.Copy0
