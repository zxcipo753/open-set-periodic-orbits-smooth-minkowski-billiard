module

public import MinkowskiBilliardLean.V4.Theorem1Copy1A

/-! Copy 1 (`V4.Dual`, dual-parity `ν = m + 1`) full quantitative `O_k(1 / N)` cap package
    and `SubdivInput` builder (`copy1_package`). -/

@[expose] public section
noncomputable section
open Set Filter Topology Function Metric
open scoped ContDiff
namespace MinkowskiBilliard.V4.Copy1

open Real Circular Caps Assembly Shear V4 V4.Dual V4.T1

section Copy1Package

variable {m : ℕ} [NeZero m]

omit [NeZero m] in
private theorem critical_add_smul {f g : U m → ℝ} (a b : ℝ) (hf : Critical f) (hg : Critical g) :
    Critical (fun u => a * f u + b * g u) where
  zero := by rw [hf.zero, hg.zero, mul_zero, mul_zero, add_zero]
  smooth := (hf.smooth.and hg.smooth).mono fun _ h =>
    (contDiffAt_const.mul h.1).add (contDiffAt_const.mul h.2)
  deriv := by
    have hf0 : HasFDerivAt f (0 : U m →L[ℝ] ℝ) 0 := by
      have hd := (hf.smooth.self_of_nhds.differentiableAt (by simp)).hasFDerivAt
      rwa [hf.deriv] at hd
    have hg0 : HasFDerivAt g (0 : U m →L[ℝ] ℝ) 0 := by
      have hd := (hg.smooth.self_of_nhds.differentiableAt (by simp)).hasFDerivAt
      rwa [hg.deriv] at hd
    have h := ((hf0.const_smul a).add (hg0.const_smul b)).fderiv
    change fderiv ℝ (a • f + b • g) 0 = 0
    simpa only [smul_zero, add_zero] using h

omit [NeZero m] in
private theorem norm_eq_one_of_inner_self {x : E m} (h : inner ℝ x x = 1) : ‖x‖ = 1 := by
  have hsq : ‖x‖ ^ 2 = 1 := by rw [← real_inner_self_eq_norm_sq, h]
  rcases sq_eq_one_iff.mp hsq with h1 | h1
  · exact h1
  · linarith [norm_nonneg x]

omit [NeZero m] in
private theorem contDiffAt_of_immersed {q n : U m → E m} (himm : Immersed q n) :
    ∀ᶠ u in 𝓝 (0 : U m), ContDiffAt ℝ ∞ q u := by
  have heq : q = fun u => ∑ k : Fin (m + 1),
      (form q u (EuclideanSpace.basisFun (Fin (m + 1)) ℝ k)) • EuclideanSpace.basisFun (Fin (m + 1)) ℝ k := by
    funext u
    have hrep := (EuclideanSpace.basisFun (Fin (m + 1)) ℝ).sum_repr' (q u)
    symm; convert hrep using 2 with k
    unfold form; rw [innerSL_apply_apply, real_inner_comm]
  rw [heq]
  refine himm.smooth.mono fun u hu => ContDiffAt.sum fun k _ => ?_
  exact ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.basisFun (Fin (m + 1)) ℝ k)).contDiff.contDiffAt.comp u hu).smul contDiffAt_const

omit [NeZero m] in
private theorem sphChart_inner_sub_zero {v1 : E m} {W : Fin m → E m}
    (hortho : V3.OrthoFrame v1 W) (u : U m) :
    inner ℝ v1 (V3.sphChart v1 W u) - inner ℝ v1 (V3.sphChart v1 W 0) = radial u - 1 := by
  have h1 (x : U m) : inner ℝ v1 (V3.sphChart v1 W x) = radial x := by
    unfold V3.sphChart
    rw [inner_add_right, inner_smul_right, hortho.hunit, mul_one, inner_sum]
    have h0 : ∑ k : Fin m, inner ℝ v1 (x k • W k) = 0 :=
      Finset.sum_eq_zero fun k _ => by rw [inner_smul_right, hortho.horth k, mul_zero]
    rw [h0, add_zero]
  rw [h1 u, h1 0, radial_zero]

private theorem flowPatchFwd_deform_dual (pg : V3.PerturbedGrid (gridOf m))
    {r_tgt : ℝ}
    (fl : ∀ (i : Fin (m + 1)) (b : Bool), DualFlowData (m := m) (β_of_pos m) (β_of_lt m) i b r_tgt)
    (i : Fin (m + 1)) (b : Bool) (a : Fin 7) :
    Deform (pg.lapDir (markSite i b a) ⟨1, by have := (gridOf m).K_ge; omega⟩)
      (flowPatchFwd pg i b a (fun τ => adjust (coordOf i) ((fl i b).mult τ))) := by
  apply flowPatchFwd_deform pg i b a
  · have hopen : IsOpen (Ioo (-1 : ℝ) 1 ×ˢ ball (0 : U m) (fl i b).δ) :=
      isOpen_Ioo.prod Metric.isOpen_ball
    have hmem0 : ((0 : ℝ), (0 : U m)) ∈ Ioo (-1 : ℝ) 1 ×ˢ ball (0 : U m) (fl i b).δ :=
      ⟨⟨by norm_num, by norm_num⟩, Metric.mem_ball_self (fl i b).hδ_pos⟩
    refine Filter.eventually_of_mem (hopen.mem_nhds hmem0) fun p hp => ?_
    have heq : (fun q : ℝ × U m => adjust (coordOf i) ((fl i b).mult q.1) q.2) =ᶠ[𝓝 p]
        (fun q : ℝ × U m => (fl i b).flow q.1 q.2) :=
      Filter.eventually_of_mem (hopen.mem_nhds hp) fun q hq =>
        ((fl i b).hflow_adjust q.1 ⟨hq.1.1.le, hq.1.2.le⟩ q.2 hq.2).symm
    exact ((fl i b).hflow_cd p.1 ⟨hp.1.1.le, hp.1.2.le⟩ p.2 hp.2).congr_of_eventuallyEq heq
  · rw [← (fl i b).hflow_adjust 0 ⟨by norm_num, by norm_num⟩ 0 (Metric.mem_ball_self (fl i b).hδ_pos),
        (fl i b).hflow_zero_pt 0 ⟨by norm_num, by norm_num⟩]
  · refine Filter.eventually_of_mem (Metric.ball_mem_nhds 0 (fl i b).hδ_pos) fun u hu => ?_
    rw [← (fl i b).hflow_adjust 0 ⟨by norm_num, by norm_num⟩ u hu, (fl i b).hflow_0 u hu]

private theorem flowStage_nonmark' {r_tgt : ℝ}
    (fl : ∀ (i : Fin (m + 1)) (b : Bool), DualFlowData (m := m) (β_of_pos m) (β_of_lt m) i b r_tgt)
    (N : ℕ) (N_mid : Fin (m + 1) × Bool → ℕ) (v : Vert m (flowLapCount N N_mid))
    (hnm : ∀ i b a, mainRole v.1 ≠ .mark i b a) :
    flowStage fl N N_mid v =
      let j := v.1.val / (17 * (gridOf m).M)
      let rem := (v.1.val % (17 * (gridOf m).M)) / (gridOf m).M
      if hj : j < m + 1 then
        if 2 ≤ rem ∧ rem ≤ 5 then (fl ⟨j, hj⟩ false).flow 1
        else if 10 ≤ rem ∧ rem ≤ 13 then (fl ⟨j, hj⟩ true).flow 1
        else id
      else id := by
  unfold flowStage
  cases hr : mainRole v.1 with
  | mark i b a => exact absurd hr (hnm i b a)
  | plain => rfl
  | sw _ _ => rfl
  | pflip _ => rfl
  | qbend _ _ _ => rfl

/-- Helper: for any `v` with `fixedBlockOf v.1 = ib`, `flowStage fl N (fun _ => 1) v`
    equals `(fl ib.1 ib.2).flow t` on `ball 0 (fl ib.1 ib.2).δ` for some `t ∈ Icc 0 1`,
    with exact `t` and `t ± 1/N ∈ Icc 0 1` at active change vertices (`a ∈ {0, 4}`, `l = 1`). -/
private theorem flowStage_base_eq_flow {r_tgt : ℝ}
    (fl : ∀ (i : Fin (m + 1)) (b : Bool), DualFlowData (m := m) (β_of_pos m) (β_of_lt m) i b r_tgt)
    {N : ℕ} (hN : 1 ≤ N)
    (ib : Fin (m + 1) × Bool) (v : Vert m (flowLapCount N (fun _ => 1)))
    (hfb : fixedBlockOf v.1 = ib) :
    ∃ t : ℝ, t ∈ Icc (0 : ℝ) 1 ∧
      (∀ u ∈ ball (0 : U m) (fl ib.1 ib.2).δ, flowStage fl N (fun _ => 1) v u = (fl ib.1 ib.2).flow t u) ∧
      (mainRole v.1 = .mark ib.1 ib.2 ⟨0, by decide⟩ → v.2.val < N * (gridOf m).K → v.2.val % (gridOf m).K = 1 →
        t = ((v.2.val / (gridOf m).K : ℕ) : ℝ) / (N : ℝ) ∧ t + 1 / (N : ℝ) ∈ Icc (0 : ℝ) 1) ∧
      (mainRole v.1 = .mark ib.1 ib.2 ⟨4, by decide⟩ → v.2.val < N * (gridOf m).K → v.2.val % (gridOf m).K = 1 →
        t = 1 - ((v.2.val / (gridOf m).K : ℕ) : ℝ) / (N : ℝ) ∧ t + (-(1 / (N : ℝ))) ∈ Icc (0 : ℝ) 1) := by
  have hK := (gridOf m).K_ge
  have hKp : 0 < (gridOf m).K := by omega
  have hMp : 0 < (gridOf m).M := (gridOf m).M_pos
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  cases hr : mainRole v.1 with
  | mark i b a =>
    have hib : (i, b) = ib := by
      have hp := (mainRole_eq_mark_iff v.1 i b a).mp hr
      rw [← hfb, hp, fixedBlockOf_markSite]
    cases hib
    by_cases h0 : a.val = 0
    · by_cases htop : v.2.val = N * (gridOf m).K
      · refine ⟨1, ⟨by norm_num, le_rfl⟩, ?_, fun _ hlt _ => absurd htop hlt.ne, (fun h4 _ _ => by cases h4; simp_all)⟩
        intro u _; unfold flowStage; rw [hr]; dsimp only; rw [ite_eq_left h0, ite_eq_left htop]
      · have hlt : v.2.val < N * (gridOf m).K := by
          have hvlt := v.2.isLt
          have hsc : slotCount (flowLapCount N (fun _ => 1)) v.1 = N * (gridOf m).K + 1 := by
            unfold slotCount; rw [hr]; simp [flowLapCount, h0]
          omega
        have hk_lt : v.2.val / (gridOf m).K < N := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
        have hk1 : ((v.2.val / (gridOf m).K : ℕ) : ℝ) + 1 ≤ (N : ℝ) := by
          exact_mod_cast (by omega : v.2.val / (gridOf m).K + 1 ≤ N)
        by_cases hl1 : v.2.val % (gridOf m).K ≤ 1
        · let t : ℝ := ((v.2.val / (gridOf m).K : ℕ) : ℝ) / (N : ℝ)
          have ht_nn : 0 ≤ t := div_nonneg (Nat.cast_nonneg _) hN_pos.le
          have ht_le : t ≤ 1 := (div_le_one hN_pos).mpr (by exact_mod_cast hk_lt.le)
          refine ⟨t, ⟨ht_nn, ht_le⟩, ?_, ?_, (fun h4 _ _ => by cases h4; simp_all)⟩
          · intro u _; unfold flowStage; rw [hr]; dsimp only
            rw [ite_eq_left h0, ite_eq_right htop, ite_eq_left hl1]
          · intro _ _ _
            refine ⟨rfl, by positivity, ?_⟩
            dsimp only [t]; rw [← add_div, div_le_one hN_pos]; exact hk1
        · let t : ℝ := ((v.2.val / (gridOf m).K + 1 : ℕ) : ℝ) / (N : ℝ)
          have ht_nn : 0 ≤ t := div_nonneg (Nat.cast_nonneg _) hN_pos.le
          have ht_le : t ≤ 1 := (div_le_one hN_pos).mpr (by exact_mod_cast (by omega : v.2.val / (gridOf m).K + 1 ≤ N))
          refine ⟨t, ⟨ht_nn, ht_le⟩, ?_, fun _ _ hmod1 => absurd (by omega : v.2.val % (gridOf m).K ≤ 1) hl1,
              (fun h4 _ _ => by cases h4; simp_all)⟩
          intro u _; unfold flowStage; rw [hr]; dsimp only
          rw [ite_eq_left h0, ite_eq_right htop, ite_eq_right hl1]
    · by_cases h13 : a.val = 1 ∨ a.val = 2 ∨ a.val = 3
      · refine ⟨1, ⟨by norm_num, le_rfl⟩, ?_,
            (fun h0' _ _ => by cases h0'; simp_all),
            (fun h4' _ _ => by cases h4'; simp_all)⟩
        intro u _; unfold flowStage; rw [hr]; dsimp only
        rw [ite_eq_right h0, ite_eq_left h13]
      · by_cases h4 : a.val = 4
        · by_cases htop : v.2.val = N * (gridOf m).K
          · refine ⟨0, ⟨le_rfl, by norm_num⟩, ?_,
                (fun h0' _ _ => by cases h0'; simp_all),
                fun _ hlt _ => absurd htop hlt.ne⟩
            intro u hu; unfold flowStage; rw [hr]; dsimp only
            rw [ite_eq_right h0, ite_eq_right h13, ite_eq_left h4, ite_eq_left htop, id_eq, (fl i b).hflow_0 u hu]
          · have hlt : v.2.val < N * (gridOf m).K := by
              have hvlt := v.2.isLt
              have hsc : slotCount (flowLapCount N (fun _ => 1)) v.1 = N * (gridOf m).K + 1 := by
                unfold slotCount; rw [hr]; simp [flowLapCount, h4]
              omega
            have hk_lt : v.2.val / (gridOf m).K < N := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
            have hk1 : ((v.2.val / (gridOf m).K : ℕ) : ℝ) + 1 ≤ (N : ℝ) := by
              exact_mod_cast (by omega : v.2.val / (gridOf m).K + 1 ≤ N)
            have hdiv_le1 : (((v.2.val / (gridOf m).K : ℕ) : ℝ) + 1) / (N : ℝ) ≤ 1 := (div_le_one hN_pos).mpr hk1
            have hdiv_nn : 0 ≤ ((v.2.val / (gridOf m).K : ℕ) : ℝ) / (N : ℝ) := div_nonneg (Nat.cast_nonneg _) hN_pos.le
            by_cases hl1 : v.2.val % (gridOf m).K ≤ 1
            · let t : ℝ := 1 - ((v.2.val / (gridOf m).K : ℕ) : ℝ) / (N : ℝ)
              have hq_le1 : ((v.2.val / (gridOf m).K : ℕ) : ℝ) / (N : ℝ) ≤ 1 := (div_le_one hN_pos).mpr (by exact_mod_cast hk_lt.le)
              refine ⟨t, ⟨by linarith, by linarith⟩, ?_,
                  (fun h0' _ _ => by cases h0'; simp_all), ?_⟩
              · intro u _; unfold flowStage; rw [hr]; dsimp only
                rw [ite_eq_right h0, ite_eq_right h13, ite_eq_left h4, ite_eq_right htop, ite_eq_left hl1]
              · intro _ _ _
                refine ⟨rfl, ?_, ?_⟩
                · dsimp only [t]
                  have h2 : ((v.2.val / (gridOf m).K : ℕ) : ℝ) / (N : ℝ) + 1 / (N : ℝ) = (((v.2.val / (gridOf m).K : ℕ) : ℝ) + 1) / (N : ℝ) := by ring
                  linarith
                · dsimp only [t]; linarith [show 0 < 1 / (N : ℝ) by positivity]
            · let t : ℝ := 1 - ((v.2.val / (gridOf m).K + 1 : ℕ) : ℝ) / (N : ℝ)
              have hdiv_nn' : 0 ≤ ((v.2.val / (gridOf m).K + 1 : ℕ) : ℝ) / (N : ℝ) := div_nonneg (Nat.cast_nonneg _) hN_pos.le
              have hdiv_le1' : ((v.2.val / (gridOf m).K + 1 : ℕ) : ℝ) / (N : ℝ) ≤ 1 := by
                push_cast; exact hdiv_le1
              refine ⟨t, ⟨by linarith, by linarith⟩, ?_,
                  (fun h0' _ _ => by cases h0'; simp_all),
                  fun _ _ hmod1 => absurd (by omega : v.2.val % (gridOf m).K ≤ 1) hl1⟩
              intro u _; unfold flowStage; rw [hr]; dsimp only
              rw [ite_eq_right h0, ite_eq_right h13, ite_eq_left h4, ite_eq_right htop, ite_eq_right hl1]
        · refine ⟨0, ⟨le_rfl, by norm_num⟩, ?_,
              (fun h0' _ _ => by cases h0'; simp_all),
              (fun h4' _ _ => by cases h4'; simp_all)⟩
          intro u hu; unfold flowStage; rw [hr]; dsimp only
          rw [ite_eq_right h0, ite_eq_right h13, ite_eq_right h4, id_eq, (fl i b).hflow_0 u hu]
  | _ =>
    have hnm : ∀ i b a, mainRole v.1 ≠ .mark i b a := fun _ _ _ h => by rw [hr] at h; cases h
    let j := v.1.val / (17 * (gridOf m).M)
    let rem := (v.1.val % (17 * (gridOf m).M)) / (gridOf m).M
    have hdiv17 := Nat.div_add_mod v.1.val (17 * (gridOf m).M)
    have hdm := Nat.div_add_mod (v.1.val % (17 * (gridOf m).M)) (gridOf m).M
    have hmod_lt : (v.1.val % (17 * (gridOf m).M)) % (gridOf m).M < (gridOf m).M := Nat.mod_lt _ hMp
    have hveq : v.1.val = (17 * j + rem) * (gridOf m).M + (v.1.val % (17 * (gridOf m).M)) % (gridOf m).M := by
      have : (17 * j + rem) * (gridOf m).M = 17 * (gridOf m).M * j + (gridOf m).M * rem := by ring
      dsimp only [j, rem] at hdiv17 hdm ⊢; linarith
    have hfb_of_rem (hj : j < m + 1) (hlo : 1 ≤ rem) (hhi : rem ≤ 16) :
        fixedBlockOf v.1 = (⟨j, hj⟩, decide (9 ≤ rem)) := by
      unfold fixedBlockOf; dsimp only
      have hgeM : (gridOf m).M ≤ v.1.val := by
        have : 1 ≤ 17 * j + rem := by omega
        have := Nat.mul_le_mul_right (gridOf m).M this; omega
      rw [ite_eq_right (by omega : ¬ v.1.val < (gridOf m).M)]
      have hsub : v.1.val - (gridOf m).M =
          ((rem - 1) * (gridOf m).M + (v.1.val % (17 * (gridOf m).M)) % (gridOf m).M) + j * (17 * (gridOf m).M) := by
        have : (17 * j + rem) * (gridOf m).M = (rem - 1) * (gridOf m).M + j * (17 * (gridOf m).M) + (gridOf m).M := by
          have : 17 * j + rem = (rem - 1) + 17 * j + 1 := by omega
          conv_lhs => rw [this]
          ring
        omega
      have hlt17 : (rem - 1) * (gridOf m).M + (v.1.val % (17 * (gridOf m).M)) % (gridOf m).M < 17 * (gridOf m).M := by
        have : (rem - 1) + 1 ≤ 16 := by omega
        have := Nat.mul_le_mul_right (gridOf m).M this
        rw [add_mul, one_mul] at this; omega
      have hq : (v.1.val - (gridOf m).M) / (17 * (gridOf m).M) = j := by
        rw [hsub, Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hlt17, zero_add]
      have hrm : ((v.1.val - (gridOf m).M) % (17 * (gridOf m).M)) / (gridOf m).M = rem - 1 := by
        rw [hsub, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt17,
            add_comm, Nat.add_mul_div_right _ _ hMp, Nat.div_eq_of_lt hmod_lt, zero_add]
      rw [hq, dite_eq_left hj, hrm]
      ext
      · rfl
      · simp only [decide_eq_decide]; omega
    by_cases hj : j < m + 1
    · by_cases h25 : 2 ≤ rem ∧ rem ≤ 5
      · have hib_eq : (⟨j, hj⟩, false) = ib := by
          rw [← hfb, hfb_of_rem hj (by omega) (by omega)]; simp [show ¬ 9 ≤ rem by omega]
        cases hib_eq
        refine ⟨1, ⟨by norm_num, le_rfl⟩, ?_, (fun h _ _ => by cases h), (fun h _ _ => by cases h)⟩
        intro u _; rw [flowStage_nonmark' fl N (fun _ => 1) v hnm]; dsimp only
        change (if hj' : j < m + 1 then _ else id) u = _
        rw [dite_eq_left hj, ite_eq_left h25]
      · by_cases h1013 : 10 ≤ rem ∧ rem ≤ 13
        · have hib_eq : (⟨j, hj⟩, true) = ib := by
            rw [← hfb, hfb_of_rem hj (by omega) (by omega)]; simp [show 9 ≤ rem by omega]
          cases hib_eq
          refine ⟨1, ⟨by norm_num, le_rfl⟩, ?_, (fun h _ _ => by cases h), (fun h _ _ => by cases h)⟩
          intro u _; rw [flowStage_nonmark' fl N (fun _ => 1) v hnm]; dsimp only
          change (if hj' : j < m + 1 then _ else id) u = _
          rw [dite_eq_left hj, ite_eq_right h25, ite_eq_left h1013]
        · refine ⟨0, ⟨le_rfl, by norm_num⟩, ?_, (fun h _ _ => by cases h), (fun h _ _ => by cases h)⟩
          intro u hu; rw [flowStage_nonmark' fl N (fun _ => 1) v hnm]; dsimp only
          change (if hj' : j < m + 1 then _ else id) u = _
          rw [dite_eq_left hj, ite_eq_right h25, ite_eq_right h1013, id_eq, (fl ib.1 ib.2).hflow_0 u hu]
    · refine ⟨0, ⟨le_rfl, by norm_num⟩, ?_, (fun h _ _ => by cases h), (fun h _ _ => by cases h)⟩
      intro u hu; rw [flowStage_nonmark' fl N (fun _ => 1) v hnm]; dsimp only
      change (if hj' : j < m + 1 then _ else id) u = _
      rw [dite_eq_right hj, id_eq, (fl ib.1 ib.2).hflow_0 u hu]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1600000 in
/-- Full Copy-1 (`V4.Dual`) quantitative `O_k(1 / N)` cap & `SubdivInput` package! -/
theorem copy1_package (m : ℕ) [NeZero m]
    (pg : V3.PerturbedGrid (gridOf m)) {r : ℝ} (hr : 0 < r)
    (hsep : Separated r (specAxis pg))
    (hmain_out : ∀ p : Fin (gridOf m).P, Outside r (specAxis pg) (pg.mainDir p))
    (hlap_out : ∀ (s : Fin (gridOf m).B) (l : Fin (gridOf m).K),
      (∀ idx : SpecIdx m, specSiteLap idx ≠ (s, l)) → Outside r (specAxis pg) (pg.lapDir s l))
    (bc : BendChoice pg r)
    (U_round : Set (E m)) (hU_open : IsOpen U_round)
    (hU_main : ∀ p : Fin (gridOf m).P, pg.mainDir p ∈ U_round)
    (hU_lap : ∀ (s : Fin (gridOf m).B) (l : Fin (gridOf m).K),
      (∀ idx : SpecIdx m, specSiteLap idx ≠ (s, l)) → pg.lapDir s l ∈ U_round)
    (hU_pflip : ∀ (s : Fin (gridOf m).B) (j : Fin 2),
      V3.pFlipDir (pg.mainDirAng ((gridOf m).gapLeft s) + π / 2) bc.θ j ∈ U_round)
    (hU_qbend : ∀ (i : Fin m) (_hi : 0 < i.val) (isOut : Bool) (j : Fin 7),
      let s := qbendGap i isOut
      V3.qDir (pg.mainDirAng ((gridOf m).gapLeft s) + π / 2) bc.θ (V3.qbendSign isOut) (V3.perpAxis i) j ∈ U_round) :
    ∃ (N_min C_d : ℕ) (C_jet : ℕ → ℝ) (G : ℕ → SpecIdx m → E m → ℝ),
      1 ≤ N_min ∧ 1 ≤ C_d ∧ (∀ k, 0 ≤ C_jet k) ∧
      (∀ N ≥ N_min, ∀ idx, Strong (G N idx) ∧ (∀ y, r ≤ ‖y‖ → G N idx y = bowl 1 y) ∧
        (∀ k, ∀ x ∈ Metric.sphere (0 : E m) 1,
          dist (iteratedFDeriv ℝ k (singleCap (specAxis pg idx) (G N idx)) x)
            (iteratedFDeriv ℝ k (fun y : E m => ‖y‖) x) ≤ C_jet k / (N : ℝ))) ∧
      (∀ N ≥ N_min, ∀ F : Gauge (m + 1),
        SmoothNorm F →
        (∀ x ∈ U_round, (F : E m → ℝ) =ᶠ[𝓝 x] fun y => ‖y‖) →
        (∀ idx x, Cone r (specAxis pg idx) x → 0 < height (specAxis pg idx) x →
          (F : E m → ℝ) =ᶠ[𝓝 x] lift (specAxis pg idx) (G N idx)) →
        ∃ S : SubdivInput m F,
          Fintype.card S.I % 2 = (m + 1) % 2 ∧
          Fintype.card S.I ≤ C_d * N ^ 2) := by
  classical
  have hK := (gridOf m).K_ge
  have hKp : 0 < (gridOf m).K := by omega
  have hβ0 : 0 < β_of m := β_of_pos m
  have hβ1 : β_of m < π / 2 := β_of_lt m
  -- Step 1: Cleared-gap MarkMargin + DualFlowData + uniform balls
  obtain ⟨mm, hclear_mm, hU_dirIn, hU_dirOut⟩ :=
    exists_mark_margin_clear1 bc hmain_out U_round hU_open hU_main
  let r_tgt : ℝ := 1 / (2 * ((m : ℝ) + 1))
  have hr_tgt_pos : 0 < r_tgt := by dsimp only [r_tgt]; positivity
  have hr_tgt_le : r_tgt ≤ 1 / (2 * ((m : ℝ) + 1)) := le_rfl
  let fl (i : Fin (m + 1)) (b : Bool) : DualFlowData (m := m) hβ0 hβ1 i b r_tgt :=
    Classical.choice (exists_dualFlowData hβ0 hβ1 i b hr_tgt_pos)
  choose δ₀_ib δ₁_ib hδ₀_pos hδ₀_le hδ₁_le hmap0_ib hmap1_ib using
    fun ib : Fin (m + 1) × Bool => (fl ib.1 ib.2).exists_uniform_ball
  -- Common `δ₀ > 0` across all `2(m + 1)` blocks, clamped `≤ r_tgt`
  have hδ₀_inf : ∀ S : Finset (Fin (m + 1) × Bool), ∃ δ > 0, ∀ ib ∈ S, δ ≤ δ₀_ib ib := by
    intro S; induction S using Finset.induction_on with
    | empty => exact ⟨1, one_pos, fun _ h => (Finset.notMem_empty _ h).elim⟩
    | insert a s _ ih =>
      obtain ⟨δ', hδ', hs⟩ := ih
      refine ⟨min δ' (δ₀_ib a), lt_min hδ' (hδ₀_pos a), fun x hx => ?_⟩
      rcases Finset.mem_insert.mp hx with rfl | hxs
      · exact min_le_right _ _
      · exact (min_le_left _ _).trans (hs x hxs)
  obtain ⟨δ₀_raw, hδ₀_raw_pos, hδ₀_raw_le⟩ := hδ₀_inf Finset.univ
  let δ₀ : ℝ := min δ₀_raw r_tgt
  have hδ₀_gpos : 0 < δ₀ := lt_min hδ₀_raw_pos hr_tgt_pos
  have hδ₀_le_rtgt : δ₀ ≤ 1 / (2 * ((m : ℝ) + 1)) := (min_le_right _ _).trans hr_tgt_le
  have hδ₀_gle (ib : Fin (m + 1) × Bool) : δ₀ ≤ δ₀_ib ib :=
    (min_le_left _ _).trans (hδ₀_raw_le ib (Finset.mem_univ _))
  -- Step 2: Uniform `O_k(1 / N)` active change caps for `a = 0` (`sgn = 1`) and `a = 4` (`sgn = -1`)
  have hmr_ex (ib : Fin (m + 1) × Bool) (a : Fin 7) :=
    exists_mark_realization pg (markSite ib.1 ib.2 a) mm.hδ_pos
  choose ε_w hεw_pos hεw_mr using hmr_ex
  have hcap0_ex (ib : Fin (m + 1) × Bool) :=
    uniform_cap_rate_of_deform
      (flowPatchFwd_deform_dual pg fl ib.1 ib.2 ⟨0, by decide⟩)
      hr (lt_min (hεw_pos ib ⟨0, by decide⟩) (by norm_num : (0 : ℝ) < 1 / 2)) 1 (by norm_num)
  have hcap4_ex (ib : Fin (m + 1) × Bool) :=
    uniform_cap_rate_of_deform
      (flowPatchFwd_deform_dual pg fl ib.1 ib.2 ⟨4, by decide⟩)
      hr (lt_min (hεw_pos ib ⟨4, by decide⟩) (by norm_num : (0 : ℝ) < 1 / 2)) (-1) (by norm_num)
  choose G_ch0 N0_ch0 C_ch0 hN0_ch0 hC0_nn hG0_out hG0_spec using hcap0_ex
  choose G_ch4 N0_ch4 C_ch4 hN0_ch4 hC4_nn hG4_out hG4_spec using hcap4_ex
  let N_cap : ℕ := max 1 (Finset.univ.sup fun ib : Fin (m + 1) × Bool => max (N0_ch0 ib) (N0_ch4 ib))
  have hN_cap_ge1 : 1 ≤ N_cap := le_max_left _ _
  have hN_cap_ge0 (ib : Fin (m + 1) × Bool) : N0_ch0 ib ≤ N_cap :=
    (le_max_left _ _).trans ((Finset.le_sup (f := fun x => max (N0_ch0 x) (N0_ch4 x)) (Finset.mem_univ ib)).trans (le_max_right _ _))
  have hN_cap_ge4 (ib : Fin (m + 1) × Bool) : N0_ch4 ib ≤ N_cap :=
    (le_max_right _ _).trans ((Finset.le_sup (f := fun x => max (N0_ch0 x) (N0_ch4 x)) (Finset.mem_univ ib)).trans (le_max_right _ _))
  -- Active change patches and perturbed mark directions for any `N : ℕ`
  let chP0 (N : ℕ) (i : Fin (m + 1)) (b : Bool) : U m → E m :=
    flowPatchFwd pg i b ⟨0, by decide⟩ (fun τ => adjust (coordOf i) ((fl i b).mult τ)) (1 / (N : ℝ))
  let chP4 (N : ℕ) (i : Fin (m + 1)) (b : Bool) : U m → E m :=
    flowPatchFwd pg i b ⟨4, by decide⟩ (fun τ => adjust (coordOf i) ((fl i b).mult τ)) (-(1 / (N : ℝ)))
  let w_ch0_N (N : ℕ) (i : Fin (m + 1)) (b : Bool) : Fin (gridOf m).K → E m := fun l =>
    if l.val = 1 then normal (pg.lapDir (markSite i b ⟨0, by decide⟩) ⟨1, by omega⟩) (chP0 N i b) 0
    else pg.lapDir (markSite i b ⟨0, by decide⟩) l
  let w_ch4_N (N : ℕ) (i : Fin (m + 1)) (b : Bool) : Fin (gridOf m).K → E m := fun l =>
    if l.val = 1 then normal (pg.lapDir (markSite i b ⟨4, by decide⟩) ⟨1, by omega⟩) (chP4 N i b) 0
    else pg.lapDir (markSite i b ⟨4, by decide⟩) l
  let w_all_N (N : ℕ) : (Fin (m + 1) × Bool × Fin 7) → Fin (gridOf m).K → E m := fun t =>
    if t.2.2.val = 0 then w_ch0_N N t.1 t.2.1
    else if t.2.2.val = 4 then w_ch4_N N t.1 t.2.1
    else pg.lapDir (markSite t.1 t.2.1 t.2.2)
  have hmr_ch0_ex (N : ℕ) (hN : N_cap ≤ N) (i : Fin (m + 1)) (b : Bool) :
      Nonempty (MarkRealization pg (markSite i b ⟨0, by decide⟩) N (w_ch0_N N i b) mm.δ) := by
    have hsp := hG0_spec (i, b) N ((hN_cap_ge0 (i, b)).trans hN)
    have hN1 : 1 ≤ N := hN_cap_ge1.trans hN
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    have hτ_mem : (1 / (N : ℝ)) ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [show 0 < 1 / (N : ℝ) by positivity], (div_le_one hNpos).mpr (by exact_mod_cast hN1)⟩
    apply hεw_mr (i, b) ⟨0, by decide⟩ (w_ch0_N N i b)
    · intro l; dsimp only [w_ch0_N]
      split_ifs with hl
      · have hmult : ContDiffAt ℝ ∞ ((fl i b).mult (1 / (N : ℝ))) 0 :=
          ((fl i b).hmult_cd (1 / (N : ℝ)) hτ_mem 0 (Metric.mem_ball_self (fl i b).hδ_pos)).comp 0
            (contDiffAt_const.prodMk contDiffAt_id)
        exact flowPatchFwd_normal_planar pg i b ⟨0, by decide⟩ hmult hsp.2.1
      · exact V3.IsPlanar.of_left2 (pg.lapDirAng _ l)
    · dsimp only [w_ch0_N]; simp
    · dsimp only [w_ch0_N]; rw [ite_eq_right (by omega)]
    · intro l; dsimp only [w_ch0_N]
      split_ifs with hl
      · have hl_eq : l = ⟨1, by omega⟩ := Fin.ext hl
        rw [hl_eq]; exact lt_of_lt_of_le hsp.1 (min_le_left _ _)
      · rw [sub_self, norm_zero]; exact hεw_pos _ _
    · exact hN1
  have hmr_ch4_ex (N : ℕ) (hN : N_cap ≤ N) (i : Fin (m + 1)) (b : Bool) :
      Nonempty (MarkRealization pg (markSite i b ⟨4, by decide⟩) N (w_ch4_N N i b) mm.δ) := by
    have hsp := hG4_spec (i, b) N ((hN_cap_ge4 (i, b)).trans hN)
    have hN1 : 1 ≤ N := hN_cap_ge1.trans hN
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    have h1N_le1 : 1 / (N : ℝ) ≤ 1 := (div_le_one hNpos).mpr (by exact_mod_cast hN1)
    have hτ_mem : (-(1 / (N : ℝ))) ∈ Icc (-1 : ℝ) 1 := ⟨by linarith, by linarith [show 0 < 1 / (N : ℝ) by positivity]⟩
    apply hεw_mr (i, b) ⟨4, by decide⟩ (w_ch4_N N i b)
    · intro l; dsimp only [w_ch4_N]
      split_ifs with hl
      · have hmult : ContDiffAt ℝ ∞ ((fl i b).mult (-(1 / (N : ℝ)))) 0 :=
          ((fl i b).hmult_cd (-(1 / (N : ℝ))) hτ_mem 0 (Metric.mem_ball_self (fl i b).hδ_pos)).comp 0
            (contDiffAt_const.prodMk contDiffAt_id)
        have himm' : Immersed (chP4 N i b) (normal (pg.lapDir (markSite i b ⟨4, by decide⟩) ⟨1, by omega⟩) (chP4 N i b)) := by
          have := hsp.2.1; rwa [show (-1 : ℝ) / (N : ℝ) = -(1 / (N : ℝ)) by ring] at this
        exact flowPatchFwd_normal_planar pg i b ⟨4, by decide⟩ hmult himm'
      · exact V3.IsPlanar.of_left2 (pg.lapDirAng _ l)
    · dsimp only [w_ch4_N]; simp
    · dsimp only [w_ch4_N]; rw [ite_eq_right (by omega)]
    · intro l; dsimp only [w_ch4_N]
      split_ifs with hl
      · have hl_eq : l = ⟨1, by omega⟩ := Fin.ext hl
        rw [hl_eq]
        have h1 := lt_of_lt_of_le hsp.1 (min_le_left _ _)
        rwa [show (-1 : ℝ) / (N : ℝ) = -(1 / (N : ℝ)) by ring] at h1
      · rw [sub_self, norm_zero]; exact hεw_pos _ _
    · exact hN1
  let mr_ch0_N (N : ℕ) (hN : N_cap ≤ N) (i : Fin (m + 1)) (b : Bool) :=
    Classical.choice (hmr_ch0_ex N hN i b)
  let mr_ch4_N (N : ℕ) (hN : N_cap ≤ N) (i : Fin (m + 1)) (b : Bool) :=
    Classical.choice (hmr_ch4_ex N hN i b)
  -- Idle marks (`a ∉ {0, 3, 4}`) and dummy middle mark (`a = 3`, `1` lap)
  have hmr_idle_ex (i : Fin (m + 1)) (b : Bool) (a : Fin 7) :=
    exists_mark_realization_mid pg (markSite i b a) mm.hδ_pos (N_lap := 1) le_rfl
  let mr_idle (i : Fin (m + 1)) (b : Bool) (a : Fin 7) (_ : a.val ≠ 0) (_ : a.val ≠ 3) (_ : a.val ≠ 4) :=
    (hmr_idle_ex i b a).choose
  let mr_mid_dummy (i : Fin (m + 1)) (b : Bool) := (hmr_idle_ex i b ⟨3, by decide⟩).choose
  -- Step 3: Repair coefficients `(a0, b0)`, `L_star > 1`, `c_rep_unit > 0`, and `holomorphic_repair_cap_rate`
  have hrep_ex (ib : Fin (m + 1) × Bool) := pg.exists_lap_repair_coeffs (m := m) (markSite ib.1 ib.2 ⟨3, by decide⟩)
  let a0 (ib : Fin (m + 1) × Bool) : ℝ := (hrep_ex ib).choose
  let b0 (ib : Fin (m + 1) × Bool) : ℝ := (hrep_ex ib).choose_spec.choose
  have ha0_pos (ib : Fin (m + 1) × Bool) : 0 < a0 ib := (hrep_ex ib).choose_spec.choose_spec.1
  have hb0_pos (ib : Fin (m + 1) × Bool) : 0 < b0 ib := (hrep_ex ib).choose_spec.choose_spec.2.1
  have hrep_bal (ib : Fin (m + 1) × Bool) :
      let s := markSite ib.1 ib.2 ⟨3, by decide⟩
      a0 ib • (pg.lapDir (m := m) s ⟨1, by omega⟩ - pg.lapDir s ⟨0, by omega⟩) +
      b0 ib • (pg.lapDir (m := m) s ⟨3, by omega⟩ - pg.lapDir s ⟨2, by omega⟩) =
      pg.lapDir (m := m) s ⟨2, by omega⟩ - pg.lapDir s ⟨1, by omega⟩ :=
    (hrep_ex ib).choose_spec.choose_spec.2.2
  let L_star (ib : Fin (m + 1) × Bool) : ℝ :=
    ∑ l : Fin (gridOf m).K, (pg.toLapGeom (m := m) (markSite ib.1 ib.2 ⟨3, by decide⟩)).L l
  have hL_star_gt1 (ib : Fin (m + 1) × Bool) : 1 < L_star ib := by
    let s := markSite ib.1 ib.2 ⟨3, by decide⟩
    have hper := pg.lap_perim_gt_one (m := m) s
    have heq : L_star ib = ∑ l : Fin (gridOf m).K, ‖pg.lapPt (m := m) s ((gridOf m).lapNext l) - pg.lapPt s l‖ := by
      apply Finset.sum_congr rfl; intro l _
      have hc := pg.lapChord_eq (m := m) s l
      have hnorm : ‖pg.lapDir (m := m) s l‖ = 1 := norm_eq_one_of_inner_self (V3.left2_norm_sq _)
      rw [hc.1, norm_smul, Real.norm_eq_abs, abs_of_pos hc.2, hnorm, mul_one]; rfl
    rwa [heq]
  let c_rep_unit (ib : Fin (m + 1) × Bool) : ℝ :=
    let s := markSite ib.1 ib.2 ⟨3, by decide⟩
    let lg := pg.toLapGeom (m := m) s
    (lg.L ⟨1, by have := lg.hK4; omega⟩ / 2) * (a0 ib * (1 - inner ℝ (pg.lapDir (m := m) s ⟨1, by omega⟩)
      (pg.lapDir s ⟨0, by omega⟩))) +
    (lg.L ⟨2, by have := lg.hK4; omega⟩ / 2) * (b0 ib * (1 - inner ℝ (pg.lapDir (m := m) s ⟨2, by omega⟩)
      (pg.lapDir s ⟨3, by omega⟩)))
  have hc_rep_pos (ib : Fin (m + 1) × Bool) : 0 < c_rep_unit ib := by
    let s := markSite ib.1 ib.2 ⟨3, by decide⟩
    let lg := pg.toLapGeom (m := m) s
    have hL1 : 0 < lg.L ⟨1, by have := lg.hK4; omega⟩ := lg.hL_pos _
    have hL2 : 0 < lg.L ⟨2, by have := lg.hK4; omega⟩ := lg.hL_pos _
    have hne01 : pg.lapDir (m := m) s ⟨1, by omega⟩ ≠ pg.lapDir s ⟨0, by omega⟩ :=
      ((pg.nonparallel_all (m := m)).2.2 s ⟨1, by omega⟩ s ⟨0, by omega⟩ (by simp)).1
    have hne23 : pg.lapDir (m := m) s ⟨2, by omega⟩ ≠ pg.lapDir s ⟨3, by omega⟩ :=
      ((pg.nonparallel_all (m := m)).2.2 s ⟨2, by omega⟩ s ⟨3, by omega⟩ (by simp)).1
    have h1sub (u v : E m) (hu : inner ℝ u u = 1) (hv : inner ℝ v v = 1) (hne : u ≠ v) :
        0 < 1 - inner ℝ u v := by
      have hpos : 0 < ‖u - v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne))
      rw [norm_sub_sq_real, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, hu, hv] at hpos
      linarith
    have hi1 := h1sub _ _ (V3.left2_norm_sq _) (V3.left2_norm_sq _) hne01
    have hi2 := h1sub _ _ (V3.left2_norm_sq _) (V3.left2_norm_sq _) hne23
    have ha := ha0_pos ib; have hb := hb0_pos ib
    change 0 < (lg.L ⟨1, by have := lg.hK4; omega⟩ / 2) *
        (a0 ib * (1 - inner ℝ (pg.lapDir (m := m) s ⟨1, by omega⟩) (pg.lapDir s ⟨0, by omega⟩))) +
      (lg.L ⟨2, by have := lg.hK4; omega⟩ / 2) *
        (b0 ib * (1 - inner ℝ (pg.lapDir (m := m) s ⟨2, by omega⟩) (pg.lapDir s ⟨3, by omega⟩)))
    exact add_pos (mul_pos (half_pos hL1) (mul_pos ha hi1)) (mul_pos (half_pos hL2) (mul_pos hb hi2))
  -- Step 4: `M_0 N = N^2`, `N_mid N`, `mr_mid N`, `L_mid_total_N`, `C_rep_N`, bounds
  let M_0 (N : ℕ) : ℝ := (N : ℝ) ^ 2
  let N_mid (N : ℕ) (ib : Fin (m + 1) × Bool) : ℕ := max 1 (Nat.ceil (M_0 N / L_star ib))
  have hN_mid_pos (N : ℕ) (ib : Fin (m + 1) × Bool) : 1 ≤ N_mid N ib := le_max_left _ _
  have hmr_mid_ex (N : ℕ) (i : Fin (m + 1)) (b : Bool) :=
    exists_mark_realization_mid pg (markSite i b ⟨3, by decide⟩) mm.hδ_pos (hN_mid_pos N (i, b))
  let mr_mid_N (N : ℕ) (i : Fin (m + 1)) (b : Bool) := (hmr_mid_ex N i b).choose
  have hmr_mid_len (N : ℕ) (i : Fin (m + 1)) (b : Bool) :
      |(mr_mid_N N i b).totalLapLen - (N_mid N (i, b) : ℝ) * L_star (i, b)| < 2 :=
    (hmr_mid_ex N i b).choose_spec
  let L_mid_total_N (N : ℕ) (ib : Fin (m + 1) × Bool) : ℝ :=
    (mr_mid_N N ib.1 ib.2).lenIn + (mr_mid_N N ib.1 ib.2).lenOut + (mr_mid_N N ib.1 ib.2).totalLapLen
  let C_rep_N (N : ℕ) (ib : Fin (m + 1) × Bool) : ℝ :=
    let s := markSite ib.1 ib.2 ⟨3, by decide⟩
    a0 ib * (1 - inner ℝ (pg.lapDir (m := m) s ⟨1, by omega⟩) (pg.lapDir s ⟨0, by omega⟩)) *
      (∑ r_idx ∈ Finset.range (N_mid N ib), (mr_mid_N N ib.1 ib.2).lapEdgeLen (r_idx * (gridOf m).K + 1)) +
    b0 ib * (1 - inner ℝ (pg.lapDir (m := m) s ⟨2, by omega⟩) (pg.lapDir s ⟨3, by omega⟩)) *
      (∑ r_idx ∈ Finset.range (N_mid N ib), (mr_mid_N N ib.1 ib.2).lapEdgeLen (r_idx * (gridOf m).K + 2))
  have hL_mid_bound (N : ℕ) (hN : 1 ≤ N) (ib : Fin (m + 1) × Bool) :
      |L_mid_total_N N ib - M_0 N| < L_star ib + 8 := by
    have hM0_pos : 0 < M_0 N := by
      dsimp only [M_0]
      have hNp : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
      positivity
    have hL := hL_star_gt1 ib
    have hceil_ge : M_0 N / L_star ib ≤ (Nat.ceil (M_0 N / L_star ib) : ℝ) := Nat.le_ceil _
    have hceil_lt : (Nat.ceil (M_0 N / L_star ib) : ℝ) < M_0 N / L_star ib + 1 := Nat.ceil_lt_add_one (by positivity)
    have hN_eq : N_mid N ib = Nat.ceil (M_0 N / L_star ib) := by
      apply max_eq_right
      exact Nat.one_le_iff_ne_zero.mpr fun hz => by
        have hle : M_0 N / L_star ib ≤ 0 := by simpa [hz] using hceil_ge
        have : 0 < M_0 N / L_star ib := div_pos hM0_pos (by linarith)
        linarith
    have hNL_diff : |(N_mid N ib : ℝ) * L_star ib - M_0 N| < L_star ib := by
      rw [hN_eq, abs_lt]
      have h1 : M_0 N ≤ (Nat.ceil (M_0 N / L_star ib) : ℝ) * L_star ib := (div_le_iff₀ (by linarith)).mp hceil_ge
      have h2 : (Nat.ceil (M_0 N / L_star ib) : ℝ) * L_star ib < M_0 N + L_star ib := by
        have := mul_lt_mul_of_pos_right hceil_lt (by linarith : 0 < L_star ib)
        rw [add_mul, one_mul, div_mul_cancel₀ _ (by linarith)] at this; exact this
      constructor <;> linarith
    have hnorm_main (q : Fin (gridOf m).P) : ‖pg.mainPt (m := m) q‖ = 1 := norm_eq_one_of_inner_self (V3.dir2_norm_sq _)
    have hlenIn_lt : (mr_mid_N N ib.1 ib.2).lenIn < 3 := by
      unfold MarkRealization.lenIn
      have h1 : ‖(mr_mid_N N ib.1 ib.2).Cin - pg.mainPt ((gridOf m).siteIdx (markSite ib.1 ib.2 ⟨3, by decide⟩))‖ < mm.δ :=
        (mr_mid_N N ib.1 ib.2).hCin_close
      have htri := norm_sub_le_norm_sub_add_norm_sub (mr_mid_N N ib.1 ib.2).Cin
        (pg.mainPt ((gridOf m).siteIdx (markSite ib.1 ib.2 ⟨3, by decide⟩)))
        (pg.mainPt ((gridOf m).mainPrev ((gridOf m).siteIdx (markSite ib.1 ib.2 ⟨3, by decide⟩))))
      have h2 : ‖pg.mainPt (m := m) ((gridOf m).siteIdx (markSite ib.1 ib.2 ⟨3, by decide⟩)) -
          pg.mainPt ((gridOf m).mainPrev ((gridOf m).siteIdx (markSite ib.1 ib.2 ⟨3, by decide⟩)))‖ ≤ 2 := by
        calc _ ≤ ‖pg.mainPt (m := m) _‖ + ‖pg.mainPt (m := m) _‖ := norm_sub_le _ _
          _ = 2 := by rw [hnorm_main, hnorm_main]; norm_num
      linarith [mm.hδ_lt_quarter]
    have hlenOut_lt : (mr_mid_N N ib.1 ib.2).lenOut < 3 := by
      unfold MarkRealization.lenOut
      have h1 : ‖(mr_mid_N N ib.1 ib.2).Cout - pg.mainPt ((gridOf m).siteIdx (markSite ib.1 ib.2 ⟨3, by decide⟩))‖ < mm.δ :=
        (mr_mid_N N ib.1 ib.2).hCout_close
      have htri := norm_sub_le_norm_sub_add_norm_sub
        (pg.mainPt ((gridOf m).mainNext ((gridOf m).siteIdx (markSite ib.1 ib.2 ⟨3, by decide⟩))))
        (pg.mainPt ((gridOf m).siteIdx (markSite ib.1 ib.2 ⟨3, by decide⟩))) (mr_mid_N N ib.1 ib.2).Cout
      have h2 : ‖pg.mainPt (m := m) ((gridOf m).mainNext ((gridOf m).siteIdx (markSite ib.1 ib.2 ⟨3, by decide⟩))) -
          pg.mainPt ((gridOf m).siteIdx (markSite ib.1 ib.2 ⟨3, by decide⟩))‖ ≤ 2 := by
        calc _ ≤ ‖pg.mainPt (m := m) _‖ + ‖pg.mainPt (m := m) _‖ := norm_sub_le _ _
          _ = 2 := by rw [hnorm_main, hnorm_main]; norm_num
      rw [norm_sub_rev] at h1
      linarith [mm.hδ_lt_quarter]
    have hlenIn_nn : 0 ≤ (mr_mid_N N ib.1 ib.2).lenIn := norm_nonneg _
    have hlenOut_nn : 0 ≤ (mr_mid_N N ib.1 ib.2).lenOut := norm_nonneg _
    have hlap := hmr_mid_len N ib.1 ib.2
    rw [abs_lt] at hlap hNL_diff ⊢
    dsimp only [L_mid_total_N]
    constructor <;> linarith
  have hC_rep_ge (N : ℕ) (ib : Fin (m + 1) × Bool) : M_0 N * (c_rep_unit ib / L_star ib) ≤ C_rep_N N ib := by
    let s := markSite ib.1 ib.2 ⟨3, by decide⟩
    let lg := pg.toLapGeom (m := m) s
    have hge1 (r_idx : ℕ) (hri : r_idx < N_mid N ib) :
        lg.L ⟨1, by have := lg.hK4; omega⟩ / 2 ≤ (mr_mid_N N ib.1 ib.2).lapEdgeLen (r_idx * (gridOf m).K + 1) := by
      have hne0 : r_idx * (gridOf m).K + 1 ≠ 0 := by omega
      have hneL : r_idx * (gridOf m).K + 1 ≠ N_mid N ib * (gridOf m).K - 1 := by
        have h1 : (r_idx + 1) * (gridOf m).K ≤ N_mid N ib * (gridOf m).K := Nat.mul_le_mul_right _ hri
        rw [add_mul, one_mul] at h1; omega
      unfold MarkRealization.lapEdgeLen; rw [ite_eq_right hne0, ite_eq_right hneL]
      have hdiv : (r_idx * (gridOf m).K + 1) / (gridOf m).K = r_idx := by
        rw [add_comm, Nat.add_mul_div_right _ _ hKp, Nat.div_eq_of_lt (by omega), zero_add]
      have hmod : (r_idx * (gridOf m).K + 1) % (gridOf m).K = 1 := by
        rw [add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
      rw [hdiv, hmod]
      have hc := (mr_mid_N N ib.1 ib.2).ht_mid_close r_idx hri 1 (by omega)
      have hidx : lg.idx 1 = ⟨1, by have := lg.hK4; omega⟩ := Fin.ext (Nat.mod_eq_of_lt (by have := lg.hK4; omega))
      rw [hidx, abs_lt] at hc
      have hδ := mm.hδ_lt_lapL s ⟨1, by omega⟩
      change mm.δ < lg.L ⟨1, by have := lg.hK4; omega⟩ / 2 at hδ
      linarith
    have hge2 (r_idx : ℕ) (hri : r_idx < N_mid N ib) :
        lg.L ⟨2, by have := lg.hK4; omega⟩ / 2 ≤ (mr_mid_N N ib.1 ib.2).lapEdgeLen (r_idx * (gridOf m).K + 2) := by
      have hne0 : r_idx * (gridOf m).K + 2 ≠ 0 := by omega
      have hneL : r_idx * (gridOf m).K + 2 ≠ N_mid N ib * (gridOf m).K - 1 := by
        have h1 : (r_idx + 1) * (gridOf m).K ≤ N_mid N ib * (gridOf m).K := Nat.mul_le_mul_right _ hri
        rw [add_mul, one_mul] at h1; omega
      unfold MarkRealization.lapEdgeLen; rw [ite_eq_right hne0, ite_eq_right hneL]
      have hdiv : (r_idx * (gridOf m).K + 2) / (gridOf m).K = r_idx := by
        rw [add_comm, Nat.add_mul_div_right _ _ hKp, Nat.div_eq_of_lt (by omega), zero_add]
      have hmod : (r_idx * (gridOf m).K + 2) % (gridOf m).K = 2 := by
        rw [add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
      rw [hdiv, hmod]
      have hc := (mr_mid_N N ib.1 ib.2).ht_mid_close r_idx hri 2 (by omega)
      have hidx : lg.idx 2 = ⟨2, by have := lg.hK4; omega⟩ := Fin.ext (Nat.mod_eq_of_lt (by have := lg.hK4; omega))
      rw [hidx, abs_lt] at hc
      have hδ := mm.hδ_lt_lapL s ⟨2, by omega⟩
      change mm.δ < lg.L ⟨2, by have := lg.hK4; omega⟩ / 2 at hδ
      linarith
    have hs1 : (N_mid N ib : ℝ) * (lg.L ⟨1, by have := lg.hK4; omega⟩ / 2) ≤
        ∑ r_idx ∈ Finset.range (N_mid N ib), (mr_mid_N N ib.1 ib.2).lapEdgeLen (r_idx * (gridOf m).K + 1) := by
      calc (N_mid N ib : ℝ) * (lg.L ⟨1, by have := lg.hK4; omega⟩ / 2)
          = ∑ _r ∈ Finset.range (N_mid N ib), (lg.L ⟨1, by have := lg.hK4; omega⟩ / 2) := by simp
        _ ≤ _ := Finset.sum_le_sum fun r_idx hr_mem => hge1 r_idx (Finset.mem_range.mp hr_mem)
    have hs2 : (N_mid N ib : ℝ) * (lg.L ⟨2, by have := lg.hK4; omega⟩ / 2) ≤
        ∑ r_idx ∈ Finset.range (N_mid N ib), (mr_mid_N N ib.1 ib.2).lapEdgeLen (r_idx * (gridOf m).K + 2) := by
      calc (N_mid N ib : ℝ) * (lg.L ⟨2, by have := lg.hK4; omega⟩ / 2)
          = ∑ _r ∈ Finset.range (N_mid N ib), (lg.L ⟨2, by have := lg.hK4; omega⟩ / 2) := by simp
        _ ≤ _ := Finset.sum_le_sum fun r_idx hr_mem => hge2 r_idx (Finset.mem_range.mp hr_mem)
    have h1sub (u v : E m) (hu : inner ℝ u u = 1) (hv : inner ℝ v v = 1) (hne : u ≠ v) :
        0 < 1 - inner ℝ u v := by
      have hpos : 0 < ‖u - v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne))
      rw [norm_sub_sq_real, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, hu, hv] at hpos
      linarith
    have hc1_nn : 0 ≤ a0 ib * (1 - inner ℝ (pg.lapDir (m := m) s ⟨1, by omega⟩) (pg.lapDir s ⟨0, by omega⟩)) :=
      mul_nonneg (ha0_pos ib).le (h1sub _ _ (V3.left2_norm_sq _) (V3.left2_norm_sq _)
        ((pg.nonparallel_all (m := m)).2.2 s ⟨1, by omega⟩ s ⟨0, by omega⟩ (by simp)).1).le
    have hc2_nn : 0 ≤ b0 ib * (1 - inner ℝ (pg.lapDir (m := m) s ⟨2, by omega⟩) (pg.lapDir s ⟨3, by omega⟩)) :=
      mul_nonneg (hb0_pos ib).le (h1sub _ _ (V3.left2_norm_sq _) (V3.left2_norm_sq _)
        ((pg.nonparallel_all (m := m)).2.2 s ⟨2, by omega⟩ s ⟨3, by omega⟩ (by simp)).1).le
    have hNge : M_0 N / L_star ib ≤ (N_mid N ib : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 (Nat.ceil (M_0 N / L_star ib)))
    have hCgeN : (N_mid N ib : ℝ) * c_rep_unit ib ≤ C_rep_N N ib := by
      have hm1 := mul_le_mul_of_nonneg_left hs1 hc1_nn
      have hm2 := mul_le_mul_of_nonneg_left hs2 hc2_nn
      dsimp only [C_rep_N, c_rep_unit]; linarith
    have hMge : M_0 N * (c_rep_unit ib / L_star ib) ≤ (N_mid N ib : ℝ) * c_rep_unit ib := by
      rw [show M_0 N * (c_rep_unit ib / L_star ib) = (M_0 N / L_star ib) * c_rep_unit ib by ring]
      exact mul_le_mul_of_nonneg_right hNge (hc_rep_pos ib).le
    exact hMge.trans hCgeN
  -- Step 5: `pi_base_N`, `patchFixed_N`, `R_fixed_N`, uniform `O(N)` holomorphic bound `R_fixed_C`
  let pi_base_N (N : ℕ) (hN : N_cap ≤ N) : PolyInput pg r := {
    bc := bc
    mm := mm
    hmain_out := hmain_out
    hlap_out := hlap_out
    N_lap := flowLapCount N (fun _ => 1)
    w_mark := w_all_N N
    mr := fun t =>
      if h0 : t.2.2.val = 0 then
        have ha : t.2.2 = ⟨0, by decide⟩ := Fin.ext h0
        castMR (congrArg (markSite t.1 t.2.1) ha.symm)
          (by unfold flowLapCount; rw [ite_eq_left (Or.inl h0)])
          (by unfold w_all_N; rw [ite_eq_left h0]) (mr_ch0_N N hN t.1 t.2.1)
      else if h4 : t.2.2.val = 4 then
        have ha : t.2.2 = ⟨4, by decide⟩ := Fin.ext h4
        castMR (congrArg (markSite t.1 t.2.1) ha.symm)
          (by unfold flowLapCount; rw [ite_eq_left (Or.inr h4)])
          (by unfold w_all_N; rw [ite_eq_right h0, ite_eq_left h4]) (mr_ch4_N N hN t.1 t.2.1)
      else if h3 : t.2.2.val = 3 then
        have ha : t.2.2 = ⟨3, by decide⟩ := Fin.ext h3
        castMR (congrArg (markSite t.1 t.2.1) ha.symm)
          (by unfold flowLapCount; rw [ite_eq_right (by omega), ite_eq_left h3])
          (by unfold w_all_N; rw [ite_eq_right h0, ite_eq_right h4, ha]) (mr_mid_dummy t.1 t.2.1)
      else
        castMR rfl
          (by unfold flowLapCount; rw [ite_eq_right (by omega), ite_eq_right h3])
          (by unfold w_all_N; rw [ite_eq_right h0, ite_eq_right h4]) (mr_idle t.1 t.2.1 t.2.2 h0 h3 h4)
    c_sw := 1
    hc_sw := one_pos
  }
  let patchFixed_N (N : ℕ) (hN : N_cap ≤ N) (v : Vert m (flowLapCount N (fun _ => 1))) (u : U m) : E m :=
    let st := flowStage fl N (fun _ => 1) v u
    match mainRole v.1 with
    | .mark i b a =>
      if v.2.val < flowLapCount N (fun _ => 1) (i, b, a) * (gridOf m).K then
        if a.val = 0 ∧ v.2.val % (gridOf m).K = 1 then chP0 N i b st
        else if a.val = 4 ∧ v.2.val % (gridOf m).K = 1 then chP4 N i b st
        else V3.sphChart ((pi_base_N N hN).momDir v) (frameOf (pi_base_N N hN).momDir bc.θ pg v) st
      else V3.sphChart ((pi_base_N N hN).momDir v) (frameOf (pi_base_N N hN).momDir bc.θ pg v) st
    | _ => V3.sphChart ((pi_base_N N hN).momDir v) (frameOf (pi_base_N N hN).momDir bc.θ pg v) st
  let S_fixed_N (N : ℕ) (ib : Fin (m + 1) × Bool) : Finset (Vert m (flowLapCount N (fun _ => 1))) :=
    Finset.univ.filter (fun v => isFixedMain v.1 = true ∧ fixedBlockOf v.1 = ib)
  let R_fixed_N (N : ℕ) (hN : N_cap ≤ N) (ib : Fin (m + 1) × Bool) (u : U m) : ℝ :=
    ∑ v ∈ S_fixed_N N ib, (pi_base_N N hN).lenOf v *
      (inner ℝ ((pi_base_N N hN).velDir v) (patchFixed_N N hN v u) -
       inner ℝ ((pi_base_N N hN).velDir v) (patchFixed_N N hN v 0))
  -- Uniform bound on `|pi_base_N.lenOf v|` and `C_term`
  let C_anc : ℝ := ∑ a : Anchor m, ‖anchorPt pg bc.θ a‖
  have hC_anc_nn : 0 ≤ C_anc := Finset.sum_nonneg fun _ _ => norm_nonneg _
  let C_len : ℝ := 4 * (C_anc + 1)
  have hC_len_pos : 0 < C_len := by dsimp only [C_len]; linarith
  have hvel_norm (N : ℕ) (hN : N_cap ≤ N) (v : Vert m (flowLapCount N (fun _ => 1))) :
      1 / 2 ≤ ‖(pi_base_N N hN).velDir v‖ ∧ ‖(pi_base_N N hN).velDir v‖ ≤ 2 := by
    have hmom_norm : ‖(pi_base_N N hN).momDir v‖ = 1 := norm_eq_one_of_inner_self ((pi_base_N N hN).momDir_unit v)
    unfold PolyInput.velDir
    cases hr : mainRole v.1 with
    | mark i b a =>
      dsimp only
      split_ifs with htop
      · have heq : (pi_base_N N hN).momDir v = ((pi_base_N N hN).mr (i, b, a)).dirOut := by
          unfold PolyInput.momDir; rw [hr]; dsimp only; rw [ite_eq_left htop]
        rw [← heq, hmom_norm]; norm_num
      · change 1 / 2 ≤ ‖w_all_N N (i, b, a) _‖ ∧ ‖w_all_N N (i, b, a) _‖ ≤ 2
        dsimp only [w_all_N, w_ch0_N, w_ch4_N]
        have hlap_norm (a' : Fin 7) (l : Fin (gridOf m).K) : ‖pg.lapDir (m := m) (markSite i b a') l‖ = 1 := norm_eq_one_of_inner_self (V3.left2_norm_sq _)
        by_cases h0 : a.val = 0
        · rw [ite_eq_left h0]
          by_cases hl : v.2.val % (gridOf m).K = 1
          · rw [ite_eq_left hl]
            have hsp := (hG0_spec (i, b) N ((hN_cap_ge0 (i, b)).trans hN)).1
            have hcl : ‖normal (pg.lapDir (markSite i b ⟨0, by decide⟩) ⟨1, by omega⟩) (chP0 N i b) 0 -
                pg.lapDir (markSite i b ⟨0, by decide⟩) ⟨1, by omega⟩‖ < 1 / 2 :=
              lt_of_lt_of_le hsp (min_le_right _ _)
            have hv1 : ‖pg.lapDir (m := m) (markSite i b ⟨0, by decide⟩) ⟨1, by omega⟩‖ = 1 := norm_eq_one_of_inner_self (V3.left2_norm_sq _)
            have htri1 := norm_sub_norm_le (normal (pg.lapDir (markSite i b ⟨0, by decide⟩) ⟨1, by omega⟩) (chP0 N i b) 0)
              (pg.lapDir (markSite i b ⟨0, by decide⟩) ⟨1, by omega⟩)
            have htri2 := norm_sub_norm_le (pg.lapDir (markSite i b ⟨0, by decide⟩) ⟨1, by omega⟩)
              (normal (pg.lapDir (markSite i b ⟨0, by decide⟩) ⟨1, by omega⟩) (chP0 N i b) 0)
            rw [norm_sub_rev] at htri2
            constructor <;> linarith
          · rw [ite_eq_right hl, hlap_norm]; norm_num
        · rw [ite_eq_right h0]
          by_cases h4 : a.val = 4
          · rw [ite_eq_left h4]
            by_cases hl : v.2.val % (gridOf m).K = 1
            · rw [ite_eq_left hl]
              have hsp := (hG4_spec (i, b) N ((hN_cap_ge4 (i, b)).trans hN)).1
              have hcl : ‖normal (pg.lapDir (markSite i b ⟨4, by decide⟩) ⟨1, by omega⟩) (chP4 N i b) 0 -
                  pg.lapDir (markSite i b ⟨4, by decide⟩) ⟨1, by omega⟩‖ < 1 / 2 := by
                have h1 := lt_of_lt_of_le hsp (min_le_right _ _)
                rwa [show (-1 : ℝ) / (N : ℝ) = -(1 / (N : ℝ)) by ring] at h1
              have hv1 : ‖pg.lapDir (m := m) (markSite i b ⟨4, by decide⟩) ⟨1, by omega⟩‖ = 1 := norm_eq_one_of_inner_self (V3.left2_norm_sq _)
              have htri1 := norm_sub_norm_le (normal (pg.lapDir (markSite i b ⟨4, by decide⟩) ⟨1, by omega⟩) (chP4 N i b) 0)
                (pg.lapDir (markSite i b ⟨4, by decide⟩) ⟨1, by omega⟩)
              have htri2 := norm_sub_norm_le (pg.lapDir (markSite i b ⟨4, by decide⟩) ⟨1, by omega⟩)
                (normal (pg.lapDir (markSite i b ⟨4, by decide⟩) ⟨1, by omega⟩) (chP4 N i b) 0)
              rw [norm_sub_rev] at htri2
              constructor <;> linarith
            · rw [ite_eq_right hl, hlap_norm]; norm_num
          · rw [ite_eq_right h4, hlap_norm]; norm_num
    | _ => rw [hmom_norm]; norm_num
  have hlen_bound (N : ℕ) (hN : N_cap ≤ N) (v : Vert m (flowLapCount N (fun _ => 1))) :
      0 < (pi_base_N N hN).lenOf v ∧ (pi_base_N N hN).lenOf v ≤ C_len := by
    have hch := (pi_base_N N hN).chord_eq v
    refine ⟨hch.1, ?_⟩
    have hQ_bd (w : Vert m (flowLapCount N (fun _ => 1))) : ‖(pi_base_N N hN).Q0 w‖ ≤ C_anc + 1 := by
      have hcl := (pi_base_N N hN).Q0_close_anchor w
      have hle : ‖anchorPt pg bc.θ ((pi_base_N N hN).anchorOf w)‖ ≤ C_anc :=
        Finset.single_le_sum (fun _ _ => norm_nonneg _) (Finset.mem_univ _)
      have htri := norm_sub_norm_le ((pi_base_N N hN).Q0 w) (anchorPt pg bc.θ ((pi_base_N N hN).anchorOf w))
      linarith [mm.hδ_lt_quarter]
    have hdiff : ‖(pi_base_N N hN).Q0 (stepPerm _ v) - (pi_base_N N hN).Q0 v‖ ≤ 2 * (C_anc + 1) := by
      calc _ ≤ ‖(pi_base_N N hN).Q0 (stepPerm _ v)‖ + ‖(pi_base_N N hN).Q0 v‖ := norm_sub_le _ _
        _ ≤ (C_anc + 1) + (C_anc + 1) := add_le_add (hQ_bd _) (hQ_bd _)
        _ = 2 * (C_anc + 1) := by ring
    have hnorm_eq : (pi_base_N N hN).lenOf v * ‖(pi_base_N N hN).velDir v‖ =
        ‖(pi_base_N N hN).Q0 (stepPerm _ v) - (pi_base_N N hN).Q0 v‖ := by
      rw [hch.2, norm_smul, Real.norm_eq_abs, abs_of_pos hch.1]
    have hv_ge := (hvel_norm N hN v).1
    dsimp only [C_len]; nlinarith
  -- `C_term ib` bounding every individual vertex holomorphic extension on `ball 0 δ₀`
  let C_term (ib : Fin (m + 1) × Bool) : ℝ :=
    let s0 := markSite ib.1 ib.2 ⟨0, by decide⟩
    let s4 := markSite ib.1 ib.2 ⟨4, by decide⟩
    max 3 (max
      (sphModBound m (pg.lapDir s0 ⟨0, by omega⟩) (pg.lapDir s0 ⟨1, by omega⟩) (pg.lapDir s0 ⟨2, by omega⟩))
      (sphModBound m (pg.lapDir s4 ⟨0, by omega⟩) (pg.lapDir s4 ⟨1, by omega⟩) (pg.lapDir s4 ⟨2, by omega⟩)))
  have hC_term_pos (ib : Fin (m + 1) × Bool) : 0 < C_term ib :=
    lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  let C_card : ℕ := (gridOf m).P * (2 * (gridOf m).K)
  have hS_fixed_card (N : ℕ) (hN : 1 ≤ N) (ib : Fin (m + 1) × Bool) :
      (S_fixed_N N ib).card ≤ C_card * N := by
    have h1 : (S_fixed_N N ib).card ≤ Fintype.card (Vert m (flowLapCount N (fun _ => 1))) :=
      Finset.card_le_univ _
    have h2 : Fintype.card (Vert m (flowLapCount N (fun _ => 1))) =
        ∑ p : Fin (gridOf m).P, slotCount (flowLapCount N (fun _ => 1)) p := by
      rw [Fintype.card_sigma]; simp
    have h3 : ∀ p : Fin (gridOf m).P, slotCount (flowLapCount N (fun _ => 1)) p ≤ 2 * (gridOf m).K * N := by
      have hKN : (gridOf m).K ≤ (gridOf m).K * N := Nat.le_mul_of_pos_right _ (by omega)
      have h2KN : 2 * (gridOf m).K ≤ 2 * (gridOf m).K * N := Nat.le_mul_of_pos_right _ (by omega)
      have h7 : 7 ≤ 2 * (gridOf m).K * N := by omega
      intro p; unfold slotCount
      cases mainRole p with
      | mark i b a =>
        dsimp only [flowLapCount]
        split_ifs
        · calc N * (gridOf m).K + 1 ≤ N * (gridOf m).K + (gridOf m).K * N := by omega
            _ = 2 * (gridOf m).K * N := by ring
        · omega
        · omega
      | qbend _ _ _ => dsimp only; omega
      | pflip _ => dsimp only; omega
      | sw _ _ => dsimp only; omega
      | plain => dsimp only; omega
    calc (S_fixed_N N ib).card
        ≤ ∑ p : Fin (gridOf m).P, slotCount (flowLapCount N (fun _ => 1)) p := by rw [← h2]; exact h1
      _ ≤ ∑ _p : Fin (gridOf m).P, (2 * (gridOf m).K * N) := Finset.sum_le_sum fun p _ => h3 p
      _ = C_card * N := by simp [C_card, mul_assoc]
  let C_R (ib : Fin (m + 1) × Bool) : ℝ := (C_card : ℝ) * C_len * C_term ib
  have hC_R_nn (ib : Fin (m + 1) × Bool) : 0 ≤ C_R ib := by
    dsimp only [C_R]; have := hC_term_pos ib; positivity
  -- `Critical (R_fixed_N N hN ib)` and holomorphic extension `R_fixed_C` with sup bound `≤ C_R ib * N`
  have hR_fixed_crit (N : ℕ) (hN : N_cap ≤ N) (ib : Fin (m + 1) × Bool) :
      Critical (R_fixed_N N hN ib) := by
    apply critical_finset_sum
    intro v hv
    have hfb : fixedBlockOf v.1 = ib := (Finset.mem_filter.mp hv).2.2
    obtain ⟨t, ht, hst_eq, _, _⟩ := flowStage_base_eq_flow fl (hN_cap_ge1.trans hN) ib v hfb
    have hreg : Regular (flowStage fl N (fun _ => 1) v) := by
      have hreg_fl := regular_of_flow (fl ib.1 ib.2) (τ := t) ⟨by linarith [ht.1], ht.2⟩
      have hev : flowStage fl N (fun _ => 1) v =ᶠ[𝓝 (0 : U m)] (fl ib.1 ib.2).flow t :=
        Filter.eventually_of_mem (Metric.ball_mem_nhds 0 (fl ib.1 ib.2).hδ_pos) hst_eq
      refine ⟨?_, ?_, ?_⟩
      · exact hst_eq 0 (Metric.mem_ball_self (fl ib.1 ib.2).hδ_pos) |>.trans hreg_fl.zero
      · exact (eventually_eventually_nhds.mpr hev).and hreg_fl.smooth |>.mono fun u hu =>
          hu.2.congr_of_eventuallyEq hu.1
      · rw [hev.fderiv_eq]; exact hreg_fl.ker
    have hst0 : flowStage fl N (fun _ => 1) v 0 = 0 := hreg.zero
    have hsph_crit (hvel_eq : (pi_base_N N hN).velDir v = (pi_base_N N hN).momDir v)
        (hpf : ∀ y, patchFixed_N N hN v y =
          V3.sphChart ((pi_base_N N hN).momDir v) (frameOf (pi_base_N N hN).momDir bc.θ pg v)
            (flowStage fl N (fun _ => 1) v y)) :
        Critical (fun u =>
          inner ℝ ((pi_base_N N hN).velDir v) (patchFixed_N N hN v u) -
          inner ℝ ((pi_base_N N hN).velDir v) (patchFixed_N N hN v 0)) := by
      have hortho : V3.OrthoFrame ((pi_base_N N hN).momDir v) (frameOf (pi_base_N N hN).momDir bc.θ pg v) :=
        frameOf_ortho (pi_base_N N hN).momDirSpec v
      have hcomp := critical_comp_regular (critical_radial_sub_one (m := m)) hreg
      convert hcomp using 1
      funext u; rw [hpf u, hpf 0, hvel_eq, hst0, sphChart_inner_sub_zero hortho]; rfl
    have hinner_crit : Critical (fun u =>
        inner ℝ ((pi_base_N N hN).velDir v) (patchFixed_N N hN v u) -
        inner ℝ ((pi_base_N N hN).velDir v) (patchFixed_N N hN v 0)) := by
      cases hr : mainRole v.1 with
      | mark i b a =>
        have hib : (i, b) = ib := by
          have hp := (mainRole_eq_mark_iff v.1 i b a).mp hr
          rw [← hfb, hp, fixedBlockOf_markSite]
        cases hib
        by_cases hlt : v.2.val < flowLapCount N (fun _ => 1) (i, b, a) * (gridOf m).K
        · by_cases h01 : a.val = 0 ∧ v.2.val % (gridOf m).K = 1
          · have hpf (y : U m) : patchFixed_N N hN v y = chP0 N i b (flowStage fl N (fun _ => 1) v y) := by
              dsimp only [patchFixed_N]; rw [hr]; dsimp only; rw [ite_eq_left hlt, ite_eq_left h01]
            have hvel_eq : (pi_base_N N hN).velDir v =
                normal (pg.lapDir (markSite i b ⟨0, by decide⟩) ⟨1, by omega⟩) (chP0 N i b) 0 := by
              unfold PolyInput.velDir; rw [hr]; dsimp only
              rw [ite_eq_right hlt.ne]
              change w_all_N N (i, b, a) _ = _
              dsimp only [w_all_N, w_ch0_N]; rw [ite_eq_left h01.1, ite_eq_left h01.2]
            have himm := (hG0_spec (i, b) N ((hN_cap_ge0 (i, b)).trans hN)).2.1
            have hc := critical_inner_immersed (contDiffAt_of_immersed himm) himm
            have hcomp := critical_comp_regular hc hreg
            convert hcomp using 1
            funext u; rw [hpf u, hpf 0, hvel_eq, hst0]; rfl
          · by_cases h41 : a.val = 4 ∧ v.2.val % (gridOf m).K = 1
            · have hpf (y : U m) : patchFixed_N N hN v y = chP4 N i b (flowStage fl N (fun _ => 1) v y) := by
                dsimp only [patchFixed_N]; rw [hr]; dsimp only; rw [ite_eq_left hlt, ite_eq_right h01, ite_eq_left h41]
              have hvel_eq : (pi_base_N N hN).velDir v =
                  normal (pg.lapDir (markSite i b ⟨4, by decide⟩) ⟨1, by omega⟩) (chP4 N i b) 0 := by
                unfold PolyInput.velDir; rw [hr]; dsimp only
                rw [ite_eq_right hlt.ne]
                change w_all_N N (i, b, a) _ = _
                dsimp only [w_all_N, w_ch4_N]
                rw [ite_eq_right (by omega : a.val ≠ 0), ite_eq_left h41.1, ite_eq_left h41.2]
              have himm : Immersed (chP4 N i b) (normal (pg.lapDir (markSite i b ⟨4, by decide⟩) ⟨1, by omega⟩) (chP4 N i b)) := by
                have := (hG4_spec (i, b) N ((hN_cap_ge4 (i, b)).trans hN)).2.1
                rwa [show (-1 : ℝ) / (N : ℝ) = -(1 / (N : ℝ)) by ring] at this
              have hc := critical_inner_immersed (contDiffAt_of_immersed himm) himm
              have hcomp := critical_comp_regular hc hreg
              convert hcomp using 1
              funext u; rw [hpf u, hpf 0, hvel_eq, hst0]; rfl
            · apply hsph_crit
              · unfold PolyInput.velDir PolyInput.momDir; rw [hr]; dsimp only
                rw [ite_eq_right hlt.ne, ite_eq_right hlt.ne]
                change w_all_N N (i, b, a) _ = _
                dsimp only [w_all_N, w_ch0_N, w_ch4_N]
                by_cases h0 : a.val = 0
                · have ha : a = ⟨0, by decide⟩ := Fin.ext h0; cases ha
                  rw [ite_eq_left rfl, ite_eq_right (fun hl => h01 ⟨rfl, hl⟩)]
                · rw [ite_eq_right h0]
                  by_cases h4 : a.val = 4
                  · have ha : a = ⟨4, by decide⟩ := Fin.ext h4; cases ha
                    rw [ite_eq_left rfl, ite_eq_right (fun hl => h41 ⟨rfl, hl⟩)]
                  · rw [ite_eq_right h4]
              · intro y; dsimp only [patchFixed_N]; rw [hr]; dsimp only
                rw [ite_eq_left hlt, ite_eq_right h01, ite_eq_right h41]
        · apply hsph_crit
          · have htop : v.2.val = flowLapCount N (fun _ => 1) (i, b, a) * (gridOf m).K := by
              have hvlt := v.2.isLt
              have hsc : slotCount (flowLapCount N (fun _ => 1)) v.1 =
                  flowLapCount N (fun _ => 1) (i, b, a) * (gridOf m).K + 1 := by
                unfold slotCount; rw [hr]
              omega
            unfold PolyInput.velDir PolyInput.momDir; rw [hr]; dsimp only; rw [ite_eq_left htop, ite_eq_left htop]
          · intro y; dsimp only [patchFixed_N]; rw [hr]; dsimp only; rw [ite_eq_right hlt]
      | _ =>
        apply hsph_crit
        · unfold PolyInput.velDir; rw [hr]
        · intro y; dsimp only [patchFixed_N]; rw [hr]
    exact hinner_crit
  have hR_fixed_holo (N : ℕ) (hN : N_cap ≤ N) (ib : Fin (m + 1) × Bool) :
      ∃ RC : UC m → ℂ,
        ContDiffOn ℂ ∞ RC (ball 0 δ₀) ∧
        (∀ u ∈ ball (0 : U m) δ₀, RC (ofRealCLM m u) = (R_fixed_N N hN ib ((fl ib.1 ib.2).flow (-1) u) : ℂ)) ∧
        (∀ z ∈ ball (0 : UC m) δ₀, ‖RC z‖ ≤ C_R ib * (N : ℝ)) := by
    have hN1 : 1 ≤ N := hN_cap_ge1.trans hN
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    have hδ₀_le1 : δ₀ ≤ δ₁_ib ib := (hδ₀_gle ib).trans (hδ₀_le ib)
    have hmap0' : ∀ u ∈ ball (0 : U m) δ₀, (fl ib.1 ib.2).flow (-1) u ∈ ball (0 : U m) (δ₁_ib ib) :=
      fun u hu => hmap0_ib ib u (ball_subset_ball (hδ₀_gle ib) hu)
    have hterm_ex : ∀ v ∈ S_fixed_N N ib, ∃ fC : UC m → ℂ,
        ContDiffOn ℂ ∞ fC (ball 0 δ₀) ∧
        (∀ u ∈ ball (0 : U m) δ₀,
          fC (ofRealCLM m u) =
            ((inner ℝ ((pi_base_N N hN).velDir v) (patchFixed_N N hN v ((fl ib.1 ib.2).flow (-1) u)) -
              inner ℝ ((pi_base_N N hN).velDir v) (patchFixed_N N hN v 0) : ℝ) : ℂ)) ∧
        (∀ z ∈ ball (0 : UC m) δ₀, ‖fC z‖ ≤ C_term ib) := by
      intro v hv
      have hfb : fixedBlockOf v.1 = ib := (Finset.mem_filter.mp hv).2.2
      obtain ⟨t, ht, hst_eq, ht0, ht4⟩ := flowStage_base_eq_flow fl hN1 ib v hfb
      have hst0 : flowStage fl N (fun _ => 1) v 0 = 0 := by
        rw [hst_eq 0 (Metric.mem_ball_self (fl ib.1 ib.2).hδ_pos), (fl ib.1 ib.2).hflow_zero_pt t ⟨by linarith [ht.1], ht.2⟩]
      have hst_u (u : U m) (hu : u ∈ ball (0 : U m) δ₀) :
          flowStage fl N (fun _ => 1) v ((fl ib.1 ib.2).flow (-1) u) =
            (fl ib.1 ib.2).flow t ((fl ib.1 ib.2).flow (-1) u) :=
        hst_eq _ (ball_subset_ball (hδ₁_le ib) (hmap0' u hu))
      have hrad_case (hvel_eq : (pi_base_N N hN).velDir v = (pi_base_N N hN).momDir v)
          (hpf_eq : ∀ y, patchFixed_N N hN v y =
            V3.sphChart ((pi_base_N N hN).momDir v) (frameOf (pi_base_N N hN).momDir bc.θ pg v)
              (flowStage fl N (fun _ => 1) v y)) :
          ∃ fC : UC m → ℂ, ContDiffOn ℂ ∞ fC (ball 0 δ₀) ∧
            (∀ u ∈ ball (0 : U m) δ₀,
              fC (ofRealCLM m u) =
                ((inner ℝ ((pi_base_N N hN).velDir v) (patchFixed_N N hN v ((fl ib.1 ib.2).flow (-1) u)) -
                  inner ℝ ((pi_base_N N hN).velDir v) (patchFixed_N N hN v 0) : ℝ) : ℂ)) ∧
            (∀ z ∈ ball (0 : UC m) δ₀, ‖fC z‖ ≤ C_term ib) := by
        have hrad := radial_flow_holo (fl ib.1 ib.2) hr_tgt_le hδ₀_le1 (hδ₁_le ib) ht
        have hortho : V3.OrthoFrame ((pi_base_N N hN).momDir v) (frameOf (pi_base_N N hN).momDir bc.θ pg v) :=
          frameOf_ortho (pi_base_N N hN).momDirSpec v
        refine ⟨_, hrad.1, ?_, fun z hz => (hrad.2.2 z hz).trans (le_max_left _ _)⟩
        intro u hu
        have hre := hrad.2.1 u hu; dsimp only at hre
        rw [hre, hpf_eq _, hpf_eq 0, hst_u u hu, hst0, hvel_eq, sphChart_inner_sub_zero hortho]
      cases hr : mainRole v.1 with
      | mark i b a =>
        have hib : (i, b) = ib := by
          have hp := (mainRole_eq_mark_iff v.1 i b a).mp hr
          rw [← hfb, hp, fixedBlockOf_markSite]
        cases hib
        by_cases hlt : v.2.val < flowLapCount N (fun _ => 1) (i, b, a) * (gridOf m).K
        · by_cases h01 : a.val = 0 ∧ v.2.val % (gridOf m).K = 1
          · have ha : a = ⟨0, by decide⟩ := Fin.ext h01.1
            cases ha
            have hlt' : v.2.val < N * (gridOf m).K := by simpa [flowLapCount] using hlt
            obtain ⟨_, htτ⟩ := ht0 hr hlt' h01.2
            have hτ_mem : (1 / (N : ℝ)) ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [show 0 < 1 / (N : ℝ) by positivity], (div_le_one hNpos).mpr (by exact_mod_cast hN1)⟩
            have hF1 := markFrame_ortho pg i b ⟨0, by decide⟩ ⟨1, by omega⟩
            have hF2 := markFrame_ortho pg i b ⟨0, by decide⟩ ⟨2, by omega⟩
            have hW1 (k : Fin m) : ‖markFrame pg i b ⟨0, by decide⟩ ⟨1, by omega⟩ k‖ = 1 :=
              norm_eq_one_of_inner_self (by rw [hF1.hW k k, ite_eq_left rfl])
            have hW2 (k : Fin m) : ‖markFrame pg i b ⟨0, by decide⟩ ⟨2, by omega⟩ k‖ = 1 :=
              norm_eq_one_of_inner_self (by rw [hF2.hW k k, ite_eq_left rfl])
            obtain ⟨fC, hfC_cd, hfC_real, hfC_bd⟩ := sphModFwd_flow_holo (fl i b) hr_tgt_le hδ₀_le1 (hδ₁_le (i, b))
              hmap0' (hmap1_ib (i, b)) (hvel_norm N hN v).2 hF1.norm_v hF2.norm_v hW1 hW2 ht hτ_mem htτ
            refine ⟨fC, hfC_cd, ?_, fun z hz => (hfC_bd z hz).trans ((le_max_left _ _).trans (le_max_right _ _))⟩
            intro u hu
            have hpf (y : U m) : patchFixed_N N hN v y = chP0 N i b (flowStage fl N (fun _ => 1) v y) := by
              dsimp only [patchFixed_N]; rw [hr]; dsimp only; rw [ite_eq_left hlt, ite_eq_left h01]
            rw [hfC_real u hu, hpf _, hpf 0, hst_u u hu, hst0]; rfl
          · by_cases h41 : a.val = 4 ∧ v.2.val % (gridOf m).K = 1
            · have ha : a = ⟨4, by decide⟩ := Fin.ext h41.1
              cases ha
              have hlt' : v.2.val < N * (gridOf m).K := by simpa [flowLapCount] using hlt
              obtain ⟨_, htτ⟩ := ht4 hr hlt' h41.2
              have h1N_le1 : 1 / (N : ℝ) ≤ 1 := (div_le_one hNpos).mpr (by exact_mod_cast hN1)
              have hτ_mem : (-(1 / (N : ℝ))) ∈ Icc (-1 : ℝ) 1 := ⟨by linarith, by linarith [show 0 < 1 / (N : ℝ) by positivity]⟩
              have hF1 := markFrame_ortho pg i b ⟨4, by decide⟩ ⟨1, by omega⟩
              have hF2 := markFrame_ortho pg i b ⟨4, by decide⟩ ⟨2, by omega⟩
              have hW1 (k : Fin m) : ‖markFrame pg i b ⟨4, by decide⟩ ⟨1, by omega⟩ k‖ = 1 :=
                norm_eq_one_of_inner_self (by rw [hF1.hW k k, ite_eq_left rfl])
              have hW2 (k : Fin m) : ‖markFrame pg i b ⟨4, by decide⟩ ⟨2, by omega⟩ k‖ = 1 :=
                norm_eq_one_of_inner_self (by rw [hF2.hW k k, ite_eq_left rfl])
              obtain ⟨fC, hfC_cd, hfC_real, hfC_bd⟩ := sphModFwd_flow_holo (fl i b) hr_tgt_le hδ₀_le1 (hδ₁_le (i, b))
                hmap0' (hmap1_ib (i, b)) (hvel_norm N hN v).2 hF1.norm_v hF2.norm_v hW1 hW2 ht hτ_mem htτ
              refine ⟨fC, hfC_cd, ?_, fun z hz => (hfC_bd z hz).trans ((le_max_right _ _).trans (le_max_right _ _))⟩
              intro u hu
              have hpf (y : U m) : patchFixed_N N hN v y = chP4 N i b (flowStage fl N (fun _ => 1) v y) := by
                dsimp only [patchFixed_N]; rw [hr]; dsimp only; rw [ite_eq_left hlt, ite_eq_right h01, ite_eq_left h41]
              rw [hfC_real u hu, hpf _, hpf 0, hst_u u hu, hst0]; rfl
            · apply hrad_case
              · unfold PolyInput.velDir PolyInput.momDir; rw [hr]; dsimp only
                rw [ite_eq_right hlt.ne, ite_eq_right hlt.ne]
                change w_all_N N (i, b, a) _ = _
                dsimp only [w_all_N, w_ch0_N, w_ch4_N]
                by_cases h0 : a.val = 0
                · have ha : a = ⟨0, by decide⟩ := Fin.ext h0; cases ha
                  rw [ite_eq_left rfl, ite_eq_right (fun hl => h01 ⟨rfl, hl⟩)]
                · rw [ite_eq_right h0]
                  by_cases h4 : a.val = 4
                  · have ha : a = ⟨4, by decide⟩ := Fin.ext h4; cases ha
                    rw [ite_eq_left rfl, ite_eq_right (fun hl => h41 ⟨rfl, hl⟩)]
                  · rw [ite_eq_right h4]
              · intro y; dsimp only [patchFixed_N]; rw [hr]; dsimp only
                rw [ite_eq_left hlt, ite_eq_right h01, ite_eq_right h41]
        · apply hrad_case
          · have htop : v.2.val = flowLapCount N (fun _ => 1) (i, b, a) * (gridOf m).K := by
              have hvlt := v.2.isLt
              have hsc : slotCount (flowLapCount N (fun _ => 1)) v.1 =
                  flowLapCount N (fun _ => 1) (i, b, a) * (gridOf m).K + 1 := by
                unfold slotCount; rw [hr]
              omega
            unfold PolyInput.velDir PolyInput.momDir; rw [hr]; dsimp only; rw [ite_eq_left htop, ite_eq_left htop]
          · intro y; dsimp only [patchFixed_N]; rw [hr]; dsimp only; rw [ite_eq_right hlt]
      | _ =>
        apply hrad_case
        · unfold PolyInput.velDir; rw [hr]
        · intro y; dsimp only [patchFixed_N]; rw [hr]
    choose fC hfC_cd hfC_real hfC_bd using fun v : {v // v ∈ S_fixed_N N ib} => hterm_ex v.1 v.2
    let RC : UC m → ℂ := fun z =>
      ∑ v ∈ (S_fixed_N N ib).attach, (((pi_base_N N hN).lenOf v.1 : ℝ) : ℂ) * fC v z
    refine ⟨RC, ?_, ?_, ?_⟩
    · exact ContDiffOn.sum fun v _ => contDiffOn_const.mul (hfC_cd v)
    · intro u hu
      dsimp only [RC, R_fixed_N]
      rw [← Finset.sum_attach (S_fixed_N N ib), Complex.ofReal_sum]
      apply Finset.sum_congr rfl; intro v _
      rw [Complex.ofReal_mul, hfC_real v u hu]
    · intro z hz
      calc ‖RC z‖
          ≤ ∑ v ∈ (S_fixed_N N ib).attach, ‖(((pi_base_N N hN).lenOf v.1 : ℝ) : ℂ) * fC v z‖ := norm_sum_le _ _
        _ ≤ ∑ _v ∈ (S_fixed_N N ib).attach, C_len * C_term ib := by
            apply Finset.sum_le_sum; intro v _
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hlen_bound N hN v.1).1]
            exact mul_le_mul (hlen_bound N hN v.1).2 (hfC_bd v z hz) (norm_nonneg _) hC_len_pos.le
        _ = ((S_fixed_N N ib).card : ℝ) * (C_len * C_term ib) := by simp
        _ ≤ ((C_card * N : ℕ) : ℝ) * (C_len * C_term ib) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hS_fixed_card N hN1 ib) (mul_nonneg hC_len_pos.le (hC_term_pos ib).le)
        _ = C_R ib * (N : ℝ) := by dsimp only [C_R]; push_cast; ring
  -- Step 6: Define `H_N`, `H_C`, uniform constant `C_H ib`, and repair cap factories via `holomorphic_repair_cap_rate`
  let H_N (N : ℕ) (hN : N_cap ≤ N) (ib : Fin (m + 1) × Bool) (y : U m) : ℝ :=
    (-(L_mid_total_N N ib - M_0 N) / C_rep_N N ib) * (radial y - 1) +
    (-1 / C_rep_N N ib) * R_fixed_N N hN ib ((fl ib.1 ib.2).flow (-1) y)
  let C_H (ib : Fin (m + 1) × Bool) : ℝ :=
    (3 * (L_star ib + 8) + C_R ib) * L_star ib / c_rep_unit ib
  have hC_H_pos (ib : Fin (m + 1) × Bool) : 0 < C_H ib := by
    have hL := hL_star_gt1 ib; have hc := hc_rep_pos ib; have hR := hC_R_nn ib
    dsimp only [C_H]; positivity
  have hH_N_props (N : ℕ) (hN : N_cap ≤ N) (ib : Fin (m + 1) × Bool) :
      0 < C_rep_N N ib ∧ Critical (H_N N hN ib) ∧
      ∃ H_C : UC m → ℂ,
        ContDiffOn ℂ ∞ H_C (ball 0 δ₀) ∧
        (∀ u ∈ ball (0 : U m) δ₀, H_C (ofRealCLM m u) = (H_N N hN ib u : ℂ)) ∧
        (∀ z ∈ ball (0 : UC m) δ₀, ‖H_C z‖ ≤ C_H ib / (N : ℝ)) := by
    have hN1 : 1 ≤ N := hN_cap_ge1.trans hN
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    have hNge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
    have hL := hL_star_gt1 ib
    have hc := hc_rep_pos ib
    have hCge := hC_rep_ge N ib
    have hM0_pos : 0 < M_0 N := sq_pos_of_pos hNpos
    have hCpos : 0 < C_rep_N N ib := lt_of_lt_of_le (mul_pos hM0_pos (div_pos hc (lt_trans zero_lt_one hL))) hCge
    have hcrit : Critical (H_N N hN ib) :=
      critical_add_smul _ _ (critical_radial_sub_one (m := m))
        (critical_comp_regular (hR_fixed_crit N hN ib)
          (regular_of_flow (fl ib.1 ib.2) (τ := -1) ⟨le_rfl, by norm_num⟩))
    obtain ⟨RC, hRC_cd, hRC_real, hRC_bd⟩ := hR_fixed_holo N hN ib
    have hradC := radialC_contDiffOn (m := m) hδ₀_le_rtgt
    let H_C : UC m → ℂ := fun z =>
      ((-(L_mid_total_N N ib - M_0 N) / C_rep_N N ib : ℝ) : ℂ) * (radialC z - 1) +
      ((-1 / C_rep_N N ib : ℝ) : ℂ) * RC z
    have hHC_cd : ContDiffOn ℂ ∞ H_C (ball 0 δ₀) :=
      (contDiffOn_const.mul (hradC.1.sub contDiffOn_const)).add (contDiffOn_const.mul hRC_cd)
    have hHC_real : ∀ u ∈ ball (0 : U m) δ₀, H_C (ofRealCLM m u) = (H_N N hN ib u : ℂ) := by
      intro u hu
      dsimp only [H_C, H_N]
      rw [radialC_ofReal hδ₀_le_rtgt hu, hRC_real u hu,
          Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_mul,
          Complex.ofReal_sub, Complex.ofReal_one]
    have hHC_bd : ∀ z ∈ ball (0 : UC m) δ₀, ‖H_C z‖ ≤ C_H ib / (N : ℝ) := by
      intro z hz
      have hrad_bd : ‖radialC z - 1‖ ≤ 3 := by
        calc ‖radialC z - 1‖ ≤ ‖radialC z‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
          _ ≤ 2 + 1 := by rw [norm_one]; linarith [(hradC.2 z hz).2.2]
          _ = 3 := by norm_num
      have hLmid := (hL_mid_bound N hN1 ib).le
      have hL_pos : 0 < L_star ib := lt_trans zero_lt_one hL
      have hcL_pos : 0 < c_rep_unit ib / L_star ib := div_pos hc hL_pos
      have hNsq_ge : (N : ℝ) ≤ M_0 N := by
        dsimp only [M_0]; rw [sq]; exact le_mul_of_one_le_right hNpos.le hNge1
      have hC_ge_N : (N : ℝ) * (c_rep_unit ib / L_star ib) ≤ C_rep_N N ib :=
        (mul_le_mul_of_nonneg_right hNsq_ge hcL_pos.le).trans hCge
      have hden_pos : 0 < (N : ℝ) * (c_rep_unit ib / L_star ib) := mul_pos hNpos hcL_pos
      have hMden_pos : 0 < M_0 N * (c_rep_unit ib / L_star ib) := mul_pos hM0_pos hcL_pos
      have ht1 : ‖((-(L_mid_total_N N ib - M_0 N) / C_rep_N N ib : ℝ) : ℂ) * (radialC z - 1)‖ ≤
          3 * (L_star ib + 8) * L_star ib / (c_rep_unit ib * (N : ℝ)) := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_neg, abs_of_pos hCpos]
        have h1 : |L_mid_total_N N ib - M_0 N| / C_rep_N N ib * ‖radialC z - 1‖ ≤
            (L_star ib + 8) / ((N : ℝ) * (c_rep_unit ib / L_star ib)) * 3 := by
          apply mul_le_mul _ hrad_bd (norm_nonneg _) (div_nonneg (by linarith) hden_pos.le)
          exact div_le_div₀ (by linarith) hLmid hden_pos hC_ge_N
        have h2 : (L_star ib + 8) / ((N : ℝ) * (c_rep_unit ib / L_star ib)) * 3 =
            3 * (L_star ib + 8) * L_star ib / (c_rep_unit ib * (N : ℝ)) := by
          have hLne := hL_pos.ne'; have hcne := hc.ne'; have hNne := hNpos.ne'
          field_simp
        exact h1.trans_eq h2
      have ht2 : ‖((-1 / C_rep_N N ib : ℝ) : ℂ) * RC z‖ ≤
          C_R ib * L_star ib / (c_rep_unit ib * (N : ℝ)) := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_neg, abs_one, abs_of_pos hCpos]
        have h1 : 1 / C_rep_N N ib * ‖RC z‖ ≤
            1 / (M_0 N * (c_rep_unit ib / L_star ib)) * (C_R ib * (N : ℝ)) := by
          apply mul_le_mul _ (hRC_bd z hz) (norm_nonneg _) (div_nonneg zero_le_one hMden_pos.le)
          exact div_le_div₀ zero_le_one le_rfl hMden_pos hCge
        have h2 : 1 / (M_0 N * (c_rep_unit ib / L_star ib)) * (C_R ib * (N : ℝ)) =
            C_R ib * L_star ib / (c_rep_unit ib * (N : ℝ)) := by
          dsimp only [M_0]
          have hLne := hL_pos.ne'; have hcne := hc.ne'; have hNne := hNpos.ne'
          field_simp
        exact h1.trans_eq h2
      have hsum_eq : 3 * (L_star ib + 8) * L_star ib / (c_rep_unit ib * (N : ℝ)) +
          C_R ib * L_star ib / (c_rep_unit ib * (N : ℝ)) = C_H ib / (N : ℝ) := by
        dsimp only [C_H]
        have hcne := hc.ne'; have hNne := hNpos.ne'
        field_simp
      exact (norm_add_le _ _).trans ((add_le_add ht1 ht2).trans_eq hsum_eq)
    exact ⟨hCpos, hcrit, H_C, hHC_cd, hHC_real, hHC_bd⟩
  -- Repair cap factories via `holomorphic_repair_cap_rate`
  have hrep1_fac (ib : Fin (m + 1) × Bool) :=
    holomorphic_repair_cap_rate (markFrame_ortho pg ib.1 ib.2 ⟨3, by decide⟩ ⟨1, by omega⟩)
      (a0 ib • (pg.lapDir (markSite ib.1 ib.2 ⟨3, by decide⟩) ⟨1, by omega⟩ -
        pg.lapDir (markSite ib.1 ib.2 ⟨3, by decide⟩) ⟨0, by omega⟩)) hr hδ₀_gpos
  have hrep2_fac (ib : Fin (m + 1) × Bool) :=
    holomorphic_repair_cap_rate (markFrame_ortho pg ib.1 ib.2 ⟨3, by decide⟩ ⟨2, by omega⟩)
      (b0 ib • (pg.lapDir (markSite ib.1 ib.2 ⟨3, by decide⟩) ⟨2, by omega⟩ -
        pg.lapDir (markSite ib.1 ib.2 ⟨3, by decide⟩) ⟨3, by omega⟩)) hr hδ₀_gpos
  choose M0_r1 C_r1 hM0_r1 hCr1_nn hrep1_spec using hrep1_fac
  choose M0_r2 C_r2 hM0_r2 hCr2_nn hrep2_spec using hrep2_fac
  let N_min : ℕ :=
    max N_cap (Finset.univ.sup fun ib : Fin (m + 1) × Bool =>
      Nat.ceil (C_H ib / min (M0_r1 ib) (M0_r2 ib)) + 1)
  have hN_min_ge_cap : N_cap ≤ N_min := le_max_left _ _
  have hN_min_ge1 : 1 ≤ N_min := hN_cap_ge1.trans hN_min_ge_cap
  have hCH_le_M0 (N : ℕ) (hN : N_min ≤ N) (ib : Fin (m + 1) × Bool) :
      C_H ib / (N : ℝ) ≤ M0_r1 ib ∧ C_H ib / (N : ℝ) ≤ M0_r2 ib := by
    have hm_pos : 0 < min (M0_r1 ib) (M0_r2 ib) := lt_min (hM0_r1 ib) (hM0_r2 ib)
    have hN_ge_sup : Nat.ceil (C_H ib / min (M0_r1 ib) (M0_r2 ib)) + 1 ≤ N :=
      ((Finset.le_sup (f := fun x => Nat.ceil (C_H x / min (M0_r1 x) (M0_r2 x)) + 1)
        (Finset.mem_univ ib)).trans (le_max_right _ _)).trans hN
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    have h1 : C_H ib / min (M0_r1 ib) (M0_r2 ib) ≤ (N : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (by omega : Nat.ceil (C_H ib / min (M0_r1 ib) (M0_r2 ib)) ≤ N))
    have hle : C_H ib / (N : ℝ) ≤ min (M0_r1 ib) (M0_r2 ib) := by
      rw [div_le_iff₀ hN_pos]; rw [div_le_iff₀ hm_pos] at h1; linarith
    exact ⟨hle.trans (min_le_left _ _), hle.trans (min_le_right _ _)⟩
  -- Extract repair caps `g_r1 N ib`, `g_r2 N ib` for `N ≥ N_min`
  have hg_r1_ex (N : ℕ) (hN : N_min ≤ N) (ib : Fin (m + 1) × Bool) :=
    let hNc : N_cap ≤ N := hN_min_ge_cap.trans hN
    let hHp := hH_N_props N hNc ib
    let H_C := hHp.2.2.choose
    let hHC := hHp.2.2.choose_spec
    have hMnn : 0 ≤ C_H ib / (N : ℝ) := by
      have hNp : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
      exact div_nonneg (hC_H_pos ib).le hNp.le
    hrep1_spec ib (H_N N hNc ib) H_C (C_H ib / (N : ℝ)) hMnn (hCH_le_M0 N hN ib).1
      hHp.2.1 hHC.1 hHC.2.1 hHC.2.2
  have hg_r2_ex (N : ℕ) (hN : N_min ≤ N) (ib : Fin (m + 1) × Bool) :=
    let hNc : N_cap ≤ N := hN_min_ge_cap.trans hN
    let hHp := hH_N_props N hNc ib
    let H_C := hHp.2.2.choose
    let hHC := hHp.2.2.choose_spec
    have hMnn : 0 ≤ C_H ib / (N : ℝ) := by
      have hNp : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
      exact div_nonneg (hC_H_pos ib).le hNp.le
    hrep2_spec ib (H_N N hNc ib) H_C (C_H ib / (N : ℝ)) hMnn (hCH_le_M0 N hN ib).2
      hHp.2.1 hHC.1 hHC.2.1 hHC.2.2
  -- Assemble the cap family `G N idx` and uniform jet bound `C_jet k`
  let G (N : ℕ) (idx : SpecIdx m) : E m → ℝ :=
    if hN : N_min ≤ N then
      match idx.2 with
      | .inl c =>
        if c.val = 0 then G_ch0 idx.1 (1 / (N : ℝ))
        else if c.val = 3 then G_ch4 idx.1 ((-1 : ℝ) / (N : ℝ))
        else bowl 1
      | .inr false => (hg_r1_ex N hN idx.1).choose
      | .inr true => (hg_r2_ex N hN idx.1).choose
    else bowl 1
  let C_jet (k : ℕ) : ℝ :=
    ∑ ib : Fin (m + 1) × Bool, (C_ch0 ib k + C_ch4 ib k + C_r1 ib k * C_H ib + C_r2 ib k * C_H ib)
  have hC_jet_nn (k : ℕ) : 0 ≤ C_jet k :=
    Finset.sum_nonneg fun ib _ =>
      add_nonneg (add_nonneg (add_nonneg (hC0_nn ib k) (hC4_nn ib k))
        (mul_nonneg (hCr1_nn ib k) (hC_H_pos ib).le))
        (mul_nonneg (hCr2_nn ib k) (hC_H_pos ib).le)
  let C_d : ℕ := C_card + 1
  have hC_d_ge1 : 1 ≤ C_d := by omega
  refine ⟨N_min, C_d, C_jet, G, hN_min_ge1, hC_d_ge1, hC_jet_nn, ?_, ?_⟩
  · -- Cap regularity, outside support, and `O_k(1 / N)` jet bound
    intro N hN idx
    have hNc : N_cap ≤ N := hN_min_ge_cap.trans hN
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    have hterm_le (k : ℕ) (ib : Fin (m + 1) × Bool) :
        C_ch0 ib k + C_ch4 ib k + C_r1 ib k * C_H ib + C_r2 ib k * C_H ib ≤ C_jet k :=
      Finset.single_le_sum (fun x _ =>
        add_nonneg (add_nonneg (add_nonneg (hC0_nn x k) (hC4_nn x k))
          (mul_nonneg (hCr1_nn x k) (hC_H_pos x).le))
          (mul_nonneg (hCr2_nn x k) (hC_H_pos x).le)) (Finset.mem_univ ib)
    dsimp only [G]; rw [dite_eq_left hN]
    rcases idx with ⟨ib, c | t⟩
    · dsimp only
      by_cases hc0 : c.val = 0
      · rw [ite_eq_left hc0]
        have hsp := hG0_spec ib N ((hN_cap_ge0 ib).trans hNc)
        have hax : specAxis pg (ib, .inl c) = pg.lapDir (markSite ib.1 ib.2 ⟨0, by decide⟩) ⟨1, by omega⟩ := by
          unfold specAxis specSiteLap; dsimp only
          have hcm : V3.changeMark c = ⟨0, by decide⟩ := by
            unfold V3.changeMark; rw [dite_eq_left (by omega)]; exact Fin.ext hc0
          rw [hcm]
        refine ⟨hsp.2.2.2.2.1, hG0_out ib _, fun k x hx => ?_⟩
        rw [hax]
        exact (hsp.2.2.2.2.2.2 k x hx).trans (div_le_div_of_nonneg_right
          (by have := hC4_nn ib k; have h1 := mul_nonneg (hCr1_nn ib k) (hC_H_pos ib).le; have h2 := mul_nonneg (hCr2_nn ib k) (hC_H_pos ib).le; linarith [hterm_le k ib]) hN_pos.le)
      · rw [ite_eq_right hc0]
        by_cases hc3 : c.val = 3
        · rw [ite_eq_left hc3]
          have hsp := hG4_spec ib N ((hN_cap_ge4 ib).trans hNc)
          have hax : specAxis pg (ib, .inl c) = pg.lapDir (markSite ib.1 ib.2 ⟨4, by decide⟩) ⟨1, by omega⟩ := by
            unfold specAxis specSiteLap; dsimp only
            have hcm : V3.changeMark c = ⟨4, by decide⟩ := by
              unfold V3.changeMark; rw [dite_eq_right (by omega)]; exact Fin.ext (by dsimp only; omega)
            rw [hcm]
          refine ⟨hsp.2.2.2.2.1, hG4_out ib _, fun k x hx => ?_⟩
          rw [hax]
          exact (hsp.2.2.2.2.2.2 k x hx).trans (div_le_div_of_nonneg_right
            (by have := hC0_nn ib k; have h1 := mul_nonneg (hCr1_nn ib k) (hC_H_pos ib).le; have h2 := mul_nonneg (hCr2_nn ib k) (hC_H_pos ib).le; linarith [hterm_le k ib]) hN_pos.le)
        · rw [ite_eq_right hc3]
          refine ⟨bowl1_strong, fun _ _ => rfl, fun k x _ => ?_⟩
          rw [singleCap_bowl1, dist_self]; exact div_nonneg (hC_jet_nn k) hN_pos.le
    · cases t
      · dsimp only
        have hsp := (hg_r1_ex N hN ib).choose_spec
        have hax : specAxis pg (ib, .inr false) = pg.lapDir (markSite ib.1 ib.2 ⟨3, by decide⟩) ⟨1, by omega⟩ := rfl
        refine ⟨hsp.1, hsp.2.1, fun k x hx => ?_⟩
        rw [hax]
        have h1 := hsp.2.2.2.2.2 k x hx
        rw [show C_r1 ib k * (C_H ib / (N : ℝ)) = (C_r1 ib k * C_H ib) / (N : ℝ) by ring] at h1
        exact h1.trans (div_le_div_of_nonneg_right
          (by have := hC0_nn ib k; have := hC4_nn ib k; have h2 := mul_nonneg (hCr2_nn ib k) (hC_H_pos ib).le; linarith [hterm_le k ib]) hN_pos.le)
      · dsimp only
        have hsp := (hg_r2_ex N hN ib).choose_spec
        have hax : specAxis pg (ib, .inr true) = pg.lapDir (markSite ib.1 ib.2 ⟨3, by decide⟩) ⟨2, by omega⟩ := rfl
        refine ⟨hsp.1, hsp.2.1, fun k x hx => ?_⟩
        rw [hax]
        have h1 := hsp.2.2.2.2.2 k x hx
        rw [show C_r2 ib k * (C_H ib / (N : ℝ)) = (C_r2 ib k * C_H ib) / (N : ℝ) by ring] at h1
        exact h1.trans (div_le_div_of_nonneg_right
          (by have := hC0_nn ib k; have := hC4_nn ib k; have h1 := mul_nonneg (hCr1_nn ib k) (hC_H_pos ib).le; linarith [hterm_le k ib]) hN_pos.le)
  · -- Given glued gauge `F`, build `FlowData1` -> `to_subdivInput` + parity & `C_d * N^2` bound!
    intro N hN F hF_sm hF_round hF_caps
    have hNc : N_cap ≤ N := hN_min_ge_cap.trans hN
    have hN1 : 1 ≤ N := hN_cap_ge1.trans hNc
    have hM0_pos : 0 < M_0 N := by
      dsimp only [M_0]
      have hNp : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
      positivity
    have hcone_unit (v : E m) (hv : inner ℝ v v = 1) : Cone r v v ∧ 0 < height v v := by
      have hh : height v v = 1 := hv
      have hb : base v v = 0 := by unfold base; simp [hh]
      exact ⟨by unfold Cone; rw [hb, hh, norm_zero, abs_one, mul_one]; exact hr.le, by rw [hh]; exact one_pos⟩
    have hl_rep1 (ib : Fin (m + 1) × Bool) :
        let s := markSite ib.1 ib.2 ⟨3, by decide⟩
        V3.sphRep1 (pg.lapDir s ⟨0, by omega⟩) (pg.lapDir s ⟨1, by omega⟩)
          (markFrame pg ib.1 ib.2 ⟨3, by decide⟩ ⟨1, by omega⟩) (a0 ib) (H_N N hNc ib) =
        fun u => V3.sphChart (pg.lapDir s ⟨1, by omega⟩)
          (markFrame pg ib.1 ib.2 ⟨3, by decide⟩ ⟨1, by omega⟩) u +
          H_N N hNc ib u • (a0 ib • (pg.lapDir s ⟨1, by omega⟩ - pg.lapDir s ⟨0, by omega⟩)) := by
      funext u; unfold V3.sphRep1; rw [mul_comm, mul_smul]
    have hl_rep2 (ib : Fin (m + 1) × Bool) :
        let s := markSite ib.1 ib.2 ⟨3, by decide⟩
        V3.sphRep2 (pg.lapDir s ⟨2, by omega⟩) (pg.lapDir s ⟨3, by omega⟩)
          (markFrame pg ib.1 ib.2 ⟨3, by decide⟩ ⟨2, by omega⟩) (b0 ib) (H_N N hNc ib) =
        fun u => V3.sphChart (pg.lapDir s ⟨2, by omega⟩)
          (markFrame pg ib.1 ib.2 ⟨3, by decide⟩ ⟨2, by omega⟩) u +
          H_N N hNc ib u • (b0 ib • (pg.lapDir s ⟨2, by omega⟩ - pg.lapDir s ⟨3, by omega⟩)) := by
      funext u; unfold V3.sphRep2; rw [mul_comm, mul_smul]
    let d : FlowData1 m pg r := {
      hr_pos := hr, hsep := hsep, hmain_out := hmain_out, hlap_out := hlap_out,
      bc := bc, mm := mm, hclear_mm := hclear_mm,
      r_tgt := r_tgt, fl := fl,
      N := N, hN := hN1,
      N_mid := N_mid N, hN_mid_pos := hN_mid_pos N,
      M_0 := M_0 N, hM0_pos := hM0_pos,
      himm_ch0 := fun i b => (hG0_spec (i, b) N ((hN_cap_ge0 (i, b)).trans hNc)).2.1,
      himm_ch4 := fun i b => by
        have := (hG4_spec (i, b) N ((hN_cap_ge4 (i, b)).trans hNc)).2.1
        rwa [show (-1 : ℝ) / (N : ℝ) = -(1 / (N : ℝ)) by ring] at this,
      mr_ch0 := mr_ch0_N N hNc,
      mr_ch4 := mr_ch4_N N hNc,
      mr_idle := mr_idle,
      a0 := a0, b0 := b0, ha0_pos := ha0_pos, hb0_pos := hb0_pos, hrep_bal := hrep_bal,
      mr_mid_dummy := mr_mid_dummy,
      mr_mid := mr_mid_N N,
      H := H_N N hNc,
      hH_crit := fun ib => (hH_N_props N hNc ib).2.1,
      himm_rep1 := fun ib => by dsimp only; rw [hl_rep1 ib]; exact (hg_r1_ex N hN ib).choose_spec.2.2.2.1,
      himm_rep2 := fun ib => by dsimp only; rw [hl_rep2 ib]; exact (hg_r2_ex N hN ib).choose_spec.2.2.2.1,
      U_round := U_round, hU_main := hU_main, hU_lap := hU_lap,
      hU_pflip := hU_pflip, hU_qbend := hU_qbend, hU_dirIn := hU_dirIn, hU_dirOut := hU_dirOut,
      F := F, hF_sm := hF_sm, hF_round := hF_round,
      hF_ch0 := fun i b => by
        have hsp := hG0_spec (i, b) N ((hN_cap_ge0 (i, b)).trans hNc)
        let idx : SpecIdx m := ((i, b), .inl ⟨0, by decide⟩)
        have hax : specAxis pg idx = pg.lapDir (markSite i b ⟨0, by decide⟩) ⟨1, by omega⟩ := by
          unfold specAxis specSiteLap V3.changeMark; simp [idx]
        have hGeq : G N idx = G_ch0 (i, b) (1 / (N : ℝ)) := by dsimp only [G, idx]; rw [dite_eq_left hN]; simp
        have hF_loc := hF_caps idx _ (by rw [hax]; exact hsp.2.2.1) (by rw [hax]; exact hsp.2.2.2.1)
        rw [hax, hGeq] at hF_loc
        exact hsp.2.2.2.2.2.1 F hF_loc,
      hF_ch4 := fun i b => by
        have hsp := hG4_spec (i, b) N ((hN_cap_ge4 (i, b)).trans hNc)
        let idx : SpecIdx m := ((i, b), .inl ⟨3, by decide⟩)
        have hax : specAxis pg idx = pg.lapDir (markSite i b ⟨4, by decide⟩) ⟨1, by omega⟩ := by
          unfold specAxis specSiteLap V3.changeMark; simp [idx]
        have hGeq : G N idx = G_ch4 (i, b) ((-1 : ℝ) / (N : ℝ)) := by dsimp only [G, idx]; rw [dite_eq_left hN]; simp
        have hF_loc := hF_caps idx _ (by rw [hax]; exact hsp.2.2.1) (by rw [hax]; exact hsp.2.2.2.1)
        rw [hax, hGeq] at hF_loc
        have hres := hsp.2.2.2.2.2.1 F hF_loc
        rwa [show (-1 : ℝ) / (N : ℝ) = -(1 / (N : ℝ)) by ring] at hres,
      hF_idle := fun i b a ha0 ha3 ha4 => by
        let c : Fin 6 := if h : a.val < 3 then ⟨a.val, by omega⟩ else ⟨a.val - 1, by omega⟩
        have hcm : V3.changeMark c = a := by
          apply Fin.ext
          unfold V3.changeMark; dsimp only [c]
          by_cases ha3 : a.val < 3
          · simp [ha3]
          · have hlt : ¬ (a.val - 1 < 3) := by omega
            simp [ha3, hlt]; omega
        have hc0 : c.val ≠ 0 := by dsimp only [c]; split_ifs <;> dsimp only <;> omega
        have hc3 : c.val ≠ 3 := by dsimp only [c]; split_ifs <;> dsimp only <;> omega
        let idx : SpecIdx m := ((i, b), .inl c)
        let v := pg.lapDir (m := m) (markSite i b a) ⟨1, by omega⟩
        have hax : specAxis pg idx = v := by unfold specAxis specSiteLap; dsimp only [idx]; rw [hcm]
        have hGeq : G N idx = bowl 1 := by dsimp only [G, idx]; rw [dite_eq_left hN, ite_eq_right hc0, ite_eq_right hc3]
        have hcu := hcone_unit v (V3.left2_norm_sq _)
        have hF_loc := hF_caps idx v (by rw [hax]; exact hcu.1) (by rw [hax]; exact hcu.2)
        rw [hax, hGeq] at hF_loc
        have hv_norm : ‖v‖ = 1 := by
          have hsq : ‖v‖ ^ 2 = 1 := by rw [← real_inner_self_eq_norm_sq]; exact V3.left2_norm_sq _
          rcases sq_eq_one_iff.mp hsq with h | h
          · exact h
          · linarith [norm_nonneg v]
        have hht_pos : ∀ᶠ y in 𝓝 v, 0 < height v y :=
          (height v).continuous.continuousAt.eventually (Ioi_mem_nhds hcu.2)
        exact hF_loc.trans (hht_pos.mono fun y hy => by
          unfold lift
          rw [← abs_of_pos hy, ← cap_eq hv_norm hy.ne' (bowl 1), singleCap_bowl1])
      hF_rep1 := fun ib => by
        let idx : SpecIdx m := (ib, .inr false)
        let v := pg.lapDir (m := m) (markSite ib.1 ib.2 ⟨3, by decide⟩) ⟨1, by omega⟩
        have hax : specAxis pg idx = v := rfl
        have hGeq : G N idx = (hg_r1_ex N hN ib).choose := by dsimp only [G, idx]; rw [dite_eq_left hN]
        have hcu := hcone_unit v (V3.left2_norm_sq _)
        have hF_loc := hF_caps idx v (by rw [hax]; exact hcu.1) (by rw [hax]; exact hcu.2)
        rw [hax, hGeq] at hF_loc
        dsimp only; rw [hl_rep1 ib]
        exact (hg_r1_ex N hN ib).choose_spec.2.2.2.2.1 F hF_loc,
      hF_rep2 := fun ib => by
        let idx : SpecIdx m := (ib, .inr true)
        let v := pg.lapDir (m := m) (markSite ib.1 ib.2 ⟨3, by decide⟩) ⟨2, by omega⟩
        have hax : specAxis pg idx = v := rfl
        have hGeq : G N idx = (hg_r2_ex N hN ib).choose := by dsimp only [G, idx]; rw [dite_eq_left hN]
        have hcu := hcone_unit v (V3.left2_norm_sq _)
        have hF_loc := hF_caps idx v (by rw [hax]; exact hcu.1) (by rw [hax]; exact hcu.2)
        rw [hax, hGeq] at hF_loc
        dsimp only; rw [hl_rep2 ib]
        exact (hg_r2_ex N hN ib).choose_spec.2.2.2.2.1 F hF_loc,
    }
    have hw_eq (t : Fin (m + 1) × Bool × Fin 7) (l : Fin (gridOf m).K) :
        d.w_all t l = w_all_N N t l := by
      unfold FlowData1.w_all FlowData1.w_ch0 FlowData1.w_ch4 FlowData1.chPatch0 FlowData1.chPatch4
      rfl
    have hmr_eq (t : Fin (m + 1) × Bool × Fin 7) :
        d.pi_base.mr t = (pi_base_N N hNc).mr t := by
      dsimp only [FlowData1.pi_base, FlowData1.mkPoly, pi_base_N]
      by_cases h0 : t.2.2.val = 0
      · rw [dite_eq_left h0, dite_eq_left h0]; rfl
      · rw [dite_eq_right h0, dite_eq_right h0]
        by_cases h4 : t.2.2.val = 4
        · rw [dite_eq_left h4, dite_eq_left h4]; rfl
        · rw [dite_eq_right h4, dite_eq_right h4]
          by_cases h3 : t.2.2.val = 3
          · rw [dite_eq_left h3, dite_eq_left h3]; rfl
          · rw [dite_eq_right h3, dite_eq_right h3]; rfl
    have hlen_eq (v : Vert m (flowLapCount N (fun _ => 1))) :
        d.pi_base.lenOf v = (pi_base_N N hNc).lenOf v := by
      unfold PolyInput.lenOf
      cases mainRole v.1 with
      | mark i b a =>
        dsimp only
        change (if v.2.val = flowLapCount N (fun _ => 1) (i, b, a) * (gridOf m).K
            then (d.pi_base.mr (i, b, a)).lenOut else (d.pi_base.mr (i, b, a)).lapEdgeLen v.2.val) = _
        rw [hmr_eq (i, b, a)]; rfl
      | plain =>
        cases mainRole ((gridOf m).mainNext v.1) with
        | mark i b a =>
          exact congrArg MarkRealization.lenIn (hmr_eq (i, b, a))
        | _ => rfl
      | _ => rfl
    have hmom_eq (v : Vert m (flowLapCount N (fun _ => 1))) :
        d.pi_base.momDir v = (pi_base_N N hNc).momDir v := by
      unfold PolyInput.momDir
      cases mainRole v.1 with
      | mark i b a =>
        dsimp only
        change (if v.2.val = flowLapCount N (fun _ => 1) (i, b, a) * (gridOf m).K
            then (d.pi_base.mr (i, b, a)).dirOut else _) = _
        rw [hmr_eq (i, b, a)]; rfl
      | plain =>
        cases mainRole ((gridOf m).mainNext v.1) with
        | mark i b a =>
          exact congrArg MarkRealization.dirIn (hmr_eq (i, b, a))
        | _ => rfl
      | _ => rfl
    have hvel_eq (v : Vert m (flowLapCount N (fun _ => 1))) :
        d.pi_base.velDir v = (pi_base_N N hNc).velDir v := by
      unfold PolyInput.velDir
      cases mainRole v.1 with
      | mark i b a =>
        dsimp only
        change (if v.2.val = flowLapCount N (fun _ => 1) (i, b, a) * (gridOf m).K
            then (d.pi_base.mr (i, b, a)).dirOut
            else d.w_all (i, b, a) ⟨v.2.val % (gridOf m).K, Nat.mod_lt _ hKp⟩) = _
        rw [hmr_eq (i, b, a), hw_eq (i, b, a)]; rfl
      | _ => exact hmom_eq v
    have hpf_eq (v : Vert m (flowLapCount N (fun _ => 1))) (u : U m) :
        d.patchFixed v u = patchFixed_N N hNc v u := by
      have hmom_fn : d.pi_base.momDir = (pi_base_N N hNc).momDir := funext hmom_eq
      unfold FlowData1.patchFixed
      dsimp only [patchFixed_N]
      cases mainRole v.1 with
      | mark i b a =>
        dsimp only
        by_cases hlt : v.2.val < flowLapCount N (fun _ => 1) (i, b, a) * (gridOf m).K
        · rw [ite_eq_left hlt, ite_eq_left hlt]
          by_cases h01 : a.val = 0 ∧ v.2.val % (gridOf m).K = 1
          · rw [ite_eq_left h01, ite_eq_left h01]; rfl
          · rw [ite_eq_right h01, ite_eq_right h01]
            by_cases h41 : a.val = 4 ∧ v.2.val % (gridOf m).K = 1
            · rw [ite_eq_left h41, ite_eq_left h41]; rfl
            · rw [ite_eq_right h41, ite_eq_right h41, hmom_fn]
        · rw [ite_eq_right hlt, ite_eq_right hlt, hmom_fn]
      | _ => dsimp only; rw [hmom_fn]
    have hH_eq_d (ib : Fin (m + 1) × Bool) (y : U m) :
        d.H ib y = (-(d.L_mid_total ib - d.M_0) / d.C_rep ib) * (radial y - 1) +
          (-1 / d.C_rep ib) * d.R_fixed ib ((d.fl ib.1 ib.2).flow (-1) y) := by
      have hRf : d.R_fixed ib ((d.fl ib.1 ib.2).flow (-1) y) =
          R_fixed_N N hNc ib ((fl ib.1 ib.2).flow (-1) y) := by
        unfold FlowData1.R_fixed
        dsimp only [R_fixed_N]
        apply Finset.sum_congr rfl; intro v _
        rw [hlen_eq v, hvel_eq v, hpf_eq v, hpf_eq v]
      rw [hRf]
      rfl
    obtain ⟨S, hScard⟩ := d.to_subdivInput hH_eq_d (fun ib => (hH_N_props N hNc ib).1)
    refine ⟨S, by rw [hScard]; exact card_Vert_parity _, ?_⟩
    rw [hScard]
    have hN_mid_le (ib : Fin (m + 1) × Bool) : N_mid N ib ≤ N ^ 2 := by
      dsimp only [N_mid]
      apply max_le (Nat.one_le_pow 2 N (by omega))
      apply Nat.ceil_le.mpr
      have hL := hL_star_gt1 ib
      have hdiv : (N : ℝ) ^ 2 / L_star ib ≤ (N : ℝ) ^ 2 := div_le_self (sq_nonneg _) hL.le
      simpa [M_0] using hdiv
    have hcard_eq : Fintype.card (Vert m (flowLapCount N (N_mid N))) =
        ∑ p : Fin (gridOf m).P, slotCount (flowLapCount N (N_mid N)) p := by
      rw [Fintype.card_sigma]; simp
    have hslot_le (p : Fin (gridOf m).P) : slotCount (flowLapCount N (N_mid N)) p ≤ 2 * (gridOf m).K * N ^ 2 := by
      have hNsq1 : 1 ≤ N ^ 2 := by
        calc 1 = 1 * 1 := rfl
          _ ≤ N * N := Nat.mul_le_mul hN1 hN1
          _ = N ^ 2 := (sq N).symm
      have hNle : N ≤ N ^ 2 := by
        calc N = N * 1 := (mul_one N).symm
          _ ≤ N * N := Nat.mul_le_mul_left N hN1
          _ = N ^ 2 := (sq N).symm
      have hKNsq : (gridOf m).K ≤ (gridOf m).K * N ^ 2 := Nat.le_mul_of_pos_right _ hNsq1
      have h2KNsq : 2 * (gridOf m).K ≤ 2 * (gridOf m).K * N ^ 2 := Nat.le_mul_of_pos_right _ hNsq1
      unfold slotCount
      cases mainRole p with
      | mark i b a =>
        dsimp only [flowLapCount]
        split_ifs
        · calc N * (gridOf m).K + 1 ≤ N ^ 2 * (gridOf m).K + (gridOf m).K * N ^ 2 :=
                Nat.add_le_add (Nat.mul_le_mul_right _ hNle) (by omega)
            _ = 2 * (gridOf m).K * N ^ 2 := by ring
        · calc N_mid N (i, b) * (gridOf m).K + 1 ≤ N ^ 2 * (gridOf m).K + (gridOf m).K * N ^ 2 :=
                Nat.add_le_add (Nat.mul_le_mul_right _ (hN_mid_le (i, b))) (by omega)
            _ = 2 * (gridOf m).K * N ^ 2 := by ring
        · omega
      | qbend _ _ _ => dsimp only; omega
      | pflip _ => dsimp only; omega
      | sw _ _ => dsimp only; omega
      | plain => dsimp only; omega
    calc Fintype.card (Vert m (flowLapCount N (N_mid N)))
        = ∑ p : Fin (gridOf m).P, slotCount (flowLapCount N (N_mid N)) p := hcard_eq
      _ ≤ ∑ _p : Fin (gridOf m).P, (2 * (gridOf m).K * N ^ 2) := Finset.sum_le_sum fun p _ => hslot_le p
      _ = C_card * N ^ 2 := by simp [C_card, mul_assoc]
      _ ≤ C_d * N ^ 2 := Nat.mul_le_mul_right _ (by omega)

end Copy1Package

end MinkowskiBilliard.V4.Copy1
