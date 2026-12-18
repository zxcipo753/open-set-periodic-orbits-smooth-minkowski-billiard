module

public import MinkowskiBilliardLean.V4.DualStages
public import MinkowskiBilliardLean.V4.Theorem1Helpers
public import Mathlib.Analysis.Real.Pi.Bounds

/-! Copy 1 (`V4.Dual`, dual-parity `ν = m + 1`, `card Vert % 2 = (m + 1) % 2`)
    assembly infrastructure:
    1. Cleared gap chord support at `s_clear1 = 17 * (m + 1)` and `MarkMargin.shrink`.
    2. Vertex partition (`isFixedMain`, `fixedBlockOf`) aligned with `S0f`, `Smf`, `Smt`.
    3. Modular `FlowData1` assembly proving `realized`, `on_walls`, `const_action`,
       the 3 local-action directional derivative vanishings (`S0f`, `Smf`, `Smt`),
       and `FlowData1.to_subdivInput : SubdivInput m d.F`. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function Metric
open scoped ContDiff
namespace MinkowskiBilliard.V4.Copy1

open Real Circular Caps Assembly V4 V4.Dual V4.T1

section Helpers

variable {m : ℕ}

/-- If `f =ᶠ[𝓝 x] g` and `g` is constant along the line `x + t • h`, then `fderiv ℝ f x h = 0`
    (even without proving `DifferentiableAt ℝ f x`). -/
theorem fderiv_eq_zero_of_const_along {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {f g : X → ℝ} {x h : X}
    (heq : f =ᶠ[𝓝 x] g) (hconst : ∀ t : ℝ, g (x + t • h) = g x) :
    fderiv ℝ f x h = 0 := by
  by_cases hd : DifferentiableAt ℝ f x
  · have hline : HasDerivAt (fun t : ℝ => x + t • h) h 0 := by
      have h0 : HasDerivAt (fun t : ℝ => t • h) ((1 : ℝ) • h) 0 := (hasDerivAt_id' (0 : ℝ)).smul_const h
      rw [one_smul] at h0; exact h0.const_add x
    have hcomp : HasDerivAt (fun t : ℝ => f (x + t • h)) (fderiv ℝ f x h) 0 := by
      have h1 : HasFDerivAt f (fderiv ℝ f x) (x + (0 : ℝ) • h) := by
        rw [zero_smul, add_zero]; exact hd.hasFDerivAt
      exact h1.comp_hasDerivAt 0 hline
    have hcont : Tendsto (fun t : ℝ => x + t • h) (𝓝 (0 : ℝ)) (𝓝 x) := by
      have hc : Continuous (fun t : ℝ => x + t • h) := continuous_const.add (continuous_id.smul continuous_const)
      simpa using hc.tendsto 0
    have hfev : (fun t : ℝ => f (x + t • h)) =ᶠ[𝓝 (0 : ℝ)] fun _ => g x :=
      (hcont.eventually heq).mono fun t ht => by dsimp only at ht ⊢; rw [ht, hconst t]
    have h0 : HasDerivAt (fun t : ℝ => f (x + t • h)) 0 0 :=
      (hasDerivAt_const (0 : ℝ) (g x)).congr_of_eventuallyEq hfev
    exact hcomp.unique h0
  · rw [fderiv_zero_of_not_differentiableAt hd, zero_apply]

theorem critical_radial_sub_one : Critical (fun u : U m => radial u - 1) where
  zero := by simp
  smooth := (radial_near (m := m)).mono fun _ hu => hu.1.sub contDiffAt_const
  deriv := by
    have hd : HasFDerivAt (fun u : U m => radial u - 1) (fderiv ℝ (radial (m := m)) 0) 0 := by
      simpa using ((radial_near (m := m)).self_of_nhds.1.differentiableAt (by simp)).hasFDerivAt.sub_const 1
    rw [hd.fderiv, V3.fderiv_radial_zero]

theorem critical_comp_regular {f : U m → ℝ} {g : U m → U m}
    (hf : Critical f) (hg : Regular g) : Critical (f ∘ g) where
  zero := by simp [hg.zero, hf.zero]
  smooth := by
    filter_upwards [hg.smooth, hg.limit.eventually hf.smooth] with u hgu hfu
    exact hfu.comp u hgu
  deriv := by
    have h1 : DifferentiableAt ℝ f (g 0) := by
      rw [hg.zero]; exact hf.smooth.self_of_nhds.differentiableAt (by simp)
    have h2 : DifferentiableAt ℝ g 0 := hg.diff
    rw [fderiv_comp _ h1 h2, hg.zero, hf.deriv, ContinuousLinearMap.zero_comp]

theorem critical_inner_immersed {q n : U m → E m}
    (hs : ∀ᶠ u in 𝓝 0, ContDiffAt ℝ ∞ q u) (himm : Immersed q n) :
    Critical (fun u => inner ℝ (n 0) (q u) - inner ℝ (n 0) (q 0)) where
  zero := sub_self _
  smooth := hs.mono fun u hu => ((innerSL ℝ (n 0)).contDiff.contDiffAt.comp u hu).sub contDiffAt_const
  deriv := by
    have hq : DifferentiableAt ℝ q 0 := hs.self_of_nhds.differentiableAt (by simp)
    have hd : HasFDerivAt (fun u => inner ℝ (n 0) (q u) - inner ℝ (n 0) (q 0))
        ((innerSL ℝ (n 0)).comp (fderiv ℝ q 0)) 0 := by
      simpa using ((innerSL ℝ (n 0)).hasFDerivAt.comp 0 hq.hasFDerivAt).sub_const (inner ℝ (n 0) (q 0))
    rw [hd.fderiv]
    ext a
    simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply, zero_apply]
    have hh := (himm.near.self_of_nhds.2 (n 0)).mpr ⟨1, by rw [one_smul]⟩ a
    rw [form_deriv hq, innerSL_apply_apply, real_inner_comm] at hh
    exact hh

theorem critical_finset_sum {ι : Type*} (s : Finset ι) (c : ι → ℝ) (f : ι → U m → ℝ)
    (hf : ∀ i ∈ s, Critical (f i)) :
    Critical (fun u => ∑ i ∈ s, c i * f i u) where
  zero := Finset.sum_eq_zero fun i hi => by rw [(hf i hi).zero, mul_zero]
  smooth := by
    have hall : ∀ᶠ u in 𝓝 (0 : U m), ∀ i ∈ s, ContDiffAt ℝ ∞ (f i) u := by
      classical
      induction s using Finset.induction_on with
      | empty => exact Eventually.of_forall fun _ _ h => (Finset.notMem_empty _ h).elim
      | insert a t _ ih =>
        have ha : ∀ᶠ u in 𝓝 (0 : U m), ContDiffAt ℝ ∞ (f a) u := (hf a (Finset.mem_insert_self _ _)).smooth
        have ht : ∀ᶠ u in 𝓝 (0 : U m), ∀ i ∈ t, ContDiffAt ℝ ∞ (f i) u :=
          ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
        filter_upwards [ha, ht] with u hua hut i hi
        rcases Finset.mem_insert.mp hi with rfl | hit
        · exact hua
        · exact hut i hit
    filter_upwards [hall] with u hu
    exact ContDiffAt.sum fun i hi => contDiffAt_const.mul (hu i hi)
  deriv := by
    have hterm (i : ι) (hi : i ∈ s) : HasFDerivAt (fun u => c i * f i u) (0 : U m →L[ℝ] ℝ) 0 := by
      have hd := ((hf i hi).smooth.self_of_nhds.differentiableAt (by simp)).hasFDerivAt.const_mul (c i)
      rw [(hf i hi).deriv, smul_zero] at hd
      exact hd
    simpa only [Finset.sum_const_zero] using (HasFDerivAt.fun_sum (u := s) hterm).fderiv

theorem regular_of_flow {i : Fin m} {scR : U m → ℝ} {r_tgt : ℝ}
    (fl : ScaleFlowData (m := m) i scR r_tgt) {τ : ℝ} (hτ : τ ∈ Icc (-1 : ℝ) 1) :
    Regular (fl.flow τ) where
  zero := fl.hflow_zero_pt τ hτ
  smooth := by
    filter_upwards [Metric.ball_mem_nhds (0 : U m) fl.hδ_pos] with u hu
    exact (fl.hflow_cd τ hτ u hu).comp u (contDiffAt_const.prodMk contDiffAt_id)
  ker := by
    have hτ' : -τ ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [hτ.2], by linarith [hτ.1]⟩
    have hsm1 : ContDiffAt ℝ ∞ (fl.flow τ) 0 :=
      (fl.hflow_cd τ hτ 0 (mem_ball_self fl.hδ_pos)).comp 0 (contDiffAt_const.prodMk contDiffAt_id)
    have hsm2 : ContDiffAt ℝ ∞ (fl.flow (-τ)) 0 :=
      (fl.hflow_cd (-τ) hτ' 0 (mem_ball_self fl.hδ_pos)).comp 0 (contDiffAt_const.prodMk contDiffAt_id)
    have hcomp_id : (fl.flow (-τ) ∘ fl.flow τ) =ᶠ[𝓝 (0 : U m)] id := by
      filter_upwards [Metric.ball_mem_nhds (0 : U m) fl.hδ_pos] with u hu
      have hadd := fl.hflow_add (-τ) hτ' τ hτ (by simp) u hu
      simpa only [Function.comp_apply, id_eq, neg_add_cancel, fl.hflow_0 u hu] using hadd
    have hd1 : DifferentiableAt ℝ (fl.flow τ) 0 := hsm1.differentiableAt (by simp)
    have hd2 : DifferentiableAt ℝ (fl.flow (-τ)) 0 := hsm2.differentiableAt (by simp)
    have hleft : (fderiv ℝ (fl.flow (-τ)) 0).comp (fderiv ℝ (fl.flow τ) 0) = ContinuousLinearMap.id ℝ (U m) := by
      have h1 : fderiv ℝ (fl.flow (-τ) ∘ fl.flow τ) 0 = ContinuousLinearMap.id ℝ (U m) := by
        rw [hcomp_id.fderiv_eq, fderiv_id]
      rw [← h1, fderiv_comp 0 (by rwa [fl.hflow_zero_pt τ hτ]) hd1, fl.hflow_zero_pt τ hτ]
    intro x hx
    have h2 := congrArg (fun L : U m →L[ℝ] U m => L x) hleft
    simp only [ContinuousLinearMap.comp_apply, hx, map_zero, ContinuousLinearMap.id_apply] at h2
    exact h2.symm

end Helpers

/-! ### Section 1: Cleared Gap Chord Support (`s_clear1 = 17 * (m + 1)`) & `MarkMargin.shrink` -/

section GapSupport1

variable {m : ℕ} [NeZero m]

def s_clear1 (m : ℕ) : Fin (gridOf m).B :=
  ⟨17 * (m + 1), by change 17 * (m + 1) < 17 * (m + 1) + 2; omega⟩

def p1_clear1 (m : ℕ) : Fin (gridOf m).P := (gridOf m).gapLeft (s_clear1 m)
def p2_clear1 (m : ℕ) : Fin (gridOf m).P := (gridOf m).gapRight (s_clear1 m)
def p0_clear1 (m : ℕ) : Fin (gridOf m).P := (gridOf m).mainPrev (p1_clear1 m)
def p3_clear1 (m : ℕ) : Fin (gridOf m).P := (gridOf m).mainNext (p2_clear1 m)

omit [NeZero m] in
theorem clear1_vals :
    (p1_clear1 m).val = 17 * (m + 1) * (gridOf m).M + 4 * (gridOf m).L ∧
    (p2_clear1 m).val = 17 * (m + 1) * (gridOf m).M + 4 * (gridOf m).L + 1 ∧
    (p0_clear1 m).val = 17 * (m + 1) * (gridOf m).M + 4 * (gridOf m).L - 1 ∧
    (p3_clear1 m).val = 17 * (m + 1) * (gridOf m).M + 4 * (gridOf m).L + 2 := by
  have hM := (gridOf m).M_eq
  have hL := (gridOf m).L_ge
  have hBM := (gridOf m).P_sub_two_ge_BM
  have hB : (gridOf m).B = 17 * (m + 1) + 2 := rfl
  have hp1 : (p1_clear1 m).val = 17 * (m + 1) * (gridOf m).M + 4 * (gridOf m).L := by
    unfold p1_clear1 V3.GridParams.gapLeft V3.GridParams.gapJ s_clear1; dsimp only; omega
  have hp2 : (p2_clear1 m).val = 17 * (m + 1) * (gridOf m).M + 4 * (gridOf m).L + 1 := by
    unfold p2_clear1 V3.GridParams.gapRight; dsimp only
    have : (gridOf m).gapJ (s_clear1 m) = 17 * (m + 1) * (gridOf m).M + 4 * (gridOf m).L := hp1
    omega
  have hp0 : (p0_clear1 m).val = 17 * (m + 1) * (gridOf m).M + 4 * (gridOf m).L - 1 := by
    unfold p0_clear1; rw [(gridOf m).mainPrev_val_pos (by omega), hp1]
  have hp3 : (p3_clear1 m).val = 17 * (m + 1) * (gridOf m).M + 4 * (gridOf m).L + 2 := by
    unfold p3_clear1
    have hlt : (p2_clear1 m).val + 1 < (gridOf m).P := by
      have : (17 * (m + 1) + 1) * (gridOf m).M ≤ (gridOf m).B * (gridOf m).M :=
        Nat.mul_le_mul_right _ (by omega)
      rw [add_mul, one_mul] at this; omega
    rw [(gridOf m).mainNext_val_lt hlt, hp2]
  exact ⟨hp1, hp2, hp0, hp3⟩

omit [NeZero m] in
theorem mainRole_clear1 :
    mainRole (p0_clear1 m) = .plain ∧
    mainRole (p1_clear1 m) = .plain ∧
    mainRole (p2_clear1 m) = .plain ∧
    mainRole (p3_clear1 m) = .plain := by
  have hM := (gridOf m).M_eq
  have hL := (gridOf m).L_ge
  have hMp : 0 < (gridOf m).M := by omega
  obtain ⟨hp1, hp2, hp0, hp3⟩ := clear1_vals (m := m)
  have hdiv_plain (p : Fin (gridOf m).P) (h : p.val / (gridOf m).M = 17 * (m + 1)) : mainRole p = .plain := by
    unfold mainRole mainRoleAux
    rw [h]
    have hltB : 17 * (m + 1) < (gridOf m).B := by change 17 * (m + 1) < 17 * (m + 1) + 2; omega
    rw [dite_eq_left hltB]
    split_ifs <;> try rfl
    · omega
    · omega
    · omega
  refine ⟨hdiv_plain _ ?_, hdiv_plain _ ?_, hdiv_plain _ ?_, hdiv_plain _ ?_⟩
  · rw [hp0, show 17 * (m + 1) * (gridOf m).M + 4 * (gridOf m).L - 1 =
        (4 * (gridOf m).L - 1) + 17 * (m + 1) * (gridOf m).M by omega,
        Nat.add_mul_div_right _ _ hMp, Nat.div_eq_of_lt (by omega), zero_add]
  · rw [hp1, add_comm, Nat.add_mul_div_right _ _ hMp, Nat.div_eq_of_lt (by omega), zero_add]
  · rw [hp2, add_assoc, add_comm, Nat.add_mul_div_right _ _ hMp, Nat.div_eq_of_lt (by omega), zero_add]
  · rw [hp3, add_assoc, add_comm, Nat.add_mul_div_right _ _ hMp, Nat.div_eq_of_lt (by omega), zero_add]

theorem activeSlot_p1_clear1 : activeSlot (p1_clear1 m) = ⟨0, NeZero.pos m⟩ := by
  have hM := (gridOf m).M_eq
  have hL := (gridOf m).L_ge
  have hMp : 0 < (gridOf m).M := by omega
  obtain ⟨hp1, _, _, _⟩ := clear1_vals (m := m)
  unfold activeSlot activeSlotAux
  have hdiv : (p1_clear1 m).val / (17 * (gridOf m).M) = m + 1 := by
    rw [hp1, show 17 * (m + 1) * (gridOf m).M + 4 * (gridOf m).L =
        4 * (gridOf m).L + (m + 1) * (17 * (gridOf m).M) by ring,
        Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt (by omega), zero_add]
  rw [hdiv, dite_eq_right (by omega)]

/-- Every `pFlipMid` for `0 < θ < π / 8` stays within `L` of `A`. -/
private theorem pFlipMid_dist_le {A : E m} {α L θ : ℝ}
    (hL : 0 ≤ L) (hθ0 : 0 < θ) (hθlt : θ < π / 8) :
    ‖V3.pFlipMid A α L θ - A‖ ≤ L := by
  have hcos_gt : (1 / 2 : ℝ) < cos θ := by
    rw [← Real.cos_pi_div_three]
    exact Real.strictAntiOn_cos ⟨hθ0.le, by linarith [pi_pos]⟩ ⟨by positivity, by linarith [pi_pos]⟩ (by linarith [pi_pos])
  have hndir : ‖V3.dir2 (m := m) (α - θ)‖ = 1 := by
    have hsq : ‖V3.dir2 (m := m) (α - θ)‖ ^ 2 = 1 := by rw [← real_inner_self_eq_norm_sq, V3.dir2_norm_sq]
    nlinarith [norm_nonneg (V3.dir2 (m := m) (α - θ))]
  unfold V3.pFlipMid V3.pFlipLen
  rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, hndir, mul_one,
      abs_of_nonneg (div_nonneg hL (by positivity)), div_le_iff₀ (by positivity)]
  nlinarith

/-- Every `qBendPt` for `0 < θ < π / 8` stays within `10 * L` of `A`. -/
private theorem qBendPt_dist_le {A : E m} {α L θ s : ℝ} {w : E m}
    (hL : 0 ≤ L) (hθ0 : 0 < θ) (hθlt : θ < π / 8)
    (hs : s ^ 2 = 1) (hw : inner ℝ w w = 1) (hwe0 : inner ℝ w V3.e0 = 0) (hwe1 : inner ℝ w V3.e1 = 0) :
    ∀ k : Fin 7, ‖V3.qBendPt A α L θ s w k - A‖ ≤ 10 * L := by
  intro k
  have hcos_gt : (1 / 2 : ℝ) < cos θ := by
    rw [← Real.cos_pi_div_three]
    exact Real.strictAntiOn_cos ⟨hθ0.le, by linarith [pi_pos]⟩ ⟨by positivity, by linarith [pi_pos]⟩ (by linarith [pi_pos])
  have hcos_pos : 0 < cos θ := by linarith
  have hdblZ_le : V3.dblZ θ ≤ 0 := by
    unfold V3.dblZ V3.dblK
    have hsin_nn : 0 ≤ sin θ := (sin_pos_of_pos_of_lt_pi hθ0 (by linarith [pi_pos])).le
    have hden_pos : 0 < 1 + sin θ ^ 2 := by positivity
    have hsq2 : (1 : ℝ) < √2 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have hnum : cos θ - √2 ≤ 0 := by linarith [Real.cos_le_one θ]
    exact mul_nonpos_of_nonneg_of_nonpos hsin_nn (div_nonpos_of_nonpos_of_nonneg hnum hden_pos.le)
  have hdblX_ge : cos θ ≤ V3.dblX θ := by
    unfold V3.dblX
    have hsin_nn : 0 ≤ sin θ := (sin_pos_of_pos_of_lt_pi hθ0 (by linarith [pi_pos])).le
    nlinarith
  have hcos3 : 0 < cos (3 * θ) := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith [pi_pos]⟩
  have hcos2 : 0 < cos (2 * θ) := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith [pi_pos]⟩
  have hqs_ge : (2 : ℝ) < V3.qScale θ := by
    unfold V3.qScale
    have h1 : 0 < 2 * V3.dblX θ * cos (2 * θ) := by nlinarith
    linarith
  have hnqDir (j : Fin 7) : ‖V3.qDir α θ s w j‖ = 1 := by
    have hsq : ‖V3.qDir α θ s w j‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq]
      fin_cases j
      · exact V3.dir2_norm_sq _
      · exact V3.dblC_norm_sq hs hw hwe0 hwe1
      · exact V3.dir2_norm_sq _
      · exact V3.dblC_norm_sq (by nlinarith) hw hwe0 hwe1
      · exact V3.dir2_norm_sq _
      · exact V3.dblC_norm_sq hs hw hwe0 hwe1
      · exact V3.dir2_norm_sq _
    nlinarith [norm_nonneg (V3.qDir α θ s w j)]
  have hqw (j : Fin 7) : 0 ≤ V3.qWeight j ∧ V3.qWeight j ≤ 2 := by
    fin_cases j <;> norm_num [V3.qWeight]
  unfold V3.qBendPt
  rw [add_sub_cancel_left]
  calc ‖∑ j : Fin 7, if j.val < k.val then V3.qBendLen L θ j • V3.qDir α θ s w j else 0‖
      ≤ ∑ j : Fin 7, ‖if j.val < k.val then V3.qBendLen L θ j • V3.qDir α θ s w j else 0‖ := norm_sum_le _ _
    _ ≤ ∑ _j : Fin 7, L := Finset.sum_le_sum fun j _ => by
        split_ifs
        · rw [norm_smul, Real.norm_eq_abs, hnqDir j, mul_one]
          unfold V3.qBendLen
          rw [abs_of_nonneg (div_nonneg (mul_nonneg hL (hqw j).1) (by linarith)), div_le_iff₀ (by linarith)]
          nlinarith [(hqw j).2]
        · rw [norm_zero]; exact hL
    _ = 7 * L := by simp
    _ ≤ 10 * L := by linarith

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
/-- Shared tilted-tangent to cleared-gap chord support for any bend anchor `a` at gap `s ≠ s_clear1`. -/
private theorem gap_bend_support1 {pg : V3.PerturbedGrid (gridOf m)} {r : ℝ} (bc : BendChoice pg r)
    (a : Anchor m) (s : Fin (gridOf m).B) (hs_ne : s ≠ s_clear1 m)
    (hnot1 : ¬ anchorAtMain (p1_clear1 m) a) (hnot2 : ¬ anchorAtMain (p2_clear1 m) a)
    (hdist : ‖anchorPt pg bc.θ a - pg.mainPt ((gridOf m).gapLeft s)‖ ≤ 20 * ((gridOf m).K : ℝ) * (gridOf m).unit) :
    inner ℝ (pg.gapNormal (m := m) (s_clear1 m)) (anchorPt pg bc.θ a - pg.mainPt (p2_clear1 m)) < 0 := by
  let sc := s_clear1 m
  let p0 := p0_clear1 m
  let p1 := p1_clear1 m
  let p2 := p2_clear1 m
  let p3 := p3_clear1 m
  let ps := (gridOf m).gapLeft s
  have hM := (gridOf m).M_eq; have hL := (gridOf m).L_ge; have hP := (gridOf m).P_gt; have hP_ge := (gridOf m).P_ge
  have hK_ge := (gridOf m).K_ge
  have hK_eq : ((gridOf m).K : ℝ) = ((gridOf m).P : ℝ) + 1 := by unfold V3.GridParams.K; push_cast; ring
  have hPK : ((gridOf m).P : ℝ) * ((gridOf m).K : ℝ) * (gridOf m).unit = 2 * π := pg.PK_unit
  have hKunit_pos : (0 : ℝ) < ((gridOf m).K : ℝ) * (gridOf m).unit :=
    mul_pos (by exact_mod_cast (by omega : 0 < (gridOf m).K)) (gridOf m).unit_pos
  have hKunit_lt : ((gridOf m).K : ℝ) * (gridOf m).unit < π / 50 := by
    have hP100 : (100 : ℝ) < ((gridOf m).P : ℝ) := by exact_mod_cast (by omega : 100 < (gridOf m).P)
    have h1 : 100 * (((gridOf m).K : ℝ) * (gridOf m).unit) < ((gridOf m).P : ℝ) * (((gridOf m).K : ℝ) * (gridOf m).unit) :=
      mul_lt_mul_of_pos_right hP100 hKunit_pos
    linarith [hPK]
  obtain ⟨hp1_val, hp2_val, hp0_val, hp3_val⟩ := clear1_vals (m := m)
  have hplain := mainRole_clear1 (m := m)
  have hlt0 : p0.val + 1 < (gridOf m).P := by have := p2.isLt; change (p0_clear1 m).val + 1 < _; omega
  have hlt1 : p1.val + 1 < (gridOf m).P := by have := p2.isLt; change (p1_clear1 m).val + 1 < _; omega
  have hlt2 : p2.val + 1 < (gridOf m).P := by have := p3.isLt; change (p2_clear1 m).val + 1 < _; omega
  have hmn0 : (gridOf m).mainNext p0 = p1 := by
    apply Fin.ext; rw [(gridOf m).mainNext_val_lt hlt0]; change (p0_clear1 m).val + 1 = (p1_clear1 m).val; omega
  have hmn1 : (gridOf m).mainNext p1 = p2 := by
    apply Fin.ext; rw [(gridOf m).mainNext_val_lt hlt1]; change (p1_clear1 m).val + 1 = (p2_clear1 m).val; omega
  have hmn2 : (gridOf m).mainNext p2 = p3 := rfl
  let α₀ : ℝ := (pg.mainAng p0 + pg.mainAng p1) / 2
  let α₁ : ℝ := (pg.mainAng p1 + pg.mainAng p2) / 2
  let α₂ : ℝ := (pg.mainAng p2 + pg.mainAng p3) / 2
  have hgn : pg.gapNormal (m := m) sc = V3.dir2 α₁ := rfl
  have horth_chord : inner ℝ (pg.gapNormal (m := m) sc) (pg.mainPt p2 - pg.mainPt p1) = 0 := by
    change inner ℝ (pg.gapNormal (m := m) sc) (pg.mainPt ((gridOf m).gapRight sc) - pg.mainPt ((gridOf m).gapLeft sc)) = 0
    unfold V3.PerturbedGrid.gapNormal V3.PerturbedGrid.mainPt
    rw [V3.chord_dir, inner_smul_right, V3.dir2_left2, sub_self, sin_zero, mul_zero]
  have hsub_eq (x : E m) :
      inner ℝ (pg.gapNormal (m := m) sc) (x - pg.mainPt p2) =
      inner ℝ (pg.gapNormal (m := m) sc) (x - pg.mainPt p1) := by
    have : x - pg.mainPt p2 = (x - pg.mainPt p1) - (pg.mainPt p2 - pg.mainPt p1) := by abel
    rw [this, inner_sub_right, horth_chord, sub_zero]
  have hdir0 : pg.mainDir (m := m) p0 = V3.left2 α₀ := by unfold V3.PerturbedGrid.mainDir; rw [ite_eq_left hlt0, hmn0]
  have hdir1 : pg.mainDir (m := m) p1 = V3.left2 α₁ := by unfold V3.PerturbedGrid.mainDir; rw [ite_eq_left hlt1, hmn1]
  have hdir2 : pg.mainDir (m := m) p2 = V3.left2 α₂ := by unfold V3.PerturbedGrid.mainDir; rw [ite_eq_left hlt2, hmn2]
  have hstep_bd (q : Fin (gridOf m).P) (hq : q.val + 1 < (gridOf m).P) :
      0 < pg.mainAng ((gridOf m).mainNext q) - pg.mainAng q ∧
      pg.mainAng ((gridOf m).mainNext q) - pg.mainAng q < 2 * ((gridOf m).K : ℝ) * (gridOf m).unit := by
    have hsb := pg.mainStepAng_bounds q
    have hse := pg.mainStepAng_eq q
    have heq : pg.mainStepAng q = pg.mainAng ((gridOf m).mainNext q) - pg.mainAng q := by
      unfold V3.PerturbedGrid.mainStepAng; rw [ite_eq_left hq]
    rw [← heq]
    refine ⟨hsb.1, ?_⟩
    rw [hse]; unfold V3.GridParams.mainArc
    have h1 := abs_le.mp ((gridOf m).mainOff_abs_le ((gridOf m).mainNext q).val)
    have h2 := abs_le.mp ((gridOf m).mainOff_abs_le q.val)
    have hBM0 : 0 ≤ ((gridOf m).B : ℝ) * ((gridOf m).M : ℝ) := by positivity
    have hHlt : 2 * (gridOf m).H < ((gridOf m).K : ℝ) := by linarith [(gridOf m).P_gt, hK_eq]
    have : ((gridOf m).K : ℝ) + (gridOf m).mainOff ((gridOf m).mainNext q).val - (gridOf m).mainOff q.val < 2 * ((gridOf m).K : ℝ) := by linarith
    have := mul_lt_mul_of_pos_right this (gridOf m).unit_pos
    linarith
  have hs0 := hstep_bd p0 hlt0; rw [hmn0] at hs0
  have hs1 := hstep_bd p1 hlt1; rw [hmn1] at hs1
  have hs2 := hstep_bd p2 hlt2; rw [hmn2] at hs2
  have hθ1_0 : 0 < (α₁ - α₀) / 2 := by dsimp only [α₀, α₁]; linarith
  have hθ1_lt : (α₁ - α₀) / 2 < π / 2 := by dsimp only [α₀, α₁]; linarith [pi_pos]
  have hθ2_0 : 0 < (α₂ - α₁) / 2 := by dsimp only [α₁, α₂]; linarith
  have hθ2_lt : (α₂ - α₁) / 2 < π / 2 := by dsimp only [α₁, α₂]; linarith [pi_pos]
  have hdiff_left (a b : ℝ) : V3.left2 (m := m) a - V3.left2 b =
      (2 * sin ((b - a) / 2)) • V3.dir2 ((a + b) / 2) := by
    have h := V3.turn_normal (m := m) ((a + b) / 2) (b - a) (b - a)
    simpa only [show (a + b) / 2 - (b - a) / 2 = a by ring,
                show (a + b) / 2 + (b - a) / 2 = b by ring,
                show (b - a + (b - a)) / 4 = (b - a) / 2 by ring,
                sub_self, zero_div, add_zero] using h
  have hang_small (q : Fin (gridOf m).P) (hq : q.val < (gridOf m).B * (gridOf m).M) :
      0 ≤ pg.mainAng q ∧ pg.mainAng q < π / 25 := by
    have hqR : (q.val : ℝ) ≤ ((gridOf m).B : ℝ) * ((gridOf m).M : ℝ) := by exact_mod_cast hq.le
    have hKpos : (102 : ℝ) ≤ ((gridOf m).K : ℝ) := by exact_mod_cast hK_ge
    have hBM0 : 0 ≤ ((gridOf m).B : ℝ) * ((gridOf m).M : ℝ) := by positivity
    have hHlt : (gridOf m).H < ((gridOf m).K : ℝ) := by linarith [(gridOf m).P_gt, hK_eq]
    have hoff := abs_le.mp ((gridOf m).mainOff_abs_le q.val)
    unfold V3.PerturbedGrid.mainAng V3.GridParams.mainRaw
    constructor
    · apply mul_nonneg _ (gridOf m).unit_pos.le
      rcases Nat.eq_zero_or_pos q.val with h0 | h1'
      · rw [h0, (gridOf m).mainOff_zero_at_zero]; simp
      · have hq1 : (1 : ℝ) ≤ (q.val : ℝ) := by exact_mod_cast h1'
        have : ((gridOf m).K : ℝ) ≤ (q.val : ℝ) * ((gridOf m).K : ℝ) := le_mul_of_one_le_left (by positivity) hq1
        linarith [hoff.1]
    · have h1 : ((q.val : ℝ) * ((gridOf m).K : ℝ) + (gridOf m).mainOff q.val) <
          ((gridOf m).P : ℝ) * ((gridOf m).K : ℝ) / 50 := by
        have hqK : (q.val : ℝ) * ((gridOf m).K : ℝ) ≤ ((gridOf m).B : ℝ) * ((gridOf m).M : ℝ) * ((gridOf m).K : ℝ) :=
          mul_le_mul_of_nonneg_right hqR (by positivity)
        have hP1 : 100 * ((gridOf m).H + ((gridOf m).B : ℝ) * ((gridOf m).M : ℝ)) * ((gridOf m).K : ℝ) <
            ((gridOf m).P : ℝ) * ((gridOf m).K : ℝ) := mul_lt_mul_of_pos_right (gridOf m).P_gt (by positivity)
        have hP1' : 100 * ((gridOf m).H * ((gridOf m).K : ℝ)) +
            100 * (((gridOf m).B : ℝ) * ((gridOf m).M : ℝ) * ((gridOf m).K : ℝ)) <
            ((gridOf m).P : ℝ) * ((gridOf m).K : ℝ) := by
          have heq : 100 * ((gridOf m).H + ((gridOf m).B : ℝ) * ((gridOf m).M : ℝ)) * ((gridOf m).K : ℝ) =
              100 * ((gridOf m).H * ((gridOf m).K : ℝ)) +
                100 * (((gridOf m).B : ℝ) * ((gridOf m).M : ℝ) * ((gridOf m).K : ℝ)) := by ring
          rwa [← heq]
        have hHpos := (gridOf m).H_pos
        have hHle : (gridOf m).H ≤ (gridOf m).H * ((gridOf m).K : ℝ) :=
          le_mul_of_one_le_right hHpos.le (by linarith)
        have hPK_pos : 0 < ((gridOf m).P : ℝ) * ((gridOf m).K : ℝ) := by positivity
        linarith [hoff.2]
      have h2 := mul_lt_mul_of_pos_right h1 (gridOf m).unit_pos
      linarith [hPK]
  have hps_ltBM : ps.val < (gridOf m).B * (gridOf m).M := by
    have h1 : (s.val + 1) * (gridOf m).M ≤ (gridOf m).B * (gridOf m).M := Nat.mul_le_mul_right _ s.isLt
    have h2 : (gridOf m).gapJ s = s.val * (gridOf m).M + 4 * (gridOf m).L := by unfold V3.GridParams.gapJ; omega
    change (gridOf m).gapJ s < _; rw [add_mul, one_mul] at h1; omega
  have hp1_ltBM : p1.val < (gridOf m).B * (gridOf m).M := by
    have h1 : (17 * (m + 1) + 1) * (gridOf m).M ≤ (gridOf m).B * (gridOf m).M :=
      Nat.mul_le_mul_right _ (by change 17 * (m + 1) + 1 ≤ 17 * (m + 1) + 2; omega)
    rw [add_mul, one_mul] at h1; change (p1_clear1 m).val < _; omega
  have hp2_ltBM : p2.val < (gridOf m).B * (gridOf m).M := by
    have h1 : (17 * (m + 1) + 1) * (gridOf m).M ≤ (gridOf m).B * (gridOf m).M :=
      Nat.mul_le_mul_right _ (by change 17 * (m + 1) + 1 ≤ 17 * (m + 1) + 2; omega)
    rw [add_mul, one_mul] at h1; change (p2_clear1 m).val < _; omega
  have hangs := hang_small ps hps_ltBM
  have hang1 := hang_small p1 hp1_ltBM
  have hang2 := hang_small p2 hp2_ltBM
  have hα1_bd : 0 ≤ α₁ ∧ α₁ < π / 25 := ⟨by dsimp only [α₁]; linarith, by dsimp only [α₁]; linarith⟩
  have hinner_left (u v : ℝ) : inner ℝ (V3.left2 (m := m) α₁) (V3.dir2 u - V3.dir2 v) =
      2 * sin ((u - v) / 2) * cos ((u + v) / 2 - α₁) := by
    rw [inner_sub_right, real_inner_comm (V3.dir2 (m := m) u) (V3.left2 (m := m) α₁),
        real_inner_comm (V3.dir2 (m := m) v) (V3.left2 (m := m) α₁), V3.dir2_left2, V3.dir2_left2]
    have ha := sin_add ((u + v) / 2 - α₁) ((u - v) / 2)
    have hb := sin_sub ((u + v) / 2 - α₁) ((u - v) / 2)
    rw [show (u + v) / 2 - α₁ + (u - v) / 2 = u - α₁ by ring] at ha
    rw [show (u + v) / 2 - α₁ - (u - v) / 2 = v - α₁ by ring] at hb
    linarith
  have hoff_gap (t : Fin (gridOf m).B) : (gridOf m).mainOff ((gridOf m).gapLeft t).val = (gridOf m).H / 4 := by
    have h1 : t.val * (gridOf m).M ≤ ((gridOf m).gapLeft t).val := by
      change t.val * (gridOf m).M ≤ (gridOf m).gapJ t; unfold V3.GridParams.gapJ; omega
    have h2 : ((gridOf m).gapLeft t).val < (t.val + 1) * (gridOf m).M := by
      change (gridOf m).gapJ t < _; unfold V3.GridParams.gapJ; rw [add_mul, one_mul]; omega
    exact (((gridOf m).block_bias_and_off t ((gridOf m).gapLeft t) h1 h2).2.2.1 rfl).1
  have hoff_p1 : (gridOf m).mainOff p1.val = (gridOf m).H / 4 := hoff_gap sc
  have hoff_ps : (gridOf m).mainOff ps.val = (gridOf m).H / 4 := hoff_gap s
  have hpert : |inner ℝ (V3.left2 (m := m) α₁) (anchorPt pg bc.θ a - pg.mainPt ps)| ≤
      20 * ((gridOf m).K : ℝ) * (gridOf m).unit := by
    have hnl : ‖V3.left2 (m := m) α₁‖ = 1 := by
      have hsq : ‖V3.left2 (m := m) α₁‖ ^ 2 = 1 := by rw [← real_inner_self_eq_norm_sq, V3.left2_norm_sq]
      have hnn := norm_nonneg (V3.left2 (m := m) α₁)
      exact (sq_eq_one_iff.mp hsq).resolve_right (by linarith)
    have hab := abs_real_inner_le_norm (V3.left2 (m := m) α₁) (anchorPt pg bc.θ a - pg.mainPt ps)
    rw [hnl, one_mul] at hab
    exact hab.trans hdist
  have hpi4 : π < 4 := Real.pi_lt_four
  have h2over : (1 / 2 : ℝ) < 2 / π := by rw [div_lt_div_iff₀ two_pos pi_pos]; linarith
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hs_ne) with hslt | hsgt
  · -- Case `s < sc`: use `p1` and `chord_support_left`
    rw [hsub_eq, hgn]
    have htan : inner ℝ (V3.dir2 (m := m) (α₁ - (α₁ - α₀) / 2)) (anchorPt pg bc.θ a - pg.mainPt p1) < 0 := by
      have hsup := bc.hmain_sup_anc p1 a hnot1
      have hin1 : mainInDir pg bc.θ p1 = pg.mainDir p0 := by
        unfold mainInDir; dsimp only
        rw [show mainRole ((gridOf m).mainPrev p1) = .plain from hplain.1]; rfl
      have hout1 : mainOutDir pg bc.θ p1 = pg.mainDir p1 := by unfold mainOutDir; rw [hplain.2.1]
      rw [hin1, hout1, hdir0, hdir1, hdiff_left, inner_smul_left] at hsup
      have hspos : 0 < 2 * sin ((α₁ - α₀) / 2) := mul_pos two_pos (sin_pos_of_pos_of_lt_pi hθ1_0 (by linarith [pi_pos]))
      rw [show (α₀ + α₁) / 2 = α₁ - (α₁ - α₀) / 2 by ring] at hsup; simp only [conj_trivial] at hsup
      by_contra hge; push Not at hge
      exact (mul_nonneg hspos.le hge).not_gt hsup
    apply chord_support_left hθ1_0 hθ1_lt htan
    have hdiff_ang : (4096 : ℝ) * ((gridOf m).K : ℝ) * (gridOf m).unit ≤ pg.mainAng p1 - pg.mainAng ps := by
      unfold V3.PerturbedGrid.mainAng V3.GridParams.mainRaw
      rw [hoff_p1, hoff_ps]
      have hp1v : p1.val = sc.val * (gridOf m).M + 4 * (gridOf m).L := by
        change (gridOf m).gapJ sc = _; unfold V3.GridParams.gapJ; omega
      have hpsv : ps.val = s.val * (gridOf m).M + 4 * (gridOf m).L := by
        change (gridOf m).gapJ s = _; unfold V3.GridParams.gapJ; omega
      have hsub_val : 4096 ≤ p1.val - ps.val := by
        have hMge : 4096 ≤ (gridOf m).M := (gridOf m).M_ge
        have hmul : 1 * (gridOf m).M ≤ (sc.val - s.val) * (gridOf m).M := Nat.mul_le_mul_right _ (by omega)
        rw [Nat.sub_mul, one_mul] at hmul; omega
      have hle : ps.val ≤ p1.val := by have := Nat.mul_le_mul_right (gridOf m).M hslt.le; omega
      have hcast : (4096 : ℝ) ≤ (p1.val : ℝ) - (ps.val : ℝ) := by
        have h1 : (4096 : ℝ) ≤ ((p1.val - ps.val : ℕ) : ℝ) := by exact_mod_cast hsub_val
        rwa [Nat.cast_sub hle] at h1
      have hKpos : (0 : ℝ) < (gridOf m).K := by exact_mod_cast (by omega : 0 < (gridOf m).K)
      have h1 : (4096 : ℝ) * ((gridOf m).K : ℝ) ≤
          ((p1.val : ℝ) * ((gridOf m).K : ℝ) + (gridOf m).H / 4) -
            ((ps.val : ℝ) * ((gridOf m).K : ℝ) + (gridOf m).H / 4) := by
        have := mul_le_mul_of_nonneg_right hcast hKpos.le; linarith
      have h2 := mul_le_mul_of_nonneg_right h1 (gridOf m).unit_pos.le
      linarith
    have hbase_neg : inner ℝ (V3.left2 (m := m) α₁) (pg.mainPt ps - pg.mainPt p1) ≤
        -(200 : ℝ) * ((gridOf m).K : ℝ) * (gridOf m).unit := by
      unfold V3.PerturbedGrid.mainPt; rw [hinner_left]
      have hcos_ge : (1 / 2 : ℝ) ≤ cos ((pg.mainAng ps + pg.mainAng p1) / 2 - α₁) := by
        have habs : |(pg.mainAng ps + pg.mainAng p1) / 2 - α₁| ≤ π / 3 := by rw [abs_le]; constructor <;> linarith [pi_pos]
        rw [← Real.cos_abs, ← Real.cos_pi_div_three]
        exact Real.strictAntiOn_cos.antitoneOn ⟨abs_nonneg _, by linarith [pi_pos]⟩ ⟨div_nonneg pi_pos.le (by norm_num), by linarith [pi_pos]⟩ habs
      have hsin_neg : sin ((pg.mainAng ps - pg.mainAng p1) / 2) ≤ -(2 / π) * ((pg.mainAng p1 - pg.mainAng ps) / 2) := by
        have h1 := Real.mul_le_sin (show 0 ≤ (pg.mainAng p1 - pg.mainAng ps) / 2 by linarith)
          (show (pg.mainAng p1 - pg.mainAng ps) / 2 ≤ π / 2 by linarith [pi_pos])
        rw [show (pg.mainAng ps - pg.mainAng p1) / 2 = -((pg.mainAng p1 - pg.mainAng ps) / 2) by ring, sin_neg]; linarith
      have hsin_lt : sin ((pg.mainAng ps - pg.mainAng p1) / 2) ≤ -(1 / 4 : ℝ) * (pg.mainAng p1 - pg.mainAng ps) := by
        have h1 : (1 / 2 : ℝ) * ((pg.mainAng p1 - pg.mainAng ps) / 2) ≤ (2 / π) * ((pg.mainAng p1 - pg.mainAng ps) / 2) :=
          mul_le_mul_of_nonneg_right h2over.le (by linarith)
        linarith
      have hsin_num : 2 * sin ((pg.mainAng ps - pg.mainAng p1) / 2) ≤ -(2048 : ℝ) * ((gridOf m).K : ℝ) * (gridOf m).unit := by
        linarith
      have hprod : 2 * sin ((pg.mainAng ps - pg.mainAng p1) / 2) * cos ((pg.mainAng ps + pg.mainAng p1) / 2 - α₁) ≤
          2 * sin ((pg.mainAng ps - pg.mainAng p1) / 2) * (1 / 2 : ℝ) :=
        mul_le_mul_of_nonpos_left hcos_ge (by linarith)
      linarith
    have hsplit : anchorPt pg bc.θ a - pg.mainPt p1 = (anchorPt pg bc.θ a - pg.mainPt ps) + (pg.mainPt ps - pg.mainPt p1) := by abel
    rw [hsplit, inner_add_right]
    linarith [(abs_le.mp hpert).2]
  · -- Case `sc < s`: use `p2` and `chord_support_right`
    rw [hgn]
    have htan : inner ℝ (V3.dir2 (m := m) (α₁ + (α₂ - α₁) / 2)) (anchorPt pg bc.θ a - pg.mainPt p2) < 0 := by
      have hsup := bc.hmain_sup_anc p2 a hnot2
      have hprev2 : (gridOf m).mainPrev p2 = p1 := by
        apply Fin.ext; rw [(gridOf m).mainPrev_val_pos (by change 0 < (p2_clear1 m).val; omega)]
        change (p2_clear1 m).val - 1 = (p1_clear1 m).val; omega
      have hin2 : mainInDir pg bc.θ p2 = pg.mainDir p1 := by
        unfold mainInDir; dsimp only; rw [hprev2]; change match mainRole (p1_clear1 m) with | _ => _; rw [hplain.2.1]
      have hout2 : mainOutDir pg bc.θ p2 = pg.mainDir p2 := by unfold mainOutDir; rw [hplain.2.2.1]
      rw [hin2, hout2, hdir1, hdir2, hdiff_left, inner_smul_left] at hsup
      have hspos : 0 < 2 * sin ((α₂ - α₁) / 2) := mul_pos two_pos (sin_pos_of_pos_of_lt_pi hθ2_0 (by linarith [pi_pos]))
      rw [show (α₁ + α₂) / 2 = α₁ + (α₂ - α₁) / 2 by ring] at hsup; simp only [conj_trivial] at hsup
      by_contra hge; push Not at hge
      exact (mul_nonneg hspos.le hge).not_gt hsup
    apply chord_support_right hθ2_0 hθ2_lt htan
    have hdiff_ang : (4094 : ℝ) * ((gridOf m).K : ℝ) * (gridOf m).unit ≤ pg.mainAng ps - pg.mainAng p2 := by
      have hdiff1 : (4096 : ℝ) * ((gridOf m).K : ℝ) * (gridOf m).unit ≤ pg.mainAng ps - pg.mainAng p1 := by
        unfold V3.PerturbedGrid.mainAng V3.GridParams.mainRaw
        rw [hoff_p1, hoff_ps]
        have hp1v : p1.val = sc.val * (gridOf m).M + 4 * (gridOf m).L := by
          change (gridOf m).gapJ sc = _; unfold V3.GridParams.gapJ; omega
        have hpsv : ps.val = s.val * (gridOf m).M + 4 * (gridOf m).L := by
          change (gridOf m).gapJ s = _; unfold V3.GridParams.gapJ; omega
        have hsub_val : 4096 ≤ ps.val - p1.val := by
          have hMge : 4096 ≤ (gridOf m).M := (gridOf m).M_ge
          have hmul : 1 * (gridOf m).M ≤ (s.val - sc.val) * (gridOf m).M := Nat.mul_le_mul_right _ (by omega)
          rw [Nat.sub_mul, one_mul] at hmul; omega
        have hle : p1.val ≤ ps.val := by have := Nat.mul_le_mul_right (gridOf m).M hsgt.le; omega
        have hcast : (4096 : ℝ) ≤ (ps.val : ℝ) - (p1.val : ℝ) := by
          have h1 : (4096 : ℝ) ≤ ((ps.val - p1.val : ℕ) : ℝ) := by exact_mod_cast hsub_val
          rwa [Nat.cast_sub hle] at h1
        have hKpos : (0 : ℝ) < (gridOf m).K := by exact_mod_cast (by omega : 0 < (gridOf m).K)
        have h1 : (4096 : ℝ) * ((gridOf m).K : ℝ) ≤
            ((ps.val : ℝ) * ((gridOf m).K : ℝ) + (gridOf m).H / 4) -
              ((p1.val : ℝ) * ((gridOf m).K : ℝ) + (gridOf m).H / 4) := by
          have := mul_le_mul_of_nonneg_right hcast hKpos.le; linarith
        have h2 := mul_le_mul_of_nonneg_right h1 (gridOf m).unit_pos.le
        linarith
      linarith [hs1.2]
    have hbase_pos : (200 : ℝ) * ((gridOf m).K : ℝ) * (gridOf m).unit ≤
        inner ℝ (V3.left2 (m := m) α₁) (pg.mainPt ps - pg.mainPt p2) := by
      unfold V3.PerturbedGrid.mainPt; rw [hinner_left]
      have hcos_ge : (1 / 2 : ℝ) ≤ cos ((pg.mainAng ps + pg.mainAng p2) / 2 - α₁) := by
        have habs : |(pg.mainAng ps + pg.mainAng p2) / 2 - α₁| ≤ π / 3 := by rw [abs_le]; constructor <;> linarith [pi_pos]
        rw [← Real.cos_abs, ← Real.cos_pi_div_three]
        exact Real.strictAntiOn_cos.antitoneOn ⟨abs_nonneg _, by linarith [pi_pos]⟩ ⟨div_nonneg pi_pos.le (by norm_num), by linarith [pi_pos]⟩ habs
      have hsin_pos : (2 / π) * ((pg.mainAng ps - pg.mainAng p2) / 2) ≤ sin ((pg.mainAng ps - pg.mainAng p2) / 2) :=
        Real.mul_le_sin (show 0 ≤ (pg.mainAng ps - pg.mainAng p2) / 2 by linarith)
          (show (pg.mainAng ps - pg.mainAng p2) / 2 ≤ π / 2 by linarith [pi_pos])
      have hsin_ge : (1 / 4 : ℝ) * (pg.mainAng ps - pg.mainAng p2) ≤ sin ((pg.mainAng ps - pg.mainAng p2) / 2) := by
        have h1 : (1 / 2 : ℝ) * ((pg.mainAng ps - pg.mainAng p2) / 2) ≤ (2 / π) * ((pg.mainAng ps - pg.mainAng p2) / 2) :=
          mul_le_mul_of_nonneg_right h2over.le (by linarith)
        linarith
      have hsin_num : (2047 : ℝ) * ((gridOf m).K : ℝ) * (gridOf m).unit ≤ 2 * sin ((pg.mainAng ps - pg.mainAng p2) / 2) := by
        linarith
      have hprod : 2 * sin ((pg.mainAng ps - pg.mainAng p2) / 2) * (1 / 2 : ℝ) ≤
          2 * sin ((pg.mainAng ps - pg.mainAng p2) / 2) * cos ((pg.mainAng ps + pg.mainAng p2) / 2 - α₁) :=
        mul_le_mul_of_nonneg_left hcos_ge (by linarith)
      linarith
    have hsplit : anchorPt pg bc.θ a - pg.mainPt p2 = (anchorPt pg bc.θ a - pg.mainPt ps) + (pg.mainPt ps - pg.mainPt p2) := by abel
    rw [hsplit, inner_add_right]
    linarith [(abs_le.mp hpert).1]

/-- Cleared gap `[p1_clear1, p2_clear1]` strictly supports `0` and EVERY anchor `a ≠ .main p1, .main p2`
    for ANY `bc : BendChoice pg r`! -/
theorem gap_anchor_support1 {pg : V3.PerturbedGrid (gridOf m)} {r : ℝ} (bc : BendChoice pg r) :
    inner ℝ (pg.gapNormal (m := m) (s_clear1 m)) (0 - pg.mainPt (p2_clear1 m)) < 0 ∧
    ∀ a : Anchor m, a ≠ .main (p1_clear1 m) → a ≠ .main (p2_clear1 m) →
      inner ℝ (pg.gapNormal (m := m) (s_clear1 m)) (anchorPt pg bc.θ a - pg.mainPt (p2_clear1 m)) < 0 := by
  let sc := s_clear1 m
  have hgs := pg.gap_support (m := m) sc
  have horth_chord : inner ℝ (pg.gapNormal (m := m) sc) (pg.mainPt (p2_clear1 m) - pg.mainPt (p1_clear1 m)) = 0 := by
    change inner ℝ (pg.gapNormal (m := m) sc) (pg.mainPt ((gridOf m).gapRight sc) - pg.mainPt ((gridOf m).gapLeft sc)) = 0
    unfold V3.PerturbedGrid.gapNormal V3.PerturbedGrid.mainPt
    rw [V3.chord_dir, inner_smul_right, V3.dir2_left2, sub_self, sin_zero, mul_zero]
  have hsub_eq (x : E m) :
      inner ℝ (pg.gapNormal (m := m) sc) (x - pg.mainPt (p2_clear1 m)) =
      inner ℝ (pg.gapNormal (m := m) sc) (x - pg.mainPt (p1_clear1 m)) := by
    have : x - pg.mainPt (p2_clear1 m) = (x - pg.mainPt (p1_clear1 m)) - (pg.mainPt (p2_clear1 m) - pg.mainPt (p1_clear1 m)) := by abel
    rw [this, inner_sub_right, horth_chord, sub_zero]
  have hL_le (s : Fin (gridOf m).B) : 0 ≤ 2 * sin (pg.mainStepAng ((gridOf m).gapLeft s) / 2) ∧
      2 * sin (pg.mainStepAng ((gridOf m).gapLeft s) / 2) ≤ 2 * ((gridOf m).K : ℝ) * (gridOf m).unit := by
    have hsb := pg.mainStepAng_bounds ((gridOf m).gapLeft s)
    have hse := pg.mainStepAng_eq ((gridOf m).gapLeft s)
    constructor
    · exact mul_nonneg (by norm_num) (sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)).le
    · have hsin := Real.sin_le (show 0 ≤ pg.mainStepAng ((gridOf m).gapLeft s) / 2 by linarith)
      have h1 := abs_le.mp ((gridOf m).mainOff_abs_le ((gridOf m).mainNext ((gridOf m).gapLeft s)).val)
      have h2 := abs_le.mp ((gridOf m).mainOff_abs_le ((gridOf m).gapLeft s).val)
      have hK_eq : ((gridOf m).K : ℝ) = ((gridOf m).P : ℝ) + 1 := by unfold V3.GridParams.K; push_cast; ring
      have hBM0 : 0 ≤ ((gridOf m).B : ℝ) * ((gridOf m).M : ℝ) := by positivity
      have hHlt : 2 * (gridOf m).H < ((gridOf m).K : ℝ) := by linarith [(gridOf m).P_gt, hK_eq]
      have harc : (gridOf m).mainArc ((gridOf m).gapLeft s) ≤ 2 * ((gridOf m).K : ℝ) := by unfold V3.GridParams.mainArc; linarith
      have : pg.mainStepAng ((gridOf m).gapLeft s) ≤ 2 * ((gridOf m).K : ℝ) * (gridOf m).unit := by
        rw [hse]; nlinarith [(gridOf m).unit_pos]
      linarith
  refine ⟨by rw [hsub_eq]; exact hgs.2.2, fun a ha1 ha2 => ?_⟩
  cases a with
  | main q => rw [hsub_eq]; exact hgs.1 q (fun h => ha1 (congrArg Anchor.main h)) (fun h => ha2 (congrArg Anchor.main h))
  | lap t l => rw [hsub_eq]; exact hgs.2.1 t l
  | pflipMid s hs =>
    have hs_ne : s ≠ sc := fun h => by
      rw [h] at hs
      have hpl : mainRole ((gridOf m).gapLeft sc) = .plain := (mainRole_clear1 (m := m)).2.1
      rw [hs] at hpl; cases hpl
    apply gap_bend_support1 bc (.pflipMid s hs) s hs_ne (fun h => by cases h) (fun h => by cases h)
    have hL := hL_le s
    have hpf := pFlipMid_dist_le (m := m) (A := pg.mainPt ((gridOf m).gapLeft s))
      (α := pg.mainDirAng ((gridOf m).gapLeft s) + π / 2)
      (L := 2 * sin (pg.mainStepAng ((gridOf m).gapLeft s) / 2)) hL.1 bc.hθ_pos bc.hθ_lt
    change ‖V3.pFlipMid (pg.mainPt ((gridOf m).gapLeft s)) _ _ bc.θ - pg.mainPt ((gridOf m).gapLeft s)‖ ≤ _
    linarith [hpf, hL.2]
  | qbendInt i hi isOut k =>
    let s := qbendGap i isOut
    have hs_ne : s ≠ sc := fun h => by
      have hv := congrArg Fin.val h
      dsimp only [s, sc, s_clear1, qbendGap, bendGapIn, bendGapOut] at hv
      cases isOut <;> simp only [↓reduceIte, Bool.false_eq_true] at hv <;> omega
    apply gap_bend_support1 bc (.qbendInt i hi isOut k) s hs_ne (fun h => by cases h) (fun h => by cases h)
    have hL := hL_le s
    have hsg : qbendSign isOut ^ 2 = 1 := by unfold qbendSign; cases isOut <;> norm_num
    have hqb := qBendPt_dist_le (m := m) (A := pg.mainPt ((gridOf m).gapLeft s))
      (α := pg.mainDirAng ((gridOf m).gapLeft s) + π / 2)
      (L := 2 * sin (pg.mainStepAng ((gridOf m).gapLeft s) / 2))
      (s := qbendSign isOut) (w := V3.perpAxis i) hL.1 bc.hθ_pos bc.hθ_lt hsg
      (V3.perp_norm (by omega)) V3.perp_e0 V3.perp_e1 ⟨k.val + 1, by omega⟩
    change ‖V3.qBendPt (pg.mainPt ((gridOf m).gapLeft s)) _ _ bc.θ _ _ ⟨k.val + 1, by omega⟩ - pg.mainPt ((gridOf m).gapLeft s)‖ ≤ _
    linarith [hqb, hL.2]

def shrinkMarkMargin {pg : V3.PerturbedGrid (gridOf m)} {r : ℝ} {bc : BendChoice pg r}
    (mm : MarkMargin bc) {δ' : ℝ} (hδ'0 : 0 < δ') (hδ'le : δ' ≤ mm.δ) : MarkMargin bc where
  δ := δ'
  hδ_pos := hδ'0
  hδ_lt_quarter := lt_of_le_of_lt hδ'le mm.hδ_lt_quarter
  hδ_lt_lapL := fun s l => lt_of_le_of_lt hδ'le (mm.hδ_lt_lapL s l)
  hchord_in_ne := fun s C hC => mm.hchord_in_ne s C (lt_of_lt_of_le hC hδ'le)
  hchord_out_ne := fun s C hC => mm.hchord_out_ne s C (lt_of_lt_of_le hC hδ'le)
  hdir_in_out := fun s C hC => mm.hdir_in_out s C (lt_of_lt_of_le hC hδ'le)
  hdir_out_out := fun s C hC => mm.hdir_out_out s C (lt_of_lt_of_le hC hδ'le)
  hdir_in_adj := fun s C hC => mm.hdir_in_adj s C (lt_of_lt_of_le hC hδ'le)
  hdir_out_adj := fun s C hC => mm.hdir_out_adj s C (lt_of_lt_of_le hC hδ'le)
  hcone_in := fun s C hC => mm.hcone_in s C (lt_of_lt_of_le hC hδ'le)
  hcone_out := fun s C hC => mm.hcone_out s C (lt_of_lt_of_le hC hδ'le)
  hentry_0 := fun s C hC => mm.hentry_0 s C (lt_of_lt_of_le hC hδ'le)
  hentry_anc := fun s a ha C x hC hx => mm.hentry_anc s a ha C x (lt_of_lt_of_le hC hδ'le) (lt_of_lt_of_le hx hδ'le)
  hexit_0 := fun s C hC => mm.hexit_0 s C (lt_of_lt_of_le hC hδ'le)
  hexit_anc := fun s a ha C x hC hx => mm.hexit_anc s a ha C x (lt_of_lt_of_le hC hδ'le) (lt_of_lt_of_le hx hδ'le)
  hprev_0 := fun s C hC => mm.hprev_0 s C (lt_of_lt_of_le hC hδ'le)
  hprev_anc := fun s a ha C x hC hx => mm.hprev_anc s a ha C x (lt_of_lt_of_le hC hδ'le) (lt_of_lt_of_le hx hδ'le)
  hnext_0 := fun s C hC => mm.hnext_0 s C (lt_of_lt_of_le hC hδ'le)
  hnext_anc := fun s a ha C x hC hx => mm.hnext_anc s a ha C x (lt_of_lt_of_le hC hδ'le) (lt_of_lt_of_le hx hδ'le)
  hmain_anc := fun p a ha x hx => mm.hmain_anc p a ha x (lt_of_lt_of_le hx hδ'le)
  hsite_rad_anc := fun s a ha x hx => mm.hsite_rad_anc s a ha x (lt_of_lt_of_le hx hδ'le)
  hlap_0 := fun s l y hy => mm.hlap_0 s l y (lt_of_lt_of_le hy hδ'le)
  hlap_anc := fun s l a ha x y hx hy => mm.hlap_anc s l a ha x y (lt_of_lt_of_le hx hδ'le) (lt_of_lt_of_le hy hδ'le)
  hpflip_anc := fun s hs a ha x hx => mm.hpflip_anc s hs a ha x (lt_of_lt_of_le hx hδ'le)
  hqbend_anc := fun i hi isOut k a ha x hx => mm.hqbend_anc i hi isOut k a ha x (lt_of_lt_of_le hx hδ'le)

/-- Construct `MarkMargin bc` whose `δ` also preserves the cleared-gap chord support at `s_clear1`. -/
theorem exists_mark_margin_clear1 {pg : V3.PerturbedGrid (gridOf m)} {r : ℝ} (bc : BendChoice pg r)
    (hmain_out : ∀ p : Fin (gridOf m).P, Outside r (specAxis pg) (pg.mainDir p))
    (U_round : Set (E m)) (hU_open : IsOpen U_round)
    (hU_main : ∀ p : Fin (gridOf m).P, pg.mainDir p ∈ U_round) :
    ∃ mm : MarkMargin bc,
      (∀ a : Anchor m, a ≠ .main (p1_clear1 m) → a ≠ .main (p2_clear1 m) →
        ∀ x : E m, ‖x - anchorPt pg bc.θ a‖ < mm.δ →
        inner ℝ (pg.gapNormal (m := m) (s_clear1 m)) (x - pg.mainPt (p2_clear1 m)) < 0) ∧
      (∀ (s : Fin (gridOf m).B) (C : E m), ‖C - pg.mainPt ((gridOf m).siteIdx s)‖ < mm.δ →
        unitChord (pg.mainPt ((gridOf m).mainPrev ((gridOf m).siteIdx s))) C ∈ U_round) ∧
      (∀ (s : Fin (gridOf m).B) (C : E m), ‖C - pg.mainPt ((gridOf m).siteIdx s)‖ < mm.δ →
        unitChord C (pg.mainPt ((gridOf m).mainNext ((gridOf m).siteIdx s))) ∈ U_round) := by
  obtain ⟨mm0⟩ := exists_mark_margin bc hmain_out
  have hsup := (gap_anchor_support1 bc).2
  have hgap_pos : ∀ a : Anchor m, ∃ d > 0,
      a ≠ .main (p1_clear1 m) → a ≠ .main (p2_clear1 m) →
        ∀ x : E m, ‖x - anchorPt pg bc.θ a‖ < d →
        inner ℝ (pg.gapNormal (m := m) (s_clear1 m)) (x - pg.mainPt (p2_clear1 m)) < 0 := by
    intro a
    by_cases h12 : a = .main (p1_clear1 m) ∨ a = .main (p2_clear1 m)
    · refine ⟨1, one_pos, fun ha1 ha2 => ?_⟩
      rcases h12 with h1 | h2
      · exact absurd h1 ha1
      · exact absurd h2 ha2
    · push Not at h12
      let v0 := -inner ℝ (pg.gapNormal (m := m) (s_clear1 m)) (anchorPt pg bc.θ a - pg.mainPt (p2_clear1 m))
      have hv0 : 0 < v0 := neg_pos.mpr (hsup a h12.1 h12.2)
      refine ⟨v0 / 2, half_pos hv0, fun _ _ x hx => ?_⟩
      have hgn1 : ‖pg.gapNormal (m := m) (s_clear1 m)‖ = 1 := by
        have hsq : ‖pg.gapNormal (m := m) (s_clear1 m)‖ ^ 2 = 1 := by
          rw [← real_inner_self_eq_norm_sq]; exact V3.dir2_norm_sq _
        nlinarith [norm_nonneg (pg.gapNormal (m := m) (s_clear1 m))]
      have hpert : |inner ℝ (pg.gapNormal (m := m) (s_clear1 m)) (x - anchorPt pg bc.θ a)| ≤ ‖x - anchorPt pg bc.θ a‖ := by
        simpa [hgn1] using abs_real_inner_le_norm (pg.gapNormal (m := m) (s_clear1 m)) (x - anchorPt pg bc.θ a)
      have hsp : x - pg.mainPt (p2_clear1 m) = (x - anchorPt pg bc.θ a) + (anchorPt pg bc.θ a - pg.mainPt (p2_clear1 m)) := by abel
      rw [hsp, inner_add_right]
      linarith [(abs_le.mp hpert).2]
  choose d hd_pos hd_spec using hgap_pos
  have hmin : ∀ S : Finset (Anchor m), ∃ δ' > 0, δ' ≤ mm0.δ ∧ ∀ a ∈ S, δ' ≤ d a := by
    intro S
    induction S using Finset.induction_on with
    | empty => exact ⟨mm0.δ, mm0.hδ_pos, le_rfl, fun _ h => (Finset.notMem_empty _ h).elim⟩
    | insert a s _ ih =>
      obtain ⟨δ', hδ'0, hδ'le, hs⟩ := ih
      refine ⟨min δ' (d a), lt_min hδ'0 (hd_pos a), (min_le_left _ _).trans hδ'le, fun x hx => ?_⟩
      rcases Finset.mem_insert.mp hx with rfl | hxs
      · exact min_le_right _ _
      · exact (min_le_left _ _).trans (hs x hxs)
  obtain ⟨δ', hδ'0, hδ'le, hδ'd⟩ := hmin Finset.univ
  have hU_site : ∀ s : Fin (gridOf m).B, ∃ dU > 0, ∀ C : E m,
      ‖C - pg.mainPt ((gridOf m).siteIdx s)‖ < dU →
      unitChord (pg.mainPt ((gridOf m).mainPrev ((gridOf m).siteIdx s))) C ∈ U_round ∧
      unitChord C (pg.mainPt ((gridOf m).mainNext ((gridOf m).siteIdx s))) ∈ U_round := by
    intro s
    let p := (gridOf m).siteIdx s
    have hne_in : pg.mainPt (m := m) ((gridOf m).mainPrev p) ≠ pg.mainPt p :=
      mm0.hchord_in_ne s (pg.mainPt p) (by simpa only [p, sub_self, norm_zero] using mm0.hδ_pos)
    have hne_out : pg.mainPt (m := m) p ≠ pg.mainPt ((gridOf m).mainNext p) :=
      mm0.hchord_out_ne s (pg.mainPt p) (by simpa only [p, sub_self, norm_zero] using mm0.hδ_pos)
    have heq_in : unitChord (pg.mainPt (m := m) ((gridOf m).mainPrev p)) (pg.mainPt p) =
        pg.mainDir ((gridOf m).mainPrev p) := by
      have hc := pg.mainChord_eq (m := m) ((gridOf m).mainPrev p)
      rw [(gridOf m).mainNext_mainPrev p] at hc
      exact unitChord_eq_of_smul hc.2 (V3.left2_norm_sq _) hc.1
    have heq_out : unitChord (pg.mainPt (m := m) p) (pg.mainPt ((gridOf m).mainNext p)) =
        pg.mainDir p := by
      have hc := pg.mainChord_eq (m := m) p
      exact unitChord_eq_of_smul hc.2 (V3.left2_norm_sq _) hc.1
    have h1 := (unitChord_continuousAt_right hne_in).eventually
      (hU_open.mem_nhds (by rw [heq_in]; exact hU_main ((gridOf m).mainPrev p)))
    have h2 := (unitChord_continuousAt_left hne_out).eventually
      (hU_open.mem_nhds (by dsimp only; rw [heq_out]; exact hU_main p))
    obtain ⟨dU, hdU, hball⟩ := Metric.eventually_nhds_iff.mp (h1.and h2)
    exact ⟨dU, hdU, fun C hC => hball (by rwa [dist_eq_norm])⟩
  choose dU hdU_pos hdU_spec using hU_site
  have hminU : ∀ S : Finset (Fin (gridOf m).B), ∃ δ'' > 0, δ'' ≤ δ' ∧ ∀ s ∈ S, δ'' ≤ dU s := by
    intro S
    induction S using Finset.induction_on with
    | empty => exact ⟨δ', hδ'0, le_rfl, fun _ h => (Finset.notMem_empty _ h).elim⟩
    | insert a s _ ih =>
      obtain ⟨δ'', hδ''0, hδ''le, hs⟩ := ih
      refine ⟨min δ'' (dU a), lt_min hδ''0 (hdU_pos a), (min_le_left _ _).trans hδ''le, fun x hx => ?_⟩
      rcases Finset.mem_insert.mp hx with rfl | hxs
      · exact min_le_right _ _
      · exact (min_le_left _ _).trans (hs x hxs)
  obtain ⟨δ'', hδ''0, hδ''le, hδ''U⟩ := hminU Finset.univ
  refine ⟨shrinkMarkMargin mm0 hδ''0 (hδ''le.trans hδ'le),
    fun a ha1 ha2 x hx => hd_spec a ha1 ha2 x (lt_of_lt_of_le (lt_of_lt_of_le hx hδ''le) (hδ'd a (Finset.mem_univ a))),
    fun s C hC => (hdU_spec s C (lt_of_lt_of_le hC (hδ''U s (Finset.mem_univ s)))).1,
    fun s C hC => (hdU_spec s C (lt_of_lt_of_le hC (hδ''U s (Finset.mem_univ s)))).2⟩

end GapSupport1

/-! ### Section 2: Vertex Partition (`isFixedMain`, `fixedBlockOf`) & `β_of` -/

section VertexPartition1

variable {m : ℕ} [NeZero m]

abbrev β_of (m : ℕ) : ℝ := π / ((gridOf m).P : ℝ)

omit [NeZero m] in
theorem β_of_pos (m : ℕ) : 0 < β_of m := by
  have hP := (gridOf m).P_ge
  exact div_pos pi_pos (by positivity)

omit [NeZero m] in
theorem β_of_lt (m : ℕ) : β_of m < π / 2 := by
  have hP := (gridOf m).P_ge
  have hP2 : (2 : ℝ) < (gridOf m).P := by exact_mod_cast (by omega : 2 < (gridOf m).P)
  exact div_lt_div_of_pos_left pi_pos two_pos hP2

/-- Cast a `MarkRealization` across definitional site/N_lap/w equalities. -/
def castMR {pg : V3.PerturbedGrid (gridOf m)} {s₁ s₂ : Fin (gridOf m).B} {N₁ N₂ : ℕ}
    {w₁ w₂ : Fin (gridOf m).K → E m} {δ : ℝ}
    (hs : s₁ = s₂) (hN : N₁ = N₂) (hw : w₁ = w₂)
    (mr : MarkRealization pg s₁ N₁ w₁ δ) : MarkRealization pg s₂ N₂ w₂ δ :=
  hs ▸ hN ▸ hw ▸ mr

theorem castMR_Cin {pg : V3.PerturbedGrid (gridOf m)} {s₁ s₂ : Fin (gridOf m).B} {N₁ N₂ : ℕ}
    {w₁ w₂ : Fin (gridOf m).K → E m} {δ : ℝ} (hs : s₁ = s₂) (hN : N₁ = N₂) (hw : w₁ = w₂)
    (mr : MarkRealization pg s₁ N₁ w₁ δ) : (castMR hs hN hw mr).Cin = mr.Cin := by
  subst hs; subst hN; subst hw; rfl

theorem castMR_Cout {pg : V3.PerturbedGrid (gridOf m)} {s₁ s₂ : Fin (gridOf m).B} {N₁ N₂ : ℕ}
    {w₁ w₂ : Fin (gridOf m).K → E m} {δ : ℝ} (hs : s₁ = s₂) (hN : N₁ = N₂) (hw : w₁ = w₂)
    (mr : MarkRealization pg s₁ N₁ w₁ δ) : (castMR hs hN hw mr).Cout = mr.Cout := by
  subst hs; subst hN; subst hw; rfl

theorem castMR_lenIn {pg : V3.PerturbedGrid (gridOf m)} {s₁ s₂ : Fin (gridOf m).B} {N₁ N₂ : ℕ}
    {w₁ w₂ : Fin (gridOf m).K → E m} {δ : ℝ} (hs : s₁ = s₂) (hN : N₁ = N₂) (hw : w₁ = w₂)
    (mr : MarkRealization pg s₁ N₁ w₁ δ) : (castMR hs hN hw mr).lenIn = mr.lenIn := by
  subst hs; subst hN; subst hw; rfl

theorem castMR_lenOut {pg : V3.PerturbedGrid (gridOf m)} {s₁ s₂ : Fin (gridOf m).B} {N₁ N₂ : ℕ}
    {w₁ w₂ : Fin (gridOf m).K → E m} {δ : ℝ} (hs : s₁ = s₂) (hN : N₁ = N₂) (hw : w₁ = w₂)
    (mr : MarkRealization pg s₁ N₁ w₁ δ) : (castMR hs hN hw mr).lenOut = mr.lenOut := by
  subst hs; subst hN; subst hw; rfl

theorem castMR_lapEdgeLen {pg : V3.PerturbedGrid (gridOf m)} {s₁ s₂ : Fin (gridOf m).B} {N₁ N₂ : ℕ}
    {w₁ w₂ : Fin (gridOf m).K → E m} {δ : ℝ} (hs : s₁ = s₂) (hN : N₁ = N₂) (hw : w₁ = w₂)
    (mr : MarkRealization pg s₁ N₁ w₁ δ) (k : ℕ) :
    (castMR hs hN hw mr).lapEdgeLen k = mr.lapEdgeLen k := by
  subst hs; subst hN; subst hw; rfl

/-- `true` iff main index `p` is independent of the middle-mark (`a = 3`) lap counts `N_mid`. -/
def isFixedMain (p : Fin (gridOf m).P) : Bool :=
  match mainRole p with
  | .mark _ _ a => decide (a.val ≠ 3)
  | _ =>
    match mainRole ((gridOf m).mainNext p) with
    | .mark _ _ a => decide (a.val ≠ 3)
    | _ => true

/-- Partition of ALL main vertices into the `2(m + 1)` blocks `(i, b)` aligned with `ivSet0`:
    - `M ≤ p < 9*M` -> `(0, false)` (= `S0f`),
    - `(17*i + 1)*M ≤ p < (17*i + 9)*M` -> `(i, false)` (`i = m` is `Smf`),
    - `(17*i + 9)*M ≤ p < (17*(i+1) + 1)*M` -> `(i, true)` (`i < m`),
    - `(17*m + 9)*M ≤ p < P` or `0 ≤ p < M` -> `(m, true)` (= `Smt`). -/
def fixedBlockOf (p : Fin (gridOf m).P) : Fin (m + 1) × Bool :=
  let M := (gridOf m).M
  if p.val < M then (⟨m, Nat.lt_succ_self m⟩, true)
  else
    let q := (p.val - M) / (17 * M)
    if hq : q < m + 1 then
      let r := ((p.val - M) % (17 * M)) / M
      (⟨q, hq⟩, decide (8 ≤ r))
    else (⟨m, Nat.lt_succ_self m⟩, true)

omit [NeZero m] in
theorem fixedBlockOf_markSite (i : Fin (m + 1)) (b : Bool) (a : Fin 7) :
    fixedBlockOf ((gridOf m).siteIdx (markSite i b a)) = (i, b) := by
  have hMp : 0 < (gridOf m).M := (gridOf m).M_pos
  have hv : ((gridOf m).siteIdx (markSite i b a)).val = (17 * i.val + (if b then 10 else 2) + a.val) * (gridOf m).M := rfl
  unfold fixedBlockOf; dsimp only; rw [hv]
  have hge : ¬ (17 * i.val + (if b then 10 else 2) + a.val) * (gridOf m).M < (gridOf m).M := by
    have : 1 ≤ 17 * i.val + (if b then 10 else 2) + a.val := by cases b <;> simp <;> omega
    nlinarith
  rw [ite_eq_right hge]
  have hsub : (17 * i.val + (if b then 10 else 2) + a.val) * (gridOf m).M - (gridOf m).M =
      ((if b then 9 else 1) + a.val) * (gridOf m).M + i.val * (17 * (gridOf m).M) := by
    cases b <;> simp only [↓reduceIte, Bool.false_eq_true]
    · have : (17 * i.val + 2 + a.val) * (gridOf m).M =
          ((1 + a.val) * (gridOf m).M + i.val * (17 * (gridOf m).M)) + (gridOf m).M := by ring
      omega
    · have : (17 * i.val + 10 + a.val) * (gridOf m).M =
          ((9 + a.val) * (gridOf m).M + i.val * (17 * (gridOf m).M)) + (gridOf m).M := by ring
      omega
  have hlt17 : ((if b then 9 else 1) + a.val) * (gridOf m).M < 17 * (gridOf m).M :=
    Nat.mul_lt_mul_of_pos_right (by cases b <;> simp <;> omega) hMp
  have hq : ((17 * i.val + (if b then 10 else 2) + a.val) * (gridOf m).M - (gridOf m).M) / (17 * (gridOf m).M) = i.val := by
    rw [hsub, Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hlt17, zero_add]
  have hr : (((17 * i.val + (if b then 10 else 2) + a.val) * (gridOf m).M - (gridOf m).M) % (17 * (gridOf m).M)) / (gridOf m).M =
      (if b then 9 else 1) + a.val := by
    rw [hsub, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt17, Nat.mul_div_cancel _ hMp]
  rw [hq, dite_eq_left i.isLt, hr]
  ext
  · rfl
  · cases b <;> simp <;> omega

omit [NeZero m] in
theorem fixedBlockOf_mainPrev_mark3 (i : Fin (m + 1)) (b : Bool) :
    fixedBlockOf ((gridOf m).mainPrev ((gridOf m).siteIdx (markSite i b ⟨3, by decide⟩))) = (i, b) := by
  have hM := (gridOf m).M_ge
  have hMp : 0 < (gridOf m).M := by omega
  have hv0 : ((gridOf m).siteIdx (markSite i b ⟨3, by decide⟩)).val =
      (17 * i.val + (if b then 10 else 2) + 3) * (gridOf m).M := rfl
  have hvpos : 0 < ((gridOf m).siteIdx (markSite i b ⟨3, by decide⟩)).val := by
    rw [hv0]; cases b <;> simp <;> positivity
  have hv : ((gridOf m).mainPrev ((gridOf m).siteIdx (markSite i b ⟨3, by decide⟩))).val =
      (17 * i.val + (if b then 10 else 2) + 3) * (gridOf m).M - 1 := by
    rw [(gridOf m).mainPrev_val_pos hvpos, hv0]
  unfold fixedBlockOf; dsimp only; rw [hv]
  have hge : ¬ (17 * i.val + (if b then 10 else 2) + 3) * (gridOf m).M - 1 < (gridOf m).M := by
    cases b <;> simp only [↓reduceIte, Bool.false_eq_true]
    · have : 5 * (gridOf m).M ≤ (17 * i.val + 2 + 3) * (gridOf m).M := Nat.mul_le_mul_right _ (by omega)
      omega
    · have : 13 * (gridOf m).M ≤ (17 * i.val + 10 + 3) * (gridOf m).M := Nat.mul_le_mul_right _ (by omega)
      omega
  rw [ite_eq_right hge]
  have hsub : (17 * i.val + (if b then 10 else 2) + 3) * (gridOf m).M - 1 - (gridOf m).M =
      (((if b then 11 else 3) * (gridOf m).M + ((gridOf m).M - 1))) + i.val * (17 * (gridOf m).M) := by
    cases b <;> simp only [↓reduceIte, Bool.false_eq_true]
    · have : (17 * i.val + 2 + 3) * (gridOf m).M =
          (3 * (gridOf m).M + ((gridOf m).M - 1)) + i.val * (17 * (gridOf m).M) + (gridOf m).M + 1 := by
        have h1 : 3 * (gridOf m).M + ((gridOf m).M - 1) + (gridOf m).M + 1 = 5 * (gridOf m).M := by omega
        linarith [show (17 * i.val + 2 + 3) * (gridOf m).M = 5 * (gridOf m).M + i.val * (17 * (gridOf m).M) by ring]
      omega
    · have : (17 * i.val + 10 + 3) * (gridOf m).M =
          (11 * (gridOf m).M + ((gridOf m).M - 1)) + i.val * (17 * (gridOf m).M) + (gridOf m).M + 1 := by
        have h1 : 11 * (gridOf m).M + ((gridOf m).M - 1) + (gridOf m).M + 1 = 13 * (gridOf m).M := by omega
        linarith [show (17 * i.val + 10 + 3) * (gridOf m).M = 13 * (gridOf m).M + i.val * (17 * (gridOf m).M) by ring]
      omega
  have hlt17 : (if b then 11 else 3) * (gridOf m).M + ((gridOf m).M - 1) < 17 * (gridOf m).M := by
    cases b <;> simp only [↓reduceIte, Bool.false_eq_true] <;> omega
  have hq : ((17 * i.val + (if b then 10 else 2) + 3) * (gridOf m).M - 1 - (gridOf m).M) / (17 * (gridOf m).M) = i.val := by
    rw [hsub, Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hlt17, zero_add]
  have hr : (((17 * i.val + (if b then 10 else 2) + 3) * (gridOf m).M - 1 - (gridOf m).M) % (17 * (gridOf m).M)) / (gridOf m).M =
      (if b then 11 else 3) := by
    rw [hsub, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt17,
        add_comm, Nat.add_mul_div_right _ _ hMp, Nat.div_eq_of_lt (by omega), zero_add]
  rw [hq, dite_eq_left i.isLt, hr]
  ext
  · rfl
  · cases b <;> simp

theorem select_fixedBlockOf {N_lap : Fin (m + 1) × Bool × Fin 7 → ℕ} (v : Vert m N_lap)
    (x : Circular.Param m) :
    select (labelOf N_lap) v x = uBlock (coordOf (fixedBlockOf v.1).1) (fixedBlockOf v.1).2 x := by
  have hMp : 0 < (gridOf m).M := (gridOf m).M_pos
  unfold fixedBlockOf; dsimp only
  by_cases hltM : v.1.val < (gridOf m).M
  · rw [ite_eq_left hltM]; dsimp only
    have hout : ∀ k : Fin m, inSwitchInterval k v.1 = false := by
      intro k; unfold inSwitchInterval; simp only [decide_eq_false_iff_not, not_or]
      constructor
      · intro ⟨h1, _⟩
        have : (gridOf m).M ≤ (17 * k.val + 1) * (gridOf m).M := Nat.le_mul_of_pos_left _ (by omega)
        omega
      · intro ⟨_, h1, _⟩
        have : (gridOf m).M ≤ (17 * m + 1) * (gridOf m).M := Nat.le_mul_of_pos_left _ (by omega)
        omega
    exact select_labelOf_out hout x
  · rw [ite_eq_right hltM]
    set q := (v.1.val - (gridOf m).M) / (17 * (gridOf m).M)
    set rem := ((v.1.val - (gridOf m).M) % (17 * (gridOf m).M)) / (gridOf m).M
    have hdiv := Nat.div_add_mod (v.1.val - (gridOf m).M) (17 * (gridOf m).M)
    have hdm := Nat.div_add_mod ((v.1.val - (gridOf m).M) % (17 * (gridOf m).M)) (gridOf m).M
    have hmod_lt : ((v.1.val - (gridOf m).M) % (17 * (gridOf m).M)) % (gridOf m).M < (gridOf m).M :=
      Nat.mod_lt _ hMp
    have hveq : v.1.val = (17 * q + 1 + rem) * (gridOf m).M + ((v.1.val - (gridOf m).M) % (17 * (gridOf m).M)) % (gridOf m).M := by
      have : v.1.val - (gridOf m).M = 17 * (gridOf m).M * q + ((gridOf m).M * rem +
          ((v.1.val - (gridOf m).M) % (17 * (gridOf m).M)) % (gridOf m).M) := by
        dsimp only [q, rem] at hdiv hdm ⊢; linarith
      have : (17 * q + 1 + rem) * (gridOf m).M = 17 * (gridOf m).M * q + (gridOf m).M * rem + (gridOf m).M := by ring
      omega
    have hrem_lt17 : rem < 17 := by
      have := Nat.mod_lt (v.1.val - (gridOf m).M) (by positivity : 0 < 17 * (gridOf m).M)
      dsimp only [rem]; exact Nat.div_lt_of_lt_mul (by linarith)
    by_cases hq : q < m + 1
    · rw [dite_eq_left hq]; dsimp only
      by_cases hr8 : 8 ≤ rem
      · rw [decide_eq_true hr8]
        have hout : ∀ k : Fin m, inSwitchInterval k v.1 = false := by
          intro k; unfold inSwitchInterval; simp only [decide_eq_false_iff_not, not_or]
          have hlo : (17 * q + 9) * (gridOf m).M ≤ v.1.val := by
            have := Nat.mul_le_mul_right (gridOf m).M (show 17 * q + 9 ≤ 17 * q + 1 + rem by omega); omega
          have hhi : v.1.val < (17 * (q + 1) + 1) * (gridOf m).M := by
            have := Nat.mul_le_mul_right (gridOf m).M (show 17 * q + 1 + rem + 1 ≤ 17 * (q + 1) + 1 by omega)
            rw [add_mul, one_mul] at this; omega
          constructor
          · intro ⟨hge_k, hlt_k⟩
            by_cases hqk : q < k.val
            · have : 17 * (q + 1) + 1 ≤ 17 * k.val + 1 := by omega
              have := Nat.mul_le_mul_right (gridOf m).M this; omega
            · have : 17 * k.val + 9 ≤ 17 * q + 9 := by omega
              have := Nat.mul_le_mul_right (gridOf m).M this; omega
          · intro ⟨_, hge_m, hlt_m⟩
            by_cases hqm : q = m
            · rw [hqm] at hlo; omega
            · have : 17 * (q + 1) + 1 ≤ 17 * m + 1 := by omega
              have := Nat.mul_le_mul_right (gridOf m).M this; omega
        exact select_labelOf_out hout x
      · rw [decide_eq_false hr8]
        have hin : inSwitchInterval (coordOf ⟨q, hq⟩) v.1 = true := by
          have hlo : (17 * q + 1) * (gridOf m).M ≤ v.1.val := by
            have h1 := Nat.mul_le_mul_right (gridOf m).M (Nat.le_add_right (17 * q + 1) rem)
            rw [hveq]; exact h1.trans (Nat.le_add_right _ _)
          have hhi : v.1.val < (17 * q + 9) * (gridOf m).M := by
            have hrem_lt8 : rem < 8 := Nat.lt_of_not_le hr8
            have h1 := Nat.mul_le_mul_right (gridOf m).M (show 17 * q + 1 + rem + 1 ≤ 17 * q + 9 by omega)
            rw [add_mul, one_mul] at h1; rw [hveq]; omega
          unfold inSwitchInterval coordOf; simp only [decide_eq_true_eq]
          by_cases hqm : q < m
          · rw [dite_eq_left hqm]; exact Or.inl ⟨hlo, hhi⟩
          · have hqeq : q = m := by omega
            have hlo' : (17 * m + 1) * (gridOf m).M ≤ v.1.val := by rwa [hqeq] at hlo
            have hhi' : v.1.val < (17 * m + 9) * (gridOf m).M := by rwa [hqeq] at hhi
            rw [dite_eq_right hqm]
            exact Or.inr ⟨rfl, hlo', hhi'⟩
        exact select_labelOf_in hin x
    · rw [dite_eq_right hq]; dsimp only
      have hout : ∀ k : Fin m, inSwitchInterval k v.1 = false := by
        intro k; unfold inSwitchInterval; simp only [decide_eq_false_iff_not, not_or]
        have hlo : (17 * (m + 1) + 1) * (gridOf m).M ≤ v.1.val := by
          have hqge : m + 1 ≤ q := Nat.le_of_not_lt hq
          have hle : 17 * (m + 1) + 1 ≤ 17 * q + 1 + rem :=
            (Nat.add_le_add_right (Nat.mul_le_mul_left 17 hqge) 1).trans (Nat.le_add_right _ _)
          have h1 := Nat.mul_le_mul_right (gridOf m).M hle
          rw [hveq]; exact h1.trans (Nat.le_add_right _ _)
        constructor
        · intro ⟨_, hlt⟩
          have : (17 * k.val + 9) * (gridOf m).M ≤ (17 * (m + 1) + 1) * (gridOf m).M :=
            Nat.mul_le_mul_right _ (by omega)
          omega
        · intro ⟨_, _, hlt⟩
          have : (17 * m + 9) * (gridOf m).M ≤ (17 * (m + 1) + 1) * (gridOf m).M :=
            Nat.mul_le_mul_right _ (by omega)
          omega
      exact select_labelOf_out hout x

theorem fixedBlockOf_eq_S0f {N_lap : Fin (m + 1) × Bool × Fin 7 → ℕ} (v : Vert m N_lap) :
    fixedBlockOf v.1 = (⟨0, Nat.succ_pos m⟩, false) ↔ v ∈ ivSet0 N_lap (⟨0, Nat.succ_pos m⟩, false) := by
  have hMp : 0 < (gridOf m).M := (gridOf m).M_pos
  have hm_pos : 0 < m := NeZero.pos m
  have hiv : v ∈ ivSet0 N_lap (⟨0, Nat.succ_pos m⟩, false) ↔
      (gridOf m).M ≤ v.1.val ∧ v.1.val < 9 * (gridOf m).M := by
    unfold ivSet0 ivOf
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, ↓reduceDIte, Nat.mul_zero, zero_add, one_mul]
    have hlt1 : 9 * (gridOf m).M < (17 * m + 1) * (gridOf m).M :=
      Nat.mul_lt_mul_of_pos_right (by omega : 9 < 17 * m + 1) hMp
    have hlt2 : (17 * m + 1) * (gridOf m).M < (17 * m + 9) * (gridOf m).M :=
      Nat.mul_lt_mul_of_pos_right (by omega) hMp
    have hm_ne : m ≠ 0 := NeZero.ne m
    by_cases h1 : (gridOf m).M ≤ v.1.val ∧ v.1.val < 9 * (gridOf m).M
    · simp [h1]
    · by_cases h2 : 9 * (gridOf m).M ≤ v.1.val ∧ v.1.val < (17 * m + 1) * (gridOf m).M
      · simp [h1, h2]
      · by_cases h3 : (17 * m + 1) * (gridOf m).M ≤ v.1.val ∧ v.1.val < (17 * m + 9) * (gridOf m).M
        · simp [h1, h2, h3, hm_ne]
        · simp [h1, h2, h3]
  rw [hiv]
  unfold fixedBlockOf; dsimp only
  constructor
  · intro h
    by_cases hltM : v.1.val < (gridOf m).M
    · rw [ite_eq_left hltM] at h; cases h
    · rw [ite_eq_right hltM] at h
      by_cases hq : (v.1.val - (gridOf m).M) / (17 * (gridOf m).M) < m + 1
      · rw [dite_eq_left hq] at h
        have hq0 : (v.1.val - (gridOf m).M) / (17 * (gridOf m).M) = 0 := congrArg (fun p => p.1.val) h
        have hb0 : decide (8 ≤ ((v.1.val - (gridOf m).M) % (17 * (gridOf m).M)) / (gridOf m).M) = false :=
          congrArg Prod.snd h
        rw [decide_eq_false_iff_not] at hb0
        have hdiv := Nat.div_add_mod (v.1.val - (gridOf m).M) (17 * (gridOf m).M)
        rw [hq0, mul_zero, zero_add] at hdiv
        have hdm := Nat.div_add_mod ((v.1.val - (gridOf m).M) % (17 * (gridOf m).M)) (gridOf m).M
        have hml := Nat.mod_lt ((v.1.val - (gridOf m).M) % (17 * (gridOf m).M)) hMp
        have hle7 : ((v.1.val - (gridOf m).M) % (17 * (gridOf m).M)) / (gridOf m).M ≤ 7 := by omega
        have hmul7 := Nat.mul_le_mul_left (gridOf m).M hle7
        omega
      · rw [dite_eq_right hq] at h; cases h
  · rintro ⟨hlo, hhi⟩
    rw [ite_eq_right (by omega : ¬ v.1.val < (gridOf m).M)]
    have hlt17 : v.1.val - (gridOf m).M < 17 * (gridOf m).M := by omega
    have hq0 : (v.1.val - (gridOf m).M) / (17 * (gridOf m).M) = 0 := Nat.div_eq_of_lt hlt17
    have hrlt : ((v.1.val - (gridOf m).M) % (17 * (gridOf m).M)) / (gridOf m).M < 8 := by
      rw [Nat.mod_eq_of_lt hlt17]
      exact Nat.div_lt_of_lt_mul (by omega)
    rw [hq0, dite_eq_left (Nat.succ_pos m)]
    ext
    · rfl
    · simp only [decide_eq_false_iff_not]; omega

theorem fixedBlockOf_eq_Smf {N_lap : Fin (m + 1) × Bool × Fin 7 → ℕ} (v : Vert m N_lap) :
    fixedBlockOf v.1 = (⟨m, Nat.lt_succ_self m⟩, false) ↔ v ∈ ivSet0 N_lap (⟨m, Nat.lt_succ_self m⟩, false) := by
  have hMp : 0 < (gridOf m).M := (gridOf m).M_pos
  have hm_pos : 0 < m := NeZero.pos m
  have hiv : v ∈ ivSet0 N_lap (⟨m, Nat.lt_succ_self m⟩, false) ↔
      (17 * m + 1) * (gridOf m).M ≤ v.1.val ∧ v.1.val < (17 * m + 9) * (gridOf m).M := by
    unfold ivSet0 ivOf
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, ↓reduceDIte, Nat.mul_zero, zero_add, one_mul]
    have hlt1 : 9 * (gridOf m).M < (17 * m + 1) * (gridOf m).M :=
      Nat.mul_lt_mul_of_pos_right (by omega : 9 < 17 * m + 1) hMp
    have hlt2 : (17 * m + 1) * (gridOf m).M < (17 * m + 9) * (gridOf m).M :=
      Nat.mul_lt_mul_of_pos_right (by omega) hMp
    have hm_ne : m ≠ 0 := NeZero.ne m
    by_cases h1 : (gridOf m).M ≤ v.1.val ∧ v.1.val < 9 * (gridOf m).M
    · simp only [h1, and_self, ↓reduceIte, Prod.mk.injEq, Fin.mk.injEq, and_true]
      exact ⟨fun h => absurd h.symm hm_ne, fun h => by omega⟩
    · by_cases h2 : 9 * (gridOf m).M ≤ v.1.val ∧ v.1.val < (17 * m + 1) * (gridOf m).M
      · simp [h1, h2]
      · by_cases h3 : (17 * m + 1) * (gridOf m).M ≤ v.1.val ∧ v.1.val < (17 * m + 9) * (gridOf m).M
        · simp [h1, h2, h3]
        · simp [h1, h2, h3]
  rw [hiv]
  unfold fixedBlockOf; dsimp only
  constructor
  · intro h
    by_cases hltM : v.1.val < (gridOf m).M
    · rw [ite_eq_left hltM] at h; cases h
    · rw [ite_eq_right hltM] at h
      by_cases hq : (v.1.val - (gridOf m).M) / (17 * (gridOf m).M) < m + 1
      · rw [dite_eq_left hq] at h
        have hqm : (v.1.val - (gridOf m).M) / (17 * (gridOf m).M) = m := congrArg (fun p => p.1.val) h
        have hb0 : decide (8 ≤ ((v.1.val - (gridOf m).M) % (17 * (gridOf m).M)) / (gridOf m).M) = false :=
          congrArg Prod.snd h
        rw [decide_eq_false_iff_not] at hb0
        have hdiv := Nat.div_add_mod (v.1.val - (gridOf m).M) (17 * (gridOf m).M)
        rw [hqm] at hdiv
        have hdm := Nat.div_add_mod ((v.1.val - (gridOf m).M) % (17 * (gridOf m).M)) (gridOf m).M
        have hml := Nat.mod_lt ((v.1.val - (gridOf m).M) % (17 * (gridOf m).M)) hMp
        have hle7 : ((v.1.val - (gridOf m).M) % (17 * (gridOf m).M)) / (gridOf m).M ≤ 7 := by omega
        have hmul7 := Nat.mul_le_mul_left (gridOf m).M hle7
        have h1 : (17 * m + 1) * (gridOf m).M = 17 * (gridOf m).M * m + (gridOf m).M := by ring
        have h2 : (17 * m + 9) * (gridOf m).M = 17 * (gridOf m).M * m + 8 * (gridOf m).M + (gridOf m).M := by ring
        omega
      · rw [dite_eq_right hq] at h; cases h
  · rintro ⟨hlo, hhi⟩
    have hgeM : (gridOf m).M ≤ v.1.val := by
      have : (gridOf m).M ≤ (17 * m + 1) * (gridOf m).M := Nat.le_mul_of_pos_left _ (by omega); omega
    rw [ite_eq_right (by omega : ¬ v.1.val < (gridOf m).M)]
    have hsub : v.1.val - (gridOf m).M = (v.1.val - (17 * m + 1) * (gridOf m).M) + m * (17 * (gridOf m).M) := by
      have : (17 * m + 1) * (gridOf m).M = m * (17 * (gridOf m).M) + (gridOf m).M := by ring
      omega
    have hlt8 : v.1.val - (17 * m + 1) * (gridOf m).M < 8 * (gridOf m).M := by
      have : (17 * m + 9) * (gridOf m).M = (17 * m + 1) * (gridOf m).M + 8 * (gridOf m).M := by ring
      omega
    have hqm : (v.1.val - (gridOf m).M) / (17 * (gridOf m).M) = m := by
      rw [hsub, Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt (by omega), zero_add]
    have hrm : ((v.1.val - (gridOf m).M) % (17 * (gridOf m).M)) / (gridOf m).M < 8 := by
      rw [hsub, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
      exact Nat.div_lt_of_lt_mul (by omega)
    rw [hqm, dite_eq_left (Nat.lt_succ_self m)]
    ext
    · rfl
    · simp only [decide_eq_false_iff_not]; omega

theorem fixedBlockOf_eq_Smt {N_lap : Fin (m + 1) × Bool × Fin 7 → ℕ} (v : Vert m N_lap) :
    fixedBlockOf v.1 = (⟨m, Nat.lt_succ_self m⟩, true) ↔ v ∈ ivSet0 N_lap (⟨m, Nat.lt_succ_self m⟩, true) := by
  have hMp : 0 < (gridOf m).M := (gridOf m).M_pos
  have hm_pos : 0 < m := NeZero.pos m
  have hiv : v ∈ ivSet0 N_lap (⟨m, Nat.lt_succ_self m⟩, true) ↔
      (17 * m + 9) * (gridOf m).M ≤ v.1.val ∨ v.1.val < (gridOf m).M := by
    unfold ivSet0 ivOf
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, ↓reduceDIte, Nat.mul_zero, zero_add, one_mul]
    have hlt1 : 9 * (gridOf m).M < (17 * m + 1) * (gridOf m).M :=
      Nat.mul_lt_mul_of_pos_right (by omega : 9 < 17 * m + 1) hMp
    have hlt2 : (17 * m + 1) * (gridOf m).M < (17 * m + 9) * (gridOf m).M :=
      Nat.mul_lt_mul_of_pos_right (by omega) hMp
    have hm_ne : m ≠ 0 := NeZero.ne m
    by_cases h1 : (gridOf m).M ≤ v.1.val ∧ v.1.val < 9 * (gridOf m).M
    · simp [h1]; omega
    · by_cases h2 : 9 * (gridOf m).M ≤ v.1.val ∧ v.1.val < (17 * m + 1) * (gridOf m).M
      · simp only [h1, ↓reduceIte, h2, Prod.mk.injEq, Fin.mk.injEq, and_true]
        exact ⟨fun h => absurd h.symm hm_ne, fun h => by omega⟩
      · by_cases h3 : (17 * m + 1) * (gridOf m).M ≤ v.1.val ∧ v.1.val < (17 * m + 9) * (gridOf m).M
        · simp [h1, h2, h3]; omega
        · simp [h1, h2, h3]; omega
  rw [hiv]
  unfold fixedBlockOf; dsimp only
  constructor
  · intro h
    by_cases hltM : v.1.val < (gridOf m).M
    · exact Or.inr hltM
    · rw [ite_eq_right hltM] at h
      by_cases hq : (v.1.val - (gridOf m).M) / (17 * (gridOf m).M) < m + 1
      · rw [dite_eq_left hq] at h
        have hqm : (v.1.val - (gridOf m).M) / (17 * (gridOf m).M) = m := congrArg (fun p => p.1.val) h
        have hb1 : decide (8 ≤ ((v.1.val - (gridOf m).M) % (17 * (gridOf m).M)) / (gridOf m).M) = true :=
          congrArg Prod.snd h
        rw [decide_eq_true_eq] at hb1
        have hdiv := Nat.div_add_mod (v.1.val - (gridOf m).M) (17 * (gridOf m).M)
        rw [hqm] at hdiv
        have hdm := Nat.div_add_mod ((v.1.val - (gridOf m).M) % (17 * (gridOf m).M)) (gridOf m).M
        have hmul8 := Nat.mul_le_mul_left (gridOf m).M hb1
        have h2 : (17 * m + 9) * (gridOf m).M = 17 * (gridOf m).M * m + 8 * (gridOf m).M + (gridOf m).M := by ring
        left; omega
      · left
        have hge : m + 1 ≤ (v.1.val - (gridOf m).M) / (17 * (gridOf m).M) := by omega
        have hdiv := Nat.div_add_mod (v.1.val - (gridOf m).M) (17 * (gridOf m).M)
        have hmul := Nat.mul_le_mul_left (17 * (gridOf m).M) hge
        have h2 : (17 * m + 9) * (gridOf m).M ≤ 17 * (gridOf m).M * (m + 1) + (gridOf m).M := by
          have : 17 * (gridOf m).M * (m + 1) + (gridOf m).M = (17 * m + 18) * (gridOf m).M := by ring
          rw [this]; exact Nat.mul_le_mul_right _ (by omega)
        omega
  · intro h
    rcases h with hge | hltM
    · have hgeM : (gridOf m).M ≤ v.1.val := by
        have : (gridOf m).M ≤ (17 * m + 9) * (gridOf m).M := Nat.le_mul_of_pos_left _ (by omega); omega
      rw [ite_eq_right (by omega : ¬ v.1.val < (gridOf m).M)]
      by_cases hq : (v.1.val - (gridOf m).M) / (17 * (gridOf m).M) < m + 1
      · rw [dite_eq_left hq]
        have hdiv := Nat.div_add_mod (v.1.val - (gridOf m).M) (17 * (gridOf m).M)
        have hmodlt := Nat.mod_lt (v.1.val - (gridOf m).M) (by positivity : 0 < 17 * (gridOf m).M)
        have hqm : (v.1.val - (gridOf m).M) / (17 * (gridOf m).M) = m := by
          have h1 : (17 * m + 9) * (gridOf m).M = 17 * (gridOf m).M * m + 8 * (gridOf m).M + (gridOf m).M := by ring
          by_contra hne
          have hle : (v.1.val - (gridOf m).M) / (17 * (gridOf m).M) + 1 ≤ m := by omega
          have := Nat.mul_le_mul_left (17 * (gridOf m).M) hle
          rw [mul_add, mul_one] at this; omega
        have hr8 : 8 ≤ ((v.1.val - (gridOf m).M) % (17 * (gridOf m).M)) / (gridOf m).M := by
          have h1 : (17 * m + 9) * (gridOf m).M = 17 * (gridOf m).M * m + 8 * (gridOf m).M + (gridOf m).M := by ring
          rw [hqm] at hdiv
          have hge8 : 8 * (gridOf m).M ≤ (v.1.val - (gridOf m).M) % (gridOf m).M +
              ((v.1.val - (gridOf m).M) % (17 * (gridOf m).M) - (v.1.val - (gridOf m).M) % (gridOf m).M) := by
            have := Nat.mod_le ((v.1.val - (gridOf m).M) % (17 * (gridOf m).M)) (gridOf m).M
            omega
          have hge8' : 8 * (gridOf m).M ≤ (v.1.val - (gridOf m).M) % (17 * (gridOf m).M) := by omega
          exact (Nat.le_div_iff_mul_le hMp).mpr hge8'
        ext
        · exact hqm
        · simp only [decide_eq_true_eq]; exact hr8
      · rw [dite_eq_right hq]
    · rw [ite_eq_left hltM]

omit [NeZero m] in
private theorem prev_plain_of_site (s : Fin (gridOf m).B) (hs : 0 < s.val) :
    mainRole ((gridOf m).mainPrev ((gridOf m).siteIdx s)) = .plain := by
  have hM := (gridOf m).M_ge
  have hMp : 0 < (gridOf m).M := by omega
  have hpos : 0 < ((gridOf m).siteIdx s).val := Nat.mul_pos hs hMp
  have hval : ((gridOf m).mainPrev ((gridOf m).siteIdx s)).val = (s.val - 1) * (gridOf m).M + ((gridOf m).M - 1) := by
    rw [(gridOf m).mainPrev_val_pos hpos]
    change s.val * (gridOf m).M - 1 = _
    have : s.val * (gridOf m).M = (s.val - 1) * (gridOf m).M + (gridOf m).M := by
      have : s.val = (s.val - 1) + 1 := by omega
      conv_lhs => rw [this, add_mul, one_mul]
    omega
  have hmod : ((gridOf m).mainPrev ((gridOf m).siteIdx s)).val % (gridOf m).M = (gridOf m).M - 1 := by
    rw [hval, add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
  exact mainRole_plain_of_mod_ne _ (by omega) (by omega)

omit [NeZero m] in
theorem prev_plain_of_mark (i : Fin (m + 1)) (b : Bool) (a : Fin 7) :
    mainRole ((gridOf m).mainPrev ((gridOf m).siteIdx (markSite i b a))) = .plain :=
  prev_plain_of_site (markSite i b a) (by unfold markSite; cases b <;> simp)

omit [NeZero m] in
theorem prev_plain_of_sw (i : Fin (m + 1)) (b : Bool) :
    mainRole ((gridOf m).mainPrev ((gridOf m).siteIdx (swSite i b))) = .plain :=
  prev_plain_of_site (swSite i b) (by unfold swSite; cases b <;> simp)

omit [NeZero m] in
private theorem mainPrev_mainNext_eq (p : Fin (gridOf m).P) :
    (gridOf m).mainPrev ((gridOf m).mainNext p) = p := by
  have hP := (gridOf m).P_ge
  apply Fin.ext
  by_cases h : p.val + 1 < (gridOf m).P
  · rw [(gridOf m).mainPrev_val_pos (by rw [(gridOf m).mainNext_val_lt h]; omega),
        (gridOf m).mainNext_val_lt h]; omega
  · have heq : p.val + 1 = (gridOf m).P := by omega
    rw [(gridOf m).mainPrev_val_zero ((gridOf m).mainNext_val_last heq)]; omega

omit [NeZero m] in
theorem isFixedMain_eq_false_iff (p : Fin (gridOf m).P) :
    isFixedMain p = false ↔
      ∃ (i : Fin (m + 1)) (b : Bool),
        p = (gridOf m).siteIdx (markSite i b ⟨3, by decide⟩) ∨
        p = (gridOf m).mainPrev ((gridOf m).siteIdx (markSite i b ⟨3, by decide⟩)) := by
  unfold isFixedMain
  constructor
  · intro hf
    cases hr : mainRole p with
    | mark i b a =>
      rw [hr] at hf; simp only [decide_eq_false_iff_not, not_not] at hf
      have ha3 : a = ⟨3, by decide⟩ := Fin.ext hf
      rw [ha3] at hr
      exact ⟨i, b, Or.inl ((mainRole_eq_mark_iff p i b ⟨3, by decide⟩).mp hr)⟩
    | _ =>
      rw [hr] at hf; dsimp only at hf
      cases hr' : mainRole ((gridOf m).mainNext p) with
      | mark i b a =>
        rw [hr'] at hf; simp only [decide_eq_false_iff_not, not_not] at hf
        have ha3 : a = ⟨3, by decide⟩ := Fin.ext hf
        rw [ha3] at hr'
        have hp := (mainRole_eq_mark_iff ((gridOf m).mainNext p) i b ⟨3, by decide⟩).mp hr'
        exact ⟨i, b, Or.inr (by rw [← mainPrev_mainNext_eq p, hp])⟩
      | _ => rw [hr'] at hf; cases hf
  · rintro ⟨i, b, rfl | rfl⟩
    · rw [mainRole_markSite]; simp
    · rw [prev_plain_of_mark, (gridOf m).mainNext_mainPrev, mainRole_markSite]; simp

omit [NeZero m] in
theorem slotCount_fixed_eq {N : ℕ} (N_mid : Fin (m + 1) × Bool → ℕ) {p : Fin (gridOf m).P}
    (hf : isFixedMain p = true) :
    slotCount (flowLapCount N N_mid) p = slotCount (flowLapCount N (fun _ => 1)) p := by
  unfold slotCount
  cases hr : mainRole p with
  | mark i b a =>
    have ha3 : a.val ≠ 3 := by unfold isFixedMain at hf; rw [hr] at hf; simpa using hf
    dsimp only; unfold flowLapCount; split_ifs <;> rfl
  | _ => rfl

abbrev fixedToBase {N : ℕ} (N_mid : Fin (m + 1) × Bool → ℕ)
    (v : Vert m (flowLapCount N N_mid)) (hv : isFixedMain v.1 = true) :
    Vert m (flowLapCount N (fun _ => 1)) :=
  ⟨v.1, ⟨v.2.val, lt_of_lt_of_eq v.2.isLt (slotCount_fixed_eq N_mid hv)⟩⟩

theorem select_a3_block {N_lap : Fin (m + 1) × Bool × Fin 7 → ℕ} (i : Fin (m + 1)) (b : Bool)
    (v : Vert m N_lap)
    (hv : v.1 = (gridOf m).siteIdx (markSite i b ⟨3, by decide⟩) ∨
          v.1 = (gridOf m).mainPrev ((gridOf m).siteIdx (markSite i b ⟨3, by decide⟩)))
    (x : Circular.Param m) :
    select (labelOf N_lap) v x = uBlock (coordOf i) b x := by
  rw [select_fixedBlockOf]
  rcases hv with h1 | h2
  · rw [h1, fixedBlockOf_markSite]
  · rw [h2, fixedBlockOf_mainPrev_mark3]

omit [NeZero m] in
private theorem sum_fixedBlock_eq {N : ℕ} (N_mid : Fin (m + 1) × Bool → ℕ) (ib : Fin (m + 1) × Bool)
    (f1 : Vert m (flowLapCount N N_mid) → ℝ)
    (f2 : Vert m (flowLapCount (m := m) N (fun _ => 1)) → ℝ)
    (hfg : ∀ v (hv : isFixedMain v.1 = true), fixedBlockOf v.1 = ib →
      f1 v = f2 (fixedToBase N_mid v hv)) :
    ∑ v ∈ Finset.univ.filter (fun v : Vert m (flowLapCount N N_mid) => isFixedMain v.1 = true ∧ fixedBlockOf v.1 = ib), f1 v =
    ∑ v ∈ Finset.univ.filter (fun v : Vert m (flowLapCount (m := m) N (fun _ => 1)) => isFixedMain v.1 = true ∧ fixedBlockOf v.1 = ib), f2 v := by
  rw [Finset.sum_filter, Finset.sum_filter, Fintype.sum_sigma, Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro p _
  by_cases hpf : isFixedMain p = true ∧ fixedBlockOf p = ib
  · simp only [hpf, and_self, ↓reduceIte]
    refine Finset.sum_equiv (Fin.castOrderIso (slotCount_fixed_eq N_mid hpf.1)).toEquiv (by simp) ?_
    intro k _
    exact (hfg ⟨p, k⟩ hpf.1 hpf.2).trans (congrArg f2 (vert_ext rfl rfl))
  · simp only [hpf, ↓reduceIte, Finset.sum_const_zero]

end VertexPartition1

/-! ### Section 3: Modular Assembly `FlowData1` & `to_subdivInput` -/

section FlowAssembly1

variable {m : ℕ} [NeZero m]

/-- Modular bundle for a fixed `N ≥ 1` Copy-1 (`V4.Dual`) configuration. -/
structure FlowData1 (m : ℕ) [NeZero m] (pg : V3.PerturbedGrid (gridOf m)) (r : ℝ) where
  hr_pos : 0 < r
  hsep : Separated r (specAxis pg)
  hmain_out : ∀ p : Fin (gridOf m).P, Outside r (specAxis pg) (pg.mainDir p)
  hlap_out : ∀ (s : Fin (gridOf m).B) (l : Fin (gridOf m).K),
    (∀ idx : SpecIdx m, specSiteLap idx ≠ (s, l)) → Outside r (specAxis pg) (pg.lapDir s l)
  bc : BendChoice pg r
  mm : MarkMargin bc
  hclear_mm : ∀ a : Anchor m, a ≠ .main (p1_clear1 m) → a ≠ .main (p2_clear1 m) →
    ∀ x : E m, ‖x - anchorPt pg bc.θ a‖ < mm.δ →
    inner ℝ (pg.gapNormal (m := m) (s_clear1 m)) (x - pg.mainPt (p2_clear1 m)) < 0
  r_tgt : ℝ
  fl : ∀ (i : Fin (m + 1)) (b : Bool), DualFlowData (m := m) (β_of_pos m) (β_of_lt m) i b r_tgt
  N : ℕ
  hN : 1 ≤ N
  N_mid : Fin (m + 1) × Bool → ℕ
  hN_mid_pos : ∀ ib, 1 ≤ N_mid ib
  M_0 : ℝ
  hM0_pos : 0 < M_0
  -- Active change patches (`a = 0` with `τ = 1 / N`, `a = 4` with `τ = -1 / N`)
  himm_ch0 : ∀ i b, Immersed
    (flowPatchFwd pg i b ⟨0, by decide⟩ (fun τ => adjust (coordOf i) ((fl i b).mult τ)) (1 / (N : ℝ)))
    (normal (pg.lapDir (markSite i b ⟨0, by decide⟩) ⟨1, by have := (gridOf m).K_ge; omega⟩)
      (flowPatchFwd pg i b ⟨0, by decide⟩ (fun τ => adjust (coordOf i) ((fl i b).mult τ)) (1 / (N : ℝ))))
  himm_ch4 : ∀ i b, Immersed
    (flowPatchFwd pg i b ⟨4, by decide⟩ (fun τ => adjust (coordOf i) ((fl i b).mult τ)) (-(1 / (N : ℝ))))
    (normal (pg.lapDir (markSite i b ⟨4, by decide⟩) ⟨1, by have := (gridOf m).K_ge; omega⟩)
      (flowPatchFwd pg i b ⟨4, by decide⟩ (fun τ => adjust (coordOf i) ((fl i b).mult τ)) (-(1 / (N : ℝ)))))
  mr_ch0 : ∀ i b, MarkRealization pg (markSite i b ⟨0, by decide⟩) N
    (fun l => if l.val = 1 then
      normal (pg.lapDir (markSite i b ⟨0, by decide⟩) ⟨1, by have := (gridOf m).K_ge; omega⟩)
        (flowPatchFwd pg i b ⟨0, by decide⟩ (fun τ => adjust (coordOf i) ((fl i b).mult τ)) (1 / (N : ℝ))) 0
      else pg.lapDir (markSite i b ⟨0, by decide⟩) l) mm.δ
  mr_ch4 : ∀ i b, MarkRealization pg (markSite i b ⟨4, by decide⟩) N
    (fun l => if l.val = 1 then
      normal (pg.lapDir (markSite i b ⟨4, by decide⟩) ⟨1, by have := (gridOf m).K_ge; omega⟩)
        (flowPatchFwd pg i b ⟨4, by decide⟩ (fun τ => adjust (coordOf i) ((fl i b).mult τ)) (-(1 / (N : ℝ)))) 0
      else pg.lapDir (markSite i b ⟨4, by decide⟩) l) mm.δ
  mr_idle : ∀ i b (a : Fin 7), a.val ≠ 0 → a.val ≠ 3 → a.val ≠ 4 →
    MarkRealization pg (markSite i b a) 1 (pg.lapDir (markSite i b a)) mm.δ
  a0 : Fin (m + 1) × Bool → ℝ
  b0 : Fin (m + 1) × Bool → ℝ
  ha0_pos : ∀ ib, 0 < a0 ib
  hb0_pos : ∀ ib, 0 < b0 ib
  hrep_bal : ∀ ib,
    have hK := (gridOf m).K_ge
    let s := markSite ib.1 ib.2 ⟨3, by decide⟩
    a0 ib • (pg.lapDir (m := m) s ⟨1, by omega⟩ - pg.lapDir s ⟨0, by omega⟩) +
    b0 ib • (pg.lapDir (m := m) s ⟨3, by omega⟩ - pg.lapDir s ⟨2, by omega⟩) =
    pg.lapDir (m := m) s ⟨2, by omega⟩ - pg.lapDir s ⟨1, by omega⟩
  mr_mid_dummy : ∀ i b, MarkRealization pg (markSite i b ⟨3, by decide⟩) 1
    (pg.lapDir (markSite i b ⟨3, by decide⟩)) mm.δ
  mr_mid : ∀ i b, MarkRealization pg (markSite i b ⟨3, by decide⟩) (N_mid (i, b))
    (pg.lapDir (markSite i b ⟨3, by decide⟩)) mm.δ
  H : Fin (m + 1) × Bool → U m → ℝ
  hH_crit : ∀ ib, Critical (H ib)
  himm_rep1 : ∀ ib,
    have hK := (gridOf m).K_ge
    let s := markSite ib.1 ib.2 ⟨3, by decide⟩
    let q := V3.sphRep1 (pg.lapDir s ⟨0, by omega⟩) (pg.lapDir s ⟨1, by omega⟩)
      (markFrame pg ib.1 ib.2 ⟨3, by decide⟩ ⟨1, by omega⟩) (a0 ib) (H ib)
    Immersed q (normal (pg.lapDir s ⟨1, by omega⟩) q)
  himm_rep2 : ∀ ib,
    have hK := (gridOf m).K_ge
    let s := markSite ib.1 ib.2 ⟨3, by decide⟩
    let q := V3.sphRep2 (pg.lapDir s ⟨2, by omega⟩) (pg.lapDir s ⟨3, by omega⟩)
      (markFrame pg ib.1 ib.2 ⟨3, by decide⟩ ⟨2, by omega⟩) (b0 ib) (H ib)
    Immersed q (normal (pg.lapDir s ⟨2, by omega⟩) q)
  U_round : Set (E m)
  hU_main : ∀ p : Fin (gridOf m).P, pg.mainDir p ∈ U_round
  hU_lap : ∀ (s : Fin (gridOf m).B) (l : Fin (gridOf m).K),
    (∀ idx : SpecIdx m, specSiteLap idx ≠ (s, l)) → pg.lapDir s l ∈ U_round
  hU_pflip : ∀ (s : Fin (gridOf m).B) (j : Fin 2),
    V3.pFlipDir (pg.mainDirAng ((gridOf m).gapLeft s) + π / 2) bc.θ j ∈ U_round
  hU_qbend : ∀ (i : Fin m) (_hi : 0 < i.val) (isOut : Bool) (j : Fin 7),
    let s := qbendGap i isOut
    V3.qDir (pg.mainDirAng ((gridOf m).gapLeft s) + π / 2) bc.θ (V3.qbendSign isOut) (V3.perpAxis i) j ∈ U_round
  hU_dirIn : ∀ (s : Fin (gridOf m).B) (C : E m), ‖C - pg.mainPt ((gridOf m).siteIdx s)‖ < mm.δ →
    unitChord (pg.mainPt ((gridOf m).mainPrev ((gridOf m).siteIdx s))) C ∈ U_round
  hU_dirOut : ∀ (s : Fin (gridOf m).B) (C : E m), ‖C - pg.mainPt ((gridOf m).siteIdx s)‖ < mm.δ →
    unitChord C (pg.mainPt ((gridOf m).mainNext ((gridOf m).siteIdx s))) ∈ U_round
  F : Gauge (m + 1)
  hF_sm : SmoothNorm F
  hF_round : ∀ x ∈ U_round, (F : E m → ℝ) =ᶠ[𝓝 x] fun y => ‖y‖
  hF_ch0 : ∀ i b,
    have hK := (gridOf m).K_ge
    let q := flowPatchFwd pg i b ⟨0, by decide⟩ (fun τ => adjust (coordOf i) ((fl i b).mult τ)) (1 / (N : ℝ))
    momentum F ∘ normal (pg.lapDir (markSite i b ⟨0, by decide⟩) ⟨1, by omega⟩) q =ᶠ[𝓝 0] form q
  hF_ch4 : ∀ i b,
    have hK := (gridOf m).K_ge
    let q := flowPatchFwd pg i b ⟨4, by decide⟩ (fun τ => adjust (coordOf i) ((fl i b).mult τ)) (-(1 / (N : ℝ)))
    momentum F ∘ normal (pg.lapDir (markSite i b ⟨4, by decide⟩) ⟨1, by omega⟩) q =ᶠ[𝓝 0] form q
  hF_idle : ∀ i b (a : Fin 7), a.val ≠ 0 → a.val ≠ 3 → a.val ≠ 4 →
    have hK := (gridOf m).K_ge
    (F : E m → ℝ) =ᶠ[𝓝 (pg.lapDir (markSite i b a) ⟨1, by omega⟩)] fun y => ‖y‖
  hF_rep1 : ∀ ib,
    have hK := (gridOf m).K_ge
    let s := markSite ib.1 ib.2 ⟨3, by decide⟩
    let q := V3.sphRep1 (pg.lapDir s ⟨0, by omega⟩) (pg.lapDir s ⟨1, by omega⟩)
      (markFrame pg ib.1 ib.2 ⟨3, by decide⟩ ⟨1, by omega⟩) (a0 ib) (H ib)
    momentum F ∘ normal (pg.lapDir s ⟨1, by omega⟩) q =ᶠ[𝓝 0] form q
  hF_rep2 : ∀ ib,
    have hK := (gridOf m).K_ge
    let s := markSite ib.1 ib.2 ⟨3, by decide⟩
    let q := V3.sphRep2 (pg.lapDir s ⟨2, by omega⟩) (pg.lapDir s ⟨3, by omega⟩)
      (markFrame pg ib.1 ib.2 ⟨3, by decide⟩ ⟨2, by omega⟩) (b0 ib) (H ib)
    momentum F ∘ normal (pg.lapDir s ⟨2, by omega⟩) q =ᶠ[𝓝 0] form q

namespace FlowData1

variable {pg : V3.PerturbedGrid (gridOf m)} {r : ℝ} (d : FlowData1 m pg r)

def chPatch0 (i : Fin (m + 1)) (b : Bool) : U m → E m :=
  flowPatchFwd pg i b ⟨0, by decide⟩ (fun τ => adjust (coordOf i) ((d.fl i b).mult τ)) (1 / (d.N : ℝ))

def chPatch4 (i : Fin (m + 1)) (b : Bool) : U m → E m :=
  flowPatchFwd pg i b ⟨4, by decide⟩ (fun τ => adjust (coordOf i) ((d.fl i b).mult τ)) (-(1 / (d.N : ℝ)))

def w_ch0 (i : Fin (m + 1)) (b : Bool) : Fin (gridOf m).K → E m := fun l =>
  if l.val = 1 then
    normal (pg.lapDir (markSite i b ⟨0, by decide⟩) ⟨1, by have := (gridOf m).K_ge; omega⟩) (d.chPatch0 i b) 0
  else pg.lapDir (markSite i b ⟨0, by decide⟩) l

def w_ch4 (i : Fin (m + 1)) (b : Bool) : Fin (gridOf m).K → E m := fun l =>
  if l.val = 1 then
    normal (pg.lapDir (markSite i b ⟨4, by decide⟩) ⟨1, by have := (gridOf m).K_ge; omega⟩) (d.chPatch4 i b) 0
  else pg.lapDir (markSite i b ⟨4, by decide⟩) l

def w_all : (Fin (m + 1) × Bool × Fin 7) → Fin (gridOf m).K → E m := fun t =>
  if t.2.2.val = 0 then d.w_ch0 t.1 t.2.1
  else if t.2.2.val = 4 then d.w_ch4 t.1 t.2.1
  else pg.lapDir (markSite t.1 t.2.1 t.2.2)

abbrev mkPoly (N_mid : Fin (m + 1) × Bool → ℕ)
    (mr_m : ∀ i b, MarkRealization pg (markSite i b ⟨3, by decide⟩) (N_mid (i, b))
      (pg.lapDir (markSite i b ⟨3, by decide⟩)) d.mm.δ)
    (c_sw : ℝ) (hc : 0 < c_sw) : PolyInput pg r where
  bc := d.bc
  mm := d.mm
  hmain_out := d.hmain_out
  hlap_out := d.hlap_out
  N_lap := flowLapCount d.N N_mid
  w_mark := d.w_all
  mr := fun t =>
    if h0 : t.2.2.val = 0 then
      have ha : t.2.2 = ⟨0, by decide⟩ := Fin.ext h0
      castMR (congrArg (markSite t.1 t.2.1) ha.symm)
        (by unfold flowLapCount; rw [ite_eq_left (Or.inl h0)])
        (by unfold w_all; rw [ite_eq_left h0]; rfl) (d.mr_ch0 t.1 t.2.1)
    else if h4 : t.2.2.val = 4 then
      have ha : t.2.2 = ⟨4, by decide⟩ := Fin.ext h4
      castMR (congrArg (markSite t.1 t.2.1) ha.symm)
        (by unfold flowLapCount; rw [ite_eq_left (Or.inr h4)])
        (by unfold w_all; rw [ite_eq_right h0, ite_eq_left h4]; rfl) (d.mr_ch4 t.1 t.2.1)
    else if h3 : t.2.2.val = 3 then
      have ha : t.2.2 = ⟨3, by decide⟩ := Fin.ext h3
      castMR (congrArg (markSite t.1 t.2.1) ha.symm)
        (by unfold flowLapCount; rw [ite_eq_right (by omega), ite_eq_left h3])
        (by unfold w_all; rw [ite_eq_right h0, ite_eq_right h4, ha]) (mr_m t.1 t.2.1)
    else
      castMR rfl
        (by unfold flowLapCount; rw [ite_eq_right (by omega), ite_eq_right h3])
        (by unfold w_all; rw [ite_eq_right h0, ite_eq_right h4]) (d.mr_idle t.1 t.2.1 t.2.2 h0 h3 h4)
  c_sw := c_sw
  hc_sw := hc

abbrev pi_base : PolyInput pg r := d.mkPoly (fun _ => 1) d.mr_mid_dummy 1 one_pos

abbrev pi : PolyInput pg r :=
  d.mkPoly d.N_mid d.mr_mid (d.M_0 / swCentralDual (β_of m) m)
    (div_pos d.hM0_pos (swCentralDual_pos (β_of_pos m) (β_of_lt m) m))

def patchFixed (v : Vert m (flowLapCount d.N (fun _ => 1))) (u : U m) : E m :=
  let st := flowStage d.fl d.N (fun _ => 1) v u
  match mainRole v.1 with
  | .mark i b a =>
    if v.2.val < flowLapCount d.N (fun _ => 1) (i, b, a) * (gridOf m).K then
      if a.val = 0 ∧ v.2.val % (gridOf m).K = 1 then d.chPatch0 i b st
      else if a.val = 4 ∧ v.2.val % (gridOf m).K = 1 then d.chPatch4 i b st
      else V3.sphChart (d.pi_base.momDir v) (frameOf d.pi_base.momDir d.bc.θ pg v) st
    else V3.sphChart (d.pi_base.momDir v) (frameOf d.pi_base.momDir d.bc.θ pg v) st
  | _ => V3.sphChart (d.pi_base.momDir v) (frameOf d.pi_base.momDir d.bc.θ pg v) st

def patch (v : Vert m (flowLapCount d.N d.N_mid)) (u : U m) : E m :=
  have hK := (gridOf m).K_ge
  let st := flowStage d.fl d.N d.N_mid v u
  match mainRole v.1 with
  | .mark i b a =>
    if v.2.val < flowLapCount d.N d.N_mid (i, b, a) * (gridOf m).K then
      if a.val = 0 ∧ v.2.val % (gridOf m).K = 1 then d.chPatch0 i b st
      else if a.val = 4 ∧ v.2.val % (gridOf m).K = 1 then d.chPatch4 i b st
      else if a.val = 3 ∧ v.2.val % (gridOf m).K = 1 then
        V3.sphRep1 (pg.lapDir (markSite i b ⟨3, by decide⟩) ⟨0, by omega⟩)
          (pg.lapDir (markSite i b ⟨3, by decide⟩) ⟨1, by omega⟩)
          (markFrame pg i b ⟨3, by decide⟩ ⟨1, by omega⟩) (d.a0 (i, b)) (d.H (i, b)) st
      else if a.val = 3 ∧ v.2.val % (gridOf m).K = 2 then
        V3.sphRep2 (pg.lapDir (markSite i b ⟨3, by decide⟩) ⟨2, by omega⟩)
          (pg.lapDir (markSite i b ⟨3, by decide⟩) ⟨3, by omega⟩)
          (markFrame pg i b ⟨3, by decide⟩ ⟨2, by omega⟩) (d.b0 (i, b)) (d.H (i, b)) st
      else V3.sphChart (d.pi.momDir v) (frameOf d.pi.momDir d.bc.θ pg v) st
    else V3.sphChart (d.pi.momDir v) (frameOf d.pi.momDir d.bc.θ pg v) st
  | _ => V3.sphChart (d.pi.momDir v) (frameOf d.pi.momDir d.bc.θ pg v) st

def Q (v : Vert m (flowLapCount d.N d.N_mid)) (x : Circular.Param m) : E m :=
  match mainRole v.1 with
  | .sw i b =>
    let φ := pg.mainAng ((gridOf m).siteIdx (swSite i b))
    d.pi.Q0 v + d.pi.c_sw • V3.swShift (β_of m) (V3.left2 φ) (-V3.dir2 φ) (if b then 1 else -1)
      (swAngleOf (β_of m) i b x)
  | _ => d.pi.Q0 v

theorem Q_zero (v : Vert m (flowLapCount d.N d.N_mid)) : d.Q v 0 = d.pi.Q0 v := by
  unfold Q
  cases hr : mainRole v.1 with
  | sw i b =>
    dsimp only
    rw [swAngleOf_zero, V3.swShift_zero, smul_zero, add_zero]
  | _ => rfl

def L_mid_total (ib : Fin (m + 1) × Bool) : ℝ :=
  (d.mr_mid ib.1 ib.2).lenIn + (d.mr_mid ib.1 ib.2).lenOut + (d.mr_mid ib.1 ib.2).totalLapLen

def C_rep (ib : Fin (m + 1) × Bool) : ℝ :=
  have hK := (gridOf m).K_ge
  let s := markSite ib.1 ib.2 ⟨3, by decide⟩
  d.a0 ib * (1 - inner ℝ (pg.lapDir (m := m) s ⟨1, by omega⟩) (pg.lapDir s ⟨0, by omega⟩)) *
    (∑ r_idx ∈ Finset.range (d.N_mid ib), (d.mr_mid ib.1 ib.2).lapEdgeLen (r_idx * (gridOf m).K + 1)) +
  d.b0 ib * (1 - inner ℝ (pg.lapDir (m := m) s ⟨2, by omega⟩) (pg.lapDir s ⟨3, by omega⟩)) *
    (∑ r_idx ∈ Finset.range (d.N_mid ib), (d.mr_mid ib.1 ib.2).lapEdgeLen (r_idx * (gridOf m).K + 2))

def S_fixed (ib : Fin (m + 1) × Bool) : Finset (Vert m (flowLapCount d.N (fun _ => 1))) :=
  Finset.univ.filter (fun v => isFixedMain v.1 = true ∧ fixedBlockOf v.1 = ib)

def R_fixed (ib : Fin (m + 1) × Bool) (u : U m) : ℝ :=
  ∑ v ∈ d.S_fixed ib, d.pi_base.lenOf v *
    (inner ℝ (d.pi_base.velDir v) (d.patchFixed v u) - inner ℝ (d.pi_base.velDir v) (d.patchFixed v 0))

theorem flowStage_regular (N_mid' : Fin (m + 1) × Bool → ℕ) (v : Vert m (flowLapCount d.N N_mid')) :
    Regular (flowStage d.fl d.N N_mid' v) := by
  have hK := (gridOf m).K_ge
  have hKp : 0 < (gridOf m).K := by omega
  have hN_gt : 0 < d.N := by have := d.hN; omega
  have hN_pos : (0 : ℝ) < (d.N : ℝ) := by exact_mod_cast hN_gt
  unfold flowStage
  cases hr : mainRole v.1 with
  | mark i b a =>
    dsimp only
    by_cases h0 : a.val = 0
    · rw [ite_eq_left h0]
      by_cases htop : v.2.val = d.N * (gridOf m).K
      · rw [ite_eq_left htop]
        exact regular_of_flow (d.fl i b) ⟨by norm_num, le_rfl⟩
      · rw [ite_eq_right htop]
        have hsc : slotCount (flowLapCount d.N N_mid') v.1 = d.N * (gridOf m).K + 1 := by
          unfold slotCount; rw [hr]; simp [flowLapCount, h0]
        have hlt : v.2.val < d.N * (gridOf m).K := by
          have := lt_of_lt_of_eq v.2.isLt hsc; omega
        have hq_lt : v.2.val / (gridOf m).K < d.N := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
        split_ifs
        · have hle : ((v.2.val / (gridOf m).K : ℕ) : ℝ) ≤ (d.N : ℝ) := by exact_mod_cast hq_lt.le
          have hnn : 0 ≤ ((v.2.val / (gridOf m).K : ℕ) : ℝ) / (d.N : ℝ) := div_nonneg (Nat.cast_nonneg _) hN_pos.le
          exact regular_of_flow (d.fl i b) ⟨by linarith, (div_le_one hN_pos).mpr hle⟩
        · have hle : (((v.2.val / (gridOf m).K + 1 : ℕ) : ℝ)) ≤ (d.N : ℝ) := by exact_mod_cast (by omega : v.2.val / (gridOf m).K + 1 ≤ d.N)
          have hnn : 0 ≤ (((v.2.val / (gridOf m).K + 1 : ℕ) : ℝ)) / (d.N : ℝ) := div_nonneg (Nat.cast_nonneg _) hN_pos.le
          exact regular_of_flow (d.fl i b) ⟨by linarith, (div_le_one hN_pos).mpr hle⟩
    · rw [ite_eq_right h0]
      by_cases h123 : a.val = 1 ∨ a.val = 2 ∨ a.val = 3
      · rw [ite_eq_left h123]
        exact regular_of_flow (d.fl i b) ⟨by norm_num, le_rfl⟩
      · rw [ite_eq_right h123]
        by_cases h4 : a.val = 4
        · rw [ite_eq_left h4]
          by_cases htop : v.2.val = d.N * (gridOf m).K
          · rw [ite_eq_left htop]; exact reg_id
          · rw [ite_eq_right htop]
            have hsc : slotCount (flowLapCount d.N N_mid') v.1 = d.N * (gridOf m).K + 1 := by
              unfold slotCount; rw [hr]; simp [flowLapCount, h4]
            have hlt : v.2.val < d.N * (gridOf m).K := by
              have := lt_of_lt_of_eq v.2.isLt hsc; omega
            have hq_lt : v.2.val / (gridOf m).K < d.N := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
            split_ifs
            · have hle : ((v.2.val / (gridOf m).K : ℕ) : ℝ) / (d.N : ℝ) ≤ 1 := (div_le_one hN_pos).mpr (by exact_mod_cast hq_lt.le)
              have hnn : 0 ≤ ((v.2.val / (gridOf m).K : ℕ) : ℝ) / (d.N : ℝ) := div_nonneg (Nat.cast_nonneg _) hN_pos.le
              exact regular_of_flow (d.fl i b) ⟨by linarith, by linarith⟩
            · have hle : (((v.2.val / (gridOf m).K + 1 : ℕ) : ℝ)) / (d.N : ℝ) ≤ 1 :=
                (div_le_one hN_pos).mpr (by exact_mod_cast (by omega : v.2.val / (gridOf m).K + 1 ≤ d.N))
              have hnn : 0 ≤ (((v.2.val / (gridOf m).K + 1 : ℕ) : ℝ)) / (d.N : ℝ) := div_nonneg (Nat.cast_nonneg _) hN_pos.le
              exact regular_of_flow (d.fl i b) ⟨by linarith, by linarith⟩
        · rw [ite_eq_right h4]; exact reg_id
  | _ =>
    dsimp only
    split_ifs
    · exact regular_of_flow (d.fl _ false) ⟨by norm_num, le_rfl⟩
    · exact regular_of_flow (d.fl _ true) ⟨by norm_num, le_rfl⟩
    · exact reg_id
    · exact reg_id

private theorem stepPerm_symm_pos (v : Vert m (flowLapCount d.N d.N_mid)) (hv_pos : 0 < v.2.val) :
    ((stepPerm (flowLapCount d.N d.N_mid)).symm v).1 = v.1 ∧
    ((stepPerm (flowLapCount d.N d.N_mid)).symm v).2.val = v.2.val - 1 := by
  have h := d.pi.stepPerm_symm_eq v
  change (stepPerm (flowLapCount d.N d.N_mid)).symm v = _ at h
  rw [dite_eq_left hv_pos] at h
  exact ⟨by rw [h], by rw [h]⟩

private theorem stepPerm_symm_zero (v : Vert m (flowLapCount d.N d.N_mid)) (hv0 : v.2.val = 0) :
    ((stepPerm (flowLapCount d.N d.N_mid)).symm v).1 = (gridOf m).mainPrev v.1 ∧
    ((stepPerm (flowLapCount d.N d.N_mid)).symm v).2.val =
      slotCount (flowLapCount d.N d.N_mid) ((gridOf m).mainPrev v.1) - 1 := by
  have h := d.pi.stepPerm_symm_eq v
  change (stepPerm (flowLapCount d.N d.N_mid)).symm v = _ at h
  have hnot : ¬ 0 < v.2.val := Nat.not_lt.mpr (Nat.le_of_eq hv0)
  rw [dite_eq_right hnot] at h
  exact ⟨by rw [h], by rw [h]⟩

/-- Stage 1: `Realized` for every vertex `v`. -/
private theorem momDir_mem_U_round (v : Vert m (flowLapCount d.N d.N_mid))
    (hns : ∀ (i : Fin (m + 1)) (b : Bool) (a : Fin 7), mainRole v.1 = .mark i b a →
      v.2.val < flowLapCount d.N d.N_mid (i, b, a) * (gridOf m).K →
      ∀ idx : SpecIdx m, specSiteLap idx ≠
        (markSite i b a, ⟨v.2.val % (gridOf m).K, Nat.mod_lt _ (by have := (gridOf m).K_ge; omega)⟩)) :
    d.pi.momDir v ∈ d.U_round := by
  have hK := (gridOf m).K_ge
  unfold PolyInput.momDir
  cases hr : mainRole v.1 with
  | mark i b a =>
    dsimp only
    have hsc : slotCount (flowLapCount d.N d.N_mid) v.1 = d.pi.N_lap (i, b, a) * (gridOf m).K + 1 := by
      unfold slotCount; rw [hr]
    by_cases hN : v.2.val = d.pi.N_lap (i, b, a) * (gridOf m).K
    · rw [ite_eq_left hN]
      exact d.hU_dirOut (markSite i b a) (d.pi.mr (i, b, a)).Cout (d.pi.mr (i, b, a)).hCout_close
    · rw [ite_eq_right hN]
      have hvlt : v.2.val < d.pi.N_lap (i, b, a) * (gridOf m).K := by
        have := lt_of_lt_of_eq v.2.isLt hsc; omega
      exact d.hU_lap (markSite i b a) _ (hns i b a hr hvlt)
  | pflip s => dsimp only; exact d.hU_pflip s _
  | qbend i hi isOut => dsimp only; exact d.hU_qbend i hi isOut _
  | sw _ _ => dsimp only; exact d.hU_main v.1
  | plain =>
    dsimp only
    cases hrn : mainRole ((gridOf m).mainNext v.1) with
    | mark i b a =>
      exact d.hU_dirIn (markSite i b a) (d.pi.mr (i, b, a)).Cin (d.pi.mr (i, b, a)).hCin_close
    | _ => exact d.hU_main v.1

theorem realized (v : Vert m (flowLapCount d.N d.N_mid)) :
    Circular.Realized d.F (d.patch v) (d.pi.velDir v) := by
  have hK := (gridOf m).K_ge
  have hKp : 0 < (gridOf m).K := by omega
  have hst_reg : Regular (flowStage d.fl d.N d.N_mid v) := d.flowStage_regular d.N_mid v
  have hround_case
      (hround : (d.F : E m → ℝ) =ᶠ[𝓝 (d.pi.momDir v)] fun y => ‖y‖)
      (hvel : d.pi.velDir v = d.pi.momDir v)
      (hp : d.patch v = V3.sphChart (d.pi.momDir v) (frameOf d.pi.momDir d.bc.θ pg v) ∘
        flowStage d.fl d.N d.N_mid v) :
      Circular.Realized d.F (d.patch v) (d.pi.velDir v) := by
    rw [hvel, hp]
    exact realized_sphChart_of_round (frameOf_ortho d.pi.momDirSpec v) hst_reg hround
  cases hr : mainRole v.1 with
  | mark i b a =>
    by_cases hlt : v.2.val < flowLapCount d.N d.N_mid (i, b, a) * (gridOf m).K
    · by_cases h01 : a.val = 0 ∧ v.2.val % (gridOf m).K = 1
      · have ha : a = ⟨0, by decide⟩ := Fin.ext h01.1
        rw [ha] at hr hlt
        let ax := pg.lapDir (m := m) (markSite i b ⟨0, by decide⟩) ⟨1, by omega⟩
        have hvel : d.pi.velDir v = normal ax (d.chPatch0 i b) 0 := by
          unfold PolyInput.velDir; rw [hr]; dsimp only [pi, mkPoly, w_all]
          rw [ite_eq_right hlt.ne, ite_eq_left rfl]; unfold w_ch0; rw [ite_eq_left h01.2]
        have hp : d.patch v = d.chPatch0 i b ∘ flowStage d.fl d.N d.N_mid v := by
          funext u; unfold patch; rw [hr]; dsimp only
          rw [ite_eq_left hlt, ite_eq_left ⟨rfl, h01.2⟩]; rfl
        rw [hvel, hp]
        exact Realized.comp ⟨normal ax (d.chPatch0 i b), rfl, d.himm_ch0 i b, d.hF_ch0 i b⟩ hst_reg
      · by_cases h41 : a.val = 4 ∧ v.2.val % (gridOf m).K = 1
        · have ha : a = ⟨4, by decide⟩ := Fin.ext h41.1
          rw [ha] at hr hlt
          let ax := pg.lapDir (m := m) (markSite i b ⟨4, by decide⟩) ⟨1, by omega⟩
          have hvel : d.pi.velDir v = normal ax (d.chPatch4 i b) 0 := by
            unfold PolyInput.velDir; rw [hr]; dsimp only [pi, mkPoly, w_all]
            rw [ite_eq_right hlt.ne, ite_eq_right (by norm_num : (4 : ℕ) ≠ 0), ite_eq_left rfl]
            unfold w_ch4; rw [ite_eq_left h41.2]
          have hp : d.patch v = d.chPatch4 i b ∘ flowStage d.fl d.N d.N_mid v := by
            funext u; unfold patch; rw [hr]; dsimp only
            rw [ite_eq_left hlt, ite_eq_right (by intro h; exact absurd h.1 (by norm_num)),
                ite_eq_left ⟨rfl, h41.2⟩]; rfl
          rw [hvel, hp]
          exact Realized.comp ⟨normal ax (d.chPatch4 i b), rfl, d.himm_ch4 i b, d.hF_ch4 i b⟩ hst_reg
        · by_cases h31 : a.val = 3 ∧ v.2.val % (gridOf m).K = 1
          · have ha : a = ⟨3, by decide⟩ := Fin.ext h31.1
            rw [ha] at hr hlt
            let s := markSite i b ⟨3, by decide⟩
            let ax := pg.lapDir (m := m) s ⟨1, by omega⟩
            let q := V3.sphRep1 (pg.lapDir s ⟨0, by omega⟩) ax
              (markFrame pg i b ⟨3, by decide⟩ ⟨1, by omega⟩) (d.a0 (i, b)) (d.H (i, b))
            have hvel : d.pi.velDir v = normal ax q 0 := by
              have hn0 : normal ax q 0 = ax :=
                V3.sphRep_normal (markFrame_ortho pg i b ⟨3, by decide⟩ ⟨1, by omega⟩) (d.hH_crit (i, b))
              rw [hn0]; unfold PolyInput.velDir; rw [hr]; dsimp only [pi, mkPoly, w_all]
              rw [ite_eq_right hlt.ne, ite_eq_right (by norm_num), ite_eq_right (by norm_num)]
              exact congrArg (pg.lapDir s) (Fin.ext h31.2)
            have hp : d.patch v = q ∘ flowStage d.fl d.N d.N_mid v := by
              funext u; unfold patch; rw [hr]; dsimp only
              rw [ite_eq_left hlt, ite_eq_right (by intro h; exact absurd h.1 (by norm_num)),
                  ite_eq_right (by intro h; exact absurd h.1 (by norm_num)), ite_eq_left ⟨rfl, h31.2⟩]; rfl
            rw [hvel, hp]
            exact Realized.comp ⟨normal ax q, rfl, d.himm_rep1 (i, b), d.hF_rep1 (i, b)⟩ hst_reg
          · by_cases h32 : a.val = 3 ∧ v.2.val % (gridOf m).K = 2
            · have ha : a = ⟨3, by decide⟩ := Fin.ext h32.1
              rw [ha] at hr hlt
              let s := markSite i b ⟨3, by decide⟩
              let ax := pg.lapDir (m := m) s ⟨2, by omega⟩
              let q := V3.sphRep2 ax (pg.lapDir s ⟨3, by omega⟩)
                (markFrame pg i b ⟨3, by decide⟩ ⟨2, by omega⟩) (d.b0 (i, b)) (d.H (i, b))
              have hvel : d.pi.velDir v = normal ax q 0 := by
                have hn0 : normal ax q 0 = ax :=
                  V3.sphRep_normal (markFrame_ortho pg i b ⟨3, by decide⟩ ⟨2, by omega⟩) (d.hH_crit (i, b))
                rw [hn0]; unfold PolyInput.velDir; rw [hr]; dsimp only [pi, mkPoly, w_all]
                rw [ite_eq_right hlt.ne, ite_eq_right (by norm_num), ite_eq_right (by norm_num)]
                exact congrArg (pg.lapDir s) (Fin.ext h32.2)
              have hp : d.patch v = q ∘ flowStage d.fl d.N d.N_mid v := by
                funext u; unfold patch; rw [hr]; dsimp only
                rw [ite_eq_left hlt, ite_eq_right (by intro h; exact absurd h.1 (by norm_num)),
                    ite_eq_right (by intro h; exact absurd h.1 (by norm_num)),
                    ite_eq_right (by rintro ⟨h1, h2⟩; omega), ite_eq_left ⟨rfl, h32.2⟩]; rfl
              rw [hvel, hp]
              exact Realized.comp ⟨normal ax q, rfl, d.himm_rep2 (i, b), d.hF_rep2 (i, b)⟩ hst_reg
            · apply hround_case
              · by_cases hmod1 : v.2.val % (gridOf m).K = 1
                · have ha0 : a.val ≠ 0 := fun h => h01 ⟨h, hmod1⟩
                  have ha3 : a.val ≠ 3 := fun h => h31 ⟨h, hmod1⟩
                  have ha4 : a.val ≠ 4 := fun h => h41 ⟨h, hmod1⟩
                  have hm : d.pi.momDir v = pg.lapDir (markSite i b a) ⟨1, by omega⟩ := by
                    unfold PolyInput.momDir; rw [hr]; dsimp only [pi, mkPoly]
                    rw [ite_eq_right hlt.ne]; exact congrArg (pg.lapDir _) (Fin.ext hmod1)
                  rw [hm]; exact d.hF_idle i b a ha0 ha3 ha4
                · apply d.hF_round; apply d.momDir_mem_U_round v
                  intro i' b' a' hr' _ idx heq
                  rw [hr] at hr'; cases hr'
                  rcases idx with ⟨⟨i2, b2⟩, c2 | t2⟩
                  · simp only [specSiteLap, Prod.mk.injEq] at heq
                    exact hmod1 (congrArg Fin.val heq.2).symm
                  · simp only [specSiteLap, Prod.mk.injEq] at heq
                    obtain ⟨_, _, ha'⟩ := markSite_inj heq.1
                    cases t2
                    · exact hmod1 (congrArg Fin.val heq.2).symm
                    · exact h32 ⟨(congrArg Fin.val ha').symm, (congrArg Fin.val heq.2).symm⟩
              · unfold PolyInput.velDir PolyInput.momDir; rw [hr]; dsimp only [pi, mkPoly, w_all]
                rw [ite_eq_right hlt.ne, ite_eq_right hlt.ne]
                by_cases h0 : a.val = 0
                · rw [ite_eq_left h0]; unfold w_ch0
                  have hne1 : v.2.val % (gridOf m).K ≠ 1 := fun h => h01 ⟨h0, h⟩
                  rw [ite_eq_right hne1]; congr 1
                  exact congrArg (markSite i b) (Fin.ext h0.symm)
                · rw [ite_eq_right h0]
                  by_cases h4 : a.val = 4
                  · rw [ite_eq_left h4]; unfold w_ch4
                    have hne1 : v.2.val % (gridOf m).K ≠ 1 := fun h => h41 ⟨h4, h⟩
                    rw [ite_eq_right hne1]; congr 1
                    exact congrArg (markSite i b) (Fin.ext h4.symm)
                  · rw [ite_eq_right h4]
              · funext u; unfold patch; rw [hr]; dsimp only
                rw [ite_eq_left hlt, ite_eq_right h01, ite_eq_right h41, ite_eq_right h31, ite_eq_right h32]; rfl
    · apply hround_case
      · apply d.hF_round
        apply d.momDir_mem_U_round v
        intro i' b' a' hr' hlt'
        rw [hr] at hr'; cases hr'
        exact absurd hlt' hlt
      · have hN : v.2.val = flowLapCount d.N d.N_mid (i, b, a) * (gridOf m).K := by
          have hvlt := v.2.isLt
          have hsc : slotCount (flowLapCount d.N d.N_mid) v.1 =
              flowLapCount d.N d.N_mid (i, b, a) * (gridOf m).K + 1 := by unfold slotCount; rw [hr]
          omega
        unfold PolyInput.velDir PolyInput.momDir; rw [hr]; dsimp only [pi, mkPoly]
        rw [ite_eq_left hN, ite_eq_left hN]
      · funext u; unfold patch; rw [hr]; dsimp only; rw [ite_eq_right hlt]; rfl
  | pflip _ =>
    exact hround_case (d.hF_round _ (d.momDir_mem_U_round v (fun _ _ _ h => by rw [hr] at h; cases h)))
      (by unfold PolyInput.velDir; rw [hr]) (by funext u; unfold patch; rw [hr]; rfl)
  | qbend _ _ _ =>
    exact hround_case (d.hF_round _ (d.momDir_mem_U_round v (fun _ _ _ h => by rw [hr] at h; cases h)))
      (by unfold PolyInput.velDir; rw [hr]) (by funext u; unfold patch; rw [hr]; rfl)
  | sw _ _ =>
    exact hround_case (d.hF_round _ (d.momDir_mem_U_round v (fun _ _ _ h => by rw [hr] at h; cases h)))
      (by unfold PolyInput.velDir; rw [hr]) (by funext u; unfold patch; rw [hr]; rfl)
  | plain =>
    exact hround_case (d.hF_round _ (d.momDir_mem_U_round v (fun _ _ _ h => by rw [hr] at h; cases h)))
      (by unfold PolyInput.velDir; rw [hr]) (by funext u; unfold patch; rw [hr]; rfl)

/-- Stage 2A: Flat-wall momentum jump law across active change marks (`a ∈ {0, 4}`). -/
private theorem flat_jump_active (v : Vert m (flowLapCount d.N d.N_mid))
    (i : Fin (m + 1)) (b : Bool) (a : Fin 7) (ha04 : a.val = 0 ∨ a.val = 4)
    (hr : mainRole v.1 = .mark i b a)
    (hv_pos : 0 < v.2.val) (hlt : v.2.val < flowLapCount d.N d.N_mid (i, b, a) * (gridOf m).K)
    (hmod : v.2.val % (gridOf m).K = 1 ∨ v.2.val % (gridOf m).K = 2) :
    ∀ᶠ u in 𝓝 (0 : U m),
      ∃ t : ℝ, d.patch ((stepPerm (flowLapCount d.N d.N_mid)).symm v) u - d.patch v u =
        t • (d.pi.momDir ((stepPerm (flowLapCount d.N d.N_mid)).symm v) - d.pi.momDir v) := by
  have hK := (gridOf m).K_ge
  have hKp : 0 < (gridOf m).K := by omega
  have hN_ge1 : (1 : ℝ) ≤ (d.N : ℝ) := by exact_mod_cast d.hN
  have hinv_mem : (1 : ℝ) / (d.N : ℝ) ∈ Icc (-1 : ℝ) 1 :=
    ⟨by have h0 : (0 : ℝ) ≤ (1 : ℝ) / (d.N : ℝ) := by positivity
        linarith,
     (div_le_one (by linarith)).mpr hN_ge1⟩
  have hninv_mem : -(1 : ℝ) / (d.N : ℝ) ∈ Icc (-1 : ℝ) 1 := by
    have h1 : (1 : ℝ) / (d.N : ℝ) ≤ 1 := hinv_mem.2
    have h2 : (0 : ℝ) ≤ (1 : ℝ) / (d.N : ℝ) := by positivity
    rw [neg_div]; exact ⟨by linarith, by linarith⟩
  let N_lap := flowLapCount d.N d.N_mid
  let vp := (stepPerm N_lap).symm v
  obtain ⟨hvp1, hvp2⟩ := d.stepPerm_symm_pos v hv_pos
  change vp.1 = v.1 at hvp1; change vp.2.val = v.2.val - 1 at hvp2
  have hrp : mainRole vp.1 = .mark i b a := by rw [hvp1, hr]
  have hltp : vp.2.val < N_lap (i, b, a) * (gridOf m).K := by
    change vp.2.val < flowLapCount d.N d.N_mid (i, b, a) * (gridOf m).K; omega
  have hmp1 := frameOf_eq_markFrame d.pi vp i b a hrp hltp
  have hmc1 := frameOf_eq_markFrame d.pi v i b a hr hlt
  have hmp2 : d.pi.momDir vp = pg.lapDir (markSite i b a) ⟨vp.2.val % (gridOf m).K, Nat.mod_lt _ hKp⟩ := by
    unfold PolyInput.momDir; rw [hrp]; dsimp only [pi, mkPoly]; rw [ite_eq_right hltp.ne]
  have hmc2 : d.pi.momDir v = pg.lapDir (markSite i b a) ⟨v.2.val % (gridOf m).K, Nat.mod_lt _ hKp⟩ := by
    unfold PolyInput.momDir; rw [hr]; dsimp only [pi, mkPoly]; rw [ite_eq_right hlt.ne]
  have htr01 := markFrame_transport pg i b a ⟨0, by omega⟩ (by dsimp only; omega)
  have htr12 := markFrame_transport pg i b a ⟨1, by omega⟩ (by dsimp only; omega)
  have hdet := pg.lap_det_ne_zero (m := m) (markSite i b a)
  have hpass : ∀ (τ : ℝ) (y : U m) (j : Fin m), j ≠ coordOf i →
      adjust (coordOf i) ((d.fl i b).mult τ) y j = y j := fun τ y j hj => dilate_other hj _ _
  have hball_vp : ∀ᶠ u in 𝓝 (0 : U m), flowStage d.fl d.N d.N_mid vp u ∈ ball (0 : U m) (d.fl i b).δ := by
    have hreg := d.flowStage_regular d.N_mid vp
    have hcont : ContinuousAt (flowStage d.fl d.N d.N_mid vp) 0 := hreg.smooth.self_of_nhds.continuousAt
    exact hcont.eventually (by rw [hreg.zero]; exact Metric.ball_mem_nhds 0 (d.fl i b).hδ_pos)
  filter_upwards [flowStage_step d.fl d.hN d.N_mid v, hball_vp] with u hstep hvp_ball
  rw [hr] at hstep; dsimp only at hstep
  have hN_eq : flowLapCount d.N d.N_mid (i, b, a) = d.N := by unfold flowLapCount; rw [ite_eq_left ha04]
  have hltN : v.2.val < d.N * (gridOf m).K := by rw [hN_eq] at hlt; exact hlt
  rcases hmod with hm1 | hm2
  · have hst_eq : flowStage d.fl d.N d.N_mid v u = flowStage d.fl d.N d.N_mid vp u := by
      rw [ite_eq_right (by rintro ⟨_, _, h2⟩; omega)] at hstep; exact hstep
    have hmodp0 : vp.2.val % (gridOf m).K = 0 := by
      have hv1 : v.2.val = vp.2.val + 1 := by omega
      have hdm := Nat.div_add_mod v.2.val (gridOf m).K
      rw [hm1, mul_comm] at hdm
      have hvp_mul : vp.2.val = (v.2.val / (gridOf m).K) * (gridOf m).K := by omega
      rw [hvp_mul, Nat.mul_mod_left]
    have hl0 : (⟨vp.2.val % (gridOf m).K, Nat.mod_lt _ hKp⟩ : Fin (gridOf m).K) = ⟨0, by omega⟩ := Fin.ext hmodp0
    have hl1 : (⟨v.2.val % (gridOf m).K, Nat.mod_lt _ hKp⟩ : Fin (gridOf m).K) = ⟨1, by omega⟩ := Fin.ext hm1
    have hmv0 : d.pi.momDir vp = pg.lapDir (markSite i b a) ⟨0, by omega⟩ := by rw [hmp2, hl0]
    have hmv1 : d.pi.momDir v = pg.lapDir (markSite i b a) ⟨1, by omega⟩ := by rw [hmc2, hl1]
    have hpp : d.patch vp u = V3.sphChart (pg.lapDir (markSite i b a) ⟨0, by omega⟩)
        (markFrame pg i b a ⟨0, by omega⟩) (flowStage d.fl d.N d.N_mid vp u) := by
      unfold patch; rw [hrp]; dsimp only
      rw [ite_eq_left hltp, ite_eq_right (by rintro ⟨h1, h2⟩; omega), ite_eq_right (by rintro ⟨h1, h2⟩; omega),
          ite_eq_right (by rintro ⟨h1, h2⟩; omega), ite_eq_right (by rintro ⟨h1, h2⟩; omega), hmv0, hmp1, hl0]
    rw [hmv0, hmv1, hpp]
    rcases ha04 with h0 | h4
    · have ha : a = ⟨0, by decide⟩ := Fin.ext h0; subst ha
      have hpc : d.patch v u = d.chPatch0 i b (flowStage d.fl d.N d.N_mid vp u) := by
        unfold patch; rw [hr]; dsimp only; rw [ite_eq_left hlt, ite_eq_left ⟨rfl, hm1⟩, hst_eq]
      rw [hpc]; unfold chPatch0 flowPatchFwd
      exact (V3.sphModFwd_laws (V3.IsPlanar.of_left2 _) (V3.IsPlanar.of_left2 _) (V3.IsPlanar.of_left2 _)
        (markFrame_i_planar pg i b ⟨0, by decide⟩ ⟨2, by omega⟩) hdet.1 htr01 htr12 hpass _ _).1
    · have ha : a = ⟨4, by decide⟩ := Fin.ext h4; subst ha
      have hpc : d.patch v u = d.chPatch4 i b (flowStage d.fl d.N d.N_mid vp u) := by
        unfold patch; rw [hr]; dsimp only
        rw [ite_eq_left hlt, ite_eq_right (by intro h; exact absurd h.1 (by norm_num)),
            ite_eq_left ⟨rfl, hm1⟩, hst_eq]
      rw [hpc]; unfold chPatch4 flowPatchFwd
      exact (V3.sphModFwd_laws (V3.IsPlanar.of_left2 _) (V3.IsPlanar.of_left2 _) (V3.IsPlanar.of_left2 _)
        (markFrame_i_planar pg i b ⟨4, by decide⟩ ⟨2, by omega⟩) hdet.1 htr01 htr12 hpass _ _).1
  · have hmodp1 : vp.2.val % (gridOf m).K = 1 := by
      have hv1 : v.2.val = vp.2.val + 1 := by omega
      have hdm := Nat.div_add_mod v.2.val (gridOf m).K
      rw [hm2, mul_comm] at hdm
      have hvp_mul : vp.2.val = 1 + (v.2.val / (gridOf m).K) * (gridOf m).K := by omega
      rw [hvp_mul, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
    have hl1 : (⟨vp.2.val % (gridOf m).K, Nat.mod_lt _ hKp⟩ : Fin (gridOf m).K) = ⟨1, by omega⟩ := Fin.ext hmodp1
    have hl2 : (⟨v.2.val % (gridOf m).K, Nat.mod_lt _ hKp⟩ : Fin (gridOf m).K) = ⟨2, by omega⟩ := Fin.ext hm2
    have hmv1 : d.pi.momDir vp = pg.lapDir (markSite i b a) ⟨1, by omega⟩ := by rw [hmp2, hl1]
    have hmv2 : d.pi.momDir v = pg.lapDir (markSite i b a) ⟨2, by omega⟩ := by rw [hmc2, hl2]
    have hpc : d.patch v u = V3.sphChart (pg.lapDir (markSite i b a) ⟨2, by omega⟩)
        (markFrame pg i b a ⟨2, by omega⟩) (flowStage d.fl d.N d.N_mid v u) := by
      unfold patch; rw [hr]; dsimp only
      rw [ite_eq_left hlt, ite_eq_right (by rintro ⟨h1, h2⟩; omega), ite_eq_right (by rintro ⟨h1, h2⟩; omega),
          ite_eq_right (by rintro ⟨h1, h2⟩; omega), ite_eq_right (by rintro ⟨h1, h2⟩; omega), hmv2, hmc1, hl2]
    rw [ite_eq_left ⟨ha04, hltN, hm2⟩] at hstep
    rw [hmv1, hmv2, hpc, hstep]
    rcases ha04 with h0 | h4
    · have ha : a = ⟨0, by decide⟩ := Fin.ext h0; subst ha
      have hpp : d.patch vp u = d.chPatch0 i b (flowStage d.fl d.N d.N_mid vp u) := by
        unfold patch; rw [hrp]; dsimp only; rw [ite_eq_left hltp, ite_eq_left ⟨rfl, hmodp1⟩]
      rw [hpp]; simp only [↓reduceIte]
      rw [(d.fl i b).hflow_adjust _ hinv_mem _ hvp_ball]
      unfold chPatch0 flowPatchFwd
      exact (V3.sphModFwd_laws (V3.IsPlanar.of_left2 _) (V3.IsPlanar.of_left2 _) (V3.IsPlanar.of_left2 _)
        (markFrame_i_planar pg i b ⟨0, by decide⟩ ⟨2, by omega⟩) hdet.1 htr01 htr12 hpass _ _).2
    · have ha : a = ⟨4, by decide⟩ := Fin.ext h4; subst ha
      have hpp : d.patch vp u = d.chPatch4 i b (flowStage d.fl d.N d.N_mid vp u) := by
        unfold patch; rw [hrp]; dsimp only
        rw [ite_eq_left hltp, ite_eq_right (by intro h; exact absurd h.1 (by norm_num)),
            ite_eq_left ⟨rfl, hmodp1⟩]
      rw [hpp]; simp only [show (4 : ℕ) ≠ 0 by norm_num, ↓reduceIte]
      rw [(d.fl i b).hflow_adjust _ hninv_mem _ hvp_ball, neg_div]
      unfold chPatch4 flowPatchFwd
      exact (V3.sphModFwd_laws (V3.IsPlanar.of_left2 _) (V3.IsPlanar.of_left2 _) (V3.IsPlanar.of_left2 _)
        (markFrame_i_planar pg i b ⟨4, by decide⟩ ⟨2, by omega⟩) hdet.1 htr01 htr12 hpass _ _).2

/-- Stage 2B: Flat-wall momentum jump law across repair marks (`a = 3`). -/
private theorem flat_jump_repair (v : Vert m (flowLapCount d.N d.N_mid)) (u : U m)
    (i : Fin (m + 1)) (b : Bool)
    (hr : mainRole v.1 = .mark i b ⟨3, by decide⟩)
    (hv_pos : 0 < v.2.val) (hlt : v.2.val < flowLapCount d.N d.N_mid (i, b, ⟨3, by decide⟩) * (gridOf m).K)
    (hmod : v.2.val % (gridOf m).K = 1 ∨ v.2.val % (gridOf m).K = 2 ∨ v.2.val % (gridOf m).K = 3) :
    ∃ t : ℝ, d.patch ((stepPerm (flowLapCount d.N d.N_mid)).symm v) u - d.patch v u =
      t • (d.pi.momDir ((stepPerm (flowLapCount d.N d.N_mid)).symm v) - d.pi.momDir v) := by
  have hK := (gridOf m).K_ge
  have hKp : 0 < (gridOf m).K := by omega
  let N_lap := flowLapCount d.N d.N_mid
  let vp := (stepPerm N_lap).symm v
  obtain ⟨hvp1, hvp2⟩ := d.stepPerm_symm_pos v hv_pos
  change vp.1 = v.1 at hvp1; change vp.2.val = v.2.val - 1 at hvp2
  have hrp : mainRole vp.1 = .mark i b ⟨3, by decide⟩ := by rw [hvp1, hr]
  have hltp : vp.2.val < N_lap (i, b, ⟨3, by decide⟩) * (gridOf m).K := by
    change vp.2.val < flowLapCount d.N d.N_mid (i, b, ⟨3, by decide⟩) * (gridOf m).K; omega
  have hmp1 := frameOf_eq_markFrame d.pi vp i b ⟨3, by decide⟩ hrp hltp
  have hmc1 := frameOf_eq_markFrame d.pi v i b ⟨3, by decide⟩ hr hlt
  have hmp2 : d.pi.momDir vp = pg.lapDir (markSite i b ⟨3, by decide⟩) ⟨vp.2.val % (gridOf m).K, Nat.mod_lt _ hKp⟩ := by
    unfold PolyInput.momDir; rw [hrp]; dsimp only [pi, mkPoly]; rw [ite_eq_right hltp.ne]
  have hmc2 : d.pi.momDir v = pg.lapDir (markSite i b ⟨3, by decide⟩) ⟨v.2.val % (gridOf m).K, Nat.mod_lt _ hKp⟩ := by
    unfold PolyInput.momDir; rw [hr]; dsimp only [pi, mkPoly]; rw [ite_eq_right hlt.ne]
  have hst_c := (flowStage_a3 d.fl d.N d.N_mid i b).1 v hr
  have hst_p := (flowStage_a3 d.fl d.N d.N_mid i b).1 vp hrp
  let y := (d.fl i b).flow 1 u
  have htr01 := markFrame_transport pg i b ⟨3, by decide⟩ ⟨0, by omega⟩ (by dsimp only; omega)
  have htr12 := markFrame_transport pg i b ⟨3, by decide⟩ ⟨1, by omega⟩ (by dsimp only; omega)
  have htr23 := markFrame_transport pg i b ⟨3, by decide⟩ ⟨2, by omega⟩ (by dsimp only; omega)
  have hmod_pred (r : ℕ) (hr_ge : 1 ≤ r) (hr_lt : r < (gridOf m).K) (hm : v.2.val % (gridOf m).K = r) :
      vp.2.val % (gridOf m).K = r - 1 := by
    have hdm := Nat.div_add_mod v.2.val (gridOf m).K
    rw [hm, mul_comm] at hdm
    have hvp_mul : vp.2.val = (r - 1) + (v.2.val / (gridOf m).K) * (gridOf m).K := by omega
    rw [hvp_mul, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
  rcases hmod with hm1 | hm2 | hm3
  · have hmp0 := hmod_pred 1 (by omega) (by omega) hm1
    have hl0 : (⟨vp.2.val % (gridOf m).K, Nat.mod_lt _ hKp⟩ : Fin (gridOf m).K) = ⟨0, by omega⟩ := Fin.ext hmp0
    have hl1 : (⟨v.2.val % (gridOf m).K, Nat.mod_lt _ hKp⟩ : Fin (gridOf m).K) = ⟨1, by omega⟩ := Fin.ext hm1
    have hmv0 : d.pi.momDir vp = pg.lapDir (markSite i b ⟨3, by decide⟩) ⟨0, by omega⟩ := by rw [hmp2, hl0]
    have hmv1 : d.pi.momDir v = pg.lapDir (markSite i b ⟨3, by decide⟩) ⟨1, by omega⟩ := by rw [hmc2, hl1]
    have hpp : d.patch vp u = V3.sphChart (pg.lapDir (markSite i b ⟨3, by decide⟩) ⟨0, by omega⟩)
        (markFrame pg i b ⟨3, by decide⟩ ⟨0, by omega⟩) y := by
      unfold patch; rw [hrp, hst_p]; dsimp only
      rw [ite_eq_left hltp, ite_eq_right (by intro h; exact absurd h.1 (by norm_num)),
          ite_eq_right (by intro h; exact absurd h.1 (by norm_num)),
          ite_eq_right (by rintro ⟨h1, h2⟩; omega), ite_eq_right (by rintro ⟨h1, h2⟩; omega), hmv0, hmp1, hl0]
    have hpc : d.patch v u = V3.sphRep1 (pg.lapDir (markSite i b ⟨3, by decide⟩) ⟨0, by omega⟩)
        (pg.lapDir (markSite i b ⟨3, by decide⟩) ⟨1, by omega⟩)
        (markFrame pg i b ⟨3, by decide⟩ ⟨1, by omega⟩) (d.a0 (i, b)) (d.H (i, b)) y := by
      unfold patch; rw [hr, hst_c]; dsimp only
      rw [ite_eq_left hlt, ite_eq_right (by intro h; exact absurd h.1 (by norm_num)),
          ite_eq_right (by intro h; exact absurd h.1 (by norm_num)), ite_eq_left ⟨rfl, hm1⟩]
    rw [hmv0, hmv1, hpp, hpc]
    exact (V3.sphRep_laws htr01 htr12 htr23 (d.hrep_bal (i, b)) y).1
  · have hmp1' := hmod_pred 2 (by omega) (by omega) hm2
    have hl1 : (⟨vp.2.val % (gridOf m).K, Nat.mod_lt _ hKp⟩ : Fin (gridOf m).K) = ⟨1, by omega⟩ := Fin.ext hmp1'
    have hl2 : (⟨v.2.val % (gridOf m).K, Nat.mod_lt _ hKp⟩ : Fin (gridOf m).K) = ⟨2, by omega⟩ := Fin.ext hm2
    have hmv1 : d.pi.momDir vp = pg.lapDir (markSite i b ⟨3, by decide⟩) ⟨1, by omega⟩ := by rw [hmp2, hl1]
    have hmv2 : d.pi.momDir v = pg.lapDir (markSite i b ⟨3, by decide⟩) ⟨2, by omega⟩ := by rw [hmc2, hl2]
    have hpp : d.patch vp u = V3.sphRep1 (pg.lapDir (markSite i b ⟨3, by decide⟩) ⟨0, by omega⟩)
        (pg.lapDir (markSite i b ⟨3, by decide⟩) ⟨1, by omega⟩)
        (markFrame pg i b ⟨3, by decide⟩ ⟨1, by omega⟩) (d.a0 (i, b)) (d.H (i, b)) y := by
      unfold patch; rw [hrp, hst_p]; dsimp only
      rw [ite_eq_left hltp, ite_eq_right (by intro h; exact absurd h.1 (by norm_num)),
          ite_eq_right (by intro h; exact absurd h.1 (by norm_num)), ite_eq_left ⟨rfl, hmp1'⟩]
    have hpc : d.patch v u = V3.sphRep2 (pg.lapDir (markSite i b ⟨3, by decide⟩) ⟨2, by omega⟩)
        (pg.lapDir (markSite i b ⟨3, by decide⟩) ⟨3, by omega⟩)
        (markFrame pg i b ⟨3, by decide⟩ ⟨2, by omega⟩) (d.b0 (i, b)) (d.H (i, b)) y := by
      unfold patch; rw [hr, hst_c]; dsimp only
      rw [ite_eq_left hlt, ite_eq_right (by intro h; exact absurd h.1 (by norm_num)),
          ite_eq_right (by intro h; exact absurd h.1 (by norm_num)),
          ite_eq_right (by rintro ⟨h1, h2⟩; omega), ite_eq_left ⟨rfl, hm2⟩]
    rw [hmv1, hmv2, hpp, hpc]
    exact (V3.sphRep_laws htr01 htr12 htr23 (d.hrep_bal (i, b)) y).2.1
  · have hmp2' := hmod_pred 3 (by omega) (by omega) hm3
    have hl2 : (⟨vp.2.val % (gridOf m).K, Nat.mod_lt _ hKp⟩ : Fin (gridOf m).K) = ⟨2, by omega⟩ := Fin.ext hmp2'
    have hl3 : (⟨v.2.val % (gridOf m).K, Nat.mod_lt _ hKp⟩ : Fin (gridOf m).K) = ⟨3, by omega⟩ := Fin.ext hm3
    have hmv2 : d.pi.momDir vp = pg.lapDir (markSite i b ⟨3, by decide⟩) ⟨2, by omega⟩ := by rw [hmp2, hl2]
    have hmv3 : d.pi.momDir v = pg.lapDir (markSite i b ⟨3, by decide⟩) ⟨3, by omega⟩ := by rw [hmc2, hl3]
    have hpp : d.patch vp u = V3.sphRep2 (pg.lapDir (markSite i b ⟨3, by decide⟩) ⟨2, by omega⟩)
        (pg.lapDir (markSite i b ⟨3, by decide⟩) ⟨3, by omega⟩)
        (markFrame pg i b ⟨3, by decide⟩ ⟨2, by omega⟩) (d.b0 (i, b)) (d.H (i, b)) y := by
      unfold patch; rw [hrp, hst_p]; dsimp only
      rw [ite_eq_left hltp, ite_eq_right (by intro h; exact absurd h.1 (by norm_num)),
          ite_eq_right (by intro h; exact absurd h.1 (by norm_num)),
          ite_eq_right (by rintro ⟨h1, h2⟩; omega), ite_eq_left ⟨rfl, hmp2'⟩]
    have hpc : d.patch v u = V3.sphChart (pg.lapDir (markSite i b ⟨3, by decide⟩) ⟨3, by omega⟩)
        (markFrame pg i b ⟨3, by decide⟩ ⟨3, by omega⟩) y := by
      unfold patch; rw [hr, hst_c]; dsimp only
      rw [ite_eq_left hlt, ite_eq_right (by intro h; exact absurd h.1 (by norm_num)),
          ite_eq_right (by intro h; exact absurd h.1 (by norm_num)),
          ite_eq_right (by rintro ⟨h1, h2⟩; omega), ite_eq_right (by rintro ⟨h1, h2⟩; omega), hmv3, hmc1, hl3]
    rw [hmv2, hmv3, hpp, hpc]
    exact (V3.sphRep_laws htr01 htr12 htr23 (d.hrep_bal (i, b)) y).2.2

/-- Stage 2C: Flat-wall momentum jump law across ALL non-switch vertices `v`. -/
theorem flat_jump (v : Vert m (flowLapCount d.N d.N_mid))
    (hnsw : ∀ i b, mainRole v.1 ≠ .sw i b) :
    ∀ᶠ u in 𝓝 (0 : U m),
      ∃ t : ℝ, d.patch ((stepPerm (flowLapCount d.N d.N_mid)).symm v) u - d.patch v u =
        t • (d.pi.momDir ((stepPerm (flowLapCount d.N d.N_mid)).symm v) - d.pi.momDir v) := by
  have hK := (gridOf m).K_ge
  let N_lap := flowLapCount d.N d.N_mid
  let vp := (stepPerm N_lap).symm v
  have hplain_case :
      (∀ u, d.patch v u = V3.sphChart (d.pi.momDir v) (frameOf d.pi.momDir d.bc.θ pg v) (flowStage d.fl d.N d.N_mid v u)) →
      (∀ u, d.patch vp u = V3.sphChart (d.pi.momDir vp) (frameOf d.pi.momDir d.bc.θ pg vp) (flowStage d.fl d.N d.N_mid vp u)) →
      (∀ᶠ u in 𝓝 (0 : U m), flowStage d.fl d.N d.N_mid v u = flowStage d.fl d.N d.N_mid vp u) →
      ∀ᶠ u in 𝓝 (0 : U m),
        ∃ t : ℝ, d.patch vp u - d.patch v u = t • (d.pi.momDir vp - d.pi.momDir v) := by
    intro hpv hpp hsteq
    have htr : ∀ k : Fin m, frameOf d.pi.momDir d.bc.θ pg v k =
        V3.refl (d.pi.momDir vp) (d.pi.momDir v) (frameOf d.pi.momDir d.bc.θ pg vp k) := by
      have hsv : stepPerm N_lap vp = v := (stepPerm N_lap).apply_symm_apply v
      intro k
      have := frameOf_transport d.pi.momDirSpec vp (by rw [hsv]; exact hnsw) k
      rwa [hsv] at this
    filter_upwards [hsteq] with u hu
    rw [hpp u, hpv u, hu]
    have hW : frameOf d.pi.momDir d.bc.θ pg v = fun k => V3.refl (d.pi.momDir vp) (d.pi.momDir v) (frameOf d.pi.momDir d.bc.θ pg vp k) :=
      funext htr
    rw [hW]
    exact V3.sphChart_flat (flowStage d.fl d.N d.N_mid vp u)
  cases hr : mainRole v.1 with
  | mark i b a =>
    by_cases hv0 : v.2.val = 0
    · refine hplain_case ?_ ?_ ?_
      · intro u; unfold patch; rw [hr]; dsimp only
        have hmod0 : v.2.val % (gridOf m).K = 0 := by rw [hv0, Nat.zero_mod]
        by_cases hlt : v.2.val < N_lap (i, b, a) * (gridOf m).K
        · rw [ite_eq_left hlt, ite_eq_right (by rintro ⟨_, h2⟩; omega), ite_eq_right (by rintro ⟨_, h2⟩; omega),
              ite_eq_right (by rintro ⟨_, h2⟩; omega), ite_eq_right (by rintro ⟨_, h2⟩; omega)]
        · rw [ite_eq_right hlt]
      · intro u
        have hvp1 : vp.1 = (gridOf m).mainPrev v.1 := (d.stepPerm_symm_zero v hv0).1
        have hpl : mainRole vp.1 = .plain := by
          rw [hvp1, (mainRole_eq_mark_iff v.1 i b a).mp hr]; exact prev_plain_of_mark i b a
        unfold patch; rw [hpl]
      · filter_upwards [flowStage_step d.fl d.hN d.N_mid v] with u hstep
        rw [hr] at hstep; dsimp only at hstep
        rw [ite_eq_right (by rintro ⟨_, _, h2⟩; rw [hv0, Nat.zero_mod] at h2; omega)] at hstep; exact hstep
    · have hv_pos : 0 < v.2.val := Nat.pos_of_ne_zero hv0
      by_cases hlt : v.2.val < N_lap (i, b, a) * (gridOf m).K
      · by_cases ha04 : a.val = 0 ∨ a.val = 4
        · by_cases hmod12 : v.2.val % (gridOf m).K = 1 ∨ v.2.val % (gridOf m).K = 2
          · exact d.flat_jump_active v i b a ha04 hr hv_pos hlt hmod12
          · refine hplain_case ?_ ?_ ?_
            · intro u; unfold patch; rw [hr]; dsimp only
              rw [ite_eq_left hlt, ite_eq_right (by intro h; exact hmod12 (Or.inl h.2)),
                  ite_eq_right (by intro h; exact hmod12 (Or.inl h.2)),
                  ite_eq_right (by rintro ⟨h1, h2⟩; omega), ite_eq_right (by rintro ⟨h1, h2⟩; omega)]
            · intro u
              obtain ⟨hvp1, hvp2⟩ := d.stepPerm_symm_pos v hv_pos
              change vp.1 = v.1 at hvp1; change vp.2.val = v.2.val - 1 at hvp2
              have hrp : mainRole vp.1 = .mark i b a := by rw [hvp1, hr]
              have hltp : vp.2.val < N_lap (i, b, a) * (gridOf m).K := by omega
              have hmodp_ne1 : vp.2.val % (gridOf m).K ≠ 1 := by
                intro h1; apply hmod12; right
                have : v.2.val = vp.2.val + 1 := by omega
                rw [this, Nat.add_mod, h1, Nat.mod_eq_of_lt (by omega : 1 < (gridOf m).K)]
                exact Nat.mod_eq_of_lt (by omega)
              unfold patch; rw [hrp]; dsimp only
              rw [ite_eq_left hltp, ite_eq_right (by intro h; exact hmodp_ne1 h.2),
                  ite_eq_right (by intro h; exact hmodp_ne1 h.2),
                  ite_eq_right (by rintro ⟨h1, h2⟩; omega), ite_eq_right (by rintro ⟨h1, h2⟩; omega)]
            · filter_upwards [flowStage_step d.fl d.hN d.N_mid v] with u hstep
              rw [hr] at hstep; dsimp only at hstep
              rw [ite_eq_right (by intro h; exact hmod12 (Or.inr h.2.2))] at hstep; exact hstep
        · by_cases ha3 : a.val = 3
          · have ha : a = ⟨3, by decide⟩ := Fin.ext ha3; subst ha
            by_cases hmod123 : v.2.val % (gridOf m).K = 1 ∨ v.2.val % (gridOf m).K = 2 ∨ v.2.val % (gridOf m).K = 3
            · exact Eventually.of_forall fun u => d.flat_jump_repair v u i b hr hv_pos hlt hmod123
            · refine hplain_case ?_ ?_ ?_
              · intro u; unfold patch; rw [hr]; dsimp only
                rw [ite_eq_left hlt, ite_eq_right (by intro h; exact absurd h.1 (by norm_num)),
                    ite_eq_right (by intro h; exact absurd h.1 (by norm_num)),
                    ite_eq_right (by intro h; exact hmod123 (Or.inl h.2)),
                    ite_eq_right (by intro h; exact hmod123 (Or.inr (Or.inl h.2)))]
              · intro u
                obtain ⟨hvp1, hvp2⟩ := d.stepPerm_symm_pos v hv_pos
                change vp.1 = v.1 at hvp1; change vp.2.val = v.2.val - 1 at hvp2
                have hrp : mainRole vp.1 = .mark i b ⟨3, by decide⟩ := by rw [hvp1, hr]
                have hltp : vp.2.val < N_lap (i, b, ⟨3, by decide⟩) * (gridOf m).K := by omega
                have hmodp_ne12 : vp.2.val % (gridOf m).K ≠ 1 ∧ vp.2.val % (gridOf m).K ≠ 2 := by
                  have hv_eq : v.2.val = vp.2.val + 1 := by omega
                  constructor
                  · intro h1; apply hmod123; right; left
                    rw [hv_eq, Nat.add_mod, h1, Nat.mod_eq_of_lt (by omega : 1 < (gridOf m).K)]; exact Nat.mod_eq_of_lt (by omega)
                  · intro h2; apply hmod123; right; right
                    rw [hv_eq, Nat.add_mod, h2, Nat.mod_eq_of_lt (by omega : 1 < (gridOf m).K)]; exact Nat.mod_eq_of_lt (by omega)
                unfold patch; rw [hrp]; dsimp only
                rw [ite_eq_left hltp, ite_eq_right (by intro h; exact absurd h.1 (by norm_num)),
                    ite_eq_right (by intro h; exact absurd h.1 (by norm_num)),
                    ite_eq_right (by intro h; exact hmodp_ne12.1 h.2),
                    ite_eq_right (by intro h; exact hmodp_ne12.2 h.2)]
              · filter_upwards [flowStage_step d.fl d.hN d.N_mid v] with u hstep
                rw [hr] at hstep; dsimp only at hstep
                rw [ite_eq_right (by intro h; exact ha04 h.1)] at hstep; exact hstep
          · -- Idle mark (`a ∈ {1, 2, 5, 6}`)
            refine hplain_case ?_ ?_ ?_
            · intro u; unfold patch; rw [hr]; dsimp only
              rw [ite_eq_left hlt, ite_eq_right (by intro h; exact ha04 (Or.inl h.1)),
                  ite_eq_right (by intro h; exact ha04 (Or.inr h.1)),
                  ite_eq_right (by intro h; exact ha3 h.1), ite_eq_right (by intro h; exact ha3 h.1)]
            · intro u
              obtain ⟨hvp1, hvp2⟩ := d.stepPerm_symm_pos v hv_pos
              change vp.1 = v.1 at hvp1; change vp.2.val = v.2.val - 1 at hvp2
              have hrp : mainRole vp.1 = .mark i b a := by rw [hvp1, hr]
              have hltp : vp.2.val < N_lap (i, b, a) * (gridOf m).K := by omega
              unfold patch; rw [hrp]; dsimp only
              rw [ite_eq_left hltp, ite_eq_right (by intro h; exact ha04 (Or.inl h.1)),
                  ite_eq_right (by intro h; exact ha04 (Or.inr h.1)),
                  ite_eq_right (by intro h; exact ha3 h.1), ite_eq_right (by intro h; exact ha3 h.1)]
            · filter_upwards [flowStage_step d.fl d.hN d.N_mid v] with u hstep
              rw [hr] at hstep; dsimp only at hstep
              rw [ite_eq_right (by intro h; exact ha04 h.1)] at hstep; exact hstep
      · -- Exit slot `v.2.val = N_lap * K`
        have hN : v.2.val = N_lap (i, b, a) * (gridOf m).K := by
          have hvlt := v.2.isLt
          have hsc : slotCount N_lap v.1 = N_lap (i, b, a) * (gridOf m).K + 1 := by unfold slotCount; rw [hr]
          change v.2.val < slotCount N_lap v.1 at hvlt
          omega
        refine hplain_case ?_ ?_ ?_
        · intro u; unfold patch; rw [hr]; dsimp only; rw [ite_eq_right hlt]
        · intro u
          obtain ⟨hvp1, hvp2⟩ := d.stepPerm_symm_pos v hv_pos
          change vp.1 = v.1 at hvp1; change vp.2.val = v.2.val - 1 at hvp2
          have hrp : mainRole vp.1 = .mark i b a := by rw [hvp1, hr]
          have hltp : vp.2.val < N_lap (i, b, a) * (gridOf m).K := by omega
          have hmodp : vp.2.val % (gridOf m).K = (gridOf m).K - 1 := by
            have hNpos : 1 ≤ N_lap (i, b, a) := by
              dsimp only [N_lap, flowLapCount]
              split_ifs
              · exact d.hN
              · exact d.hN_mid_pos (i, b)
              · exact le_rfl
            have h1 : vp.2.val = (N_lap (i, b, a) - 1) * (gridOf m).K + ((gridOf m).K - 1) := by
              have hmul : N_lap (i, b, a) * (gridOf m).K = (N_lap (i, b, a) - 1) * (gridOf m).K + (gridOf m).K := by
                have : N_lap (i, b, a) = (N_lap (i, b, a) - 1) + 1 := by omega
                conv_lhs => rw [this, add_mul, one_mul]
              omega
            rw [h1, add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
          unfold patch; rw [hrp]; dsimp only
          rw [ite_eq_left hltp, ite_eq_right (by rintro ⟨h1, h2⟩; omega), ite_eq_right (by rintro ⟨h1, h2⟩; omega),
              ite_eq_right (by rintro ⟨h1, h2⟩; omega), ite_eq_right (by rintro ⟨h1, h2⟩; omega)]
        · filter_upwards [flowStage_step d.fl d.hN d.N_mid v] with u hstep
          rw [hr] at hstep; dsimp only at hstep
          rw [ite_eq_right (by
            rintro ⟨ha04, hltN, _⟩
            have hNeq : N_lap (i, b, a) = d.N := by dsimp only [N_lap, flowLapCount]; rw [ite_eq_left ha04]
            have hN' : v.2.val = d.N * (gridOf m).K := by rw [hN, hNeq]
            omega)] at hstep
          exact hstep
  | sw i b => exact absurd hr (hnsw i b)
  | pflip s =>
    refine hplain_case ?_ ?_ ?_
    · intro u; unfold patch; rw [hr]
    · intro u
      have hnm : ∀ i b a, mainRole vp.1 ≠ .mark i b a := by
        by_cases hv_pos : 0 < v.2.val
        · have hv1 := (d.stepPerm_symm_pos v hv_pos).1
          rw [hv1, hr]; intro _ _ _ h; cases h
        · have hv1 := (d.stepPerm_symm_zero v (by omega)).1
          have hpv : v.1.val = (gridOf m).gapJ s := congrArg Fin.val ((mainRole_pflip_iff v.1 s).mp hr).1
          have hM := (gridOf m).M_eq; have hL := (gridOf m).L_ge
          have h1 : (gridOf m).gapJ s = s.val * (gridOf m).M + 4 * (gridOf m).L := by unfold V3.GridParams.gapJ; omega
          have hpos : 0 < v.1.val := by omega
          have hpm : vp.1.val % (gridOf m).M = (gridOf m).M / 2 - 1 := by
            rw [hv1, (gridOf m).mainPrev_val_pos hpos, hpv]
            rw [show (gridOf m).gapJ s - 1 = (4 * (gridOf m).L - 1) + s.val * (gridOf m).M by omega,
                Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]; omega
          have hM := (gridOf m).M_eq; have hL := (gridOf m).L_ge
          have hpl : mainRole vp.1 = .plain := mainRole_plain_of_mod_ne _ (by omega) (by omega)
          rw [hpl]; intro _ _ _ h; cases h
      unfold patch; cases hrp : mainRole vp.1 with
      | mark i' b' a' => exact absurd hrp (hnm i' b' a')
      | _ => rfl
    · filter_upwards [flowStage_step d.fl d.hN d.N_mid v] with u hstep
      rw [hr] at hstep; exact hstep
  | qbend i hi isOut =>
    refine hplain_case ?_ ?_ ?_
    · intro u; unfold patch; rw [hr]
    · intro u
      have hnm : ∀ i' b' a', mainRole vp.1 ≠ .mark i' b' a' := by
        by_cases hv_pos : 0 < v.2.val
        · have hv1 := (d.stepPerm_symm_pos v hv_pos).1
          rw [hv1, hr]; intro _ _ _ h; cases h
        · have hv1 := (d.stepPerm_symm_zero v (by omega)).1
          have hp' : v.1.val = (gridOf m).gapJ (qbendGap i isOut) :=
            congrArg Fin.val ((mainRole_qbend_iff v.1 i hi isOut).mp hr)
          have hM := (gridOf m).M_eq; have hL := (gridOf m).L_ge
          have h1 : (gridOf m).gapJ (qbendGap i isOut) = (qbendGap i isOut).val * (gridOf m).M + 4 * (gridOf m).L := by
            unfold V3.GridParams.gapJ; omega
          have hpos : 0 < v.1.val := by omega
          have hpm : vp.1.val % (gridOf m).M = 4 * (gridOf m).L - 1 := by
            rw [hv1, (gridOf m).mainPrev_val_pos hpos, hp']
            rw [show (gridOf m).gapJ (qbendGap i isOut) - 1 = (4 * (gridOf m).L - 1) + (qbendGap i isOut).val * (gridOf m).M by omega,
                Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
          have hpl : mainRole vp.1 = .plain := mainRole_plain_of_mod_ne _ (by omega) (by omega)
          rw [hpl]; intro _ _ _ h; cases h
      unfold patch; cases hrp : mainRole vp.1 with
      | mark i' b' a' => exact absurd hrp (hnm i' b' a')
      | _ => rfl
    · filter_upwards [flowStage_step d.fl d.hN d.N_mid v] with u hstep
      rw [hr] at hstep; exact hstep
  | plain =>
    refine hplain_case ?_ ?_ ?_
    · intro u; unfold patch; rw [hr]
    · intro u
      have hv0 : v.2.val = 0 := by
        have hvlt := v.2.isLt; have hsc : slotCount N_lap v.1 = 1 := by unfold slotCount; rw [hr]
        change v.2.val < slotCount N_lap v.1 at hvlt; omega
      obtain ⟨hvp1, hvp2⟩ := d.stepPerm_symm_zero v hv0
      change vp.1 = (gridOf m).mainPrev v.1 at hvp1
      change vp.2.val = slotCount N_lap ((gridOf m).mainPrev v.1) - 1 at hvp2
      unfold patch; cases hrp : mainRole vp.1 with
      | mark i' b' a' =>
        dsimp only
        have hsc : slotCount N_lap vp.1 = N_lap (i', b', a') * (gridOf m).K + 1 := by unfold slotCount; rw [hrp]
        have hvp2' : vp.2.val = N_lap (i', b', a') * (gridOf m).K := by rw [hvp2, ← hvp1, hsc]; omega
        rw [ite_eq_right (by change ¬ vp.2.val < N_lap (i', b', a') * (gridOf m).K; omega)]
      | _ => rfl
    · filter_upwards [flowStage_step d.fl d.hN d.N_mid v] with u hstep
      rw [hr] at hstep; exact hstep

/-- Stage 3: `OnWalls` for Copy 1. -/
theorem on_walls {G : Wall m (flowLapCount d.N d.N_mid) → E m → ℝ}
    {B : Vert m (flowLapCount d.N d.N_mid) → Submodule ℝ (E m)}
    (hFlat : ∀ v, (∀ i b, mainRole v.1 ≠ .sw i b) →
      (∃ c : ℝ, d.pi.momDir ((stepPerm (flowLapCount d.N d.N_mid)).symm v) - d.pi.momDir v =
        c • d.pi.wallNormal (wallOf (flowLapCount d.N d.N_mid) v)) ∧
      ∀ z : B v, G (wallOf (flowLapCount d.N d.N_mid) v) (d.pi.Q0 v + z.val) = 0 ∧
        fderiv ℝ (G (wallOf (flowLapCount d.N d.N_mid) v)) (d.pi.Q0 v + z.val) =
          innerSL ℝ (d.pi.wallNormal (wallOf (flowLapCount d.N d.N_mid) v)))
    (hSw_G : ∀ (i : Fin (m + 1)) (b : Bool),
      let v_sw : Vert m (flowLapCount d.N d.N_mid) := ⟨(gridOf m).siteIdx (swSite i b), ⟨0, slotCount_pos _ _⟩⟩
      let φ := pg.mainAng ((gridOf m).siteIdx (swSite i b))
      ∀ᶠ U in 𝓝 (β_of m), ∀ z : B v_sw,
        G (wallOf (flowLapCount d.N d.N_mid) v_sw)
          (d.pi.Q0 v_sw + d.pi.c_sw • V3.swShift (β_of m) (V3.left2 φ) (-V3.dir2 φ) (if b then 1 else -1) U + z.val) = 0 ∧
        fderiv ℝ (G (wallOf (flowLapCount d.N d.N_mid) v_sw))
          (d.pi.Q0 v_sw + d.pi.c_sw • V3.swShift (β_of m) (V3.left2 φ) (-V3.dir2 φ) (if b then 1 else -1) U + z.val) =
          (cos (U - β_of m))⁻¹ • innerSL ℝ (V3.swNormal (β_of m) (V3.left2 φ) (-V3.dir2 φ) (if b then 1 else -1) U)) :
    ∀ᶠ x in 𝓝 (0 : Circular.Param m), ∀ v : Vert m (flowLapCount d.N d.N_mid),
      ContDiffAt ℝ ∞ (d.Q v) x ∧
      ∀ z : B v,
        G (wallOf (flowLapCount d.N d.N_mid) v) (d.Q v x + z.val) = 0 ∧
        ∃ c : ℝ, pull (labelOf (flowLapCount d.N d.N_mid)) (form ∘ d.patch) ((stepPerm (flowLapCount d.N d.N_mid)).symm v) x -
          pull (labelOf (flowLapCount d.N d.N_mid)) (form ∘ d.patch) v x =
          c • fderiv ℝ (G (wallOf (flowLapCount d.N d.N_mid) v)) (d.Q v x + z.val) := by
  let N_lap := flowLapCount d.N d.N_mid
  have hsw_ang_tend (i : Fin (m + 1)) (b : Bool) :
      Tendsto (swAngleOf (β_of m) i b) (𝓝 (0 : Circular.Param m)) (𝓝 (β_of m)) := by
    have h0 : swAngleOf (β_of m) i b 0 = β_of m := swAngleOf_zero (β_of m) i b
    simpa only [h0] using (swAngleOf_smooth (β_of m) i b).self_of_nhds.continuousAt.tendsto
  have hsw_all : ∀ᶠ x in 𝓝 (0 : Circular.Param m), ∀ (i : Fin (m + 1)) (b : Bool),
      ContDiffAt ℝ ∞ (swAngleOf (β_of m) i b) x ∧
      ContDiffAt ℝ ∞ (V3.swShift (β_of m) (V3.left2 (m := m) (pg.mainAng ((gridOf m).siteIdx (swSite i b))))
        (-V3.dir2 (m := m) (pg.mainAng ((gridOf m).siteIdx (swSite i b)))) (if b then 1 else -1))
        (swAngleOf (β_of m) i b x) ∧
      cos (swAngleOf (β_of m) i b x - β_of m) ≠ 0 ∧
      ∀ z : B ⟨(gridOf m).siteIdx (swSite i b), ⟨0, slotCount_pos _ _⟩⟩,
        let v_sw : Vert m N_lap := ⟨(gridOf m).siteIdx (swSite i b), ⟨0, slotCount_pos _ _⟩⟩
        let φ := pg.mainAng ((gridOf m).siteIdx (swSite i b))
        G (wallOf N_lap v_sw)
          (d.pi.Q0 v_sw + d.pi.c_sw • V3.swShift (β_of m) (V3.left2 φ) (-V3.dir2 φ) (if b then 1 else -1) (swAngleOf (β_of m) i b x) + z.val) = 0 ∧
        fderiv ℝ (G (wallOf N_lap v_sw))
          (d.pi.Q0 v_sw + d.pi.c_sw • V3.swShift (β_of m) (V3.left2 φ) (-V3.dir2 φ) (if b then 1 else -1) (swAngleOf (β_of m) i b x) + z.val) =
          (cos (swAngleOf (β_of m) i b x - β_of m))⁻¹ •
            innerSL ℝ (V3.swNormal (β_of m) (V3.left2 φ) (-V3.dir2 φ) (if b then 1 else -1) (swAngleOf (β_of m) i b x)) := by
    rw [eventually_all]; intro i; rw [eventually_all]; intro b
    have hcos_ne : ∀ᶠ U in 𝓝 (β_of m), cos (U - β_of m) ≠ 0 :=
      (Real.continuous_cos.comp (continuous_id.sub continuous_const)).continuousAt.eventually_ne (by simp)
    have hsh_sm : ∀ᶠ U in 𝓝 (β_of m), ContDiffAt ℝ ∞ (V3.swShift (β_of m)
        (V3.left2 (m := m) (pg.mainAng ((gridOf m).siteIdx (swSite i b))))
        (-V3.dir2 (m := m) (pg.mainAng ((gridOf m).siteIdx (swSite i b)))) (if b then 1 else -1)) U := by
      have h : ContDiff ℝ ∞ (V3.swShift (β_of m)
          (V3.left2 (m := m) (pg.mainAng ((gridOf m).siteIdx (swSite i b))))
          (-V3.dir2 (m := m) (pg.mainAng ((gridOf m).siteIdx (swSite i b)))) (if b then 1 else -1)) := by
        unfold V3.swShift V3.swF V3.swFp V3.swNormal V3.swTangent; fun_prop
      exact Eventually.of_forall fun U => h.contDiffAt
    filter_upwards [swAngleOf_smooth (β_of m) i b, (hsw_ang_tend i b).eventually hsh_sm,
      (hsw_ang_tend i b).eventually hcos_ne, (hsw_ang_tend i b).eventually (hSw_G i b)]
      with x h1 h2 h3 h4
    exact ⟨h1, h2, h3, h4⟩
  have hflat_all : ∀ᶠ x in 𝓝 (0 : Circular.Param m), ∀ v : Vert m N_lap,
      (∀ i b, mainRole v.1 ≠ .sw i b) →
      ∃ t : ℝ, d.patch ((stepPerm N_lap).symm v) (select (labelOf N_lap) v x) -
        d.patch v (select (labelOf N_lap) v x) =
        t • (d.pi.momDir ((stepPerm N_lap).symm v) - d.pi.momDir v) := by
    rw [eventually_all]; intro v
    by_cases hnsw : ∀ i b, mainRole v.1 ≠ .sw i b
    · filter_upwards [(select_limit (labelOf N_lap) v).eventually (d.flat_jump v hnsw)] with x hx _
      exact hx
    · exact Eventually.of_forall fun _ h => absurd h hnsw
  have hjumps := eventually_all.mpr fun i : Fin (m + 1) => switch_jump_and_shift d.pi i
  filter_upwards [hsw_all, hflat_all, hjumps] with x hx_sw hx_fl hx_jmp v
  cases hr : mainRole v.1 with
  | sw i b =>
    have hv_eq : v = ⟨(gridOf m).siteIdx (swSite i b), ⟨0, slotCount_pos _ _⟩⟩ := by
      have hp := (mainRole_eq_sw_iff v.1 i b).mp hr
      have hsc : slotCount N_lap v.1 = 1 := by unfold slotCount; rw [hr]
      have hlt1 : v.2.val < 1 := lt_of_lt_of_eq v.2.isLt hsc
      exact vert_ext hp (by dsimp only; omega)
    subst hv_eq
    obtain ⟨hang_sm, hsh_sm, hcos_ne, hG_sw⟩ := hx_sw i b
    constructor
    · have hQ_eq : d.Q ⟨(gridOf m).siteIdx (swSite i b), ⟨0, slotCount_pos _ _⟩⟩ =
          fun y => d.pi.Q0 ⟨(gridOf m).siteIdx (swSite i b), ⟨0, slotCount_pos _ _⟩⟩ +
            d.pi.c_sw • V3.swShift (β_of m) (V3.left2 (pg.mainAng ((gridOf m).siteIdx (swSite i b))))
              (-V3.dir2 (pg.mainAng ((gridOf m).siteIdx (swSite i b)))) (if b then 1 else -1)
              (swAngleOf (β_of m) i b y) := by funext y; unfold Q; rw [mainRole_swSite i b]
      rw [hQ_eq]
      exact contDiffAt_const.add ((hsh_sm.comp x hang_sm).const_smul d.pi.c_sw)
    · intro z
      obtain ⟨hGz, hfd⟩ := hG_sw z
      have hQx : d.Q ⟨(gridOf m).siteIdx (swSite i b), ⟨0, slotCount_pos _ _⟩⟩ x =
          d.pi.Q0 ⟨(gridOf m).siteIdx (swSite i b), ⟨0, slotCount_pos _ _⟩⟩ +
            d.pi.c_sw • V3.swShift (β_of m) (V3.left2 (pg.mainAng ((gridOf m).siteIdx (swSite i b))))
              (-V3.dir2 (pg.mainAng ((gridOf m).siteIdx (swSite i b)))) (if b then 1 else -1)
              (swAngleOf (β_of m) i b x) := by unfold Q; rw [mainRole_swSite i b]
      rw [hQx]; refine ⟨hGz, ?_⟩; rw [hfd]
      let v_sw : Vert m N_lap := ⟨(gridOf m).siteIdx (swSite i b), ⟨0, slotCount_pos _ _⟩⟩
      have hst_sw := flowStage_switch d.fl d.N d.N_mid i b
      have hp_v : d.patch v_sw = V3.sphChart (d.pi.momDir v_sw) (frameOf d.pi.momDir d.bc.θ pg v_sw) := by
        funext u; unfold patch; rw [hst_sw.1, id_eq, mainRole_swSite i b]
      have hp_prev : d.patch ((stepPerm N_lap).symm v_sw) =
          V3.sphChart (d.pi.momDir ((stepPerm N_lap).symm v_sw))
            (frameOf d.pi.momDir d.bc.θ pg ((stepPerm N_lap).symm v_sw)) := by
        have hprev_pl : mainRole ((stepPerm N_lap).symm v_sw).1 = .plain := by
          have h1 : ((stepPerm N_lap).symm v_sw).1 = (gridOf m).mainPrev v_sw.1 :=
            (d.stepPerm_symm_zero v_sw rfl).1
          rw [h1]; exact prev_plain_of_sw i b
        funext u; unfold patch; rw [hst_sw.2, id_eq, hprev_pl]
      have hpull : pull (labelOf N_lap) (form ∘ d.patch) ((stepPerm N_lap).symm v_sw) x -
          pull (labelOf N_lap) (form ∘ d.patch) v_sw x =
          innerSL ℝ (d.patch ((stepPerm N_lap).symm v_sw) (select (labelOf N_lap) ((stepPerm N_lap).symm v_sw) x) -
            d.patch v_sw (select (labelOf N_lap) v_sw x)) := by ext y; simp [pull, form]
      rw [hpull, hp_v, hp_prev]
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte]
        obtain ⟨hA, -, -, -, -⟩ := hx_jmp i
        change _ = _ • V3.swNormal (β_of m) _ _ _ (swAngleOf (β_of m) i false x) at hA
        rw [hA, map_smul]
        refine ⟨(rho (coordOf i) (uTrue x) * (2 * sin (β_of m + angle (coordOf i) (uTrue x) -
            angle (coordOf i) (uBlock (coordOf i) false x)))) * cos (swAngleOf (β_of m) i false x - β_of m), ?_⟩
        rw [smul_smul, mul_assoc, mul_inv_cancel₀ hcos_ne, mul_one]
      · simp only [↓reduceIte]
        obtain ⟨-, hB, -, -, -⟩ := hx_jmp i
        change _ = _ • V3.swNormal (β_of m) _ _ _ (swAngleOf (β_of m) i true x) at hB
        rw [hB, map_smul]
        refine ⟨(rho (coordOf i) (uTrue x) * (2 * sin (β_of m + angle (coordOf i) (uBlock (coordOf i) false x) +
            angle (coordOf i) (uTrue x)))) * cos (swAngleOf (β_of m) i true x - β_of m), ?_⟩
        rw [smul_smul, mul_assoc, mul_inv_cancel₀ hcos_ne, mul_one]
  | _ =>
    have hnsw : ∀ i b, mainRole v.1 ≠ .sw i b := fun i b h => by rw [hr] at h; cases h
    have hQ_const : d.Q v = fun _ => d.pi.Q0 v := by funext y; unfold Q; rw [hr]
    obtain ⟨⟨c_mom, hmom⟩, hG_fl⟩ := hFlat v hnsw
    obtain ⟨t_fl, hfl⟩ := hx_fl v hnsw
    have hsel_eq := select_labelOf_nonSwitch hnsw x
    refine ⟨by rw [hQ_const]; exact contDiffAt_const, fun z => ?_⟩
    rw [hQ_const]; dsimp only
    obtain ⟨hGz, hfd⟩ := hG_fl z
    refine ⟨hGz, t_fl * c_mom, ?_⟩
    rw [hfd]
    ext y
    simp only [pull, Function.comp_apply, form, sub_apply,
      smul_apply, innerSL_apply_apply, smul_eq_mul]
    rw [hsel_eq, ← inner_sub_left, hfl, hmom, smul_smul, real_inner_smul_left]

set_option maxRecDepth 4096 in
/-- Stage 4A: Fixed-vertex agreement between `d.pi` and `d.pi_base`. -/
theorem fix_agree (v : Vert m (flowLapCount d.N d.N_mid)) (hv : isFixedMain v.1 = true) (u : U m) :
    d.pi.lenOf v * inner ℝ (d.pi.velDir v) (d.patch v u) =
      d.pi_base.lenOf (fixedToBase d.N_mid v hv) *
        inner ℝ (d.pi_base.velDir (fixedToBase d.N_mid v hv)) (d.patchFixed (fixedToBase d.N_mid v hv) u) := by
  let vb := fixedToBase d.N_mid v hv
  have hN_eq_of (i : Fin (m + 1)) (b : Bool) (a : Fin 7) (ha3 : a.val ≠ 3) :
      flowLapCount d.N d.N_mid (i, b, a) = flowLapCount d.N (fun _ => 1) (i, b, a) := by
    unfold flowLapCount
    by_cases h04 : a.val = 0 ∨ a.val = 4
    · rw [ite_eq_left h04, ite_eq_left h04]
    · rw [ite_eq_right h04, ite_eq_right h04, ite_eq_right ha3, ite_eq_right ha3]
  have hst : flowStage d.fl d.N d.N_mid v u = flowStage d.fl d.N (fun _ => 1) vb u := by
    unfold flowStage; rfl
  have hmom : d.pi.momDir v = d.pi_base.momDir vb := by
    unfold PolyInput.momDir; dsimp only [vb, fixedToBase]
    cases hr : mainRole v.1 with
    | mark i b a =>
      have ha3 : a.val ≠ 3 := by unfold isFixedMain at hv; rw [hr] at hv; simpa using hv
      have hN := hN_eq_of i b a ha3
      dsimp only [pi, pi_base, mkPoly]
      by_cases htop : v.2.val = flowLapCount d.N d.N_mid (i, b, a) * (gridOf m).K
      · have htop' : v.2.val = flowLapCount d.N (fun _ => 1) (i, b, a) * (gridOf m).K := by rwa [← hN]
        rw [ite_eq_left htop, ite_eq_left htop']
        unfold MarkRealization.dirOut
        by_cases h0 : a.val = 0
        · rw [dite_eq_left h0, dite_eq_left h0, castMR_Cout, castMR_Cout]
        · rw [dite_eq_right h0, dite_eq_right h0]
          by_cases h4 : a.val = 4
          · rw [dite_eq_left h4, dite_eq_left h4, castMR_Cout, castMR_Cout]
          · rw [dite_eq_right h4, dite_eq_right h4, dite_eq_right ha3, dite_eq_right ha3, castMR_Cout, castMR_Cout]
      · have htop' : v.2.val ≠ flowLapCount d.N (fun _ => 1) (i, b, a) * (gridOf m).K := by rwa [← hN]
        rw [ite_eq_right htop, ite_eq_right htop']
    | plain =>
      dsimp only [pi, pi_base, mkPoly]
      cases hrn : mainRole ((gridOf m).mainNext v.1) with
      | mark i b a =>
        dsimp only
        have ha3 : a.val ≠ 3 := by unfold isFixedMain at hv; rw [hr, hrn] at hv; simpa using hv
        unfold MarkRealization.dirIn
        by_cases h0 : a.val = 0
        · rw [dite_eq_left h0, dite_eq_left h0, castMR_Cin, castMR_Cin]
        · rw [dite_eq_right h0, dite_eq_right h0]
          by_cases h4 : a.val = 4
          · rw [dite_eq_left h4, dite_eq_left h4, castMR_Cin, castMR_Cin]
          · rw [dite_eq_right h4, dite_eq_right h4, dite_eq_right ha3, dite_eq_right ha3, castMR_Cin, castMR_Cin]
      | _ => rfl
    | _ => rfl
  have hfr : frameOf d.pi.momDir d.bc.θ pg v = frameOf d.pi_base.momDir d.bc.θ pg vb := by
    funext k; unfold frameOf; dsimp only [vb, fixedToBase]
    cases hr : mainRole v.1 with
    | qbend _ _ _ => rfl
    | _ => rw [hmom]
  have hvel_nonmark (p : PolyInput pg r) (w : Vert m p.N_lap) (hnm : ∀ i b a, mainRole w.1 ≠ .mark i b a) :
      p.velDir w = p.momDir w := by
    unfold PolyInput.velDir; cases hr : mainRole w.1 with
    | mark i b a => exact absurd hr (hnm i b a)
    | _ => rfl
  have hvel : d.pi.velDir v = d.pi_base.velDir vb := by
    cases hr : mainRole v.1 with
    | mark i b a =>
      unfold PolyInput.velDir; dsimp only [vb, fixedToBase]; rw [hr]
      have ha3 : a.val ≠ 3 := by unfold isFixedMain at hv; rw [hr] at hv; simpa using hv
      have hN := hN_eq_of i b a ha3
      dsimp only [pi, pi_base, mkPoly]
      by_cases htop : v.2.val = flowLapCount d.N d.N_mid (i, b, a) * (gridOf m).K
      · have htop' : v.2.val = flowLapCount d.N (fun _ => 1) (i, b, a) * (gridOf m).K := by rwa [← hN]
        rw [ite_eq_left htop, ite_eq_left htop']
        unfold MarkRealization.dirOut
        by_cases h0 : a.val = 0
        · rw [dite_eq_left h0, dite_eq_left h0, castMR_Cout, castMR_Cout]
        · rw [dite_eq_right h0, dite_eq_right h0]
          by_cases h4 : a.val = 4
          · rw [dite_eq_left h4, dite_eq_left h4, castMR_Cout, castMR_Cout]
          · rw [dite_eq_right h4, dite_eq_right h4, dite_eq_right ha3, dite_eq_right ha3, castMR_Cout, castMR_Cout]
      · have htop' : v.2.val ≠ flowLapCount d.N (fun _ => 1) (i, b, a) * (gridOf m).K := by rwa [← hN]
        rw [ite_eq_right htop, ite_eq_right htop']
    | _ =>
      have hnm : ∀ i b a, mainRole v.1 ≠ .mark i b a := fun _ _ _ h => by rw [hr] at h; cases h
      rw [hvel_nonmark d.pi v hnm, hvel_nonmark d.pi_base vb hnm, hmom]
  have hlen : d.pi.lenOf v = d.pi_base.lenOf vb := by
    unfold PolyInput.lenOf; dsimp only [vb, fixedToBase]
    cases hr : mainRole v.1 with
    | mark i b a =>
      have ha3 : a.val ≠ 3 := by unfold isFixedMain at hv; rw [hr] at hv; simpa using hv
      have hN := hN_eq_of i b a ha3
      dsimp only [pi, pi_base, mkPoly]
      by_cases htop : v.2.val = flowLapCount d.N d.N_mid (i, b, a) * (gridOf m).K
      · have htop' : v.2.val = flowLapCount d.N (fun _ => 1) (i, b, a) * (gridOf m).K := by rwa [← hN]
        rw [ite_eq_left htop, ite_eq_left htop']
        unfold MarkRealization.lenOut
        by_cases h0 : a.val = 0
        · rw [dite_eq_left h0, dite_eq_left h0, castMR_Cout, castMR_Cout]
        · rw [dite_eq_right h0, dite_eq_right h0]
          by_cases h4 : a.val = 4
          · rw [dite_eq_left h4, dite_eq_left h4, castMR_Cout, castMR_Cout]
          · rw [dite_eq_right h4, dite_eq_right h4, dite_eq_right ha3, dite_eq_right ha3, castMR_Cout, castMR_Cout]
      · have htop' : v.2.val ≠ flowLapCount d.N (fun _ => 1) (i, b, a) * (gridOf m).K := by rwa [← hN]
        rw [ite_eq_right htop, ite_eq_right htop']
        by_cases h0 : a.val = 0
        · rw [dite_eq_left h0, dite_eq_left h0, castMR_lapEdgeLen, castMR_lapEdgeLen]
        · rw [dite_eq_right h0, dite_eq_right h0]
          by_cases h4 : a.val = 4
          · rw [dite_eq_left h4, dite_eq_left h4, castMR_lapEdgeLen, castMR_lapEdgeLen]
          · rw [dite_eq_right h4, dite_eq_right h4, dite_eq_right ha3, dite_eq_right ha3, castMR_lapEdgeLen, castMR_lapEdgeLen]
    | plain =>
      dsimp only [pi, pi_base, mkPoly]
      cases hrn : mainRole ((gridOf m).mainNext v.1) with
      | mark i b a =>
        dsimp only
        have ha3 : a.val ≠ 3 := by unfold isFixedMain at hv; rw [hr, hrn] at hv; simpa using hv
        unfold MarkRealization.lenIn
        by_cases h0 : a.val = 0
        · rw [dite_eq_left h0, dite_eq_left h0, castMR_Cin, castMR_Cin]
        · rw [dite_eq_right h0, dite_eq_right h0]
          by_cases h4 : a.val = 4
          · rw [dite_eq_left h4, dite_eq_left h4, castMR_Cin, castMR_Cin]
          · rw [dite_eq_right h4, dite_eq_right h4, dite_eq_right ha3, dite_eq_right ha3, castMR_Cin, castMR_Cin]
      | _ => rfl
    | _ => rfl
  have hpat : d.patch v u = d.patchFixed vb u := by
    unfold patch patchFixed; dsimp only [vb, fixedToBase]
    cases hr : mainRole v.1 with
    | mark i b a =>
      dsimp only
      have ha3 : a.val ≠ 3 := by unfold isFixedMain at hv; rw [hr] at hv; simpa using hv
      have hN := hN_eq_of i b a ha3
      rw [hN, hst]
      split_ifs with hlt h01 h41 h31 h32
      · rfl
      · rfl
      · exact absurd h31.1 ha3
      · exact absurd h32.1 ha3
      · rw [hmom, hfr]
      · rw [hmom, hfr]
    | _ => dsimp only; rw [hst, hmom, hfr]
  rw [hlen, hvel, hpat]

/-- Block-level non-fixed (`a = 3`) action sum for a single block `ib = (i, b)`. -/
theorem block_nonfix_sum (ib : Fin (m + 1) × Bool) (x : Circular.Param m) :
    let N_lap := flowLapCount d.N d.N_mid
    let blk : Finset (Vert m N_lap) := Finset.univ.filter fun v =>
      v.1 = (gridOf m).siteIdx (markSite ib.1 ib.2 ⟨3, by decide⟩) ∨
      v.1 = (gridOf m).mainPrev ((gridOf m).siteIdx (markSite ib.1 ib.2 ⟨3, by decide⟩))
    ∑ v ∈ blk, d.pi.lenOf v * inner ℝ (d.pi.velDir v) (d.patch v (select (labelOf N_lap) v x)) =
      d.L_mid_total ib * radial ((d.fl ib.1 ib.2).flow 1 (uBlock (coordOf ib.1) ib.2 x)) +
      d.C_rep ib * d.H ib ((d.fl ib.1 ib.2).flow 1 (uBlock (coordOf ib.1) ib.2 x)) := by
  have hK := (gridOf m).K_ge
  have hKp : 0 < (gridOf m).K := by omega
  rcases ib with ⟨i, b⟩
  let ib : Fin (m + 1) × Bool := (i, b)
  let N_lap := flowLapCount d.N d.N_mid
  let p3 := (gridOf m).siteIdx (markSite i b ⟨3, by decide⟩)
  let p_prev := (gridOf m).mainPrev p3
  let y := (d.fl i b).flow 1 (uBlock (coordOf i) b x)
  have hsc_p3 : slotCount N_lap p3 = d.N_mid ib * (gridOf m).K + 1 := by
    unfold slotCount; rw [mainRole_markSite]; simp [N_lap, flowLapCount, ib]
  let v_in : Vert m N_lap := ⟨p_prev, ⟨0, slotCount_pos _ _⟩⟩
  let v_out : Vert m N_lap := ⟨p3, ⟨d.N_mid ib * (gridOf m).K, by rw [hsc_p3]; omega⟩⟩
  let f_int (k : ℕ) (hk : k < d.N_mid ib * (gridOf m).K) : Vert m N_lap := ⟨p3, ⟨k, by rw [hsc_p3]; omega⟩⟩
  have hN_eq : flowLapCount d.N d.N_mid (i, b, ⟨3, by decide⟩) = d.N_mid ib := by unfold flowLapCount; simp [ib]
  have hmr_Cin : (d.pi.mr (i, b, ⟨3, by decide⟩)).Cin = (d.mr_mid i b).Cin := by
    dsimp only [pi, mkPoly]; rw [dite_eq_right (by norm_num), dite_eq_right (by norm_num), dite_eq_left rfl, castMR_Cin]
  have hmr_Cout : (d.pi.mr (i, b, ⟨3, by decide⟩)).Cout = (d.mr_mid i b).Cout := by
    dsimp only [pi, mkPoly]; rw [dite_eq_right (by norm_num), dite_eq_right (by norm_num), dite_eq_left rfl, castMR_Cout]
  have hmr_lap (k : ℕ) : (d.pi.mr (i, b, ⟨3, by decide⟩)).lapEdgeLen k = (d.mr_mid i b).lapEdgeLen k := by
    dsimp only [pi, mkPoly]; rw [dite_eq_right (by norm_num), dite_eq_right (by norm_num), dite_eq_left rfl, castMR_lapEdgeLen]
  have hterm_in : d.pi.lenOf v_in * inner ℝ (d.pi.velDir v_in) (d.patch v_in (select (labelOf N_lap) v_in x)) =
      (d.mr_mid i b).lenIn * radial y := by
    have hsel : select (labelOf N_lap) v_in x = uBlock (coordOf i) b x := select_a3_block i b v_in (Or.inr rfl) x
    have hp_pl := prev_plain_of_mark i b ⟨3, by decide⟩
    have hst := (flowStage_a3 d.fl d.N d.N_mid i b).2
    have hlen : d.pi.lenOf v_in = (d.mr_mid i b).lenIn := by
      unfold PolyInput.lenOf; dsimp only [v_in, p_prev]; rw [hp_pl]; dsimp only
      rw [(gridOf m).mainNext_mainPrev, mainRole_markSite]; dsimp only
      unfold MarkRealization.lenIn; rw [hmr_Cin]
    have hvel : d.pi.velDir v_in = d.pi.momDir v_in := by unfold PolyInput.velDir; dsimp only [v_in, p_prev]; rw [hp_pl]
    have hpat : d.patch v_in (uBlock (coordOf i) b x) = V3.sphChart (d.pi.momDir v_in) (frameOf d.pi.momDir d.bc.θ pg v_in) y := by
      unfold patch; dsimp only [v_in, p_prev]; rw [hp_pl]; dsimp only; rw [hst]
    rw [hsel, hlen, hvel, hpat, V3.sphChart_inner_v (frameOf_ortho d.pi.momDirSpec v_in)]
  have hterm_out : d.pi.lenOf v_out * inner ℝ (d.pi.velDir v_out) (d.patch v_out (select (labelOf N_lap) v_out x)) =
      (d.mr_mid i b).lenOut * radial y := by
    have hsel : select (labelOf N_lap) v_out x = uBlock (coordOf i) b x := select_a3_block i b v_out (Or.inl rfl) x
    have hst := (flowStage_a3 d.fl d.N d.N_mid i b).1 v_out (mainRole_markSite i b ⟨3, by decide⟩)
    have hlen : d.pi.lenOf v_out = (d.mr_mid i b).lenOut := by
      unfold PolyInput.lenOf; dsimp only [v_out, p3]; rw [mainRole_markSite]; dsimp only
      rw [ite_eq_left (by rw [hN_eq])]; unfold MarkRealization.lenOut; rw [hmr_Cout]
    have hvel : d.pi.velDir v_out = d.pi.momDir v_out := by
      unfold PolyInput.velDir PolyInput.momDir; dsimp only [v_out, p3]; rw [mainRole_markSite]; dsimp only
      rw [ite_eq_left (by rw [hN_eq]), ite_eq_left (by rw [hN_eq])]
    have hpat : d.patch v_out (uBlock (coordOf i) b x) = V3.sphChart (d.pi.momDir v_out) (frameOf d.pi.momDir d.bc.θ pg v_out) y := by
      unfold patch; rw [hst]; dsimp only [v_out, p3]; rw [mainRole_markSite]; dsimp only
      rw [ite_eq_right (by rw [hN_eq]; exact lt_irrefl _)]
    rw [hsel, hlen, hvel, hpat, V3.sphChart_inner_v (frameOf_ortho d.pi.momDirSpec v_out)]
  have hterm_int (k : ℕ) (hk : k < d.N_mid ib * (gridOf m).K) :
      let v := f_int k hk
      d.pi.lenOf v * inner ℝ (d.pi.velDir v) (d.patch v (select (labelOf N_lap) v x)) =
        (d.mr_mid i b).lapEdgeLen k * radial y +
        (if k % (gridOf m).K = 1 then
          (d.mr_mid i b).lapEdgeLen k * (d.a0 ib * (1 - inner ℝ (pg.lapDir (m := m) (markSite i b ⟨3, by decide⟩) ⟨1, by omega⟩)
            (pg.lapDir (markSite i b ⟨3, by decide⟩) ⟨0, by omega⟩))) * d.H ib y
         else if k % (gridOf m).K = 2 then
          (d.mr_mid i b).lapEdgeLen k * (d.b0 ib * (1 - inner ℝ (pg.lapDir (m := m) (markSite i b ⟨3, by decide⟩) ⟨2, by omega⟩)
            (pg.lapDir (markSite i b ⟨3, by decide⟩) ⟨3, by omega⟩))) * d.H ib y
         else 0) := by
    intro v
    have hsel : select (labelOf N_lap) v x = uBlock (coordOf i) b x := select_a3_block i b v (Or.inl rfl) x
    have hst := (flowStage_a3 d.fl d.N d.N_mid i b).1 v (mainRole_markSite i b ⟨3, by decide⟩)
    have hlen : d.pi.lenOf v = (d.mr_mid i b).lapEdgeLen k := by
      unfold PolyInput.lenOf; dsimp only [v, f_int, p3]; rw [mainRole_markSite]; dsimp only
      rw [ite_eq_right (by rw [hN_eq]; omega)]; exact hmr_lap k
    have hvel : d.pi.velDir v = d.pi.momDir v := by
      unfold PolyInput.velDir PolyInput.momDir; dsimp only [v, f_int, p3]; rw [mainRole_markSite]; dsimp only
      rw [ite_eq_right (by rw [hN_eq]; omega), ite_eq_right (by rw [hN_eq]; omega)]
      dsimp only [pi, mkPoly, w_all]; rw [ite_eq_right (by norm_num), ite_eq_right (by norm_num)]
    have hmom : d.pi.momDir v = pg.lapDir (markSite i b ⟨3, by decide⟩) ⟨k % (gridOf m).K, Nat.mod_lt _ hKp⟩ := by
      unfold PolyInput.momDir; dsimp only [v, f_int, p3]; rw [mainRole_markSite]; dsimp only
      rw [ite_eq_right (by rw [hN_eq]; omega)]
    rw [hsel, hlen, hvel]
    by_cases hm1 : k % (gridOf m).K = 1
    · rw [ite_eq_left hm1]
      have hmv : d.pi.momDir v = pg.lapDir (markSite i b ⟨3, by decide⟩) ⟨1, by omega⟩ := by
        rw [hmom]; exact congrArg (pg.lapDir _) (Fin.ext hm1)
      have hpat : d.patch v (uBlock (coordOf i) b x) =
          V3.sphRep1 (pg.lapDir (markSite i b ⟨3, by decide⟩) ⟨0, by omega⟩)
            (pg.lapDir (markSite i b ⟨3, by decide⟩) ⟨1, by omega⟩)
            (markFrame pg i b ⟨3, by decide⟩ ⟨1, by omega⟩) (d.a0 ib) (d.H ib) y := by
        unfold patch; rw [hst]; dsimp only [v, f_int, p3]; rw [mainRole_markSite]; dsimp only
        rw [ite_eq_left (by rw [hN_eq]; exact hk), ite_eq_right (by intro h; exact absurd h.1 (by norm_num)),
            ite_eq_right (by intro h; exact absurd h.1 (by norm_num)), ite_eq_left ⟨rfl, hm1⟩]
      rw [hmv, hpat]; unfold V3.sphRep1
      have hdir1 : inner ℝ (pg.lapDir (m := m) (markSite i b ⟨3, by decide⟩) ⟨1, by omega⟩)
          (pg.lapDir (markSite i b ⟨3, by decide⟩) ⟨1, by omega⟩) = 1 := V3.left2_norm_sq _
      rw [inner_add_right, V3.sphChart_inner_v (markFrame_ortho pg i b ⟨3, by decide⟩ ⟨1, by omega⟩),
          inner_smul_right, inner_sub_right, hdir1]; ring
    · by_cases hm2 : k % (gridOf m).K = 2
      · rw [ite_eq_right hm1, ite_eq_left hm2]
        have hmv : d.pi.momDir v = pg.lapDir (markSite i b ⟨3, by decide⟩) ⟨2, by omega⟩ := by
          rw [hmom]; exact congrArg (pg.lapDir _) (Fin.ext hm2)
        have hpat : d.patch v (uBlock (coordOf i) b x) =
            V3.sphRep2 (pg.lapDir (markSite i b ⟨3, by decide⟩) ⟨2, by omega⟩)
              (pg.lapDir (markSite i b ⟨3, by decide⟩) ⟨3, by omega⟩)
              (markFrame pg i b ⟨3, by decide⟩ ⟨2, by omega⟩) (d.b0 ib) (d.H ib) y := by
          unfold patch; rw [hst]; dsimp only [v, f_int, p3]; rw [mainRole_markSite]; dsimp only
          rw [ite_eq_left (by rw [hN_eq]; exact hk), ite_eq_right (by intro h; exact absurd h.1 (by norm_num)),
              ite_eq_right (by intro h; exact absurd h.1 (by norm_num)),
              ite_eq_right (by intro h; exact hm1 h.2), ite_eq_left ⟨rfl, hm2⟩]
        rw [hmv, hpat]; unfold V3.sphRep2
        have hdir2 : inner ℝ (pg.lapDir (m := m) (markSite i b ⟨3, by decide⟩) ⟨2, by omega⟩)
            (pg.lapDir (markSite i b ⟨3, by decide⟩) ⟨2, by omega⟩) = 1 := V3.left2_norm_sq _
        rw [inner_add_right, V3.sphChart_inner_v (markFrame_ortho pg i b ⟨3, by decide⟩ ⟨2, by omega⟩),
            inner_smul_right, inner_sub_right, hdir2]; ring
      · rw [ite_eq_right hm1, ite_eq_right hm2, add_zero]
        have hpat : d.patch v (uBlock (coordOf i) b x) = V3.sphChart (d.pi.momDir v) (frameOf d.pi.momDir d.bc.θ pg v) y := by
          unfold patch; rw [hst]; dsimp only [v, f_int, p3]; rw [mainRole_markSite]; dsimp only
          rw [ite_eq_left (by rw [hN_eq]; exact hk), ite_eq_right (by intro h; exact absurd h.1 (by norm_num)),
              ite_eq_right (by intro h; exact absurd h.1 (by norm_num)),
              ite_eq_right (by intro h; exact hm1 h.2), ite_eq_right (by intro h; exact hm2 h.2)]
        rw [hpat, V3.sphChart_inner_v (frameOf_ortho d.pi.momDirSpec v)]
  -- Partition `blk` into `{v_in} ∪ {v_out} ∪ Finset.attach (range (N_mid * K))`
  let S_int : Finset (Vert m N_lap) := (Finset.range (d.N_mid ib * (gridOf m).K)).attach.image fun k => f_int k.1 (Finset.mem_range.mp k.2)
  have hp_ne : p_prev ≠ p3 := by
    intro h; have := congrArg mainRole h; rw [prev_plain_of_mark, mainRole_markSite] at this; cases this
  have hblk_eq : Finset.univ.filter (fun v : Vert m N_lap => v.1 = p3 ∨ v.1 = p_prev) =
      insert v_in (insert v_out S_int) := by
    ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, S_int, Finset.mem_image]
    constructor
    · rintro (h1 | h2)
      · have hlt : v.2.val < d.N_mid ib * (gridOf m).K + 1 := lt_of_lt_of_eq v.2.isLt (by rw [h1, hsc_p3])
        by_cases he : v.2.val = d.N_mid ib * (gridOf m).K
        · exact Or.inr (Or.inl (vert_ext h1 he))
        · exact Or.inr (Or.inr ⟨⟨v.2.val, Finset.mem_range.mpr (by omega)⟩, Finset.mem_attach _ _, vert_ext h1.symm rfl⟩)
      · have hsc_p : slotCount N_lap p_prev = 1 := by unfold slotCount; rw [prev_plain_of_mark]
        have hlt : v.2.val < 1 := lt_of_lt_of_eq v.2.isLt (by rw [h2, hsc_p])
        exact Or.inl (vert_ext h2 (by dsimp only [v_in]; omega))
    · rintro (rfl | rfl | ⟨k, _, rfl⟩)
      · exact Or.inr rfl
      · exact Or.inl rfl
      · exact Or.inl rfl
  have hvin_not : v_in ∉ insert v_out S_int := by
    simp only [Finset.mem_insert, S_int, Finset.mem_image, not_or, not_exists, not_and]
    refine ⟨fun h => hp_ne ?_, fun k _ h => hp_ne ?_⟩
    · exact show v_in.1 = v_out.1 from congrArg Sigma.fst h
    · exact show v_in.1 = (f_int k.1 (Finset.mem_range.mp k.2)).1 from (congrArg Sigma.fst h).symm
  have hvout_not : v_out ∉ S_int := by
    simp only [S_int, Finset.mem_image, not_exists, not_and]
    intro k _ h; have := congrArg (fun z : Vert m N_lap => z.2.val) h
    have hk := Finset.mem_range.mp k.2; dsimp only [f_int, v_out] at this; omega
  have hf_inj : InjOn (fun k : {k // k ∈ Finset.range (d.N_mid ib * (gridOf m).K)} => f_int k.1 (Finset.mem_range.mp k.2))
      (Finset.range (d.N_mid ib * (gridOf m).K)).attach := by
    intro a _ b _ h; exact Subtype.ext (congrArg (fun z : Vert m N_lap => z.2.val) h)
  dsimp only; rw [hblk_eq, Finset.sum_insert hvin_not, Finset.sum_insert hvout_not,
      Finset.sum_image hf_inj, hterm_in, hterm_out]
  have hsum_int : ∑ k ∈ (Finset.range (d.N_mid ib * (gridOf m).K)).attach,
        d.pi.lenOf (f_int k.1 (Finset.mem_range.mp k.2)) *
          inner ℝ (d.pi.velDir (f_int k.1 (Finset.mem_range.mp k.2)))
            (d.patch (f_int k.1 (Finset.mem_range.mp k.2)) (select (labelOf N_lap) (f_int k.1 (Finset.mem_range.mp k.2)) x)) =
      (d.mr_mid i b).totalLapLen * radial y + d.C_rep ib * d.H ib y := by
    have h1 : ∀ k ∈ (Finset.range (d.N_mid ib * (gridOf m).K)).attach,
        d.pi.lenOf (f_int k.1 (Finset.mem_range.mp k.2)) *
          inner ℝ (d.pi.velDir (f_int k.1 (Finset.mem_range.mp k.2)))
            (d.patch (f_int k.1 (Finset.mem_range.mp k.2)) (select (labelOf N_lap) (f_int k.1 (Finset.mem_range.mp k.2)) x)) =
        (d.mr_mid i b).lapEdgeLen k.1 * radial y +
        (if k.1 % (gridOf m).K = 1 then
          (d.mr_mid i b).lapEdgeLen k.1 * (d.a0 ib * (1 - inner ℝ (pg.lapDir (m := m) (markSite i b ⟨3, by decide⟩) ⟨1, by omega⟩)
            (pg.lapDir (markSite i b ⟨3, by decide⟩) ⟨0, by omega⟩))) * d.H ib y
         else if k.1 % (gridOf m).K = 2 then
          (d.mr_mid i b).lapEdgeLen k.1 * (d.b0 ib * (1 - inner ℝ (pg.lapDir (m := m) (markSite i b ⟨3, by decide⟩) ⟨2, by omega⟩)
            (pg.lapDir (markSite i b ⟨3, by decide⟩) ⟨3, by omega⟩))) * d.H ib y
         else 0) := fun k _ => hterm_int k.1 (Finset.mem_range.mp k.2)
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib]
    rw [Finset.sum_attach (Finset.range (d.N_mid ib * (gridOf m).K)) (fun k => (d.mr_mid i b).lapEdgeLen k * radial y)]
    rw [Finset.sum_attach (Finset.range (d.N_mid ib * (gridOf m).K)) (fun k =>
      if k % (gridOf m).K = 1 then
        (d.mr_mid i b).lapEdgeLen k * (d.a0 ib * (1 - inner ℝ (pg.lapDir (m := m) (markSite i b ⟨3, by decide⟩) ⟨1, by omega⟩)
          (pg.lapDir (markSite i b ⟨3, by decide⟩) ⟨0, by omega⟩))) * d.H ib y
      else if k % (gridOf m).K = 2 then
        (d.mr_mid i b).lapEdgeLen k * (d.b0 ib * (1 - inner ℝ (pg.lapDir (m := m) (markSite i b ⟨3, by decide⟩) ⟨2, by omega⟩)
          (pg.lapDir (markSite i b ⟨3, by decide⟩) ⟨3, by omega⟩))) * d.H ib y
      else 0)]
    rw [← Finset.sum_mul]
    congr 1
    -- Group `k % K = 1` and `k % K = 2` over `range (N_mid * K)` via `r_idx * K + l`
    have hsplit (f1 f2 : ℕ → ℝ) :
        ∑ k ∈ Finset.range (d.N_mid ib * (gridOf m).K),
          (if k % (gridOf m).K = 1 then f1 k else if k % (gridOf m).K = 2 then f2 k else 0) =
        (∑ r_idx ∈ Finset.range (d.N_mid ib), f1 (r_idx * (gridOf m).K + 1)) +
        (∑ r_idx ∈ Finset.range (d.N_mid ib), f2 (r_idx * (gridOf m).K + 2)) := by
      have hite (k : ℕ) : (if k % (gridOf m).K = 1 then f1 k else if k % (gridOf m).K = 2 then f2 k else 0) =
          (if k % (gridOf m).K = 1 then f1 k else 0) + (if k % (gridOf m).K = 2 then f2 k else 0) := by
        split_ifs <;> try omega
        all_goals ring
      simp_rw [hite, Finset.sum_add_distrib]
      have hmod_sum (rem : ℕ) (hrem : rem < (gridOf m).K) (f : ℕ → ℝ) :
          ∑ k ∈ Finset.range (d.N_mid ib * (gridOf m).K), (if k % (gridOf m).K = rem then f k else 0) =
          ∑ r_idx ∈ Finset.range (d.N_mid ib), f (r_idx * (gridOf m).K + rem) := by
        rw [← Finset.sum_filter]
        refine Finset.sum_bij (fun k _ => k / (gridOf m).K) ?_ ?_ ?_ ?_
        · intro k hk
          rw [Finset.mem_range]
          have hlt := Finset.mem_range.mp (Finset.mem_filter.mp hk).1
          exact Nat.div_lt_of_lt_mul (by rwa [mul_comm])
        · intro k₁ hk₁ k₂ hk₂ hdiv
          have hm1 : k₁ % (gridOf m).K = rem := (Finset.mem_filter.mp hk₁).2
          have hm2 : k₂ % (gridOf m).K = rem := (Finset.mem_filter.mp hk₂).2
          have hd1 := Nat.div_add_mod k₁ (gridOf m).K
          have hd2 := Nat.div_add_mod k₂ (gridOf m).K
          rw [hdiv, hm1] at hd1; rw [hm2] at hd2; omega
        · intro r_idx hr
          refine ⟨r_idx * (gridOf m).K + rem, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, ?_⟩, ?_⟩
          · have hr' := Finset.mem_range.mp hr
            have h1 : (r_idx + 1) * (gridOf m).K ≤ d.N_mid ib * (gridOf m).K := Nat.mul_le_mul_right _ hr'
            rw [add_mul, one_mul] at h1; omega
          · rw [add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hrem]
          · rw [add_comm, Nat.add_mul_div_right _ _ hKp, Nat.div_eq_of_lt hrem, zero_add]
        · intro k hk
          have hm : k % (gridOf m).K = rem := (Finset.mem_filter.mp hk).2
          have hd := Nat.div_add_mod k (gridOf m).K
          congr 1; rw [mul_comm]; omega
      rw [hmod_sum 1 (by omega), hmod_sum 2 (by omega)]
    rw [hsplit]; unfold C_rep
    have hs1 : ∑ r_idx ∈ Finset.range (d.N_mid ib),
        (d.mr_mid i b).lapEdgeLen (r_idx * (gridOf m).K + 1) *
          (d.a0 ib * (1 - inner ℝ (pg.lapDir (m := m) (markSite i b ⟨3, by decide⟩) ⟨1, by omega⟩)
            (pg.lapDir (markSite i b ⟨3, by decide⟩) ⟨0, by omega⟩))) * d.H ib y =
        d.a0 ib * (1 - inner ℝ (pg.lapDir (m := m) (markSite i b ⟨3, by decide⟩) ⟨1, by omega⟩)
            (pg.lapDir (markSite i b ⟨3, by decide⟩) ⟨0, by omega⟩)) *
          (∑ r_idx ∈ Finset.range (d.N_mid ib), (d.mr_mid i b).lapEdgeLen (r_idx * (gridOf m).K + 1)) * d.H ib y := by
      rw [← Finset.sum_mul, ← Finset.sum_mul]; ring
    have hs2 : ∑ r_idx ∈ Finset.range (d.N_mid ib),
        (d.mr_mid i b).lapEdgeLen (r_idx * (gridOf m).K + 2) *
          (d.b0 ib * (1 - inner ℝ (pg.lapDir (m := m) (markSite i b ⟨3, by decide⟩) ⟨2, by omega⟩)
            (pg.lapDir (markSite i b ⟨3, by decide⟩) ⟨3, by omega⟩))) * d.H ib y =
        d.b0 ib * (1 - inner ℝ (pg.lapDir (m := m) (markSite i b ⟨3, by decide⟩) ⟨2, by omega⟩)
            (pg.lapDir (markSite i b ⟨3, by decide⟩) ⟨3, by omega⟩)) *
          (∑ r_idx ∈ Finset.range (d.N_mid ib), (d.mr_mid i b).lapEdgeLen (r_idx * (gridOf m).K + 2)) * d.H ib y := by
      rw [← Finset.sum_mul, ← Finset.sum_mul]; ring
    rw [hs1, hs2]; ring
  rw [hsum_int]; unfold L_mid_total; ring

/-- Block-level fixed-vertex action sum for a single block `ib = (i, b)`. -/
theorem block_fix_sum (ib : Fin (m + 1) × Bool) (x : Circular.Param m) :
    let N_lap := flowLapCount d.N d.N_mid
    let C_blk : ℝ := ∑ v ∈ d.S_fixed ib, d.pi_base.lenOf v * inner ℝ (d.pi_base.velDir v) (d.patchFixed v 0)
    ∑ v ∈ Finset.univ.filter (fun v : Vert m N_lap => isFixedMain v.1 = true ∧ fixedBlockOf v.1 = ib),
        d.pi.lenOf v * inner ℝ (d.pi.velDir v) (d.patch v (select (labelOf N_lap) v x)) =
      C_blk + d.R_fixed ib (uBlock (coordOf ib.1) ib.2 x) := by
  dsimp only; unfold R_fixed S_fixed
  have hbij := sum_fixedBlock_eq d.N_mid ib
    (fun v => d.pi.lenOf v * inner ℝ (d.pi.velDir v) (d.patch v (select (labelOf (flowLapCount d.N d.N_mid)) v x)))
    (fun v => d.pi_base.lenOf v * inner ℝ (d.pi_base.velDir v) (d.patchFixed v (uBlock (coordOf ib.1) ib.2 x)))
    (fun v hf hfb => by
      have hsel : select (labelOf (flowLapCount d.N d.N_mid)) v x = uBlock (coordOf ib.1) ib.2 x := by
        rw [select_fixedBlockOf, hfb]
      rw [hsel]; exact d.fix_agree v hf _)
  rw [hbij, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro v _; ring

/-- Block-level total chord sum over ALL vertices `v` with `fixedBlockOf v.1 = ib`! -/
theorem block_total_sum (ib : Fin (m + 1) × Bool)
    (hH_eq : ∀ y : U m,
      d.H ib y = (-(d.L_mid_total ib - d.M_0) / d.C_rep ib) * (radial y - 1) +
        (-1 / d.C_rep ib) * d.R_fixed ib ((d.fl ib.1 ib.2).flow (-1) y))
    (hC_pos : 0 < d.C_rep ib) :
    let N_lap := flowLapCount d.N d.N_mid
    let C_blk : ℝ := ∑ v ∈ d.S_fixed ib, d.pi_base.lenOf v * inner ℝ (d.pi_base.velDir v) (d.patchFixed v 0)
    ∀ᶠ x in 𝓝 (0 : Circular.Param m),
      ∑ v ∈ Finset.univ.filter (fun v : Vert m N_lap => fixedBlockOf v.1 = ib),
          pull (labelOf N_lap) (form ∘ d.patch) v x (d.pi.Q0 (stepPerm N_lap v) - d.pi.Q0 v) =
        C_blk + d.L_mid_total ib -
          d.pi.c_sw * swDeficitDual (β_of m) (β_of_pos m) (β_of_lt m) ib.1 ib.2 (uBlock (coordOf ib.1) ib.2 x) := by
  let N_lap := flowLapCount d.N d.N_mid
  have hball : ∀ᶠ x in 𝓝 (0 : Circular.Param m), uBlock (coordOf ib.1) ib.2 x ∈ ball (0 : U m) (d.fl ib.1 ib.2).δ :=
    (uBlock_tendsto (coordOf ib.1) ib.2).eventually (Metric.ball_mem_nhds 0 (d.fl ib.1 ib.2).hδ_pos)
  have htcost := (uBlock_tendsto (coordOf ib.1) ib.2).eventually (swTargetDual_cost (β_of_pos m) (β_of_lt m) ib.1 ib.2)
  filter_upwards [hball, htcost] with x hx_ball hx_tc
  have hterm_eq : ∑ v ∈ Finset.univ.filter (fun v : Vert m N_lap => fixedBlockOf v.1 = ib),
        pull (labelOf N_lap) (form ∘ d.patch) v x (d.pi.Q0 (stepPerm N_lap v) - d.pi.Q0 v) =
      ∑ v ∈ Finset.univ.filter (fun v : Vert m N_lap => fixedBlockOf v.1 = ib),
        d.pi.lenOf v * inner ℝ (d.pi.velDir v) (d.patch v (select (labelOf N_lap) v x)) := by
    apply Finset.sum_congr rfl; intro v _
    simp only [pull, Function.comp_apply, form, innerSL_apply_apply]
    have hch := (d.pi.chord_eq v).2
    change d.pi.Q0 (stepPerm N_lap v) - d.pi.Q0 v = d.pi.lenOf v • d.pi.velDir v at hch
    rw [hch, inner_smul_right, real_inner_comm (d.pi.velDir v)]
  rw [hterm_eq]
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ.filter fun v : Vert m N_lap => fixedBlockOf v.1 = ib)
      (fun v => isFixedMain v.1 = true)]
  have hf1 : (Finset.univ.filter fun v : Vert m N_lap => fixedBlockOf v.1 = ib).filter (fun v => isFixedMain v.1 = true) =
      Finset.univ.filter fun v : Vert m N_lap => isFixedMain v.1 = true ∧ fixedBlockOf v.1 = ib := by
    ext v; simp [and_comm]
  have hf2 : (Finset.univ.filter fun v : Vert m N_lap => fixedBlockOf v.1 = ib).filter (fun v => ¬ isFixedMain v.1 = true) =
      Finset.univ.filter fun v : Vert m N_lap =>
        v.1 = (gridOf m).siteIdx (markSite ib.1 ib.2 ⟨3, by decide⟩) ∨
        v.1 = (gridOf m).mainPrev ((gridOf m).siteIdx (markSite ib.1 ib.2 ⟨3, by decide⟩)) := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.not_eq_true, isFixedMain_eq_false_iff]
    constructor
    · rintro ⟨hfb, i', b', h1 | h2⟩
      · have heq : (i', b') = ib := by rw [← hfb, h1, fixedBlockOf_markSite]
        cases heq; exact Or.inl h1
      · have heq : (i', b') = ib := by rw [← hfb, h2, fixedBlockOf_mainPrev_mark3]
        cases heq; exact Or.inr h2
    · rintro (h1 | h2)
      · exact ⟨by rw [h1, fixedBlockOf_markSite], ib.1, ib.2, Or.inl h1⟩
      · exact ⟨by rw [h2, fixedBlockOf_mainPrev_mark3], ib.1, ib.2, Or.inr h2⟩
  rw [hf1, hf2, d.block_fix_sum ib x, d.block_nonfix_sum ib x]
  let u := uBlock (coordOf ib.1) ib.2 x
  let y := (d.fl ib.1 ib.2).flow 1 u
  have hinv : (d.fl ib.1 ib.2).flow (-1) y = u := by
    dsimp only [y]
    have := (d.fl ib.1 ib.2).hflow_add (-1) ⟨le_rfl, by norm_num⟩ 1 ⟨by norm_num, le_rfl⟩ (by simp) u hx_ball
    simpa only [neg_add_cancel, (d.fl ib.1 ib.2).hflow_0 u hx_ball] using this
  have hfl1 : y = swTargetDual (β_of m) (β_of_pos m) (β_of_lt m) ib.1 ib.2 u :=
    (d.fl ib.1 ib.2).hflow_1 u hx_ball
  have hH_val : d.H ib y =
      (-(d.L_mid_total ib - d.M_0) / d.C_rep ib) * (radial y - 1) + (-1 / d.C_rep ib) * d.R_fixed ib u := by
    rw [hH_eq y, hinv]
  have hM0_def : d.M_0 * (1 - radial y) =
      d.pi.c_sw * swDeficitDual (β_of m) (β_of_pos m) (β_of_lt m) ib.1 ib.2 u := by
    rw [hfl1, ← hx_tc]
    have hc : d.pi.c_sw * swCentralDual (β_of m) m = d.M_0 :=
      div_mul_cancel₀ d.M_0 (swCentralDual_pos (β_of_pos m) (β_of_lt m) m).ne'
    rw [← mul_assoc, hc]
  have hCne := hC_pos.ne'
  have halg : (d.R_fixed ib u + (d.L_mid_total ib * radial y + d.C_rep ib * d.H ib y)) =
      d.L_mid_total ib - d.M_0 * (1 - radial y) := by
    rw [hH_val]; field_simp [hCne]; ring
  dsimp only [u, y] at halg hM0_def ⊢
  linarith

/-- Stage 4B: Global constancy of the total action near `0`! -/
theorem const_action
    (hH_eq : ∀ ib : Fin (m + 1) × Bool, ∀ y : U m,
      d.H ib y = (-(d.L_mid_total ib - d.M_0) / d.C_rep ib) * (radial y - 1) +
        (-1 / d.C_rep ib) * d.R_fixed ib ((d.fl ib.1 ib.2).flow (-1) y))
    (hC_pos : ∀ ib : Fin (m + 1) × Bool, 0 < d.C_rep ib) :
    ∃ C : ℝ, ∀ᶠ x in 𝓝 (0 : Circular.Param m),
      action (stepPerm (flowLapCount d.N d.N_mid))
        (fun v => pull (labelOf (flowLapCount d.N d.N_mid)) (form ∘ d.patch) v x)
        (fun v => d.Q v x) = C := by
  let N_lap := flowLapCount d.N d.N_mid
  let C_blk (ib : Fin (m + 1) × Bool) : ℝ :=
    ∑ v ∈ d.S_fixed ib, d.pi_base.lenOf v * inner ℝ (d.pi_base.velDir v) (d.patchFixed v 0)
  refine ⟨∑ ib : Fin (m + 1) × Bool, (C_blk ib + d.L_mid_total ib), ?_⟩
  have hpair_tend : Tendsto (fun x : Circular.Param m => (uTrue x, uFalse x)) (𝓝 0) (𝓝 0) := by
    have hc : Continuous (fun x : Circular.Param m => (uTrue x, uFalse x)) :=
      uTrue_continuous.prodMk (continuous_pi fun k => continuous_apply (k, false))
    have h0 : (uTrue (m := m) 0, uFalse (m := m) 0) = 0 := Prod.ext (by ext; rfl) (by ext; rfl)
    simpa only [h0] using hc.tendsto 0
  have hgrand := hpair_tend.eventually (swGrandDual_cancel (m := m) (β_of_pos m) (β_of_lt m))
  have hblks := eventually_all.mpr fun ib : Fin (m + 1) × Bool => d.block_total_sum ib (hH_eq ib) (hC_pos ib)
  have hjmp := eventually_all.mpr fun i : Fin (m + 1) => switch_jump_and_shift d.pi i
  filter_upwards [hgrand, hblks, hjmp] with x hx_gr hx_blk hx_jmp
  rw [action_shift (stepPerm N_lap) (fun v => pull (labelOf N_lap) (form ∘ d.patch) v x) d.pi.Q0 (fun v => d.Q v x)]
  -- Partition `action ... Q0` by `fixedBlockOf`
  have hbase_part : action (stepPerm N_lap) (fun v => pull (labelOf N_lap) (form ∘ d.patch) v x) d.pi.Q0 =
      ∑ ib : Fin (m + 1) × Bool, (C_blk ib + d.L_mid_total ib -
        d.pi.c_sw * swDeficitDual (β_of m) (β_of_pos m) (β_of_lt m) ib.1 ib.2 (uBlock (coordOf ib.1) ib.2 x)) := by
    unfold action
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun v : Vert m N_lap => fixedBlockOf v.1)
      (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
    exact Finset.sum_congr rfl fun ib _ => hx_blk ib
  -- Evaluate switch-jump sum via `switch_jump_and_shift`
  have hsw_sum : ∑ v : Vert m N_lap,
      (pull (labelOf N_lap) (form ∘ d.patch) ((stepPerm N_lap).symm v) x -
        pull (labelOf N_lap) (form ∘ d.patch) v x) (d.Q v x - d.pi.Q0 v) =
      ∑ i : Fin (m + 1), d.pi.c_sw * rho (coordOf i) (uTrue x) *
        V3.swH (β_of m) (angle (coordOf i) (uBlock (coordOf i) false x)) (β_of m + angle (coordOf i) (uTrue x)) := by
    let f_sw (p : Fin (m + 1) × Bool) : Vert m N_lap := ⟨(gridOf m).siteIdx (swSite p.1 p.2), ⟨0, slotCount_pos _ _⟩⟩
    have hf_inj : Injective f_sw := by
      intro ⟨i1, b1⟩ ⟨i2, b2⟩ h1
      have h2 := congrArg mainRole (congrArg Sigma.fst h1)
      rw [mainRole_swSite, mainRole_swSite] at h2; cases h2; rfl
    have hzero_other : ∀ v : Vert m N_lap, v ∉ Finset.univ.image f_sw →
        (pull (labelOf N_lap) (form ∘ d.patch) ((stepPerm N_lap).symm v) x -
          pull (labelOf N_lap) (form ∘ d.patch) v x) (d.Q v x - d.pi.Q0 v) = 0 := by
      intro v hv
      have hnsw : ∀ i b, mainRole v.1 ≠ .sw i b := by
        intro i b hr; apply hv
        refine Finset.mem_image.mpr ⟨(i, b), Finset.mem_univ _, ?_⟩
        have hp := (mainRole_eq_sw_iff v.1 i b).mp hr
        have hsc : slotCount N_lap v.1 = 1 := by unfold slotCount; rw [hr]
        exact vert_ext hp.symm (by have := v.2.isLt; dsimp only [f_sw]; omega)
      have hQe : d.Q v x = d.pi.Q0 v := by unfold Q; cases hr : mainRole v.1 with | sw i b => exact absurd hr (hnsw i b) | _ => rfl
      rw [hQe, sub_self, map_zero]
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image f_sw)) (fun v _ hv => hzero_other v hv),
        Finset.sum_image (fun _ _ _ _ h => hf_inj h), Fintype.sum_prod_type]
    apply Finset.sum_congr rfl; intro i _
    rw [Fintype.sum_bool, add_comm]
    have heval (b : Bool) :
        (pull (labelOf N_lap) (form ∘ d.patch) ((stepPerm N_lap).symm (f_sw (i, b))) x -
          pull (labelOf N_lap) (form ∘ d.patch) (f_sw (i, b)) x) (d.Q (f_sw (i, b)) x - d.pi.Q0 (f_sw (i, b))) =
        inner ℝ (V3.sphChart (d.pi.momDir ((stepPerm N_lap).symm (f_sw (i, b))))
            (frameOf d.pi.momDir d.bc.θ pg ((stepPerm N_lap).symm (f_sw (i, b))))
            (select (labelOf N_lap) ((stepPerm N_lap).symm (f_sw (i, b))) x) -
          V3.sphChart (d.pi.momDir (f_sw (i, b))) (frameOf d.pi.momDir d.bc.θ pg (f_sw (i, b)))
            (select (labelOf N_lap) (f_sw (i, b)) x))
          (d.pi.c_sw • V3.swShift (β_of m) (V3.left2 (pg.mainAng ((gridOf m).siteIdx (swSite i b))))
            (-V3.dir2 (pg.mainAng ((gridOf m).siteIdx (swSite i b)))) (if b then 1 else -1) (swAngleOf (β_of m) i b x)) := by
      have hst_sw := flowStage_switch d.fl d.N d.N_mid i b
      have hp_v : d.patch (f_sw (i, b)) = V3.sphChart (d.pi.momDir (f_sw (i, b))) (frameOf d.pi.momDir d.bc.θ pg (f_sw (i, b))) := by
        funext u; unfold patch; rw [hst_sw.1, id_eq]; dsimp only [f_sw]; rw [mainRole_swSite i b]
      have hp_prev : d.patch ((stepPerm N_lap).symm (f_sw (i, b))) =
          V3.sphChart (d.pi.momDir ((stepPerm N_lap).symm (f_sw (i, b))))
            (frameOf d.pi.momDir d.bc.θ pg ((stepPerm N_lap).symm (f_sw (i, b)))) := by
        have hprev_pl : mainRole ((stepPerm N_lap).symm (f_sw (i, b))).1 = .plain := by
          have h1 : ((stepPerm N_lap).symm (f_sw (i, b))).1 = (gridOf m).mainPrev (f_sw (i, b)).1 :=
            (d.stepPerm_symm_zero (f_sw (i, b)) rfl).1
          rw [h1]; exact prev_plain_of_sw i b
        funext u; unfold patch; rw [hst_sw.2, id_eq, hprev_pl]
      have hQd : d.Q (f_sw (i, b)) x - d.pi.Q0 (f_sw (i, b)) =
          d.pi.c_sw • V3.swShift (β_of m) (V3.left2 (pg.mainAng ((gridOf m).siteIdx (swSite i b))))
            (-V3.dir2 (pg.mainAng ((gridOf m).siteIdx (swSite i b)))) (if b then 1 else -1) (swAngleOf (β_of m) i b x) := by
        unfold Q; dsimp only [f_sw]; rw [mainRole_swSite i b, add_sub_cancel_left]
      simp only [pull, Function.comp_apply, form, sub_apply, innerSL_apply_apply]
      rw [hp_v, hp_prev, hQd, ← inner_sub_left]
    rw [heval false, heval true]
    exact (hx_jmp i).2.2.2.2
  rw [hbase_part, hsw_sum]
  have hsum_def : ∑ ib : Fin (m + 1) × Bool,
        d.pi.c_sw * swDeficitDual (β_of m) (β_of_pos m) (β_of_lt m) ib.1 ib.2 (uBlock (coordOf ib.1) ib.2 x) =
      ∑ i : Fin (m + 1), d.pi.c_sw * rho (coordOf i) (uTrue x) *
        V3.swH (β_of m) (angle (coordOf i) (uBlock (coordOf i) false x)) (β_of m + angle (coordOf i) (uTrue x)) := by
    rw [Fintype.sum_prod_type]
    have hlhs : ∑ i : Fin (m + 1), ∑ b : Bool,
        d.pi.c_sw * swDeficitDual (β_of m) (β_of_pos m) (β_of_lt m) i b (uBlock (coordOf i) b x) =
        d.pi.c_sw * ∑ i : Fin (m + 1),
          (swDeficitDual (β_of m) (β_of_pos m) (β_of_lt m) i false (Function.update (uTrue x) (coordOf i) (uFalse x (coordOf i))) +
           swDeficitDual (β_of m) (β_of_pos m) (β_of_lt m) i true (uTrue x)) := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _
      rw [Fintype.sum_bool, add_comm]; simp only [uBlock, Bool.false_eq_true, ↓reduceIte]; ring
    rw [hlhs, hx_gr, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro i _
    simp only [uBlock, Bool.false_eq_true, ↓reduceIte]; ring
  rw [Finset.sum_sub_distrib, hsum_def, sub_add_cancel]

set_option maxRecDepth 4096 in
/-- Stage 4C: Exact directional derivative vanishing of `localAction` on `S0f`, `Smf`, and `Smt`! -/
theorem localActions_deriv_zero
    (hH_eq : ∀ ib : Fin (m + 1) × Bool, ∀ y : U m,
      d.H ib y = (-(d.L_mid_total ib - d.M_0) / d.C_rep ib) * (radial y - 1) +
        (-1 / d.C_rep ib) * d.R_fixed ib ((d.fl ib.1 ib.2).flow (-1) y))
    (hC_pos : ∀ ib : Fin (m + 1) × Bool, 0 < d.C_rep ib) :
    let N_lap := flowLapCount d.N d.N_mid
    let vA0 : Vert m N_lap := ⟨(gridOf m).siteIdx (swSite ⟨0, Nat.succ_pos m⟩ false), ⟨0, slotCount_pos _ _⟩⟩
    let vB0 : Vert m N_lap := ⟨(gridOf m).siteIdx (swSite ⟨0, Nat.succ_pos m⟩ true), ⟨0, slotCount_pos _ _⟩⟩
    let vAm : Vert m N_lap := ⟨(gridOf m).siteIdx (swSite ⟨m, Nat.lt_succ_self m⟩ false), ⟨0, slotCount_pos _ _⟩⟩
    let vBm : Vert m N_lap := ⟨(gridOf m).siteIdx (swSite ⟨m, Nat.lt_succ_self m⟩ true), ⟨0, slotCount_pos _ _⟩⟩
    (∀ᶠ x in 𝓝 (0 : Circular.Param m),
      fderiv ℝ (localAction (stepPerm N_lap) (ivSet0 N_lap (⟨0, Nat.succ_pos m⟩, false)) vA0 vB0
        (pull (labelOf N_lap) (form ∘ d.patch)) (fun v => d.Q v 0) d.Q) x
        (Pi.single (M := fun _ : Circular.J m => ℝ) (⟨0, NeZero.pos m⟩, false) (1 : ℝ)) = 0) ∧
    (∀ᶠ x in 𝓝 (0 : Circular.Param m),
      fderiv ℝ (localAction (stepPerm N_lap) (ivSet0 N_lap (⟨m, Nat.lt_succ_self m⟩, false)) vAm vBm
        (pull (labelOf N_lap) (form ∘ d.patch)) (fun v => d.Q v 0) d.Q) x
        (Pi.single (M := fun _ : Circular.J m => ℝ) (⟨0, NeZero.pos m⟩, false) (1 : ℝ)) = 0) ∧
    (∀ᶠ x in 𝓝 (0 : Circular.Param m),
      fderiv ℝ (localAction (stepPerm N_lap) (ivSet0 N_lap (⟨m, Nat.lt_succ_self m⟩, true)) vBm vA0
        (pull (labelOf N_lap) (form ∘ d.patch)) (fun v => d.Q v 0) d.Q) x
        (Pi.single (M := fun _ : Circular.J m => ℝ) (⟨0, NeZero.pos m⟩, true) (1 : ℝ)) = 0) := by
  let N_lap := flowLapCount d.N d.N_mid
  let σ := stepPerm N_lap
  let p := pull (labelOf N_lap) (form ∘ d.patch)
  have hQ0_eq : (fun v => d.Q v 0) = d.pi.Q0 := funext d.Q_zero
  have hsets := ivSet0_step_image N_lap
  let z0 : Fin m := ⟨0, NeZero.pos m⟩
  have hc0 : coordOf (⟨0, Nat.succ_pos m⟩ : Fin (m + 1)) = z0 := by
    unfold coordOf; rw [dite_eq_left (NeZero.pos m)]
  have hcm : coordOf (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)) = z0 := by
    unfold coordOf; rw [dite_eq_right (lt_irrefl m)]
  -- Helper: evaluate boundary jump `(p (σ⁻¹ v_sw) x - p v_sw x) (Q v_sw x - Q0 v_sw)`
  have hsw_jump_eval (i : Fin (m + 1)) (b : Bool) (x : Circular.Param m) :
      let v_sw : Vert m N_lap := ⟨(gridOf m).siteIdx (swSite i b), ⟨0, slotCount_pos _ _⟩⟩
      (p (σ.symm v_sw) x - p v_sw x) (d.Q v_sw x - d.pi.Q0 v_sw) =
        inner ℝ (V3.sphChart (d.pi.momDir (σ.symm v_sw)) (frameOf d.pi.momDir d.bc.θ pg (σ.symm v_sw))
            (select (labelOf N_lap) (σ.symm v_sw) x) -
          V3.sphChart (d.pi.momDir v_sw) (frameOf d.pi.momDir d.bc.θ pg v_sw) (select (labelOf N_lap) v_sw x))
          (d.pi.c_sw • V3.swShift (β_of m) (V3.left2 (pg.mainAng ((gridOf m).siteIdx (swSite i b))))
            (-V3.dir2 (pg.mainAng ((gridOf m).siteIdx (swSite i b)))) (if b then 1 else -1) (swAngleOf (β_of m) i b x)) := by
    intro v_sw
    have hst_sw := flowStage_switch d.fl d.N d.N_mid i b
    have hp_v : d.patch v_sw = V3.sphChart (d.pi.momDir v_sw) (frameOf d.pi.momDir d.bc.θ pg v_sw) := by
      funext u; unfold patch; rw [hst_sw.1, id_eq]; dsimp only [v_sw]; rw [mainRole_swSite i b]
    have hp_prev : d.patch (σ.symm v_sw) = V3.sphChart (d.pi.momDir (σ.symm v_sw)) (frameOf d.pi.momDir d.bc.θ pg (σ.symm v_sw)) := by
      have hprev_pl : mainRole (σ.symm v_sw).1 = .plain := by
        have h1 : (σ.symm v_sw).1 = (gridOf m).mainPrev v_sw.1 :=
          (d.stepPerm_symm_zero v_sw rfl).1
        rw [h1]; exact prev_plain_of_sw i b
      funext u; unfold patch; rw [hst_sw.2, id_eq, hprev_pl]
    have hQd : d.Q v_sw x - d.pi.Q0 v_sw =
        d.pi.c_sw • V3.swShift (β_of m) (V3.left2 (pg.mainAng ((gridOf m).siteIdx (swSite i b))))
          (-V3.dir2 (pg.mainAng ((gridOf m).siteIdx (swSite i b)))) (if b then 1 else -1) (swAngleOf (β_of m) i b x) := by
      unfold Q; dsimp only [v_sw]; rw [mainRole_swSite i b, add_sub_cancel_left]
    simp only [p, pull, Function.comp_apply, form, sub_apply, innerSL_apply_apply]
    rw [hp_v, hp_prev, hQd, ← inner_sub_left]
  -- Shared `g_false` (independent of `(0, false)`) and `g_true` (independent of `(0, true)`)
  let g_false (C : ℝ) (x : Circular.Param m) : ℝ :=
    C - d.pi.c_sw * swCentralDual (β_of m) m * (1 - rho z0 (uTrue x)) +
      d.pi.c_sw * rho z0 (uTrue x) * V3.swD (β_of m) true (angle z0 (uTrue x))
  let g_true (C : ℝ) (x : Circular.Param m) : ℝ :=
    C - d.pi.c_sw * swCentralDual (β_of m) m * (1 - rho z0 (uTrue x)) +
      d.pi.c_sw * rho z0 (uTrue x) * V3.swD (β_of m) false (angle z0 (uBlock z0 false x))
  have hg_false_const (C : ℝ) (x : Circular.Param m) (t : ℝ) :
      g_false C (x + t • Pi.single (z0, false) 1) = g_false C x := by
    have hu : uTrue (x + t • Pi.single (M := fun _ : Circular.J m => ℝ) (z0, false) 1) = uTrue x := by
      ext k; simp [uTrue]
    dsimp only [g_false]; rw [hu]
  have hg_true_const (C : ℝ) (x : Circular.Param m) (t : ℝ) :
      g_true C (x + t • Pi.single (z0, true) 1) = g_true C x := by
    have hrho : rho z0 (uTrue (x + t • Pi.single (M := fun _ : Circular.J m => ℝ) (z0, true) 1)) = rho z0 (uTrue x) :=
      rho_same z0 fun k hk => by simp [uTrue, hk]
    have hub : uBlock z0 false (x + t • Pi.single (M := fun _ : Circular.J m => ℝ) (z0, true) 1) = uBlock z0 false x := by
      ext k; simp only [uBlock, Bool.false_eq_true, ↓reduceIte, Function.update]
      by_cases hk : k = z0
      · subst hk; simp [uFalse]
      · simp [hk, uTrue]
    dsimp only [g_true]; rw [hrho, hub]
  have hQ_int_of_nosw (S : Finset (Vert m N_lap)) (a : Vert m N_lap)
      (hnosw : ∀ v ∈ S.erase a, ∀ i b, mainRole v.1 ≠ .sw i b) (x : Circular.Param m) :
      ∀ v ∈ S.erase a, d.Q v x = d.pi.Q0 v := by
    intro v hv; unfold Q
    cases hr : mainRole v.1 with
    | sw i b => exact absurd hr (hnosw v hv i b)
    | _ => rfl
  refine ⟨?_, ?_, ?_⟩
  · -- Interval 1: `S0f`
    let ib : Fin (m + 1) × Bool := (⟨0, Nat.succ_pos m⟩, false)
    let C_val : ℝ := (∑ v ∈ d.S_fixed ib, d.pi_base.lenOf v * inner ℝ (d.pi_base.velDir v) (d.patchFixed v 0)) + d.L_mid_total ib
    have heq_ev : ∀ᶠ x in 𝓝 (0 : Circular.Param m),
        localAction σ (ivSet0 N_lap ib) ⟨(gridOf m).siteIdx (swSite ⟨0, Nat.succ_pos m⟩ false), ⟨0, slotCount_pos _ _⟩⟩
          ⟨(gridOf m).siteIdx (swSite ⟨0, Nat.succ_pos m⟩ true), ⟨0, slotCount_pos _ _⟩⟩ p (fun v => d.Q v 0) d.Q x =
        g_false C_val x := by
      have hblk := d.block_total_sum ib (hH_eq ib) (hC_pos ib)
      have hdef := (uBlock_tendsto z0 false).eventually (swDeficitDual_eq (β_of_pos m) (β_of_lt m) ⟨0, Nat.succ_pos m⟩ false)
      have hjmp := switch_jump_and_shift d.pi ⟨0, Nat.succ_pos m⟩
      filter_upwards [hblk, hdef, hjmp] with x hx_blk hx_def hx_jmp
      rw [hQ0_eq, localAction_shift σ _ _ _ hsets.1.1 hsets.1.2.1 hsets.1.2.2.1 p d.pi.Q0 d.Q x
          (hQ_int_of_nosw _ _ hsets.1.2.2.2 x)]
      have hS_eq : ivSet0 N_lap ib = Finset.univ.filter (fun v : Vert m N_lap => fixedBlockOf v.1 = ib) := by
        ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact (fixedBlockOf_eq_S0f v).symm
      rw [hS_eq, hx_blk, add_assoc, hsw_jump_eval ⟨0, Nat.succ_pos m⟩ false x, hsw_jump_eval ⟨0, Nat.succ_pos m⟩ true x]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [hx_jmp.2.2.2.2, hc0, hx_def, V3.swH_sep]
      have hrho_eq : rho z0 (uBlock z0 false x) = rho z0 (uTrue x) :=
        rho_same z0 fun k hk => by simp [uBlock, Function.update, hk]
      simp only [Bool.false_eq_true, ↓reduceIte, hc0, hrho_eq]
      dsimp only [g_false, C_val]; ring
    exact (eventually_eventually_nhds.mpr heq_ev).mono fun x hx =>
      fderiv_eq_zero_of_const_along hx (hg_false_const C_val x)
  · -- Interval 2: `Smf`
    let ib : Fin (m + 1) × Bool := (⟨m, Nat.lt_succ_self m⟩, false)
    let C_val : ℝ := (∑ v ∈ d.S_fixed ib, d.pi_base.lenOf v * inner ℝ (d.pi_base.velDir v) (d.patchFixed v 0)) + d.L_mid_total ib
    have heq_ev : ∀ᶠ x in 𝓝 (0 : Circular.Param m),
        localAction σ (ivSet0 N_lap ib) ⟨(gridOf m).siteIdx (swSite ⟨m, Nat.lt_succ_self m⟩ false), ⟨0, slotCount_pos _ _⟩⟩
          ⟨(gridOf m).siteIdx (swSite ⟨m, Nat.lt_succ_self m⟩ true), ⟨0, slotCount_pos _ _⟩⟩ p (fun v => d.Q v 0) d.Q x =
        g_false C_val x := by
      have hblk := d.block_total_sum ib (hH_eq ib) (hC_pos ib)
      have hdef := (uBlock_tendsto z0 false).eventually (swDeficitDual_eq (β_of_pos m) (β_of_lt m) ⟨m, Nat.lt_succ_self m⟩ false)
      have hjmp := switch_jump_and_shift d.pi ⟨m, Nat.lt_succ_self m⟩
      filter_upwards [hblk, hdef, hjmp] with x hx_blk hx_def hx_jmp
      rw [hQ0_eq, localAction_shift σ _ _ _ hsets.2.1.1 hsets.2.1.2.1 hsets.2.1.2.2.1 p d.pi.Q0 d.Q x
          (hQ_int_of_nosw _ _ hsets.2.1.2.2.2 x)]
      have hS_eq : ivSet0 N_lap ib = Finset.univ.filter (fun v : Vert m N_lap => fixedBlockOf v.1 = ib) := by
        ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact (fixedBlockOf_eq_Smf v).symm
      rw [hS_eq, hx_blk, add_assoc, hsw_jump_eval ⟨m, Nat.lt_succ_self m⟩ false x, hsw_jump_eval ⟨m, Nat.lt_succ_self m⟩ true x]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [hx_jmp.2.2.2.2, hcm, hx_def, V3.swH_sep]
      have hrho_eq : rho z0 (uBlock z0 false x) = rho z0 (uTrue x) :=
        rho_same z0 fun k hk => by simp [uBlock, Function.update, hk]
      simp only [Bool.false_eq_true, ↓reduceIte, hcm, hrho_eq]
      dsimp only [g_false, C_val]; ring
    exact (eventually_eventually_nhds.mpr heq_ev).mono fun x hx =>
      fderiv_eq_zero_of_const_along hx (hg_false_const C_val x)
  · -- Interval 3: `Smt`
    let ib : Fin (m + 1) × Bool := (⟨m, Nat.lt_succ_self m⟩, true)
    let C_val : ℝ := (∑ v ∈ d.S_fixed ib, d.pi_base.lenOf v * inner ℝ (d.pi_base.velDir v) (d.patchFixed v 0)) + d.L_mid_total ib
    have heq_ev : ∀ᶠ x in 𝓝 (0 : Circular.Param m),
        localAction σ (ivSet0 N_lap ib) ⟨(gridOf m).siteIdx (swSite ⟨m, Nat.lt_succ_self m⟩ true), ⟨0, slotCount_pos _ _⟩⟩
          ⟨(gridOf m).siteIdx (swSite ⟨0, Nat.succ_pos m⟩ false), ⟨0, slotCount_pos _ _⟩⟩ p (fun v => d.Q v 0) d.Q x =
        g_true C_val x := by
      have hblk := d.block_total_sum ib (hH_eq ib) (hC_pos ib)
      have hdef := uTrue_tendsto.eventually (swDeficitDual_m_true (m := m) (β_of_pos m) (β_of_lt m))
      have hjmp0 := switch_jump_and_shift d.pi ⟨0, Nat.succ_pos m⟩
      have hjmpm := switch_jump_and_shift d.pi ⟨m, Nat.lt_succ_self m⟩
      filter_upwards [hblk, hdef, hjmp0, hjmpm] with x hx_blk hx_def hx_j0 hx_jm
      rw [hQ0_eq, localAction_shift σ _ _ _ hsets.2.2.1 hsets.2.2.2.1 hsets.2.2.2.2.1 p d.pi.Q0 d.Q x
          (hQ_int_of_nosw _ _ hsets.2.2.2.2.2 x)]
      have hS_eq : ivSet0 N_lap ib = Finset.univ.filter (fun v : Vert m N_lap => fixedBlockOf v.1 = ib) := by
        ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact (fixedBlockOf_eq_Smt v).symm
      have hA0 := hx_j0.2.2.1; dsimp only at hA0
      have hB0 := hx_j0.2.2.2.1; dsimp only at hB0
      have hsum0 := hx_j0.2.2.2.2; dsimp only at hsum0
      have hBm := hx_jm.2.2.2.1; dsimp only at hBm
      rw [hA0, hB0, hc0] at hsum0
      rw [hS_eq, hx_blk, add_assoc, hsw_jump_eval ⟨m, Nat.lt_succ_self m⟩ true x, hsw_jump_eval ⟨0, Nat.succ_pos m⟩ false x]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [hBm, hA0, hc0, hcm]
      have hcomm : d.pi.c_sw * rho z0 (uTrue x) *
            (2 * sin (β_of m + angle z0 (uBlock z0 false x) + angle z0 (uTrue x)) *
              V3.swF (β_of m) (β_of m + angle z0 (uTrue x) - angle z0 (uBlock z0 false x))) +
          d.pi.c_sw * rho z0 (uTrue x) *
            (2 * sin (β_of m + angle z0 (uTrue x) - angle z0 (uBlock z0 false x)) *
              V3.swF (β_of m) (β_of m + angle z0 (uTrue x) + angle z0 (uBlock z0 false x))) =
          d.pi.c_sw * rho z0 (uTrue x) * V3.swH (β_of m) (angle z0 (uBlock z0 false x)) (β_of m + angle z0 (uTrue x)) := by
        dsimp only [pi, mkPoly, β_of] at hsum0 ⊢; linarith
      rw [show (d.pi.c_sw : ℝ) = d.M_0 / swCentralDual (β_of m) m from rfl] at hcomm
      rw [hcomm, V3.swH_sep]
      have hub : uBlock z0 true x = uTrue x := by simp [uBlock]
      rw [hub, hx_def]
      dsimp only [g_true, C_val]; ring
    exact (eventually_eventually_nhds.mpr heq_ev).mono fun x hx =>
      fderiv_eq_zero_of_const_along hx (hg_true_const C_val x)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
/-- Stage 5: Assemble the full `SubdivInput m d.F` at the cleared gap `s_clear1 = 17 * (m + 1)`! -/
theorem to_subdivInput
    (hH_eq : ∀ ib : Fin (m + 1) × Bool, ∀ y : U m,
      d.H ib y = (-(d.L_mid_total ib - d.M_0) / d.C_rep ib) * (radial y - 1) +
        (-1 / d.C_rep ib) * d.R_fixed ib ((d.fl ib.1 ib.2).flow (-1) y))
    (hC_pos : ∀ ib : Fin (m + 1) × Bool, 0 < d.C_rep ib) :
    ∃ S : SubdivInput m d.F, Fintype.card S.I = Fintype.card (Vert m (flowLapCount d.N d.N_mid)) := by
  let N_lap := flowLapCount d.N d.N_mid
  let σ := stepPerm N_lap
  obtain ⟨G, B, hW_sm, hW_conv, hW_0, hW_sep, hQ_inj, hW_z, hW_le, hW_lt, hdim, hFlat, hSw_G⟩ := d.pi.build_walls
  have hW_along := d.on_walls hFlat hSw_G
  have hconst_glob := d.const_action hH_eq hC_pos
  have hloc := d.localActions_deriv_zero hH_eq hC_pos
  have hpatch_sm (v : Vert m N_lap) : ∀ᶠ u in 𝓝 (0 : U m), ContDiffAt ℝ ∞ (d.patch v) u := by
    obtain ⟨_, _, himm, _⟩ := d.realized v
    have heq : d.patch v = fun u => ∑ k : Fin (m + 1),
        (form (d.patch v) u (EuclideanSpace.basisFun (Fin (m + 1)) ℝ k)) • EuclideanSpace.basisFun (Fin (m + 1)) ℝ k := by
      funext u
      have hrep := (EuclideanSpace.basisFun (Fin (m + 1)) ℝ).sum_repr' (d.patch v u)
      symm; convert hrep using 2 with k
      unfold form; rw [innerSL_apply_apply, real_inner_comm]
    rw [heq]
    refine himm.smooth.mono fun u hu => ContDiffAt.sum fun k _ => ?_
    exact ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.basisFun (Fin (m + 1)) ℝ k)).contDiff.contDiffAt.comp u hu).smul contDiffAt_const
  have hdep := interval_dep_dual hW_sm hpatch_sm hW_along hconst_glob hloc.1 hloc.2.1 hloc.2.2
  -- Extract `B v = ker (innerSL ℝ (wallNormal (wallOf v)))` for all non-switch vertices via `B_eq_ker_of_dim_sum`
  let swSet : Finset (Vert m N_lap) := Finset.univ.filter fun v => ∃ i b, mainRole v.1 = .sw i b
  have hsw_card : swSet.card = Fintype.card (Fin (m + 1) × Bool) := by
    let f_sw (p : Fin (m + 1) × Bool) : Vert m N_lap := ⟨(gridOf m).siteIdx (swSite p.1 p.2), ⟨0, slotCount_pos _ _⟩⟩
    have hf_inj : Injective f_sw := fun ⟨ai, ab⟩ ⟨bi, bb⟩ h => by
      have h2 := congrArg mainRole (congrArg Sigma.fst h)
      dsimp only [f_sw] at h2; rw [mainRole_swSite, mainRole_swSite] at h2; cases h2; rfl
    have heq : swSet = Finset.univ.image f_sw := by
      ext v; simp only [swSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · rintro ⟨i, b, hr⟩
        refine ⟨(i, b), ?_⟩
        have hp := (mainRole_eq_sw_iff v.1 i b).mp hr
        have hsc : slotCount N_lap v.1 = 1 := by unfold slotCount; rw [hr]
        exact vert_ext hp.symm (by have := v.2.isLt; dsimp only [f_sw]; omega)
      · rintro ⟨⟨i, b⟩, rfl⟩; exact ⟨i, b, mainRole_swSite i b⟩
    rw [heq, Finset.card_image_of_injective _ hf_inj, Finset.card_univ]
  have hB_ker : ∀ v : Vert m N_lap, (∀ i b, mainRole v.1 ≠ .sw i b) →
      B v = LinearMap.ker (innerSL ℝ (d.pi.wallNormal (wallOf N_lap v))).toLinearMap := by
    have hsum : (∑ v : Vert m N_lap, Module.finrank ℝ (B v)) + swSet.card = Fintype.card (Vert m N_lap) * m := by
      rw [hsw_card]; exact hdim
    have hle_non : ∀ v, v ∉ swSet → d.pi.wallNormal (wallOf N_lap v) ≠ 0 ∧
        B v ≤ LinearMap.ker (innerSL ℝ (d.pi.wallNormal (wallOf N_lap v))).toLinearMap := by
      intro v hv
      have hnsw : ∀ i b, mainRole v.1 ≠ .sw i b := fun i b hr => hv (Finset.mem_filter.mpr ⟨Finset.mem_univ _, i, b, hr⟩)
      have hfl := (hFlat v hnsw).2
      have hne : d.pi.wallNormal (wallOf N_lap v) ≠ 0 := by
        intro h0
        have hlt := hW_lt v (σ v) (wallOf_step_ne N_lap v)
        have hfd0 := (hfl 0).2
        rw [ZeroMemClass.coe_zero, add_zero, h0, map_zero] at hfd0
        rw [hfd0, zero_apply] at hlt
        exact lt_irrefl _ hlt
      refine ⟨hne, fun z hz => ?_⟩
      change innerSL ℝ (d.pi.wallNormal (wallOf N_lap v)) z = 0
      have hfd0 := (hfl 0).2
      rw [ZeroMemClass.coe_zero, add_zero] at hfd0
      rw [← hfd0]
      exact mem_ker_fderiv_of_const_zero (hW_sm (wallOf N_lap v)) fun t => (hfl ⟨t • z, Submodule.smul_mem _ t hz⟩).1
    have hle_sw : ∀ v, v ∈ swSet → Module.finrank ℝ (B v) ≤ m - 1 := by
      intro v hv
      obtain ⟨i, b, hr⟩ := (Finset.mem_filter.mp hv).2
      have hv_eq : v = ⟨(gridOf m).siteIdx (swSite i b), ⟨0, slotCount_pos _ _⟩⟩ := by
        have hp := (mainRole_eq_sw_iff v.1 i b).mp hr
        have hsc : slotCount N_lap v.1 = 1 := by unfold slotCount; rw [hr]
        exact vert_ext hp (by have := v.2.isLt; dsimp only; omega)
      subst hv_eq
      let φ := pg.mainAng ((gridOf m).siteIdx (swSite i b))
      let e : E m := V3.left2 φ
      let w : E m := -V3.dir2 φ
      have hsub : B ⟨(gridOf m).siteIdx (swSite i b), ⟨0, slotCount_pos _ _⟩⟩ ≤
          LinearMap.ker (innerSL ℝ e).toLinearMap ⊓ LinearMap.ker (innerSL ℝ w).toLinearMap := by
        intro z hz
        have hev := hSw_G i b
        -- At `U = β_of m`, `swNormal = -w`, and for `U` near `β_of m`, `swNormal` spans `e` and `w`
        obtain ⟨δU, hδU_pos, hballU⟩ := Metric.eventually_nhds_iff.mp hev
        have horth (U : ℝ) (hU : |U - β_of m| < δU) (hcos : cos (U - β_of m) ≠ 0) :
            inner ℝ (V3.swNormal (β_of m) e w (if b then 1 else -1) U) z = 0 := by
          have h1 := hballU (show dist U (β_of m) < δU by rwa [Real.dist_eq])
          have hfd_z := mem_ker_fderiv_of_const_zero (hW_sm _) fun t => (h1 ⟨t • z, Submodule.smul_mem _ t hz⟩).1
          have hfd0 := (h1 0).2; rw [ZeroMemClass.coe_zero, add_zero] at hfd0
          rw [hfd0, smul_apply, innerSL_apply_apply, smul_eq_mul] at hfd_z
          exact (mul_eq_zero.mp hfd_z).resolve_left (inv_ne_zero hcos)
        have hw0 : inner ℝ w z = 0 := by
          have h0 := horth (β_of m) (by simpa using hδU_pos) (by simp)
          unfold V3.swNormal at h0; simp only [sub_self, cos_zero, sin_zero, one_smul, neg_smul, mul_zero, zero_smul, zero_add] at h0
          rw [inner_neg_left] at h0; linarith
        have he0 : inner ℝ e z = 0 := by
          let εU := min (δU / 2) (π / 4)
          have hεU_pos : 0 < εU := lt_min (half_pos hδU_pos) (by positivity)
          have hcos : cos ((β_of m + εU) - β_of m) ≠ 0 := by
            rw [add_sub_cancel_left]; exact (cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith [min_le_right (δU / 2) (π / 4), pi_pos]⟩).ne'
          have h1 := horth (β_of m + εU) (by rw [add_sub_cancel_left, abs_of_pos hεU_pos]; linarith [min_le_left (δU / 2) (π / 4)]) hcos
          unfold V3.swNormal at h1
          rw [add_sub_cancel_left, inner_add_left, inner_smul_left, inner_smul_left, hw0] at h1
          simp only [conj_trivial, mul_zero, add_zero, mul_eq_zero] at h1
          have hsin : sin εU ≠ 0 := (sin_pos_of_pos_of_lt_pi hεU_pos (by linarith [min_le_right (δU / 2) (π / 4), pi_pos])).ne'
          have hsgn : (if b then (1 : ℝ) else -1) ≠ 0 := by cases b <;> norm_num
          rcases h1 with (h2 | h2) | h3
          · exact absurd h2 hsgn
          · exact absurd h2 hsin
          · exact h3
        exact ⟨he0, hw0⟩
      -- `finrank (ker e ⊓ ker w) = m - 1`
      let K_sub : Submodule ℝ (E m) := LinearMap.ker (innerSL ℝ e).toLinearMap ⊓ LinearMap.ker (innerSL ℝ w).toLinearMap
      have hrank : Module.finrank ℝ K_sub = m - 1 := by
        let L : E m →ₗ[ℝ] (ℝ × ℝ) := (innerSL ℝ e).toLinearMap.prod (innerSL ℝ w).toLinearMap
        have hker : LinearMap.ker L = K_sub := LinearMap.ker_prod _ _
        have hsurj : Surjective L := fun ⟨a, b'⟩ => by
          refine ⟨a • e + b' • w, Prod.ext ?_ ?_⟩
          · change inner ℝ e (a • e + b' • w) = a
            dsimp only [e, w]
            rw [inner_add_right, inner_smul_right, inner_smul_right, V3.left2_norm_sq, inner_neg_right,
                real_inner_comm (V3.dir2 (m := m) φ) (V3.left2 (m := m) φ), V3.dir2_left2, sub_self, sin_zero, neg_zero, mul_zero, mul_one, add_zero]
          · change inner ℝ w (a • e + b' • w) = b'
            rw [inner_add_right, inner_smul_right, inner_smul_right, inner_neg_left, inner_neg_left, inner_neg_right,
                neg_neg, V3.dir2_norm_sq, V3.dir2_left2, sub_self, sin_zero, neg_zero, mul_zero, mul_one, zero_add]
        have hnull := LinearMap.finrank_range_add_finrank_ker L
        rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_prod, Module.finrank_self,
            finrank_euclideanSpace_fin, hker] at hnull
        omega
      exact (Submodule.finrank_mono hsub).trans_eq hrank
    intro v hnsw
    exact B_eq_ker_of_dim_sum hsum hle_non hle_sw v (fun hv => by
      obtain ⟨i, b, hr⟩ := (Finset.mem_filter.mp hv).2; exact hnsw i b hr)
  -- Construct `i₀, i₁, i₂` at `p0_clear1, p1_clear1, p2_clear1`
  have hplain := mainRole_clear1 (m := m)
  have hsc0 : slotCount N_lap (p0_clear1 m) = 1 := by unfold slotCount; rw [hplain.1]
  have hsc1 : slotCount N_lap (p1_clear1 m) = 1 := by unfold slotCount; rw [hplain.2.1]
  have hsc2 : slotCount N_lap (p2_clear1 m) = 1 := by unfold slotCount; rw [hplain.2.2.1]
  have hsc3 : slotCount N_lap (p3_clear1 m) = 1 := by unfold slotCount; rw [hplain.2.2.2]
  let i₀ : Vert m N_lap := ⟨p0_clear1 m, ⟨0, by rw [hsc0]; exact one_pos⟩⟩
  let i₁ : Vert m N_lap := ⟨p1_clear1 m, ⟨0, by rw [hsc1]; exact one_pos⟩⟩
  let i₂ : Vert m N_lap := ⟨p2_clear1 m, ⟨0, by rw [hsc2]; exact one_pos⟩⟩
  let i₃ : Vert m N_lap := ⟨p3_clear1 m, ⟨0, by rw [hsc3]; exact one_pos⟩⟩
  have hlt0 : (p0_clear1 m).val + 1 < (gridOf m).P := by obtain ⟨hp1, hp2, hp0, _⟩ := clear1_vals (m := m); have := (p2_clear1 m).isLt; omega
  have hlt1 : (p1_clear1 m).val + 1 < (gridOf m).P := by obtain ⟨hp1, hp2, _, _⟩ := clear1_vals (m := m); have := (p2_clear1 m).isLt; omega
  have hlt2 : (p2_clear1 m).val + 1 < (gridOf m).P := by obtain ⟨_, hp2, _, hp3⟩ := clear1_vals (m := m); have := (p3_clear1 m).isLt; omega
  have hmn0 : (gridOf m).mainNext (p0_clear1 m) = p1_clear1 m := by
    apply Fin.ext; obtain ⟨hp1, _, hp0, _⟩ := clear1_vals (m := m); have hL := (gridOf m).L_ge
    rw [(gridOf m).mainNext_val_lt hlt0, hp0, hp1]; omega
  have hmn1 : (gridOf m).mainNext (p1_clear1 m) = p2_clear1 m := by
    apply Fin.ext; obtain ⟨hp1, hp2, _, _⟩ := clear1_vals (m := m); rw [(gridOf m).mainNext_val_lt hlt1, hp1, hp2]
  have hmn2 : (gridOf m).mainNext (p2_clear1 m) = p3_clear1 m := rfl
  have hσ0 : σ i₀ = i₁ := by
    change stepFun N_lap i₀ = i₁; unfold stepFun; dsimp only [i₀, i₁]
    rw [dite_eq_right (by rw [hsc0]; omega)]; exact vert_ext hmn0 rfl
  have hσ1 : σ i₁ = i₂ := by
    change stepFun N_lap i₁ = i₂; unfold stepFun; dsimp only [i₁, i₂]
    rw [dite_eq_right (by rw [hsc1]; omega)]; exact vert_ext hmn1 rfl
  have hσ2 : σ i₂ = i₃ := by
    change stepFun N_lap i₂ = i₃; unfold stepFun; dsimp only [i₂, i₃]
    rw [dite_eq_right (by rw [hsc2]; omega)]; exact vert_ext hmn2 rfl
  obtain ⟨hp1_v, hp2_v, hp0_v, hp3_v⟩ := clear1_vals (m := m)
  have hL_ge := (gridOf m).L_ge
  have h01_ne : i₀ ≠ i₁ := fun h => by have := congrArg (fun v : Vert m N_lap => v.1.val) h; dsimp only [i₀, i₁] at this; omega
  have h02_ne : i₀ ≠ i₂ := fun h => by have := congrArg (fun v : Vert m N_lap => v.1.val) h; dsimp only [i₀, i₂] at this; omega
  have h12_ne : i₁ ≠ i₂ := fun h => by have := congrArg (fun v : Vert m N_lap => v.1.val) h; dsimp only [i₁, i₂] at this; omega
  have h23_ne0 : σ i₂ ≠ i₀ := by rw [hσ2]; intro h; have := congrArg (fun v : Vert m N_lap => v.1.val) h; dsimp only [i₃, i₀] at this; omega
  have h23_ne1 : σ i₂ ≠ i₁ := by rw [hσ2]; intro h; have := congrArg (fun v : Vert m N_lap => v.1.val) h; dsimp only [i₃, i₁] at this; omega
  have h23_ne2 : σ i₂ ≠ i₂ := by rw [hσ2]; intro h; have := congrArg (fun v : Vert m N_lap => v.1.val) h; dsimp only [i₃, i₂] at this; omega
  have hwall_priv (v : Vert m N_lap) (hpl : mainRole v.1 = .plain) : ∀ j, wallOf N_lap j = wallOf N_lap v ↔ j = v := by
    intro j; constructor
    · intro heq; unfold wallOf at heq; rw [hpl] at heq
      cases hr : mainRole j.1 <;> rw [hr] at heq <;> dsimp only at heq
      · split_ifs at heq; cases heq; rfl
      · cases heq; rfl
      · cases heq; rfl
      · cases heq; rfl
      · cases heq; rfl
    · rintro rfl; rfl
  -- Labels & intervals are constant (`(k, true)` / `(m, true)`) across `i₀, i₁, i₂` since `p.val ≥ (17*m + 9)*M`
  have hge_tail (p : Fin (gridOf m).P) (hp : (17 * m + 9) * (gridOf m).M ≤ p.val) :
      (∀ k : Fin m, labelOf N_lap (⟨p, ⟨0, slotCount_pos _ _⟩⟩, k) = (k, true)) ∧
      (∀ k : Fin m, ivOf N_lap (⟨p, ⟨0, slotCount_pos _ _⟩⟩, k) =
        if k.val = 0 then (⟨m, Nat.lt_succ_self m⟩, true) else (⟨k.val, by omega⟩, true)) := by
    have hMp : 0 < (gridOf m).M := (gridOf m).M_pos
    have hm_pos : 0 < m := NeZero.pos m
    have hout (k : Fin m) : inSwitchInterval k p = false := by
      unfold inSwitchInterval; simp only [decide_eq_false_iff_not, not_or]
      constructor
      · intro ⟨_, hlt⟩
        have : (17 * k.val + 9) * (gridOf m).M ≤ (17 * m + 9) * (gridOf m).M := Nat.mul_le_mul_right _ (by omega)
        omega
      · intro ⟨_, _, hlt⟩; omega
    constructor
    · intro k; unfold labelOf; rw [hout k]; simp
    · intro k; unfold ivOf
      by_cases hk0 : k.val = 0
      · rw [dite_eq_left hk0, ite_eq_left hk0]; simp only [Nat.mul_zero, zero_add, one_mul]
        have hlt1 : 9 * (gridOf m).M < (17 * m + 1) * (gridOf m).M := Nat.mul_lt_mul_of_pos_right (by omega) hMp
        have hlt2 : (17 * m + 1) * (gridOf m).M < (17 * m + 9) * (gridOf m).M := Nat.mul_lt_mul_of_pos_right (by omega) hMp
        rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
      · rw [dite_eq_right hk0, ite_eq_right hk0, hout k]; simp
  have hp_ge_tail (p : Fin (gridOf m).P) (hv : 17 * (m + 1) * (gridOf m).M ≤ p.val) :
      (17 * m + 9) * (gridOf m).M ≤ p.val := by
    have : (17 * m + 9) * (gridOf m).M ≤ 17 * (m + 1) * (gridOf m).M := Nat.mul_le_mul_right _ (by omega); omega
  have ht0 := hge_tail (p0_clear1 m) (hp_ge_tail _ (by have := (gridOf m).L_ge; omega))
  have ht1 := hge_tail (p1_clear1 m) (hp_ge_tail _ (by omega))
  have ht2 := hge_tail (p2_clear1 m) (hp_ge_tail _ (by omega))
  -- Exact directions `α₀, α₁, α₂` and frames
  let α₀ : ℝ := (pg.mainAng (p0_clear1 m) + pg.mainAng (p1_clear1 m)) / 2
  let α₁ : ℝ := (pg.mainAng (p1_clear1 m) + pg.mainAng (p2_clear1 m)) / 2
  let α₂ : ℝ := (pg.mainAng (p2_clear1 m) + pg.mainAng (p3_clear1 m)) / 2
  have hstep_pos (q : Fin (gridOf m).P) (hq : q.val + 1 < (gridOf m).P) :
      0 < pg.mainAng ((gridOf m).mainNext q) - pg.mainAng q ∧
      pg.mainAng ((gridOf m).mainNext q) - pg.mainAng q < 2 * ((gridOf m).K : ℝ) * (gridOf m).unit := by
    have hsb := pg.mainStepAng_bounds q
    have hse := pg.mainStepAng_eq q
    have heq : pg.mainStepAng q = pg.mainAng ((gridOf m).mainNext q) - pg.mainAng q := by
      unfold V3.PerturbedGrid.mainStepAng; rw [ite_eq_left hq]
    rw [← heq]
    refine ⟨hsb.1, ?_⟩
    rw [hse]; unfold V3.GridParams.mainArc
    have h1 := abs_le.mp ((gridOf m).mainOff_abs_le ((gridOf m).mainNext q).val)
    have h2 := abs_le.mp ((gridOf m).mainOff_abs_le q.val)
    have hK_eq : ((gridOf m).K : ℝ) = ((gridOf m).P : ℝ) + 1 := by unfold V3.GridParams.K; push_cast; ring
    have hBM0 : 0 ≤ ((gridOf m).B : ℝ) * ((gridOf m).M : ℝ) := by positivity
    have hHlt : 2 * (gridOf m).H < ((gridOf m).K : ℝ) := by linarith [(gridOf m).P_gt, hK_eq]
    have : ((gridOf m).K : ℝ) + (gridOf m).mainOff ((gridOf m).mainNext q).val - (gridOf m).mainOff q.val <
        2 * ((gridOf m).K : ℝ) := by linarith
    have := mul_lt_mul_of_pos_right this (gridOf m).unit_pos
    linarith
  have hs0 := hstep_pos (p0_clear1 m) hlt0; rw [hmn0] at hs0
  have hs1 := hstep_pos (p1_clear1 m) hlt1; rw [hmn1] at hs1
  have hs2 := hstep_pos (p2_clear1 m) hlt2; rw [hmn2] at hs2
  have hPK : ((gridOf m).P : ℝ) * ((gridOf m).K : ℝ) * (gridOf m).unit = 2 * π := pg.PK_unit
  have hKunit : ((gridOf m).K : ℝ) * (gridOf m).unit < π / 50 := by
    have hP100 : (100 : ℝ) < ((gridOf m).P : ℝ) := by exact_mod_cast (by have := (gridOf m).P_ge; omega : 100 < (gridOf m).P)
    have hKu_pos : 0 < ((gridOf m).K : ℝ) * (gridOf m).unit :=
      mul_pos (by exact_mod_cast (by have := (gridOf m).K_ge; omega : 0 < (gridOf m).K)) (gridOf m).unit_pos
    have h1 : 100 * (((gridOf m).K : ℝ) * (gridOf m).unit) < ((gridOf m).P : ℝ) * (((gridOf m).K : ℝ) * (gridOf m).unit) :=
      mul_lt_mul_of_pos_right hP100 hKu_pos
    linarith [hPK]
  have hv0 : d.pi.velDir i₀ = V3.left2 α₀ := by
    unfold PolyInput.velDir PolyInput.momDir; dsimp only [i₀]; rw [hplain.1]; dsimp only; rw [hmn0, hplain.2.1]
    unfold V3.PerturbedGrid.mainDir; rw [ite_eq_left hlt0, hmn0]
  have hv1 : d.pi.velDir i₁ = V3.left2 α₁ := by
    unfold PolyInput.velDir PolyInput.momDir; dsimp only [i₁]; rw [hplain.2.1]; dsimp only; rw [hmn1, hplain.2.2.1]
    unfold V3.PerturbedGrid.mainDir; rw [ite_eq_left hlt1, hmn1]
  have hv2 : d.pi.velDir i₂ = V3.left2 α₂ := by
    unfold PolyInput.velDir PolyInput.momDir; dsimp only [i₂]; rw [hplain.2.2.1]; dsimp only; rw [hmn2, hplain.2.2.2]
    unfold V3.PerturbedGrid.mainDir; rw [ite_eq_left hlt2, hmn2]
  have hm0 : d.pi.momDir i₀ = V3.left2 α₀ := by rw [← hv0]; unfold PolyInput.velDir; dsimp only [i₀]; rw [hplain.1]
  have hm1 : d.pi.momDir i₁ = V3.left2 α₁ := by rw [← hv1]; unfold PolyInput.velDir; dsimp only [i₁]; rw [hplain.2.1]
  have hm2 : d.pi.momDir i₂ = V3.left2 α₂ := by rw [← hv2]; unfold PolyInput.velDir; dsimp only [i₂]; rw [hplain.2.2.1]
  -- `flowStage = id` on `i₀, i₁, i₂` since `p.val / (17 * M) = m + 1 ≥ m + 1`
  have hst_id (v : Vert m N_lap) (hpl : mainRole v.1 = .plain) (hge : (m + 1) * (17 * (gridOf m).M) ≤ v.1.val) :
      flowStage d.fl d.N d.N_mid v = id := by
    unfold flowStage; rw [hpl]; dsimp only
    have h17M : 0 < 17 * (gridOf m).M := Nat.mul_pos (by decide) (gridOf m).M_pos
    have hdp : ¬ v.1.val / (17 * (gridOf m).M) < m + 1 := fun h => by
      have := Nat.lt_mul_of_div_lt h h17M; omega
    rw [dite_eq_right hdp]
  have hm17 : (m + 1) * (17 * (gridOf m).M) = 17 * (m + 1) * (gridOf m).M := by ring
  have hst0 : flowStage d.fl d.N d.N_mid i₀ = id := hst_id i₀ hplain.1 (by dsimp only [i₀]; omega)
  have hst1 : flowStage d.fl d.N d.N_mid i₁ = id := hst_id i₁ hplain.2.1 (by dsimp only [i₁]; omega)
  have hst2 : flowStage d.fl d.N d.N_mid i₂ = id := hst_id i₂ hplain.2.2.1 (by dsimp only [i₂]; omega)
  let W₁ : Fin m → E m := frameOf d.pi.momDir d.bc.θ pg i₁
  have hW1_ortho : V3.OrthoFrame (V3.left2 α₁) W₁ := by rw [← hm1]; exact frameOf_ortho d.pi.momDirSpec i₁
  have hW1_0 : W₁ ⟨0, NeZero.pos m⟩ = planarSign (p1_clear1 m) • V3.dir2 α₁ := by
    dsimp only [W₁]; unfold frameOf; dsimp only [i₁]; rw [hplain.2.1]; dsimp only
    rw [hm1]; unfold baseFrame; rw [activeSlot_p1_clear1]; simp only [↓reduceIte, V3.rot90_left2, neg_neg]
  have hW1_orth : ∀ k : Fin m, k.val ≠ 0 → inner ℝ (V3.e0 (m := m)) (W₁ k) = 0 ∧ inner ℝ (V3.e1 (m := m)) (W₁ k) = 0 := by
    intro k hk; dsimp only [W₁]; unfold frameOf; dsimp only [i₁]; rw [hplain.2.1]; dsimp only
    unfold baseFrame; rw [activeSlot_p1_clear1]
    have hkne : k ≠ ⟨0, NeZero.pos m⟩ := fun h => hk (congrArg Fin.val h)
    rw [ite_eq_right hkne, ite_eq_right hk]
    exact ⟨by rw [real_inner_comm]; exact V3.perp_e0, by rw [real_inner_comm]; exact V3.perp_e1⟩
  have htr01 : ∀ k, frameOf d.pi.momDir d.bc.θ pg i₀ k = V3.refl (V3.left2 α₁) (V3.left2 α₀) (W₁ k) := by
    intro k
    have h1 := frameOf_transport d.pi.momDirSpec i₀ (by rw [hσ0]; intro _ _ h; dsimp only [i₁] at h; rw [hplain.2.1] at h; cases h) k
    rw [hσ0, hm0, hm1] at h1
    change W₁ k = V3.refl (V3.left2 α₀) (V3.left2 α₁) (frameOf d.pi.momDir d.bc.θ pg i₀ k) at h1
    have hrefl_symm (a b x : E m) : V3.refl b a x = V3.refl a b x := by
      unfold V3.refl
      have h1' : a - b = -(b - a) := by abel
      rw [h1', norm_neg, inner_neg_left, smul_neg, mul_neg, neg_div, neg_smul, neg_neg]
    have hrefl_inv (a b x : E m) : V3.refl a b (V3.refl a b x) = x := by
      by_cases hab : b - a = 0
      · simp [V3.refl, hab]
      · unfold V3.refl
        rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq]
        have hn : ‖b - a‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hab)
        have h2 : 2 * (inner ℝ (b - a) x - 2 * inner ℝ (b - a) x / ‖b - a‖ ^ 2 * ‖b - a‖ ^ 2) / ‖b - a‖ ^ 2 =
            -(2 * inner ℝ (b - a) x / ‖b - a‖ ^ 2) := by field_simp [hn]; ring
        rw [h2]; module
    rw [h1, hrefl_symm, hrefl_inv]
  have htr12 : ∀ k, frameOf d.pi.momDir d.bc.θ pg i₂ k = V3.refl (V3.left2 α₁) (V3.left2 α₂) (W₁ k) := by
    intro k
    have h1 := frameOf_transport d.pi.momDirSpec i₁ (by rw [hσ1]; intro _ _ h; dsimp only [i₂] at h; rw [hplain.2.2.1] at h; cases h) k
    rw [hσ1, hm1, hm2] at h1; exact h1
  -- Extract open Euclidean neighborhood `U_eucl` around `left2 α₁`
  have hF_eucl1 : (d.F : E m → ℝ) =ᶠ[𝓝 (V3.left2 α₁)] fun z => ‖z‖ := by
    have hdir1 : pg.mainDir (m := m) (p1_clear1 m) = V3.left2 α₁ := by
      unfold V3.PerturbedGrid.mainDir; rw [ite_eq_left hlt1, hmn1]
    rw [← hdir1]; exact d.hF_round _ (d.hU_main (p1_clear1 m))
  obtain ⟨U_eucl, hU_sub, hU_open, hU_mem⟩ := _root_.eventually_nhds_iff.mp (eventually_eventually_nhds.mpr hF_eucl1)
  have hwallN1 : d.pi.wallNormal (wallOf N_lap i₁) = V3.left2 α₀ - V3.left2 α₁ := by
    unfold wallOf PolyInput.wallNormal; dsimp only [i₁]; rw [hplain.2.1]; dsimp only
    have hprev1 : σ.symm i₁ = i₀ := by rw [← hσ0, Equiv.symm_apply_apply]
    rw [hprev1, hm0, hm1]
  have hwallN2 : d.pi.wallNormal (wallOf N_lap i₂) = V3.left2 α₁ - V3.left2 α₂ := by
    unfold wallOf PolyInput.wallNormal; dsimp only [i₂]; rw [hplain.2.2.1]; dsimp only
    have hprev2 : σ.symm i₂ = i₁ := by rw [← hσ1, Equiv.symm_apply_apply]
    rw [hprev2, hm1, hm2]
  have hnsw1 : ∀ i b, mainRole i₁.1 ≠ .sw i b := fun _ _ h => by dsimp only [i₁] at h; rw [hplain.2.1] at h; cases h
  have hnsw2 : ∀ i b, mainRole i₂.1 ≠ .sw i b := fun _ _ h => by dsimp only [i₂] at h; rw [hplain.2.2.1] at h; cases h
  have hG1_grad : fderiv ℝ (G (wallOf N_lap i₁)) (d.Q i₁ 0) = innerSL ℝ (V3.left2 α₀ - V3.left2 α₁) := by
    rw [d.Q_zero, ← hwallN1]
    simpa only [ZeroMemClass.coe_zero, add_zero] using ((hFlat i₁ hnsw1).2 0).2
  have hG2_grad : fderiv ℝ (G (wallOf N_lap i₂)) (d.Q i₂ 0) = innerSL ℝ (V3.left2 α₁ - V3.left2 α₂) := by
    rw [d.Q_zero, ← hwallN2]
    simpa only [ZeroMemClass.coe_zero, add_zero] using ((hFlat i₂ hnsw2).2 0).2
  have hQi1 : d.Q i₁ 0 = pg.mainPt (p1_clear1 m) := by rw [d.Q_zero]; unfold PolyInput.Q0; dsimp only [i₁]; rw [hplain.2.1]
  have hQi2 : d.Q i₂ 0 = pg.mainPt (p2_clear1 m) := by rw [d.Q_zero]; unfold PolyInput.Q0; dsimp only [i₂]; rw [hplain.2.2.1]
  have hG1_0 : inner ℝ (V3.left2 α₀ - V3.left2 α₁) (0 - d.Q i₁ 0) < 0 := by
    rw [hQi1]
    have hsup := d.bc.hmain_sup_0 (p1_clear1 m)
    have hin : mainInDir pg d.bc.θ (p1_clear1 m) = V3.left2 α₀ := by
      unfold mainInDir; dsimp only
      rw [show mainRole ((gridOf m).mainPrev (p1_clear1 m)) = .plain from hplain.1]
      change pg.mainDir (p0_clear1 m) = V3.left2 α₀
      unfold V3.PerturbedGrid.mainDir; rw [ite_eq_left hlt0, hmn0]
    have hout : mainOutDir pg d.bc.θ (p1_clear1 m) = V3.left2 α₁ := by
      unfold mainOutDir; rw [hplain.2.1]; unfold V3.PerturbedGrid.mainDir; rw [ite_eq_left hlt1, hmn1]
    rwa [hin, hout] at hsup
  have hG2_0 : inner ℝ (V3.left2 α₁ - V3.left2 α₂) (0 - d.Q i₂ 0) < 0 := by
    rw [hQi2]
    have hsup := d.bc.hmain_sup_0 (p2_clear1 m)
    have hprev2 : (gridOf m).mainPrev (p2_clear1 m) = p1_clear1 m := by
      apply Fin.ext; rw [(gridOf m).mainPrev_val_pos (by omega), hp2_v, hp1_v]; omega
    have hin : mainInDir pg d.bc.θ (p2_clear1 m) = V3.left2 α₁ := by
      unfold mainInDir; dsimp only; rw [hprev2, hplain.2.1]; dsimp only
      unfold V3.PerturbedGrid.mainDir; rw [ite_eq_left hlt1, hmn1]
    have hout : mainOutDir pg d.bc.θ (p2_clear1 m) = V3.left2 α₂ := by
      unfold mainOutDir; rw [hplain.2.2.1]; unfold V3.PerturbedGrid.mainDir; rw [ite_eq_left hlt2, hmn2]
    rwa [hin, hout] at hsup
  refine ⟨{
    I := Vert m N_lap, W := Wall m N_lap, L := Fin (m + 1) × Bool,
    instFinI := inferInstance, instDecI := inferInstance, instNonemptyI := ⟨i₀⟩,
    instFinW := inferInstance, instDecW := inferInstance,
    instFinL := inferInstance, instDecL := inferInstance,
    hF := d.hF_sm, σ := σ, hcyc := stepPerm_isCycleOn N_lap,
    label := labelOf N_lap, hlab := labels_step N_lap,
    iv := ivOf N_lap, hiv_surj := ivOf_surjective N_lap,
    w := d.patch, v := d.pi.velDir, hw := d.realized,
    Q := d.Q, B := B, wallOf := wallOf N_lap, G := G,
    hW_sm := hW_sm, hW_conv := hW_conv, hW_0 := hW_0,
    hW_sep := fun wall v hv => by rw [d.Q_zero]; exact hW_sep wall v hv,
    hQ_inj := fun u v huv => hQ_inj (by dsimp only at huv; rwa [d.Q_zero, d.Q_zero] at huv),
    hwall_diff := wallOf_step_ne N_lap,
    hW_z := fun v => by rw [d.Q_zero]; exact hW_z v,
    hW_le := fun u v => by rw [d.Q_zero, d.Q_zero]; exact hW_le u v,
    hW_lt := fun u v huv => by rw [d.Q_zero, d.Q_zero]; exact hW_lt u v huv,
    hW_along := hW_along, hdim := hdim,
    hcenter := fun v => by rw [d.Q_zero, d.Q_zero]; exact ⟨d.pi.lenOf v, d.pi.chord_eq v⟩,
    hdep := hdep,
    i₀ := i₀, i₁ := i₁, i₂ := i₂,
    hσ0 := hσ0, hσ1 := hσ1,
    h01_ne := h01_ne, h02_ne := h02_ne, h12_ne := h12_ne,
    h23_ne := h23_ne0, h23_ne1 := h23_ne1, h23_ne2 := h23_ne2,
    hwall_priv1 := hwall_priv i₁ hplain.2.1,
    hwall_priv2 := hwall_priv i₂ hplain.2.2.1,
    hlab_01 := fun k => by rw [ht0.1 k, ht1.1 k],
    hlab_12 := fun k => by rw [ht1.1 k, ht2.1 k],
    hiv_01 := fun k => by rw [ht0.2 k, ht1.2 k],
    hiv_12 := fun k => by rw [ht1.2 k, ht2.2 k],
    hQ_const0 := Eventually.of_forall fun _ => by rw [d.Q_zero]; unfold Q; dsimp only [i₀]; rw [hplain.1],
    hQ_const1 := Eventually.of_forall fun _ => by rw [d.Q_zero]; unfold Q; dsimp only [i₁]; rw [hplain.2.1],
    hQ_const2 := Eventually.of_forall fun _ => by rw [d.Q_zero]; unfold Q; dsimp only [i₂]; rw [hplain.2.2.1],
    α₀ := α₀, α₁ := α₁, α₂ := α₂,
    hα01 := by dsimp only [α₀, α₁]; linarith,
    hα12 := by dsimp only [α₁, α₂]; linarith,
    hα02 := by dsimp only [α₀, α₂]; linarith [pi_pos],
    hv0 := hv0, hv1 := hv1, hv2 := hv2,
    W₁ := W₁, hW₁_ortho := hW1_ortho,
    sgn₁ := planarSign (p1_clear1 m), hsgn₁ := planarSign_sq (p1_clear1 m),
    hW₁_0 := hW1_0, hW₁_orth := hW1_orth,
    hw0 := by funext u; unfold patch; rw [hst0, id_eq]; dsimp only [i₀]; rw [hplain.1]; dsimp only; rw [hm0]; congr 1; exact funext htr01,
    hw1 := by funext u; unfold patch; rw [hst1, id_eq]; dsimp only [i₁]; rw [hplain.2.1]; dsimp only; rw [hm1],
    hw2 := by funext u; unfold patch; rw [hst2, id_eq]; dsimp only [i₂]; rw [hplain.2.2.1]; dsimp only; rw [hm2]; congr 1; exact funext htr12,
    hB1 := by rw [hB_ker i₁ hnsw1, hwallN1],
    hB2 := by rw [hB_ker i₂ hnsw2, hwallN2],
    hG1_grad := hG1_grad, hG2_grad := hG2_grad, hG1_0 := hG1_0, hG2_0 := hG2_0,
    U_eucl := U_eucl, hU_open := hU_open, hU_mem := hU_mem, hU_eucl := fun y hy => hU_sub y hy,
    hchord_0 := by rw [hQi2]; exact (gap_anchor_support1 d.bc).1,
    hchord_lt := fun j hj1 hj2 => by
      rw [d.Q_zero, hQi2]
      have hanchor_main (p : Fin (gridOf m).P) (ha : d.pi.anchorOf j = .main p) :
          j.1 = p := by
        unfold PolyInput.anchorOf at ha
        cases hr : mainRole j.1 with
        | plain => rw [hr] at ha; exact Anchor.main.inj ha
        | sw _ _ => rw [hr] at ha; exact Anchor.main.inj ha
        | pflip _ => rw [hr] at ha; dsimp only at ha; split_ifs at ha; cases ha; rfl
        | qbend _ _ _ => rw [hr] at ha; dsimp only at ha; split_ifs at ha; cases ha; rfl
        | mark _ _ _ => rw [hr] at ha; dsimp only at ha; split_ifs at ha; cases ha; rfl
      have hne1 : d.pi.anchorOf j ≠ .main (p1_clear1 m) := fun ha => by
        apply hj1
        have h1 := hanchor_main (p1_clear1 m) ha
        have hsc : slotCount N_lap j.1 = 1 := by rw [h1]; exact hsc1
        exact vert_ext h1 (by have := lt_of_lt_of_eq j.2.isLt hsc; dsimp only [i₁]; omega)
      have hne2 : d.pi.anchorOf j ≠ .main (p2_clear1 m) := fun ha => by
        apply hj2
        have h1 := hanchor_main (p2_clear1 m) ha
        have hsc : slotCount N_lap j.1 = 1 := by rw [h1]; exact hsc2
        exact vert_ext h1 (by have := lt_of_lt_of_eq j.2.isLt hsc; dsimp only [i₂]; omega)
      exact d.hclear_mm (d.pi.anchorOf j) hne1 hne2 (d.pi.Q0 j) (d.pi.Q0_close_anchor j)
  }, rfl⟩

end FlowData1

end FlowAssembly1

end MinkowskiBilliard.V4.Copy1
