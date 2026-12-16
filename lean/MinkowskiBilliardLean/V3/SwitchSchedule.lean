module

public import MinkowskiBilliardLean.V3.SwitchAngle
public import MinkowskiBilliardLean.ExactSchedule

/-! General-angle `β ∈ (0, π/2)` spherical deficit transfer, single-coordinate target map,
    and 4-move exact factorization (Section 8.1–8.2). -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff
namespace MinkowskiBilliard.V3

open Real Circular

section GeneralAngleSchedule

variable {m : ℕ}

/-- Smooth quotient `swD β b (arcsin x / 2) = x^2 * swCoeff β hβ0 hβ1 b x` with `swCoeff ... 0 = sin β ^ 2 / 2`. -/
def swCoeff (β : ℝ) (_ : 0 < β) (_ : β < π / 2) (b : Bool) : ℝ → ℝ :=
  (swD_smooth_division β b).choose

@[simp] theorem swCoeff_zero (β : ℝ) (hβ0 : 0 < β) (hβ1 : β < π / 2) (b : Bool) :
    swCoeff β hβ0 hβ1 b 0 = sin β ^ 2 / 2 :=
  (swD_smooth_division β b).choose_spec.1

theorem swCoeff_law (β : ℝ) (hβ0 : 0 < β) (hβ1 : β < π / 2) (b : Bool) :
    ∀ᶠ x in 𝓝 (0 : ℝ), ContDiffAt ℝ ∞ (swCoeff β hβ0 hβ1 b) x ∧
      swD β b (arcsin x / 2) = x ^ 2 * swCoeff β hβ0 hβ1 b x :=
  (swD_smooth_division β b).choose_spec.2

def swCentral (β : ℝ) (m : ℕ) : ℝ := sin β ^ 2 / (4 * ((m : ℝ) + 1))

def swTransfer (β : ℝ) (i : K m) (u : U m) : ℝ :=
  2 * swCentral β m * ∑ j ∈ Finset.univ.erase i, 1 / (1 + rho j u)

def swFactor (β : ℝ) (hβ0 : 0 < β) (hβ1 : β < π / 2) (i : K m) (b : Bool) (u : U m) : ℝ :=
  swCoeff β hβ0 hβ1 b (ratio i u) / rho i u - (if b then swTransfer β i u else 0)

def swDeficit (β : ℝ) (hβ0 : 0 < β) (hβ1 : β < π / 2) (i : K m) (b : Bool) (u : U m) : ℝ :=
  swCentral β m * (1 - rho i u) + (u i) ^ 2 * swFactor β hβ0 hβ1 i b u

theorem swCentral_pos {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < π / 2) (m : ℕ) :
    0 < swCentral β m := by
  unfold swCentral
  have hsin : 0 < sin β := sin_pos_of_pos_of_lt_pi hβ0 (by linarith [pi_pos])
  positivity

theorem swTransfer_zero (β : ℝ) (i : K m) :
    swTransfer β i 0 = swCentral β m * ((m - 1 : ℕ) : ℝ) := by
  simp only [swTransfer, rho_zero, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

theorem swFactor_pos {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < π / 2) (i : K m) (b : Bool) :
    0 < swFactor β hβ0 hβ1 i b 0 := by
  have hsin : 0 < sin β := sin_pos_of_pos_of_lt_pi hβ0 (by linarith [pi_pos])
  have hsin2 : 0 < sin β ^ 2 := sq_pos_of_pos hsin
  rw [swFactor, ratio_zero, swCoeff_zero, rho_zero, div_one, swTransfer_zero]
  cases b
  · simp; linarith
  · have hle : ((m - 1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.sub_le m 1
    simp only [↓reduceIte, swCentral]
    have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    rw [sub_pos]
    calc sin β ^ 2 / (4 * ((m : ℝ) + 1)) * ((m - 1 : ℕ) : ℝ)
        ≤ sin β ^ 2 / (4 * ((m : ℝ) + 1)) * (m : ℝ) :=
          mul_le_mul_of_nonneg_left hle (by positivity)
      _ < sin β ^ 2 / 2 := by
          rw [div_mul_eq_mul_div, div_lt_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)]
          nlinarith [Nat.cast_nonneg (α := ℝ) m]

theorem swTransfer_smooth (β : ℝ) (i : K m) :
    ∀ᶠ u in 𝓝 (0 : U m), ContDiffAt ℝ ∞ (swTransfer β i) u := by
  filter_upwards [eventually_all.mpr (fun j : K m => rho_near j)] with u h
  apply contDiffAt_const.mul
  apply ContDiffAt.sum
  intro j _
  exact contDiffAt_const.div (contDiffAt_const.add (h j).1) (add_pos one_pos (h j).2.1).ne'

theorem swFactor_smooth {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < π / 2) (i : K m) (b : Bool) :
    ∀ᶠ u in 𝓝 (0 : U m), ContDiffAt ℝ ∞ (swFactor β hβ0 hβ1 i b) u := by
  filter_upwards [rho_near i, ratio_smooth i, (ratio_limit i).eventually (swCoeff_law β hβ0 hβ1 b),
    swTransfer_smooth β i] with u hr hs hc ht
  apply ((hc.1.comp _ hs).div hr.1 hr.2.1.ne').sub
  cases b
  · exact contDiffAt_const
  · exact ht

theorem swDeficit_eq {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < π / 2) (i : K m) (b : Bool) :
    ∀ᶠ u in 𝓝 (0 : U m), swDeficit β hβ0 hβ1 i b u =
      swCentral β m * (1 - rho i u) + rho i u * swD β b (angle i u) -
        (if b then (u i) ^ 2 * swTransfer β i u else 0) := by
  filter_upwards [rho_near i, (ratio_limit i).eventually (swCoeff_law β hβ0 hβ1 b)] with u hr hc
  have hp := hr.2.1.ne'
  rw [swDeficit, swFactor, angle, hc.2, ratio]
  cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> field_simp [hp] <;> ring

theorem swTotal_transfer (β : ℝ) :
    ∀ᶠ u in 𝓝 (0 : U m), ∑ i : K m, (u i) ^ 2 * swTransfer β i u =
      2 * swCentral β m * ∑ j : K m, (1 - rho j u) := by
  filter_upwards [eventually_all.mpr (fun j : K m => rho_near j)] with u h
  have hr (j : K m) : passive j u / (1 + rho j u) = 1 - rho j u := by
    rw [div_eq_iff (add_pos one_pos (h j).2.1).ne']
    nlinarith [(h j).2.2]
  simp only [swTransfer, ← Finset.filter_ne', Finset.sum_filter, ite_not]
  simp only [mul_left_comm ((u _) ^ 2) (2 * swCentral β m), ← Finset.mul_sum]
  congr 1
  simp only [Finset.mul_sum, mul_ite, mul_zero, pair_correction]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [← hr, passive, ← Finset.sum_div]
  simp only [← Finset.filter_ne', Finset.sum_filter, ite_not]

/-- Grand cancellation: sum of all `2m` block deficits equals the exact sum of all `2m` switch losses! -/
theorem swGrand_cancel {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < π / 2) :
    ∀ᶠ p : U m × U m in 𝓝 (0 : U m × U m),
      ∑ i : K m, (swDeficit β hβ0 hβ1 i false (Function.update p.1 i (p.2 i)) +
        swDeficit β hβ0 hβ1 i true p.1) =
      ∑ i : K m, rho i p.1 * swH β (angle i (Function.update p.1 i (p.2 i))) (β + angle i p.1) := by
  have hupd (i : K m) : Tendsto (fun p : U m × U m => Function.update p.1 i (p.2 i)) (𝓝 0) (𝓝 0) := by
    have hc : Continuous (fun p : U m × U m => Function.update p.1 i (p.2 i)) := by
      rw [continuous_pi_iff]
      intro j
      by_cases hj : j = i
      · subst hj; simp only [Function.update_self]; exact (continuous_apply j).comp continuous_snd
      · simp only [Function.update_of_ne hj]; exact (continuous_apply j).comp continuous_fst
    have h0 : Function.update (0 : U m) i ((0 : U m) i) = 0 := by
      ext j; by_cases hj : j = i <;> simp [hj]
    have ht : Tendsto (fun p : U m × U m => Function.update p.1 i (p.2 i))
        (𝓝 (0 : U m × U m)) (𝓝 (Function.update (0 : U m × U m).1 i ((0 : U m × U m).2 i))) :=
      hc.continuousAt.tendsto
    simpa only [Prod.fst_zero, Prod.snd_zero, h0] using ht
  have h1 : ∀ᶠ p : U m × U m in 𝓝 0, ∀ i : K m,
      swDeficit β hβ0 hβ1 i false (Function.update p.1 i (p.2 i)) =
        swCentral β m * (1 - rho i (Function.update p.1 i (p.2 i))) +
        rho i (Function.update p.1 i (p.2 i)) * swD β false (angle i (Function.update p.1 i (p.2 i))) := by
    rw [eventually_all]
    intro i
    filter_upwards [(hupd i).eventually (swDeficit_eq hβ0 hβ1 i false)] with p hp
    simpa only [Bool.false_eq_true, ↓reduceIte, sub_zero] using hp
  have hfst : Tendsto (Prod.fst : U m × U m → U m) (𝓝 0) (𝓝 0) := by
    simpa only [Prod.fst_zero] using (continuous_fst : Continuous (Prod.fst : U m × U m → U m)).tendsto 0
  have h2 : ∀ᶠ p : U m × U m in 𝓝 0, ∀ i : K m,
      swDeficit β hβ0 hβ1 i true p.1 =
        swCentral β m * (1 - rho i p.1) + rho i p.1 * swD β true (angle i p.1) -
        (p.1 i) ^ 2 * swTransfer β i p.1 := by
    rw [eventually_all]
    intro i
    filter_upwards [hfst.eventually (swDeficit_eq hβ0 hβ1 i true)] with p hp
    simpa only [↓reduceIte] using hp
  have h3 := hfst.eventually (swTotal_transfer (m := m) β)
  filter_upwards [h1, h2, h3] with p hp1 hp2 hp3
  have hrho (i : K m) : rho i (Function.update p.1 i (p.2 i)) = rho i p.1 :=
    rho_same i fun j hj => Function.update_of_ne hj _ _
  calc ∑ i : K m, (swDeficit β hβ0 hβ1 i false (Function.update p.1 i (p.2 i)) +
          swDeficit β hβ0 hβ1 i true p.1)
      = ∑ i : K m, (2 * swCentral β m * (1 - rho i p.1) +
          rho i p.1 * (swD β false (angle i (Function.update p.1 i (p.2 i))) +
            swD β true (angle i p.1)) - (p.1 i) ^ 2 * swTransfer β i p.1) := by
          apply Finset.sum_congr rfl
          intro i _
          rw [hp1 i, hp2 i, hrho i]; ring
    _ = 2 * swCentral β m * (∑ i : K m, (1 - rho i p.1)) +
        (∑ i : K m, rho i p.1 * (swD β false (angle i (Function.update p.1 i (p.2 i))) +
          swD β true (angle i p.1))) -
        (∑ i : K m, (p.1 i) ^ 2 * swTransfer β i p.1) := by
          rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    _ = ∑ i : K m, rho i p.1 * swH β (angle i (Function.update p.1 i (p.2 i))) (β + angle i p.1) := by
          rw [hp3, add_sub_cancel_left]
          apply Finset.sum_congr rfl
          intro i _
          rw [swH_sep]

/-- Single-coordinate target map realizing `swDeficit`. -/
def swGain (β : ℝ) (hβ0 : 0 < β) (hβ1 : β < π / 2) (i : K m) (b : Bool) (u : U m) : ℝ :=
  swFactor β hβ0 hβ1 i b u / swCentral β m

def swRemaining (β : ℝ) (hβ0 : 0 < β) (hβ1 : β < π / 2) (i : K m) (b : Bool) (u : U m) : ℝ :=
  rho i u - (u i) ^ 2 * swGain β hβ0 hβ1 i b u

def swScaleSq (β : ℝ) (hβ0 : 0 < β) (hβ1 : β < π / 2) (i : K m) (b : Bool) (u : U m) : ℝ :=
  swGain β hβ0 hβ1 i b u * (rho i u + swRemaining β hβ0 hβ1 i b u)

def swScale (β : ℝ) (hβ0 : 0 < β) (hβ1 : β < π / 2) (i : K m) (b : Bool) (u : U m) : ℝ :=
  √(swScaleSq β hβ0 hβ1 i b u)

def swTarget (β : ℝ) (hβ0 : 0 < β) (hβ1 : β < π / 2) (i : K m) (b : Bool) : U m → U m :=
  adjust i (swScale β hβ0 hβ1 i b)

@[simp] theorem swRemaining_zero (β : ℝ) (hβ0 : 0 < β) (hβ1 : β < π / 2) (i : K m) (b : Bool) :
    swRemaining β hβ0 hβ1 i b 0 = 1 := by simp [swRemaining]

theorem swScaleSq_pos {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < π / 2) (i : K m) (b : Bool) :
    0 < swScaleSq β hβ0 hβ1 i b 0 := by
  rw [swScaleSq, swRemaining_zero, rho_zero, swGain]
  exact mul_pos (div_pos (swFactor_pos hβ0 hβ1 i b) (swCentral_pos hβ0 hβ1 m)) (by norm_num)

theorem swScale_pos {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < π / 2) (i : K m) (b : Bool) :
    0 < swScale β hβ0 hβ1 i b 0 := sqrt_pos.mpr (swScaleSq_pos hβ0 hβ1 i b)

@[simp] theorem swTarget_zero (β : ℝ) (hβ0 : 0 < β) (hβ1 : β < π / 2) (i : K m) (b : Bool) :
    swTarget β hβ0 hβ1 i b 0 = 0 := adjust_zero _ _

theorem swSmooth_factors {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < π / 2) (i : K m) (b : Bool) :
    ∀ᶠ u in 𝓝 (0 : U m),
      ContDiffAt ℝ ∞ (swRemaining β hβ0 hβ1 i b) u ∧ ContDiffAt ℝ ∞ (swScaleSq β hβ0 hβ1 i b) u := by
  filter_upwards [rho_near i, swFactor_smooth hβ0 hβ1 i b] with u hr hf
  have hg : ContDiffAt ℝ ∞ (swGain β hβ0 hβ1 i b) u := hf.div_const _
  have he : ContDiffAt ℝ ∞ (swRemaining β hβ0 hβ1 i b) u :=
    hr.1.sub (((show ContDiffAt ℝ ∞ (fun x : U m => x i) u by fun_prop).pow 2).mul hg)
  exact ⟨he, hg.mul (hr.1.add he)⟩

theorem swScale_near {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < π / 2) (i : K m) (b : Bool) :
    ∀ᶠ u in 𝓝 (0 : U m),
      ContDiffAt ℝ ∞ (swScale β hβ0 hβ1 i b) u ∧
      swScale β hβ0 hβ1 i b u ^ 2 = swScaleSq β hβ0 hβ1 i b u ∧
      0 < swRemaining β hβ0 hβ1 i b u := by
  obtain ⟨hr, hs⟩ := (swSmooth_factors hβ0 hβ1 i b).self_of_nhds
  filter_upwards [swSmooth_factors hβ0 hβ1 i b,
    hr.continuousAt.eventually (lt_mem_nhds (show 0 < swRemaining β hβ0 hβ1 i b 0 by simp)),
    hs.continuousAt.eventually (lt_mem_nhds (swScaleSq_pos hβ0 hβ1 i b))] with u hd hp hq
  exact ⟨hd.2.sqrt hq.ne', sq_sqrt hq.le, hp⟩

theorem swTarget_near {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < π / 2) (i : K m) (b : Bool) :
    ∀ᶠ u in 𝓝 (0 : U m), ContDiffAt ℝ ∞ (swTarget β hβ0 hβ1 i b) u :=
  (swScale_near hβ0 hβ1 i b).mono fun _ h => smooth_dilate i h.1 contDiffAt_id

theorem swTarget_cost {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < π / 2) (i : K m) (b : Bool) :
    ∀ᶠ u in 𝓝 (0 : U m),
      swCentral β m * (1 - radial (swTarget β hβ0 hβ1 i b u)) = swDeficit β hβ0 hβ1 i b u := by
  have ht : Tendsto (swTarget β hβ0 hβ1 i b) (𝓝 0) (𝓝 0) := by
    simpa only [swTarget_zero] using (swTarget_near hβ0 hβ1 i b).self_of_nhds.continuousAt.tendsto
  filter_upwards [ht.eventually radial_near, swScale_near hβ0 hβ1 i b,
    ht.eventually (rho_near i)] with u hr hs hq
  have he : radial (swTarget β hβ0 hβ1 i b u) = swRemaining β hβ0 hβ1 i b u := by
    rw [← sq_eq_sq₀ hr.2.1.le hs.2.2.le, hr.2.2, split_norm i, ← sub_sub,
      ← hq.2.2, swTarget, adjust, dilate_self, rho_dilate, mul_pow, hs.2.1, swScaleSq, swRemaining]
    ring
  rw [he, swDeficit, swRemaining, swGain]
  have hh := (swCentral_pos hβ0 hβ1 m).ne'
  field_simp [hh]
  ring

/-- 4-move small changes & exact factorization for `swTarget`. -/
def swSlope (β : ℝ) (hβ0 : 0 < β) (hβ1 : β < π / 2) (i : K m) (b : Bool) (u : U m) : ℝ :=
  swScale β hβ0 hβ1 i b (dilate i 0 u)

def swMult (β : ℝ) (hβ0 : 0 < β) (hβ1 : β < π / 2) (i : K m) (b : Bool) (w : Move)
    (p : Control) (u : U m) : ℝ :=
  match w with
  | .grow => exp p.1
  | .bend => swScale β hβ0 hβ1 i b (dilate i p.2.1 u) / swSlope β hβ0 hβ1 i b u
  | .shrink => exp (-p.1 + p.2.2 * log (swSlope β hβ0 hβ1 i b u))
  | .idle => 1

def swChangeSlot (β : ℝ) (hβ0 : 0 < β) (hβ1 : β < π / 2) (i : K m) (b : Bool) (w : Move)
    (p : Control) : U m → U m :=
  adjust i (swMult β hβ0 hβ1 i b w p)

def swRun (β : ℝ) (hβ0 : 0 < β) (hβ1 : β < π / 2) (i : K m) (b : Bool) (p : Control)
    (ws : List Move) (u : U m) : U m :=
  ws.foldl (fun y w => swChangeSlot β hβ0 hβ1 i b w p y) u

@[simp] theorem swSlope_zero (β : ℝ) (hβ0 : 0 < β) (hβ1 : β < π / 2) (i : K m) (b : Bool) :
    swSlope β hβ0 hβ1 i b 0 = swScale β hβ0 hβ1 i b 0 := by rw [swSlope, dilate_zero]

theorem swSlope_same (β : ℝ) (hβ0 : 0 < β) (hβ1 : β < π / 2) (i : K m) (b : Bool)
    (a : ℝ) (u : U m) :
    swSlope β hβ0 hβ1 i b (dilate i a u) = swSlope β hβ0 hβ1 i b u := by
  rw [swSlope, swSlope, dilate_mul, zero_mul]

theorem swSlope_near {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < π / 2) (i : K m) (b : Bool) :
    ∀ᶠ u in 𝓝 (0 : U m), ContDiffAt ℝ ∞ (swSlope β hβ0 hβ1 i b) u ∧ 0 < swSlope β hβ0 hβ1 i b u := by
  have hs (u : U m) : ContDiffAt ℝ ∞ (dilate i 0) u := smooth_dilate i contDiffAt_const contDiffAt_id
  have ht : Tendsto (dilate i 0) (𝓝 0) (𝓝 0) := by
    simpa only [dilate_zero] using (hs 0).continuousAt.tendsto
  filter_upwards [ht.eventually (swScale_near hβ0 hβ1 i b), ht.eventually
    ((swScale_near hβ0 hβ1 i b).self_of_nhds.1.continuousAt.eventually
      (lt_mem_nhds (swScale_pos hβ0 hβ1 i b)))] with u hu hv
  exact ⟨hu.1.comp _ (hs _), hv⟩

theorem swMult_zero {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < π / 2) (i : K m) (b : Bool)
    (w : Move) (p : Control) : 0 < swMult β hβ0 hβ1 i b w p 0 := by
  cases w
  · exact exp_pos _
  · simp only [swMult, dilate_zero, swSlope_zero]
    exact div_pos (swScale_pos hβ0 hβ1 i b) (swScale_pos hβ0 hβ1 i b)
  · exact exp_pos _
  · exact one_pos

theorem swChange_identity {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < π / 2) (i : K m) (b : Bool) (w : Move) :
    swChangeSlot β hβ0 hβ1 i b w 0 =ᶠ[𝓝 0] id := by
  filter_upwards [swSlope_near hβ0 hβ1 i b] with u hu
  have h : swMult β hβ0 hβ1 i b w 0 u = 1 := by
    cases w
    · simp [swMult]
    · exact div_self hu.2.ne'
    · simp [swMult]
    · rfl
  rw [swChangeSlot, adjust, h, dilate_one, id_eq]

theorem swMult_near {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < π / 2) (i : K m) (b : Bool) (w : Move) :
    ∀ᶠ x in 𝓝 (0 : Control × U m),
      ContDiffAt ℝ ∞ (fun y : Control × U m => swMult β hβ0 hβ1 i b w y.1 y.2) x := by
  let D := fun y : Control × U m => dilate i y.1.2.1 y.2
  have hd (x) : ContDiffAt ℝ ∞ D x := smooth_dilate i (by fun_prop) contDiffAt_snd
  have ht : Tendsto D (𝓝 0) (𝓝 0) := by
    simpa only [D, Prod.snd_zero, dilate_zero] using (hd 0).continuousAt.tendsto
  have hz : Tendsto (Prod.snd : Control × U m → U m) (𝓝 0) (𝓝 0) := continuous_snd.tendsto _
  filter_upwards [ht.eventually (swScale_near hβ0 hβ1 i b),
    hz.eventually (swSlope_near hβ0 hβ1 i b)] with x hs hp
  have he : ContDiffAt ℝ ∞ (fun y : Control × U m => swSlope β hβ0 hβ1 i b y.2) x :=
    hp.1.comp x contDiffAt_snd
  cases w
  · simp only [swMult]; fun_prop
  · exact (hs.1.comp _ (hd _)).div he hp.2.ne'
  · have hl := he.log hp.2.ne'
    simp only [swMult]; fun_prop
  · exact contDiffAt_const

theorem swChange_near {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < π / 2) (i : K m) (b : Bool) (w : Move) :
    ∀ᶠ x in 𝓝 (0 : Control × U m),
      ContDiffAt ℝ ∞ (fun y : Control × U m => swChangeSlot β hβ0 hβ1 i b w y.1 y.2) x :=
  (swMult_near hβ0 hβ1 i b w).mono fun _ h => smooth_dilate i h contDiffAt_snd

theorem swChange_regular {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < π / 2) (i : K m) (b : Bool) (w : Move) :
    ∀ᶠ p in 𝓝 (0 : Control), Regular (swChangeSlot β hβ0 hβ1 i b w p) := by
  have ht : Tendsto (fun p : Control => (p, (0 : U m))) (𝓝 0) (𝓝 0) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  filter_upwards [ht.eventually (eventually_eventually_nhds.mpr (swMult_near hβ0 hβ1 i b w))] with p hp
  apply adjust_regular _ _ (swMult_zero hβ0 hβ1 i b w p).ne'
  have hv : Tendsto (fun u : U m => (p, u)) (𝓝 0) (𝓝 (p, 0)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  exact (hv.eventually hp).mono fun u hu => hu.comp u (contDiffAt_const.prodMk contDiffAt_id)

theorem swRun_append {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < π / 2) (i : K m) (b : Bool) (p : Control)
    (ws vs : List Move) (u : U m) :
    swRun β hβ0 hβ1 i b p (ws ++ vs) u = swRun β hβ0 hβ1 i b p vs (swRun β hβ0 hβ1 i b p ws u) :=
  List.foldl_append

theorem swRun_dilations {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < π / 2) (i : K m) (b : Bool) (p : Control)
    (w : Move) (k : ℕ)
    (ha : ∀ a u, swMult β hβ0 hβ1 i b w p (dilate i a u) = swMult β hβ0 hβ1 i b w p u) (u : U m) :
    swRun β hβ0 hβ1 i b p (List.replicate k w) u = dilate i (swMult β hβ0 hβ1 i b w p u ^ k) u := by
  induction k generalizing u with
  | zero => simp [swRun]
  | succ k ih =>
    rw [List.replicate_succ]
    change swRun β hβ0 hβ1 i b p (List.replicate k w) (swChangeSlot β hβ0 hβ1 i b w p u) = _
    rw [ih, swChangeSlot, adjust, ha, dilate_mul, pow_succ]

theorem swRun_grow {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < π / 2) (i : K m) (b : Bool) (p : Control)
    (k : ℕ) (u : U m) :
    swRun β hβ0 hβ1 i b p (List.replicate k .grow) u = dilate i (exp (k * p.1)) u := by
  rw [swRun_dilations hβ0 hβ1 _ _ _ _ _ (by intros; rfl), swMult, exp_nat_mul]

theorem swRun_shrink {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < π / 2) (i : K m) (b : Bool) (p : Control)
    (k : ℕ) (u : U m) :
    swRun β hβ0 hβ1 i b p (List.replicate k .shrink) u =
      dilate i (exp (k * (-p.1 + p.2.2 * log (swSlope β hβ0 hβ1 i b u)))) u := by
  rw [swRun_dilations hβ0 hβ1 _ _ _ _ _ (by intros; simp only [swMult, swSlope_same]), swMult, exp_nat_mul]

/-- Exact 3-stage factorization (for odd `n = 2*h + 1`, `h ≥ 1`):
    `h` `.grow`s, `1` `.bend`, `h` `.shrink`s equals `swTarget`! -/
theorem swExact_run_odd {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < π / 2) (i : K m) (b : Bool)
    {h : ℕ} (hh : 1 ≤ h) :
    let p := Circular.control (2 * h + 1)
    (fun u => (swChangeSlot β hβ0 hβ1 i b .shrink p)^[h]
      (swChangeSlot β hβ0 hβ1 i b .bend p
        ((swChangeSlot β hβ0 hβ1 i b .grow p)^[h] u))) =ᶠ[𝓝 0] swTarget β hβ0 hβ1 i b := by
  intro p
  have hhalf : half (2 * h + 1) = h := by unfold half; omega
  have hh' : 0 < (h : ℝ) := by exact_mod_cast hh
  have he : (h : ℝ) * p.1 = √(h : ℝ) := by
    change (h : ℝ) * (√(half (2 * h + 1) : ℝ))⁻¹ = _
    rw [hhalf, ← div_eq_mul_inv, div_eq_iff (sqrt_pos.mpr hh').ne', ← sq, sq_sqrt hh'.le]
  have hc : (h : ℝ) * p.2.2 = 1 := by
    change (h : ℝ) * (half (2 * h + 1) : ℝ)⁻¹ = 1
    rw [hhalf]; exact mul_inv_cancel₀ hh'.ne'
  have hiter (w : Move) (k : ℕ) (u : U m) :
      (swChangeSlot β hβ0 hβ1 i b w p)^[k] u = swRun β hβ0 hβ1 i b p (List.replicate k w) u := by
    induction k generalizing u with
    | zero => simp [swRun]
    | succ r ih =>
      rw [Function.iterate_succ_apply, ih, List.replicate_succ]; rfl
  filter_upwards [swSlope_near hβ0 hβ1 i b] with u hu
  rw [hiter .grow h u, hiter .shrink h _, swRun_grow, swRun_shrink]
  simp only [swChangeSlot, adjust, swMult, swSlope_same, dilate_mul]
  rw [he, mul_add, mul_neg, he, ← mul_assoc (h : ℝ) p.2.2, hc, one_mul, exp_add, exp_log hu.2]
  have hp2 : p.2.1 = exp (-√(h : ℝ)) := by change exp (-√(half (2 * h + 1) : ℝ)) = _; rw [hhalf]
  rw [hp2, exp_neg, inv_mul_cancel₀ (exp_pos _).ne', dilate_one, swTarget, adjust]
  congr 1
  have h1 := hu.2.ne'
  have h2 := (exp_pos (√(h : ℝ))).ne'
  field_simp [h1, h2]

end GeneralAngleSchedule

end MinkowskiBilliard.V3
