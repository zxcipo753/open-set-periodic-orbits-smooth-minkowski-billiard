module

public import MinkowskiBilliardLean.V4.HolomorphicBounds
public import MinkowskiBilliardLean.V3.SwitchSchedule
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ComplexDeriv
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-! Exact holomorphic Koenigs linearization and 1-parameter `C^∞` fractional flow `swFlow`
    for `V3.swTarget β hβ0 hβ1 i b` (Section 9.2 of the manuscript), yielding exact `N`-th roots
    `swFlow (1 / N)` with uniform `C^k` bounds on all iterates `0 ≤ j ≤ N` and holomorphic
    extension on a fixed complex ball `B_ℂ(0, δ)`. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function Metric
open scoped ContDiff
namespace MinkowskiBilliard.V4

open V3
open Circular

/-! ### 1. Complex Vector Space `UC m`, Embeddings, `sqrtC`, `arcsinC`, and `swCoeffC` -/

abbrev UC (m : ℕ) := Fin m → ℂ

def ofRealCLM (m : ℕ) : U m →L[ℝ] UC m :=
  ContinuousLinearMap.pi fun j => Complex.ofRealCLM.comp (ContinuousLinearMap.proj j)

def reCLM (m : ℕ) : UC m →L[ℝ] U m :=
  ContinuousLinearMap.pi fun j => Complex.reCLM.comp (ContinuousLinearMap.proj j)

@[simp] theorem ofRealCLM_apply {m : ℕ} (u : U m) (j : Fin m) :
    ofRealCLM m u j = (u j : ℂ) := rfl

@[simp] theorem reCLM_apply {m : ℕ} (z : UC m) (j : Fin m) :
    reCLM m z j = (z j).re := rfl

@[simp] theorem reCLM_ofRealCLM {m : ℕ} (u : U m) :
    reCLM m (ofRealCLM m u) = u := by ext j; simp

theorem norm_ofRealCLM_apply {m : ℕ} (u : U m) : ‖ofRealCLM m u‖ = ‖u‖ := by
  simp only [Pi.norm_def, ofRealCLM_apply, Complex.nnnorm_real]

theorem norm_ofRealCLM_le {m : ℕ} : ‖ofRealCLM m‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u => by
    rw [norm_ofRealCLM_apply, one_mul]

theorem norm_reCLM_le {m : ℕ} : ‖reCLM m‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => by
    rw [one_mul, pi_norm_le_iff_of_nonneg (norm_nonneg z)]
    intro j
    exact (Complex.abs_re_le_norm (z j)).trans (norm_le_pi_norm z j)


theorem mem_ball_ofReal {m : ℕ} {r : ℝ} {u : U m} :
    ofRealCLM m u ∈ ball (0 : UC m) r ↔ u ∈ ball (0 : U m) r := by
  simp only [mem_ball, dist_zero_right, norm_ofRealCLM_apply]

theorem localInverse_contDiffAt_eventually {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    {f : E → F} {f' : E ≃L[ℂ] F} {a : E}
    (hf_ev : ∀ᶠ x in 𝓝 a, ContDiffAt ℂ ∞ f x)
    (hf' : HasFDerivAt f (f' : E →L[ℂ] F) a) :
    ∀ᶠ y in 𝓝 (f a), ContDiffAt ℂ ∞ (hf_ev.self_of_nhds.localInverse hf' (by simp)) y := by
  let e := hf_ev.self_of_nhds.toOpenPartialHomeomorph f hf' (by simp)
  have hsymm_eq : hf_ev.self_of_nhds.localInverse hf' (by simp) = e.symm := rfl
  rw [hsymm_eq]
  have hfa : f a ∈ e.target := hf_ev.self_of_nhds.image_mem_toOpenPartialHomeomorph_target hf' (by simp)
  have hsymm_tendsto : Tendsto e.symm (𝓝 (f a)) (𝓝 a) := by
    have h1 : e.symm (f a) = a := hf_ev.self_of_nhds.localInverse_apply_image hf' (by simp)
    simpa [h1] using (e.continuousOn_symm.continuousAt (e.open_target.mem_nhds hfa)).tendsto
  have hinv_ev : ∀ᶠ x in 𝓝 a, (fderiv ℂ f x).IsInvertible := by
    have hcont : ContinuousAt (fderiv ℂ f) a := ((hf_ev.self_of_nhds.of_le (by simp : (2 : WithTop ℕ∞) ≤ ∞)).fderiv_right (m := (1 : WithTop ℕ∞)) (by norm_num)).continuousAt
    have hinv0 : (fderiv ℂ f a).IsInvertible := by
      rw [hf'.fderiv]; exact ⟨f', rfl⟩
    exact hcont.eventually hinv0.eventually_nhds
  filter_upwards [e.open_target.mem_nhds hfa, hsymm_tendsto.eventually hf_ev,
    hsymm_tendsto.eventually hinv_ev] with y hy hfy hinv
  obtain ⟨L, hL⟩ := hinv
  have hfd : HasFDerivAt f (L : E →L[ℂ] F) (e.symm y) := by
    rw [hL]; exact (hfy.differentiableAt (by simp)).hasFDerivAt
  exact e.contDiffAt_symm hy hfd hfy

def isRealVec {m : ℕ} (z : UC m) : Prop := ∀ j : Fin m, (z j).im = 0

theorem isRealVec_ofRealCLM {m : ℕ} (u : U m) : isRealVec (ofRealCLM m u) :=
  fun _ => Complex.ofReal_im _

theorem isRealVec_eq_ofRealCLM {m : ℕ} {z : UC m} (hz : isRealVec z) :
    z = ofRealCLM m (reCLM m z) := by
  ext j
  exact Complex.ext rfl (hz j)

theorem isClosed_isRealVec (m : ℕ) : IsClosed {z : UC m | isRealVec z} := by
  have heq : {z : UC m | isRealVec z} = ⋂ j : Fin m, (fun z : UC m => (z j).im) ⁻¹' {0} := by
    ext z; simp [isRealVec]
  rw [heq]
  exact isClosed_iInter fun j => isClosed_singleton.preimage
    (Complex.continuous_im.comp (continuous_apply j))

/-- Principal complex square root `exp (log w / 2)`, smooth on `Complex.slitPlane`. -/
def sqrtC (w : ℂ) : ℂ := Complex.exp ((1 / 2 : ℂ) * Complex.log w)

theorem sqrtC_contDiffAt {w : ℂ} (hw : w ∈ Complex.slitPlane) : ContDiffAt ℂ ∞ sqrtC w :=
  Complex.contDiff_exp.contDiffAt.comp w (contDiffAt_const.mul (Complex.contDiffAt_log hw))

theorem sqrtC_ofReal {r : ℝ} (hr : 0 < r) : sqrtC (r : ℂ) = (Real.sqrt r : ℂ) := by
  unfold sqrtC
  rw [← Complex.ofReal_log hr.le, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
      ← Complex.ofReal_mul, ← Complex.ofReal_exp]
  congr 1
  rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hr, mul_comm]

theorem sqrtC_one : sqrtC 1 = 1 := by
  simpa using sqrtC_ofReal one_pos

theorem sqrtC_sq {w : ℂ} (hw : w ∈ Complex.slitPlane) : (sqrtC w) ^ 2 = w := by
  unfold sqrtC
  rw [sq, ← Complex.exp_add]
  have h1 : (1 / 2 : ℂ) * Complex.log w + (1 / 2 : ℂ) * Complex.log w = Complex.log w := by ring
  rw [h1, Complex.exp_log (Complex.slitPlane_ne_zero hw)]

/-- Local holomorphic inverse of `Complex.sin` at `0`. -/
def sinEquiv0 : ℂ ≃L[ℂ] ℂ :=
  ContinuousLinearEquiv.equivOfInverse
    (ContinuousLinearMap.id ℂ ℂ) (ContinuousLinearMap.id ℂ ℂ) (fun _ => rfl) (fun _ => rfl)

theorem hasFDerivAt_sin_zero : HasFDerivAt Complex.sin (sinEquiv0 : ℂ →L[ℂ] ℂ) 0 := by
  have hd := Complex.hasDerivAt_sin 0
  rw [Complex.cos_zero] at hd
  have heq : (sinEquiv0 : ℂ →L[ℂ] ℂ) = ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) 1 := by
    ext; change (1 : ℂ) = (1 : ℂ) • (1 : ℂ); simp
  rw [heq]
  exact hd.hasFDerivAt

theorem contDiffAt_sin_zero : ContDiffAt ℂ ∞ Complex.sin 0 :=
  Complex.contDiff_sin.contDiffAt

def arcsinC : ℂ → ℂ :=
  contDiffAt_sin_zero.localInverse hasFDerivAt_sin_zero (by simp)

theorem arcsinC_zero : arcsinC 0 = 0 := by
  have h := contDiffAt_sin_zero.localInverse_apply_image hasFDerivAt_sin_zero (by simp)
  simpa [arcsinC] using h

theorem arcsinC_contDiffAt : ContDiffAt ℂ ∞ arcsinC 0 := by
  have h := contDiffAt_sin_zero.to_localInverse hasFDerivAt_sin_zero (by simp)
  simpa [arcsinC] using h

theorem arcsinC_left_inv : ∀ᶠ w in 𝓝 (0 : ℂ), arcsinC (Complex.sin w) = w :=
  (contDiffAt_sin_zero.hasStrictFDerivAt' hasFDerivAt_sin_zero (by simp)).eventually_left_inverse

theorem arcsinC_ofReal : ∀ᶠ x : ℝ in 𝓝 0, arcsinC (x : ℂ) = (Real.arcsin x : ℂ) := by
  have ht : Tendsto (fun x : ℝ => (Real.arcsin x : ℂ)) (𝓝 0) (𝓝 0) := by
    have h1 : ContinuousAt (fun x : ℝ => (Real.arcsin x : ℂ)) 0 :=
      Complex.continuous_ofReal.continuousAt.comp Real.continuous_arcsin.continuousAt
    simpa [Real.arcsin_zero] using h1.tendsto
  filter_upwards [ht.eventually arcsinC_left_inv,
    Metric.ball_mem_nhds (0 : ℝ) one_pos] with x hx hball
  have hx1 : -1 ≤ x ∧ x ≤ 1 := by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hball
    exact abs_le.mp hball.le
  have hsin : Complex.sin (Real.arcsin x : ℂ) = (x : ℂ) := by
    rw [← Complex.ofReal_sin, Real.sin_arcsin hx1.1 hx1.2]
  rwa [hsin] at hx

/-- Complexified `swD` and `swCoeff` via `dslope` twice at `0`. -/
def swDC (β : ℝ) (b : Bool) (z : ℂ) : ℂ :=
  if b then (Real.cos β : ℂ) * ((Real.cos β : ℂ) - Complex.cos ((β : ℂ) + 2 * z)) -
    z * Complex.sin (2 * (β : ℂ) + 2 * z)
  else (Real.cos β : ℂ) ^ 2 * (Complex.cos (2 * z) - 1) + z * Complex.sin (2 * z)

theorem swDC_ofReal (β : ℝ) (b : Bool) (x : ℝ) : swDC β b (x : ℂ) = (swD β b x : ℂ) := by
  unfold swDC swD
  cases b <;> simp only [↓reduceIte, Bool.false_eq_true] <;> push_cast <;> rfl

theorem swDC_contDiff (β : ℝ) (b : Bool) : ContDiff ℂ ∞ (swDC β b) := by
  unfold swDC
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have h1 : ContDiff ℂ ∞ (fun z : ℂ => Complex.cos (2 * z)) :=
      Complex.contDiff_cos.comp (contDiff_const.mul contDiff_id)
    have h2 : ContDiff ℂ ∞ (fun z : ℂ => Complex.sin (2 * z)) :=
      Complex.contDiff_sin.comp (contDiff_const.mul contDiff_id)
    exact (contDiff_const.mul (h1.sub contDiff_const)).add (contDiff_id.mul h2)
  · simp only [↓reduceIte]
    have h1 : ContDiff ℂ ∞ (fun z : ℂ => Complex.cos ((β : ℂ) + 2 * z)) :=
      Complex.contDiff_cos.comp (contDiff_const.add (contDiff_const.mul contDiff_id))
    have h2 : ContDiff ℂ ∞ (fun z : ℂ => Complex.sin (2 * (β : ℂ) + 2 * z)) :=
      Complex.contDiff_sin.comp (contDiff_const.add (contDiff_const.mul contDiff_id))
    exact (contDiff_const.mul (contDiff_const.sub h1)).sub (contDiff_id.mul h2)

def swHauxC (β : ℝ) (b : Bool) (w : ℂ) : ℂ := swDC β b (arcsinC w / 2)

theorem swHauxC_contDiffAt (β : ℝ) (b : Bool) : ContDiffAt ℂ ∞ (swHauxC β b) 0 :=
  (swDC_contDiff β b).contDiffAt.comp 0 (arcsinC_contDiffAt.div_const 2)

theorem swHauxC_ofReal (β : ℝ) (b : Bool) :
    ∀ᶠ x : ℝ in 𝓝 0, swHauxC β b (x : ℂ) = (swD β b (Real.arcsin x / 2) : ℂ) := by
  filter_upwards [arcsinC_ofReal] with x hx
  unfold swHauxC
  rw [hx, show (Real.arcsin x : ℂ) / 2 = ((Real.arcsin x / 2 : ℝ) : ℂ) by push_cast; rfl,
      swDC_ofReal]

theorem swHauxC_zero (β : ℝ) (b : Bool) : swHauxC β b 0 = 0 := by
  unfold swHauxC
  rw [arcsinC_zero, zero_div]
  have := swDC_ofReal β b 0
  rw [Complex.ofReal_zero] at this
  rw [this]
  cases b <;> simp [swD]

def swCoeffC (β : ℝ) (b : Bool) (w : ℂ) : ℂ := dslope (dslope (swHauxC β b) 0) 0 w

theorem swCoeffC_contDiffAt_eventually (β : ℝ) (b : Bool) :
    ∀ᶠ w in 𝓝 (0 : ℂ), ContDiffAt ℂ ∞ (swCoeffC β b) w := by
  have hd_nhds : ∀ᶠ w in 𝓝 (0 : ℂ), DifferentiableAt ℂ (swHauxC β b) w :=
    (((swHauxC_contDiffAt β b).of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).eventually (by simp)).mono
      fun _ h => h.differentiableAt one_ne_zero
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp hd_nhds
  have hd0 : DifferentiableOn ℂ (swHauxC β b) (ball 0 r) := fun w hw =>
    (hball hw).differentiableWithinAt
  have hd1 : DifferentiableOn ℂ (dslope (swHauxC β b) 0) (ball 0 r) :=
    (Complex.differentiableOn_dslope (ball_mem_nhds 0 hr)).mpr hd0
  have hd2 : DifferentiableOn ℂ (swCoeffC β b) (ball 0 r) :=
    (Complex.differentiableOn_dslope (ball_mem_nhds 0 hr)).mpr hd1
  have hcd : ContDiffOn ℂ ∞ (swCoeffC β b) (ball 0 r) := hd2.contDiffOn isOpen_ball
  filter_upwards [ball_mem_nhds (0 : ℂ) hr] with w hw
  exact hcd.contDiffAt (isOpen_ball.mem_nhds hw)

theorem swCoeffC_contDiffAt (β : ℝ) (b : Bool) : ContDiffAt ℂ ∞ (swCoeffC β b) 0 :=
  (swCoeffC_contDiffAt_eventually β b).self_of_nhds

theorem swHauxC_deriv_zero {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < Real.pi / 2) (b : Bool) :
    deriv (swHauxC β b) 0 = 0 := by
  have hda : HasDerivAt (swHauxC β b) (deriv (swHauxC β b) 0) 0 :=
    ((swHauxC_contDiffAt β b).differentiableAt (by simp)).hasDerivAt
  have hreal_fd : HasFDerivAt (fun x : ℝ => swHauxC β b (x : ℂ))
      (((ContinuousLinearMap.toSpanSingleton ℂ (deriv (swHauxC β b) 0)).restrictScalars ℝ).comp
        Complex.ofRealCLM) 0 := by
    have hda0 : HasFDerivAt (swHauxC β b)
        ((ContinuousLinearMap.toSpanSingleton ℂ (deriv (swHauxC β b) 0)).restrictScalars ℝ)
        (Complex.ofRealCLM (0 : ℝ)) := by
      rw [map_zero]; exact hda.hasFDerivAt.restrictScalars ℝ
    exact hda0.comp (0 : ℝ) (Complex.ofRealCLM.hasFDerivAt (x := (0 : ℝ)))
  have hzero_R : HasDerivAt (fun x : ℝ => x ^ 2 * swCoeff β hβ0 hβ1 b x) 0 0 := by
    have hsq : HasDerivAt (fun x : ℝ => x ^ 2) 0 0 := by
      simpa using (hasDerivAt_id' (0 : ℝ)).fun_pow 2
    have hc : DifferentiableAt ℝ (swCoeff β hβ0 hβ1 b) 0 :=
      (swCoeff_law β hβ0 hβ1 b).self_of_nhds.1.differentiableAt (by simp)
    simpa using hsq.fun_mul hc.hasDerivAt
  have hzero_fd : HasFDerivAt (fun x : ℝ => ((x ^ 2 * swCoeff β hβ0 hβ1 b x : ℝ) : ℂ)) (0 : ℝ →L[ℝ] ℂ) 0 := by
    have hcomp : HasFDerivAt (fun x : ℝ => ((x ^ 2 * swCoeff β hβ0 hβ1 b x : ℝ) : ℂ))
        (Complex.ofRealCLM.comp (ContinuousLinearMap.toSpanSingleton ℝ (0 : ℝ))) 0 :=
      Complex.ofRealCLM.hasFDerivAt.comp (0 : ℝ) hzero_R.hasFDerivAt
    have h0 : Complex.ofRealCLM.comp (ContinuousLinearMap.toSpanSingleton ℝ (0 : ℝ)) = (0 : ℝ →L[ℝ] ℂ) := by
      ext; simp
    rw [h0] at hcomp
    exact hcomp
  have heq : (fun x : ℝ => swHauxC β b (x : ℂ)) =ᶠ[𝓝 0]
      (fun x : ℝ => ((x ^ 2 * swCoeff β hβ0 hβ1 b x : ℝ) : ℂ)) := by
    filter_upwards [swHauxC_ofReal β b, swCoeff_law β hβ0 hβ1 b] with x hx hl
    rw [hx, hl.2]
  have hfd_eq := hreal_fd.unique (hzero_fd.congr_of_eventuallyEq heq)
  have h1 := DFunLike.congr_fun hfd_eq (1 : ℝ)
  simpa using h1

theorem swCoeffC_ofReal {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < Real.pi / 2) (b : Bool) :
    ∀ᶠ x : ℝ in 𝓝 0, swCoeffC β b (x : ℂ) = (swCoeff β hβ0 hβ1 b x : ℂ) := by
  have hd0 : swHauxC β b 0 = 0 := swHauxC_zero β b
  have hd1 : dslope (swHauxC β b) 0 0 = 0 := by
    rw [dslope_same, swHauxC_deriv_zero hβ0 hβ1 b]
  have hne_eq : ∀ᶠ x : ℝ in 𝓝 0, x ≠ 0 → swCoeffC β b (x : ℂ) = (swCoeff β hβ0 hβ1 b x : ℂ) := by
    filter_upwards [swHauxC_ofReal β b, swCoeff_law β hβ0 hβ1 b] with x hx hl hne
    have hxc : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hne
    have hmul : (x : ℂ) ^ 2 * swCoeffC β b (x : ℂ) = swHauxC β b (x : ℂ) := by
      unfold swCoeffC
      have h2 : ((x : ℂ) - 0) • dslope (dslope (swHauxC β b) 0) 0 (x : ℂ) =
          dslope (swHauxC β b) 0 (x : ℂ) - dslope (swHauxC β b) 0 0 :=
        sub_smul_dslope (dslope (swHauxC β b) 0) 0 (x : ℂ)
      have h1 : ((x : ℂ) - 0) • dslope (swHauxC β b) 0 (x : ℂ) =
          swHauxC β b (x : ℂ) - swHauxC β b 0 :=
        sub_smul_dslope (swHauxC β b) 0 (x : ℂ)
      rw [sub_zero, hd1, sub_zero, smul_eq_mul] at h2
      rw [sub_zero, hd0, sub_zero, smul_eq_mul] at h1
      calc (x : ℂ) ^ 2 * dslope (dslope (swHauxC β b) 0) 0 (x : ℂ)
          = (x : ℂ) * ((x : ℂ) * dslope (dslope (swHauxC β b) 0) 0 (x : ℂ)) := by ring
        _ = (x : ℂ) * dslope (swHauxC β b) 0 (x : ℂ) := by rw [h2]
        _ = swHauxC β b (x : ℂ) := h1
    rw [hx, hl.2] at hmul
    push_cast at hmul
    exact mul_left_cancel₀ (pow_ne_zero 2 hxc) hmul
  have hcL : ContinuousAt (fun x : ℝ => swCoeffC β b (x : ℂ)) 0 :=
    ((swCoeffC_contDiffAt β b).continuousAt).comp_of_eq Complex.continuous_ofReal.continuousAt Complex.ofReal_zero
  have hcR : ContinuousAt (fun x : ℝ => (swCoeff β hβ0 hβ1 b x : ℂ)) 0 :=
    Complex.continuous_ofReal.continuousAt.comp
      ((swCoeff_law β hβ0 hβ1 b).self_of_nhds.1.continuousAt)
  have hat0 : swCoeffC β b 0 = (swCoeff β hβ0 hβ1 b 0 : ℂ) := by
    have hseq : Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
    have hL : Tendsto (fun n : ℕ => swCoeffC β b ((((n + 1 : ℕ) : ℝ)⁻¹ : ℝ) : ℂ)) atTop
        (𝓝 (swCoeffC β b 0)) := by
      have h := hcL.tendsto.comp hseq
      rw [Complex.ofReal_zero] at h
      exact h
    have hR : Tendsto (fun n : ℕ => (swCoeff β hβ0 hβ1 b (((n + 1 : ℕ) : ℝ)⁻¹) : ℂ)) atTop
        (𝓝 (swCoeff β hβ0 hβ1 b 0 : ℂ)) := hcR.tendsto.comp hseq
    have hev : (fun n : ℕ => swCoeffC β b ((((n + 1 : ℕ) : ℝ)⁻¹ : ℝ) : ℂ)) =ᶠ[atTop]
        (fun n : ℕ => (swCoeff β hβ0 hβ1 b (((n + 1 : ℕ) : ℝ)⁻¹) : ℂ)) := by
      filter_upwards [hseq.eventually hne_eq] with n hn
      exact hn (inv_ne_zero (by positivity))
    exact tendsto_nhds_unique (hL.congr' hev) hR
  filter_upwards [hne_eq] with x hx
  by_cases h0 : x = 0
  · subst h0; simpa using hat0
  · exact hx h0

/-! ### 2. Complexified `swScaleC`, `fC`, and Local Inverse `gC` -/

section FlowBuild

variable {m : ℕ} [NeZero m]

def rhoC (i : Fin m) (z : UC m) : ℂ :=
  sqrtC (1 - ∑ j ∈ Finset.univ.erase i, (z j) ^ 2)

def ratioC (i : Fin m) (z : UC m) : ℂ := z i / rhoC i z

def swTransferC (β : ℝ) (i : Fin m) (z : UC m) : ℂ :=
  ((2 * swCentral β m : ℝ) : ℂ) * ∑ j ∈ Finset.univ.erase i, 1 / (1 + rhoC j z)

def swFactorC (β : ℝ) (i : Fin m) (b : Bool) (z : UC m) : ℂ :=
  swCoeffC β b (ratioC i z) / rhoC i z - (if b then swTransferC β i z else 0)

def swGainC (β : ℝ) (i : Fin m) (b : Bool) (z : UC m) : ℂ :=
  swFactorC β i b z / (swCentral β m : ℂ)

def swRemainingC (β : ℝ) (i : Fin m) (b : Bool) (z : UC m) : ℂ :=
  rhoC i z - (z i) ^ 2 * swGainC β i b z

def swScaleSqC (β : ℝ) (i : Fin m) (b : Bool) (z : UC m) : ℂ :=
  swGainC β i b z * (rhoC i z + swRemainingC β i b z)

def swScaleC (β : ℝ) (i : Fin m) (b : Bool) (z : UC m) : ℂ :=
  sqrtC (swScaleSqC β i b z)

omit [NeZero m] in
@[simp] theorem rhoC_zero (i : Fin m) : rhoC i (0 : UC m) = 1 := by
  simp [rhoC, sqrtC_one]

omit [NeZero m] in
@[simp] theorem ratioC_zero (i : Fin m) : ratioC i (0 : UC m) = 0 := by
  simp [ratioC]

omit [NeZero m] in
theorem rhoC_contDiffAt_eventually (i : Fin m) :
    ∀ᶠ z in 𝓝 (0 : UC m), ContDiffAt ℂ ∞ (rhoC i) z ∧ rhoC i z ≠ 0 ∧ (1 + rhoC i z) ≠ 0 := by
  have hsum : ContDiff ℂ ∞ (fun z : UC m => 1 - ∑ j ∈ Finset.univ.erase i, (z j) ^ 2) := by
    apply contDiff_const.sub
    exact ContDiff.sum fun j _ =>
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin m => ℂ) j).contDiff).pow 2
  have hval : (1 - ∑ j ∈ Finset.univ.erase i, ((0 : UC m) j) ^ 2 : ℂ) = 1 := by simp
  have hslit_ev : ∀ᶠ z in 𝓝 (0 : UC m), (1 - ∑ j ∈ Finset.univ.erase i, (z j) ^ 2 : ℂ) ∈ Complex.slitPlane :=
    hsum.continuous.continuousAt.eventually (Complex.isOpen_slitPlane.mem_nhds (by dsimp only; rw [hval]; exact Or.inl zero_lt_one))
  have hcont0 : ContinuousAt (rhoC i) (0 : UC m) :=
    ((sqrtC_contDiffAt (by rw [hval]; exact Or.inl zero_lt_one)).comp (0 : UC m) hsum.contDiffAt).continuousAt
  have hne0 : ∀ᶠ z in 𝓝 (0 : UC m), rhoC i z ≠ 0 :=
    hcont0.eventually_ne (by rw [rhoC_zero]; exact one_ne_zero)
  have hne1 : ∀ᶠ z in 𝓝 (0 : UC m), 1 + rhoC i z ≠ 0 :=
    (continuousAt_const.add hcont0).eventually_ne (by show 1 + rhoC i 0 ≠ 0; rw [rhoC_zero]; norm_num)
  filter_upwards [hslit_ev, hne0, hne1] with z hs h0 h1
  exact ⟨(sqrtC_contDiffAt hs).comp z hsum.contDiffAt, h0, h1⟩

omit [NeZero m] in
theorem rhoC_contDiffAt (i : Fin m) : ContDiffAt ℂ ∞ (rhoC i) (0 : UC m) :=
  (rhoC_contDiffAt_eventually i).self_of_nhds.1

omit [NeZero m] in
theorem rhoC_ofReal (i : Fin m) :
    ∀ᶠ u : U m in 𝓝 0, rhoC i (ofRealCLM m u) = (rho i u : ℂ) := by
  filter_upwards [rho_near i] with u hu
  unfold rhoC
  have hsq : 1 - ∑ j ∈ Finset.univ.erase i, (u j) ^ 2 = (rho i u) ^ 2 := by
    have h1 := hu.2.2
    unfold passive at h1
    linarith
  have hcast : (1 - ∑ j ∈ Finset.univ.erase i, (ofRealCLM m u j) ^ 2 : ℂ) =
      (((rho i u) ^ 2 : ℝ) : ℂ) := by
    rw [← hsq]; push_cast; rfl
  rw [hcast, sqrtC_ofReal (sq_pos_of_pos hu.2.1), Real.sqrt_sq hu.2.1.le]

omit [NeZero m] in
theorem swScaleC_ofReal_and_smooth {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < Real.pi / 2)
    (i : Fin m) (b : Bool) :
    (∀ᶠ z in 𝓝 (0 : UC m), ContDiffAt ℂ ∞ (swScaleC β i b) z) ∧
    swScaleC β i b 0 = (swScale β hβ0 hβ1 i b 0 : ℂ) ∧
    (∀ᶠ u : U m in 𝓝 0, swScaleC β i b (ofRealCLM m u) = (swScale β hβ0 hβ1 i b u : ℂ)) := by
  have hrho_all_ev : ∀ᶠ z in 𝓝 (0 : UC m), ∀ j : Fin m, ContDiffAt ℂ ∞ (rhoC j) z ∧ rhoC j z ≠ 0 ∧ 1 + rhoC j z ≠ 0 :=
    eventually_all.mpr fun j => rhoC_contDiffAt_eventually j
  have hrat_cd_ev : ∀ᶠ z in 𝓝 (0 : UC m), ContDiffAt ℂ ∞ (ratioC i) z :=
    hrho_all_ev.mono fun z hz =>
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin m => ℂ) i).contDiff.contDiffAt).div (hz i).1 (hz i).2.1
  have hrat_t : Tendsto (ratioC i) (𝓝 (0 : UC m)) (𝓝 0) := by
    simpa [ratioC_zero] using hrat_cd_ev.self_of_nhds.continuousAt.tendsto
  have htr_cd_ev : ∀ᶠ z in 𝓝 (0 : UC m), ContDiffAt ℂ ∞ (swTransferC β i) z :=
    hrho_all_ev.mono fun z hz =>
      contDiffAt_const.mul (ContDiffAt.sum fun j _ => contDiffAt_const.div (contDiffAt_const.add (hz j).1) (hz j).2.2)
  have hfac_cd_ev : ∀ᶠ z in 𝓝 (0 : UC m), ContDiffAt ℂ ∞ (swFactorC β i b) z := by
    filter_upwards [hrho_all_ev, hrat_cd_ev, hrat_t.eventually (swCoeffC_contDiffAt_eventually β b), htr_cd_ev]
      with z hz hrat hc htr
    have h2 : ContDiffAt ℂ ∞ (fun w : UC m => swCoeffC β b (ratioC i w) / rhoC i w) z :=
      (hc.comp z hrat).div (hz i).1 (hz i).2.1
    cases b
    · have heq : swFactorC β i false = fun w => swCoeffC β false (ratioC i w) / rhoC i w := by
        funext w; simp [swFactorC]
      rw [heq]; exact h2
    · exact h2.sub htr
  have hsq_cd_ev : ∀ᶠ z in 𝓝 (0 : UC m), ContDiffAt ℂ ∞ (swScaleSqC β i b) z := by
    filter_upwards [hrho_all_ev, hfac_cd_ev] with z hz hfac
    have hgain : ContDiffAt ℂ ∞ (swGainC β i b) z := hfac.div_const _
    have hrem : ContDiffAt ℂ ∞ (swRemainingC β i b) z :=
      (hz i).1.sub ((((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin m => ℂ) i).contDiff.contDiffAt).pow 2).mul hgain)
    exact hgain.mul ((hz i).1.add hrem)
  have hsq_cd : ContDiffAt ℂ ∞ (swScaleSqC β i b) (0 : UC m) := hsq_cd_ev.self_of_nhds
  have hsq_ofReal : ∀ᶠ u : U m in 𝓝 0,
      swScaleSqC β i b (ofRealCLM m u) = (swScaleSq β hβ0 hβ1 i b u : ℂ) := by
    have hrho_all : ∀ᶠ u : U m in 𝓝 0, ∀ j : Fin m, rhoC j (ofRealCLM m u) = (rho j u : ℂ) :=
      eventually_all.mpr fun j => rhoC_ofReal j
    filter_upwards [hrho_all, (ratio_limit i).eventually (swCoeffC_ofReal hβ0 hβ1 b)] with u hru hcu
    have hrat_eq : ratioC i (ofRealCLM m u) = (ratio i u : ℂ) := by
      unfold ratioC ratio; rw [ofRealCLM_apply, hru i]; push_cast; rfl
    have htr_eq : swTransferC β i (ofRealCLM m u) = (swTransfer β i u : ℂ) := by
      unfold swTransferC swTransfer
      simp_rw [hru]
      push_cast; rfl
    have hfac_eq : swFactorC β i b (ofRealCLM m u) = (swFactor β hβ0 hβ1 i b u : ℂ) := by
      unfold swFactorC swFactor
      rw [hrat_eq, hcu, hru i, htr_eq]
      cases b <;> simp
    have hgain_eq : swGainC β i b (ofRealCLM m u) = (swGain β hβ0 hβ1 i b u : ℂ) := by
      unfold swGainC swGain; rw [hfac_eq]; push_cast; rfl
    have hrem_eq : swRemainingC β i b (ofRealCLM m u) = (swRemaining β hβ0 hβ1 i b u : ℂ) := by
      unfold swRemainingC swRemaining; rw [hru i, ofRealCLM_apply, hgain_eq]; push_cast; rfl
    unfold swScaleSqC swScaleSq
    rw [hgain_eq, hru i, hrem_eq]; push_cast; rfl
  have hsq0 : swScaleSqC β i b 0 = (swScaleSq β hβ0 hβ1 i b 0 : ℂ) := by
    have h0 := hsq_ofReal.self_of_nhds
    simpa [map_zero] using h0
  have hsq0_pos : 0 < swScaleSq β hβ0 hβ1 i b 0 := swScaleSq_pos hβ0 hβ1 i b
  have hsc_cd : ∀ᶠ z in 𝓝 (0 : UC m), ContDiffAt ℂ ∞ (swScaleC β i b) z := by
    have hslit_ev : ∀ᶠ z in 𝓝 (0 : UC m), swScaleSqC β i b z ∈ Complex.slitPlane :=
      hsq_cd.continuousAt.eventually (Complex.isOpen_slitPlane.mem_nhds (by rw [hsq0]; exact Or.inl (by simpa using hsq0_pos)))
    filter_upwards [hsq_cd_ev, hslit_ev] with z hsq hsl
    exact (sqrtC_contDiffAt hsl).comp z hsq
  have hsc0 : swScaleC β i b 0 = (swScale β hβ0 hβ1 i b 0 : ℂ) := by
    unfold swScaleC swScale
    rw [hsq0, sqrtC_ofReal hsq0_pos]
  have hsc_ofReal : ∀ᶠ u : U m in 𝓝 0,
      swScaleC β i b (ofRealCLM m u) = (swScale β hβ0 hβ1 i b u : ℂ) := by
    have hpos : ∀ᶠ u : U m in 𝓝 0, 0 < swScaleSq β hβ0 hβ1 i b u := by
      have hc : ContinuousAt (swScaleSq β hβ0 hβ1 i b) 0 := by
        have hcomp : ContinuousAt (fun u : U m => (swScaleSqC β i b (ofRealCLM m u)).re) 0 :=
          Complex.continuous_re.continuousAt.comp
            (hsq_cd.continuousAt.comp_of_eq (ofRealCLM m).continuous.continuousAt (map_zero _))
        refine hcomp.congr ?_
        filter_upwards [hsq_ofReal] with u hu; rw [hu, Complex.ofReal_re]
      exact hc.eventually (lt_mem_nhds hsq0_pos)
    filter_upwards [hsq_ofReal, hpos] with u hu hp
    unfold swScaleC swScale
    rw [hu, sqrtC_ofReal hp]
  exact ⟨hsc_cd, hsc0, hsc_ofReal⟩

theorem swScale_zero_gt_two {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < Real.pi / 2)
    (i : Fin m) (b : Bool) : 2 < swScale β hβ0 hβ1 i b 0 := by
  have hsin : 0 < Real.sin β := Real.sin_pos_of_pos_of_lt_pi hβ0 (by linarith [Real.pi_pos])
  have hsin2 : 0 < Real.sin β ^ 2 := sq_pos_of_pos hsin
  have hm1 : 0 < (m : ℝ) + 1 := by positivity
  have hc : swCentral β m = Real.sin β ^ 2 / (4 * ((m : ℝ) + 1)) := rfl
  have hcpos : 0 < swCentral β m := swCentral_pos hβ0 hβ1 m
  have hfac_ge : 4 * swCentral β m ≤ swFactor β hβ0 hβ1 i b 0 := by
    rw [swFactor, ratio_zero, swCoeff_zero, rho_zero, div_one, swTransfer_zero, hc]
    have hle : ((m - 1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.sub_le m 1
    have h1 : 1 ≤ (m : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne m)
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte, sub_zero]
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)]
      nlinarith
    · simp only [↓reduceIte]
      have hm_sub : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
        rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr (NeZero.ne m)), Nat.cast_one]
      rw [hm_sub]
      have hlhs : 4 * (Real.sin β ^ 2 / (4 * ((m : ℝ) + 1))) +
          Real.sin β ^ 2 / (4 * ((m : ℝ) + 1)) * ((m : ℝ) - 1) =
          Real.sin β ^ 2 * ((m : ℝ) + 3) / (4 * ((m : ℝ) + 1)) := by ring
      have hgoal : Real.sin β ^ 2 * ((m : ℝ) + 3) / (4 * ((m : ℝ) + 1)) ≤ Real.sin β ^ 2 / 2 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)]
        nlinarith
      linarith
  have hgain_ge : 4 ≤ swGain β hβ0 hβ1 i b 0 := by
    unfold swGain; rwa [le_div_iff₀ hcpos]
  have hsq_ge : 8 ≤ swScaleSq β hβ0 hβ1 i b 0 := by
    rw [swScaleSq, swRemaining_zero, rho_zero]; linarith
  have hgt4 : (4 : ℝ) < swScaleSq β hβ0 hβ1 i b 0 := by linarith
  have h2 : (2 : ℝ) = Real.sqrt 4 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [h2, swScale]
  exact Real.sqrt_lt_sqrt (by norm_num) hgt4


/-! ### 3. Diagonal Complex Linear Equiv and Local Inverse `gC` of `fC` -/

/-- Complex map `fC(z) = update z i (z i * swScaleC β i b z)`. -/
def fC (β : ℝ) (i : Fin m) (b : Bool) (z : UC m) : UC m :=
  Function.update z i (z i * swScaleC β i b z)

/-- Diagonal complex linear equiv scaling coordinate `i` by `a ≠ 0`. -/
def diagCLE (i : Fin m) (a : ℂ) (ha : a ≠ 0) : UC m ≃L[ℂ] UC m :=
  ContinuousLinearEquiv.equivOfInverse
    (ContinuousLinearMap.pi fun j =>
      if j = i then a • ContinuousLinearMap.proj j else ContinuousLinearMap.proj j)
    (ContinuousLinearMap.pi fun j =>
      if j = i then a⁻¹ • ContinuousLinearMap.proj j else ContinuousLinearMap.proj j)
    (fun z => by
      ext j; simp only [ContinuousLinearMap.pi_apply]
      by_cases h : j = i
      · subst h; simp [ha]
      · simp [h])
    (fun z => by
      ext j; simp only [ContinuousLinearMap.pi_apply]
      by_cases h : j = i
      · subst h; simp [ha]
      · simp [h])

omit [NeZero m] in
theorem fC_contDiffAt_eventually {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < Real.pi / 2) (i : Fin m) (b : Bool) :
    ∀ᶠ z in 𝓝 (0 : UC m), ContDiffAt ℂ ∞ (fC β i b) z := by
  filter_upwards [(swScaleC_ofReal_and_smooth hβ0 hβ1 i b).1] with z hsc
  rw [contDiffAt_pi]
  intro j
  by_cases h : j = i
  · subst h
    have heq : (fun w : UC m => fC β j b w j) = fun w => w j * swScaleC β j b w := by
      funext w; simp [fC]
    rw [heq]
    exact ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin m => ℂ) j).contDiff.contDiffAt).mul hsc
  · have heq : (fun w : UC m => fC β i b w j) = fun w => w j := by
      funext w; simp [fC, h]
    rw [heq]
    exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin m => ℂ) j).contDiff.contDiffAt

omit [NeZero m] in
theorem fC_contDiffAt {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < Real.pi / 2) (i : Fin m) (b : Bool) :
    ContDiffAt ℂ ∞ (fC β i b) (0 : UC m) :=
  (fC_contDiffAt_eventually hβ0 hβ1 i b).self_of_nhds

theorem fC_hasFDerivAt_zero {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < Real.pi / 2)
    (i : Fin m) (b : Bool) :
    let a0 : ℂ := (swScale β hβ0 hβ1 i b 0 : ℂ)
    let ha0 : a0 ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith [swScale_zero_gt_two hβ0 hβ1 i b])
    HasFDerivAt (fC β i b) (diagCLE i a0 ha0 : UC m →L[ℂ] UC m) (0 : UC m) := by
  intro a0 ha0
  have hsc := swScaleC_ofReal_and_smooth hβ0 hβ1 i b
  change HasFDerivAt (fC β i b) (ContinuousLinearMap.pi fun j =>
    if j = i then a0 • ContinuousLinearMap.proj j else ContinuousLinearMap.proj j) 0
  rw [hasFDerivAt_pi]
  intro j
  by_cases h : j = i
  · subst h
    have heq : (fun z : UC m => fC β j b z j) = fun z => z j * swScaleC β j b z := by
      funext z; simp [fC]
    rw [heq]
    have h1 : HasFDerivAt (fun z : UC m => z j) (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin m => ℂ) j) 0 :=
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin m => ℂ) j).hasFDerivAt
    have h2 : HasFDerivAt (swScaleC β j b) (fderiv ℂ (swScaleC β j b) 0) 0 :=
      (hsc.1.self_of_nhds.differentiableAt (by simp)).hasFDerivAt
    have hm := h1.mul h2
    simp only [↓reduceIte]
    convert hm using 1
    ext z
    simp [hsc.2.1, a0]
  · have heq : (fun z : UC m => fC β i b z j) = fun z => z j := by
      funext z; simp [fC, h]
    rw [heq]
    simp only [ite_eq_right h]
    exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin m => ℂ) j).hasFDerivAt

/-- Bundled exact 1-parameter `C^∞` fractional flow of `adjust i scR` on a fixed ball,
    together with its complex holomorphic extension. -/
structure ScaleFlowData (i : Fin m) (scR : U m → ℝ) (r_tgt : ℝ) where
  flowC : ℝ → UC m → UC m
  flow : ℝ → U m → U m
  mult : ℝ → U m → ℝ
  δ : ℝ
  hδ_pos : 0 < δ
  hflow_real : ∀ τ ∈ Icc (-1 : ℝ) 1, ∀ u ∈ ball (0 : U m) δ,
    flowC τ (ofRealCLM m u) = ofRealCLM m (flow τ u)
  hflowC_cd : ∀ τ ∈ Icc (-1 : ℝ) 1, ContDiffOn ℂ ∞ (flowC τ) (ball 0 δ)
  hflowC_bd : ∀ τ ∈ Icc (-1 : ℝ) 1, ∀ z ∈ ball (0 : UC m) δ, ‖flowC τ z‖ < r_tgt
  hflow_zero_pt : ∀ τ ∈ Icc (-1 : ℝ) 1, flow τ 0 = 0
  hflowC_zero_pt : ∀ τ ∈ Icc (-1 : ℝ) 1, flowC τ 0 = 0
  hflow_cd : ∀ τ ∈ Icc (-1 : ℝ) 1, ∀ u ∈ ball (0 : U m) δ,
    ContDiffAt ℝ ∞ (fun p : ℝ × U m => flow p.1 p.2) (τ, u)
  hmult_cd : ∀ τ ∈ Icc (-1 : ℝ) 1, ∀ u ∈ ball (0 : U m) δ,
    ContDiffAt ℝ ∞ (fun p : ℝ × U m => mult p.1 p.2) (τ, u)
  hmult_pos : ∀ τ ∈ Icc (-1 : ℝ) 1, ∀ u ∈ ball (0 : U m) δ, 0 < mult τ u
  hflow_adjust : ∀ τ ∈ Icc (-1 : ℝ) 1, ∀ u ∈ ball (0 : U m) δ,
    flow τ u = adjust i (mult τ) u
  hflowC_pass : ∀ τ ∈ Icc (-1 : ℝ) 1, ∀ z ∈ ball (0 : UC m) δ, ∀ j ≠ i,
    flowC τ z j = z j
  hflow_0 : ∀ u ∈ ball (0 : U m) δ, flow 0 u = u
  hflowC_0 : ∀ z ∈ ball (0 : UC m) δ, flowC 0 z = z
  hflow_1 : ∀ u ∈ ball (0 : U m) δ, flow 1 u = adjust i scR u
  hflowC_add : ∀ τ₁ ∈ Icc (-1 : ℝ) 1, ∀ τ₂ ∈ Icc (-1 : ℝ) 1, τ₁ + τ₂ ∈ Icc (-1 : ℝ) 1 →
    ∀ z ∈ ball (0 : UC m) δ, flowC τ₁ (flowC τ₂ z) = flowC (τ₁ + τ₂) z
  hflow_add : ∀ τ₁ ∈ Icc (-1 : ℝ) 1, ∀ τ₂ ∈ Icc (-1 : ℝ) 1, τ₁ + τ₂ ∈ Icc (-1 : ℝ) 1 →
    ∀ u ∈ ball (0 : U m) δ, flow τ₁ (flow τ₂ u) = flow (τ₁ + τ₂) u

omit [NeZero m] in
/-- Construct `ScaleFlowData` via complex Koenigs linearization `S_C = ∑ log(q_C ∘ g_C^[n])`
    for ANY holomorphic scale function `scC` extending `scR` with `scR 0 > 2`. -/
theorem exists_scaleFlowData (i : Fin m) (scR : U m → ℝ) (scC : UC m → ℂ)
    (hsc_cd : ∀ᶠ z in 𝓝 (0 : UC m), ContDiffAt ℂ ∞ scC z)
    (hsc_0 : scC 0 = (scR 0 : ℂ))
    (hsc_real : ∀ᶠ u : U m in 𝓝 0, scC (ofRealCLM m u) = (scR u : ℂ))
    (hscR_cd : ∀ᶠ u : U m in 𝓝 0, ContDiffAt ℝ ∞ scR u)
    (ha0_gt2 : 2 < scR 0)
    {r_tgt : ℝ} (hr_tgt : 0 < r_tgt) :
    Nonempty (ScaleFlowData (m := m) i scR r_tgt) := by
  classical
  have : NeZero m := ⟨fun h => by subst h; exact Fin.elim0 i⟩
  have hsc : (∀ᶠ z in 𝓝 (0 : UC m), ContDiffAt ℂ ∞ scC z) ∧
      scC 0 = (scR 0 : ℂ) ∧
      (∀ᶠ u : U m in 𝓝 0, scC (ofRealCLM m u) = (scR u : ℂ)) := ⟨hsc_cd, hsc_0, hsc_real⟩
  let a0 : ℂ := (scR 0 : ℂ)
  have ha0_ne : a0 ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
  let fC_fn : UC m → UC m := fun z => Function.update z i (z i * scC z)
  have hfC_ev : ∀ᶠ z in 𝓝 (0 : UC m), ContDiffAt ℂ ∞ fC_fn z := by
    filter_upwards [hsc.1] with z hscz
    rw [contDiffAt_pi]
    intro j
    by_cases h : j = i
    · subst h
      have heq : (fun w : UC m => fC_fn w j) = fun w => w j * scC w := by
        funext w; simp [fC_fn]
      rw [heq]
      exact ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin m => ℂ) j).contDiff.contDiffAt).mul hscz
    · have heq : (fun w : UC m => fC_fn w j) = fun w => w j := by
        funext w; simp [fC_fn, h]
      rw [heq]
      exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin m => ℂ) j).contDiff.contDiffAt
  have hfC_cd : ContDiffAt ℂ ∞ fC_fn 0 := hfC_ev.self_of_nhds
  have hfC_hfd : HasFDerivAt fC_fn (diagCLE i a0 ha0_ne : UC m →L[ℂ] UC m) 0 := by
    change HasFDerivAt fC_fn (ContinuousLinearMap.pi fun j =>
      if j = i then a0 • ContinuousLinearMap.proj j else ContinuousLinearMap.proj j) 0
    rw [hasFDerivAt_pi]
    intro j
    by_cases h : j = i
    · subst h
      have heq : (fun z : UC m => fC_fn z j) = fun z => z j * scC z := by
        funext z; simp [fC_fn]
      rw [heq]
      have h1 : HasFDerivAt (fun z : UC m => z j) (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin m => ℂ) j) 0 :=
        (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin m => ℂ) j).hasFDerivAt
      have h2 : HasFDerivAt scC (fderiv ℂ scC 0) 0 :=
        (hsc.1.self_of_nhds.differentiableAt (by simp)).hasFDerivAt
      have hm := h1.mul h2
      simp only [↓reduceIte]
      convert hm using 1
      ext z
      simp [hsc.2.1, a0]
    · have heq : (fun z : UC m => fC_fn z j) = fun z => z j := by
        funext z; simp [fC_fn, h]
      rw [heq]
      simp only [ite_eq_right h]
      exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin m => ℂ) j).hasFDerivAt
  have hfC_zero : fC_fn 0 = 0 := by ext j; by_cases h : j = i <;> simp [fC_fn, h]
  let gC : UC m → UC m := hfC_cd.localInverse hfC_hfd (by simp)
  have hgC_zero : gC 0 = 0 := by
    have h := hfC_cd.localInverse_apply_image hfC_hfd (by simp)
    simpa [gC, hfC_zero] using h
  have hgC_ev : ∀ᶠ z in 𝓝 (0 : UC m), ContDiffAt ℂ ∞ gC z := by
    have h := localInverse_contDiffAt_eventually hfC_ev hfC_hfd
    simpa only [hfC_zero] using h
  have hgC_cd : ContDiffAt ℂ ∞ gC 0 := hgC_ev.self_of_nhds
  have hgC_left : ∀ᶠ z in 𝓝 (0 : UC m), gC (fC_fn z) = z :=
    (hfC_cd.hasStrictFDerivAt' hfC_hfd (by simp)).eventually_left_inverse
  have hgC_right : ∀ᶠ z in 𝓝 (0 : UC m), fC_fn (gC z) = z := by
    have h := (hfC_cd.hasStrictFDerivAt' hfC_hfd (by simp)).eventually_right_inverse
    rw [hfC_zero] at h
    exact h
  -- Zero-slice projection `proj0 z = update z i 0` (continuous ℂ-linear map, norm ≤ 1)
  let proj0 : UC m →L[ℂ] UC m :=
    ContinuousLinearMap.pi fun j => if j = i then 0 else ContinuousLinearMap.proj j
  have hproj0_eq (z : UC m) : proj0 z = Function.update z i 0 := by
    ext j; by_cases h : j = i <;> simp [proj0, h]
  have hproj0_norm (z : UC m) : ‖proj0 z‖ ≤ ‖z‖ := by
    rw [pi_norm_le_iff_of_nonneg (norm_nonneg z)]
    intro j
    by_cases h : j = i
    · simp [proj0, h]
    · simp only [proj0, ContinuousLinearMap.pi_apply, ite_eq_right h, ContinuousLinearMap.proj_apply]
      exact norm_le_pi_norm z j
  let aC : UC m → ℂ := fun z => scC (proj0 z)
  have hproj0_t : Tendsto proj0 (𝓝 (0 : UC m)) (𝓝 0) := by
    simpa only [map_zero] using (proj0.continuous.continuousAt (x := (0 : UC m))).tendsto
  have haC_ev : ∀ᶠ z in 𝓝 (0 : UC m), ContDiffAt ℂ ∞ aC z :=
    (hproj0_t.eventually hsc.1).mono fun z hz => hz.comp z proj0.contDiff.contDiffAt
  have haC_cd : ContDiffAt ℂ ∞ aC 0 := haC_ev.self_of_nhds
  have haC_zero : aC 0 = a0 := by simp [aC, hsc.2.1, a0]
  let qC : UC m → ℂ := fun z => aC z / scC (gC z)
  have hgC_t : Tendsto gC (𝓝 (0 : UC m)) (𝓝 0) := by
    simpa [hgC_zero] using hgC_cd.continuousAt.tendsto
  have hsc_gC_ev : ∀ᶠ z in 𝓝 (0 : UC m), ContDiffAt ℂ ∞ (fun w => scC (gC w)) z := by
    filter_upwards [hgC_ev, hgC_t.eventually hsc.1] with z hgz hscz
    exact hscz.comp z hgz
  have hsc_gC_cd : ContDiffAt ℂ ∞ (fun z => scC (gC z)) 0 := hsc_gC_ev.self_of_nhds
  have hqC_ev : ∀ᶠ z in 𝓝 (0 : UC m), ContDiffAt ℂ ∞ qC z := by
    have hne : ∀ᶠ z in 𝓝 (0 : UC m), scC (gC z) ≠ 0 :=
      hsc_gC_cd.continuousAt.eventually_ne (by rw [hgC_zero, hsc.2.1]; exact ha0_ne)
    filter_upwards [haC_ev, hsc_gC_ev, hne] with z ha hb hc
    exact ha.div hb hc
  have hqC_cd : ContDiffAt ℂ ∞ qC 0 := hqC_ev.self_of_nhds
  -- Real inverse `gR` of `swTarget` near `0` so `gC` preserves real vectors
  have htarget_reg : Regular (adjust i scR) :=
    adjust_regular i hscR_cd (by linarith)
  obtain ⟨gR, hgR_reg, hgR_left, hgR_right⟩ := htarget_reg.inverse
  -- Choose `R1 > 0` where all local properties of `swScaleC, gC, aC, qC` hold
  have hR1_ev : ∀ᶠ z in 𝓝 (0 : UC m),
      ContDiffAt ℂ ∞ (scC) z ∧
      ContDiffAt ℂ ∞ gC z ∧
      ContDiffAt ℂ ∞ aC z ∧
      ContDiffAt ℂ ∞ qC z ∧
      fC_fn (gC z) = z ∧
      gC (fC_fn z) = z ∧
      (3 / 2 : ℝ) ≤ ‖scC (gC z)‖ ∧
      aC z ∈ Complex.slitPlane ∧
      (3 / 2 : ℝ) < (aC z).re ∧
      ‖fderiv ℂ qC z‖ ≤ ‖fderiv ℂ qC 0‖ + 1 := by
    have hnorm_sc0 : (3 / 2 : ℝ) < ‖scC (gC 0)‖ := by
      rw [hgC_zero, hsc.2.1, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      linarith
    have hre_a0 : (3 / 2 : ℝ) < (aC 0).re := by
      rw [haC_zero]; simp only [a0, Complex.ofReal_re]; linarith
    have hfd_q_cont : ContinuousAt (fderiv ℂ qC) 0 :=
      ((hqC_cd.of_le (by simp : (2 : WithTop ℕ∞) ≤ ∞)).fderiv_right (m := (1 : WithTop ℕ∞)) (by norm_num)).continuousAt
    filter_upwards [hsc.1, hgC_ev, haC_ev, hqC_ev, hgC_right, hgC_left,
      hsc_gC_cd.continuousAt.norm.eventually (lt_mem_nhds hnorm_sc0),
      (Complex.continuous_re.continuousAt.comp haC_cd.continuousAt).eventually (lt_mem_nhds hre_a0),
      hfd_q_cont.norm.eventually (gt_mem_nhds (lt_add_one ‖fderiv ℂ qC 0‖))]
      with z h1 h2 h3 h4 h5 h6 h7 h8 h9
    exact ⟨h1, h2, h3, h4, h5, h6, h7.le, Or.inl (by dsimp only [Function.comp_apply] at h8; linarith), h8, h9.le⟩
  obtain ⟨R1, hR1_pos, hR1⟩ := Metric.eventually_nhds_iff.mp hR1_ev
  -- Also ensure `swTarget` and `gR` match `fC_fn` and `gC` on real `ball 0 R_real`
  have hreal_ev : ∀ᶠ u in 𝓝 (0 : U m),
      scC (ofRealCLM m u) = (scR u : ℂ) ∧
      adjust i scR (gR u) = u ∧
      gR (adjust i scR u) = u ∧
      0 < scR u := by
    have hsc_pos : ∀ᶠ u in 𝓝 (0 : U m), 0 < scR u := by
      have hre : ContinuousAt (fun u : U m => (scC (ofRealCLM m u)).re) 0 :=
        Complex.continuous_re.continuousAt.comp (hsc.1.self_of_nhds.continuousAt.comp_of_eq (ofRealCLM m).continuous.continuousAt (map_zero _))
      have hre_pos : ∀ᶠ u in 𝓝 (0 : U m), 0 < (scC (ofRealCLM m u)).re :=
        hre.eventually (lt_mem_nhds (by dsimp only; rw [map_zero, hsc.2.1, Complex.ofReal_re]; linarith))
      filter_upwards [hsc.2.2, hre_pos] with u hu hp
      rwa [hu, Complex.ofReal_re] at hp
    filter_upwards [hsc.2.2, hgR_right, hgR_left, hsc_pos] with u h1 h2 h3 h4
    exact ⟨h1, h2, h3, h4⟩
  obtain ⟨R_real, hR_real_pos, hR_real⟩ := Metric.eventually_nhds_iff.mp hreal_ev
  have hgR_small_ev : ∀ᶠ u in 𝓝 (0 : U m), ‖gR u‖ < min R1 R_real := by
    have ht : Tendsto (fun u => ‖gR u‖) (𝓝 0) (𝓝 0) := by
      simpa [hgR_reg.zero] using hgR_reg.smooth.self_of_nhds.continuousAt.norm.tendsto
    exact ht.eventually (gt_mem_nhds (lt_min hR1_pos hR_real_pos))
  obtain ⟨R_gR, hR_gR_pos, hR_gR⟩ := Metric.eventually_nhds_iff.mp hgR_small_ev
  -- Pick `R2 ≤ min (min R1 R_real) R_gR` so `Mq * R2 ≤ 1 / 4`
  let Mq : ℝ := ‖fderiv ℂ qC 0‖ + 1
  have hMq_pos : 0 < Mq := by dsimp only [Mq]; positivity
  let R2 : ℝ := min (min (min R1 R_real) R_gR) (1 / (4 * Mq))
  have hR2_pos : 0 < R2 := by dsimp only [R2]; positivity
  have hR2_le_R1 : R2 ≤ R1 := ((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_left _ _)
  have hR2_le_Rr : R2 ≤ R_real := ((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_right _ _)
  have hR2_le_RgR : R2 ≤ R_gR := (min_le_left _ _).trans (min_le_right _ _)
  have hMqR2 : Mq * R2 ≤ 1 / 4 := by
    have hle : R2 ≤ 1 / (4 * Mq) := min_le_right _ _
    calc Mq * R2 ≤ Mq * (1 / (4 * Mq)) := mul_le_mul_of_nonneg_left hle hMq_pos.le
      _ = 1 / 4 := by field_simp [hMq_pos.ne']
  -- Key properties of `gC` on `ball 0 R1` and `ball 0 R2`
  have hgC_pass : ∀ z ∈ ball (0 : UC m) R1, ∀ j ≠ i, gC z j = z j := by
    intro z hz j hj
    have hfg := (hR1 hz).2.2.2.2.1
    have := congrFun hfg j
    simpa [fC_fn, hj] using this
  have hgC_coord : ∀ z ∈ ball (0 : UC m) R1, gC z i = z i / scC (gC z) := by
    intro z hz
    have hfg := (hR1 hz).2.2.2.2.1
    have hsc_ne : scC (gC z) ≠ 0 := by
      intro h0
      have hge := (hR1 hz).2.2.2.2.2.2.1
      rw [h0, norm_zero] at hge; linarith
    have hi := congrFun hfg i
    simp only [fC_fn, Function.update_self] at hi
    exact eq_div_of_mul_eq hsc_ne hi
  have hgC_contract : ∀ z ∈ ball (0 : UC m) R1, ‖gC z i‖ ≤ (2 / 3 : ℝ) * ‖z i‖ := by
    intro z hz
    rw [hgC_coord z hz, norm_div]
    have hge := (hR1 hz).2.2.2.2.2.2.1
    rw [div_le_iff₀ (by linarith)]
    nlinarith [norm_nonneg (z i)]
  have hgC_maps : ∀ {r : ℝ}, r ≤ R1 → ∀ z ∈ ball (0 : UC m) r, gC z ∈ ball (0 : UC m) r := by
    intro r hr z hz
    have hz1 : z ∈ ball (0 : UC m) R1 := ball_subset_ball hr hz
    rw [mem_ball, dist_zero_right] at hz ⊢
    have hr_pos : 0 < r := lt_of_le_of_lt (norm_nonneg z) hz
    rw [pi_norm_lt_iff hr_pos]
    intro j
    by_cases h : j = i
    · subst h
      calc ‖gC z j‖ ≤ (2 / 3 : ℝ) * ‖z j‖ := hgC_contract z hz1
        _ ≤ ‖z j‖ := by nlinarith [norm_nonneg (z j)]
        _ ≤ ‖z‖ := norm_le_pi_norm z j
        _ < r := hz
    · rw [hgC_pass z hz1 j h]
      exact (norm_le_pi_norm z j).trans_lt hz
  have hgC_iter_ball : ∀ n, ∀ z ∈ ball (0 : UC m) R2, gC^[n] z ∈ ball (0 : UC m) R2 := by
    intro n
    induction n with
    | zero => intro z hz; exact hz
    | succ n ih =>
      intro z hz
      rw [Function.iterate_succ_apply']
      exact hgC_maps hR2_le_R1 _ (ih z hz)
  have hgC_iter_coord : ∀ n, ∀ z ∈ ball (0 : UC m) R2, ‖(gC^[n] z) i‖ ≤ (2 / 3 : ℝ) ^ n * ‖z i‖ := by
    intro n
    induction n with
    | zero => intro z _; simp
    | succ n ih =>
      intro z hz
      rw [Function.iterate_succ_apply']
      have hball := ball_subset_ball hR2_le_R1 (hgC_iter_ball n z hz)
      calc ‖gC (gC^[n] z) i‖ ≤ (2 / 3 : ℝ) * ‖(gC^[n] z) i‖ := hgC_contract _ hball
        _ ≤ (2 / 3 : ℝ) * ((2 / 3 : ℝ) ^ n * ‖z i‖) := mul_le_mul_of_nonneg_left (ih z hz) (by norm_num)
        _ = (2 / 3 : ℝ) ^ (n + 1) * ‖z i‖ := by ring
  have hgC_proj0 : ∀ z ∈ ball (0 : UC m) R1, gC (proj0 z) = proj0 z := by
    intro z hz
    have hpz : proj0 z ∈ ball (0 : UC m) R1 := by
      rw [mem_ball, dist_zero_right] at hz ⊢
      exact (hproj0_norm z).trans_lt hz
    have hfp : fC_fn (proj0 z) = proj0 z := by
      ext j
      rw [hproj0_eq]
      by_cases h : j = i
      · subst h; simp [fC_fn]
      · simp [fC_fn, h]
    have hl := (hR1 hpz).2.2.2.2.2.1
    rwa [hfp] at hl
  have hqC_proj0 : ∀ z ∈ ball (0 : UC m) R1, qC (proj0 z) = 1 := by
    intro z hz
    unfold qC
    rw [hgC_proj0 z hz]
    have hpp : proj0 (proj0 z) = proj0 z := by
      ext j; by_cases h : j = i <;> simp [proj0, h]
    have ha_eq : aC (proj0 z) = scC (proj0 z) := by simp [aC, hpp]
    have hpz : proj0 z ∈ ball (0 : UC m) R1 := by
      rw [mem_ball, dist_zero_right] at hz ⊢
      exact (hproj0_norm z).trans_lt hz
    have hne : scC (proj0 z) ≠ 0 := by
      intro h0
      have hge := (hR1 hpz).2.2.2.2.2.2.1
      rw [hgC_proj0 z hz, h0, norm_zero] at hge; linarith
    rw [ha_eq, div_self hne]
  have hqC_sub_one : ∀ z ∈ ball (0 : UC m) R1, ‖qC z - 1‖ ≤ Mq * ‖z i‖ := by
    intro z hz
    have hpz : proj0 z ∈ ball (0 : UC m) R1 := by
      rw [mem_ball, dist_zero_right] at hz ⊢
      exact (hproj0_norm z).trans_lt hz
    rw [← hqC_proj0 z hz]
    have hconv : Convex ℝ (ball (0 : UC m) R1) := convex_ball 0 R1
    have hdiff : ∀ w ∈ ball (0 : UC m) R1, DifferentiableAt ℝ qC w := fun w hw =>
      ((hR1 hw).2.2.2.1.differentiableAt (by simp)).restrictScalars ℝ
    have hfd : ∀ w ∈ ball (0 : UC m) R1, ‖fderiv ℝ qC w‖ ≤ Mq := by
      intro w hw
      have hda : DifferentiableAt ℂ qC w := (hR1 hw).2.2.2.1.differentiableAt (by simp)
      rw [(hda.hasFDerivAt.restrictScalars ℝ).fderiv, ContinuousLinearMap.norm_restrictScalars]
      exact (hR1 hw).2.2.2.2.2.2.2.2.2
    have hmv := hconv.norm_image_sub_le_of_norm_fderiv_le hdiff hfd hpz hz
    have hnorm_diff : ‖z - proj0 z‖ = ‖z i‖ := by
      apply le_antisymm
      · rw [pi_norm_le_iff_of_nonneg (norm_nonneg (z i))]
        intro j
        by_cases h : j = i
        · subst h; simp [proj0]
        · simp [proj0, h]
      · have hle := norm_le_pi_norm (z - proj0 z) i
        simpa [proj0] using hle
    rwa [hnorm_diff] at hmv
  -- Term `term n z = Complex.log (qC (gC^[n] z))` and Koenigs log-series `S_C`
  let term : ℕ → UC m → ℂ := fun n z => Complex.log (qC (gC^[n] z))
  have hq_iter_sub : ∀ n, ∀ z ∈ ball (0 : UC m) R2,
      ‖qC (gC^[n] z) - 1‖ ≤ (2 / 3 : ℝ) ^ n * (1 / 4) := by
    intro n z hz
    have hball := ball_subset_ball hR2_le_R1 (hgC_iter_ball n z hz)
    have hzi : ‖z i‖ ≤ R2 := (norm_le_pi_norm z i).trans (by rw [mem_ball, dist_zero_right] at hz; exact hz.le)
    calc ‖qC (gC^[n] z) - 1‖ ≤ Mq * ‖(gC^[n] z) i‖ := hqC_sub_one _ hball
      _ ≤ Mq * ((2 / 3 : ℝ) ^ n * ‖z i‖) := mul_le_mul_of_nonneg_left (hgC_iter_coord n z hz) hMq_pos.le
      _ = (2 / 3 : ℝ) ^ n * (Mq * ‖z i‖) := by ring
      _ ≤ (2 / 3 : ℝ) ^ n * (Mq * R2) := by gcongr
      _ ≤ (2 / 3 : ℝ) ^ n * (1 / 4) := by gcongr
  have hq_iter_slit : ∀ n, ∀ z ∈ ball (0 : UC m) R2, qC (gC^[n] z) ∈ Complex.slitPlane := by
    intro n z hz
    have hbd := hq_iter_sub n z hz
    have hlt1 : ‖qC (gC^[n] z) - 1‖ < 1 := by
      have hpow : (2 / 3 : ℝ) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      linarith
    simpa [add_sub_cancel] using Complex.mem_slitPlane_of_norm_lt_one hlt1
  have hterm_bd : ∀ n, ∀ z ∈ ball (0 : UC m) R2,
      ‖term n z‖ ≤ (3 / 2 : ℝ) * ((2 / 3 : ℝ) ^ n * (1 / 4)) := by
    intro n z hz
    have hbd := hq_iter_sub n z hz
    have hpow : (2 / 3 : ℝ) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hhalf : ‖qC (gC^[n] z) - 1‖ ≤ 1 / 2 := by linarith
    have hlog := Complex.norm_log_one_add_half_le_self hhalf
    rw [add_sub_cancel] at hlog
    exact hlog.trans (mul_le_mul_of_nonneg_left hbd (by norm_num))
  have hgC_iter_cd : ∀ n, ContDiffOn ℂ ∞ (gC^[n]) (ball 0 R2) := by
    intro n
    induction n with
    | zero => exact contDiffOn_id
    | succ n ih =>
      have hg_cd_on : ContDiffOn ℂ ∞ gC (ball 0 R2) := fun z hz =>
        (hR1 (ball_subset_ball hR2_le_R1 hz)).2.1.contDiffWithinAt
      have heq : gC^[n + 1] = gC ∘ gC^[n] := Function.iterate_succ' gC n
      rw [heq]
      exact hg_cd_on.comp ih (hgC_iter_ball n)
  have hterm_cd : ∀ n, ContDiffOn ℂ ∞ (term n) (ball 0 R2) := by
    intro n z hz
    have hq_cd : ContDiffAt ℂ ∞ qC (gC^[n] z) := (hR1 (ball_subset_ball hR2_le_R1 (hgC_iter_ball n z hz))).2.2.2.1
    have hlog_cd : ContDiffAt ℂ ∞ Complex.log (qC (gC^[n] z)) := Complex.contDiffAt_log (hq_iter_slit n z hz)
    have hiter_cd : ContDiffAt ℂ ∞ (gC^[n]) z := (hgC_iter_cd n).contDiffAt (isOpen_ball.mem_nhds hz)
    exact (hlog_cd.comp z (hq_cd.comp z hiter_cd)).contDiffWithinAt
  let S_C : UC m → ℂ := fun z => ∑' n : ℕ, term n z
  let K_divC : UC m → ℂ := fun z => Complex.exp (S_C z)
  let K_C : UC m → UC m := fun z => Function.update z i (z i * K_divC z)
  have hsum_maj : Summable (fun n : ℕ => (3 / 2 : ℝ) * ((2 / 3 : ℝ) ^ n * (1 / 4))) := by
    have h1 : Summable (fun n : ℕ => (2 / 3 : ℝ) ^ n) :=
      summable_geometric_of_lt_one (by norm_num) (by norm_num)
    simpa [mul_assoc, mul_left_comm] using (h1.mul_right (1 / 4 : ℝ)).mul_left (3 / 2 : ℝ)
  have hS_lim : TendstoUniformlyOn (fun N z => ∑ n ∈ Finset.range N, term n z) S_C atTop (ball 0 R2) :=
    tendstoUniformlyOn_tsum_nat hsum_maj hterm_bd
  have hS_part_cd : ∀ N, ContDiffOn ℂ ∞ (fun z => ∑ n ∈ Finset.range N, term n z) (ball 0 R2) := by
    intro N; exact ContDiffOn.sum fun n _ => hterm_cd n
  have hS_cd : ContDiffOn ℂ ∞ S_C (ball 0 (R2 / 2)) :=
    contDiffOn_infty_of_tendstoUniformlyOn_ball hS_part_cd hS_lim (half_pos hR2_pos) (half_lt_self hR2_pos)
  have hKdiv_cd : ContDiffOn ℂ ∞ K_divC (ball 0 (R2 / 2)) :=
    Complex.contDiff_exp.contDiffOn.comp hS_cd (mapsTo_univ _ _)
  have hKC_cd : ContDiffOn ℂ ∞ K_C (ball 0 (R2 / 2)) := by
    intro z hz
    have hkd : ContDiffAt ℂ ∞ K_divC z := hKdiv_cd.contDiffAt (isOpen_ball.mem_nhds hz)
    refine (contDiffAt_pi.mpr fun j => ?_).contDiffWithinAt
    by_cases h : j = i
    · subst h
      have heq : (fun w : UC m => K_C w j) = fun w => w j * K_divC w := by funext w; simp [K_C]
      rw [heq]; exact ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin m => ℂ) j).contDiff.contDiffAt).mul hkd
    · have heq : (fun w : UC m => K_C w j) = fun w => w j := by funext w; simp [K_C, h]
      rw [heq]; exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin m => ℂ) j).contDiff.contDiffAt
  have hS_proj0 : ∀ z ∈ ball (0 : UC m) R2, S_C (proj0 z) = 0 := by
    intro z hz
    have hiter0 : ∀ n, gC^[n] (proj0 z) = proj0 z := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih => rw [Function.iterate_succ_apply', ih, hgC_proj0 z (ball_subset_ball hR2_le_R1 hz)]
    have hterm0 : ∀ n, term n (proj0 z) = 0 := by
      intro n; simp [term, hiter0 n, hqC_proj0 z (ball_subset_ball hR2_le_R1 hz)]
    simp [S_C, hterm0]
  have hKdiv_zero : K_divC 0 = 1 := by
    have h0 := hS_proj0 0 (mem_ball_self hR2_pos)
    simp [K_divC, map_zero] at h0 ⊢
    rw [h0, Complex.exp_zero]
  have hKC_zero : K_C 0 = 0 := by ext j; by_cases h : j = i <;> simp [K_C, h]
  have hKC_hfd : HasFDerivAt K_C (ContinuousLinearEquiv.refl ℂ (UC m) : UC m →L[ℂ] UC m) 0 := by
    have hkd : ContDiffAt ℂ ∞ K_divC 0 :=
      hKdiv_cd.contDiffAt (isOpen_ball.mem_nhds (mem_ball_self (half_pos hR2_pos)))
    change HasFDerivAt K_C (ContinuousLinearMap.pi fun j => ContinuousLinearMap.proj (R := ℂ) j) 0
    rw [hasFDerivAt_pi]
    intro j
    by_cases h : j = i
    · subst h
      have heq : (fun w : UC m => K_C w j) = fun w => w j * K_divC w := by funext w; simp [K_C]
      rw [heq]
      have h1 : HasFDerivAt (fun w : UC m => w j) (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin m => ℂ) j) 0 :=
        (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin m => ℂ) j).hasFDerivAt
      have h2 : HasFDerivAt K_divC (fderiv ℂ K_divC 0) 0 := (hkd.differentiableAt (by simp)).hasFDerivAt
      have hm := h1.fun_mul h2
      have hlin : ((0 : UC m) j) • fderiv ℂ K_divC 0 + K_divC 0 • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin m => ℂ) j =
          ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin m => ℂ) j := by
        ext w; simp [hKdiv_zero]
      rw [hlin] at hm
      exact hm
    · have heq : (fun w : UC m => K_C w j) = fun w => w j := by funext w; simp [K_C, h]
      rw [heq]
      exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin m => ℂ) j).hasFDerivAt
  -- Exact Schröder equation: `K_C (gC z) i = K_C z i / aC z`
  have hS_shift : ∀ z ∈ ball (0 : UC m) R2, term 0 z + S_C (gC z) = S_C z := by
    intro z hz
    have hsumm : Summable (fun n => term n z) :=
      Summable.of_norm_bounded hsum_maj (fun n => hterm_bd n z hz)
    have hshift : S_C (gC z) = ∑' n : ℕ, term (n + 1) z := by
      dsimp only [S_C, term]; simp only [Function.iterate_succ_apply]
    rw [hshift, ← hsumm.tsum_eq_zero_add]
  have hKdiv_shift : ∀ z ∈ ball (0 : UC m) R2, qC z * K_divC (gC z) = K_divC z := by
    intro z hz
    have h1 := hS_shift z hz
    have hq_slit : qC z ∈ Complex.slitPlane := by simpa [Function.iterate_zero_apply] using hq_iter_slit 0 z hz
    unfold K_divC
    rw [← h1, Complex.exp_add]
    congr 1
    exact (Complex.exp_log (Complex.slitPlane_ne_zero hq_slit)).symm
  have hKC_schroder_g : ∀ z ∈ ball (0 : UC m) R2, (K_C (gC z)) i = (K_C z) i / aC z := by
    intro z hz
    have hz1 := ball_subset_ball hR2_le_R1 hz
    have ha_ne : aC z ≠ 0 := Complex.slitPlane_ne_zero (hR1 hz1).2.2.2.2.2.2.2.1
    have hsc_ne : scC (gC z) ≠ 0 := by
      intro h0; have hge := (hR1 hz1).2.2.2.2.2.2.1; rw [h0, norm_zero] at hge; linarith
    have hkd := hKdiv_shift z hz
    have hgc := hgC_coord z hz1
    simp only [K_C, Function.update_self]
    rw [hgc, ← hkd]
    dsimp only [qC]
    field_simp [ha_ne, hsc_ne]
  -- Local holomorphic inverse `K_invC` of `K_C` at `0`
  have hKC_ev : ∀ᶠ z in 𝓝 (0 : UC m), ContDiffAt ℂ ∞ K_C z := by
    filter_upwards [ball_mem_nhds (0 : UC m) (half_pos hR2_pos)] with z hz
    exact hKC_cd.contDiffAt (isOpen_ball.mem_nhds hz)
  have hKC_cd0 : ContDiffAt ℂ ∞ K_C 0 := hKC_ev.self_of_nhds
  let K_invC : UC m → UC m := hKC_cd0.localInverse hKC_hfd (by simp)
  have hKinv_zero : K_invC 0 = 0 := by
    have h := hKC_cd0.localInverse_apply_image hKC_hfd (by simp)
    simpa [K_invC, hKC_zero] using h
  have hKinv_ev : ∀ᶠ w in 𝓝 (0 : UC m), ContDiffAt ℂ ∞ K_invC w := by
    have h := localInverse_contDiffAt_eventually hKC_ev hKC_hfd
    simpa only [hKC_zero] using h
  have hKinv_cd0 : ContDiffAt ℂ ∞ K_invC 0 := hKinv_ev.self_of_nhds
  have hKinv_left : ∀ᶠ z in 𝓝 (0 : UC m), K_invC (K_C z) = z :=
    (hKC_cd0.hasStrictFDerivAt' hKC_hfd (by simp)).eventually_left_inverse
  have hKinv_right : ∀ᶠ w in 𝓝 (0 : UC m), K_C (K_invC w) = w := by
    have h := (hKC_cd0.hasStrictFDerivAt' hKC_hfd (by simp)).eventually_right_inverse
    rw [hKC_zero] at h
    exact h
  -- Reality of `fC_fn`, `gC`, `S_C`, `K_divC`, `K_C`, and `K_invC`
  have hfC_real : ∀ u ∈ ball (0 : U m) R_real,
      fC_fn (ofRealCLM m u) = ofRealCLM m (adjust i scR u) := by
    intro u hu
    ext j
    have hsc_u := (hR_real hu).1
    by_cases h : j = i
    · subst h
      simp only [fC_fn, Function.update_self, ofRealCLM_apply, adjust, dilate, hsc_u]
      push_cast; ring
    · simp only [fC_fn, Function.update_of_ne h, ofRealCLM_apply, adjust, dilate, ite_eq_right h]
  have hgC_real : ∀ u ∈ ball (0 : U m) R2, gC (ofRealCLM m u) = ofRealCLM m (gR u) := by
    intro u hu
    have hu_r : u ∈ ball (0 : U m) R_real := ball_subset_ball hR2_le_Rr hu
    have hu_gR : u ∈ ball (0 : U m) R_gR := ball_subset_ball hR2_le_RgR hu
    have hlt := hR_gR hu_gR
    have hgu_r : gR u ∈ ball (0 : U m) R_real := by
      rw [mem_ball, dist_zero_right]; exact hlt.trans_le (min_le_right _ _)
    have hgu_1 : ofRealCLM m (gR u) ∈ ball (0 : UC m) R1 := by
      rw [mem_ball, dist_zero_right, norm_ofRealCLM_apply]; exact hlt.trans_le (min_le_left _ _)
    have hf_eq : fC_fn (ofRealCLM m (gR u)) = ofRealCLM m u := by
      rw [hfC_real (gR u) hgu_r, (hR_real hu_r).2.1]
    have hl := (hR1 hgu_1).2.2.2.2.2.1
    rwa [hf_eq] at hl
  have hgC_iter_real : ∀ n, ∀ u ∈ ball (0 : U m) R2,
      gC^[n] (ofRealCLM m u) = ofRealCLM m (gR^[n] u) ∧ gR^[n] u ∈ ball (0 : U m) R2 := by
    intro n
    induction n with
    | zero => intro u hu; exact ⟨rfl, hu⟩
    | succ n ih =>
      intro u hu
      obtain ⟨heq, hin⟩ := ih u hu
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', heq, hgC_real _ hin]
      have hball : gC^[n + 1] (ofRealCLM m u) ∈ ball (0 : UC m) R2 :=
        hgC_iter_ball (n + 1) _ (mem_ball_ofReal.mpr hu)
      rw [Function.iterate_succ_apply', heq, hgC_real _ hin, mem_ball, dist_zero_right,
          norm_ofRealCLM_apply] at hball
      exact ⟨rfl, by rwa [mem_ball, dist_zero_right]⟩
  have hS_real : ∀ u ∈ ball (0 : U m) R2, (S_C (ofRealCLM m u)).im = 0 := by
    intro u hu
    have hterm_im : ∀ n, (term n (ofRealCLM m u)).im = 0 := by
      intro n
      obtain ⟨heq, hin⟩ := hgC_iter_real n u hu
      have hin1 : gR^[n] u ∈ ball (0 : U m) R2 := hin
      have hgu_eq : gC (ofRealCLM m (gR^[n] u)) = ofRealCLM m (gR (gR^[n] u)) := hgC_real _ hin1
      have hgu_in : gR (gR^[n] u) ∈ ball (0 : U m) R_real := by
        have hlt := hR_gR (ball_subset_ball hR2_le_RgR hin1)
        rw [mem_ball, dist_zero_right]; exact hlt.trans_le (min_le_right _ _)
      have hproj_real : proj0 (ofRealCLM m (gR^[n] u)) = ofRealCLM m (Function.update (gR^[n] u) i 0) := by
        ext j; by_cases h : j = i <;> simp [proj0, h]
      have hproj_in : Function.update (gR^[n] u) i 0 ∈ ball (0 : U m) R_real := by
        have hnorm_le : ‖Function.update (gR^[n] u) i 0‖ ≤ ‖gR^[n] u‖ := by
          rw [← norm_ofRealCLM_apply, ← norm_ofRealCLM_apply, ← hproj_real]
          exact hproj0_norm _
        rw [mem_ball, dist_zero_right] at hin1 ⊢
        exact hnorm_le.trans_lt (hin1.trans_le hR2_le_Rr)
      have ha_r : aC (ofRealCLM m (gR^[n] u)) = (scR (Function.update (gR^[n] u) i 0) : ℂ) := by
        dsimp only [aC]; rw [hproj_real, (hR_real hproj_in).1]
      have hb_r : scC (gC (ofRealCLM m (gR^[n] u))) =
          (scR (gR (gR^[n] u)) : ℂ) := by
        rw [hgu_eq, (hR_real hgu_in).1]
      have hq_r : qC (gC^[n] (ofRealCLM m u)) =
          ((scR (Function.update (gR^[n] u) i 0) /
            scR (gR (gR^[n] u)) : ℝ) : ℂ) := by
        rw [heq]; dsimp only [qC]; rw [ha_r, hb_r]; push_cast; rfl
      have hpos : 0 < scR (Function.update (gR^[n] u) i 0) /
          scR (gR (gR^[n] u)) :=
        div_pos (hR_real hproj_in).2.2.2 (hR_real hgu_in).2.2.2
      dsimp only [term]
      rw [hq_r, ← Complex.ofReal_log hpos.le, Complex.ofReal_im]
    have hsumm : Summable (fun n => term n (ofRealCLM m u)) :=
      Summable.of_norm_bounded hsum_maj (fun n => hterm_bd n _ (mem_ball_ofReal.mpr hu))
    have him := Complex.imCLM.map_tsum hsumm
    change (S_C (ofRealCLM m u)).im = ∑' n, (term n (ofRealCLM m u)).im at him
    rw [him]
    simp [hterm_im]
  have hKdiv_real : ∀ u ∈ ball (0 : U m) R2,
      K_divC (ofRealCLM m u) = (Real.exp (S_C (ofRealCLM m u)).re : ℂ) ∧
      0 < (K_divC (ofRealCLM m u)).re := by
    intro u hu
    have him := hS_real u hu
    have hs_eq : S_C (ofRealCLM m u) = ((S_C (ofRealCLM m u)).re : ℂ) := Complex.ext rfl him
    have hexp : K_divC (ofRealCLM m u) = (Real.exp (S_C (ofRealCLM m u)).re : ℂ) := by
      dsimp only [K_divC]; conv_lhs => rw [hs_eq]
      rw [Complex.ofReal_exp]
    exact ⟨hexp, by rw [hexp, Complex.ofReal_re]; exact Real.exp_pos _⟩
  let K_R : U m → U m := fun u => reCLM m (K_C (ofRealCLM m u))
  have hKC_real : ∀ u ∈ ball (0 : U m) R2, K_C (ofRealCLM m u) = ofRealCLM m (K_R u) := by
    intro u hu
    ext j
    have ⟨hkd, _⟩ := hKdiv_real u hu
    by_cases h : j = i
    · subst h; simp [K_C, K_R, hkd]
    · simp [K_C, K_R, h]
  have hKR_reg : Regular K_R := by
    have hsm_ev : ∀ᶠ u in 𝓝 (0 : U m), ContDiffAt ℝ ∞ K_R u := by
      filter_upwards [ball_mem_nhds (0 : U m) (half_pos hR2_pos)] with u hu
      have hkc : ContDiffAt ℝ ∞ K_C (ofRealCLM m u) :=
        (hKC_cd.contDiffAt (isOpen_ball.mem_nhds (mem_ball_ofReal.mpr hu))).restrict_scalars ℝ
      exact (reCLM m).contDiff.contDiffAt.comp u (hkc.comp u (ofRealCLM m).contDiff.contDiffAt)
    have h0 : K_R 0 = 0 := by simp [K_R, hKC_zero]
    have hfd : HasFDerivAt K_R (ContinuousLinearMap.id ℝ (U m)) 0 := by
      have h1 : HasFDerivAt K_C ((ContinuousLinearEquiv.refl ℂ (UC m) : UC m →L[ℂ] UC m).restrictScalars ℝ)
          (ofRealCLM m 0) := by
        simpa only [map_zero] using hKC_hfd.restrictScalars ℝ
      have hcomp := (reCLM m).hasFDerivAt.comp (0 : U m) (h1.comp (0 : U m) (ofRealCLM m).hasFDerivAt)
      have hcomp_eq : (reCLM m).comp
          (((ContinuousLinearEquiv.refl ℂ (UC m) : UC m →L[ℂ] UC m).restrictScalars ℝ).comp (ofRealCLM m)) =
          ContinuousLinearMap.id ℝ (U m) := by ext u j; simp
      rw [← hcomp_eq]
      exact hcomp
    refine ⟨h0, hsm_ev, fun x hx => ?_⟩
    rw [hfd.fderiv] at hx
    simpa using hx
  obtain ⟨K_invR, hKinvR_reg, hKinvR_left, hKinvR_right⟩ := hKR_reg.inverse
  -- Pick `R_inv > 0` where `K_invC` is smooth, inverse to `K_C`, bounded by `min r_tgt (R2 / 2)`, and real on reals
  have hRinv_ev : ∀ᶠ w in 𝓝 (0 : UC m),
      ContDiffAt ℂ ∞ K_invC w ∧
      K_C (K_invC w) = w ∧
      K_invC (K_C w) = w ∧
      ‖K_invC w‖ < min r_tgt (R2 / 2) := by
    have hlt_ev : ∀ᶠ w in 𝓝 (0 : UC m), ‖K_invC w‖ < min r_tgt (R2 / 2) := by
      have ht : Tendsto (fun w => ‖K_invC w‖) (𝓝 0) (𝓝 0) := by
        simpa [hKinv_zero] using hKinv_cd0.continuousAt.norm.tendsto
      exact ht.eventually (gt_mem_nhds (lt_min hr_tgt (half_pos hR2_pos)))
    filter_upwards [hKinv_ev, hKinv_right, hKinv_left, hlt_ev]
      with w h1 h2 h3 h4
    exact ⟨h1, h2, h3, h4⟩
  obtain ⟨R_inv, hRinv_pos, hRinv⟩ := Metric.eventually_nhds_iff.mp hRinv_ev
  have hKinv_real_ev : ∀ᶠ v in 𝓝 (0 : U m),
      K_R (K_invR v) = v ∧ ‖K_invR v‖ < min R2 R_inv := by
    have hlt_ev : ∀ᶠ v in 𝓝 (0 : U m), ‖K_invR v‖ < min R2 R_inv := by
      have ht : Tendsto (fun v => ‖K_invR v‖) (𝓝 0) (𝓝 0) := by
        simpa [hKinvR_reg.zero] using hKinvR_reg.smooth.self_of_nhds.continuousAt.norm.tendsto
      exact ht.eventually (gt_mem_nhds (lt_min hR2_pos hRinv_pos))
    exact hKinvR_right.and hlt_ev
  obtain ⟨R_invR, hRinvR_pos, hRinvR⟩ := Metric.eventually_nhds_iff.mp hKinv_real_ev
  have hKinvC_real : ∀ v ∈ ball (0 : U m) R_invR, K_invC (ofRealCLM m v) = ofRealCLM m (K_invR v) := by
    intro v hv
    obtain ⟨hr, hlt⟩ := hRinvR hv
    have hin2 : K_invR v ∈ ball (0 : U m) R2 := by
      rw [mem_ball, dist_zero_right]; exact hlt.trans_le (min_le_left _ _)
    have hin_inv : ofRealCLM m (K_invR v) ∈ ball (0 : UC m) R_inv := by
      rw [mem_ball, dist_zero_right, norm_ofRealCLM_apply]; exact hlt.trans_le (min_le_right _ _)
    have hKc : K_C (ofRealCLM m (K_invR v)) = ofRealCLM m v := by
      rw [hKC_real _ hin2, hr]
    have hl := (hRinv hin_inv).2.2.1
    rwa [hKc] at hl
  -- Bound `‖Complex.exp (τ * Complex.log (aC z))‖` uniformly for `τ ∈ [-1, 1]` near `0`
  have hlog_aC_cd : ContDiffAt ℂ ∞ (fun z => Complex.log (aC z)) 0 :=
    (Complex.contDiffAt_log (by rw [haC_zero]; exact Or.inl (by simp [a0]; linarith))).comp 0 haC_cd
  let M_log : ℝ := ‖Complex.log (aC 0)‖ + 1
  let M_exp : ℝ := Real.exp M_log
  have hM_exp_ge1 : 1 ≤ M_exp := Real.one_le_exp (by dsimp only [M_log]; positivity)
  let R_target_K : ℝ := min R_inv R_invR
  have hR_target_K_pos : 0 < R_target_K := lt_min hRinv_pos hRinvR_pos
  have hδ_ev : ∀ᶠ z in 𝓝 (0 : UC m),
      ‖z‖ < min (min (R2 / 2) R_inv) (min R1 R_real) ∧
      ‖Complex.log (aC z)‖ < M_log ∧
      ‖K_C z‖ < R_target_K / (M_exp + 1) ∧
      ‖fC_fn z‖ < min (R2 / 2) R_inv := by
    have h1 : ∀ᶠ z in 𝓝 (0 : UC m), ‖z‖ < min (min (R2 / 2) R_inv) (min R1 R_real) := by
      have hpos : 0 < min (min (R2 / 2) R_inv) (min R1 R_real) :=
        lt_min (lt_min (half_pos hR2_pos) hRinv_pos) (lt_min hR1_pos hR_real_pos)
      filter_upwards [ball_mem_nhds (0 : UC m) hpos] with z hz
      simpa only [mem_ball, dist_zero_right] using hz
    have h2 : ∀ᶠ z in 𝓝 (0 : UC m), ‖Complex.log (aC z)‖ < M_log :=
      hlog_aC_cd.continuousAt.norm.eventually (gt_mem_nhds (lt_add_one _))
    have h3 : ∀ᶠ z in 𝓝 (0 : UC m), ‖K_C z‖ < R_target_K / (M_exp + 1) := by
      have ht : Tendsto (fun z => ‖K_C z‖) (𝓝 0) (𝓝 0) := by
        simpa [K_invC, hKC_zero] using hKC_cd0.continuousAt.norm.tendsto
      exact ht.eventually (gt_mem_nhds (div_pos hR_target_K_pos (by linarith)))
    have h4 : ∀ᶠ z in 𝓝 (0 : UC m), ‖fC_fn z‖ < min (R2 / 2) R_inv := by
      have ht : Tendsto (fun z => ‖fC_fn z‖) (𝓝 0) (𝓝 0) := by
        simpa [gC, hfC_zero] using hfC_cd.continuousAt.norm.tendsto
      exact ht.eventually (gt_mem_nhds (lt_min (half_pos hR2_pos) hRinv_pos))
    filter_upwards [h1, h2, h3, h4] with z a1 a2 a3 a4
    exact ⟨a1, a2, a3, a4⟩
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp hδ_ev
  -- Define `flowC`, `flow`, `mult`
  let scaleC (τ : ℝ) (z : UC m) : ℂ := Complex.exp ((τ : ℂ) * Complex.log (aC z))
  let scaledK (τ : ℝ) (z : UC m) : UC m := Function.update (K_C z) i (scaleC τ z * (K_C z) i)
  let flowC (τ : ℝ) (z : UC m) : UC m := K_invC (scaledK τ z)
  let flow (τ : ℝ) (u : U m) : U m := reCLM m (flowC τ (ofRealCLM m u))
  let mult (τ : ℝ) (u : U m) : ℝ :=
    ((aC (ofRealCLM m u)).re) ^ τ * (K_divC (ofRealCLM m u)).re /
      (K_divC (ofRealCLM m (flow τ u))).re
  -- Uniform key estimates on `ball 0 δ`
  have hscaledK_ball : ∀ τ ∈ Icc (-1 : ℝ) 1, ∀ z ∈ ball (0 : UC m) δ,
      scaledK τ z ∈ ball (0 : UC m) R_target_K := by
    intro τ hτ z hz
    have hdz := hδ hz
    have hsc_le : ‖scaleC τ z‖ ≤ M_exp := by
      dsimp only [scaleC, M_exp]
      rw [Complex.norm_exp]
      apply Real.exp_le_exp.mpr
      calc (((τ : ℂ) * Complex.log (aC z)).re)
          ≤ ‖(τ : ℂ) * Complex.log (aC z)‖ := Complex.re_le_norm _
        _ = |τ| * ‖Complex.log (aC z)‖ := by rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        _ ≤ 1 * M_log := by
            have habs : |τ| ≤ 1 := abs_le.mpr hτ
            exact mul_le_mul habs hdz.2.1.le (norm_nonneg _) zero_le_one
        _ = M_log := one_mul _
    rw [mem_ball, dist_zero_right, pi_norm_lt_iff hR_target_K_pos]
    intro j
    by_cases h : j = i
    · subst h
      simp only [scaledK, Function.update_self, norm_mul]
      calc ‖scaleC τ z‖ * ‖K_C z j‖
          ≤ M_exp * ‖K_C z‖ := mul_le_mul hsc_le (norm_le_pi_norm _ _) (norm_nonneg _) (by positivity)
        _ ≤ (M_exp + 1) * ‖K_C z‖ := by nlinarith [norm_nonneg (K_C z)]
        _ < (M_exp + 1) * (R_target_K / (M_exp + 1)) := mul_lt_mul_of_pos_left hdz.2.2.1 (by linarith)
        _ = R_target_K := mul_div_cancel₀ _ (by linarith)
    · simp only [scaledK, Function.update_of_ne h]
      calc ‖K_C z j‖ ≤ ‖K_C z‖ := norm_le_pi_norm _ _
        _ < R_target_K / (M_exp + 1) := hdz.2.2.1
        _ ≤ R_target_K := div_le_self hR_target_K_pos.le (by linarith)
  have hz_sub : ∀ z ∈ ball (0 : UC m) δ,
      z ∈ ball (0 : UC m) (R2 / 2) ∧ z ∈ ball (0 : UC m) R_inv ∧
      z ∈ ball (0 : UC m) R1 ∧ z ∈ ball (0 : UC m) R_real := by
    intro z hz
    have hlt := (hδ hz).1
    refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [mem_ball, dist_zero_right]
    · exact hlt.trans_le ((min_le_left _ _).trans (min_le_left _ _))
    · exact hlt.trans_le ((min_le_left _ _).trans (min_le_right _ _))
    · exact hlt.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    · exact hlt.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hflowC_in : ∀ τ ∈ Icc (-1 : ℝ) 1, ∀ z ∈ ball (0 : UC m) δ,
      flowC τ z ∈ ball (0 : UC m) (min r_tgt (R2 / 2)) ∧
      K_C (flowC τ z) = scaledK τ z := by
    intro τ hτ z hz
    have hsk := ball_subset_ball (min_le_left _ _) (hscaledK_ball τ hτ z hz)
    exact ⟨by rw [mem_ball, dist_zero_right]; exact (hRinv hsk).2.2.2, (hRinv hsk).2.1⟩
  have hflowC_pass : ∀ τ ∈ Icc (-1 : ℝ) 1, ∀ z ∈ ball (0 : UC m) δ, ∀ j ≠ i,
      flowC τ z j = z j := by
    intro τ hτ z hz j hj
    have hkc := (hflowC_in τ hτ z hz).2
    have h1 := congrFun hkc j
    simp only [K_C, scaledK, Function.update_of_ne hj] at h1
    exact h1
  have hflowC_real : ∀ τ ∈ Icc (-1 : ℝ) 1, ∀ u ∈ ball (0 : U m) δ,
      flowC τ (ofRealCLM m u) = ofRealCLM m (flow τ u) := by
    intro τ hτ u hu
    have huC : ofRealCLM m u ∈ ball (0 : UC m) δ := mem_ball_ofReal.mpr hu
    have hu2 : u ∈ ball (0 : U m) R2 := by
      have h2 := (hz_sub _ huC).1
      rw [mem_ball, dist_zero_right, norm_ofRealCLM_apply] at h2
      rw [mem_ball, dist_zero_right]; linarith
    have ha_real : aC (ofRealCLM m u) = ((aC (ofRealCLM m u)).re : ℂ) ∧ 0 < (aC (ofRealCLM m u)).re := by
      have hproj_in : Function.update u i 0 ∈ ball (0 : U m) R_real := by
        have h1 := (hz_sub _ huC).2.2.2
        rw [mem_ball, dist_zero_right, norm_ofRealCLM_apply] at h1
        have hle : ‖Function.update u i 0‖ ≤ ‖u‖ := by
          rw [← norm_ofRealCLM_apply, ← norm_ofRealCLM_apply]
          have heq : ofRealCLM m (Function.update u i 0) = proj0 (ofRealCLM m u) := by
            ext j; by_cases h : j = i <;> simp [proj0, h]
          rw [heq]; exact hproj0_norm _
        rw [mem_ball, dist_zero_right]; exact hle.trans_lt h1
      have ha_eq : aC (ofRealCLM m u) = (scR (Function.update u i 0) : ℂ) := by
        dsimp only [aC]
        have heq : proj0 (ofRealCLM m u) = ofRealCLM m (Function.update u i 0) := by
          ext j; by_cases h : j = i <;> simp [proj0, h]
        rw [heq, (hR_real hproj_in).1]
      exact ⟨by rw [ha_eq, Complex.ofReal_re], by rw [ha_eq, Complex.ofReal_re]; exact (hR_real hproj_in).2.2.2⟩
    have hsc_real : scaleC τ (ofRealCLM m u) = (((aC (ofRealCLM m u)).re ^ τ : ℝ) : ℂ) := by
      dsimp only [scaleC]
      conv_lhs => rw [ha_real.1]
      rw [← Complex.ofReal_log ha_real.2.le, ← Complex.ofReal_mul, ← Complex.ofReal_exp,
          Real.rpow_def_of_pos ha_real.2, mul_comm]
    let v_real : U m := Function.update (K_R u) i (((aC (ofRealCLM m u)).re ^ τ) * K_R u i)
    have hsk_eq : scaledK τ (ofRealCLM m u) = ofRealCLM m v_real := by
      ext j
      dsimp only [scaledK]
      rw [hKC_real u hu2]
      by_cases h : j = i
      · subst h; simp [v_real, hsc_real]
      · simp [v_real, h]
    have hv_ball : v_real ∈ ball (0 : U m) R_invR := by
      have hsk := ball_subset_ball (min_le_right _ _) (hscaledK_ball τ hτ _ huC)
      rw [hsk_eq, mem_ball_ofReal] at hsk; exact hsk
    have hfl_eq : flowC τ (ofRealCLM m u) = ofRealCLM m (K_invR v_real) := by
      dsimp only [flowC]; rw [hsk_eq, hKinvC_real v_real hv_ball]
    have hre_eq : flow τ u = K_invR v_real := by
      dsimp only [flow]; rw [hfl_eq, reCLM_ofRealCLM]
    rw [hfl_eq, hre_eq]
  have hflowC_cd : ∀ τ ∈ Icc (-1 : ℝ) 1, ContDiffOn ℂ ∞ (flowC τ) (ball 0 δ) := by
    intro τ hτ z hz
    have hz_s := hz_sub z hz
    have hkc_at : ContDiffAt ℂ ∞ K_C z := hKC_cd.contDiffAt (isOpen_ball.mem_nhds hz_s.1)
    have ha_at : ContDiffAt ℂ ∞ aC z := (hR1 hz_s.2.2.1).2.2.1
    have hlog_at : ContDiffAt ℂ ∞ (fun w => Complex.log (aC w)) z :=
      (Complex.contDiffAt_log (hR1 hz_s.2.2.1).2.2.2.2.2.2.2.1).comp z ha_at
    have hsc_at : ContDiffAt ℂ ∞ (scaleC τ) z :=
      Complex.contDiff_exp.contDiffAt.comp z (contDiffAt_const.mul hlog_at)
    have hsk_at : ContDiffAt ℂ ∞ (scaledK τ) z := by
      rw [contDiffAt_pi]; intro j
      by_cases h : j = i
      · subst h
        have heq : (fun w => scaledK τ w j) = fun w => scaleC τ w * K_C w j := by
          funext w; simp [scaledK]
        rw [heq]; exact hsc_at.mul (((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin m => ℂ) j).contDiff.contDiffAt).comp z hkc_at)
      · have heq : (fun w => scaledK τ w j) = fun w => K_C w j := by
          funext w; simp [scaledK, h]
        rw [heq]; exact ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin m => ℂ) j).contDiff.contDiffAt).comp z hkc_at
    have hki_at : ContDiffAt ℂ ∞ K_invC (scaledK τ z) :=
      (hRinv (ball_subset_ball (min_le_left _ _) (hscaledK_ball τ hτ z hz))).1
    exact (hki_at.comp z hsk_at).contDiffWithinAt
  have hflow_joint_cd : ∀ τ ∈ Icc (-1 : ℝ) 1, ∀ u ∈ ball (0 : U m) δ,
      ContDiffAt ℝ ∞ (fun p : ℝ × U m => flow p.1 p.2) (τ, u) := by
    intro τ hτ u hu
    have huC : ofRealCLM m u ∈ ball (0 : UC m) δ := mem_ball_ofReal.mpr hu
    have hz_s := hz_sub _ huC
    have hofR : ContDiffAt ℝ ∞ (fun p : ℝ × U m => ofRealCLM m p.2) (τ, u) :=
      (ofRealCLM m).contDiff.contDiffAt.comp (τ, u) contDiffAt_snd
    have hkc_at : ContDiffAt ℝ ∞ (fun p : ℝ × U m => K_C (ofRealCLM m p.2)) (τ, u) :=
      ContDiffAt.comp (g := K_C) (f := fun p : ℝ × U m => ofRealCLM m p.2) (τ, u) ((hKC_cd.contDiffAt (isOpen_ball.mem_nhds hz_s.1)).restrict_scalars ℝ) hofR
    have ha_at : ContDiffAt ℝ ∞ (fun p : ℝ × U m => aC (ofRealCLM m p.2)) (τ, u) :=
      ContDiffAt.comp (g := aC) (f := fun p : ℝ × U m => ofRealCLM m p.2) (τ, u) ((hR1 hz_s.2.2.1).2.2.1.restrict_scalars ℝ) hofR
    have hlog_at : ContDiffAt ℝ ∞ (fun p : ℝ × U m => Complex.log (aC (ofRealCLM m p.2))) (τ, u) :=
      ContDiffAt.comp (g := Complex.log) (f := fun p : ℝ × U m => aC (ofRealCLM m p.2)) (τ, u) ((Complex.contDiffAt_log (hR1 hz_s.2.2.1).2.2.2.2.2.2.2.1).restrict_scalars ℝ) ha_at
    have hτ_at : ContDiffAt ℝ ∞ (fun p : ℝ × U m => (p.1 : ℂ)) (τ, u) :=
      Complex.ofRealCLM.contDiff.contDiffAt.comp (τ, u) contDiffAt_fst
    have hsc_at : ContDiffAt ℝ ∞ (fun p : ℝ × U m => scaleC p.1 (ofRealCLM m p.2)) (τ, u) :=
      (hτ_at.mul hlog_at).cexp
    have hsk_at : ContDiffAt ℝ ∞ (fun p : ℝ × U m => scaledK p.1 (ofRealCLM m p.2)) (τ, u) := by
      rw [contDiffAt_pi]; intro j
      by_cases h : j = i
      · subst h
        have heq : (fun p : ℝ × U m => scaledK p.1 (ofRealCLM m p.2) j) =
            fun p => scaleC p.1 (ofRealCLM m p.2) * K_C (ofRealCLM m p.2) j := by
          funext p; simp [scaledK]
        rw [heq]; exact hsc_at.mul (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℂ) j).contDiff.contDiffAt).comp (τ, u) hkc_at)
      · have heq : (fun p : ℝ × U m => scaledK p.1 (ofRealCLM m p.2) j) =
            fun p => K_C (ofRealCLM m p.2) j := by
          funext p; simp [scaledK, h]
        rw [heq]; exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℂ) j).contDiff.contDiffAt).comp (τ, u) hkc_at
    have hki_at : ContDiffAt ℝ ∞ K_invC (scaledK τ (ofRealCLM m u)) :=
      (hRinv (ball_subset_ball (min_le_left _ _) (hscaledK_ball τ hτ _ huC))).1.restrict_scalars ℝ
    exact (reCLM m).contDiff.contDiffAt.comp (τ, u) (ContDiffAt.comp (g := K_invC) (f := fun p : ℝ × U m => scaledK p.1 (ofRealCLM m p.2)) (τ, u) hki_at hsk_at)
  have hflow_in_R2 : ∀ τ ∈ Icc (-1 : ℝ) 1, ∀ u ∈ ball (0 : U m) δ, flow τ u ∈ ball (0 : U m) (R2 / 2) := by
    intro τ hτ u hu
    have huC : ofRealCLM m u ∈ ball (0 : UC m) δ := mem_ball_ofReal.mpr hu
    have hin := (hflowC_in τ hτ _ huC).1
    rw [hflowC_real τ hτ u hu, mem_ball, dist_zero_right, norm_ofRealCLM_apply] at hin
    rw [mem_ball, dist_zero_right]
    exact hin.trans_le (min_le_right _ _)
  have hmult_joint_cd : ∀ τ ∈ Icc (-1 : ℝ) 1, ∀ u ∈ ball (0 : U m) δ,
      ContDiffAt ℝ ∞ (fun p : ℝ × U m => mult p.1 p.2) (τ, u) := by
    intro τ hτ u hu
    have huC : ofRealCLM m u ∈ ball (0 : UC m) δ := mem_ball_ofReal.mpr hu
    have hz_s := hz_sub _ huC
    have hfl_in := hflow_in_R2 τ hτ u hu
    have hofR : ContDiffAt ℝ ∞ (fun p : ℝ × U m => ofRealCLM m p.2) (τ, u) :=
      (ofRealCLM m).contDiff.contDiffAt.comp (τ, u) contDiffAt_snd
    have ha_re_at : ContDiffAt ℝ ∞ (fun p : ℝ × U m => (aC (ofRealCLM m p.2)).re) (τ, u) :=
      Complex.reCLM.contDiff.contDiffAt.comp (τ, u)
        (ContDiffAt.comp (g := aC) (f := fun p : ℝ × U m => ofRealCLM m p.2) (τ, u) ((hR1 hz_s.2.2.1).2.2.1.restrict_scalars ℝ) hofR)
    have ha_pos : 0 < (aC (ofRealCLM m u)).re := by linarith [(hR1 hz_s.2.2.1).2.2.2.2.2.2.2.2.1]
    have hrpow_at : ContDiffAt ℝ ∞ (fun p : ℝ × U m => ((aC (ofRealCLM m p.2)).re) ^ p.1) (τ, u) := by
      have hexp_at : ContDiffAt ℝ ∞ (fun p : ℝ × U m => Real.exp (p.1 * Real.log (aC (ofRealCLM m p.2)).re)) (τ, u) :=
        (contDiffAt_fst.mul (ha_re_at.log ha_pos.ne')).exp
      have hev_pos : ∀ᶠ p : ℝ × U m in 𝓝 (τ, u), 0 < (aC (ofRealCLM m p.2)).re :=
        ha_re_at.continuousAt.eventually (lt_mem_nhds ha_pos)
      exact hexp_at.congr_of_eventuallyEq (hev_pos.mono fun p hp => by
        dsimp only; rw [Real.rpow_def_of_pos hp, mul_comm])
    have hkd_u_at : ContDiffAt ℝ ∞ (fun p : ℝ × U m => (K_divC (ofRealCLM m p.2)).re) (τ, u) :=
      Complex.reCLM.contDiff.contDiffAt.comp (τ, u)
        (ContDiffAt.comp (g := K_divC) (f := fun p : ℝ × U m => ofRealCLM m p.2) (τ, u) ((hKdiv_cd.contDiffAt (isOpen_ball.mem_nhds hz_s.1)).restrict_scalars ℝ) hofR)
    have hfl_ofR_in : ofRealCLM m (flow τ u) ∈ ball (0 : UC m) (R2 / 2) := mem_ball_ofReal.mpr hfl_in
    have hkd_fl_at : ContDiffAt ℝ ∞ (fun p : ℝ × U m => (K_divC (ofRealCLM m (flow p.1 p.2))).re) (τ, u) :=
      Complex.reCLM.contDiff.contDiffAt.comp (τ, u)
        (ContDiffAt.comp (g := K_divC) (f := fun p : ℝ × U m => ofRealCLM m (flow p.1 p.2)) (τ, u) ((hKdiv_cd.contDiffAt (isOpen_ball.mem_nhds hfl_ofR_in)).restrict_scalars ℝ) ((ofRealCLM m).contDiff.contDiffAt.comp (τ, u) (hflow_joint_cd τ hτ u hu)))
    have hkd_fl_pos : 0 < (K_divC (ofRealCLM m (flow τ u))).re :=
      (hKdiv_real (flow τ u) (ball_subset_ball (half_lt_self hR2_pos).le hfl_in)).2
    exact (hrpow_at.mul hkd_u_at).div hkd_fl_at hkd_fl_pos.ne'
  have hmult_pos : ∀ τ ∈ Icc (-1 : ℝ) 1, ∀ u ∈ ball (0 : U m) δ, 0 < mult τ u := by
    intro τ hτ u hu
    have huC : ofRealCLM m u ∈ ball (0 : UC m) δ := mem_ball_ofReal.mpr hu
    have ha_pos : 0 < (aC (ofRealCLM m u)).re := by linarith [(hR1 (hz_sub _ huC).2.2.1).2.2.2.2.2.2.2.2.1]
    have hu2 : u ∈ ball (0 : U m) R2 := by
      have h1 := (hz_sub _ huC).1
      rw [mem_ball, dist_zero_right, norm_ofRealCLM_apply] at h1
      rw [mem_ball, dist_zero_right]; linarith
    have hfl2 : flow τ u ∈ ball (0 : U m) R2 := ball_subset_ball (half_lt_self hR2_pos).le (hflow_in_R2 τ hτ u hu)
    have h1 := (hKdiv_real u hu2).2
    have h2 := (hKdiv_real (flow τ u) hfl2).2
    dsimp only [mult]
    exact div_pos (mul_pos (Real.rpow_pos_of_pos ha_pos τ) h1) h2
  have hflow_adjust : ∀ τ ∈ Icc (-1 : ℝ) 1, ∀ u ∈ ball (0 : U m) δ,
      flow τ u = adjust i (mult τ) u := by
    intro τ hτ u hu
    have huC : ofRealCLM m u ∈ ball (0 : UC m) δ := mem_ball_ofReal.mpr hu
    have hu2 : u ∈ ball (0 : U m) R2 := by
      have h1 := (hz_sub _ huC).1
      rw [mem_ball, dist_zero_right, norm_ofRealCLM_apply] at h1
      rw [mem_ball, dist_zero_right]; linarith
    have hfl2 : flow τ u ∈ ball (0 : U m) R2 := ball_subset_ball (half_lt_self hR2_pos).le (hflow_in_R2 τ hτ u hu)
    ext j
    by_cases h : j = i
    · subst h
      have hkc := congrFun (hflowC_in τ hτ _ huC).2 j
      rw [hflowC_real τ hτ u hu] at hkc
      simp only [K_C, scaledK, Function.update_self, ofRealCLM_apply] at hkc
      have hkd1 := hKdiv_real u hu2
      have hkd2 := hKdiv_real (flow τ u) hfl2
      have ha_pos : 0 < (aC (ofRealCLM m u)).re := by linarith [(hR1 (hz_sub _ huC).2.2.1).2.2.2.2.2.2.2.2.1]
      have ha_im : (aC (ofRealCLM m u)).im = 0 := by
        have hproj_in : Function.update u j 0 ∈ ball (0 : U m) R_real := by
          have h1 := (hz_sub _ huC).2.2.2
          rw [mem_ball, dist_zero_right, norm_ofRealCLM_apply] at h1
          have hle : ‖Function.update u j 0‖ ≤ ‖u‖ := by
            rw [← norm_ofRealCLM_apply, ← norm_ofRealCLM_apply]
            have heq : ofRealCLM m (Function.update u j 0) = proj0 (ofRealCLM m u) := by
              ext k; by_cases hk : k = j <;> simp [proj0, hk]
            rw [heq]; exact hproj0_norm _
          rw [mem_ball, dist_zero_right]; exact hle.trans_lt h1
        have heq : proj0 (ofRealCLM m u) = ofRealCLM m (Function.update u j 0) := by
          ext k; by_cases hk : k = j <;> simp [proj0, hk]
        dsimp only [aC]; rw [heq, (hR_real hproj_in).1, Complex.ofReal_im]
      have ha_eq : aC (ofRealCLM m u) = ((aC (ofRealCLM m u)).re : ℂ) := Complex.ext rfl ha_im
      have hsc_eq : scaleC τ (ofRealCLM m u) = (((aC (ofRealCLM m u)).re ^ τ : ℝ) : ℂ) := by
        dsimp only [scaleC]
        conv_lhs => rw [ha_eq]
        rw [← Complex.ofReal_log ha_pos.le, ← Complex.ofReal_mul, ← Complex.ofReal_exp,
            Real.rpow_def_of_pos ha_pos, mul_comm]
      rw [hsc_eq, hkd1.1, hkd2.1] at hkc
      have hre := congrArg Complex.re hkc
      simp only [← Complex.ofReal_mul, Complex.ofReal_re] at hre
      have hkd2_re : (K_divC (ofRealCLM m (flow τ u))).re = Real.exp (S_C (ofRealCLM m (flow τ u))).re := by
        rw [hkd2.1, Complex.ofReal_re]
      have hkd1_re : (K_divC (ofRealCLM m u)).re = Real.exp (S_C (ofRealCLM m u)).re := by
        rw [hkd1.1, Complex.ofReal_re]
      simp only [adjust, dilate, mult, hkd1_re, hkd2_re, ↓reduceIte]
      have hexp_ne : Real.exp (S_C (ofRealCLM m (flow τ u))).re ≠ 0 := (Real.exp_pos _).ne'
      field_simp [hexp_ne]
      linarith
    · have hp := hflowC_pass τ hτ _ huC j h
      rw [hflowC_real τ hτ u hu] at hp
      have hre := congrArg Complex.re hp
      simp only [ofRealCLM_apply, Complex.ofReal_re] at hre
      simpa [adjust, dilate, h] using hre
  have hflowC_add : ∀ τ₁ ∈ Icc (-1 : ℝ) 1, ∀ τ₂ ∈ Icc (-1 : ℝ) 1, τ₁ + τ₂ ∈ Icc (-1 : ℝ) 1 →
      ∀ z ∈ ball (0 : UC m) δ, flowC τ₁ (flowC τ₂ z) = flowC (τ₁ + τ₂) z := by
    intro τ₁ hτ₁ τ₂ hτ₂ hτ12 z hz
    have hproj_eq : proj0 (flowC τ₂ z) = proj0 z := by
      ext j
      by_cases h : j = i
      · simp [proj0, h]
      · simp only [proj0, ContinuousLinearMap.pi_apply, ite_eq_right h, ContinuousLinearMap.proj_apply]
        exact hflowC_pass τ₂ hτ₂ z hz j h
    have ha_eq : aC (flowC τ₂ z) = aC z := by dsimp only [aC]; rw [hproj_eq]
    have hkc2 : K_C (flowC τ₂ z) = scaledK τ₂ z := (hflowC_in τ₂ hτ₂ z hz).2
    have hsk_eq : scaledK τ₁ (flowC τ₂ z) = scaledK (τ₁ + τ₂) z := by
      ext j
      by_cases h : j = i
      · subst h
        simp only [scaledK, Function.update_self, hkc2, ha_eq, scaleC]
        rw [← mul_assoc, ← Complex.exp_add]
        congr 2; push_cast; ring
      · simp only [scaledK, Function.update_of_ne h, hkc2]
    dsimp only [flowC]
    rw [hsk_eq]
  have hflow_add : ∀ τ₁ ∈ Icc (-1 : ℝ) 1, ∀ τ₂ ∈ Icc (-1 : ℝ) 1, τ₁ + τ₂ ∈ Icc (-1 : ℝ) 1 →
      ∀ u ∈ ball (0 : U m) δ, flow τ₁ (flow τ₂ u) = flow (τ₁ + τ₂) u := by
    intro τ₁ hτ₁ τ₂ hτ₂ hτ12 u hu
    have huC : ofRealCLM m u ∈ ball (0 : UC m) δ := mem_ball_ofReal.mpr hu
    dsimp only [flow]
    rw [← hflowC_real τ₂ hτ₂ u hu, hflowC_add τ₁ hτ₁ τ₂ hτ₂ hτ12 _ huC]
  have hflowC_0 : ∀ z ∈ ball (0 : UC m) δ, flowC 0 z = z := by
    intro z hz
    have hsk : scaledK 0 z = K_C z := by
      ext j; by_cases h : j = i <;> simp [scaledK, scaleC, h]
    dsimp only [flowC]; rw [hsk]
    exact (hRinv (hz_sub z hz).2.1).2.2.1
  have hflow_0 : ∀ u ∈ ball (0 : U m) δ, flow 0 u = u := by
    intro u hu
    have huC : ofRealCLM m u ∈ ball (0 : UC m) δ := mem_ball_ofReal.mpr hu
    dsimp only [flow]; rw [hflowC_0 _ huC, reCLM_ofRealCLM]
  have hflowC_zero_pt : ∀ τ ∈ Icc (-1 : ℝ) 1, flowC τ 0 = 0 := by
    intro τ _
    have hsk : scaledK τ 0 = 0 := by
      ext j; by_cases h : j = i <;> simp [scaledK, hKC_zero, h]
    dsimp only [flowC]; rw [hsk, hKinv_zero]
  have hflow_zero_pt : ∀ τ ∈ Icc (-1 : ℝ) 1, flow τ 0 = 0 := by
    intro τ hτ; dsimp only [flow]; rw [map_zero, hflowC_zero_pt τ hτ, map_zero]
  have hflow_1 : ∀ u ∈ ball (0 : U m) δ, flow 1 u = adjust i scR u := by
    intro u hu
    have huC : ofRealCLM m u ∈ ball (0 : UC m) δ := mem_ball_ofReal.mpr hu
    have hdz := hδ huC
    have hu_r : u ∈ ball (0 : U m) R_real := mem_ball_ofReal.mp (hz_sub _ huC).2.2.2
    have hfu_ball2 : fC_fn (ofRealCLM m u) ∈ ball (0 : UC m) R2 := by
      rw [mem_ball, dist_zero_right]
      have h1 : ‖fC_fn (ofRealCLM m u)‖ < R2 / 2 := hdz.2.2.2.trans_le (min_le_left _ _)
      linarith
    have hfu_ball_inv : fC_fn (ofRealCLM m u) ∈ ball (0 : UC m) R_inv := by
      rw [mem_ball, dist_zero_right]
      exact hdz.2.2.2.trans_le (min_le_right _ _)
    have hproj_fu : proj0 (fC_fn (ofRealCLM m u)) = proj0 (ofRealCLM m u) := by
      ext j; by_cases h : j = i <;> simp [proj0, fC_fn, h]
    have ha_fu : aC (fC_fn (ofRealCLM m u)) = aC (ofRealCLM m u) := by
      dsimp only [aC]; rw [hproj_fu]
    have hgf : gC (fC_fn (ofRealCLM m u)) = ofRealCLM m u := (hR1 (hz_sub _ huC).2.2.1).2.2.2.2.2.1
    have hsch := hKC_schroder_g (fC_fn (ofRealCLM m u)) hfu_ball2
    rw [hgf, ha_fu] at hsch
    have ha_slit : aC (ofRealCLM m u) ∈ Complex.slitPlane := (hR1 (hz_sub _ huC).2.2.1).2.2.2.2.2.2.2.1
    have ha_ne : aC (ofRealCLM m u) ≠ 0 := Complex.slitPlane_ne_zero ha_slit
    have hsc1 : scaleC 1 (ofRealCLM m u) = aC (ofRealCLM m u) := by
      dsimp only [scaleC]; rw [Complex.ofReal_one, one_mul, Complex.exp_log ha_ne]
    have hsk_eq : scaledK 1 (ofRealCLM m u) = K_C (fC_fn (ofRealCLM m u)) := by
      ext j
      by_cases h : j = i
      · subst h
        simp only [scaledK, Function.update_self, hsc1]
        rw [hsch, mul_div_cancel₀ _ ha_ne]
      · simp only [scaledK, K_C, fC_fn, Function.update_of_ne h]
    have hfl1 : flowC 1 (ofRealCLM m u) = fC_fn (ofRealCLM m u) := by
      dsimp only [flowC]
      rw [hsk_eq]
      exact (hRinv hfu_ball_inv).2.2.1
    dsimp only [flow]
    rw [hfl1, hfC_real u hu_r, reCLM_ofRealCLM]
  refine ⟨⟨flowC, flow, mult, δ, hδ_pos, hflowC_real, hflowC_cd, ?_, hflow_zero_pt, hflowC_zero_pt,
    hflow_joint_cd, hmult_joint_cd, hmult_pos, hflow_adjust, hflowC_pass, hflow_0, hflowC_0,
    hflow_1, hflowC_add, hflow_add⟩⟩
  intro τ hτ z hz
  have hin := (hflowC_in τ hτ z hz).1
  rw [mem_ball, dist_zero_right] at hin
  exact hin.trans_le (min_le_left _ _)


/-- Backwards-compatible alias for `V3`'s `swTarget β hβ0 hβ1 i b`. -/
abbrev SwFlowData {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < Real.pi / 2)
    (i : Fin m) (b : Bool) (r_tgt : ℝ) :=
  ScaleFlowData (m := m) i (swScale β hβ0 hβ1 i b) r_tgt

omit [NeZero m] in
/-- Construct `SwFlowData` for `V3.swTarget` via `exists_scaleFlowData`. -/
theorem exists_swFlowData {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < Real.pi / 2)
    (i : Fin m) (b : Bool) {r_tgt : ℝ} (hr_tgt : 0 < r_tgt) :
    Nonempty (SwFlowData (m := m) hβ0 hβ1 i b r_tgt) := by
  have : NeZero m := ⟨fun h => by subst h; exact Fin.elim0 i⟩
  have hsc := swScaleC_ofReal_and_smooth (m := m) hβ0 hβ1 i b
  exact exists_scaleFlowData i (swScale β hβ0 hβ1 i b) (swScaleC β i b)
    hsc.1 hsc.2.1 hsc.2.2
    ((swScale_near hβ0 hβ1 i b).mono fun _ h => h.1)
    (swScale_zero_gt_two hβ0 hβ1 i b) hr_tgt

end FlowBuild

end MinkowskiBilliard.V4
