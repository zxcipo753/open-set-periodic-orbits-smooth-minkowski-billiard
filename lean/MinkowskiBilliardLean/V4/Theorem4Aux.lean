module

public import MinkowskiBilliardLean.V4.AnalyticGerms
public import MinkowskiBilliardLean.V4.SpecGate
public import MinkowskiBilliardLean.V3.Theorem4
public import Mathlib.MeasureTheory.Function.Jacobian

/-! Modular geometric, analytic, and density-point helpers for `V4.Theorem4`. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function Metric MeasureTheory
open scoped ContDiff
namespace MinkowskiBilliard.V4

open V3

variable {d : ℕ}

/-- Linear equivalence between `Parameters d = Fin (2 * (d - 1)) → ℝ` and
`(Fin (d - 1) → ℝ) × (Fin (d - 1) → ℝ)`. -/
def paramEquiv (d : ℕ) : Parameters d ≃L[ℝ] (Fin (d - 1) → ℝ) × (Fin (d - 1) → ℝ) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun x =>
        (fun i : Fin (d - 1) => x ⟨i.1, by omega⟩,
         fun i : Fin (d - 1) => x ⟨(d - 1) + i.1, by omega⟩)
      invFun := fun p j =>
        if h : j.1 < d - 1 then p.1 ⟨j.1, h⟩
        else p.2 ⟨j.1 - (d - 1), by omega⟩
      map_add' := fun _ _ => by ext i <;> rfl
      map_smul' := fun _ _ => by ext i <;> rfl
      left_inv := fun x => by
        ext j
        by_cases h : j.1 < d - 1
        · simp [h]
        · have hj : d - 1 + (j.1 - (d - 1)) = j.1 := by omega
          simp [h, hj]
      right_inv := fun p => by
        ext i
        · simp [i.2]
        · have hnot : ¬ ((d - 1) + i.1 < d - 1) := by omega
          have hsub : (d - 1) + i.1 - (d - 1) = i.1 := by omega
          simp [hnot, hsub] }

/-- Construct the dual smooth norm `F'` from `H'`, establishing full duality in both directions. -/
lemma dual_of_dual (hd : 2 ≤ d) {H' : Gauge d} (hH' : SmoothNorm H') :
    ∃ F' : Gauge d, SmoothNorm F' ∧ dualBody F' = closure (Polar.ball H') ∧
      Chord.Dual F' H' ∧ Chord.Dual H' F' := by
  obtain ⟨F', hF', _, hHF⟩ := Polar.dual_body hd hH'
  obtain ⟨H'', hH'', hdualF', hFH''⟩ := Polar.dual_body hd hF'
  have hH_eq : H'' = H' := by
    ext x
    by_cases hx : x = 0
    · simp [hx]
    · have hpos : 0 < H' x := hH'.pos hx
      let p : V d := (H' x)⁻¹ • x
      have hp1 : H' p = 1 := by
        simp [p, map_smul_eq_mul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne']
      obtain ⟨hFv, hmom⟩ := hHF p hp1
      have hmv : momVector F' (momVector H' p) = p := by
        change (InnerProductSpace.toDual ℝ (V d)).symm (momentum F' (momVector H' p)) = p
        rw [hmom]
        exact (InnerProductSpace.toDual ℝ (V d)).symm_apply_apply p
      have hH''p : H'' p = 1 := by
        simpa [hmv] using (hFH'' (momVector H' p) hFv).1
      have hxp : x = H' x • p := by
        simp [p, smul_smul, mul_inv_cancel₀ hpos.ne']
      conv_lhs => rw [hxp]
      rw [map_smul_eq_mul, Real.norm_of_nonneg hpos.le, hH''p, mul_one]
  subst hH_eq
  exact ⟨F', hF', hdualF', hFH'', hHF⟩

/-- Given `F`, obtain its dual norm `H` with duality in BOTH directions. -/
lemma dual_pair_of_norm (hd : 2 ≤ d) {F : Gauge d} (hF : SmoothNorm F) :
    ∃ H : Gauge d, SmoothNorm H ∧ dualBody F = closure (Polar.ball H) ∧
      Chord.Dual F H ∧ Chord.Dual H F := by
  obtain ⟨H, hH, hdualF, hFH⟩ := Polar.dual_body hd hF
  obtain ⟨F₀, hF₀, hdualF₀, hF₀H, hHF₀⟩ := dual_of_dual hd hH
  have hF_eq : F₀ = F := by
    have hcl_eq : closure (Polar.ball F₀) = closure (Polar.ball F) := by
      ext x
      rw [Polar.ball_closure hF₀, Polar.ball_closure hF]
      simp only [Set.mem_ofPred_eq]
      constructor <;> intro hx
      · by_contra hgt
        push Not at hgt
        have hx_ne : x ≠ 0 := by intro h0; simp [h0] at hgt; linarith
        let v : V d := (F x)⁻¹ • x
        have hv1 : F v = 1 := by
          simp [v, map_smul_eq_mul, Real.norm_of_nonneg (inv_nonneg.mpr (hF.pos hx_ne).le),
            inv_mul_cancel₀ (hF.pos hx_ne).ne']
        let p := momVector F v
        have hp_dual : p ∈ dualBody F := by
          rw [hdualF, Polar.ball_closure hH]; exact (hFH v hv1).1.le
        have hp_dual0 : p ∈ dualBody F₀ := by rwa [hdualF₀, ← hdualF]
        have hle : inner ℝ p x ≤ F₀ x := hp_dual0 x
        have heq : inner ℝ p x = F x := by
          have h1 : inner ℝ p v = 1 := by
            have hpv : inner ℝ p v = momentum F v v := by simp [p, momVector]
            rw [hpv, hF.euler (unit_ne_zero hv1), hv1]
          have hx_eq : x = F x • v := by simp [v, smul_smul, mul_inv_cancel₀ (hF.pos hx_ne).ne']
          conv_lhs => rw [hx_eq]
          rw [real_inner_smul_right, h1, mul_one]
        linarith
      · by_contra hgt
        push Not at hgt
        have hx_ne : x ≠ 0 := by intro h0; simp [h0] at hgt; linarith
        let v : V d := (F₀ x)⁻¹ • x
        have hv1 : F₀ v = 1 := by
          simp [v, map_smul_eq_mul, Real.norm_of_nonneg (inv_nonneg.mpr (hF₀.pos hx_ne).le),
            inv_mul_cancel₀ (hF₀.pos hx_ne).ne']
        let p := momVector F₀ v
        have hp_dual0 : p ∈ dualBody F₀ := by
          rw [hdualF₀, Polar.ball_closure hH]; exact (hF₀H v hv1).1.le
        have hp_dual : p ∈ dualBody F := by rwa [hdualF, ← hdualF₀]
        have hle : inner ℝ p x ≤ F x := hp_dual x
        have heq : inner ℝ p x = F₀ x := by
          have h1 : inner ℝ p v = 1 := by
            have hpv : inner ℝ p v = momentum F₀ v v := by simp [p, momVector]
            rw [hpv, hF₀.euler (unit_ne_zero hv1), hv1]
          have hx_eq : x = F₀ x • v := by simp [v, smul_smul, mul_inv_cancel₀ (hF₀.pos hx_ne).ne']
          conv_lhs => rw [hx_eq]
          rw [real_inner_smul_right, h1, mul_one]
        linarith
    ext x
    by_cases hx : x = 0
    · simp [hx]
    · have hpos0 : 0 < F₀ x := hF₀.pos hx
      have hpos1 : 0 < F x := hF.pos hx
      have h1 : (F₀ x)⁻¹ • x ∈ closure (Polar.ball F) := by
        rw [← hcl_eq, Polar.ball_closure hF₀]
        simp [map_smul_eq_mul, Real.norm_of_nonneg (inv_nonneg.mpr hpos0.le), inv_mul_cancel₀ hpos0.ne']
      have h2 : (F x)⁻¹ • x ∈ closure (Polar.ball F₀) := by
        rw [hcl_eq, Polar.ball_closure hF]
        simp [map_smul_eq_mul, Real.norm_of_nonneg (inv_nonneg.mpr hpos1.le), inv_mul_cancel₀ hpos1.ne']
      rw [Polar.ball_closure hF] at h1
      rw [Polar.ball_closure hF₀] at h2
      simp only [Set.mem_ofPred_eq, map_smul_eq_mul, Real.norm_of_nonneg (inv_nonneg.mpr hpos0.le),
        Real.norm_of_nonneg (inv_nonneg.mpr hpos1.le)] at h1 h2
      have ha : F x ≤ F₀ x := by
        have := mul_le_mul_of_nonneg_left h1 hpos0.le
        rwa [← mul_assoc, mul_inv_cancel₀ hpos0.ne', one_mul, mul_one] at this
      have hb : F₀ x ≤ F x := by
        have := mul_le_mul_of_nonneg_left h2 hpos1.le
        rwa [← mul_assoc, mul_inv_cancel₀ hpos1.ne', one_mul, mul_one] at this
      exact le_antisymm hb ha
  subst hF_eq
  exact ⟨H, hH, hdualF, hFH, hHF₀⟩

/-- The frontier of `closure (Polar.ball H)` is `{p | H p = 1}`. -/
lemma frontier_closure_ball_eq {H : Gauge d} (hH : SmoothNorm H) :
    frontier (closure (Polar.ball H)) = {p | H p = 1} := by
  have hopen : IsOpen (Polar.ball H) :=
    isOpen_lt H.convexOn.locallyLipschitz.continuous continuous_const
  have hcl : closure (Polar.ball H) = {x | H x ≤ 1} := Polar.ball_closure hH
  have hint : interior (closure (Polar.ball H)) = Polar.ball H := by
    refine subset_antisymm ?_ (interior_maximal subset_closure hopen)
    intro x hx
    rw [mem_interior_iff_mem_nhds] at hx
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hx
    by_contra hnot
    have hge : 1 ≤ H x := not_lt.mp hnot
    have hx_ne : x ≠ 0 := by intro h0; simp [h0] at hge; linarith
    let t : ℝ := 1 + r / (2 * ‖x‖)
    have ht : 1 < t := by
      have : 0 < r / (2 * ‖x‖) := div_pos hr (mul_pos two_pos (norm_pos_iff.mpr hx_ne))
      linarith
    have hmem : t • x ∈ Metric.ball x r := by
      rw [Metric.mem_ball, dist_eq_norm]
      have : t • x - x = (r / (2 * ‖x‖)) • x := by dsimp [t]; module
      rw [this, norm_smul, Real.norm_of_nonneg (div_nonneg hr.le (by positivity))]
      have hcalc : r / (2 * ‖x‖) * ‖x‖ = r / 2 := by field_simp [norm_ne_zero_iff.mpr hx_ne]
      linarith
    have hle : H (t • x) ≤ 1 := by
      have := hball hmem
      rwa [hcl] at this
    rw [map_smul_eq_mul, Real.norm_of_nonneg (by linarith)] at hle
    nlinarith
  ext x
  rw [frontier, closure_closure, hint, hcl]
  simp only [Set.mem_sdiff, Set.mem_ofPred_eq, Polar.ball]
  exact ⟨fun ⟨h1, h2⟩ => le_antisymm h1 (not_lt.mp h2), fun h => ⟨h.le, not_lt.mpr h.ge⟩⟩

/-- Every `SmoothNorm H` is a `StrongGauge`. -/
lemma strongGauge_of_smoothNorm {H : Gauge d} (hH : SmoothNorm H) :
    StrongGauge (H : V d → ℝ) :=
  ⟨fun t ht x => by rw [map_smul_eq_mul, Real.norm_of_nonneg ht],
    fun x hx => (hH.2.2 x hx).1, fun x hx => hH.pos hx, fun x hx v hv => (hH.2.2 x hx).2 v hv⟩

/-- Positive-homogeneous local agreement lifts from `u = ‖x₀‖⁻¹ • x₀` to `x₀`. -/
lemma eventuallyEq_of_hom_unit {f g : V d → ℝ} {x₀ : V d} (hx₀ : x₀ ≠ 0)
    (hf_hom : ∀ t : ℝ, 0 ≤ t → ∀ x, f (t • x) = t * f x)
    (hg_hom : ∀ᶠ y in 𝓝 (‖x₀‖⁻¹ • x₀), ∀ a : ℝ, 0 < a → g (a • y) = a * g y)
    (heq : f =ᶠ[𝓝 (‖x₀‖⁻¹ • x₀)] g) :
    f =ᶠ[𝓝 x₀] g := by
  have ha : 0 < ‖x₀‖ := norm_pos_iff.mpr hx₀
  have hcont : Tendsto (fun x : V d => ‖x₀‖⁻¹ • x) (𝓝 x₀) (𝓝 (‖x₀‖⁻¹ • x₀)) :=
    (continuous_const_smul ‖x₀‖⁻¹).continuousAt.tendsto
  filter_upwards [hcont.eventually (heq.and hg_hom)] with x ⟨hfg, hgh⟩
  have hx_eq : x = ‖x₀‖ • (‖x₀‖⁻¹ • x) := by
    rw [smul_smul, mul_inv_cancel₀ ha.ne', one_smul]
  calc f x = f (‖x₀‖ • (‖x₀‖⁻¹ • x)) := by rw [← hx_eq]
    _ = ‖x₀‖ * f (‖x₀‖⁻¹ • x) := hf_hom ‖x₀‖ ha.le _
    _ = ‖x₀‖ * g (‖x₀‖⁻¹ • x) := by rw [hfg]
    _ = g (‖x₀‖ • (‖x₀‖⁻¹ • x)) := (hgh ‖x₀‖ ha).symm
    _ = g x := by rw [← hx_eq]

/-- Positive-homogeneous analyticity lifts from `u = ‖x₀‖⁻¹ • x₀` to `x₀`. -/
lemma contDiffAt_omega_of_hom_unit {g : V d → ℝ} {x₀ : V d} (hx₀ : x₀ ≠ 0)
    (hg_om : ContDiffAt ℝ ω g (‖x₀‖⁻¹ • x₀))
    (hg_hom : ∀ᶠ y in 𝓝 (‖x₀‖⁻¹ • x₀), ∀ a : ℝ, 0 < a → g (a • y) = a * g y) :
    ContDiffAt ℝ ω g x₀ := by
  have ha : 0 < ‖x₀‖ := norm_pos_iff.mpr hx₀
  have heq : g =ᶠ[𝓝 x₀] fun x => ‖x₀‖ * g (‖x₀‖⁻¹ • x) := by
    have hcont : Tendsto (fun x : V d => ‖x₀‖⁻¹ • x) (𝓝 x₀) (𝓝 (‖x₀‖⁻¹ • x₀)) :=
      (continuous_const_smul ‖x₀‖⁻¹).continuousAt.tendsto
    filter_upwards [hcont.eventually hg_hom] with x hgh
    have hx : x = ‖x₀‖ • (‖x₀‖⁻¹ • x) := by rw [smul_smul, mul_inv_cancel₀ ha.ne', one_smul]
    conv_lhs => rw [hx]; exact hgh _ ha
  exact (contDiffAt_const.mul (ContDiffAt.comp (g := g) x₀ hg_om (contDiffAt_id.const_smul _))).congr_of_eventuallyEq heq

/-- Positive-homogeneous infinite-order jet match lifts from `u = ‖x₀‖⁻¹ • x₀` to `x₀`. -/
lemma iteratedFDeriv_eq_of_hom_unit {f g : V d → ℝ} {x₀ : V d} (hx₀ : x₀ ≠ 0)
    (hf_sm : ContDiffAt ℝ ∞ f (‖x₀‖⁻¹ • x₀)) (hg_sm : ContDiffAt ℝ ∞ g (‖x₀‖⁻¹ • x₀))
    (hf_hom : ∀ t : ℝ, 0 ≤ t → ∀ x, f (t • x) = t * f x)
    (hg_hom : ∀ᶠ y in 𝓝 (‖x₀‖⁻¹ • x₀), ∀ a : ℝ, 0 < a → g (a • y) = a * g y)
    (hjet : ∀ k, iteratedFDeriv ℝ k g (‖x₀‖⁻¹ • x₀) = iteratedFDeriv ℝ k f (‖x₀‖⁻¹ • x₀)) :
    ∀ k, iteratedFDeriv ℝ k g x₀ = iteratedFDeriv ℝ k f x₀ := by
  have ha : 0 < ‖x₀‖ := norm_pos_iff.mpr hx₀
  let u : V d := ‖x₀‖⁻¹ • x₀
  let sc : V d → V d := fun x => ‖x₀‖⁻¹ • x
  have hsc_sm : ContDiffAt ℝ ∞ sc x₀ := contDiffAt_id.const_smul _
  have hrel : ∀ᶠ x in 𝓝 x₀, g x - f x = ‖x₀‖ * (g (sc x) - f (sc x)) := by
    have hcont : Tendsto sc (𝓝 x₀) (𝓝 u) := hsc_sm.continuousAt.tendsto
    filter_upwards [hcont.eventually hg_hom] with x hgh
    have hx_eq : x = ‖x₀‖ • sc x := by simp [sc, smul_smul, mul_inv_cancel₀ ha.ne']
    have hgx : g x = ‖x₀‖ * g (sc x) := by conv_lhs => rw [hx_eq]; exact hgh ‖x₀‖ ha
    have hfx : f x = ‖x₀‖ * f (sc x) := by conv_lhs => rw [hx_eq]; exact hf_hom ‖x₀‖ ha.le _
    rw [hgx, hfx]; ring
  have hg_sm_x₀ : ContDiffAt ℝ ∞ g x₀ := by
    have hgx : g =ᶠ[𝓝 x₀] fun x => ‖x₀‖ * g (sc x) := by
      have hcont : Tendsto sc (𝓝 x₀) (𝓝 u) := hsc_sm.continuousAt.tendsto
      filter_upwards [hcont.eventually hg_hom] with x hgh
      have hx_eq : x = ‖x₀‖ • sc x := by simp [sc, smul_smul, mul_inv_cancel₀ ha.ne']
      conv_lhs => rw [hx_eq]; exact hgh ‖x₀‖ ha
    exact (contDiffAt_const.mul (ContDiffAt.comp (g := g) x₀ hg_sm hsc_sm)).congr_of_eventuallyEq hgx
  have hf_sm_x₀ : ContDiffAt ℝ ∞ f x₀ := by
    have hfx : f =ᶠ[𝓝 x₀] fun x => ‖x₀‖ * f (sc x) :=
      Eventually.of_forall fun x => by
        have hx_eq : x = ‖x₀‖ • sc x := by simp [sc, smul_smul, mul_inv_cancel₀ ha.ne']
        conv_lhs => rw [hx_eq]; exact hf_hom ‖x₀‖ ha.le _
    exact (contDiffAt_const.mul (ContDiffAt.comp (g := f) x₀ hf_sm hsc_sm)).congr_of_eventuallyEq hfx
  intro k
  have hvan_u : V3.VanishThrough (fun y => g y - f y) u k := fun j _ => by
    change iteratedFDeriv ℝ j (g - f) u = 0
    rw [iteratedFDeriv_sub_at j (hg_sm.of_le (by simp : (j : ℕ∞ω) ≤ ∞))
      (hf_sm.of_le (by simp : (j : ℕ∞ω) ≤ ∞)), hjet j, sub_self]
  have hvan_comp : V3.VanishThrough (fun x => g (sc x) - f (sc x)) x₀ k :=
    V3.VanishThrough.comp (f := fun y => g y - f y) (τ := sc) (hg_sm.sub hf_sm) hsc_sm hvan_u
  have hvan_mul := hvan_comp.bilinear_right (ContinuousLinearMap.mul ℝ ℝ)
    (contDiffAt_const (c := ‖x₀‖))
    ((ContDiffAt.comp (g := g) x₀ hg_sm hsc_sm).sub (ContDiffAt.comp (g := f) x₀ hf_sm hsc_sm))
  have h0 : iteratedFDeriv ℝ k (g - f) x₀ = 0 :=
    (hvan_mul.congr (hrel.mono fun _ h => h.symm)) k le_rfl
  have hsub := iteratedFDeriv_sub_at k (hg_sm_x₀.of_le (by simp : (k : ℕ∞ω) ≤ ∞))
    (hf_sm_x₀.of_le (by simp : (k : ℕ∞ω) ≤ ∞))
  exact sub_eq_zero.mp (hsub.symm.trans h0)

/-- Infinite-order jet match for `toDual.symm (fderiv g (Z z))` vs `toDual.symm (fderiv μ (Z_act z))`. -/
lemma jet_grad_match {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g μ : V d → ℝ} {Z Z_act : E → V d}
    (hZ0 : Z 0 = Z_act 0)
    (hg_sm : ContDiffAt ℝ ∞ g (Z 0)) (hμ_sm : ContDiffAt ℝ ∞ μ (Z 0))
    (hZ_sm : ContDiffAt ℝ ∞ Z 0) (hZa_sm : ContDiffAt ℝ ∞ Z_act 0)
    (hg_jet : ∀ k, iteratedFDeriv ℝ k g (Z 0) = iteratedFDeriv ℝ k μ (Z 0))
    (hZ_jet : ∀ k, iteratedFDeriv ℝ k Z 0 = iteratedFDeriv ℝ k Z_act 0) :
    ∀ k, iteratedFDeriv ℝ k (fun z => (InnerProductSpace.toDual ℝ (V d)).symm (fderiv ℝ g (Z z))) 0 =
      iteratedFDeriv ℝ k (fun z => (InnerProductSpace.toDual ℝ (V d)).symm (fderiv ℝ μ (Z_act z))) 0 := by
  intro k
  let toVec := (InnerProductSpace.toDual ℝ (V d)).symm
  have hfd_van : V3.VanishThrough (fun p => fderiv ℝ g p - fderiv ℝ μ p) (Z 0) k := by
    have hdiff_van : V3.VanishThrough (fun p => g p - μ p) (Z 0) (k + 1) := fun m _ => by
      change iteratedFDeriv ℝ m (g - μ) (Z 0) = 0
      rw [iteratedFDeriv_sub_at m (hg_sm.of_le (by simp : (m : ℕ∞ω) ≤ ∞))
        (hμ_sm.of_le (by simp : (m : ℕ∞ω) ≤ ∞)), hg_jet m, sub_self]
    have hfd_eq : fderiv ℝ (fun p => g p - μ p) =ᶠ[𝓝 (Z 0)] fun p => fderiv ℝ g p - fderiv ℝ μ p := by
      filter_upwards [(hg_sm.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).eventually (by simp),
        (hμ_sm.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).eventually (by simp)] with p hp1 hp2
      exact fderiv_fun_sub (hp1.differentiableAt one_ne_zero) (hp2.differentiableAt one_ne_zero)
    exact (V3.VanishThrough.to_fderiv hdiff_van).congr hfd_eq
  have h1 : V3.VanishThrough (fun z => fderiv ℝ g (Z z) - fderiv ℝ μ (Z z)) 0 k :=
    V3.VanishThrough.comp (f := fun p => fderiv ℝ g p - fderiv ℝ μ p) (τ := Z)
      ((hg_sm.fderiv_right (by simp)).sub (hμ_sm.fderiv_right (by simp))) hZ_sm hfd_van
  have h2 : V3.VanishThrough (fun z => fderiv ℝ μ (Z z) - fderiv ℝ μ (Z_act z)) 0 k := by
    have hZdiff : V3.VanishThrough (fun z => Z z - Z_act z) 0 k := fun m _ => by
      change iteratedFDeriv ℝ m (Z - Z_act) 0 = 0
      rw [iteratedFDeriv_sub_at m (hZ_sm.of_le (by simp : (m : ℕ∞ω) ≤ ∞))
        (hZa_sm.of_le (by simp : (m : ℕ∞ω) ≤ ∞)), hZ_jet m, sub_self]
    exact hZdiff.postcomp hZ_sm hZa_sm ((hZ0 ▸ hμ_sm).fderiv_right (by simp))
  have h1_sm : ContDiffAt ℝ ∞ (fun z => fderiv ℝ g (Z z) - fderiv ℝ μ (Z z)) 0 :=
    ((hg_sm.fderiv_right (by simp)).comp 0 hZ_sm).sub ((hμ_sm.fderiv_right (by simp)).comp 0 hZ_sm)
  have h2_sm : ContDiffAt ℝ ∞ (fun z => fderiv ℝ μ (Z z) - fderiv ℝ μ (Z_act z)) 0 :=
    ((hμ_sm.fderiv_right (by simp)).comp 0 hZ_sm).sub (((hZ0 ▸ hμ_sm).fderiv_right (by simp)).comp 0 hZa_sm)
  have hsum : V3.VanishThrough (fun z => fderiv ℝ g (Z z) - fderiv ℝ μ (Z_act z)) 0 k := by
    have heq : (fun z => fderiv ℝ g (Z z) - fderiv ℝ μ (Z_act z)) =
        fun z => (fderiv ℝ g (Z z) - fderiv ℝ μ (Z z)) + (fderiv ℝ μ (Z z) - fderiv ℝ μ (Z_act z)) := by
      ext z; abel_nf
    rw [heq]; exact h1.add h1_sm h2_sm h2
  have h3 := hsum.postcomp
    ((hg_sm.fderiv_right (by simp)).comp 0 hZ_sm)
    (((hZ0 ▸ hμ_sm).fderiv_right (by simp)).comp 0 hZa_sm)
    (toVec.contDiff.contDiffAt : ContDiffAt ℝ ∞ (fun T : V d →L[ℝ] ℝ => toVec T) _)
  have h0 : iteratedFDeriv ℝ k ((fun z => toVec (fderiv ℝ g (Z z))) -
      (fun z => toVec (fderiv ℝ μ (Z_act z)))) 0 = 0 := h3 k le_rfl
  have hsm1 : ContDiffAt ℝ ∞ (fun z => toVec (fderiv ℝ g (Z z))) 0 :=
    toVec.contDiff.contDiffAt.comp 0 ((hg_sm.fderiv_right (by simp)).comp 0 hZ_sm)
  have hsm2 : ContDiffAt ℝ ∞ (fun z => toVec (fderiv ℝ μ (Z_act z))) 0 :=
    toVec.contDiff.contDiffAt.comp 0 (((hZ0 ▸ hμ_sm).fderiv_right (by simp)).comp 0 hZa_sm)
  have hsub := iteratedFDeriv_sub_at k (hsm1.of_le (by simp : (k : ℕ∞ω) ≤ ∞))
    (hsm2.of_le (by simp : (k : ℕ∞ω) ≤ ∞))
  exact sub_eq_zero.mp (hsub.symm.trans h0)

/-- Two regular defining functions of `Ω` at the same boundary point have identical tangent kernel. -/
lemma defining_ker_eq {Ω : Set (V d)} {x T : V d} {g₁ g₂ : V d → ℝ}
    (h₁ : Defining Ω x g₁) (h₂ : Defining Ω x g₂) (hT : fderiv ℝ g₁ x T = 0) :
    fderiv ℝ g₂ x T = 0 := by
  by_contra hnz
  obtain ⟨v₀, hv₀⟩ : ∃ v₀, fderiv ℝ g₁ x v₀ ≠ 0 := by
    by_contra h; push Not at h; exact h₁.2.1 (ContinuousLinearMap.ext h)
  let sgn : ℝ := if fderiv ℝ g₂ x T < 0 then 1 else -1
  have h_g2T : fderiv ℝ g₂ x (sgn • T) < 0 := by
    rw [map_smul, smul_eq_mul]
    dsimp only [sgn]
    split_ifs with hlt
    · linarith
    · have : 0 < fderiv ℝ g₂ x T := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hnz)
      linarith
  let sgn2 : ℝ := if 0 < fderiv ℝ g₁ x v₀ then 1 else -1
  have h_g1v : 0 < fderiv ℝ g₁ x (sgn2 • v₀) := by
    rw [map_smul, smul_eq_mul]
    dsimp only [sgn2]
    split_ifs with hgt
    · linarith
    · have : fderiv ℝ g₁ x v₀ < 0 := lt_of_le_of_ne (not_lt.mp hgt) hv₀
      linarith
  let a := -(fderiv ℝ g₂ x (sgn • T))
  let b := |fderiv ℝ g₂ x (sgn2 • v₀)| + 1
  let δ : ℝ := a / (2 * b)
  have hδ_pos : 0 < δ := div_pos (by linarith) (by positivity)
  let w : V d := sgn • T + δ • (sgn2 • v₀)
  have hg2_w : fderiv ℝ g₂ x w < 0 := by
    have hadd : fderiv ℝ g₂ x w = fderiv ℝ g₂ x (sgn • T) + δ * fderiv ℝ g₂ x (sgn2 • v₀) := by
      simp only [w, map_add, map_smul, smul_eq_mul]
    have hle : δ * fderiv ℝ g₂ x (sgn2 • v₀) ≤ δ * b :=
      mul_le_mul_of_nonneg_left (le_trans (le_abs_self _) (by linarith)) hδ_pos.le
    have hδb : δ * b = a / 2 := by dsimp [δ]; field_simp [show b ≠ 0 by positivity]
    linarith
  have hg1_w : 0 < fderiv ℝ g₁ x w := by
    have hadd : fderiv ℝ g₁ x w = fderiv ℝ g₁ x (sgn • T) + δ * fderiv ℝ g₁ x (sgn2 • v₀) := by
      simp only [w, map_add, map_smul, smul_eq_mul]
    have h0 : fderiv ℝ g₁ x (sgn • T) = 0 := by rw [map_smul, hT, smul_zero]
    rw [hadd, h0, zero_add]
    exact mul_pos hδ_pos h_g1v
  have hev_in : ∀ᶠ t : ℝ in 𝓝[>] 0, x + t • w ∈ Ω := h₂.enters hg2_w
  have hev_out : ∀ᶠ t : ℝ in 𝓝[>] 0, x + t • w ∉ Ω := by
    have hline : HasDerivAt (fun t : ℝ => x + t • w) w 0 := by
      simpa using (hasDerivAt_const (0 : ℝ) x).fun_add ((hasDerivAt_id (0 : ℝ)).smul_const w)
    have hfg1 : HasFDerivAt g₁ (fderiv ℝ g₁ x) (x + (0 : ℝ) • w) := by
      rw [zero_smul, add_zero]
      exact (h₁.2.2.self_of_nhds.1.differentiableAt (by simp)).hasFDerivAt
    have hd_line : HasDerivAt (fun t : ℝ => g₁ (x + t • w)) (fderiv ℝ g₁ x w) 0 :=
      hfg1.comp_hasDerivAt (0 : ℝ) hline
    have hlim : Tendsto (fun t : ℝ => t⁻¹ * g₁ (x + t • w)) (𝓝[>] 0) (𝓝 (fderiv ℝ g₁ x w)) := by
      have hts := hd_line.tendsto_slope_zero_right
      simpa [slope_def_field, h₁.1, div_eq_inv_mul] using hts
    have hcont : Tendsto (fun t : ℝ => x + t • w) (𝓝[>] 0) (𝓝 x) :=
      (((continuous_const_add x).comp (continuous_id.smul continuous_const)).continuousAt (x := (0 : ℝ))).tendsto.mono_left
        nhdsWithin_le_nhds |>.mono_right (by simp)
    filter_upwards [self_mem_nhdsWithin, hlim.eventually (lt_mem_nhds hg1_w),
      hcont.eventually h₁.2.2] with t ht hq hmem
    rw [hmem.2, not_lt]
    have hpos := mul_pos ht hq
    rw [← mul_assoc, mul_inv_cancel₀ ht.ne', one_mul] at hpos
    exact hpos.le
  obtain ⟨t, ht_in, ht_out⟩ := (hev_in.and hev_out).exists
  exact ht_out ht_in

/-- If `μ` is a `StrongGauge` defining `Ω = body μ o` at `x` (`μ(x - o) = 1`), and `v ≠ 0` enters `Ω`
along `(0, t)`, then `fderiv ℝ μ (x - o) v < 0`. -/
lemma strongGauge_fderiv_neg_of_chord {μ : V d → ℝ} (hμ : StrongGauge μ) {o x v : V d}
    (hμ1 : μ (x - o) = 1) (hv_nz : v ≠ 0) {t : ℝ} (ht : 0 < t)
    (hin : ∀ s ∈ Ioo (0 : ℝ) t, μ (x + s • v - o) < 1) :
    fderiv ℝ μ (x - o) v < 0 := by
  have hx_ne : x - o ≠ 0 := fun h0 => by rw [h0, hμ.zero] at hμ1; norm_num at hμ1
  have hdef := hμ.defining hμ1 (o := o)
  let g : V d → ℝ := fun y => μ (y - o) - 1
  have hg_fd : fderiv ℝ g x = fderiv ℝ μ (x - o) := by
    have hchain := (((hμ.smooth _ hx_ne).differentiableAt (by simp)).hasFDerivAt.comp x
      ((hasFDerivAt_id x).fun_sub (hasFDerivAt_const o x))).fun_sub (hasFDerivAt_const (1 : ℝ) x)
    simpa [g] using hchain.fderiv
  rw [← hg_fd]
  have hline : ∀ s : ℝ, HasDerivAt (fun r : ℝ => x + r • v) v s := fun s => by
    simpa using (hasDerivAt_const s x).fun_add ((hasDerivAt_id s).smul_const v)
  have hle0 : fderiv ℝ g x v ≤ 0 := by
    by_contra hpos
    push Not at hpos
    have hfg0 : HasFDerivAt g (fderiv ℝ g x) (x + (0 : ℝ) • v) := by
      rw [zero_smul, add_zero]
      exact (hdef.1.2.2.self_of_nhds.1.differentiableAt (by simp)).hasFDerivAt
    have hd0 : HasDerivAt (fun s : ℝ => g (x + s • v)) (fderiv ℝ g x v) 0 :=
      HasFDerivAt.comp_hasDerivAt (l := g) (0 : ℝ) hfg0 (hline 0)
    have hlim : Tendsto (fun s : ℝ => s⁻¹ * g (x + s • v)) (𝓝[>] 0) (𝓝 (fderiv ℝ g x v)) := by
      have hts := hd0.tendsto_slope_zero_right
      have hg0 : g x = 0 := by simp [g, hμ1]
      simpa [slope_def_field, hg0, div_eq_inv_mul] using hts
    have hbot : ∀ᶠ s in 𝓝[>] (0 : ℝ), s ∈ Ioo (0 : ℝ) t ∧ 0 < s⁻¹ * g (x + s • v) :=
      Filter.inter_mem (Ioo_mem_nhdsGT ht) (hlim.eventually (lt_mem_nhds hpos))
    obtain ⟨s, hs1, hs2⟩ := hbot.exists
    have hmul := mul_pos hs1.1 hs2
    rw [← mul_assoc, mul_inv_cancel₀ hs1.1.ne', one_mul] at hmul
    linarith [hin s hs1]
  have hne0 : fderiv ℝ g x v ≠ 0 := by
    intro hzero
    have hpos_hess : 0 < hessianDiag g x v := hdef.2 v hv_nz hzero
    let φs : ℝ → ℝ := fun s => g (x + s • v)
    let ψs : ℝ → ℝ := fun s => fderiv ℝ g (x + s • v) v
    have hφ_deriv : ∀ᶠ s in 𝓝 (0 : ℝ), HasDerivAt φs (ψs s) s := by
      have hcont : Tendsto (fun s : ℝ => x + s • v) (𝓝 0) (𝓝 x) :=
        ((continuous_const_add x).comp (continuous_id.smul continuous_const)).continuousAt (x := (0 : ℝ)) |>.tendsto.mono_right (by simp)
      filter_upwards [hcont.eventually hdef.1.2.2] with s hs
      exact (hs.1.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt s (hline s)
    have hψ_deriv : HasDerivAt ψs (hessianDiag g x v) 0 := by
      have hfd_sm : ContDiffAt ℝ ∞ (fderiv ℝ g) x := hdef.1.2.2.self_of_nhds.1.fderiv_right (by simp)
      have hffd : HasFDerivAt (fderiv ℝ g) (fderiv ℝ (fderiv ℝ g) x) (x + (0 : ℝ) • v) := by
        rw [zero_smul, add_zero]; exact (hfd_sm.differentiableAt (by simp)).hasFDerivAt
      have h1 : HasDerivAt (fun s : ℝ => fderiv ℝ g (x + s • v)) (fderiv ℝ (fderiv ℝ g) x v) 0 :=
        hffd.comp_hasDerivAt (0 : ℝ) (hline 0)
      simpa [ψs, hessianDiag] using h1.clm_apply (hasDerivAt_const (0 : ℝ) v)
    have hψ0 : ψs 0 = 0 := by simpa [ψs] using hzero
    have hψ_pos_ev : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < ψs s := by
      have hlim : Tendsto (fun s : ℝ => s⁻¹ * ψs s) (𝓝[>] 0) (𝓝 (hessianDiag g x v)) := by
        have hts := hψ_deriv.tendsto_slope_zero_right
        simpa [slope_def_field, hψ0, div_eq_inv_mul] using hts
      filter_upwards [self_mem_nhdsWithin, hlim.eventually (lt_mem_nhds hpos_hess)] with s hs hq
      have hmul := mul_pos hs hq
      rwa [← mul_assoc, mul_inv_cancel₀ hs.ne', one_mul] at hmul
    obtain ⟨δ₀, hδ₀_pos, hδ₀_all⟩ := Metric.mem_nhds_iff.mp hφ_deriv
    obtain ⟨δ₁, hδ₁_pos, hδ₁_ball⟩ := Metric.mem_nhdsWithin_iff.mp hψ_pos_ev
    have hδ₁_pos_ψ : ∀ {s : ℝ}, 0 < s → s < δ₁ → 0 < ψs s := fun hs1 hs2 =>
      hδ₁_ball ⟨by rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_of_pos hs1]; exact hs2, hs1⟩
    let s₀ := min (min (δ₀ / 2) (δ₁ / 2)) (t / 2)
    have hs₀_pos : 0 < s₀ := lt_min (lt_min (half_pos hδ₀_pos) (half_pos hδ₁_pos)) (half_pos ht)
    have hs₀_lt_t : s₀ < t := (min_le_right _ _).trans_lt (half_lt_self ht)
    have hφ_in : ∀ s ∈ Icc 0 s₀, HasDerivAt φs (ψs s) s := fun s hs =>
      hδ₀_all (by
        rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_of_nonneg hs.1]
        exact hs.2.trans_lt (((min_le_left _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hδ₀_pos)))
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope φs ψs hs₀_pos
      (fun s hs => (hφ_in s hs).continuousAt.continuousWithinAt)
      (fun s hs => hφ_in s (Ioo_subset_Icc_self hs))
    have hφ0 : φs 0 = 0 := by simp [φs, g, hμ1]
    have hψc_pos : 0 < ψs c := hδ₁_pos_ψ hc.1
      (lt_trans (hc.2.trans_le ((min_le_left _ _).trans (min_le_right _ _))) (half_lt_self hδ₁_pos))
    have hφs₀_pos : 0 < φs s₀ := by
      have hmul := mul_pos (hslope.symm ▸ hψc_pos) hs₀_pos
      rw [hφ0, sub_zero, sub_zero, div_mul_cancel₀ _ hs₀_pos.ne'] at hmul; exact hmul
    linarith [hin s₀ ⟨hs₀_pos, hs₀_lt_t⟩]
  exact lt_of_le_of_ne hle0 hne0

/-- Shrinking an algebraic patch `A` to a small open neighborhood `W_A` of `x₀` where the chart
`γ` lies on `frontier (StrongGauge.body f o)` yields `W_A ∩ frontier (body f o) = W_A ∩ A = γ '' ball 0 δ`. -/
lemma patch_eq_frontier_near (hd : 2 ≤ d) {f : V d → ℝ} (hf : StrongGauge f) {o x₀ : V d}
    {A : Set (V d)} (hA : algebraicPatch A) (hx₀ : x₀ ∈ A)
    {γ : (Fin (d - 1) → ℝ) → V d} {pr : V d →L[ℝ] (Fin (d - 1) → ℝ)}
    (hγ0 : γ 0 = x₀) (hγ_sm : ContDiffAt ℝ ∞ γ 0) (hγ_inj : Injective (fderiv ℝ γ 0))
    (hγ_in : ∀ᶠ u in 𝓝 (0 : Fin (d - 1) → ℝ), γ u ∈ A ∧ pr (γ u - x₀) = u)
    (hγ_inv : ∀ᶠ y in 𝓝 x₀, y ∈ A → γ (pr (y - x₀)) = y)
    (hγ_on : ∀ᶠ u in 𝓝 (0 : Fin (d - 1) → ℝ), f (γ u - o) = 1)
    {δ_lim : ℝ} (hδ_lim : 0 < δ_lim) :
    ∃ (δ : ℝ) (W_A : Set (V d)), 0 < δ ∧ δ ≤ δ_lim ∧ IsOpen W_A ∧ x₀ ∈ W_A ∧
      algebraicPatch (W_A ∩ A) ∧
      W_A ∩ frontier (StrongGauge.body f o) = W_A ∩ A ∧
      γ '' Metric.ball (0 : Fin (d - 1) → ℝ) δ = W_A ∩ A ∧
      (∀ u ∈ Metric.ball (0 : Fin (d - 1) → ℝ) δ, γ u ∈ W_A ∩ A ∧ pr (γ u - x₀) = u) ∧
      (∀ y ∈ W_A ∩ A, pr (y - x₀) ∈ Metric.ball (0 : Fin (d - 1) → ℝ) δ ∧ γ (pr (y - x₀)) = y) := by
  have hx₀_f1 : f (x₀ - o) = 1 := by
    have := hγ_on.self_of_nhds; rwa [hγ0] at this
  have hx₀_ne : x₀ - o ≠ 0 := by
    intro h0; rw [h0, hf.zero] at hx₀_f1; norm_num at hx₀_f1
  let Ψ : (Fin (d - 1) → ℝ) × ℝ → V d := fun q => o + (1 + q.2) • (γ q.1 - o)
  have hΨ_sm : ContDiffAt ℝ ∞ Ψ 0 :=
    contDiffAt_const.add ((contDiffAt_const.add contDiffAt_snd).smul
      ((ContDiffAt.comp (g := γ) (0 : (Fin (d - 1) → ℝ) × ℝ) hγ_sm contDiffAt_fst).sub contDiffAt_const))
  have hΨ0 : Ψ 0 = x₀ := by simp [Ψ, hγ0]
  have hΨ_fd : HasFDerivAt Ψ
      ((fderiv ℝ γ 0).comp (ContinuousLinearMap.fst ℝ (Fin (d - 1) → ℝ) ℝ) +
        (ContinuousLinearMap.snd ℝ (Fin (d - 1) → ℝ) ℝ).smulRight (x₀ - o)) 0 := by
    have h1 : HasFDerivAt (fun q : (Fin (d - 1) → ℝ) × ℝ => 1 + q.2)
        (ContinuousLinearMap.snd ℝ (Fin (d - 1) → ℝ) ℝ) 0 := by
      simpa using (hasFDerivAt_const (1 : ℝ) (0 : (Fin (d - 1) → ℝ) × ℝ)).fun_add
        (hasFDerivAt_snd (𝕜 := ℝ) (p := (0 : (Fin (d - 1) → ℝ) × ℝ)))
    have h2 : HasFDerivAt (fun q : (Fin (d - 1) → ℝ) × ℝ => γ q.1 - o)
        ((fderiv ℝ γ 0).comp (ContinuousLinearMap.fst ℝ (Fin (d - 1) → ℝ) ℝ)) 0 := by
      have hg0 := (hγ_sm.differentiableAt (by simp)).hasFDerivAt
      have hcomp := (show HasFDerivAt γ (fderiv ℝ γ 0) ((0 : (Fin (d - 1) → ℝ) × ℝ).1) from hg0).comp
        (0 : (Fin (d - 1) → ℝ) × ℝ) (hasFDerivAt_fst (𝕜 := ℝ))
      simpa using hcomp.fun_sub (hasFDerivAt_const o (0 : (Fin (d - 1) → ℝ) × ℝ))
    have hsm : HasFDerivAt (fun q : (Fin (d - 1) → ℝ) × ℝ => (1 + q.2) • (γ q.1 - o))
        ((1 + (0 : ℝ)) • ((fderiv ℝ γ 0).comp (ContinuousLinearMap.fst ℝ (Fin (d - 1) → ℝ) ℝ)) +
          (ContinuousLinearMap.snd ℝ (Fin (d - 1) → ℝ) ℝ).smulRight (γ 0 - o)) 0 :=
      h1.fun_smul h2
    have hadd := (hasFDerivAt_const o (0 : (Fin (d - 1) → ℝ) × ℝ)).fun_add hsm
    simpa [Ψ, hγ0] using hadd
  have hγ_ker : ∀ u, fderiv ℝ f (x₀ - o) (fderiv ℝ γ 0 u) = 0 := by
    intro u
    have hcomp_const : (fun v => f (γ v - o)) =ᶠ[𝓝 (0 : Fin (d - 1) → ℝ)] fun _ => (1 : ℝ) := hγ_on
    have hfd_f := ((hf.smooth (x₀ - o) hx₀_ne).differentiableAt (by simp)).hasFDerivAt
    have hfd_g := ((hγ_sm.differentiableAt (by simp)).hasFDerivAt.fun_sub (hasFDerivAt_const o 0))
    have hchain := (show HasFDerivAt f _ (γ 0 - o) by rwa [hγ0]).comp 0 hfd_g
    have h0 : fderiv ℝ (fun v => f (γ v - o)) 0 = 0 := by
      rw [hcomp_const.fderiv_eq, fderiv_const_apply]
    have := congrArg (fun L => L u) (hchain.fderiv.symm.trans h0)
    simpa [ContinuousLinearMap.comp_apply] using this
  have heuler : fderiv ℝ f (x₀ - o) (x₀ - o) = 1 := by
    have h1 := PosHom.euler hf.hom hf.smooth hx₀_ne
    linarith [hx₀_f1]
  let L : (Fin (d - 1) → ℝ) × ℝ →L[ℝ] V d :=
    (fderiv ℝ γ 0).comp (ContinuousLinearMap.fst ℝ (Fin (d - 1) → ℝ) ℝ) +
      (ContinuousLinearMap.snd ℝ (Fin (d - 1) → ℝ) ℝ).smulRight (x₀ - o)
  have hL_inj : Injective L := by
    intro q₁ q₂ heq
    have hsub : L (q₁ - q₂) = 0 := by rw [map_sub, heq, sub_self]
    have hval : fderiv ℝ γ 0 (q₁.1 - q₂.1) + (q₁.2 - q₂.2) • (x₀ - o) = 0 := by simpa [L] using hsub
    have ht0 : q₁.2 - q₂.2 = 0 := by
      have h0 := congrArg (fderiv ℝ f (x₀ - o)) hval
      rw [map_add, map_smul, map_zero, hγ_ker, zero_add, smul_eq_mul, heuler, mul_one] at h0
      exact h0
    have hu0 : q₁.1 - q₂.1 = 0 := by
      rw [ht0, zero_smul, add_zero] at hval
      exact hγ_inj (by rwa [map_zero])
    exact Prod.ext (sub_eq_zero.mp hu0) (sub_eq_zero.mp ht0)
  have hdim : Module.finrank ℝ ((Fin (d - 1) → ℝ) × ℝ) = Module.finrank ℝ (V d) := by
    simp [Module.finrank_prod]; omega
  have hL_bij : Bijective L :=
    ⟨hL_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hL_inj⟩
  let eL : ((Fin (d - 1) → ℝ) × ℝ) ≃L[ℝ] V d :=
    ContinuousLinearEquiv.ofBijective L (LinearMap.ker_eq_bot.mpr hL_bij.1)
      (LinearMap.range_eq_top.mpr hL_bij.2)
  have hΨ_fd' : HasFDerivAt Ψ (eL : ((Fin (d - 1) → ℝ) × ℝ) →L[ℝ] V d) 0 := hΨ_fd
  have hstrict := hΨ_sm.hasStrictFDerivAt' hΨ_fd' (by simp)
  let Ψ_inv := hΨ_sm.localInverse hΨ_fd' (by simp)
  have hΨinv0 : Ψ_inv x₀ = 0 := by rw [← hΨ0]; exact hΨ_sm.localInverse_apply_image hΨ_fd' (by simp)
  have hRL : ∀ᶠ y in 𝓝 x₀, Ψ (Ψ_inv y) = y := by rw [← hΨ0]; exact hstrict.eventually_right_inverse
  have hLR : ∀ᶠ q in 𝓝 (0 : (Fin (d - 1) → ℝ) × ℝ), Ψ_inv (Ψ q) = q := hstrict.eventually_left_inverse
  obtain ⟨r₁, hr₁, hball_LR⟩ := Metric.mem_nhds_iff.mp hLR
  obtain ⟨r₂, hr₂, hball_γ⟩ := Metric.mem_nhds_iff.mp (hγ_in.and hγ_on)
  obtain ⟨_, pA, W_orig, hWo_open, hpA_irred, hA_eq, hA_reg⟩ := hA
  have hx₀_Wo : x₀ ∈ W_orig := (hA_eq ▸ hx₀).1
  have hΨinv_c1 : ContDiffAt ℝ (1 : ℕ∞ω) Ψ_inv x₀ :=
    (show ContDiffAt ℝ ∞ Ψ_inv x₀ by rw [← hΨ0]; exact hΨ_sm.to_localInverse hΨ_fd' (by simp)).of_le (by simp)
  have hpr_small : ∀ᶠ y in 𝓝 x₀, ‖pr (y - x₀)‖ < r₁ := by
    have hc : ContinuousAt (fun y : V d => ‖pr (y - x₀)‖) x₀ :=
      (pr.continuous.comp (continuous_id.sub continuous_const)).norm.continuousAt
    exact hc.eventually (gt_mem_nhds (by simpa using hr₁))
  obtain ⟨r_open, hr_open, hball_open⟩ := Metric.mem_nhds_iff.mp
    ((((hRL.and (hWo_open.mem_nhds hx₀_Wo)).and (hΨinv_c1.eventually (by simp))).and hγ_inv).and hpr_small)
  have hΨ_cont : ContinuousAt Ψ 0 := hΨ_sm.continuousAt
  obtain ⟨r_Ψ, hr_Ψ, hball_Ψ⟩ := Metric.mem_nhds_iff.mp
    ((hΨ_cont.tendsto.mono_right (by rw [hΨ0])).eventually (Metric.ball_mem_nhds x₀ hr_open))
  let δ : ℝ := min (min r₁ r₂) (min (min δ_lim (1 / 2)) r_Ψ)
  have hδ_pos : 0 < δ := lt_min (lt_min hr₁ hr₂) (lt_min (lt_min hδ_lim (by norm_num)) hr_Ψ)
  have hδ_le_r1 : δ ≤ r₁ := (min_le_left _ _).trans (min_le_left _ _)
  have hδ_le_r2 : δ ≤ r₂ := (min_le_left _ _).trans (min_le_right _ _)
  have hδ_le_lim : δ ≤ δ_lim := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hδ_le_half : δ ≤ 1 / 2 := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have hδ_le_rΨ : δ ≤ r_Ψ := (min_le_right _ _).trans (min_le_right _ _)
  let W_A : Set (V d) := {y ∈ Metric.ball x₀ r_open | Ψ_inv y ∈ Metric.ball (0 : (Fin (d - 1) → ℝ) × ℝ) δ}
  have hWA_open : IsOpen W_A := by
    rw [isOpen_iff_mem_nhds]
    intro y ⟨hyb, hyi⟩
    have hyc : ContinuousAt Ψ_inv y := (hball_open hyb).1.1.2.continuousAt
    exact Filter.inter_mem (Metric.isOpen_ball.mem_nhds hyb) (hyc.preimage_mem_nhds (Metric.isOpen_ball.mem_nhds hyi))
  have hx₀_WA : x₀ ∈ W_A := ⟨Metric.mem_ball_self hr_open, by rw [hΨinv0]; exact Metric.mem_ball_self hδ_pos⟩
  have hWA_sub_Wo : W_A ⊆ W_orig := fun y hy => (hball_open hy.1).1.1.1.2
  have hγ_maps : ∀ u ∈ Metric.ball (0 : Fin (d - 1) → ℝ) δ,
      γ u ∈ W_A ∧ γ u ∈ A ∧ pr (γ u - x₀) = u ∧ γ u ∈ frontier (StrongGauge.body f o) := by
    intro u hu
    have hu_r2 : u ∈ Metric.ball (0 : Fin (d - 1) → ℝ) r₂ := Metric.ball_subset_ball hδ_le_r2 hu
    have ⟨hγuA, hpr_u⟩ := (hball_γ hu_r2).1
    have hf_u : f (γ u - o) = 1 := (hball_γ hu_r2).2
    have hq_mem : (u, (0 : ℝ)) ∈ Metric.ball (0 : (Fin (d - 1) → ℝ) × ℝ) δ := by
      rw [Metric.mem_ball, dist_zero_right, Prod.norm_def, norm_zero, max_eq_left (norm_nonneg u)]
      exact mem_ball_zero_iff.mp hu
    have hΨ_u : Ψ (u, 0) = γ u := by simp [Ψ]
    have hγu_ropen : γ u ∈ Metric.ball x₀ r_open := by
      rw [← hΨ_u]; exact hball_Ψ (Metric.ball_subset_ball hδ_le_rΨ hq_mem)
    have hΨinv_γu : Ψ_inv (γ u) = (u, 0) := by
      rw [← hΨ_u]; exact hball_LR (Metric.ball_subset_ball hδ_le_r1 hq_mem)
    refine ⟨⟨hγu_ropen, by rw [hΨinv_γu]; exact hq_mem⟩, hγuA, hpr_u, hf.frontier_of_val hf_u⟩
  have hfr_sub_img : W_A ∩ frontier (StrongGauge.body f o) ⊆ γ '' Metric.ball (0 : Fin (d - 1) → ℝ) δ := by
    rintro y ⟨hyWA, hyfr⟩
    have hRL_y : Ψ (Ψ_inv y) = y := (hball_open hyWA.1).1.1.1.1
    set q := Ψ_inv y
    have hq_δ : q ∈ Metric.ball (0 : (Fin (d - 1) → ℝ) × ℝ) δ := hyWA.2
    have hq1_δ : q.1 ∈ Metric.ball (0 : Fin (d - 1) → ℝ) δ := by
      rw [mem_ball_zero_iff] at hq_δ ⊢
      exact (le_max_left ‖q.1‖ ‖q.2‖).trans_lt (by simpa [Prod.norm_def] using hq_δ)
    have hq2_half : |q.2| < 1 / 2 := by
      have h1 : ‖q.2‖ < δ :=
        (le_max_right ‖q.1‖ ‖q.2‖).trans_lt (by simpa [Prod.norm_def] using mem_ball_zero_iff.mp hq_δ)
      exact (Real.norm_eq_abs q.2 ▸ h1).trans_le hδ_le_half
    have hpos1 : 0 ≤ 1 + q.2 := by linarith [(abs_lt.mp hq2_half).1]
    have hf_y : f (y - o) = 1 := hf.frontier_val hyfr
    have hf_γ : f (γ q.1 - o) = 1 := (hball_γ (Metric.ball_subset_ball hδ_le_r2 hq1_δ)).2
    have hf_calc : f (y - o) = 1 + q.2 := by
      rw [← hRL_y]; dsimp only [Ψ]
      rw [add_sub_cancel_left, hf.hom (1 + q.2) hpos1, hf_γ, mul_one]
    have hq2_zero : q.2 = 0 := by linarith
    refine ⟨q.1, hq1_δ, ?_⟩
    rw [← hRL_y]; simp [Ψ, hq2_zero]
  have hWAA_inv : ∀ y ∈ W_A ∩ A, pr (y - x₀) ∈ Metric.ball (0 : Fin (d - 1) → ℝ) δ ∧ γ (pr (y - x₀)) = y := by
    rintro y ⟨hyWA, hyA⟩
    have hgy : γ (pr (y - x₀)) = y := (hball_open hyWA.1).1.2 hyA
    have hpr_r1 : ‖pr (y - x₀)‖ < r₁ := (hball_open hyWA.1).2
    have hq_r1 : (pr (y - x₀), (0 : ℝ)) ∈ Metric.ball (0 : (Fin (d - 1) → ℝ) × ℝ) r₁ := by
      rw [mem_ball_zero_iff, Prod.norm_def, norm_zero, max_eq_left (norm_nonneg _)]
      exact hpr_r1
    have hΨinv_y : Ψ_inv y = (pr (y - x₀), 0) := by
      have hψeq : Ψ (pr (y - x₀), 0) = y := by
        dsimp only [Ψ]; simp only [add_zero, one_smul, add_sub_cancel]; exact hgy
      conv_lhs => rw [← hψeq]
      exact hball_LR hq_r1
    have hq_δ : (pr (y - x₀), (0 : ℝ)) ∈ Metric.ball (0 : (Fin (d - 1) → ℝ) × ℝ) δ := by
      rw [← hΨinv_y]; exact hyWA.2
    refine ⟨?_, hgy⟩
    have hnorm := mem_ball_zero_iff.mp hq_δ
    rw [Prod.norm_def, norm_zero, max_eq_left (norm_nonneg _)] at hnorm
    exact mem_ball_zero_iff.mpr hnorm
  have himg_eq : γ '' Metric.ball (0 : Fin (d - 1) → ℝ) δ = W_A ∩ A := by
    refine subset_antisymm ?_ ?_
    · rintro y ⟨u, hu, rfl⟩; exact ⟨(hγ_maps u hu).1, (hγ_maps u hu).2.1⟩
    · intro y hy; exact ⟨pr (y - x₀), (hWAA_inv y hy).1, (hWAA_inv y hy).2⟩
  have hfr_eq : W_A ∩ frontier (StrongGauge.body f o) = W_A ∩ A := by
    refine subset_antisymm (hfr_sub_img.trans himg_eq.subset) ?_
    intro y hy
    obtain ⟨u, hu, rfl⟩ := himg_eq.symm.subset hy
    exact ⟨(hγ_maps u hu).1, (hγ_maps u hu).2.2.2⟩
  have hpatch : algebraicPatch (W_A ∩ A) := by
    refine ⟨⟨x₀, hx₀_WA, hx₀⟩, pA, W_A, hWA_open, hpA_irred, ?_, fun x hx => hA_reg x hx.2⟩
    ext x
    constructor
    · rintro ⟨hx1, hx2⟩; exact ⟨hx1, (hA_eq ▸ hx2).2⟩
    · rintro ⟨hx1, hx2⟩; exact ⟨hx1, hA_eq.symm ▸ ⟨hWA_sub_Wo hx1, hx2⟩⟩
  exact ⟨δ, W_A, hδ_pos, hδ_le_lim, hWA_open, hx₀_WA, hpatch, hfr_eq, himg_eq,
    fun u hu => ⟨⟨(hγ_maps u hu).1, (hγ_maps u hu).2.1⟩, (hγ_maps u hu).2.2.1⟩, hWAA_inv⟩

/-- Construct an analytic product chart `ψ : Parameters d → State d` on `A ×ˢ B` centered at `0`
which is a Lebesgue density point of `ψ ⁻¹' S` whenever `¬ CollisionNull F Ω S`. -/
lemma analytic_product_chart_density (hd : 2 ≤ d) {F H : Gauge d} (hF : SmoothNorm F)
    (hH : SmoothNorm H) (hdualF : dualBody F = closure (Polar.ball H))
    (hFH : Chord.Dual F H)
    {Ω : Set (V d)} (hΩ : Domain Ω) {S : Set (State d)}
    (hS_out : S ⊆ outgoing F Ω) (hS_pos : ¬ CollisionNull F Ω S)
    {A B : Set (V d)} (hA : algebraicPatch A) (hB : algebraicPatch B)
    (hA_sub : A ⊆ frontier Ω) (hB_sub : B ⊆ frontier (dualBody F))
    (hSB : phase F '' S ⊆ A ×ˢ B) :
    ∃ (γ β : (Fin (d - 1) → ℝ) → V d) (prA prB : V d →L[ℝ] (Fin (d - 1) → ℝ))
      (E_S : Set (Parameters d)),
      let ψ : Parameters d → State d := fun z =>
        (γ (paramEquiv d z).1, momVector H (β (paramEquiv d z).2))
      ContDiffAt ℝ ω γ 0 ∧ ContDiffAt ℝ ω β 0 ∧
      Injective (fderiv ℝ γ 0) ∧ Injective (fderiv ℝ β 0) ∧
      (∀ᶠ u in 𝓝 (0 : Fin (d - 1) → ℝ), γ u ∈ A ∧ prA (γ u - γ 0) = u) ∧
      (∀ᶠ y in 𝓝 (γ 0), y ∈ A → γ (prA (y - γ 0)) = y) ∧
      (∀ᶠ w in 𝓝 (0 : Fin (d - 1) → ℝ), β w ∈ B ∧ prB (β w - β 0) = w) ∧
      (∀ᶠ p in 𝓝 (β 0), p ∈ B → β (prB (p - β 0)) = p) ∧
      ψ 0 ∈ S ∧ (0 : Parameters d) ∈ E_S ∧ (∀ z ∈ E_S, ψ z ∈ S) ∧
      IsDensityPoint volume E_S (0 : Parameters d) ∧
      ContDiffAt ℝ ∞ ψ 0 ∧ Injective (fderiv ℝ ψ 0) ∧
      (∀ᶠ z in 𝓝 (0 : Parameters d), ψ z ∈ outgoing F Ω ∧
        phase F (ψ z) = (γ (paramEquiv d z).1, β (paramEquiv d z).2)) := by
  have hfr_dual : frontier (dualBody F) = {p | H p = 1} := by
    rw [hdualF]; exact frontier_closure_ball_eq hH
  obtain ⟨D, φ, hC, x₀, ⟨hx₀D, hx₀S⟩, hdens₀⟩ := exists_chart_density_point hd hS_pos
  set s₀ := φ x₀
  have hs₀_out : s₀ ∈ outgoing F Ω := hS_out hx₀S
  have hs₀_AB : phase F s₀ ∈ A ×ˢ B := hSB ⟨s₀, hx₀S, rfl⟩
  obtain ⟨γ₀, prA, hγ₀0, hγ₀_om, _, hγ₀_in, hγ₀_inv⟩ := algebraicPatch_analytic_chart hd hA hs₀_AB.1
  obtain ⟨β₀, prB, hβ₀0, hβ₀_om, _, hβ₀_in, hβ₀_inv⟩ := algebraicPatch_analytic_chart hd hB hs₀_AB.2
  let ψ₀ : (Fin (d - 1) → ℝ) × (Fin (d - 1) → ℝ) → State d := fun q => (γ₀ q.1, momVector H (β₀ q.2))
  let φ₁ : Parameters d → State d := fun z => ψ₀ (paramEquiv d z)
  obtain ⟨hmom_inv0, hmom_inv_ev⟩ := Chord.momentum_inverse hF hH hFH hs₀_out.2.1
  have hφ₁0 : φ₁ 0 = s₀ := by
    simp only [φ₁, ψ₀, map_zero, Prod.fst_zero, Prod.snd_zero, hγ₀0, hβ₀0]
    exact Prod.ext rfl hmom_inv0
  have hp₀_H1 : H (β₀ 0) = 1 := by
    rw [hβ₀0]
    have hm : (phase F s₀).2 ∈ frontier (dualBody F) := hB_sub hs₀_AB.2
    rwa [hfr_dual] at hm
  have hp₀_ne : β₀ 0 ≠ 0 := unit_ne_zero hp₀_H1
  have hmomH_sm : ContDiffAt ℝ ∞ (momVector H) (β₀ 0) := Chord.mom_smooth hH hp₀_ne
  have hβ₀_sm : ContDiffAt ℝ ∞ β₀ 0 := hβ₀_om.of_le (by simp)
  have hγ₀_sm : ContDiffAt ℝ ∞ γ₀ 0 := hγ₀_om.of_le (by simp)
  have hψ₀_sm0 : ContDiffAt ℝ ∞ ψ₀ 0 :=
    (ContDiffAt.comp (g := γ₀) 0 hγ₀_sm contDiffAt_fst).prodMk
      (ContDiffAt.comp (g := momVector H) 0 hmomH_sm
        (ContDiffAt.comp (g := β₀) 0 hβ₀_sm contDiffAt_snd))
  have hφ₁_sm0 : ContDiffAt ℝ ∞ φ₁ 0 :=
    ContDiffAt.comp (g := ψ₀) (0 : Parameters d) (by simpa using hψ₀_sm0) (paramEquiv d).contDiff.contDiffAt
  have hγ₀_sm_ev : ∀ᶠ u in 𝓝 (0 : Fin (d - 1) → ℝ), ContDiffAt ℝ ∞ γ₀ u := by
    obtain ⟨p, r, hp⟩ := hγ₀_om.analyticAt
    filter_upwards [Metric.eball_mem_nhds 0 hp.r_pos] with u hu
    exact (hp.analyticAt_of_mem hu).contDiffAt (n := ∞)
  have hβ₀_sm_ev : ∀ᶠ w in 𝓝 (0 : Fin (d - 1) → ℝ), ContDiffAt ℝ ∞ β₀ w := by
    obtain ⟨p, r, hp⟩ := hβ₀_om.analyticAt
    filter_upwards [Metric.eball_mem_nhds 0 hp.r_pos] with w hw
    exact (hp.analyticAt_of_mem hw).contDiffAt (n := ∞)
  have hβ₀_om_ev : ∀ᶠ w in 𝓝 (0 : Fin (d - 1) → ℝ), ContDiffAt ℝ ω β₀ w := by
    obtain ⟨p, r, hp⟩ := hβ₀_om.analyticAt
    filter_upwards [Metric.eball_mem_nhds 0 hp.r_pos] with w hw
    exact (hp.analyticAt_of_mem hw).contDiffAt (n := ω)
  have hγ₀_om_ev : ∀ᶠ u in 𝓝 (0 : Fin (d - 1) → ℝ), ContDiffAt ℝ ω γ₀ u := by
    obtain ⟨p, r, hp⟩ := hγ₀_om.analyticAt
    filter_upwards [Metric.eball_mem_nhds 0 hp.r_pos] with u hu
    exact (hp.analyticAt_of_mem hu).contDiffAt (n := ω)
  have hgood_z : ∀ᶠ z in 𝓝 (0 : Parameters d),
      ContDiffAt ℝ ∞ φ₁ z ∧ Injective (fderiv ℝ φ₁ z) ∧ φ₁ z ∈ outgoing F Ω ∧
      phase F (φ₁ z) = (γ₀ (paramEquiv d z).1, β₀ (paramEquiv d z).2) ∧
      ContDiffAt ℝ ω γ₀ (paramEquiv d z).1 ∧ ContDiffAt ℝ ω β₀ (paramEquiv d z).2 ∧
      (∀ᶠ u in 𝓝 (paramEquiv d z).1, γ₀ u ∈ A ∧ prA (γ₀ u - γ₀ 0) = u) ∧
      (∀ᶠ w in 𝓝 (paramEquiv d z).2, β₀ w ∈ B ∧ prB (β₀ w - β₀ 0) = w) ∧
      (∀ᶠ y in 𝓝 (γ₀ (paramEquiv d z).1), y ∈ A → γ₀ (prA (y - γ₀ 0)) = y) ∧
      (∀ᶠ p in 𝓝 (β₀ (paramEquiv d z).2), p ∈ B → β₀ (prB (p - β₀ 0)) = p) := by
    have hcont1 : Tendsto (fun z : Parameters d => (paramEquiv d z).1) (𝓝 0) (𝓝 0) :=
      ((continuous_fst.comp (paramEquiv d).continuous).tendsto 0).mono_right (by simp)
    have hcont2 : Tendsto (fun z : Parameters d => (paramEquiv d z).2) (𝓝 0) (𝓝 0) :=
      ((continuous_snd.comp (paramEquiv d).continuous).tendsto 0).mono_right (by simp)
    have hcont_γ : Tendsto (fun z : Parameters d => γ₀ (paramEquiv d z).1) (𝓝 0) (𝓝 (phase F s₀).1) :=
      ((hγ₀_sm.continuousAt.tendsto).comp hcont1).mono_right (by rw [hγ₀0])
    have hcont_β : Tendsto (fun z : Parameters d => β₀ (paramEquiv d z).2) (𝓝 0) (𝓝 (phase F s₀).2) :=
      ((hβ₀_sm.continuousAt.tendsto).comp hcont2).mono_right (by rw [hβ₀0])
    have hcont_φ₁ : Tendsto φ₁ (𝓝 0) (𝓝 s₀) :=
      (hφ₁_sm0.continuousAt.tendsto).mono_right (by rw [hφ₁0])
    have hphase_ev : ∀ᶠ z in 𝓝 (0 : Parameters d),
        φ₁ z ∈ outgoing F Ω ∧ phase F (φ₁ z) = (γ₀ (paramEquiv d z).1, β₀ (paramEquiv d z).2) := by
      filter_upwards [hcont1.eventually hγ₀_in, hcont2.eventually hβ₀_in,
        hcont_β.eventually hmom_inv_ev, hcont_φ₁.eventually (Chord.outgoing_near hs₀_out)]
        with z ⟨hγA, _⟩ ⟨hβB, _⟩ hmi hout
      have hH1 : H (β₀ (paramEquiv d z).2) = 1 := by have hm := hB_sub hβB; rwa [hfr_dual] at hm
      obtain ⟨hF1, hmf⟩ := hmi hH1
      exact ⟨hout (hA_sub hγA) hF1, Prod.ext rfl hmf⟩
    have hγ₀_in' : ∀ᶠ u in 𝓝 (0 : Fin (d - 1) → ℝ), γ₀ u ∈ A ∧ prA (γ₀ u - γ₀ 0) = u := by
      simpa [hγ₀0] using hγ₀_in
    have hβ₀_in' : ∀ᶠ w in 𝓝 (0 : Fin (d - 1) → ℝ), β₀ w ∈ B ∧ prB (β₀ w - β₀ 0) = w := by
      simpa [hβ₀0] using hβ₀_in
    have hγ₀_inv' : ∀ᶠ y in 𝓝 (phase F s₀).1, y ∈ A → γ₀ (prA (y - γ₀ 0)) = y := by
      simpa [hγ₀0] using hγ₀_inv
    have hβ₀_inv' : ∀ᶠ p in 𝓝 (phase F s₀).2, p ∈ B → β₀ (prB (p - β₀ 0)) = p := by
      simpa [hβ₀0] using hβ₀_inv
    filter_upwards [hcont1.eventually hγ₀_sm_ev, hcont2.eventually hβ₀_sm_ev,
      hcont1.eventually hγ₀_om_ev, hcont2.eventually hβ₀_om_ev,
      hcont1.eventually (eventually_eventually_nhds.mpr hγ₀_in'),
      hcont2.eventually (eventually_eventually_nhds.mpr hβ₀_in'),
      hcont_γ.eventually (eventually_eventually_nhds.mpr hγ₀_inv'),
      hcont_β.eventually (eventually_eventually_nhds.mpr hβ₀_inv'),
      eventually_eventually_nhds.mpr hphase_ev, hphase_ev]
      with z hγsm hβsm hγom hβom hγin_ev hβin_ev hγinv_ev hβinv_ev hph_ev hph
    have hβ_H1 : H (β₀ (paramEquiv d z).2) = 1 := by
      have hm := hB_sub hβin_ev.self_of_nhds.1; rwa [hfr_dual] at hm
    have hβ_ne : β₀ (paramEquiv d z).2 ≠ 0 := unit_ne_zero hβ_H1
    have hφ₁_sm : ContDiffAt ℝ ∞ φ₁ z :=
      (ContDiffAt.comp (g := γ₀) z hγsm (contDiffAt_fst.comp z (paramEquiv d).contDiff.contDiffAt)).prodMk
      (ContDiffAt.comp (g := momVector H) z (Chord.mom_smooth hH hβ_ne)
        (ContDiffAt.comp (g := β₀) z hβsm (contDiffAt_snd.comp z (paramEquiv d).contDiff.contDiffAt)))
    have hφ₁_inj : Injective (fderiv ℝ φ₁ z) := by
      let Lpost : State d → (Fin (d - 1) → ℝ) × (Fin (d - 1) → ℝ) :=
        fun s => (prA (s.1 - γ₀ 0), prB (momVector F s.2 - β₀ 0))
      have hv_ne : (φ₁ z).2 ≠ 0 := unit_ne_zero hph.1.2.1
      have hLpost_sm : ContDiffAt ℝ ∞ Lpost (φ₁ z) :=
        (prA.contDiff.contDiffAt.comp _ (contDiffAt_fst.sub contDiffAt_const)).prodMk
          (prB.contDiff.contDiffAt.comp _ ((Chord.mom_smooth hF hv_ne).comp _ contDiffAt_snd |>.sub contDiffAt_const))
      have hcomp_eq : (fun w => Lpost (φ₁ w)) =ᶠ[𝓝 z] (paramEquiv d : Parameters d → _) := by
        have hc1 : ContinuousAt (fun w : Parameters d => (paramEquiv d w).1) z :=
          continuous_fst.continuousAt.comp (paramEquiv d).continuous.continuousAt
        have hc2 : ContinuousAt (fun w : Parameters d => (paramEquiv d w).2) z :=
          continuous_snd.continuousAt.comp (paramEquiv d).continuous.continuousAt
        filter_upwards [hph_ev, hc1.eventually hγin_ev, hc2.eventually hβin_ev] with w hpw ⟨_, hpa⟩ ⟨_, hpb⟩
        have hpm : momVector F (φ₁ w).2 = β₀ (paramEquiv d w).2 := congrArg Prod.snd hpw.2
        exact Prod.ext (by dsimp only [Lpost, φ₁, ψ₀]; exact hpa)
          (by dsimp only [Lpost]; rw [hpm]; exact hpb)
      have hchain : (fderiv ℝ Lpost (φ₁ z)).comp (fderiv ℝ φ₁ z) = (paramEquiv d).toContinuousLinearMap := by
        have hfd1 : HasFDerivAt (fun w => Lpost (φ₁ w)) ((fderiv ℝ Lpost (φ₁ z)).comp (fderiv ℝ φ₁ z)) z :=
          (hLpost_sm.differentiableAt (by simp)).hasFDerivAt.comp z (hφ₁_sm.differentiableAt (by simp)).hasFDerivAt
        rw [← hfd1.fderiv, hcomp_eq.fderiv_eq]
        exact (paramEquiv d).hasFDerivAt.fderiv
      intro v₁ v₂ heq
      apply (paramEquiv d).injective
      have := congrArg (fderiv ℝ Lpost (φ₁ z)) heq
      simpa [← ContinuousLinearMap.comp_apply, hchain] using this
    exact ⟨hφ₁_sm, hφ₁_inj, hph.1, hph.2, hγom, hβom, hγin_ev, hβin_ev, hγinv_ev, hβinv_ev⟩
  obtain ⟨r₁, hr₁, hball₁⟩ := Metric.mem_nhds_iff.mp hgood_z
  let D₁ : Set (Parameters d) := Metric.ball (0 : Parameters d) r₁
  have hC₁ : Chart F Ω D₁ φ₁ :=
    ⟨Metric.isOpen_ball, fun z hz => (hball₁ hz).2.2.1, fun z hz => ⟨(hball₁ hz).1, (hball₁ hz).2.1⟩⟩
  have hvol₁_ne : volume (D₁ ∩ φ₁ ⁻¹' S) ≠ 0 := by
    obtain ⟨τ, hτ0, hτ_sm, hτ_inv, hφ₁_eq⟩ :=
      V3.chart_local_diffeo hd hF hΩ.1 hC₁ hC (Metric.mem_ball_self hr₁) hx₀D hφ₁0
    obtain ⟨eτ, heτ⟩ := hτ_inv
    have hτ_fd : HasFDerivAt τ (eτ : Parameters d →L[ℝ] Parameters d) 0 := by
      rw [heτ]; exact (hτ_sm.self_of_nhds.differentiableAt (by simp)).hasFDerivAt
    have hstrict := hτ_sm.self_of_nhds.hasStrictFDerivAt' hτ_fd (by simp)
    let σ := hτ_sm.self_of_nhds.localInverse hτ_fd (by simp)
    have hσ0 : σ x₀ = 0 := by rw [← hτ0]; exact hτ_sm.self_of_nhds.localInverse_apply_image hτ_fd (by simp)
    have hσ_cont : ContinuousAt σ x₀ := by
      rw [← hτ0]; exact (hτ_sm.self_of_nhds.to_localInverse hτ_fd (by simp)).continuousAt
    have hRL : ∀ᶠ y in 𝓝 x₀, τ (σ y) = y := by rw [← hτ0]; exact hstrict.eventually_right_inverse
    obtain ⟨r_z, hr_z, hball_z⟩ := Metric.mem_nhds_iff.mp
      (Filter.inter_mem (Metric.ball_mem_nhds (0 : Parameters d) hr₁) (hτ_sm.and hφ₁_eq))
    obtain ⟨r_x, hr_x, hball_x⟩ := Metric.mem_nhds_iff.mp
      (Filter.inter_mem (Filter.inter_mem (hC.1.mem_nhds hx₀D) hRL)
        ((hσ_cont.tendsto.mono_right (by rw [hσ0])).eventually (Metric.ball_mem_nhds (0 : Parameters d) hr_z)))
    have hvol_Bx_ne : volume (Metric.ball x₀ r_x ∩ (D ∩ φ ⁻¹' S)) ≠ 0 := by
      have hdens_sub : IsDensityPoint volume ((D ∩ φ ⁻¹' S) ∩ Metric.ball x₀ r_x) x₀ :=
        hdens₀.inter_nhds (Metric.ball_mem_nhds x₀ hr_x)
      intro hzero
      have hzero' : volume ((D ∩ φ ⁻¹' S) ∩ Metric.ball x₀ r_x) = 0 := by rw [inter_comm]; exact hzero
      have hlim0 : Tendsto (fun r : ℝ =>
          volume (((D ∩ φ ⁻¹' S) ∩ Metric.ball x₀ r_x) ∩ Metric.closedBall x₀ r) /
            volume (Metric.closedBall x₀ r)) (𝓝[>] 0) (𝓝 0) :=
        tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun r _ => by
          dsimp only; rw [measure_mono_null inter_subset_left hzero', ENNReal.zero_div])
      exact one_ne_zero (tendsto_nhds_unique hdens_sub hlim0)
    intro hzero₁
    have hsub_img : Metric.ball x₀ r_x ∩ (D ∩ φ ⁻¹' S) ⊆ τ '' (Metric.ball (0 : Parameters d) r_z ∩ φ₁ ⁻¹' S) := by
      rintro y ⟨hyBx, _, hyS⟩
      have hσy_z : σ y ∈ Metric.ball (0 : Parameters d) r_z := (hball_x hyBx).2
      have hτσ : τ (σ y) = y := (hball_x hyBx).1.2
      have hφ₁_σy : φ₁ (σ y) = φ y := by
        have heq1 : φ₁ (σ y) = φ (τ (σ y)) := (hball_z hσy_z).2.2
        rw [heq1, hτσ]
      exact ⟨σ y, ⟨hσy_z, by show φ₁ (σ y) ∈ S; rw [hφ₁_σy]; exact hyS⟩, hτσ⟩
    have hzero_z : volume (Metric.ball (0 : Parameters d) r_z ∩ φ₁ ⁻¹' S) = 0 :=
      measure_mono_null (s := Metric.ball (0 : Parameters d) r_z ∩ φ₁ ⁻¹' S) (t := D₁ ∩ φ₁ ⁻¹' S)
        (fun z hz => ⟨(hball_z hz.1).1, hz.2⟩) hzero₁
    have hτ_diff : DifferentiableOn ℝ τ (Metric.ball (0 : Parameters d) r_z ∩ φ₁ ⁻¹' S) :=
      fun z hz => ((hball_z hz.1).2.1.differentiableAt (by simp)).differentiableWithinAt
    have hzero_img : volume (τ '' (Metric.ball (0 : Parameters d) r_z ∩ φ₁ ⁻¹' S)) = 0 :=
      MeasureTheory.addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume hτ_diff hzero_z
    exact hvol_Bx_ne (measure_mono_null hsub_img hzero_img)
  obtain ⟨y₁, ⟨hy₁D₁, hy₁S⟩, hdens₁⟩ := exists_density_point volume hvol₁_ne
  have hgood₁ := hball₁ hy₁D₁
  let z₁ := paramEquiv d y₁
  let γ : (Fin (d - 1) → ℝ) → V d := fun u => γ₀ (z₁.1 + u)
  let β : (Fin (d - 1) → ℝ) → V d := fun w => β₀ (z₁.2 + w)
  let E_S : Set (Parameters d) := {z | y₁ + z ∈ D₁ ∩ φ₁ ⁻¹' S}
  have hψ_shift : ∀ z : Parameters d, (γ (paramEquiv d z).1, momVector H (β (paramEquiv d z).2)) = φ₁ (y₁ + z) := by
    intro z; simp [γ, β, φ₁, ψ₀, z₁, map_add]
  have hγ_om : ContDiffAt ℝ ω γ 0 :=
    ContDiffAt.comp (g := γ₀) (0 : Fin (d - 1) → ℝ) (by simpa using hgood₁.2.2.2.2.1)
      (contDiffAt_const.add contDiffAt_id)
  have hβ_om : ContDiffAt ℝ ω β 0 :=
    ContDiffAt.comp (g := β₀) (0 : Fin (d - 1) → ℝ) (by simpa using hgood₁.2.2.2.2.2.1)
      (contDiffAt_const.add contDiffAt_id)
  have hγ_in_new : ∀ᶠ u in 𝓝 (0 : Fin (d - 1) → ℝ), γ u ∈ A ∧ prA (γ u - γ 0) = u := by
    have hshift : Tendsto (fun u : Fin (d - 1) → ℝ => z₁.1 + u) (𝓝 0) (𝓝 z₁.1) := by
      simpa using ((continuous_const_add z₁.1).continuousAt (x := (0 : Fin (d - 1) → ℝ))).tendsto
    have hpr0 : prA (γ₀ z₁.1 - γ₀ 0) = z₁.1 := hgood₁.2.2.2.2.2.2.1.self_of_nhds.2
    filter_upwards [hshift.eventually hgood₁.2.2.2.2.2.2.1] with u ⟨huA, hpr⟩
    refine ⟨huA, ?_⟩
    have hsub : γ u - γ 0 = (γ₀ (z₁.1 + u) - γ₀ 0) - (γ₀ z₁.1 - γ₀ 0) := by simp [γ]
    rw [hsub, map_sub, hpr, hpr0, add_sub_cancel_left]
  have hβ_in_new : ∀ᶠ w in 𝓝 (0 : Fin (d - 1) → ℝ), β w ∈ B ∧ prB (β w - β 0) = w := by
    have hshift : Tendsto (fun w : Fin (d - 1) → ℝ => z₁.2 + w) (𝓝 0) (𝓝 z₁.2) := by
      simpa using ((continuous_const_add z₁.2).continuousAt (x := (0 : Fin (d - 1) → ℝ))).tendsto
    have hpr0 : prB (β₀ z₁.2 - β₀ 0) = z₁.2 := hgood₁.2.2.2.2.2.2.2.1.self_of_nhds.2
    filter_upwards [hshift.eventually hgood₁.2.2.2.2.2.2.2.1] with w ⟨hwB, hpr⟩
    refine ⟨hwB, ?_⟩
    have hsub : β w - β 0 = (β₀ (z₁.2 + w) - β₀ 0) - (β₀ z₁.2 - β₀ 0) := by simp [β]
    rw [hsub, map_sub, hpr, hpr0, add_sub_cancel_left]
  have hγ_inv_new : ∀ᶠ y in 𝓝 (γ 0), y ∈ A → γ (prA (y - γ 0)) = y := by
    have hpr0 : prA (γ₀ z₁.1 - γ₀ 0) = z₁.1 := hgood₁.2.2.2.2.2.2.1.self_of_nhds.2
    filter_upwards [show ∀ᶠ y in 𝓝 (γ 0), y ∈ A → γ₀ (prA (y - γ₀ 0)) = y by
      simpa [γ] using hgood₁.2.2.2.2.2.2.2.2.1] with y hy hyA
    have harg : z₁.1 + prA (y - γ 0) = prA (y - γ₀ 0) := by
      rw [← hpr0, ← map_add]; congr 1; simp [γ]
    dsimp only [γ]; rw [harg]; exact hy hyA
  have hβ_inv_new : ∀ᶠ p in 𝓝 (β 0), p ∈ B → β (prB (p - β 0)) = p := by
    have hpr0 : prB (β₀ z₁.2 - β₀ 0) = z₁.2 := hgood₁.2.2.2.2.2.2.2.1.self_of_nhds.2
    filter_upwards [show ∀ᶠ p in 𝓝 (β 0), p ∈ B → β₀ (prB (p - β₀ 0)) = p by
      simpa [β] using hgood₁.2.2.2.2.2.2.2.2.2] with p hp hpB
    have harg : z₁.2 + prB (p - β 0) = prB (p - β₀ 0) := by
      rw [← hpr0, ← map_add]; congr 1; simp [β]
    dsimp only [β]; rw [harg]; exact hp hpB
  have hγ_inj : Injective (fderiv ℝ γ 0) := by
    have hcomp : (fun u => prA (γ u - γ 0)) =ᶠ[𝓝 (0 : Fin (d - 1) → ℝ)] id := hγ_in_new.mono fun _ h => h.2
    have hchain : prA.comp (fderiv ℝ γ 0) = ContinuousLinearMap.id ℝ _ := by
      have hfd : fderiv ℝ (fun u => prA (γ u - γ 0)) 0 = prA.comp (fderiv ℝ γ 0) := by
        have h1 : HasFDerivAt (fun u => prA (γ u - γ 0)) (prA.comp (fderiv ℝ γ 0 - 0)) 0 :=
          prA.hasFDerivAt.comp (0 : Fin (d - 1) → ℝ)
            ((hγ_om.differentiableAt (by simp)).hasFDerivAt.fun_sub (hasFDerivAt_const (γ 0) 0))
        rw [sub_zero] at h1
        exact h1.fderiv
      rw [← hfd, hcomp.fderiv_eq, fderiv_id]
    intro u₁ u₂ heq
    have := congrArg prA heq
    simpa [← ContinuousLinearMap.comp_apply, hchain] using this
  have hβ_inj : Injective (fderiv ℝ β 0) := by
    have hcomp : (fun w => prB (β w - β 0)) =ᶠ[𝓝 (0 : Fin (d - 1) → ℝ)] id := hβ_in_new.mono fun _ h => h.2
    have hchain : prB.comp (fderiv ℝ β 0) = ContinuousLinearMap.id ℝ _ := by
      have hfd : fderiv ℝ (fun w => prB (β w - β 0)) 0 = prB.comp (fderiv ℝ β 0) := by
        have h1 : HasFDerivAt (fun w => prB (β w - β 0)) (prB.comp (fderiv ℝ β 0 - 0)) 0 :=
          prB.hasFDerivAt.comp (0 : Fin (d - 1) → ℝ)
            ((hβ_om.differentiableAt (by simp)).hasFDerivAt.fun_sub (hasFDerivAt_const (β 0) 0))
        rw [sub_zero] at h1
        exact h1.fderiv
      rw [← hfd, hcomp.fderiv_eq, fderiv_id]
    intro w₁ w₂ heq
    have := congrArg prB heq
    simpa [← ContinuousLinearMap.comp_apply, hchain] using this
  have hdens_new : IsDensityPoint volume E_S (0 : Parameters d) := by
    change Tendsto (fun r : ℝ => volume (E_S ∩ Metric.closedBall (0 : Parameters d) r) /
      volume (Metric.closedBall (0 : Parameters d) r)) (𝓝[>] 0) (𝓝 1)
    have heq_fn : (fun r : ℝ => volume (E_S ∩ Metric.closedBall (0 : Parameters d) r) /
        volume (Metric.closedBall (0 : Parameters d) r)) =
        fun r : ℝ => volume ((D₁ ∩ φ₁ ⁻¹' S) ∩ Metric.closedBall y₁ r) /
          volume (Metric.closedBall y₁ r) := by
      ext r
      have hball_eq : (fun z : Parameters d => y₁ + z) ⁻¹' ((D₁ ∩ φ₁ ⁻¹' S) ∩ Metric.closedBall y₁ r) =
          E_S ∩ Metric.closedBall (0 : Parameters d) r := by
        ext z
        simp only [mem_preimage, mem_inter_iff, Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left,
          sub_zero, E_S, Set.mem_ofPred_eq]
      have hball_eq2 : (fun z : Parameters d => y₁ + z) ⁻¹' Metric.closedBall y₁ r =
          Metric.closedBall (0 : Parameters d) r := by
        ext z; simp [Metric.mem_closedBall, dist_eq_norm]
      rw [← hball_eq, ← hball_eq2, measure_preimage_add, measure_preimage_add]
    rw [heq_fn]
    exact hdens₁
  have hψ_sm : ContDiffAt ℝ ∞ (fun z : Parameters d => (γ (paramEquiv d z).1, momVector H (β (paramEquiv d z).2))) 0 := by
    have heq : (fun z : Parameters d => (γ (paramEquiv d z).1, momVector H (β (paramEquiv d z).2))) =
        fun z => φ₁ (y₁ + z) := funext hψ_shift
    rw [heq]
    exact ContDiffAt.comp (g := φ₁) (0 : Parameters d) (by simpa using hgood₁.1)
      (contDiffAt_const.add contDiffAt_id)
  have hψ_inj : Injective (fderiv ℝ (fun z : Parameters d => (γ (paramEquiv d z).1, momVector H (β (paramEquiv d z).2))) 0) := by
    have heq : (fun z : Parameters d => (γ (paramEquiv d z).1, momVector H (β (paramEquiv d z).2))) =
        fun z => φ₁ (y₁ + z) := funext hψ_shift
    rw [heq]
    have hfd : fderiv ℝ (fun z : Parameters d => φ₁ (y₁ + z)) 0 = fderiv ℝ φ₁ y₁ := by
      have hadd0 : HasFDerivAt (fun z : Parameters d => y₁ + z) (ContinuousLinearMap.id ℝ (Parameters d)) 0 := by
        have h0 := (hasFDerivAt_const (𝕜 := ℝ) y₁ (0 : Parameters d)).fun_add (hasFDerivAt_id (𝕜 := ℝ) (0 : Parameters d))
        rwa [zero_add] at h0
      have h1 : HasFDerivAt (fun z : Parameters d => φ₁ (y₁ + z))
          ((fderiv ℝ φ₁ y₁).comp (ContinuousLinearMap.id ℝ (Parameters d))) 0 :=
        (show HasFDerivAt φ₁ (fderiv ℝ φ₁ y₁) (y₁ + 0) by
          simpa using (hgood₁.1.differentiableAt (by simp)).hasFDerivAt).comp (0 : Parameters d) hadd0
      simpa using h1.fderiv
    rw [hfd]
    exact hgood₁.2.1
  have hψ_ev : ∀ᶠ z in 𝓝 (0 : Parameters d),
      (γ (paramEquiv d z).1, momVector H (β (paramEquiv d z).2)) ∈ outgoing F Ω ∧
      phase F (γ (paramEquiv d z).1, momVector H (β (paramEquiv d z).2)) =
        (γ (paramEquiv d z).1, β (paramEquiv d z).2) := by
    have hshift : Tendsto (fun z : Parameters d => y₁ + z) (𝓝 0) (𝓝 y₁) := by
      simpa using ((continuous_const_add y₁).continuousAt (x := (0 : Parameters d))).tendsto
    filter_upwards [hshift.eventually (Metric.isOpen_ball.mem_nhds hy₁D₁)] with z hz
    rw [hψ_shift z]
    refine ⟨(hball₁ hz).2.2.1, ?_⟩
    simpa [γ, β, z₁, map_add] using (hball₁ hz).2.2.2.1
  refine ⟨γ, β, prA, prB, E_S, hγ_om, hβ_om, hγ_inj, hβ_inj,
    hγ_in_new, hγ_inv_new, hβ_in_new, hβ_inv_new, ?_, ?_, ?_, hdens_new, hψ_sm, hψ_inj, hψ_ev⟩
  · have h0 := hψ_shift 0
    simp only [map_zero, Prod.fst_zero, Prod.snd_zero, add_zero] at h0
    change (γ 0, momVector H (β 0)) ∈ S
    rw [h0]; exact hy₁S
  · exact ⟨by simpa using hy₁D₁, by simpa using hy₁S⟩
  · intro z hz
    change (γ (paramEquiv d z).1, momVector H (β (paramEquiv d z).2)) ∈ S
    rw [hψ_shift z]; exact hz.2

end MinkowskiBilliard.V4
