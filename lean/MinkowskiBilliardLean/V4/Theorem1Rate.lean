module

public import MinkowskiBilliardLean.SmoothGluing
public import MinkowskiBilliardLean.ExactSchedule
public import MinkowskiBilliardLean.V3.ExistenceSpec
public import MinkowskiBilliardLean.V3.ConvexBridge

/-! Part 1 of `V4.Theorem1`:
1. Quantitative `O_k(‖p‖)` Lipschitz jet estimates for `k`-independent `blend_deform` caps.
2. `glue_caps_rate`: gluing separated strong caps into ONE `SmoothNorm F` with exact rate transfer.
3. `‖Circular.control (2*h+1)‖ ≤ 1 / √h`, `O_k(Q^{-1/2}) → SmoothLimit`, Euclidean gauge.
4. Linear isometry covariance of `SmoothNorm`, `Domain`, `OpenFamily`, `singleCap`, and planar
   rotation `rot2 φ` separating two finite planar axis sets. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function Real
open scoped ContDiff RealInnerProductSpace
namespace MinkowskiBilliard.V4.T1

open Circular Caps Shear Smoothing

/-! ### Section 1: Quantitative Lipschitz Jet Estimates -/

section LipJets

variable {P X Y : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

theorem compact_jets_lipschitz {h : P → X → Y} {K : Set X} (hk : IsCompact K)
    (hs : ∀ x ∈ K, ContDiffAt ℝ ∞ (uncurry h) (0, x)) (k : ℕ) :
    ∃ C δ : ℝ, 0 ≤ C ∧ 0 < δ ∧ ∀ p : P, ‖p‖ < δ → ∀ x ∈ K,
      dist (iteratedFDeriv ℝ k (h p) x) (iteratedFDeriv ℝ k (h 0) x) ≤ C * ‖p‖ := by
  let J : P × X → ContinuousMultilinearMap ℝ (fun _ : Fin k => X) Y :=
    fun z => iteratedFDeriv ℝ k (h z.1) z.2
  have hloc : ∀ x ∈ K, ∃ (C : ℝ) (δ r : ℝ), 0 ≤ C ∧ 0 < δ ∧ 0 < r ∧
      ∀ p : P, ‖p‖ < δ → ∀ y ∈ Metric.ball x r, ‖J (p, y) - J (0, y)‖ ≤ C * ‖p‖ := by
    intro x hx
    have hsm : ContDiffAt ℝ ∞ J (0, x) := smooth_jets (hs x hx) k
    have hstrict : HasStrictFDerivAt J (fderiv ℝ J (0, x)) (0, x) :=
      (hsm.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).hasStrictFDerivAt (by simp)
    have hbd : ∀ᶠ z : (P × X) × (P × X) in 𝓝 (((0 : P), x), ((0 : P), x)),
        ‖J z.1 - J z.2 - fderiv ℝ J (0, x) (z.1 - z.2)‖ ≤ 1 * ‖z.1 - z.2‖ :=
      hstrict.isLittleO.bound one_pos
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hbd
    refine ⟨‖fderiv ℝ J (0, x)‖ + 1, ε, ε, by positivity, hε, hε, fun p hp y hy => ?_⟩
    have hmem : dist (((p, y), ((0 : P), y)) : (P × X) × (P × X)) (((0 : P), x), ((0 : P), x)) < ε := by
      rw [Prod.dist_eq, Prod.dist_eq, Prod.dist_eq, dist_zero_right, dist_self]
      rw [Metric.mem_ball] at hy
      exact max_lt (max_lt hp hy) (max_lt hε hy)
    have h1 := hball hmem
    have hsub : (p, y) - ((0 : P), y) = (p, (0 : X)) := by
      rw [Prod.mk_sub_mk, sub_zero, sub_self]
    have hnorm : ‖((p, (0 : X)) : P × X)‖ = ‖p‖ := by
      rw [Prod.norm_def, norm_zero, max_eq_left (norm_nonneg p)]
    rw [hsub, hnorm, one_mul] at h1
    have htri := norm_le_insert' (J (p, y) - J (0, y)) (fderiv ℝ J (0, x) (p, (0 : X)))
    have hop : ‖fderiv ℝ J (0, x) (p, (0 : X))‖ ≤ ‖fderiv ℝ J (0, x)‖ * ‖p‖ := by
      simpa only [hnorm] using (fderiv ℝ J (0, x)).le_opNorm (p, (0 : X))
    linarith
  choose C_of δ_of r_of hC_nn hδ_pos hr_pos hball using hloc
  let U : K → Set X := fun x => Metric.ball x.val (r_of x.val x.property)
  have hopen : ∀ x : K, IsOpen (U x) := fun _ => Metric.isOpen_ball
  have hcov : K ⊆ ⋃ x : K, U x := fun x hx =>
    Set.mem_iUnion.mpr ⟨⟨x, hx⟩, Metric.mem_ball_self (hr_pos x hx)⟩
  obtain ⟨s, hs_cov⟩ := hk.elim_finite_subcover U hopen hcov
  rcases s.eq_empty_or_nonempty with rfl | hne
  · refine ⟨0, 1, le_rfl, one_pos, fun p _ x hx => ?_⟩
    exfalso; simpa using hs_cov hx
  · let C : ℝ := s.sup' hne (fun x => C_of x.val x.property)
    let δ : ℝ := s.inf' hne (fun x => δ_of x.val x.property)
    have hC0 : 0 ≤ C := by
      obtain ⟨x₀, hx₀⟩ := hne
      exact le_trans (hC_nn x₀.val x₀.property) (Finset.le_sup' (fun x : K => C_of x.val x.property) hx₀)
    have hδ0 : 0 < δ := (Finset.lt_inf'_iff hne).mpr fun x _ => hδ_pos x.val x.property
    refine ⟨C, δ, hC0, hδ0, fun p hp x hx => ?_⟩
    obtain ⟨x₀, hx₀s, hx_ball⟩ := Set.mem_iUnion₂.mp (hs_cov hx)
    have hC_le : C_of x₀.val x₀.property ≤ C :=
      Finset.le_sup' (fun x : K => C_of x.val x.property) hx₀s
    have hδ_le : δ ≤ δ_of x₀.val x₀.property :=
      Finset.inf'_le (fun x : K => δ_of x.val x.property) hx₀s
    rw [dist_eq_norm]
    exact (hball x₀.val x₀.property p (lt_of_lt_of_le hp hδ_le) x hx_ball).trans
      (mul_le_mul_of_nonneg_right hC_le (norm_nonneg p))

end LipJets

/-! ### Section 2: `k`-Independent `Deform` Caps and `glue_caps_rate` -/

section UniformCaps

variable {m : ℕ} {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]

/-- `k`-independent strong cap family from `Deform` + quantitative `O_k(‖p‖)` Lipschitz bound
for ALL `k : ℕ` simultaneously! -/
theorem Deform.uniform_cap {v : E m} {q : P → U m → E m}
    (h : Deform v q) {r : ℝ} (hr : 0 < r) :
    ∃ G : P → E m → ℝ,
      (G 0 = bowl 1) ∧
      (∀ y, ContDiffAt ℝ ∞ (uncurry G) (0, y)) ∧
      (∀ p y, r ≤ ‖y‖ → G p y = bowl 1 y) ∧
      (∀ᶠ p in 𝓝 (0 : P),
        Immersed (q p) (normal v (q p)) ∧
        Cone r v (normal v (q p) 0) ∧
        0 < height v (normal v (q p) 0) ∧
        Strong (G p) ∧
        ∀ F : Gauge (m + 1),
          (F : E m → ℝ) =ᶠ[𝓝 (normal v (q p) 0)] lift v (G p) →
          momentum F ∘ normal v (q p) =ᶠ[𝓝 0] form (q p)) ∧
      (∀ k : ℕ, ∃ C δ : ℝ, 0 ≤ C ∧ 0 < δ ∧ ∀ p : P, ‖p‖ < δ →
        ∀ x ∈ Metric.sphere (0 : E m) 1,
          dist (iteratedFDeriv ℝ k (singleCap v (G p)) x)
            (iteratedFDeriv ℝ k (fun y : E m => ‖y‖) x) ≤ C * ‖p‖) := by
  obtain ⟨A, ha⟩ := h.coordinates
  obtain ⟨G, hG0, hG_near, hG_out, hG_sm, hG_str⟩ :=
    blend_deform (h.profile_smooth ha) (h.profile_round ha) hr
  have hs : Tendsto (side v) (𝓝 v) (𝓝 0) := by
    have hl := (unit_height h.unit).trans_ne one_ne_zero
    simpa only [side_center h.unit] using
      (show ContinuousAt (side v) v from (coord_smooth _ hl).continuousAt).tendsto
  have hzero : singleCap v (G 0) = fun x => ‖x‖ := by
    ext x; simp [singleCap, hG0]
  refine ⟨G, hG0, fun y => (hG_sm y).self_of_nhds, hG_out, ?_, ?_⟩
  · filter_upwards [hG_str, h.immersed, h.retain ha,
      h.center_limit.eventually (center_cone hr h.unit),
      h.center_limit.eventually (eventually_eventually_nhds.mpr (hs.eventually hG_near))]
      with p hstr himm hret hcone hgn
    refine ⟨himm, hcone.1, hcone.2, hstr, fun F hF => hret F (hF.trans ?_)⟩
    filter_upwards [hgn] with x hx
    rw [lift, lift, hx]
  · intro k
    obtain ⟨C, δ, hC0, hδ0, hlip⟩ :=
      compact_jets_lipschitz (h := fun p => singleCap v (G p))
        (isCompact_sphere (0 : E m) 1)
        (fun x hx => cap_smooth (by intro h0; simp [h0] at hx) hG_out
          (fun y => (hG_sm y).self_of_nhds)) k
    refine ⟨C, δ, hC0, hδ0, fun p hp x hx => ?_⟩
    rw [← hzero]
    exact hlip p hp x hx

/-- Glue finitely many separated strong caps into ONE `SmoothNorm F` with exact pointwise
`k`-th jet bound transfer on `Metric.sphere 0 1`! -/
theorem glue_caps_rate {I : Type} [Fintype I] {u : I → E m} {r : ℝ}
    (ha : Axes u) (hs : Separated r u) {G : I → E m → ℝ}
    (hstr : ∀ i, Strong (G i)) (hround : ∀ i y, r ≤ ‖y‖ → G i y = bowl 1 y) :
    ∃ F : Gauge (m + 1), SmoothNorm F ∧
      (∀ x, Outside r u x → (F : E m → ℝ) =ᶠ[𝓝 x] fun y => ‖y‖) ∧
      (∀ i x, Cone r (u i) x → 0 < height (u i) x → (F : E m → ℝ) =ᶠ[𝓝 x] lift (u i) (G i)) ∧
      (∀ (k : ℕ) (C : ℝ) (x : E m), x ∈ Metric.sphere (0 : E m) 1 → 0 ≤ C →
        (∀ i, dist (iteratedFDeriv ℝ k (singleCap (u i) (G i)) x)
          (iteratedFDeriv ℝ k (fun y : E m => ‖y‖) x) ≤ C) →
        dist (iteratedFDeriv ℝ k F x) (iteratedFDeriv ℝ k (fun y : E m => ‖y‖) x) ≤ C) := by
  have ho : Round r 1 G := fun i y hy => by rw [hround i y hy, one_mul]
  have hp (x : E m) (hx : x ≠ 0) : Projected (patched 1 u G) x := by
    by_cases e : ∃ i, Cone r (u i) x
    · obtain ⟨i, hi⟩ := e
      exact ⟨_, _, _, hstr i, cone_ne hx hi, separate (u i), patched_cone ha ho hs hx hi⟩
    · push Not at e
      exact round_profile one_pos hx (by simpa only [one_mul] using outside_round ho e)
  obtain ⟨F, hF, hf⟩ := projected_norm patched_hom hp
  refine ⟨F, hF, fun x hx => by rw [hf]; exact outside_round ho hx, ?_, ?_⟩
  · intro i x hi hn
    rw [hf]
    have hx : x ≠ 0 := fun h => hn.ne' (by rw [h, map_zero])
    filter_upwards [patched_cone ha ho hs hx hi,
      (height (u i)).continuous.continuousAt.eventually (lt_mem_nhds hn)] with y hy hy'
    rw [hy, abs_of_pos hy']; rfl
  · intro k C x hx hC hbound
    rw [hf]
    have hn : x ≠ 0 := by intro e; simp [e] at hx
    by_cases e : ∃ i, Cone r (u i) x
    · obtain ⟨i, hi⟩ := e
      have he : patched 1 u G =ᶠ[𝓝 x] singleCap (u i) (G i) := by
        filter_upwards [patched_cone ha ho hs hn hi,
          (height (u i)).continuous.continuousAt.eventually_ne (cone_ne hn hi)] with y hy hy'
        rw [hy, cap_eq (ha.1 i) hy']
      rw [(he.iteratedFDeriv (𝕜 := ℝ) k).eq_of_nhds]
      exact hbound i
    · push Not at e
      rw [((outside_round ho e).iteratedFDeriv (𝕜 := ℝ) k).eq_of_nhds, dist_self]
      exact hC

end UniformCaps

/-! ### Section 3: Quantitative `control` Norm Bound, `SmoothLimit`, and Euclidean Gauge -/

theorem norm_control_le {h : ℕ} (hh : 1 ≤ h) :
    ‖Circular.control (2 * h + 1)‖ ≤ 1 / Real.sqrt (h : ℝ) := by
  have hh_eq : Circular.half (2 * h + 1) = h := by unfold Circular.half; omega
  have hr_pos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast (by omega : 0 < h)
  have hsq_pos : 0 < Real.sqrt (h : ℝ) := Real.sqrt_pos.mpr hr_pos
  have h1_le : (1 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh
  have hsq_ge1 : 1 ≤ Real.sqrt (h : ℝ) := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt h1_le
  unfold Circular.control
  rw [hh_eq, Prod.norm_def, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hsq_pos), abs_of_pos (Real.exp_pos _), abs_of_pos (inv_pos.mpr hr_pos),
    inv_eq_one_div, inv_eq_one_div]
  refine max_le le_rfl (max_le ?_ ?_)
  · -- `exp (-√h) ≤ 1 / √h` since `√h ≤ exp (√h)`!
    rw [Real.exp_neg, inv_eq_one_div]
    exact one_div_le_one_div_of_le hsq_pos (by linarith [Real.add_one_le_exp (Real.sqrt (h : ℝ))])
  · -- `1 / h ≤ 1 / √h` since `√h ≤ h` for `1 ≤ h`!
    exact one_div_le_one_div_of_le hsq_pos (by
      have : Real.sqrt (h : ℝ) * 1 ≤ Real.sqrt (h : ℝ) * Real.sqrt (h : ℝ) :=
        mul_le_mul_of_nonneg_left hsq_ge1 hsq_pos.le
      rwa [mul_one, Real.mul_self_sqrt hr_pos.le] at this)

theorem smoothLimit_of_rate {d : ℕ} {Q₀ : ℕ} {F : ℕ → Gauge d}
    (hrate : ∀ k : ℕ, ∃ C : ℝ, ∀ Q ≥ Q₀, ∀ x ∈ Metric.sphere (0 : V d) 1,
      dist (iteratedFDeriv ℝ k (F Q) x) (iteratedFDeriv ℝ k (fun y : V d => ‖y‖) x) ≤
        C / Real.sqrt (Q : ℝ)) :
    SmoothLimit F := by
  intro k
  obtain ⟨C, hC⟩ := hrate k
  unfold JetLimit
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have ht : Tendsto (fun Q : ℕ => |C| / Real.sqrt (Q : ℝ)) atTop (𝓝 0) := by
    have hinv : Tendsto (fun Q : ℕ => (Real.sqrt (Q : ℝ))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    simpa [div_eq_mul_inv] using hinv.const_mul |C|
  filter_upwards [eventually_ge_atTop Q₀, ht.eventually (gt_mem_nhds hε)] with Q hQ hlt x hx
  rw [dist_comm]
  have h1 := hC Q hQ x hx
  have h2 : C / Real.sqrt (Q : ℝ) ≤ |C| / Real.sqrt (Q : ℝ) :=
    div_le_div_of_nonneg_right (le_abs_self C) (Real.sqrt_nonneg _)
  exact lt_of_le_of_lt (h1.trans h2) hlt

def euclideanGauge (d : ℕ) : Gauge d :=
  Seminorm.of (fun x : V d => ‖x‖) norm_add_le (fun a x => by simp [norm_smul])

theorem euclideanGauge_smoothNorm (d : ℕ) : SmoothNorm (euclideanGauge d) := by
  refine ⟨fun x => by change ‖x‖ = 0 ↔ x = 0; exact norm_eq_zero, fun x => norm_neg x, fun x hx => ⟨?_, fun v hv => ?_⟩⟩
  · exact contDiffAt_id.norm ℝ hx
  · have hfn : (fun y : V d => euclideanGauge d y ^ 2 / 2) = fun y => (1 / 2 : ℝ) * ⟪y, y⟫ := by
      funext y; change ‖y‖ ^ 2 / 2 = (1 / 2 : ℝ) * ⟪y, y⟫
      rw [real_inner_self_eq_norm_sq]; ring
    have hfd1 (y : V d) : HasFDerivAt (fun z : V d => (1 / 2 : ℝ) * ⟪z, z⟫) (innerSL ℝ y) y := by
      have h2 := ((hasFDerivAt_id y).inner ℝ (hasFDerivAt_id y)).const_mul (1 / 2 : ℝ)
      dsimp only [id_eq] at h2
      have heq : (1 / 2 : ℝ) •
          (fderivInnerCLM ℝ (y, y) ∘L (ContinuousLinearMap.id ℝ (V d)).prod (ContinuousLinearMap.id ℝ (V d))) =
          innerSL ℝ y := by
        ext w
        simp only [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply, fderivInnerCLM_apply,
          innerSL_apply_apply, smul_eq_mul]
        rw [real_inner_comm w y]; ring
      rwa [heq] at h2
    have hfd_eq : fderiv ℝ (fun y : V d => euclideanGauge d y ^ 2 / 2) = innerSL ℝ := by
      funext y; rw [hfn]; exact (hfd1 y).fderiv
    unfold hessianDiag
    rw [hfd_eq, ContinuousLinearMap.fderiv]
    change 0 < ⟪v, v⟫
    rw [real_inner_self_eq_norm_sq]
    exact sq_pos_of_pos (norm_pos_iff.mpr hv)

/-! ### Section 4: Linear Isometry Covariance and Separating Planar Rotation `rot2` -/

section IsometryCov

variable {d : ℕ}

def gaugeComp (F : Gauge d) (R : V d ≃ₗᵢ[ℝ] V d) : Gauge d :=
  F.comp R.toLinearMap

@[simp] lemma gaugeComp_apply (F : Gauge d) (R : V d ≃ₗᵢ[ℝ] V d) (x : V d) :
    gaugeComp F R x = F (R x) := rfl

lemma hessianDiag_comp_isometry (R : V d ≃ₗᵢ[ℝ] V d) {f : V d → ℝ} {x : V d}
    (hf : ContDiffAt ℝ ∞ f (R x)) (v : V d) :
    hessianDiag (f ∘ R) x v = hessianDiag f (R x) (R v) := by
  have hcomp_fd : fderiv ℝ (f ∘ R) =ᶠ[𝓝 x]
      fun y => (fderiv ℝ f (R y)).comp R.toContinuousLinearEquiv.toContinuousLinearMap := by
    have hf1 : ContDiffAt ℝ 1 f (R x) := hf.of_le (by simp)
    have hdiff : ∀ᶠ z in 𝓝 (R x), DifferentiableAt ℝ f z :=
      (hf1.eventually (by simp)).mono fun _ hz => hz.differentiableAt (by simp)
    filter_upwards [R.continuous.continuousAt.eventually hdiff] with y hy
    exact (hy.hasFDerivAt.comp y R.toContinuousLinearEquiv.hasFDerivAt).fderiv
  have hcomp_d : HasFDerivAt
      (fun y => (fderiv ℝ f (R y)).comp R.toContinuousLinearEquiv.toContinuousLinearMap)
      ((ContinuousLinearMap.compL ℝ (V d) (V d) ℝ).flip R.toContinuousLinearEquiv.toContinuousLinearMap |>.comp
        ((fderiv ℝ (fderiv ℝ f) (R x)).comp R.toContinuousLinearEquiv.toContinuousLinearMap)) x := by
    have h1 : DifferentiableAt ℝ (fderiv ℝ f) (R x) :=
      (hf.fderiv_right (by simp : (1 : ℕ∞ω) + 1 ≤ ∞)).differentiableAt (by simp)
    exact ((ContinuousLinearMap.compL ℝ (V d) (V d) ℝ).flip R.toContinuousLinearEquiv.toContinuousLinearMap).hasFDerivAt.comp
      x (h1.hasFDerivAt.comp x R.toContinuousLinearEquiv.hasFDerivAt)
  unfold hessianDiag
  rw [Filter.EventuallyEq.fderiv_eq hcomp_fd, hcomp_d.fderiv]
  rfl

lemma gaugeComp_smoothNorm {F : Gauge d} (hF : SmoothNorm F) (R : V d ≃ₗᵢ[ℝ] V d) :
    SmoothNorm (gaugeComp F R) := by
  refine ⟨fun x => by simp [hF.1], fun x => by simp, fun x hx => ?_⟩
  have hRx : R x ≠ 0 := fun h => hx (R.injective (by simpa using h))
  refine ⟨(hF.2.2 (R x) hRx).1.comp x R.toContinuousLinearEquiv.contDiff.contDiffAt, fun v hv => ?_⟩
  have hRv : R v ≠ 0 := fun h => hv (R.injective (by simpa using h))
  let g : V d → ℝ := fun y => F y ^ 2 / 2
  have hgs : ContDiffAt ℝ ∞ g (R x) := ((hF.2.2 (R x) hRx).1.pow 2).div_const 2
  change 0 < hessianDiag (g ∘ R) x v
  rw [hessianDiag_comp_isometry R hgs v]
  exact (hF.2.2 (R x) hRx).2 (R v) hRv

private lemma defining_image {Ω : Set (V d)} {x : V d} {g : V d → ℝ}
    (R : V d ≃ₗᵢ[ℝ] V d) (hg : Defining Ω x g) :
    Defining (R '' Ω) (R x) (g ∘ R.symm) := by
  have hRs : ContDiff ℝ ∞ (R.symm : V d → V d) := R.symm.toContinuousLinearEquiv.contDiff
  have hdiff : DifferentiableAt ℝ g x := hg.2.2.self_of_nhds.1.differentiableAt (by simp)
  have hfd : fderiv ℝ (g ∘ R.symm) (R x) =
      (fderiv ℝ g x).comp R.symm.toContinuousLinearEquiv.toContinuousLinearMap := by
    have h1 : HasFDerivAt g (fderiv ℝ g x) (R.symm (R x)) := by simpa using hdiff.hasFDerivAt
    exact (h1.comp (R x) R.symm.toContinuousLinearEquiv.hasFDerivAt).fderiv
  refine ⟨by simp [hg.1], ?_, ?_⟩
  · intro h0
    apply hg.2.1
    ext v
    have := congrArg (fun L : V d →L[ℝ] ℝ => L (R v)) h0
    simpa [hfd] using this
  · have hnear : ∀ᶠ z in 𝓝 (R.symm (R x)), ContDiffAt ℝ ∞ g z ∧ (z ∈ Ω ↔ g z < 0) := by
      rw [R.symm_apply_apply]; exact hg.2.2
    filter_upwards [R.symm.continuous.continuousAt.eventually hnear] with y hy
    refine ⟨hy.1.comp y hRs.contDiffAt, ?_⟩
    rw [Function.comp_apply, ← hy.2]
    exact ⟨fun ⟨w, hw, hwy⟩ => by rwa [← hwy, R.symm_apply_apply],
      fun h => ⟨R.symm y, h, R.apply_symm_apply y⟩⟩

private lemma defining_preimage {Ω : Set (V d)} {x : V d} {g : V d → ℝ}
    (R : V d ≃ₗᵢ[ℝ] V d) (hg : Defining (R '' Ω) (R x) g) :
    Defining Ω x (g ∘ R) := by
  have h := defining_image R.symm hg
  have him : R.symm '' (R '' Ω) = Ω := by
    ext y; simp
  simpa [him] using h

lemma domain_image_isometry {Ω : Set (V d)} (hΩ : V3.Domain Ω) (R : V d ≃ₗᵢ[ℝ] V d) :
    V3.Domain (R '' Ω) := by
  refine ⟨⟨?_, hΩ.1.2.1.image _ R.continuous.continuousOn, ?_, ?_⟩,
    hΩ.2.linear_image R.toLinearMap⟩
  · exact R.toContinuousLinearEquiv.toContinuousLinearMap.lipschitzWith.isBounded_image hΩ.1.1
  · change IsOpen (R.toHomeomorph '' Ω)
    exact R.toHomeomorph.isOpen_image.mpr hΩ.1.2.2.1
  · intro y hy
    have hfr : frontier (R '' Ω) = R '' frontier Ω := by
      change frontier (R.toHomeomorph '' Ω) = R.toHomeomorph '' frontier Ω
      exact (Homeomorph.image_frontier R.toHomeomorph Ω).symm
    rw [hfr] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    obtain ⟨g, hg⟩ := hΩ.1.2.2.2 x hx
    exact ⟨g ∘ R.symm, defining_image R hg⟩

lemma momentum_gaugeComp {F : Gauge d} (hF : SmoothNorm F) (R : V d ≃ₗᵢ[ℝ] V d)
    {v : V d} (hv : v ≠ 0) (w : V d) :
    momentum (gaugeComp F R) v w = momentum F (R v) (R w) := by
  have hRv : R v ≠ 0 := fun h => hv (R.injective (by simpa using h))
  have h1 := ((hF.diff hRv).hasFDerivAt.comp v R.toContinuousLinearEquiv.hasFDerivAt).fderiv
  change fderiv ℝ (F ∘ R) v w = fderiv ℝ F (R v) (R w)
  rw [h1]; rfl

lemma step_isometry_iff {F : Gauge d} (hF : SmoothNorm F) (R : V d ≃ₗᵢ[ℝ] V d)
    {Ω : Set (V d)} {s u : State d} :
    Step (gaugeComp F R) Ω s u ↔
      Step F (R '' Ω) (R s.1, R s.2) (R u.1, R u.2) := by
  have hfr : frontier (R '' Ω) = R '' frontier Ω := by
    change frontier (R.toHomeomorph '' Ω) = R.toHomeomorph '' frontier Ω
    exact (Homeomorph.image_frontier R.toHomeomorph Ω).symm
  have hmem_fr (x : V d) : R x ∈ frontier (R '' Ω) ↔ x ∈ frontier Ω := by
    rw [hfr]; exact R.injective.mem_set_image
  have hmem_Ω (x : V d) : R x ∈ R '' Ω ↔ x ∈ Ω := R.injective.mem_set_image
  constructor
  · rintro ⟨⟨hs1, hs2, g, hg, hgd⟩, ⟨hu1, t, ht, hch, hseg⟩, hu2, ⟨gr, hgr, hgr1, hgr2, hgrT⟩⟩
    have hv_ne : s.2 ≠ 0 := unit_ne_zero (F := gaugeComp F R) hs2
    have hw_ne : u.2 ≠ 0 := unit_ne_zero (F := gaugeComp F R) hu2
    have hfd_eq (x : V d) (fn : V d → ℝ) (hfn : DifferentiableAt ℝ fn x) (w : V d) :
        fderiv ℝ (fn ∘ R.symm) (R x) (R w) = fderiv ℝ fn x w := by
      have h1 : HasFDerivAt fn (fderiv ℝ fn x) (R.symm (R x)) := by simpa using hfn.hasFDerivAt
      rw [(h1.comp (R x) R.symm.toContinuousLinearEquiv.hasFDerivAt).fderiv]; simp
    refine ⟨⟨(hmem_fr s.1).mpr hs1, hs2, g ∘ R.symm, defining_image R hg, ?_⟩,
      ⟨(hmem_fr u.1).mpr hu1, t, ht, by simp [hch], fun r hr => ?_⟩, hu2,
      ⟨gr ∘ R.symm, defining_image R hgr, ?_, ?_, ?_⟩⟩
    · rw [hfd_eq s.1 g (hg.2.2.self_of_nhds.1.differentiableAt (by simp)) s.2]; exact hgd
    · have : R s.1 + r • R s.2 = R (s.1 + r • s.2) := by simp
      rw [this, hmem_Ω]; exact hseg r hr
    · rw [hfd_eq u.1 gr (hgr.2.2.self_of_nhds.1.differentiableAt (by simp)) s.2]; exact hgr1
    · rw [hfd_eq u.1 gr (hgr.2.2.self_of_nhds.1.differentiableAt (by simp)) u.2]; exact hgr2
    · intro T hT
      have hT' : fderiv ℝ gr u.1 (R.symm T) = 0 := by
        have := hfd_eq u.1 gr (hgr.2.2.self_of_nhds.1.differentiableAt (by simp)) (R.symm T)
        simpa [hT] using this.symm
      have hm := hgrT (R.symm T) hT'
      rw [momentum_gaugeComp hF R hv_ne, momentum_gaugeComp hF R hw_ne, R.apply_symm_apply] at hm
      exact hm
  · rintro ⟨⟨hs1, hs2, g, hg, hgd⟩, ⟨hu1, t, ht, hch, hseg⟩, hu2, ⟨gr, hgr, hgr1, hgr2, hgrT⟩⟩
    have hv_ne : s.2 ≠ 0 := unit_ne_zero (F := gaugeComp F R) hs2
    have hw_ne : u.2 ≠ 0 := unit_ne_zero (F := gaugeComp F R) hu2
    have hfd_eq (x : V d) (fn : V d → ℝ) (hfn : DifferentiableAt ℝ fn (R x)) (w : V d) :
        fderiv ℝ (fn ∘ R) x w = fderiv ℝ fn (R x) (R w) := by
      rw [(hfn.hasFDerivAt.comp x R.toContinuousLinearEquiv.hasFDerivAt).fderiv]; rfl
    refine ⟨⟨(hmem_fr s.1).mp hs1, hs2, g ∘ R, defining_preimage R hg, ?_⟩,
      ⟨(hmem_fr u.1).mp hu1, t, ht, R.injective (by simpa using hch), fun r hr => ?_⟩, hu2,
      ⟨gr ∘ R, defining_preimage R hgr, ?_, ?_, ?_⟩⟩
    · rw [hfd_eq s.1 g (hg.2.2.self_of_nhds.1.differentiableAt (by simp)) s.2]; exact hgd
    · rw [← hmem_Ω]; simpa using hseg r hr
    · rw [hfd_eq u.1 gr (hgr.2.2.self_of_nhds.1.differentiableAt (by simp)) s.2]; exact hgr1
    · rw [hfd_eq u.1 gr (hgr.2.2.self_of_nhds.1.differentiableAt (by simp)) u.2]; exact hgr2
    · intro T hT
      have hT' : fderiv ℝ gr (R u.1) (R T) = 0 := by
        rw [← hfd_eq u.1 gr (hgr.2.2.self_of_nhds.1.differentiableAt (by simp)) T]; exact hT
      rw [momentum_gaugeComp hF R hv_ne, momentum_gaugeComp hF R hw_ne]
      exact hgrT (R T) hT'

lemma outgoing_isometry_iff {F : Gauge d} (R : V d ≃ₗᵢ[ℝ] V d)
    {Ω : Set (V d)} {s : State d} :
    s ∈ outgoing (gaugeComp F R) Ω ↔ (R s.1, R s.2) ∈ outgoing F (R '' Ω) := by
  have hmem_fr (x : V d) : x ∈ frontier Ω ↔ R x ∈ frontier (R '' Ω) := by
    have h1 : frontier (R.toHomeomorph '' Ω) = R.toHomeomorph '' frontier Ω :=
      (Homeomorph.image_frontier R.toHomeomorph Ω).symm
    change x ∈ frontier Ω ↔ R x ∈ frontier (R.toHomeomorph '' Ω)
    rw [h1]
    exact ⟨fun hx => ⟨x, hx, rfl⟩, fun ⟨y, hy, hyx⟩ => by rwa [← R.injective hyx]⟩
  constructor
  · rintro ⟨hs1, hs2, g, hg, hgd⟩
    refine ⟨(hmem_fr s.1).mp hs1, hs2, g ∘ R.symm, defining_image R hg, ?_⟩
    have hdiff : DifferentiableAt ℝ g s.1 := hg.2.2.self_of_nhds.1.differentiableAt (by simp)
    have h1 : HasFDerivAt g (fderiv ℝ g s.1) (R.symm (R s.1)) := by simpa using hdiff.hasFDerivAt
    rw [(h1.comp (R s.1) R.symm.toContinuousLinearEquiv.hasFDerivAt).fderiv]
    simpa using hgd
  · rintro ⟨hs1, hs2, g, hg, hgd⟩
    refine ⟨(hmem_fr s.1).mpr hs1, hs2, g ∘ R, defining_preimage R hg, ?_⟩
    have hdiff : DifferentiableAt ℝ g (R s.1) := hg.2.2.self_of_nhds.1.differentiableAt (by simp)
    rw [(hdiff.hasFDerivAt.comp s.1 R.toContinuousLinearEquiv.hasFDerivAt).fderiv]
    exact hgd

lemma openFamily_of_isometry {F : Gauge d} (hF : SmoothNorm F) (R : V d ≃ₗᵢ[ℝ] V d)
    {Ω : Set (V d)} {q : ℕ} (hfam : OpenFamily (gaugeComp F R) Ω q) :
    OpenFamily F (R '' Ω) q := by
  let Φ : State d ≃ₜ State d := R.toHomeomorph.prodCongr R.toHomeomorph
  have hΦ_eq (s : State d) : Φ s = (R s.1, R s.2) := rfl
  have hstep (s u : State d) :
      Step (gaugeComp F R) Ω s u ↔ Step F (R '' Ω) (Φ s) (Φ u) :=
    step_isometry_iff hF R
  have hunique (s : State d) :
      (∃! u, Step (gaugeComp F R) Ω s u) ↔ (∃! u', Step F (R '' Ω) (Φ s) u') := by
    constructor
    · rintro ⟨u, hu, hu_uniq⟩
      refine ⟨Φ u, (hstep s u).mp hu, fun u' hu' => ?_⟩
      have hpre : Step (gaugeComp F R) Ω s (Φ.symm u') := by
        rw [hstep, Φ.apply_symm_apply]; exact hu'
      rw [← hu_uniq (Φ.symm u') hpre, Φ.apply_symm_apply]
    · rintro ⟨u', hu', hu'_uniq⟩
      refine ⟨Φ.symm u', (hstep s (Φ.symm u')).mpr (by simpa using hu'), fun u hu => ?_⟩
      have := hu'_uniq (Φ u) ((hstep s u).mp hu)
      exact Φ.injective (by simpa using this)
  have hbill_of_uniq (s : State d) (hu : ∃! u, Step (gaugeComp F R) Ω s u) :
      billiard F (R '' Ω) (Φ s) = Φ (billiard (gaugeComp F R) Ω s) := by
    classical
    obtain ⟨u, hsu, hsu_uniq⟩ := hu
    have hex : ∃ v, Step (gaugeComp F R) Ω s v := ⟨u, hsu⟩
    have hex' : ∃ v', Step F (R '' Ω) (Φ s) v' := ⟨Φ u, (hstep s u).mp hsu⟩
    have h1 : billiard (gaugeComp F R) Ω s = u := by
      unfold billiard; rw [dite_eq_left hex]; exact hsu_uniq _ hex.choose_spec
    have h2 : billiard F (R '' Ω) (Φ s) = Φ u := by
      unfold billiard; rw [dite_eq_left hex']
      have hpre : Step (gaugeComp F R) Ω s (Φ.symm hex'.choose) := by
        rw [hstep, Φ.apply_symm_apply]; exact hex'.choose_spec
      have heq := hsu_uniq _ hpre
      simpa [heq] using (Φ.apply_symm_apply hex'.choose).symm
    rw [h1, h2]
  obtain ⟨U, hU_ne, ⟨W, hW_open, hUW⟩, hU_reg⟩ := hfam
  refine ⟨Φ '' U, hU_ne.image Φ, ⟨Φ '' W, Φ.isOpenMap W hW_open, ?_⟩, ?_⟩
  · ext t
    constructor
    · rintro ⟨s, hs, rfl⟩
      rw [hUW] at hs
      exact ⟨⟨s, hs.1, rfl⟩, (outgoing_isometry_iff R).mp hs.2⟩
    · rintro ⟨⟨s, hsW, rfl⟩, htout⟩
      exact ⟨s, by rw [hUW]; exact ⟨hsW, (outgoing_isometry_iff R).mpr htout⟩, rfl⟩
  · rintro _ ⟨s, hs, rfl⟩
    obtain ⟨hq_pos, hper, hmin, hreg⟩ := hU_reg s hs
    have hiter : ∀ n ≤ q,
        (billiard F (R '' Ω))^[n] (Φ s) = Φ ((billiard (gaugeComp F R) Ω)^[n] s) := by
      intro n hn
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih (Nat.le_of_succ_le hn)]
        exact hbill_of_uniq _ (hreg n hn)
    have hper' : IsPeriodicPt (billiard F (R '' Ω)) q (Φ s) := by
      change (billiard F (R '' Ω))^[q] (Φ s) = Φ s
      rw [hiter q le_rfl, hper.eq]
    refine ⟨hq_pos, hper', ?_, ?_⟩
    · have hle : minimalPeriod (billiard F (R '' Ω)) (Φ s) ≤ q :=
        hper'.minimalPeriod_le hq_pos
      have hm_pos : 0 < minimalPeriod (billiard F (R '' Ω)) (Φ s) :=
        Function.minimalPeriod_pos_of_mem_periodicPts
          (Function.mem_periodicPts.mpr ⟨q, hq_pos, hper'⟩)
      by_contra hne
      have hlt : minimalPeriod (billiard F (R '' Ω)) (Φ s) < q := lt_of_le_of_ne hle hne
      let k := minimalPeriod (billiard F (R '' Ω)) (Φ s)
      have hk_per : IsPeriodicPt (billiard F (R '' Ω)) k (Φ s) :=
        Function.isPeriodicPt_minimalPeriod _ _
      have hk_orig : IsPeriodicPt (billiard (gaugeComp F R) Ω) k s := by
        change (billiard (gaugeComp F R) Ω)^[k] s = s
        exact Φ.injective (by rw [← hiter k hle]; exact hk_per.eq)
      have hge : q ≤ k := by rw [← hmin]; exact hk_orig.minimalPeriod_le hm_pos
      omega
    · intro i hi
      rw [hiter i hi.le]
      exact (hunique _).mp (hreg i hi)

lemma strong_comp_isometry {h : V d → ℝ} (hh : Strong h) (R : V d ≃ₗᵢ[ℝ] V d) :
    Strong (h ∘ R) := by
  intro x
  refine ⟨(hh (R x)).1, (hh (R x)).2.1.comp x R.toContinuousLinearEquiv.contDiff.contDiffAt,
    fun v hv => ?_⟩
  rw [hessianDiag_comp_isometry R (hh (R x)).2.1 v]
  exact (hh (R x)).2.2 (R v) (fun h0 => hv (R.injective (by simpa using h0)))

lemma height_isometry (R : V d ≃ₗᵢ[ℝ] V d) (v x : V d) :
    height (R v) (R x) = height v x := by
  simp [height]

lemma base_isometry (R : V d ≃ₗᵢ[ℝ] V d) (v x : V d) :
    base (R v) (R x) = R (base v x) := by
  simp [base_apply, height_isometry]

lemma side_isometry (R : V d ≃ₗᵢ[ℝ] V d) (v x : V d) :
    side (R v) (R x) = R (side v x) := by
  simp [side, coord, height_isometry, base_isometry]

lemma cone_isometry_iff (R : V d ≃ₗᵢ[ℝ] V d) (r : ℝ) (v x : V d) :
    Cone r (R v) (R x) ↔ Cone r v x := by
  simp [Cone, base_isometry, height_isometry]

lemma bowl_isometry (R : V d ≃ₗᵢ[ℝ] V d) (r : ℝ) (y : V d) :
    bowl r (R y) = bowl r y := by
  simp [bowl]

lemma lift_isometry {m : ℕ} (R : E m ≃ₗᵢ[ℝ] E m) (v : E m) (h : E m → ℝ) (x : E m) :
    lift (R v) (h ∘ R.symm) (R x) = lift v h x := by
  simp [lift, height_isometry, side_isometry]

lemma singleCap_isometry (R : V d ≃ₗᵢ[ℝ] V d) (v : V d) (h : V d → ℝ) (x : V d) :
    singleCap (R v) (h ∘ R.symm) (R x) = singleCap v h x := by
  simp [singleCap, height_isometry, side_isometry, bowl_isometry]

/-- Rotated version of `Deform.uniform_cap`: wraps a `k`-independent cap family at axis `v`
into a `k`-independent cap family `G_rot p := G p ∘ R.symm` at axis `R v`, realizing the
unrotated patch on `gaugeComp F R` while keeping `O_k(‖p‖)` Lipschitz jet bounds on `F`! -/
theorem Deform.uniform_cap_isometry {m : ℕ} {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [FiniteDimensional ℝ P] {v : E m} {q : P → U m → E m}
    (h : Deform v q) (R : E m ≃ₗᵢ[ℝ] E m) {r : ℝ} (hr : 0 < r) :
    ∃ G_rot : P → E m → ℝ,
      (∀ p y, r ≤ ‖y‖ → G_rot p y = bowl 1 y) ∧
      (∀ᶠ p in 𝓝 (0 : P),
        Immersed (q p) (normal v (q p)) ∧
        Cone r (R v) (R (normal v (q p) 0)) ∧
        0 < height (R v) (R (normal v (q p) 0)) ∧
        Strong (G_rot p) ∧
        ∀ F : Gauge (m + 1),
          (F : E m → ℝ) =ᶠ[𝓝 (R (normal v (q p) 0))] lift (R v) (G_rot p) →
          momentum (gaugeComp F R) ∘ normal v (q p) =ᶠ[𝓝 0] form (q p)) ∧
      (∀ k : ℕ, ∃ C δ : ℝ, 0 ≤ C ∧ 0 < δ ∧ ∀ p : P, ‖p‖ < δ →
        ∀ x ∈ Metric.sphere (0 : E m) 1,
          dist (iteratedFDeriv ℝ k (singleCap (R v) (G_rot p)) x)
            (iteratedFDeriv ℝ k (fun y : E m => ‖y‖) x) ≤ C * ‖p‖) := by
  obtain ⟨G, hG0, hG_sm, hG_out, hG_ev, _⟩ := Deform.uniform_cap h hr
  let G_rot : P → E m → ℝ := fun p y => G p (R.symm y)
  have hG_rot0 : G_rot 0 = bowl 1 := by
    ext y; simp [G_rot, hG0, bowl_isometry]
  have hG_rot_out : ∀ p y, r ≤ ‖y‖ → G_rot p y = bowl 1 y := by
    intro p y hy
    change G p (R.symm y) = bowl 1 y
    rw [hG_out p (R.symm y) (by simpa using hy), bowl_isometry]
  have hG_rot_sm : ∀ y, ContDiffAt ℝ ∞ (uncurry G_rot) (0, y) := by
    intro y
    have hmap : ContDiff ℝ ∞ (fun z : P × E m => (z.1, R.symm z.2)) :=
      contDiff_fst.prodMk (R.symm.toContinuousLinearEquiv.contDiff.comp contDiff_snd)
    exact (hG_sm (R.symm y)).comp (0, y) hmap.contDiffAt
  have hzero : singleCap (R v) (G_rot 0) = fun x => ‖x‖ := by
    ext x; simp [singleCap, hG_rot0]
  refine ⟨G_rot, hG_rot_out, ?_, ?_⟩
  · filter_upwards [hG_ev] with p ⟨himm, hcone, hht, hstr, hret⟩
    refine ⟨himm, (cone_isometry_iff R r v _).mpr hcone,
      by rwa [height_isometry], strong_comp_isometry hstr R.symm, fun F hF => ?_⟩
    apply hret (gaugeComp F R)
    filter_upwards [R.continuous.continuousAt.eventually hF] with y hy
    change F (R y) = lift v (G p) y
    rw [hy]
    exact lift_isometry R v (G p) y
  · intro k
    obtain ⟨C, δ, hC0, hδ0, hlip⟩ :=
      compact_jets_lipschitz (h := fun p => singleCap (R v) (G_rot p))
        (isCompact_sphere (0 : E m) 1)
        (fun x hx => cap_smooth (by intro h0; simp [h0] at hx) hG_rot_out hG_rot_sm) k
    refine ⟨C, δ, hC0, hδ0, fun p hp x hx => ?_⟩
    rw [← hzero]
    exact hlip p hp x hx

/-! ### Section 5: Planar Rotation `rot2` Separating Two Finite Sets of Planar Axes -/

section Rot2

variable {m : ℕ} [NeZero m]

def rot2Fun (m : ℕ) [NeZero m] (φ : ℝ) (x : E m) : E m :=
  (WithLp.equiv 2 (Fin (m + 1) → ℝ)).symm fun i =>
    if i.val = 0 then cos φ * x ⟨0, by omega⟩ - sin φ * x ⟨1, by have := NeZero.pos m; omega⟩
    else if i.val = 1 then sin φ * x ⟨0, by omega⟩ + cos φ * x ⟨1, by have := NeZero.pos m; omega⟩
    else x i

lemma rot2Fun_apply (φ : ℝ) (x : E m) (i : Fin (m + 1)) :
    rot2Fun m φ x i =
      if i.val = 0 then cos φ * x ⟨0, by omega⟩ - sin φ * x ⟨1, by have := NeZero.pos m; omega⟩
      else if i.val = 1 then sin φ * x ⟨0, by omega⟩ + cos φ * x ⟨1, by have := NeZero.pos m; omega⟩
      else x i := rfl

lemma rot2Fun_apply_0 (φ : ℝ) (x : E m) :
    rot2Fun m φ x ⟨0, by omega⟩ =
      cos φ * x ⟨0, by omega⟩ - sin φ * x ⟨1, by have := NeZero.pos m; omega⟩ := by
  rw [rot2Fun_apply]; simp

lemma rot2Fun_apply_1 (φ : ℝ) (x : E m) :
    rot2Fun m φ x ⟨1, by have := NeZero.pos m; omega⟩ =
      sin φ * x ⟨0, by omega⟩ + cos φ * x ⟨1, by have := NeZero.pos m; omega⟩ := by
  rw [rot2Fun_apply]; simp

lemma rot2Fun_apply_other (φ : ℝ) (x : E m) {i : Fin (m + 1)} (h0 : i.val ≠ 0) (h1 : i.val ≠ 1) :
    rot2Fun m φ x i = x i := by
  rw [rot2Fun_apply, ite_eq_right h0, ite_eq_right h1]

def rot2LM (m : ℕ) [NeZero m] (φ : ℝ) : E m →ₗ[ℝ] E m where
  toFun := rot2Fun m φ
  map_add' x y := by
    ext i
    rw [PiLp.add_apply, rot2Fun_apply, rot2Fun_apply, rot2Fun_apply]
    by_cases h0 : i.val = 0
    · rw [ite_eq_left h0, ite_eq_left h0, ite_eq_left h0, PiLp.add_apply, PiLp.add_apply]; ring
    · by_cases h1 : i.val = 1
      · rw [ite_eq_right h0, ite_eq_right h0, ite_eq_right h0,
          ite_eq_left h1, ite_eq_left h1, ite_eq_left h1, PiLp.add_apply, PiLp.add_apply]; ring
      · rw [ite_eq_right h0, ite_eq_right h0, ite_eq_right h0,
          ite_eq_right h1, ite_eq_right h1, ite_eq_right h1, PiLp.add_apply]
  map_smul' c x := by
    ext i
    rw [RingHom.id_apply, PiLp.smul_apply, smul_eq_mul, rot2Fun_apply, rot2Fun_apply]
    by_cases h0 : i.val = 0
    · rw [ite_eq_left h0, ite_eq_left h0, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul]; ring
    · by_cases h1 : i.val = 1
      · rw [ite_eq_right h0, ite_eq_right h0, ite_eq_left h1, ite_eq_left h1,
          PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul]; ring
      · rw [ite_eq_right h0, ite_eq_right h0, ite_eq_right h1, ite_eq_right h1,
          PiLp.smul_apply, smul_eq_mul]

lemma rot2LM_norm_sq (φ : ℝ) (x : E m) : ‖rot2LM m φ x‖ ^ 2 = ‖x‖ ^ 2 := by
  have hm : 1 ≤ m := NeZero.pos m
  let i0 : Fin (m + 1) := ⟨0, by omega⟩
  let i1 : Fin (m + 1) := ⟨1, by omega⟩
  have h01 : i0 ≠ i1 := fun h => by have := congrArg Fin.val h; exact Nat.zero_ne_one this
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0), ← Finset.add_sum_erase _ _ (Finset.mem_univ i0)]
  have hi1_mem : i1 ∈ Finset.univ.erase i0 := Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_univ _⟩
  rw [← Finset.add_sum_erase _ _ hi1_mem, ← Finset.add_sum_erase _ _ hi1_mem]
  have hrest : ∑ i ∈ (Finset.univ.erase i0).erase i1, ‖rot2LM m φ x i‖ ^ 2 =
      ∑ i ∈ (Finset.univ.erase i0).erase i1, ‖x i‖ ^ 2 := by
    apply Finset.sum_congr rfl; intro i hi
    have hne1 : i ≠ i1 := (Finset.mem_erase.mp hi).1
    have hne0 : i ≠ i0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
    have hv0 : i.val ≠ 0 := fun h => hne0 (Fin.ext h)
    have hv1 : i.val ≠ 1 := fun h => hne1 (Fin.ext h)
    change ‖rot2Fun m φ x i‖ ^ 2 = ‖x i‖ ^ 2
    rw [rot2Fun_apply_other φ x hv0 hv1]
  rw [hrest, ← add_assoc, ← add_assoc]
  congr 1
  change ‖rot2Fun m φ x i0‖ ^ 2 + ‖rot2Fun m φ x i1‖ ^ 2 = ‖x i0‖ ^ 2 + ‖x i1‖ ^ 2
  rw [rot2Fun_apply_0, rot2Fun_apply_1, Real.norm_eq_abs, Real.norm_eq_abs,
    Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, sq_abs, sq_abs]
  linear_combination ((x i0) ^ 2 + (x i1) ^ 2) * sin_sq_add_cos_sq φ

lemma rot2LM_comp (φ ψ : ℝ) (x : E m) :
    rot2LM m φ (rot2LM m ψ x) = rot2LM m (φ + ψ) x := by
  ext i
  change rot2Fun m φ (rot2Fun m ψ x) i = rot2Fun m (φ + ψ) x i
  by_cases h0 : i.val = 0
  · have hi : i = ⟨0, by omega⟩ := Fin.ext h0; rw [hi]
    rw [rot2Fun_apply_0, rot2Fun_apply_0, rot2Fun_apply_0, rot2Fun_apply_1, cos_add, sin_add]; ring
  · by_cases h1 : i.val = 1
    · have hi : i = ⟨1, by have := NeZero.pos m; omega⟩ := Fin.ext h1; rw [hi]
      rw [rot2Fun_apply_1, rot2Fun_apply_0, rot2Fun_apply_1, rot2Fun_apply_1, cos_add, sin_add]; ring
    · rw [rot2Fun_apply_other φ _ h0 h1, rot2Fun_apply_other ψ _ h0 h1, rot2Fun_apply_other (φ + ψ) _ h0 h1]

lemma rot2LM_zero (x : E m) : rot2LM m 0 x = x := by
  ext i
  change rot2Fun m 0 x i = x i
  by_cases h0 : i.val = 0
  · have hi : i = ⟨0, by omega⟩ := Fin.ext h0; rw [hi]
    rw [rot2Fun_apply_0, cos_zero, sin_zero]; ring
  · by_cases h1 : i.val = 1
    · have hi : i = ⟨1, by have := NeZero.pos m; omega⟩ := Fin.ext h1; rw [hi]
      rw [rot2Fun_apply_1, cos_zero, sin_zero]; ring
    · rw [rot2Fun_apply_other 0 _ h0 h1]

/-- Planar rotation by angle `φ` in the `(e₀, e₁)` plane, fixing all orthogonal coordinates. -/
def rot2 (m : ℕ) [NeZero m] (φ : ℝ) : E m ≃ₗᵢ[ℝ] E m where
  toLinearEquiv := LinearEquiv.ofLinearMap (rot2LM m φ) (rot2LM m (-φ))
    (LinearMap.ext fun x => by change rot2LM m φ (rot2LM m (-φ) x) = x; rw [rot2LM_comp, add_neg_cancel, rot2LM_zero])
    (LinearMap.ext fun x => by change rot2LM m (-φ) (rot2LM m φ x) = x; rw [rot2LM_comp, neg_add_cancel, rot2LM_zero])
  norm_map' x := by
    change ‖rot2LM m φ x‖ = ‖x‖
    have hsq := rot2LM_norm_sq φ x
    nlinarith [norm_nonneg (rot2LM m φ x), norm_nonneg x]

lemma rot2_dir2 (φ α : ℝ) : rot2 m φ (V3.dir2 α) = V3.dir2 (α + φ) := by
  have hm : 1 ≤ m := NeZero.pos m
  have he0 (i : Fin (m + 1)) : (V3.e0 (m := m)) i = if i.val = 0 then 1 else 0 := by
    unfold V3.e0 EuclideanSpace.single
    by_cases h0 : i.val = 0
    · have hi : i = 0 := Fin.ext h0; simp [hi]
    · have hi : i ≠ 0 := fun hc => h0 (congrArg Fin.val hc); simp [hi, h0]
  have he1 (i : Fin (m + 1)) : (V3.e1 (m := m)) i = if i.val = 1 then 1 else 0 := by
    unfold V3.e1 EuclideanSpace.single
    by_cases h1 : i.val = 1
    · have hi : i = ⟨1, by omega⟩ := Fin.ext h1; simp [hi]
    · have hi : i ≠ ⟨1, by omega⟩ := fun hc => h1 (congrArg Fin.val hc); simp [hi, h1]
  have hdir (θ : ℝ) (i : Fin (m + 1)) :
      (V3.dir2 (m := m) θ) i = if i.val = 0 then cos θ else if i.val = 1 then sin θ else 0 := by
    unfold V3.dir2
    rw [PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul, he0, he1]
    by_cases h0 : i.val = 0
    · rw [ite_eq_left h0, ite_eq_right (by omega : i.val ≠ 1), ite_eq_left h0]; ring
    · by_cases h1 : i.val = 1
      · rw [ite_eq_right h0, ite_eq_left h1, ite_eq_right h0, ite_eq_left h1]; ring
      · rw [ite_eq_right h0, ite_eq_right h1, ite_eq_right h0, ite_eq_right h1]; ring
  ext i
  change rot2Fun m φ (V3.dir2 α) i = V3.dir2 (α + φ) i
  rw [rot2Fun_apply, hdir α ⟨0, by omega⟩, hdir α ⟨1, by omega⟩, hdir α i, hdir (α + φ) i]
  simp only [↓reduceIte, Nat.one_ne_zero]
  by_cases h0 : i.val = 0
  · rw [ite_eq_left h0, ite_eq_left h0, cos_add]; ring
  · by_cases h1 : i.val = 1
    · rw [ite_eq_right h0, ite_eq_left h1, ite_eq_right h0, ite_eq_left h1, sin_add]; ring
    · rw [ite_eq_right h0, ite_eq_right h1, ite_eq_right h0, ite_eq_right h1, ite_eq_right h0, ite_eq_right h1]

lemma rot2_left2 (φ α : ℝ) : rot2 m φ (V3.left2 α) = V3.left2 (α + φ) := by
  have h1 : V3.left2 (m := m) α = V3.dir2 (α + π / 2) := by
    unfold V3.left2 V3.dir2; rw [cos_add_pi_div_two, sin_add_pi_div_two]
  have h2 : V3.left2 (m := m) (α + φ) = V3.dir2 (α + φ + π / 2) := by
    unfold V3.left2 V3.dir2; rw [cos_add_pi_div_two, sin_add_pi_div_two]
  rw [h1, rot2_dir2, h2]
  congr 1; ring

lemma rot2_apply_dir2_span_finite (a : E m) (β : ℝ) :
    {φ ∈ Ioo (0 : ℝ) (2 * π) | rot2 m φ (V3.dir2 β) ∈ Submodule.span ℝ ({a} : Set (E m))}.Finite := by
  by_contra hinf
  have h3 : ∃ φ₁ ∈ {φ ∈ Ioo (0 : ℝ) (2 * π) | rot2 m φ (V3.dir2 β) ∈ Submodule.span ℝ ({a} : Set (E m))},
      ∃ φ₂ ∈ {φ ∈ Ioo (0 : ℝ) (2 * π) | rot2 m φ (V3.dir2 β) ∈ Submodule.span ℝ ({a} : Set (E m))},
      ∃ φ₃ ∈ {φ ∈ Ioo (0 : ℝ) (2 * π) | rot2 m φ (V3.dir2 β) ∈ Submodule.span ℝ ({a} : Set (E m))},
      φ₁ ≠ φ₂ ∧ φ₁ ≠ φ₃ ∧ φ₂ ≠ φ₃ := by
    have hne1 : {φ ∈ Ioo (0 : ℝ) (2 * π) | rot2 m φ (V3.dir2 β) ∈ Submodule.span ℝ ({a} : Set (E m))}.Nonempty :=
      Set.Infinite.nonempty hinf
    obtain ⟨φ₁, h1⟩ := hne1
    have hne2 : ({φ ∈ Ioo (0 : ℝ) (2 * π) | rot2 m φ (V3.dir2 β) ∈ Submodule.span ℝ ({a} : Set (E m))} \ {φ₁}).Nonempty :=
      (Set.Infinite.sdiff hinf (Set.finite_singleton φ₁)).nonempty
    obtain ⟨φ₂, h2, h21⟩ := hne2
    have hne3 : ({φ ∈ Ioo (0 : ℝ) (2 * π) | rot2 m φ (V3.dir2 β) ∈ Submodule.span ℝ ({a} : Set (E m))} \ {φ₁, φ₂}).Nonempty :=
      (Set.Infinite.sdiff hinf (Set.toFinite {φ₁, φ₂})).nonempty
    obtain ⟨φ₃, h3, h312⟩ := hne3
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at h21 h312
    exact ⟨φ₁, h1, φ₂, h2, φ₃, h3, Ne.symm h21, Ne.symm h312.1, Ne.symm h312.2⟩
  obtain ⟨φ₁, ⟨h1_mem, h1_sp⟩, φ₂, ⟨h2_mem, h2_sp⟩, φ₃, ⟨h3_mem, h3_sp⟩, h12, h13, h23⟩ := h3
  have hnorm_dir (θ : ℝ) : ‖V3.dir2 (m := m) θ‖ = 1 := by
    have hsq : ‖V3.dir2 (m := m) θ‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq]; exact V3.dir2_norm_sq θ
    nlinarith [norm_nonneg (V3.dir2 (m := m) θ)]
  have hpar (φ ψ : ℝ)
      (hφ : rot2 m φ (V3.dir2 β) ∈ Submodule.span ℝ ({a} : Set (E m)))
      (hψ : rot2 m ψ (V3.dir2 β) ∈ Submodule.span ℝ ({a} : Set (E m))) :
      sin (φ - ψ) = 0 := by
    rw [rot2_dir2] at hφ hψ
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp hφ
    obtain ⟨s, hs⟩ := Submodule.mem_span_singleton.mp hψ
    have hr_ne : r ≠ 0 := by
      intro h0; subst h0; rw [zero_smul] at hr
      have := hnorm_dir (β + φ); rw [← hr, norm_zero] at this; norm_num at this
    have hcomb : V3.dir2 (m := m) (β + ψ) = (s / r) • V3.dir2 (m := m) (β + φ) := by
      rw [← hr, ← hs, smul_smul, div_mul_cancel₀ _ hr_ne]
    have hdot := congrArg (fun v => inner ℝ v (V3.left2 (m := m) (β + φ))) hcomb
    rw [real_inner_smul_left, V3.dir2_left2, V3.dir2_left2, sub_self, sin_zero, mul_zero] at hdot
    have heq : (β + ψ) - (β + φ) = -(φ - ψ) := by ring
    rw [heq, sin_neg] at hdot
    linarith
  have hsin_eq (x y : ℝ) (hx : x ∈ Ioo (0 : ℝ) (2 * π)) (hy : y ∈ Ioo (0 : ℝ) (2 * π))
      (hxy : x < y) (hs : sin (y - x) = 0) : y - x = π := by
    obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp hs
    have hpos : (0 : ℝ) < (k : ℝ) * π := by rw [hk]; linarith
    have hlt2 : (k : ℝ) * π < 2 * π := by rw [hk]; linarith [hx.1, hy.2]
    have hk_gt : (0 : ℝ) < (k : ℝ) := by nlinarith [pi_pos]
    have hk_lt : (k : ℝ) < 2 := by nlinarith [pi_pos]
    have hk1 : k = 1 := by
      have h1 : (0 : ℤ) < k := by exact_mod_cast hk_gt
      have h2 : k < (2 : ℤ) := by exact_mod_cast hk_lt
      omega
    rw [← hk, hk1]; simp
  have h3_contra (u v w : ℝ)
      (hu : u ∈ Ioo (0 : ℝ) (2 * π)) (hv : v ∈ Ioo (0 : ℝ) (2 * π)) (hw : w ∈ Ioo (0 : ℝ) (2 * π))
      (huv : u < v) (hvw : v < w)
      (hsu : rot2 m u (V3.dir2 β) ∈ Submodule.span ℝ ({a} : Set (E m)))
      (hsv : rot2 m v (V3.dir2 β) ∈ Submodule.span ℝ ({a} : Set (E m)))
      (hsw : rot2 m w (V3.dir2 β) ∈ Submodule.span ℝ ({a} : Set (E m))) : False := by
    have h1 := hsin_eq u v hu hv huv (hpar v u hsv hsu)
    have h2 := hsin_eq v w hv hw hvw (hpar w v hsw hsv)
    linarith [hu.1, hw.2]
  rcases lt_or_gt_of_ne h12 with h12' | h12' <;>
    rcases lt_or_gt_of_ne h13 with h13' | h13' <;>
    rcases lt_or_gt_of_ne h23 with h23' | h23'
  · exact h3_contra φ₁ φ₂ φ₃ h1_mem h2_mem h3_mem h12' h23' h1_sp h2_sp h3_sp
  · exact h3_contra φ₁ φ₃ φ₂ h1_mem h3_mem h2_mem h13' h23' h1_sp h3_sp h2_sp
  · linarith
  · exact h3_contra φ₃ φ₁ φ₂ h3_mem h1_mem h2_mem h13' h12' h3_sp h1_sp h2_sp
  · exact h3_contra φ₂ φ₁ φ₃ h2_mem h1_mem h3_mem h12' h13' h2_sp h1_sp h3_sp
  · linarith
  · exact h3_contra φ₂ φ₃ φ₁ h2_mem h3_mem h1_mem h23' h13' h2_sp h3_sp h1_sp
  · exact h3_contra φ₃ φ₂ φ₁ h3_mem h2_mem h1_mem h23' h12' h3_sp h2_sp h1_sp

/-- Given any finite set `A : Set (E m)` and any finite set of angles `Θ : Set ℝ`, there exists
a planar rotation angle `φ` such that `rot2 m φ (left2 θ)` avoids `span ℝ {a}` for all `a ∈ A, θ ∈ Θ`. -/
theorem exists_separating_rot2 {A : Set (E m)} (hA : A.Finite) {Θ : Set ℝ} (hΘ : Θ.Finite) :
    ∃ φ : ℝ, ∀ a ∈ A, ∀ θ ∈ Θ, rot2 m φ (V3.left2 θ) ∉ Submodule.span ℝ ({a} : Set (E m)) := by
  let bad : Set ℝ := ⋃ a ∈ A, ⋃ θ ∈ Θ,
    {φ ∈ Ioo (0 : ℝ) (2 * π) | rot2 m φ (V3.left2 θ) ∈ Submodule.span ℝ ({a} : Set (E m))}
  have hbad_fin : bad.Finite := by
    refine hA.biUnion fun a _ => hΘ.biUnion fun θ _ => ?_
    have hl : V3.left2 (m := m) θ = V3.dir2 (θ + π / 2) := by
      unfold V3.left2 V3.dir2; rw [cos_add_pi_div_two, sin_add_pi_div_two]
    simpa only [hl] using rot2_apply_dir2_span_finite a (θ + π / 2)
  have hinf : (Ioo (0 : ℝ) (2 * π)).Infinite := Set.Ioo_infinite (by positivity)
  obtain ⟨φ, hφ_mem, hφ_not⟩ := (hinf.sdiff hbad_fin).nonempty
  refine ⟨φ, fun a ha θ hθ hsp => hφ_not ?_⟩
  exact Set.mem_biUnion ha (Set.mem_biUnion hθ ⟨hφ_mem, hsp⟩)

end Rot2

end IsometryCov

end MinkowskiBilliard.V4.T1
