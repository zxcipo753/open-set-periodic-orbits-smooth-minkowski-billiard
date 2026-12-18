module

public import MinkowskiBilliardLean.V4.Corollary2Aux

/-! Proof of `V4.Corollary2` (`v4.0.0`, Section 14.4):
If a smooth reversible strongly convex planar norm `F` and a smooth positively curved planar
table `Ω` admit a positive-collision-measure set of periodic triangles, then for every `k : ℕ`
and `ε > 0` there exist `C^k`-`ε`-close `(F', Ω')` admitting an open family `U` of periodic
triangles containing an analytic point `s ∈ U`. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function Metric
open scoped ContDiff
namespace MinkowskiBilliard.V4

open V3 V3.Planar

section GeometryHelpers

/-- Every open segment point between two distinct unit vectors of a `StrongGauge μ` lies strictly
inside the unit ball (`μ < 1`). -/
private theorem strongGauge_segment_lt_one {μ : P → ℝ} (hμ : StrongGauge μ) {a b : P}
    (ha : μ a = 1) (hb : μ b = 1) (hab : a ≠ b) {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
    μ ((1 - s) • a + s • b) < 1 := by
  have ha_ne : a ≠ 0 := fun h => by rw [h, hμ.zero] at ha; norm_num at ha
  have hb_ne : b ≠ 0 := fun h => by rw [h, hμ.zero] at hb; norm_num at hb
  by_cases hhit : ∃ t₀ ∈ Set.Icc (0 : ℝ) 1, (1 - t₀) • a + t₀ • b = 0
  · obtain ⟨t₀, ht₀, h0⟩ := hhit
    rcases eq_or_lt_of_le ht₀.1 with rfl | ht0_pos
    · simp at h0; exact (ha_ne h0).elim
    rcases eq_or_lt_of_le ht₀.2 with rfl | ht0_lt1
    · simp at h0; exact (hb_ne h0).elim
    have hb_eq : b = -((1 - t₀) / t₀) • a := by
      have h1 : t₀ • b = -(1 - t₀) • a := by rw [neg_smul]; exact eq_neg_of_add_eq_zero_right h0
      have h2 := congrArg (fun w : P => t₀⁻¹ • w) h1
      simp only [smul_smul, inv_mul_cancel₀ ht0_pos.ne', one_smul] at h2
      rw [h2]; congr 1; field_simp [ht0_pos.ne']
    have ha_eq : a = -(t₀ / (1 - t₀)) • b := by
      have h1 : (1 - t₀) • a = -t₀ • b := by rw [neg_smul]; exact eq_neg_of_add_eq_zero_left h0
      have h2 := congrArg (fun w : P => (1 - t₀)⁻¹ • w) h1
      simp only [smul_smul, inv_mul_cancel₀ (by linarith : 1 - t₀ ≠ 0), one_smul] at h2
      rw [h2]; congr 1; field_simp [show 1 - t₀ ≠ 0 by linarith]
    rcases lt_trichotomy s t₀ with hlt | rfl | hgt
    · have hcomb : (1 - s) • a + s • b = ((t₀ - s) / t₀) • a := by
        rw [hb_eq, smul_smul, ← add_smul]; congr 1; field_simp [ht0_pos.ne']; ring
      rw [hcomb, hμ.hom _ (div_nonneg (by linarith) ht0_pos.le), ha, mul_one,
        div_lt_one ht0_pos]
      linarith [hs.1]
    · rw [h0, hμ.zero]; exact zero_lt_one
    · have h1mt0 : 0 < 1 - t₀ := by linarith
      have hcomb : (1 - s) • a + s • b = ((s - t₀) / (1 - t₀)) • b := by
        rw [ha_eq, smul_smul, ← add_smul]; congr 1; field_simp [h1mt0.ne']; ring
      rw [hcomb, hμ.hom _ (div_nonneg (by linarith) h1mt0.le), hb, mul_one,
        div_lt_one h1mt0]
      linarith [hs.2]
  · push Not at hhit
    let γ : ℝ → P := fun t => a + t • (b - a)
    have hγ_eq (t : ℝ) : γ t = (1 - t) • a + t • b := by dsimp only [γ]; module
    let φ : ℝ → ℝ := fun t => energy μ (γ t)
    have hφ0 : φ 0 = 1 / 2 := by simp [φ, γ, energy, ha]
    have hφ1 : φ 1 = 1 / 2 := by
      have h1 : γ 1 = b := by rw [hγ_eq]; simp
      simp [φ, h1, energy, hb]
    have hφ_sm (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : ContDiffAt ℝ ∞ φ t := by
      have hne_t : γ t ≠ 0 := hγ_eq t ▸ hhit t ht
      have hE : ContDiffAt ℝ ∞ (energy μ) (γ t) := ((hμ.smooth _ hne_t).pow 2).div_const 2
      exact hE.comp t (contDiffAt_const.add (contDiffAt_id.smul contDiffAt_const))
    have hφ_dd (t : ℝ) (ht : t ∈ Set.Ioo (0 : ℝ) 1) : 0 < deriv (deriv φ) t := by
      have hne_t : γ t ≠ 0 := hγ_eq t ▸ hhit t (Set.Ioo_subset_Icc_self ht)
      have hE_sm : ContDiffAt ℝ ∞ (energy μ) (γ t) := ((hμ.smooth _ hne_t).pow 2).div_const 2
      have hshift : (fun r : ℝ => φ (t + r)) = fun r : ℝ => energy μ (γ t + r • (b - a)) := by
        funext r; simp only [φ, γ]; congr 1; module
      have hd2 : deriv (deriv φ) t = deriv (deriv (fun r : ℝ => φ (t + r))) 0 := by
        have h1 := iteratedFDeriv_comp_add_right (𝕜 := ℝ) 2 (f := φ) t (0 : ℝ)
        have h2 : (fun r => φ (r + t)) = fun r => φ (t + r) := by funext r; rw [add_comm]
        rw [h2, zero_add] at h1
        have h3 := congrArg (fun M => M (fun _ => (1 : ℝ))) h1
        have hl : deriv (deriv φ) t = (iteratedFDeriv ℝ 2 φ t) (fun _ => 1) := by
          rw [← iteratedDeriv_eq_iteratedFDeriv, iteratedDeriv_succ, iteratedDeriv_one]
        have hr : deriv (deriv (fun r : ℝ => φ (t + r))) 0 =
            (iteratedFDeriv ℝ 2 (fun r : ℝ => φ (t + r)) 0) (fun _ => 1) := by
          rw [← iteratedDeriv_eq_iteratedFDeriv, iteratedDeriv_succ, iteratedDeriv_one]
        rw [hl, hr]; exact h3.symm
      rw [hd2, hshift]
      have hba_ne : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
      have hdd_eq : deriv (deriv (fun r : ℝ => energy μ (γ t + r • (b - a)))) 0 =
          hessianDiag (energy μ) (γ t) (b - a) := by
        have hE_c1 : ∀ᶠ y in 𝓝 (γ t), DifferentiableAt ℝ (energy μ) y :=
          ((hE_sm.of_le (show (1 : ℕ∞ω) ≤ ∞ by simp)).eventually (by simp)).mono
            fun _ h => h.differentiableAt (by simp)
        have hline : Tendsto (fun r : ℝ => γ t + r • (b - a)) (𝓝 (0 : ℝ)) (𝓝 (γ t)) := by
          have hc : Continuous (fun r : ℝ => γ t + r • (b - a)) :=
            continuous_const.add (continuous_id.smul continuous_const)
          simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto
        have hd1 : deriv (fun r : ℝ => energy μ (γ t + r • (b - a))) =ᶠ[𝓝 (0 : ℝ)]
            fun r => fderiv ℝ (energy μ) (γ t + r • (b - a)) (b - a) := by
          filter_upwards [hline.eventually hE_c1] with r hr
          have hl : HasDerivAt (fun u : ℝ => γ t + u • (b - a)) (b - a) r := by
            simpa using (hasDerivAt_const r (γ t)).fun_add ((hasDerivAt_id' r).smul_const (b - a))
          exact (hr.hasFDerivAt.comp_hasDerivAt r hl).deriv
        rw [(hd1.deriv).eq_of_nhds]
        have hl0 : HasDerivAt (fun u : ℝ => γ t + u • (b - a)) (b - a) 0 := by
          simpa using (hasDerivAt_const (0 : ℝ) (γ t)).fun_add ((hasDerivAt_id' (0 : ℝ)).smul_const (b - a))
        have hfd_at : HasFDerivAt (fderiv ℝ (energy μ)) (fderiv ℝ (fderiv ℝ (energy μ)) (γ t))
            (γ t + (0 : ℝ) • (b - a)) := by
          simpa using ((hE_sm.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)).hasFDerivAt
        exact ((ContinuousLinearMap.apply ℝ ℝ (b - a)).hasFDerivAt.comp_hasDerivAt 0
          (hfd_at.comp_hasDerivAt 0 hl0)).deriv
      rw [hdd_eq]
      exact hμ.curved (γ t) hne_t (b - a) hba_ne
    have hsc : StrictConvexOn ℝ (Set.Icc (0 : ℝ) 1) φ :=
      strictConvexOn_of_deriv2_pos (convex_Icc 0 1)
        (fun t ht => (hφ_sm t ht).continuousAt.continuousWithinAt)
        (fun t ht => hφ_dd t (by simpa [interior_Icc] using ht))
    have hlt := hsc.2 (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)
      zero_ne_one (by linarith [hs.2] : (0 : ℝ) < 1 - s) hs.1 (by ring)
    have harg : (1 - s) • (0 : ℝ) + s • (1 : ℝ) = s := by simp [smul_eq_mul]
    rw [harg, hφ0, hφ1] at hlt
    have hE_lt : energy μ ((1 - s) • a + s • b) < 1 / 2 := by
      simp only [φ, hγ_eq, smul_eq_mul] at hlt; linarith
    unfold energy at hE_lt
    have hnn : 0 ≤ μ ((1 - s) • a + s • b) := hμ.nonneg _
    nlinarith

/-- On a strictly convex body `body μ o` (`StrongGauge μ`), two distinct frontier points cannot
share the same supporting outward unit normal `u`. -/
private theorem frontier_eq_of_same_normal {μ : P → ℝ} (hμ : StrongGauge μ) {o x₁ x₂ u : P}
    (hu : u ≠ 0) (hx₁ : μ (x₁ - o) = 1) (hx₂ : μ (x₂ - o) = 1)
    (hm₁ : ∀ y ∈ closure (StrongGauge.body μ o), inner ℝ u (y - o) ≤ inner ℝ u (x₁ - o))
    (hm₂ : ∀ y ∈ closure (StrongGauge.body μ o), inner ℝ u (y - o) ≤ inner ℝ u (x₂ - o)) :
    x₁ = x₂ := by
  by_contra hne
  have h1_mem : x₁ ∈ closure (StrongGauge.body μ o) := (hμ.frontier_of_val hx₁).1
  have h2_mem : x₂ ∈ closure (StrongGauge.body μ o) := (hμ.frontier_of_val hx₂).1
  have heq_in : inner ℝ u (x₁ - o) = inner ℝ u (x₂ - o) := le_antisymm (hm₂ x₁ h1_mem) (hm₁ x₂ h2_mem)
  let a := x₁ - o
  let b := x₂ - o
  have hab_ne : a ≠ b := fun h => hne (sub_left_inj.mp h)
  have hmid_lt : μ ((1 / 2 : ℝ) • (a + b)) < 1 := by
    have h := strongGauge_segment_lt_one hμ hx₁ hx₂ hab_ne (s := 1 / 2) (by norm_num)
    have heq : (1 - (1 / 2 : ℝ)) • a + (1 / 2 : ℝ) • b = (1 / 2 : ℝ) • (a + b) := by module
    rwa [heq] at h
  let m := o + (1 / 2 : ℝ) • (a + b)
  have hm_mem : m ∈ StrongGauge.body μ o := by
    change μ (m - o) < 1; simpa [m] using hmid_lt
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp (hμ.body_open o) m hm_mem
  let y := m + (r / (2 * ‖u‖)) • u
  have hy_mem : y ∈ StrongGauge.body μ o := by
    apply hball
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg (by positivity), div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith [norm_pos_iff.mpr hu]
  have hle := hm₁ y (subset_closure hy_mem)
  have hrew : y - o = (1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b + (r / (2 * ‖u‖)) • u := by
    dsimp only [y, m]; module
  rw [hrew, inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right,
    real_inner_smul_right, real_inner_self_eq_norm_sq, ← heq_in] at hle
  have hpos_r : 0 < r / (2 * ‖u‖) * ‖u‖ ^ 2 := by positivity
  linarith

/-- On a strictly convex body `body μ o`, three distinct frontier points `x₀, x₁, x₂` cannot be
collinear (i.e., `x₁ - x₀` and `x₂ - x₁` are not scalar multiples). -/
private theorem triangle_edges_not_parallel {μ : P → ℝ} (hμ : StrongGauge μ) {o x₀ x₁ x₂ : P}
    (hx₀ : μ (x₀ - o) = 1) (hx₁ : μ (x₁ - o) = 1) (hx₂ : μ (x₂ - o) = 1)
    (h01 : x₀ ≠ x₁) (h12 : x₁ ≠ x₂) (h20 : x₂ ≠ x₀)
    {c : ℝ} (hpar : x₁ - x₀ = c • (x₂ - x₁)) : False := by
  have hc0 : c ≠ 0 := fun h => h01 (sub_eq_zero.mp (by rw [h, zero_smul] at hpar; exact hpar)).symm
  have hc_neg1 : c ≠ -1 := fun h => by
    rw [h, neg_one_smul, neg_sub] at hpar
    exact h20 (sub_right_inj.mp hpar).symm
  have hstrict_seg : ∀ {p q z : P} {t : ℝ}, 0 < t → t < 1 → p ≠ q →
      μ (p - o) = 1 → μ (q - o) = 1 → z = (1 - t) • p + t • q → μ (z - o) ≠ 1 := by
    intro p q z t ht0 ht1 hpq hp hq hz heq
    have hz_ne : z - o ≠ 0 := fun h0 => by rw [h0, hμ.zero] at heq; norm_num at heq
    let u : P := (InnerProductSpace.toDual ℝ P).symm (fderiv ℝ μ (z - o))
    have hu_z : inner ℝ u (z - o) = 1 := by
      have := hμ.hom.euler hμ.smooth hz_ne; rw [heq] at this; simpa [u] using this
    have hu_ne : u ≠ 0 := fun h0 => by rw [h0, inner_zero_left] at hu_z; norm_num at hu_z
    have hu_max : ∀ y ∈ closure (StrongGauge.body μ o), inner ℝ u (y - o) ≤ 1 := fun y hy => by
      have := (hμ.derivative_le hz_ne (y - o)).trans (hμ.closure_le hy)
      simpa [u] using this
    have hp_le : inner ℝ u (p - o) ≤ 1 := hu_max p (hμ.frontier_of_val hp).1
    have hq_le : inner ℝ u (q - o) ≤ 1 := hu_max q (hμ.frontier_of_val hq).1
    have hcomb : z - o = (1 - t) • (p - o) + t • (q - o) := by rw [hz]; module
    have hsum : (1 - t) * inner ℝ u (p - o) + t * inner ℝ u (q - o) = 1 := by
      rw [← real_inner_smul_right, ← real_inner_smul_right, ← inner_add_right, ← hcomb, hu_z]
    have hp_eq : inner ℝ u (p - o) = 1 := by nlinarith
    have hq_eq : inner ℝ u (q - o) = 1 := by nlinarith
    have hp_eq_q : p = q := frontier_eq_of_same_normal hμ hu_ne hp hq
      (fun y hy => (hu_max y hy).trans_eq hp_eq.symm)
      (fun y hy => (hu_max y hy).trans_eq hq_eq.symm)
    exact hpq hp_eq_q
  have hlin : (1 + c) • x₁ = x₀ + c • x₂ := by
    have h1 := congrArg (fun w : P => w + x₀ + c • x₁) hpar
    calc (1 + c) • x₁ = (x₁ - x₀) + x₀ + c • x₁ := by module
      _ = c • (x₂ - x₁) + x₀ + c • x₁ := h1
      _ = x₀ + c • x₂ := by module
  rcases lt_or_gt_of_ne hc0 with hc_neg | hc_pos
  · rcases lt_or_gt_of_ne hc_neg1 with hc_lt | hc_gt
    · let t := (1 + c) / c
      have ht0 : 0 < t := div_pos_of_neg_of_neg (by linarith) hc_neg
      have ht1 : t < 1 := by rw [div_lt_one_of_neg hc_neg]; linarith
      have hx2 : x₂ = (1 - t) • x₀ + t • x₁ := by
        have h1 : c • x₂ = (1 + c) • x₁ - x₀ := by
          have := congrArg (fun w : P => w - x₀) hlin; simpa [add_sub_cancel_left] using this.symm
        have h2 := congrArg (fun w : P => c⁻¹ • w) h1
        simp only [smul_smul, inv_mul_cancel₀ hc0, one_smul] at h2
        rw [h2, smul_sub, smul_smul]; dsimp only [t]
        have hc1 : 1 - (1 + c) / c = -c⁻¹ := by field_simp [hc0]; ring
        have hc2 : c⁻¹ * (1 + c) = (1 + c) / c := by field_simp [hc0]
        rw [hc1, hc2]; module
      exact hstrict_seg ht0 ht1 h01 hx₀ hx₁ hx2 hx₂
    · have hx0 : x₀ = (1 - (-c)) • x₁ + (-c) • x₂ := by
        have h1 := congrArg (fun w : P => w - c • x₂) hlin
        calc x₀ = x₀ + c • x₂ - c • x₂ := by abel
          _ = (1 + c) • x₁ - c • x₂ := h1.symm
          _ = (1 - (-c)) • x₁ + (-c) • x₂ := by module
      exact hstrict_seg (by linarith) (by linarith) h12 hx₁ hx₂ hx0 hx₀
  · let t := c / (1 + c)
    have h1c : 0 < 1 + c := by linarith
    have ht0 : 0 < t := div_pos hc_pos h1c
    have ht1 : t < 1 := by rw [div_lt_one h1c]; linarith
    have hx1 : x₁ = (1 - t) • x₀ + t • x₂ := by
      have h2 := congrArg (fun w : P => (1 + c)⁻¹ • w) hlin
      simp only [smul_smul, inv_mul_cancel₀ h1c.ne', one_smul] at h2
      rw [h2, smul_add, smul_smul]; dsimp only [t]
      have h1 : 1 - c / (1 + c) = (1 + c)⁻¹ := by field_simp [h1c.ne']; ring
      have h3 : (1 + c)⁻¹ * c = c / (1 + c) := by field_simp [h1c.ne']
      rw [h1, h3]
    exact hstrict_seg ht0 ht1 h20.symm hx₀ hx₂ hx1 hx₁

/-- For a dual pair `(F, H)` of smooth norms, `centered (body H 0) 0 = F` and `dual F = H`. -/
private theorem centered_dualBody_eq {F H : Gauge 2} (hF : SmoothNorm F) (hH : SmoothNorm H)
    (hdualF : dualBody F = closure (Polar.ball H)) (hFH : Chord.Dual F H) :
    centered (StrongGauge.body (H : P → ℝ) 0) 0 = (F : P → ℝ) ∧
    StrongGauge.dual (F : P → ℝ) = (H : P → ℝ) := by
  have hH_sg : StrongGauge (H : P → ℝ) := strongGauge_of_smoothNorm hH
  have hF_sg : StrongGauge (F : P → ℝ) := strongGauge_of_smoothNorm hF
  have hbody_H : StrongGauge.body (H : P → ℝ) 0 = Polar.ball H := by
    ext x; simp [StrongGauge.body, Polar.ball]
  have hcent : centered (StrongGauge.body (H : P → ℝ) 0) 0 = (F : P → ℝ) := by
    funext v
    have hdom := hH_sg.body_domain le_rfl 0
    apply le_antisymm
    · let A := ContinuousLinearEquiv.refl ℝ P
      obtain ⟨p, hp, hm⟩ := Polar.max_exists hdom (Polar.pull A v)
      rw [centered, Polar.height_eq hdom hp hm]
      simp only [A, sub_zero, Polar.pull_apply, ContinuousLinearEquiv.refl_apply]
      have hp_db : p ∈ dualBody F := by rwa [hdualF, ← hbody_H]
      rw [real_inner_comm]; exact hp_db v
    · by_cases hv0 : v = 0
      · rw [hv0, hF_sg.zero, (Polar.strong_centered hdom (hH_sg.body_positive 0) (hH_sg.body_mem 0)).zero]
      · have hFv_pos : 0 < F v := hF_sg.pos v hv0
        let w : P := (F v)⁻¹ • v
        have hFw : F w = 1 := by
          rw [hF_sg.hom _ (inv_pos.mpr hFv_pos).le, inv_mul_cancel₀ hFv_pos.ne']
        let p : P := momVector F w
        have hp_cl : p ∈ closure (StrongGauge.body (H : P → ℝ) 0) :=
          (hH_sg.frontier_of_val (by simpa using (hFH w hFw).1)).1
        have hge := Polar.height_ge (A := ContinuousLinearEquiv.refl ℝ P) (o := 0) (v := v) hdom hp_cl
        have heul : inner ℝ p w = 1 := by
          have := hF_sg.hom.euler hF_sg.smooth (unit_ne_zero hFw)
          rw [hFw] at this; simpa [p, momVector, momentum] using this
        have hinner : inner ℝ v p = F v := by
          have hv_eq : v = F v • w := by dsimp only [w]; rw [smul_smul, mul_inv_cancel₀ hFv_pos.ne', one_smul]
          conv_lhs => rw [hv_eq]
          rw [real_inner_smul_left, real_inner_comm, heul, mul_one]
        simpa [centered, Polar.pull_apply, sub_zero, real_inner_comm, hinner] using hge
  refine ⟨hcent, ?_⟩
  funext p
  have h1 := body_dual_centered_eq le_rfl (hH_sg.body_domain le_rfl 0) (hH_sg.body_positive 0) (hH_sg.body_mem 0)
  rw [hcent] at h1
  -- Both `dual F` and `H` are `StrongGauge` with the exact same open unit ball `body _ 0`!
  have hdF_sg : StrongGauge (StrongGauge.dual (F : P → ℝ)) := hF_sg.strong_dual le_rfl
  by_cases hp0 : p = 0
  · rw [hp0, hdF_sg.zero, hH_sg.zero]
  have hlt_iff : ∀ x : P, StrongGauge.dual (F : P → ℝ) x < 1 ↔ H x < 1 := fun x => by
    have hx := Set.ext_iff.mp h1 x
    simpa [StrongGauge.body] using hx
  -- By 1-homogeneity, `dual F p = H p`!
  apply le_antisymm
  · by_contra hgt; push Not at hgt
    have hHp_pos : 0 < H p := hH_sg.pos p hp0
    let c := (H p + StrongGauge.dual (F : P → ℝ) p) / 2
    have hc_def : c = (H p + StrongGauge.dual (F : P → ℝ) p) / 2 := rfl
    have hc_pos : 0 < c := by linarith
    have hH_lt : H (c⁻¹ • p) < 1 := by
      rw [hH_sg.hom _ (inv_pos.mpr hc_pos).le, inv_mul_lt_iff₀ hc_pos, mul_one]; linarith
    have hd_lt : StrongGauge.dual (F : P → ℝ) (c⁻¹ • p) < 1 := (hlt_iff _).mpr hH_lt
    rw [hdF_sg.hom _ (inv_pos.mpr hc_pos).le, inv_mul_lt_iff₀ hc_pos, mul_one] at hd_lt
    linarith
  · by_contra hgt; push Not at hgt
    have hd_pos : 0 < StrongGauge.dual (F : P → ℝ) p := hdF_sg.pos p hp0
    let c := (H p + StrongGauge.dual (F : P → ℝ) p) / 2
    have hc_def : c = (H p + StrongGauge.dual (F : P → ℝ) p) / 2 := rfl
    have hc_pos : 0 < c := by linarith
    have hd_lt : StrongGauge.dual (F : P → ℝ) (c⁻¹ • p) < 1 := by
      rw [hdF_sg.hom _ (inv_pos.mpr hc_pos).le, inv_mul_lt_iff₀ hc_pos, mul_one]; linarith
    have hH_lt : H (c⁻¹ • p) < 1 := (hlt_iff _).mp hd_lt
    rw [hH_sg.hom _ (inv_pos.mpr hc_pos).le, inv_mul_lt_iff₀ hc_pos, mul_one] at hH_lt
    linarith

/-- On a smooth strongly convex body `body H 0` in `P = ℝ²`, the outward unit normal `u` at
`p` (`H p = 1`) is uniquely determined and equals `‖v‖⁻¹ • v` where `v = momVector H p`. -/
private theorem unit_normal_eq_of_support {H : Gauge 2} (hH : SmoothNorm H) {p u : P}
    (hHp : H p = 1) (hu_norm : ‖u‖ = 1)
    (hu_max : ∀ q ∈ closure (StrongGauge.body (H : P → ℝ) 0), inner ℝ u q ≤ inner ℝ u p) :
    u = ‖momVector H p‖⁻¹ • momVector H p := by
  have hH_sg : StrongGauge (H : P → ℝ) := strongGauge_of_smoothNorm hH
  have hp_ne : p ≠ 0 := fun h0 => by rw [h0, hH_sg.zero] at hHp; norm_num at hHp
  let v : P := momVector H p
  have hv_p : inner ℝ v p = 1 := by
    have := hH_sg.hom.euler hH_sg.smooth hp_ne
    rw [hHp] at this; simpa [v, momVector, momentum] using this
  have hv_ne : v ≠ 0 := fun h0 => by rw [h0, inner_zero_left] at hv_p; norm_num at hv_p
  -- Show `inner ℝ u w = 0` for every `w ∈ ker (fderiv H p)`, hence `u = c • v`!
  have hu_orth : ∀ w : P, inner ℝ v w = 0 → inner ℝ u w = 0 := by
    intro w hw
    have hfd_w : fderiv ℝ (H : P → ℝ) p w = 0 := by simpa [v, momVector, momentum] using hw
    -- Consider `γ(t) := (H (p + t • w))⁻¹ • (p + t • w) ∈ frontier (body H 0)` near `t = 0`!
    -- `t ↦ inner u (γ t)` has local max at `0`, so its derivative at `0` (`inner u w`) is `0`!
    let γ : ℝ → P := fun t => (H (p + t • w))⁻¹ • (p + t • w)
    have hγ_der : HasDerivAt γ w 0 := by
      have hline : HasDerivAt (fun t : ℝ => p + t • w) w 0 := by
        simpa using (hasDerivAt_const (0 : ℝ) p).fun_add ((hasDerivAt_id' (0 : ℝ)).smul_const w)
      have hH_der : HasDerivAt (fun t : ℝ => H (p + t • w)) 0 0 := by
        have hfd : HasFDerivAt (H : P → ℝ) (fderiv ℝ (H : P → ℝ) p) (p + (0 : ℝ) • w) := by
          simpa using ((hH_sg.smooth p hp_ne).differentiableAt (by simp)).hasFDerivAt
        have h1 : HasDerivAt (fun t : ℝ => H (p + t • w)) ((fderiv ℝ (H : P → ℝ) p) w) 0 :=
          hfd.comp_hasDerivAt 0 hline
        rwa [hfd_w] at h1
      have hinv_der : HasDerivAt (fun t : ℝ => (H (p + t • w))⁻¹) 0 0 :=
        (hH_der.inv (by simp [hHp])).congr_deriv (by simp)
      exact (hinv_der.smul hline).congr_deriv (by simp [hHp])
    have hinner_der : HasDerivAt (fun t : ℝ => inner ℝ u (γ t)) (inner ℝ u w) 0 :=
      (hasDerivAt_const (0 : ℝ) u).inner ℝ hγ_der |>.congr_deriv (by simp)
    have hmax : IsLocalMax (fun t : ℝ => inner ℝ u (γ t)) 0 := by
      have hpos : ∀ᶠ t : ℝ in 𝓝 0, 0 < H (p + t • w) := by
        have hc : ContinuousAt (fun t : ℝ => H (p + t • w)) 0 :=
          hH_sg.continuous.continuousAt.comp ((continuous_const.add (continuous_id.smul continuous_const)).continuousAt (x := (0 : ℝ)))
        exact hc.eventually (lt_mem_nhds (by simp [hHp]))
      filter_upwards [hpos] with t ht
      have hmem : γ t ∈ closure (StrongGauge.body (H : P → ℝ) 0) :=
        (hH_sg.frontier_of_val (by
          dsimp only [γ]; rw [sub_zero, hH_sg.hom _ (inv_pos.mpr ht).le, inv_mul_cancel₀ ht.ne'])).1
      simpa [γ, hHp] using hu_max (γ t) hmem
    exact hmax.hasDerivAt_eq_zero hinner_der
  -- Since `inner u (rot90 v) = 0` (as `inner v (rot90 v) = 0`), `u` is a scalar multiple of `v`!
  have hu_rot : inner ℝ u (rot90 v) = 0 := hu_orth (rot90 v) (by rw [real_inner_comm]; exact inner_rot90_self v)
  have hu_pos : 0 < inner ℝ u p := by
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp (hH_sg.body_open 0) 0 (hH_sg.body_mem 0)
    have hu_ne : u ≠ 0 := fun h0 => by rw [h0, norm_zero] at hu_norm; norm_num at hu_norm
    let y := (r / 2) • u
    have hy : y ∈ StrongGauge.body (H : P → ℝ) 0 := by
      apply hball
      rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity), hu_norm, mul_one]
      linarith
    have hle := hu_max y (subset_closure hy)
    rw [show y = (r / 2) • u from rfl, real_inner_smul_right, real_inner_self_eq_norm_sq, hu_norm] at hle
    linarith
  have hc_ex : ∃ c : ℝ, u = c • v := by
    have hv_sq : ‖v‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hv_ne)
    refine ⟨inner ℝ u v / ‖v‖ ^ 2, ?_⟩
    have hrot : -u 0 * v 1 + u 1 * v 0 = 0 := by
      rw [PiLp.inner_apply, Fin.sum_univ_two] at hu_rot; simp [rot90] at hu_rot; linarith
    have hnorm : ‖v‖ ^ 2 = (v 0) ^ 2 + (v 1) ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_two]; simp [sq]
    have hdot : inner ℝ u v = u 0 * v 0 + u 1 * v 1 := by
      rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [mul_comm]
    have hsq : (v 0) ^ 2 + (v 1) ^ 2 ≠ 0 := by rwa [← hnorm]
    ext i; fin_cases i
    · change u 0 = inner ℝ u v / ‖v‖ ^ 2 * v 0
      rw [hdot, hnorm, div_mul_eq_mul_div, eq_div_iff hsq]; linear_combination -v 1 * hrot
    · change u 1 = inner ℝ u v / ‖v‖ ^ 2 * v 1
      rw [hdot, hnorm, div_mul_eq_mul_div, eq_div_iff hsq]; linear_combination v 0 * hrot
  obtain ⟨c, hc⟩ := hc_ex
  have hc_pos : 0 < c := by
    rw [hc, real_inner_smul_left, hv_p, mul_one] at hu_pos; exact hu_pos
  have hc_val : c = ‖v‖⁻¹ := by
    have h1 : |c| * ‖v‖ = 1 := by simpa [hc, norm_smul, Real.norm_eq_abs] using hu_norm
    rw [abs_of_pos hc_pos] at h1
    exact eq_inv_of_mul_eq_one_left h1
  rw [hc, hc_val]

end GeometryHelpers

section AnalyticStep

/-- One real-analytic bounce step of `(F', Ω')` matching a smooth bounce step of `(F, Ω)` to all
orders at `0 : P`, via two applications of `analytic_implicit_scalar`. -/
private theorem analytic_billiard_step
    {F F' H H' : Gauge 2} {μ μ' : P → ℝ} {o : P}
    (hF : SmoothNorm F) (_hF' : SmoothNorm F') (hH : SmoothNorm H) (_hH' : SmoothNorm H')
    (hFH : Chord.Dual F H) (hH'F' : Chord.Dual H' F')
    (hμ : StrongGauge μ) (hμ' : StrongGauge μ')
    {X_r P_r V_r X_a P_a V_a X_a' P_a' V_a' : P → P}
    (hXr_om : ContDiffAt ℝ ω X_r 0) (hPr_om : ContDiffAt ℝ ω P_r 0) (hVr_om : ContDiffAt ℝ ω V_r 0)
    (hXa_sm : ContDiffAt ℝ ∞ X_a 0) (hPa_sm : ContDiffAt ℝ ∞ P_a 0) (hVa_sm : ContDiffAt ℝ ∞ V_a 0)
    (hXa'_sm : ContDiffAt ℝ ∞ X_a' 0) (hPa'_sm : ContDiffAt ℝ ∞ P_a' 0) (_hVa'_sm : ContDiffAt ℝ ∞ V_a' 0)
    (hX_jet : ∀ k, iteratedFDeriv ℝ k X_r 0 = iteratedFDeriv ℝ k X_a 0)
    (hP_jet : ∀ k, iteratedFDeriv ℝ k P_r 0 = iteratedFDeriv ℝ k P_a 0)
    (hV_jet : ∀ k, iteratedFDeriv ℝ k V_r 0 = iteratedFDeriv ℝ k V_a 0)
    (hμ'_om : ContDiffAt ℝ ω μ' (X_a' 0 - o))
    (hμ_jet : ∀ k, iteratedFDeriv ℝ k μ' (X_a' 0 - o) = iteratedFDeriv ℝ k μ (X_a' 0 - o))
    (hH'_om : ContDiffAt ℝ ω (H' : P → ℝ) (P_a' 0))
    (hH_jet : ∀ k, iteratedFDeriv ℝ k (H' : P → ℝ) (P_a' 0) = iteratedFDeriv ℝ k (H : P → ℝ) (P_a' 0))
    (hXr_on : ∀ᶠ y in 𝓝 (0 : P), μ' (X_r y - o) = 1)
    (hPr_on : ∀ᶠ y in 𝓝 (0 : P), H' (P_r y) = 1)
    (hVr_mom : ∀ᶠ y in 𝓝 (0 : P), V_r y = momVector H' (P_r y))
    (hstep_a : ∀ᶠ y in 𝓝 (0 : P),
      Step F (StrongGauge.body μ o) (X_a y, V_a y) (X_a' y, V_a' y) ∧
      P_a y = momVector F (V_a y) ∧ P_a' y = momVector F (V_a' y)) :
    ∃ (X_r' P_r' V_r' : P → P),
      ContDiffAt ℝ ω X_r' 0 ∧ ContDiffAt ℝ ω P_r' 0 ∧ ContDiffAt ℝ ω V_r' 0 ∧
      (∀ k, iteratedFDeriv ℝ k X_r' 0 = iteratedFDeriv ℝ k X_a' 0) ∧
      (∀ k, iteratedFDeriv ℝ k P_r' 0 = iteratedFDeriv ℝ k P_a' 0) ∧
      (∀ k, iteratedFDeriv ℝ k V_r' 0 = iteratedFDeriv ℝ k V_a' 0) ∧
      (∀ᶠ y in 𝓝 (0 : P), μ' (X_r' y - o) = 1) ∧
      (∀ᶠ y in 𝓝 (0 : P), H' (P_r' y) = 1) ∧
      (∀ᶠ y in 𝓝 (0 : P), V_r' y = momVector H' (P_r' y)) ∧
      (∀ᶠ y in 𝓝 (0 : P), Step F' (StrongGauge.body μ' o) (X_r y, V_r y) (X_r' y, V_r' y)) := by
  let Ω := StrongGauge.body μ o
  let Ω' := StrongGauge.body μ' o
  have hΩ_dom : Domain Ω := hμ.body_domain le_rfl o
  have hΩ'_dom : Domain Ω' := hμ'.body_domain le_rfl o
  have hH_sg : StrongGauge (H : P → ℝ) := strongGauge_of_smoothNorm hH
  have h0_eq : ∀ {f g : P → P}, (∀ k, iteratedFDeriv ℝ k f 0 = iteratedFDeriv ℝ k g 0) → f 0 = g 0 :=
    fun hj => by simpa [iteratedFDeriv_zero_apply] using congrArg (fun M => M Fin.elim0) (hj 0)
  have hX0 : X_r 0 = X_a 0 := h0_eq hX_jet
  have hP0 : P_r 0 = P_a 0 := h0_eq hP_jet
  have hV0 : V_r 0 = V_a 0 := h0_eq hV_jet
  let t_a : P → ℝ := fun y => inner ℝ (X_a' y - X_a y) (P_a y)
  have hta_sm : ContDiffAt ℝ ∞ t_a 0 := (hXa'_sm.sub hXa_sm).inner ℝ hPa_sm
  have hflight_a : ∀ᶠ y in 𝓝 (0 : P), 0 < t_a y ∧ X_a' y = X_a y + t_a y • V_a y ∧
      μ (X_a y - o) = 1 ∧ μ (X_a' y - o) = 1 := by
    filter_upwards [hstep_a] with y ⟨hst, hPa_eq, _⟩
    have hFVy : F (V_a y) = 1 := hst.1.2.1
    have h1 : inner ℝ (V_a y) (P_a y) = 1 := by
      rw [hPa_eq, real_inner_comm]
      have heul := (strongGauge_of_smoothNorm hF).hom.euler (strongGauge_of_smoothNorm hF).smooth
        (unit_ne_zero hFVy)
      simpa [momVector, momentum, hFVy] using heul
    obtain ⟨hx'_fr, t, ht_pos, hxt, _⟩ := hst.2.1
    dsimp only at hxt hx'_fr
    have hta_eq : t_a y = t := by
      dsimp only [t_a]; rw [hxt, add_sub_cancel_left, real_inner_smul_left, h1, mul_one]
    exact ⟨hta_eq.symm ▸ ht_pos, by rw [hta_eq]; exact hxt,
      (frontier_body_iff hμ o _).mp hst.1.1,
      (frontier_body_iff hμ o _).mp hx'_fr⟩
  let t₀ : ℝ := t_a 0
  have ht₀_pos : 0 < t₀ := hflight_a.self_of_nhds.1
  have hXa'_0 : X_a 0 + t₀ • V_a 0 = X_a' 0 := hflight_a.self_of_nhds.2.1.symm
  have hμ_Xa'0 : μ (X_a' 0 - o) = 1 := hflight_a.self_of_nhds.2.2.2
  have hXa'0_ne : X_a' 0 - o ≠ 0 := fun h0 => by rw [h0, hμ.zero] at hμ_Xa'0; norm_num at hμ_Xa'0
  have hinc_pos : 0 < fderiv ℝ μ (X_a' 0 - o) (V_a 0) := by
    have hV0_ne : V_a 0 ≠ 0 := unit_ne_zero hstep_a.self_of_nhds.1.1.2.1
    have hneg := strongGauge_fderiv_neg_of_chord hμ hμ_Xa'0 (neg_ne_zero.mpr hV0_ne) ht₀_pos fun s hs => by
      have hcomb : X_a' 0 + s • (-V_a 0) - o = (1 - s / t₀) • (X_a' 0 - o) + (s / t₀) • (X_a 0 - o) := by
        rw [← hXa'_0]; have h1 : s / t₀ * t₀ = s := div_mul_cancel₀ s ht₀_pos.ne'
        calc X_a 0 + t₀ • V_a 0 + s • (-V_a 0) - o
            = (X_a 0 - o) + (t₀ - s) • V_a 0 := by module
          _ = (1 - s / t₀) • (X_a 0 + t₀ • V_a 0 - o) + (s / t₀) • (X_a 0 - o) := by
              rw [smul_sub, smul_add, smul_smul, sub_mul, one_mul, h1]; module
      rw [hcomb]
      refine strongGauge_segment_lt_one hμ hμ_Xa'0 hflight_a.self_of_nhds.2.2.1 ?_
        ⟨div_pos hs.1 ht₀_pos, (div_lt_one ht₀_pos).mpr hs.2⟩
      intro heq
      have h0 : t₀ • V_a 0 = 0 := by
        have := sub_left_inj.mp heq; rw [← hXa'_0] at this; simpa using this
      exact hV0_ne ((smul_eq_zero.mp h0).resolve_left ht₀_pos.ne')
    rw [map_neg] at hneg; linarith
  let Φ : P × ℝ → ℝ := fun p => μ' (X_r p.1 + p.2 • V_r p.1 - o) - 1
  let Φ_a : P × ℝ → ℝ := fun p => μ (X_a p.1 + p.2 • V_a p.1 - o) - 1
  have harg_r_om : ContDiffAt ℝ ω (fun p : P × ℝ => X_r p.1 + p.2 • V_r p.1 - o) ((0 : P), t₀) :=
    ((hXr_om.comp ((0 : P), t₀) contDiffAt_fst).add
      (contDiffAt_snd.smul (hVr_om.comp ((0 : P), t₀) contDiffAt_fst))).sub contDiffAt_const
  have harg_a_sm : ContDiffAt ℝ ∞ (fun p : P × ℝ => X_a p.1 + p.2 • V_a p.1 - o) ((0 : P), t₀) :=
    ((hXa_sm.comp ((0 : P), t₀) contDiffAt_fst).add
      (contDiffAt_snd.smul (hVa_sm.comp ((0 : P), t₀) contDiffAt_fst))).sub contDiffAt_const
  have harg0_eq : X_r 0 + t₀ • V_r 0 - o = X_a' 0 - o := by rw [hX0, hV0, hXa'_0]
  have hμ'_at_a : ContDiffAt ℝ ∞ μ' (X_a 0 + t₀ • V_a 0 - o) := by
    rw [hXa'_0]; exact hμ'_om.of_le (by simp)
  have hμ_at_a : ContDiffAt ℝ ∞ μ (X_a 0 + t₀ • V_a 0 - o) := by
    rw [hXa'_0]; exact hμ.smooth _ hXa'0_ne
  have hΦ_om : ContDiffAt ℝ ω Φ ((0 : P), t₀) :=
    ((harg0_eq.symm ▸ hμ'_om).comp ((0 : P), t₀) harg_r_om).sub contDiffAt_const
  have hΦa_sm : ContDiffAt ℝ ∞ Φ_a ((0 : P), t₀) :=
    (hμ_at_a.comp ((0 : P), t₀) harg_a_sm).sub contDiffAt_const
  have hμ'_Xa'0 : μ' (X_a' 0 - o) = 1 := by
    have h0 := congrArg (fun M => M Fin.elim0) (hμ_jet 0)
    simpa [iteratedFDeriv_zero_apply, hμ_Xa'0] using h0
  have hΦ0 : Φ (0, t₀) = 0 := by dsimp only [Φ]; rw [harg0_eq, hμ'_Xa'0, sub_self]
  have hfd_μ_eq : fderiv ℝ μ' (X_a' 0 - o) = fderiv ℝ μ (X_a' 0 - o) := by
    refine ContinuousLinearMap.ext fun v => ?_
    have h1 := congrArg (fun M => M (fun _ => v)) (hμ_jet 1)
    simpa [iteratedFDeriv_one_apply] using h1
  have hdt_Φ : deriv (fun t : ℝ => Φ (0, t)) t₀ ≠ 0 := by
    have hl : HasDerivAt (fun t : ℝ => X_r 0 + t • V_r 0 - o) (V_r 0) t₀ := by
      simpa using ((hasDerivAt_const t₀ (X_r 0)).fun_add ((hasDerivAt_id' t₀).smul_const (V_r 0))).sub_const o
    have hfd_at : HasFDerivAt μ' (fderiv ℝ μ' (X_a' 0 - o)) (X_r 0 + t₀ • V_r 0 - o) := by
      rw [harg0_eq]; exact (hμ'_om.differentiableAt (by simp)).hasFDerivAt
    have hd : HasDerivAt (fun t : ℝ => Φ (0, t)) (fderiv ℝ μ' (X_a' 0 - o) (V_r 0)) t₀ :=
      (hfd_at.comp_hasDerivAt t₀ hl).sub_const 1
    rw [hd.deriv, hfd_μ_eq, hV0]
    exact hinc_pos.ne'
  have hΦ_jet : ∀ k : ℕ, iteratedFDeriv ℝ k Φ (0, t₀) = iteratedFDeriv ℝ k Φ_a (0, t₀) := by
    have harg_van : ∀ n, V3.VanishThrough (fun p : P × ℝ => (X_r p.1 + p.2 • V_r p.1 - o) -
        (X_a p.1 + p.2 • V_a p.1 - o)) ((0 : P), t₀) n := by
      intro n
      have hX_van : V3.VanishThrough (fun y : P => X_r y - X_a y) 0 n := fun j _ => by
        have hsub := iteratedFDeriv_sub_at j (hXr_om.of_le (by simp : (j : ℕ∞ω) ≤ ω))
          (hXa_sm.of_le (by simp : (j : ℕ∞ω) ≤ ∞))
        change iteratedFDeriv ℝ j (X_r - X_a) 0 = 0; rw [hsub, hX_jet j, sub_self]
      have hV_van : V3.VanishThrough (fun y : P => V_r y - V_a y) 0 n := fun j _ => by
        have hsub := iteratedFDeriv_sub_at j (hVr_om.of_le (by simp : (j : ℕ∞ω) ≤ ω))
          (hVa_sm.of_le (by simp : (j : ℕ∞ω) ≤ ∞))
        change iteratedFDeriv ℝ j (V_r - V_a) 0 = 0; rw [hsub, hV_jet j, sub_self]
      have hX_p : V3.VanishThrough (fun p : P × ℝ => X_r p.1 - X_a p.1) ((0 : P), t₀) n :=
        hX_van.comp (f := fun y : P => X_r y - X_a y) (τ := Prod.fst)
          ((hXr_om.of_le (by simp)).sub hXa_sm) (contDiffAt_fst (p := ((0 : P), t₀)))
      have hV_p : V3.VanishThrough (fun p : P × ℝ => V_r p.1 - V_a p.1) ((0 : P), t₀) n :=
        hV_van.comp (f := fun y : P => V_r y - V_a y) (τ := Prod.fst)
          ((hVr_om.of_le (by simp)).sub hVa_sm) (contDiffAt_fst (p := ((0 : P), t₀)))
      have hX_cd : ContDiffAt ℝ ∞ (fun p : P × ℝ => X_r p.1 - X_a p.1) ((0 : P), t₀) :=
        ((hXr_om.of_le (by simp)).comp ((0 : P), t₀) contDiffAt_fst).sub
          (hXa_sm.comp ((0 : P), t₀) contDiffAt_fst)
      have hV_cd : ContDiffAt ℝ ∞ (fun p : P × ℝ => V_r p.1 - V_a p.1) ((0 : P), t₀) :=
        ((hVr_om.of_le (by simp)).comp ((0 : P), t₀) contDiffAt_fst).sub
          (hVa_sm.comp ((0 : P), t₀) contDiffAt_fst)
      have hsmul_p : V3.VanishThrough (fun p : P × ℝ => p.2 • (V_r p.1 - V_a p.1)) ((0 : P), t₀) n :=
        hV_p.bilinear_right (B := ContinuousLinearMap.lsmul ℝ ℝ (E := P)) contDiffAt_snd hV_cd
      have hsum := hX_p.add hX_cd (contDiffAt_snd.smul hV_cd) hsmul_p
      exact hsum.congr (Eventually.of_forall fun p => by simp [smul_sub]; abel)
    intro k
    have hpost1 : V3.VanishThrough (fun p => μ' (X_r p.1 + p.2 • V_r p.1 - o) -
        μ' (X_a p.1 + p.2 • V_a p.1 - o)) ((0 : P), t₀) k :=
      (harg_van k).postcomp (harg_r_om.of_le (by simp)) harg_a_sm hμ'_at_a
    have hμ_diff : V3.VanishThrough (fun x : P => μ' x - μ x) (X_a 0 + t₀ • V_a 0 - o) k := by
      rw [hXa'_0]; intro j _
      have hsub := iteratedFDeriv_sub_at j (hμ'_om.of_le (by simp : (j : ℕ∞ω) ≤ ω))
        ((hμ.smooth _ hXa'0_ne).of_le (by simp : (j : ℕ∞ω) ≤ ∞))
      change iteratedFDeriv ℝ j (μ' - μ) (X_a' 0 - o) = 0; rw [hsub, hμ_jet j, sub_self]
    have hpost2 : V3.VanishThrough (fun p => μ' (X_a p.1 + p.2 • V_a p.1 - o) -
        μ (X_a p.1 + p.2 • V_a p.1 - o)) ((0 : P), t₀) k :=
      hμ_diff.comp (f := fun x : P => μ' x - μ x) (τ := fun p : P × ℝ => X_a p.1 + p.2 • V_a p.1 - o)
        (hμ'_at_a.sub hμ_at_a) harg_a_sm
    have htot := hpost1.add
      (((harg0_eq.symm ▸ hμ'_om.of_le (by simp)).comp ((0 : P), t₀) (harg_r_om.of_le (by simp))).sub
        (hμ'_at_a.comp ((0 : P), t₀) harg_a_sm))
      ((hμ'_at_a.comp ((0 : P), t₀) harg_a_sm).sub
        (hμ_at_a.comp ((0 : P), t₀) harg_a_sm)) hpost2
    have h0f : iteratedFDeriv ℝ k (Φ - Φ_a) (0, t₀) = 0 :=
      (htot.congr (Eventually.of_forall fun p => by
        dsimp only [Φ, Φ_a, Pi.sub_apply, Function.comp_apply]; ring)) k le_rfl
    have hsub := iteratedFDeriv_sub_at k (hΦ_om.of_le (by simp : (k : ℕ∞ω) ≤ ω))
      (hΦa_sm.of_le (by simp : (k : ℕ∞ω) ≤ ∞))
    exact sub_eq_zero.mp (hsub.symm.trans h0f)
  have hΦa_eq : ∀ᶠ y in 𝓝 (0 : P), Φ_a (y, t_a y) = 0 :=
    hflight_a.mono fun y ⟨_, hxt, _, hμ1⟩ => by dsimp only [Φ_a]; rw [← hxt, hμ1, sub_self]
  obtain ⟨t_r, htr0, htr_om, htr_eq, htr_jet⟩ :=
    analytic_implicit_scalar hΦ_om hΦa_sm hta_sm rfl hΦ0 hdt_Φ hΦ_jet hΦa_eq
  let X_r' : P → P := fun y => X_r y + t_r y • V_r y
  have hXr'_om : ContDiffAt ℝ ω X_r' 0 := hXr_om.add (htr_om.smul hVr_om)
  have hXr'_on : ∀ᶠ y in 𝓝 (0 : P), μ' (X_r' y - o) = 1 :=
    htr_eq.mono fun y hy => sub_eq_zero.mp hy
  have hXr'_jet : ∀ k : ℕ, iteratedFDeriv ℝ k X_r' 0 = iteratedFDeriv ℝ k X_a' 0 := by
    intro k
    have hX_van : V3.VanishThrough (fun y => X_r y - X_a y) 0 k := fun j _ => by
      have hsub := iteratedFDeriv_sub_at j (hXr_om.of_le (by simp : (j : ℕ∞ω) ≤ ω))
        (hXa_sm.of_le (by simp : (j : ℕ∞ω) ≤ ∞))
      change iteratedFDeriv ℝ j (X_r - X_a) 0 = 0; rw [hsub, hX_jet j, sub_self]
    have ht_van : V3.VanishThrough (fun y => t_r y - t_a y) 0 k := fun j _ => by
      have hsub := iteratedFDeriv_sub_at j (htr_om.of_le (by simp : (j : ℕ∞ω) ≤ ω))
        (hta_sm.of_le (by simp : (j : ℕ∞ω) ≤ ∞))
      change iteratedFDeriv ℝ j (t_r - t_a) 0 = 0; rw [hsub, htr_jet j, sub_self]
    have hV_van : V3.VanishThrough (fun y => V_r y - V_a y) 0 k := fun j _ => by
      have hsub := iteratedFDeriv_sub_at j (hVr_om.of_le (by simp : (j : ℕ∞ω) ≤ ω))
        (hVa_sm.of_le (by simp : (j : ℕ∞ω) ≤ ∞))
      change iteratedFDeriv ℝ j (V_r - V_a) 0 = 0; rw [hsub, hV_jet j, sub_self]
    have hs1 := ht_van.bilinear_left (B := ContinuousLinearMap.lsmul ℝ ℝ (E := P))
      ((htr_om.of_le (by simp)).sub hta_sm) (hVr_om.of_le (by simp))
    have hs2 := hV_van.bilinear_right (B := ContinuousLinearMap.lsmul ℝ ℝ (E := P))
      hta_sm ((hVr_om.of_le (by simp)).sub hVa_sm)
    have hsm := hs1.add (((htr_om.of_le (by simp)).sub hta_sm).smul (hVr_om.of_le (by simp)))
      (hta_sm.smul ((hVr_om.of_le (by simp)).sub hVa_sm)) hs2
    have htot := hX_van.add ((hXr_om.of_le (by simp)).sub hXa_sm)
      ((((htr_om.of_le (by simp)).sub hta_sm).smul (hVr_om.of_le (by simp))).add
        (hta_sm.smul ((hVr_om.of_le (by simp)).sub hVa_sm))) hsm
    have h0f : iteratedFDeriv ℝ k (X_r' - X_a') 0 = 0 :=
      (htot.congr (hflight_a.mono fun y hy => by
        change X_r y - X_a y + ((t_r y - t_a y) • V_r y + t_a y • (V_r y - V_a y)) =
          (X_r y + t_r y • V_r y) - X_a' y
        rw [hy.2.1]; simp [sub_smul, smul_sub]; abel)) k le_rfl
    have hsub := iteratedFDeriv_sub_at k (hXr'_om.of_le (by simp : (k : ℕ∞ω) ≤ ω))
      (hXa'_sm.of_le (by simp : (k : ℕ∞ω) ≤ ∞))
    exact sub_eq_zero.mp (hsub.symm.trans h0f)
  have hXr'0 : X_r' 0 = X_a' 0 := h0_eq hXr'_jet
  let N_r : P → P := fun y => (InnerProductSpace.toDual ℝ P).symm (fderiv ℝ μ' (X_r' y - o))
  let N_a : P → P := fun y => (InnerProductSpace.toDual ℝ P).symm (fderiv ℝ μ (X_a' y - o))
  have hNr_om : ContDiffAt ℝ ω N_r 0 :=
    (InnerProductSpace.toDual ℝ P).symm.contDiff.contDiffAt.comp 0
      ((hXr'0.symm ▸ hμ'_om).fderiv_right (by simp) |>.comp 0 (hXr'_om.sub contDiffAt_const))
  have hNa_sm : ContDiffAt ℝ ∞ N_a 0 :=
    (InnerProductSpace.toDual ℝ P).symm.contDiff.contDiffAt.comp 0
      (((hμ.smooth _ hXa'0_ne).fderiv_right (m := ∞) (by simp)).comp 0 (hXa'_sm.sub contDiffAt_const))
  have hN_jet : ∀ k : ℕ, iteratedFDeriv ℝ k N_r 0 = iteratedFDeriv ℝ k N_a 0 :=
    jet_grad_match (by rw [hXr'0]) (hXr'0.symm ▸ hμ'_om.of_le (by simp))
      (hXr'0.symm ▸ hμ.smooth _ hXa'0_ne)
      ((hXr'_om.of_le (by simp)).sub contDiffAt_const) (hXa'_sm.sub contDiffAt_const)
      (fun k => by rw [hXr'0]; exact hμ_jet k)
      (fun k => by
        have h1 := iteratedFDeriv_sub_at k (hXr'_om.of_le (by simp : (k : ℕ∞ω) ≤ ω))
          (contDiffAt_const (c := o))
        have h2 := iteratedFDeriv_sub_at k (hXa'_sm.of_le (by simp : (k : ℕ∞ω) ≤ ∞))
          (contDiffAt_const (c := o))
        change iteratedFDeriv ℝ k (X_r' - fun _ => o) 0 = iteratedFDeriv ℝ k (X_a' - fun _ => o) 0
        rw [h1, h2, hXr'_jet k])
  have hNa0_ne : N_a 0 ≠ 0 := by
    intro h0
    have heul := hμ.hom.euler hμ.smooth hXa'0_ne
    have h1 : inner ℝ (N_a 0) (X_a' 0 - o) = fderiv ℝ μ (X_a' 0 - o) (X_a' 0 - o) := by simp [N_a]
    rw [h0, inner_zero_left] at h1
    rw [← h1, hμ_Xa'0] at heul; norm_num at heul
  let c_a : P → ℝ := fun y => inner ℝ (P_a' y - P_a y) (N_a y) / ‖N_a y‖ ^ 2
  have hca_sm : ContDiffAt ℝ ∞ c_a 0 :=
    ((hPa'_sm.sub hPa_sm).inner ℝ hNa_sm).div ((contDiff_id.norm_sq ℝ).contDiffAt.comp 0 hNa_sm)
      (pow_ne_zero 2 (norm_ne_zero_iff.mpr hNa0_ne))
  have hrefl_a : ∀ᶠ y in 𝓝 (0 : P), P_a' y = P_a y + c_a y • N_a y ∧ H (P_a' y) = 1 ∧
      N_a y ≠ 0 ∧ inner ℝ (V_a' y) (N_a y) < 0 := by
    have hNa_ev : ∀ᶠ y in 𝓝 (0 : P), N_a y ≠ 0 := hNa_sm.continuousAt.eventually (eventually_ne_nhds hNa0_ne)
    filter_upwards [hstep_a, hflight_a, hNa_ev] with y ⟨hst, hPa_eq, hPa'_eq⟩ ⟨_, _, _, hμ1⟩ hNy_ne
    have hdef_y : Defining Ω (X_a' y) (fun z => μ (z - o) - 1) := (hμ.defining hμ1).1
    have hfd_def : fderiv ℝ (fun z => μ (z - o) - 1) (X_a' y) = fderiv ℝ μ (X_a' y - o) := by
      have hnz : X_a' y - o ≠ 0 := fun h0 => by rw [h0, hμ.zero] at hμ1; norm_num at hμ1
      have hc := (((hμ.smooth _ hnz).differentiableAt (by simp)).hasFDerivAt.comp (X_a' y)
        ((hasFDerivAt_id _).fun_sub (hasFDerivAt_const o _))).fun_sub (hasFDerivAt_const (1 : ℝ) _)
      simpa using hc.fderiv
    obtain ⟨g_ref, hg_def, _, hg_out, hg_law⟩ := hst.2.2.2
    have hker_eq : ∀ T : P, inner ℝ (N_a y) T = 0 → fderiv ℝ g_ref (X_a' y) T = 0 := by
      intro T hT
      have h1 : fderiv ℝ (fun z => μ (z - o) - 1) (X_a' y) T = 0 := by
        rw [hfd_def]; simpa [N_a] using hT
      exact defining_ker_eq hdef_y hg_def h1
    have horth : ∀ T : P, inner ℝ (N_a y) T = 0 → inner ℝ (P_a' y - P_a y) T = 0 := by
      intro T hT
      have hlaw := hg_law T (hker_eq T hT)
      have h1 : momentum F (V_a y) T = inner ℝ (P_a y) T := by rw [hPa_eq]; simp [momVector]
      have h2 : momentum F (V_a' y) T = inner ℝ (P_a' y) T := by rw [hPa'_eq]; simp [momVector]
      rw [inner_sub_left, ← h1, ← h2, hlaw, sub_self]
    have hpar : P_a' y = P_a y + c_a y • N_a y := by
      let Uv := P_a' y - P_a y
      let Tv := Uv - c_a y • N_a y
      have hT_orth : inner ℝ (N_a y) Tv = 0 := by
        dsimp only [Tv, c_a, Uv]
        rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
          div_mul_cancel₀ _ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hNy_ne)), real_inner_comm, sub_self]
      have hUT : inner ℝ Uv Tv = 0 := horth Tv hT_orth
      have hTT : inner ℝ Tv Tv = 0 := by
        dsimp only [Tv]; rw [inner_sub_left, real_inner_smul_left, hUT, hT_orth, mul_zero, sub_zero]
      have hTv0 : Tv = 0 := inner_self_eq_zero.mp hTT
      exact eq_add_of_sub_eq' (sub_eq_zero.mp hTv0)
    have hHp' : H (P_a' y) = 1 := by rw [hPa'_eq]; exact (hFH _ hst.2.2.1).1
    have hout_neg : inner ℝ (V_a' y) (N_a y) < 0 := by
      have hfd_ne : fderiv ℝ μ (X_a' y - o) (V_a' y) ≠ 0 := by
        intro h0
        have h1 := hker_eq (V_a' y) (by simpa [N_a] using h0)
        linarith
      have hfd_le : fderiv ℝ μ (X_a' y - o) (V_a' y) ≤ 0 := by
        have hnz : X_a' y - o ≠ 0 := fun h0 => by rw [h0, hμ.zero] at hμ1; norm_num at hμ1
        have hd_g : HasDerivAt (fun s : ℝ => g_ref (X_a' y + s • V_a' y)) (fderiv ℝ g_ref (X_a' y) (V_a' y)) 0 := by
          have hl : HasDerivAt (fun s : ℝ => X_a' y + s • V_a' y) (V_a' y) 0 := by
            simpa using (hasDerivAt_const (0 : ℝ) (X_a' y)).fun_add ((hasDerivAt_id' (0 : ℝ)).smul_const (V_a' y))
          have hfd_g : HasFDerivAt g_ref (fderiv ℝ g_ref (X_a' y)) (X_a' y + (0 : ℝ) • V_a' y) := by
            simpa using (hg_def.2.2.self_of_nhds.1.differentiableAt (by simp)).hasFDerivAt
          exact hfd_g.comp_hasDerivAt 0 hl
        have hlt_g : ∀ᶠ s in 𝓝[>] (0 : ℝ), g_ref (X_a' y + s • V_a' y) < 0 := by
          have hts := hd_g.tendsto_slope_zero_right.eventually (gt_mem_nhds hg_out)
          filter_upwards [hts, self_mem_nhdsWithin] with s hs hs_pos
          rw [smul_eq_mul, inv_mul_lt_iff₀ hs_pos, mul_zero] at hs
          simpa [hg_def.1] using hs
        have hcont_line : Tendsto (fun s : ℝ => X_a' y + s • V_a' y) (𝓝[>] (0 : ℝ)) (𝓝 (X_a' y)) := by
          have hc : Continuous (fun s : ℝ => X_a' y + s • V_a' y) :=
            continuous_const.add (continuous_id.smul continuous_const)
          simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
        have hmem_Ω : ∀ᶠ s in 𝓝[>] (0 : ℝ), μ (X_a' y + s • V_a' y - o) < 1 := by
          filter_upwards [hlt_g, hcont_line.eventually hg_def.2.2] with s hs hloc
          exact hloc.2.mpr hs
        by_contra hpos; push Not at hpos
        have hd_μ : HasDerivAt (fun s : ℝ => μ (X_a' y + s • V_a' y - o)) (fderiv ℝ μ (X_a' y - o) (V_a' y)) 0 := by
          have hl : HasDerivAt (fun s : ℝ => X_a' y + s • V_a' y - o) (V_a' y) 0 := by
            simpa using ((hasDerivAt_const (0 : ℝ) (X_a' y)).fun_add ((hasDerivAt_id' (0 : ℝ)).smul_const (V_a' y))).sub_const o
          have hfd_μ : HasFDerivAt μ (fderiv ℝ μ (X_a' y - o)) (X_a' y + (0 : ℝ) • V_a' y - o) := by
            simpa using ((hμ.smooth _ hnz).differentiableAt (by simp)).hasFDerivAt
          exact hfd_μ.comp_hasDerivAt 0 hl
        have hgt1 : ∀ᶠ s in 𝓝[>] (0 : ℝ), 1 < μ (X_a' y + s • V_a' y - o) := by
          have hts := hd_μ.tendsto_slope_zero_right.eventually (lt_mem_nhds hpos)
          filter_upwards [hts, self_mem_nhdsWithin] with s hs hs_pos
          rw [smul_eq_mul, lt_inv_mul_iff₀ hs_pos, mul_zero] at hs
          simpa [hμ1] using hs
        obtain ⟨s, hs1, hs2⟩ := (hmem_Ω.and hgt1).exists
        linarith
      have hlt : fderiv ℝ μ (X_a' y - o) (V_a' y) < 0 := lt_of_le_of_ne hfd_le hfd_ne
      rw [real_inner_comm]; simpa [N_a] using hlt
    exact ⟨hpar, hHp', hNy_ne, hout_neg⟩
  let c₀ : ℝ := c_a 0
  have hPa'_0 : P_a 0 + c₀ • N_a 0 = P_a' 0 := hrefl_a.self_of_nhds.1.symm
  have hN0 : N_r 0 = N_a 0 := h0_eq hN_jet
  have hH_Pa'0 : H (P_a' 0) = 1 := hrefl_a.self_of_nhds.2.1
  have hPa'0_ne : P_a' 0 ≠ 0 := fun h0 => by rw [h0, hH_sg.zero] at hH_Pa'0; norm_num at hH_Pa'0
  have hVa'0_eq : V_a' 0 = momVector H (P_a' 0) := by
    have hF0 : F (V_a' 0) = 1 := hstep_a.self_of_nhds.1.2.2.1
    rw [hstep_a.self_of_nhds.2.2]
    exact (Chord.momentum_inverse hF hH hFH hF0).1.symm
  let Ψ : P × ℝ → ℝ := fun p => H' (P_r p.1 + p.2 • N_r p.1) - 1
  let Ψ_a : P × ℝ → ℝ := fun p => H (P_a p.1 + p.2 • N_a p.1) - 1
  have hparg_r_om : ContDiffAt ℝ ω (fun p : P × ℝ => P_r p.1 + p.2 • N_r p.1) ((0 : P), c₀) :=
    (hPr_om.comp (g := P_r) (f := Prod.fst) ((0 : P), c₀) contDiffAt_fst).add
      (contDiffAt_snd.smul (hNr_om.comp (g := N_r) (f := Prod.fst) ((0 : P), c₀) contDiffAt_fst))
  have hparg_a_sm : ContDiffAt ℝ ∞ (fun p : P × ℝ => P_a p.1 + p.2 • N_a p.1) ((0 : P), c₀) :=
    (hPa_sm.comp (g := P_a) (f := Prod.fst) ((0 : P), c₀) contDiffAt_fst).add
      (contDiffAt_snd.smul (hNa_sm.comp (g := N_a) (f := Prod.fst) ((0 : P), c₀) contDiffAt_fst))
  have hparg0_eq : P_r 0 + c₀ • N_r 0 = P_a' 0 := by rw [hP0, hN0, hPa'_0]
  have hH'_at_a : ContDiffAt ℝ ∞ (H' : P → ℝ) (P_a 0 + c₀ • N_a 0) := by
    rw [hPa'_0]; exact hH'_om.of_le (by simp)
  have hH_at_a : ContDiffAt ℝ ∞ (H : P → ℝ) (P_a 0 + c₀ • N_a 0) := by
    rw [hPa'_0]; exact hH_sg.smooth _ hPa'0_ne
  have hΨ_om : ContDiffAt ℝ ω Ψ ((0 : P), c₀) :=
    ((hparg0_eq.symm ▸ hH'_om).comp ((0 : P), c₀) hparg_r_om).sub contDiffAt_const
  have hΨa_sm : ContDiffAt ℝ ∞ Ψ_a ((0 : P), c₀) :=
    (hH_at_a.comp ((0 : P), c₀) hparg_a_sm).sub contDiffAt_const
  have hH'_Pa'0 : H' (P_a' 0) = 1 := by
    have h0 := congrArg (fun M => M Fin.elim0) (hH_jet 0)
    simpa [iteratedFDeriv_zero_apply, hH_Pa'0] using h0
  have hΨ0 : Ψ (0, c₀) = 0 := by dsimp only [Ψ]; rw [hparg0_eq, hH'_Pa'0, sub_self]
  have hfd_H_eq : fderiv ℝ (H' : P → ℝ) (P_a' 0) = fderiv ℝ (H : P → ℝ) (P_a' 0) := by
    refine ContinuousLinearMap.ext fun v => ?_
    have h1 := congrArg (fun M => M (fun _ => v)) (hH_jet 1)
    simpa [iteratedFDeriv_one_apply] using h1
  have hdc_Ψ : deriv (fun c : ℝ => Ψ (0, c)) c₀ ≠ 0 := by
    have hl : HasDerivAt (fun c : ℝ => P_r 0 + c • N_r 0) (N_r 0) c₀ := by
      simpa using (hasDerivAt_const c₀ (P_r 0)).fun_add ((hasDerivAt_id' c₀).smul_const (N_r 0))
    have hfd_at : HasFDerivAt (H' : P → ℝ) (fderiv ℝ (H' : P → ℝ) (P_a' 0)) (P_r 0 + c₀ • N_r 0) := by
      rw [hparg0_eq]; exact (hH'_om.differentiableAt (by simp)).hasFDerivAt
    have hd : HasDerivAt (fun c : ℝ => Ψ (0, c)) (fderiv ℝ (H' : P → ℝ) (P_a' 0) (N_r 0)) c₀ :=
      (hfd_at.comp_hasDerivAt c₀ hl).sub_const 1
    rw [hd.deriv, hfd_H_eq, hN0]
    have hneg : fderiv ℝ (H : P → ℝ) (P_a' 0) (N_a 0) < 0 := by
      have h1 : inner ℝ (V_a' 0) (N_a 0) = fderiv ℝ (H : P → ℝ) (P_a' 0) (N_a 0) := by
        rw [hVa'0_eq]; simp [momVector, momentum]
      rw [← h1]; exact hrefl_a.self_of_nhds.2.2.2
    exact hneg.ne
  have hΨ_jet : ∀ k : ℕ, iteratedFDeriv ℝ k Ψ (0, c₀) = iteratedFDeriv ℝ k Ψ_a (0, c₀) := by
    have hparg_van : ∀ n, V3.VanishThrough (fun p : P × ℝ => (P_r p.1 + p.2 • N_r p.1) -
        (P_a p.1 + p.2 • N_a p.1)) ((0 : P), c₀) n := by
      intro n
      have hP_van : V3.VanishThrough (fun y : P => P_r y - P_a y) 0 n := fun j _ => by
        have hsub := iteratedFDeriv_sub_at j (hPr_om.of_le (by simp : (j : ℕ∞ω) ≤ ω))
          (hPa_sm.of_le (by simp : (j : ℕ∞ω) ≤ ∞))
        change iteratedFDeriv ℝ j (P_r - P_a) 0 = 0; rw [hsub, hP_jet j, sub_self]
      have hN_van : V3.VanishThrough (fun y : P => N_r y - N_a y) 0 n := fun j _ => by
        have hsub := iteratedFDeriv_sub_at j (hNr_om.of_le (by simp : (j : ℕ∞ω) ≤ ω))
          (hNa_sm.of_le (by simp : (j : ℕ∞ω) ≤ ∞))
        change iteratedFDeriv ℝ j (N_r - N_a) 0 = 0; rw [hsub, hN_jet j, sub_self]
      have hP_p : V3.VanishThrough (fun p : P × ℝ => P_r p.1 - P_a p.1) ((0 : P), c₀) n :=
        hP_van.comp (f := fun y : P => P_r y - P_a y) (τ := Prod.fst)
          ((hPr_om.of_le (by simp)).sub hPa_sm) (contDiffAt_fst (p := ((0 : P), c₀)))
      have hN_p : V3.VanishThrough (fun p : P × ℝ => N_r p.1 - N_a p.1) ((0 : P), c₀) n :=
        hN_van.comp (f := fun y : P => N_r y - N_a y) (τ := Prod.fst)
          ((hNr_om.of_le (by simp)).sub hNa_sm) (contDiffAt_fst (p := ((0 : P), c₀)))
      have hP_cd : ContDiffAt ℝ ∞ (fun p : P × ℝ => P_r p.1 - P_a p.1) ((0 : P), c₀) :=
        ((hPr_om.of_le (by simp)).comp (g := P_r) (f := Prod.fst) ((0 : P), c₀) contDiffAt_fst).sub
          (hPa_sm.comp (g := P_a) (f := Prod.fst) ((0 : P), c₀) contDiffAt_fst)
      have hN_cd : ContDiffAt ℝ ∞ (fun p : P × ℝ => N_r p.1 - N_a p.1) ((0 : P), c₀) :=
        ((hNr_om.of_le (by simp)).comp (g := N_r) (f := Prod.fst) ((0 : P), c₀) contDiffAt_fst).sub
          (hNa_sm.comp (g := N_a) (f := Prod.fst) ((0 : P), c₀) contDiffAt_fst)
      have hsmul_p : V3.VanishThrough (fun p : P × ℝ => p.2 • (N_r p.1 - N_a p.1)) ((0 : P), c₀) n :=
        hN_p.bilinear_right (B := ContinuousLinearMap.lsmul ℝ ℝ (E := P)) contDiffAt_snd hN_cd
      have hsum := hP_p.add hP_cd (contDiffAt_snd.smul hN_cd) hsmul_p
      exact hsum.congr (Eventually.of_forall fun p => by simp [smul_sub]; abel)
    intro k
    have hpost1 : V3.VanishThrough (fun p => (H' : P → ℝ) (P_r p.1 + p.2 • N_r p.1) -
        (H' : P → ℝ) (P_a p.1 + p.2 • N_a p.1)) ((0 : P), c₀) k :=
      (hparg_van k).postcomp (hparg_r_om.of_le (by simp)) hparg_a_sm hH'_at_a
    have hH_diff : V3.VanishThrough (fun x : P => (H' : P → ℝ) x - (H : P → ℝ) x) (P_a 0 + c₀ • N_a 0) k := by
      rw [hPa'_0]; intro j _
      have hsub := iteratedFDeriv_sub_at j (hH'_om.of_le (by simp : (j : ℕ∞ω) ≤ ω))
        ((hH_sg.smooth _ hPa'0_ne).of_le (by simp : (j : ℕ∞ω) ≤ ∞))
      change iteratedFDeriv ℝ j ((H' : P → ℝ) - (H : P → ℝ)) (P_a' 0) = 0; rw [hsub, hH_jet j, sub_self]
    have hpost2 : V3.VanishThrough (fun p => (H' : P → ℝ) (P_a p.1 + p.2 • N_a p.1) -
        (H : P → ℝ) (P_a p.1 + p.2 • N_a p.1)) ((0 : P), c₀) k :=
      hH_diff.comp (f := fun x : P => (H' : P → ℝ) x - (H : P → ℝ) x)
        (τ := fun p : P × ℝ => P_a p.1 + p.2 • N_a p.1) (hH'_at_a.sub hH_at_a) hparg_a_sm
    have htot := hpost1.add
      (((hparg0_eq.symm ▸ hH'_om.of_le (by simp)).comp ((0 : P), c₀) (hparg_r_om.of_le (by simp))).sub
        (hH'_at_a.comp ((0 : P), c₀) hparg_a_sm))
      ((hH'_at_a.comp ((0 : P), c₀) hparg_a_sm).sub
        (hH_at_a.comp ((0 : P), c₀) hparg_a_sm)) hpost2
    have h0f : iteratedFDeriv ℝ k (Ψ - Ψ_a) (0, c₀) = 0 :=
      (htot.congr (Eventually.of_forall fun p => by
        dsimp only [Ψ, Ψ_a, Pi.sub_apply, Function.comp_apply]; ring)) k le_rfl
    have hsub := iteratedFDeriv_sub_at k (hΨ_om.of_le (by simp : (k : ℕ∞ω) ≤ ω))
      (hΨa_sm.of_le (by simp : (k : ℕ∞ω) ≤ ∞))
    exact sub_eq_zero.mp (hsub.symm.trans h0f)
  have hΨa_eq : ∀ᶠ y in 𝓝 (0 : P), Ψ_a (y, c_a y) = 0 :=
    hrefl_a.mono fun y ⟨hpar, hH1, _, _⟩ => by dsimp only [Ψ_a]; rw [← hpar, hH1, sub_self]
  obtain ⟨c_r, hcr0, hcr_om, hcr_eq, hcr_jet⟩ :=
    analytic_implicit_scalar hΨ_om hΨa_sm hca_sm rfl hΨ0 hdc_Ψ hΨ_jet hΨa_eq
  let P_r' : P → P := fun y => P_r y + c_r y • N_r y
  have hPr'_om : ContDiffAt ℝ ω P_r' 0 := hPr_om.add (hcr_om.smul hNr_om)
  have hPr'_on : ∀ᶠ y in 𝓝 (0 : P), H' (P_r' y) = 1 :=
    hcr_eq.mono fun y hy => sub_eq_zero.mp hy
  have hPr'_jet : ∀ k : ℕ, iteratedFDeriv ℝ k P_r' 0 = iteratedFDeriv ℝ k P_a' 0 := by
    intro k
    have hP_van : V3.VanishThrough (fun y => P_r y - P_a y) 0 k := fun j _ => by
      have hsub := iteratedFDeriv_sub_at j (hPr_om.of_le (by simp : (j : ℕ∞ω) ≤ ω))
        (hPa_sm.of_le (by simp : (j : ℕ∞ω) ≤ ∞))
      change iteratedFDeriv ℝ j (P_r - P_a) 0 = 0; rw [hsub, hP_jet j, sub_self]
    have hc_van : V3.VanishThrough (fun y => c_r y - c_a y) 0 k := fun j _ => by
      have hsub := iteratedFDeriv_sub_at j (hcr_om.of_le (by simp : (j : ℕ∞ω) ≤ ω))
        (hca_sm.of_le (by simp : (j : ℕ∞ω) ≤ ∞))
      change iteratedFDeriv ℝ j (c_r - c_a) 0 = 0; rw [hsub, hcr_jet j, sub_self]
    have hN_van : V3.VanishThrough (fun y => N_r y - N_a y) 0 k := fun j _ => by
      have hsub := iteratedFDeriv_sub_at j (hNr_om.of_le (by simp : (j : ℕ∞ω) ≤ ω))
        (hNa_sm.of_le (by simp : (j : ℕ∞ω) ≤ ∞))
      change iteratedFDeriv ℝ j (N_r - N_a) 0 = 0; rw [hsub, hN_jet j, sub_self]
    have hs1 := hc_van.bilinear_left (B := ContinuousLinearMap.lsmul ℝ ℝ (E := P))
      ((hcr_om.of_le (by simp)).sub hca_sm) (hNr_om.of_le (by simp))
    have hs2 := hN_van.bilinear_right (B := ContinuousLinearMap.lsmul ℝ ℝ (E := P))
      hca_sm ((hNr_om.of_le (by simp)).sub hNa_sm)
    have hsm := hs1.add (((hcr_om.of_le (by simp)).sub hca_sm).smul (hNr_om.of_le (by simp)))
      (hca_sm.smul ((hNr_om.of_le (by simp)).sub hNa_sm)) hs2
    have htot := hP_van.add ((hPr_om.of_le (by simp)).sub hPa_sm)
      ((((hcr_om.of_le (by simp)).sub hca_sm).smul (hNr_om.of_le (by simp))).add
        (hca_sm.smul ((hNr_om.of_le (by simp)).sub hNa_sm))) hsm
    have h0f : iteratedFDeriv ℝ k (P_r' - P_a') 0 = 0 :=
      (htot.congr (hrefl_a.mono fun y hy => by
        change P_r y - P_a y + ((c_r y - c_a y) • N_r y + c_a y • (N_r y - N_a y)) =
          (P_r y + c_r y • N_r y) - P_a' y
        rw [hy.1]; simp [sub_smul, smul_sub]; abel)) k le_rfl
    have hsub := iteratedFDeriv_sub_at k (hPr'_om.of_le (by simp : (k : ℕ∞ω) ≤ ω))
      (hPa'_sm.of_le (by simp : (k : ℕ∞ω) ≤ ∞))
    exact sub_eq_zero.mp (hsub.symm.trans h0f)
  have hPr'0 : P_r' 0 = P_a' 0 := h0_eq hPr'_jet
  let V_r' : P → P := fun y => momVector H' (P_r' y)
  have hVr'_om : ContDiffAt ℝ ω V_r' 0 :=
    (InnerProductSpace.toDual ℝ P).symm.contDiff.contDiffAt.comp 0
      ((hPr'0.symm ▸ hH'_om).fderiv_right (by simp) |>.comp 0 hPr'_om)
  have hVa'_mom : V_a' =ᶠ[𝓝 (0 : P)] fun y => momVector H (P_a' y) :=
    hstep_a.mono fun y ⟨hst, _, hPa'_eq⟩ => by
      dsimp only; rw [hPa'_eq]; exact (Chord.momentum_inverse hF hH hFH hst.2.2.1).1.symm
  have hVr'_jet : ∀ k : ℕ, iteratedFDeriv ℝ k V_r' 0 = iteratedFDeriv ℝ k V_a' 0 := by
    have hjm := jet_grad_match hPr'0 (hPr'0.symm ▸ hH'_om.of_le (by simp))
      (hPr'0.symm ▸ hH_sg.smooth _ hPa'0_ne)
      (hPr'_om.of_le (by simp)) hPa'_sm (fun k => by rw [hPr'0]; exact hH_jet k) hPr'_jet
    intro k
    rw [(hVa'_mom.iteratedFDeriv ℝ k).eq_of_nhds]
    exact hjm k
  have hstep_r : ∀ᶠ y in 𝓝 (0 : P), Step F' Ω' (X_r y, V_r y) (X_r' y, V_r' y) := by
    have htr_pos : ∀ᶠ y in 𝓝 (0 : P), 0 < t_r y :=
      htr_om.continuousAt.eventually (lt_mem_nhds (by rw [htr0]; exact ht₀_pos))
    have hdep0 : fderiv ℝ μ' (X_r 0 - o) (V_r 0) < 0 := by
      have hVr0_ne : V_r 0 ≠ 0 := by rw [hV0]; exact unit_ne_zero hstep_a.self_of_nhds.1.1.2.1
      refine strongGauge_fderiv_neg_of_chord hμ' hXr_on.self_of_nhds hVr0_ne ht₀_pos fun s hs => ?_
      have hcomb : X_r 0 + s • V_r 0 - o =
          (1 - s / t₀) • (X_r 0 - o) + (s / t₀) • (X_r 0 + t₀ • V_r 0 - o) := by
        have h1 : s / t₀ * t₀ = s := div_mul_cancel₀ s ht₀_pos.ne'
        rw [smul_sub, smul_sub, smul_add, smul_smul, h1]; module
      rw [hcomb]
      refine strongGauge_segment_lt_one hμ' hXr_on.self_of_nhds (by rw [harg0_eq, hμ'_Xa'0]) ?_
        ⟨div_pos hs.1 ht₀_pos, (div_lt_one ht₀_pos).mpr hs.2⟩
      intro heq
      have h0 : t₀ • V_r 0 = 0 := by
        have := sub_left_inj.mp heq; simpa using this.symm
      exact hVr0_ne ((smul_eq_zero.mp h0).resolve_left ht₀_pos.ne')
    have hinc0 : 0 < fderiv ℝ μ' (X_r' 0 - o) (V_r 0) := by
      rw [hXr'0, hfd_μ_eq, hV0]; exact hinc_pos
    have hout0 : fderiv ℝ μ' (X_r' 0 - o) (V_r' 0) < 0 := by
      have hVr'0 : V_r' 0 = V_a' 0 := h0_eq hVr'_jet
      rw [hXr'0, hfd_μ_eq, hVr'0]
      have h0 := hrefl_a.self_of_nhds.2.2.2; rw [real_inner_comm] at h0; simpa [N_a] using h0
    have hdep_ev : ∀ᶠ y in 𝓝 (0 : P), fderiv ℝ μ' (X_r y - o) (V_r y) < 0 := by
      have hX_ne : X_r 0 - o ≠ 0 := fun h0 => by
        have := hXr_on.self_of_nhds; rw [h0, hμ'.zero] at this; norm_num at this
      have hc : ContinuousAt (fun y => fderiv ℝ μ' (X_r y - o) (V_r y)) 0 :=
        (((hμ'.smooth _ hX_ne).continuousAt_fderiv (by simp)).comp (g := fderiv ℝ μ')
          (f := fun y => X_r y - o) (hXr_om.continuousAt.sub continuousAt_const)).clm_apply hVr_om.continuousAt
      exact hc.eventually (gt_mem_nhds hdep0)
    have hinc_ev : ∀ᶠ y in 𝓝 (0 : P), 0 < fderiv ℝ μ' (X_r' y - o) (V_r y) := by
      have hX_ne : X_r' 0 - o ≠ 0 := hXr'0.symm ▸ hXa'0_ne
      have hc : ContinuousAt (fun y => fderiv ℝ μ' (X_r' y - o) (V_r y)) 0 :=
        (((hμ'.smooth _ hX_ne).continuousAt_fderiv (by simp)).comp (g := fderiv ℝ μ')
          (f := fun y => X_r' y - o) (hXr'_om.continuousAt.sub continuousAt_const)).clm_apply hVr_om.continuousAt
      exact hc.eventually (lt_mem_nhds hinc0)
    have hout_ev : ∀ᶠ y in 𝓝 (0 : P), fderiv ℝ μ' (X_r' y - o) (V_r' y) < 0 := by
      have hX_ne : X_r' 0 - o ≠ 0 := hXr'0.symm ▸ hXa'0_ne
      have hc : ContinuousAt (fun y => fderiv ℝ μ' (X_r' y - o) (V_r' y)) 0 :=
        (((hμ'.smooth _ hX_ne).continuousAt_fderiv (by simp)).comp (g := fderiv ℝ μ')
          (f := fun y => X_r' y - o) (hXr'_om.continuousAt.sub continuousAt_const)).clm_apply hVr'_om.continuousAt
      exact hc.eventually (gt_mem_nhds hout0)
    filter_upwards [hXr_on, hXr'_on, hPr_on, hPr'_on, hVr_mom, htr_pos, hdep_ev, hinc_ev, hout_ev] with
      y hμy hμ'y hHy hH'y hVmom hty hdep hinc hout
    have hF'V : F' (V_r y) = 1 := by rw [hVmom]; exact (hH'F' _ hHy).1
    have hF'Vn : F' (V_r' y) = 1 := (hH'F' _ hH'y).1
    have hmom_V : momVector F' (V_r y) = P_r y := by
      rw [hVmom]; change (InnerProductSpace.toDual ℝ P).symm (momentum F' (momVector H' (P_r y))) = P_r y
      rw [(hH'F' _ hHy).2]; exact (InnerProductSpace.toDual ℝ P).symm_apply_apply _
    have hmom_Vn : momVector F' (V_r' y) = P_r' y := by
      change (InnerProductSpace.toDual ℝ P).symm (momentum F' (momVector H' (P_r' y))) = P_r' y
      rw [(hH'F' _ hH'y).2]; exact (InnerProductSpace.toDual ℝ P).symm_apply_apply _
    have hdef_y : Defining Ω' (X_r y) (fun z => μ' (z - o) - 1) := (hμ'.defining hμy).1
    have hdef_ny : Defining Ω' (X_r' y) (fun z => μ' (z - o) - 1) := (hμ'.defining hμ'y).1
    have hfd_y : fderiv ℝ (fun z => μ' (z - o) - 1) (X_r y) = fderiv ℝ μ' (X_r y - o) := by
      have hnz : X_r y - o ≠ 0 := fun h0 => by rw [h0, hμ'.zero] at hμy; norm_num at hμy
      have hc := (((hμ'.smooth _ hnz).differentiableAt (by simp)).hasFDerivAt.comp (X_r y)
        ((hasFDerivAt_id _).fun_sub (hasFDerivAt_const o _))).fun_sub (hasFDerivAt_const (1 : ℝ) _)
      simpa using hc.fderiv
    have hfd_ny : fderiv ℝ (fun z => μ' (z - o) - 1) (X_r' y) = fderiv ℝ μ' (X_r' y - o) := by
      have hnz : X_r' y - o ≠ 0 := fun h0 => by rw [h0, hμ'.zero] at hμ'y; norm_num at hμ'y
      have hc := (((hμ'.smooth _ hnz).differentiableAt (by simp)).hasFDerivAt.comp (X_r' y)
        ((hasFDerivAt_id _).fun_sub (hasFDerivAt_const o _))).fun_sub (hasFDerivAt_const (1 : ℝ) _)
      simpa using hc.fderiv
    have hout_y : (X_r y, V_r y) ∈ outgoing F' Ω' :=
      ⟨hμ'.frontier_of_val hμy, hF'V, fun z => μ' (z - o) - 1, hdef_y, by rwa [hfd_y]⟩
    have hff : FirstFlight Ω' (X_r y) (V_r y) (X_r' y) :=
      convex_firstFlight hΩ'_dom.1.2.2.1 hΩ'_dom.2 hdef_y (by rwa [hfd_y]) hty
        (hμ'.frontier_of_val hμ'y)
    have href : Reflects F' Ω' (X_r' y) (V_r y) (V_r' y) := by
      refine ⟨fun z => μ' (z - o) - 1, hdef_ny, by rwa [hfd_ny], by rwa [hfd_ny], fun T hT => ?_⟩
      rw [hfd_ny] at hT
      have hNT : inner ℝ (N_r y) T = 0 := by simpa [N_r] using hT
      have hm1 : momentum F' (V_r y) T = inner ℝ (P_r y) T := by rw [← hmom_V]; simp [momVector]
      have hm2 : momentum F' (V_r' y) T = inner ℝ (P_r' y) T := by rw [← hmom_Vn]; simp [momVector]
      rw [hm1, hm2]
      have hsub : inner ℝ (P_r' y - P_r y) T = 0 := by
        dsimp only [P_r']; rw [add_sub_cancel_left, real_inner_smul_left, hNT, mul_zero]
      rw [inner_sub_left] at hsub; linarith
    exact ⟨hout_y, hff, hF'Vn, href⟩
  exact ⟨X_r', P_r', V_r', hXr'_om, hPr'_om, hVr'_om, hXr'_jet, hPr'_jet, hVr'_jet,
    hXr'_on, hPr'_on, Eventually.of_forall fun _ => rfl, hstep_r⟩

end AnalyticStep

section Main

/-- **Corollary 2 (`v4.0.0`)**: From positive collision area of periodic triangles to an open
periodic triangular family with an analytic point after an arbitrarily `C^∞`-small perturbation
of both the norm and the table. -/
theorem corollary_2 : Corollary2 := by
  intro F hF Ω hΩ hp hnot_null k ε hε
  -- Step 1: pick `s ∈ triangles F Ω` that is `FlatReturn`, `ConvergentTaylorPoint`, and `Independent`!
  obtain ⟨Good, _, hrig⟩ := V4.germ_rigidity
  have hbad1 : CollisionNull F Ω {s ∈ triangles F Ω | ¬ (GoodPoint Good F Ω s ∧ ConvergentTaylorPoint F Ω s)} :=
    (hrig F hF Ω hΩ hp).1
  have hbad2 : CollisionNull F Ω {s ∈ triangles F Ω | ¬ FlatReturn F Ω s} :=
    nonflat_null le_rfl hF hΩ
  have hbad3 : CollisionNull F Ω {s ∈ triangles F Ω | ¬ Independent F Ω s} :=
    dependent_null hF hΩ hp
  have hgood_ne : ∃ s ∈ triangles F Ω, FlatReturn F Ω s ∧ ConvergentTaylorPoint F Ω s ∧ Independent F Ω s := by
    by_contra hall; push Not at hall
    apply hnot_null
    refine ((hbad1.union hbad2).union hbad3).mono ?_
    intro s hs
    by_cases hf : FlatReturn F Ω s
    · by_cases hc : ConvergentTaylorPoint F Ω s
      · exact Or.inr ⟨hs, hall s hs hf hc⟩
      · exact Or.inl (Or.inl ⟨hs, fun h => hc h.2⟩)
    · exact Or.inl (Or.inr ⟨hs, hf⟩)
  obtain ⟨s, hs_tri, _, ⟨b, f, hg, g, hg_an, hjet⟩, hs_ind⟩ := hgood_ne
  obtain ⟨S, hfc, _⟩ := hs_ind b f hg
  -- Step 2: construct `Ω'` by gluing the 3 analytic table support germs onto `centered Ω o`!
  obtain ⟨o, ho⟩ := hΩ.1.2.1.nonempty
  have hh_tab_sg : StrongGauge (centered Ω o) := Polar.strong_centered hΩ hp ho
  let μ_tab := StrongGauge.dual (centered Ω o)
  have hμ_tab_sg : StrongGauge μ_tab := hh_tab_sg.strong_dual le_rfl
  have hbody_tab : StrongGauge.body μ_tab o = Ω := body_dual_centered_eq le_rfl hΩ hp ho
  let X := atContact F Ω s
  have htab_germ : ∀ j : Fin 3,
      let γ_an : ℝ → P := fun t => arc (X (j, false)) (b (j, false)) (g (j, false)) t - o
      let N_an : ℝ → P := fun t => (inner ℝ (rot90 (deriv γ_an t)) (γ_an t))⁻¹ • rot90 (deriv γ_an t)
      let u₀ : P := ‖N_an 0‖⁻¹ • N_an 0
      ‖u₀‖ = 1 ∧ N_an 0 ≠ 0 ∧
      (∀ y ∈ closure Ω, inner ℝ u₀ (y - o) ≤ inner ℝ u₀ (X (j, false) - o)) ∧
      inner ℝ (rot90 (deriv γ_an 0)) (γ_an 0) ≠ 0 ∧
      inner ℝ (N_an 0) (X (j, false) - o) = 1 ∧
      ContDiffAt ℝ ω N_an 0 ∧ deriv N_an 0 ≠ 0 ∧
      ∃ (h_g : P → ℝ) (ρ : ℝ), 0 < ρ ∧
        ContDiffAt ℝ ω h_g u₀ ∧
        (∀ y ∈ ball u₀ ρ, ContDiffAt ℝ ∞ h_g y) ∧
        (∀ᶠ y in 𝓝 u₀, ∀ a : ℝ, 0 < a → h_g (a • y) = a * h_g y) ∧
        (∀ m : ℕ, iteratedFDeriv ℝ m h_g u₀ = iteratedFDeriv ℝ m (centered Ω o) u₀) ∧
        (∀ᶠ t in 𝓝 (0 : ℝ), h_g (N_an t) = 1) := fun j =>
    analytic_support_germ_of_graph hΩ hp ho (hg (j, false)) (hg_an (j, false))
      (fun m => hjet m (j, false) m le_rfl)
  let N_tab (j : Fin 3) (t : ℝ) : P :=
    let γ := fun r => arc (X (j, false)) (b (j, false)) (g (j, false)) r - o
    (inner ℝ (rot90 (deriv γ t)) (γ t))⁻¹ • rot90 (deriv γ t)
  let u_tab (j : Fin 3) : P := ‖N_tab j 0‖⁻¹ • N_tab j 0
  have hstep_s : ∀ j : Fin 3, Step F Ω ((billiard F Ω)^[j.val] s) ((billiard F Ω)^[(j.val + 1) % 3] s) := by
    intro j
    have hreg := regular_step hs_tri j.isLt
    have heq : (billiard F Ω)^[(j.val + 1) % 3] s = billiard F Ω ((billiard F Ω)^[j.val] s) := by
      fin_cases j
      · rfl
      · rfl
      · simpa using hs_tri.2.1.symm
    rw [iterate_succ_apply'] at hreg; rw [heq]; exact hreg
  have hX_pair : Pairwise fun i j : Fin 3 => X (i, false) ≠ X (j, false) := by
    have hadj : ∀ j : Fin 3, X (j, false) ≠ X (⟨(j.val + 1) % 3, Nat.mod_lt _ (by decide)⟩, false) := by
      intro j hEq
      have hst := hstep_s j
      obtain ⟨_, t, ht_pos, hxt, _⟩ := hst.2.1
      have hV_ne : ((billiard F Ω)^[j.val] s).2 ≠ 0 := unit_ne_zero hst.1.2.1
      have hx0 : ((billiard F Ω)^[j.val] s).1 = ((billiard F Ω)^[(j.val + 1) % 3] s).1 := hEq
      rw [← hx0] at hxt
      have ht0 : t • ((billiard F Ω)^[j.val] s).2 = 0 := by simpa using hxt.symm
      exact hV_ne ((smul_eq_zero.mp ht0).resolve_left ht_pos.ne')
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · exact hadj 0
    · exact (hadj 2).symm
    · exact (hadj 0).symm
    · exact (hij rfl).elim
    · exact hadj 1
    · exact hadj 2
    · exact (hadj 1).symm
    · exact (hij rfl).elim
  have hu_tab_pair : Pairwise fun i j : Fin 3 => u_tab i ≠ u_tab j := by
    intro i j hij heq
    have hμi : μ_tab (X (i, false) - o) = 1 :=
      (frontier_body_iff hμ_tab_sg o _).mp (hbody_tab.symm ▸ (hg (i, false)).1)
    have hμj : μ_tab (X (j, false) - o) = 1 :=
      (frontier_body_iff hμ_tab_sg o _).mp (hbody_tab.symm ▸ (hg (j, false)).1)
    have hu_ne : u_tab i ≠ 0 := fun h0 => by
      have h1 : ‖u_tab i‖ = 1 := (htab_germ i).1; rw [h0, norm_zero] at h1; norm_num at h1
    have hEq := frontier_eq_of_same_normal hμ_tab_sg hu_ne hμi hμj
      (fun y hy => (htab_germ i).2.2.1 y (hbody_tab ▸ hy))
      (fun y hy => heq ▸ (htab_germ j).2.2.1 y (hbody_tab ▸ hy))
    exact hX_pair hij hEq
  choose h_tg ρ_tg hρ_tg htg_om htg_sm htg_hom htg_jet htg_on using fun j => (htab_germ j).2.2.2.2.2.2.2
  obtain ⟨δ_tab, hδ_tab, hnear_tab⟩ := near_of_sphere_deriv_close k hε
  obtain ⟨h_tab', hh_tab', hh_tab'_eq, _, hh_tab'_close⟩ :=
    cone_glue_strong le_rfl 3 hh_tab_sg u_tab (fun j => (htab_germ j).1) hu_tab_pair
      h_tg ρ_tg hρ_tg htg_sm htg_hom htg_jet k one_pos hδ_tab
  let μ_tab' := StrongGauge.dual h_tab'
  have hμ_tab'_sg : StrongGauge μ_tab' := hh_tab'.strong_dual le_rfl
  let Ω' : Set P := StrongGauge.body μ_tab' o
  have hΩ'_dom : Domain Ω' := hμ_tab'_sg.body_domain le_rfl o
  have hΩ'_pos : Positive Ω' := hμ_tab'_sg.body_positive o
  have hΩ'_near : Near (support Ω) (support Ω') k ε := by
    have hsup_eq : ∀ x : P, support Ω x = centered Ω o x + inner ℝ x o := Polar.support_translate hΩ o
    have hsup'_eq : ∀ x : P, support Ω' x = h_tab' x + inner ℝ x o := hh_tab'.realizes le_rfl o
    have hnear_h : Near (centered Ω o) h_tab' k ε := by
      refine hnear_tab (fun x hx => hh_tab_sg.smooth x (by intro h0; simp [h0] at hx))
        (fun x hx => hh_tab'.smooth x (by intro h0; simp [h0] at hx)) ?_
      intro x hx m hm
      rw [dist_comm]; exact hh_tab'_close x hx m hm
    intro t m hm
    have heq1 : support Ω ∘ direction = (centered Ω o ∘ direction) + (fun r => inner ℝ (direction r) o) := by
      funext r; exact hsup_eq (direction r)
    have heq2 : support Ω' ∘ direction = (h_tab' ∘ direction) + (fun r => inner ℝ (direction r) o) := by
      funext r; exact hsup'_eq (direction r)
    have hc1 : ContDiffAt ℝ ∞ (centered Ω o ∘ direction) t :=
      (hh_tab_sg.smooth _ (by intro h0; have := direction_mem_sphere t; simp [h0] at this)).comp t
        direction_contDiff.contDiffAt
    have hc2 : ContDiffAt ℝ ∞ (h_tab' ∘ direction) t :=
      (hh_tab'.smooth _ (by intro h0; have := direction_mem_sphere t; simp [h0] at this)).comp t
        direction_contDiff.contDiffAt
    have hclin : ContDiffAt ℝ ∞ (fun r => inner ℝ (direction r) o) t :=
      direction_contDiff.contDiffAt.inner ℝ contDiffAt_const
    rw [heq1, heq2,
      iteratedDeriv_add (hc1.of_le (by simp : (m : ℕ∞ω) ≤ ∞)) (hclin.of_le (by simp : (m : ℕ∞ω) ≤ ∞)),
      iteratedDeriv_add (hc2.of_le (by simp : (m : ℕ∞ω) ≤ ∞)) (hclin.of_le (by simp : (m : ℕ∞ω) ≤ ∞)),
      add_sub_add_right_eq_sub]
    exact hnear_h t m hm
  have htab_rec : ∀ j : Fin 3,
      GraphAt (frontier Ω') (X (j, false)) (b (j, false)) (g (j, false)) ∧
      ContDiffAt ℝ ω μ_tab' (X (j, false) - o) ∧
      (∀ m : ℕ, iteratedFDeriv ℝ m μ_tab' (X (j, false) - o) =
        iteratedFDeriv ℝ m μ_tab (X (j, false) - o)) := by
    intro j
    have hg0 : g (j, false) 0 = 0 := by
      have h0 := hjet 0 (j, false) 0 le_rfl; simp only [iteratedDeriv_zero] at h0
      rw [← h0, (hg (j, false)).2.1]
    have h_eq_N : ∀ᶠ t in 𝓝 (0 : ℝ), h_tab' (N_tab j t) = 1 := by
      have heq_N0 : h_tab' =ᶠ[𝓝 (N_tab j 0)] h_tg j :=
        eventuallyEq_of_hom_unit (htab_germ j).2.1 (fun t ht x => hh_tab'.hom t ht x)
          (htg_hom j) (hh_tab'_eq j)
      have hcont : Tendsto (N_tab j) (𝓝 0) (𝓝 (N_tab j 0)) := (htab_germ j).2.2.2.2.2.1.continuousAt.tendsto
      filter_upwards [hcont.eventually heq_N0, htg_on j] with t h1 h2
      rw [h1]; exact h2
    have hgr := (graphAt_of_support_eq hg0 (hg_an (j, false)) hh_tab' h_eq_N
      (htab_germ j).2.2.2.1 (htab_germ j).2.2.2.2.2.2.1).2
    have ⟨hom, hj⟩ := analytic_dual_of_graphAt hΩ hp ho (hg (j, false)) (hg_an (j, false))
      (fun m => hjet m (j, false) m le_rfl) hμ_tab'_sg hgr
    exact ⟨hgr, hom, hj⟩
  -- Step 3: construct `F'` by gluing the 3 analytic dual support germs onto `F`!
  obtain ⟨H, hH, hdualF, hFH, _⟩ := dual_pair_of_norm le_rfl hF
  have hH_sg : StrongGauge (H : P → ℝ) := strongGauge_of_smoothNorm hH
  let D_dual : Set P := StrongGauge.body (H : P → ℝ) 0
  have hD_dom : Domain D_dual := hH_sg.body_domain le_rfl 0
  have hD_pos : Positive D_dual := hH_sg.body_positive 0
  have hD_0 : (0 : P) ∈ D_dual := hH_sg.body_mem 0
  have hD_fr : frontier D_dual = frontier (dualBody F) := by
    rw [hdualF, frontier_closure_ball_eq hH]
    ext x; rw [frontier_body_iff hH_sg 0 x]; simp
  have ⟨hcent_D, hdual_F_eq⟩ := centered_dualBody_eq hF hH hdualF hFH
  have hdual_germ : ∀ j : Fin 3,
      let γ_an : ℝ → P := fun t => arc (X (j, true)) (b (j, true)) (g (j, true)) t - 0
      let N_an : ℝ → P := fun t => (inner ℝ (rot90 (deriv γ_an t)) (γ_an t))⁻¹ • rot90 (deriv γ_an t)
      let u₀ : P := ‖N_an 0‖⁻¹ • N_an 0
      ‖u₀‖ = 1 ∧ N_an 0 ≠ 0 ∧
      (∀ y ∈ closure D_dual, inner ℝ u₀ (y - 0) ≤ inner ℝ u₀ (X (j, true) - 0)) ∧
      inner ℝ (rot90 (deriv γ_an 0)) (γ_an 0) ≠ 0 ∧
      inner ℝ (N_an 0) (X (j, true) - 0) = 1 ∧
      ContDiffAt ℝ ω N_an 0 ∧ deriv N_an 0 ≠ 0 ∧
      ∃ (h_g : P → ℝ) (ρ : ℝ), 0 < ρ ∧
        ContDiffAt ℝ ω h_g u₀ ∧
        (∀ y ∈ ball u₀ ρ, ContDiffAt ℝ ∞ h_g y) ∧
        (∀ᶠ y in 𝓝 u₀, ∀ a : ℝ, 0 < a → h_g (a • y) = a * h_g y) ∧
        (∀ m : ℕ, iteratedFDeriv ℝ m h_g u₀ = iteratedFDeriv ℝ m (centered D_dual 0) u₀) ∧
        (∀ᶠ t in 𝓝 (0 : ℝ), h_g (N_an t) = 1) := fun j =>
    analytic_support_germ_of_graph hD_dom hD_pos hD_0
      (hD_fr.symm ▸ hg (j, true)) (hg_an (j, true)) (fun m => hjet m (j, true) m le_rfl)
  let N_dual (j : Fin 3) (t : ℝ) : P :=
    let γ := fun r => arc (X (j, true)) (b (j, true)) (g (j, true)) r - 0
    (inner ℝ (rot90 (deriv γ t)) (γ t))⁻¹ • rot90 (deriv γ t)
  let u_dual (j : Fin 3) : P := ‖N_dual j 0‖⁻¹ • N_dual j 0
  -- Identify `u_dual j = ‖v_j‖⁻¹ • v_j`, hence `u_dual i ≠ ± u_dual j` since triangle edges aren't parallel!
  have hu_dual_eq : ∀ j : Fin 3, u_dual j = ‖((billiard F Ω)^[j.val] s).2‖⁻¹ • ((billiard F Ω)^[j.val] s).2 := by
    intro j
    have hst := hstep_s j
    have hFv : F ((billiard F Ω)^[j.val] s).2 = 1 := hst.1.2.1
    have hHp : H (X (j, true)) = 1 := (hFH _ hFv).1
    have hv_eq : momVector H (X (j, true)) = ((billiard F Ω)^[j.val] s).2 :=
      (Chord.momentum_inverse hF hH hFH hFv).1
    rw [← hv_eq]
    have hmax : ∀ q ∈ closure D_dual, inner ℝ (u_dual j) q ≤ inner ℝ (u_dual j) (X (j, true)) := by
      intro q hq
      have h0 : inner ℝ (u_dual j) (q - 0) ≤ inner ℝ (u_dual j) (X (j, true) - 0) :=
        (hdual_germ j).2.2.1 q hq
      simpa [sub_zero] using h0
    exact unit_normal_eq_of_support hH hHp (hdual_germ j).1 hmax
  have hu_dual_pair : Pairwise fun i j : Fin 3 => u_dual i ≠ u_dual j ∧ u_dual i ≠ -u_dual j := by
    have hμ_all (m : Fin 3) : μ_tab (X (m, false) - o) = 1 :=
      (frontier_body_iff hμ_tab_sg o _).mp (hbody_tab.symm ▸ (hg (m, false)).1)
    have hno_par_pair : ∀ (a b c : P) (k : ℝ),
        μ_tab (a - o) = 1 → μ_tab (b - o) = 1 → μ_tab (c - o) = 1 →
        a ≠ b → b ≠ c → c ≠ a → (b - a = k • (c - b) ∨ c - b = k • (b - a)) → False := by
      intro a b c k ha hb hc hab hbc hca hor
      rcases hor with h1 | h2
      · exact triangle_edges_not_parallel hμ_tab_sg ha hb hc hab hbc hca h1
      · have hk0 : k ≠ 0 := fun h0 => by
          rw [h0, zero_smul] at h2; exact hbc (sub_eq_zero.mp h2).symm
        have h1 : b - a = k⁻¹ • (c - b) := by
          have := congrArg (fun w : P => k⁻¹ • w) h2.symm
          simpa [smul_smul, inv_mul_cancel₀ hk0] using this
        exact triangle_edges_not_parallel hμ_tab_sg ha hb hc hab hbc hca h1
    have hedge : ∀ m : Fin 3, ∃ t : ℝ, 0 < t ∧
        X (⟨(m.val + 1) % 3, Nat.mod_lt _ (by decide)⟩, false) - X (m, false) =
        t • ((billiard F Ω)^[m.val] s).2 := by
      intro m; obtain ⟨_, t, ht, hxt, _⟩ := (hstep_s m).2.1
      exact ⟨t, ht, by change ((billiard F Ω)^[(m.val + 1) % 3] s).1 - ((billiard F Ω)^[m.val] s).1 = _; rw [hxt, add_sub_cancel_left]⟩
    have hnot_par : ∀ i j : Fin 3, i ≠ j → ∀ σ : ℝ, σ ≠ 0 → u_dual i ≠ σ • u_dual j := by
      intro i j hij σ hσ heq
      have hVi_ne : ((billiard F Ω)^[i.val] s).2 ≠ 0 := unit_ne_zero (hstep_s i).1.2.1
      rw [hu_dual_eq i, hu_dual_eq j, smul_smul] at heq
      let c_v : ℝ := ‖((billiard F Ω)^[i.val] s).2‖ * (σ * ‖((billiard F Ω)^[j.val] s).2‖⁻¹)
      have hc_v : ((billiard F Ω)^[i.val] s).2 = c_v • ((billiard F Ω)^[j.val] s).2 := by
        have h1 := congrArg (fun w : P => ‖((billiard F Ω)^[i.val] s).2‖ • w) heq
        simp only [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hVi_ne), one_smul] at h1
        exact h1
      obtain ⟨t_i, _, hdi⟩ := hedge i
      obtain ⟨t_j, htj, hdj⟩ := hedge j
      have hd_par : X (⟨(i.val + 1) % 3, Nat.mod_lt _ (by decide)⟩, false) - X (i, false) =
          (t_i * c_v * t_j⁻¹) • (X (⟨(j.val + 1) % 3, Nat.mod_lt _ (by decide)⟩, false) - X (j, false)) := by
        rw [hdi, hdj, hc_v, smul_smul, smul_smul]
        congr 1; field_simp [htj.ne']
      let k0 : ℝ := t_i * c_v * t_j⁻¹
      have hd_par' : X (⟨(i.val + 1) % 3, Nat.mod_lt _ (by decide)⟩, false) - X (i, false) =
          k0 • (X (⟨(j.val + 1) % 3, Nat.mod_lt _ (by decide)⟩, false) - X (j, false)) := hd_par
      fin_cases i <;> fin_cases j
      · exact hij rfl
      · exact hno_par_pair _ _ _ k0 (hμ_all 0) (hμ_all 1) (hμ_all 2)
          (hX_pair (by decide)) (hX_pair (by decide)) (hX_pair (by decide)) (Or.inl hd_par')
      · exact hno_par_pair _ _ _ k0 (hμ_all 2) (hμ_all 0) (hμ_all 1)
          (hX_pair (by decide)) (hX_pair (by decide)) (hX_pair (by decide)) (Or.inr hd_par')
      · exact hno_par_pair _ _ _ k0 (hμ_all 0) (hμ_all 1) (hμ_all 2)
          (hX_pair (by decide)) (hX_pair (by decide)) (hX_pair (by decide)) (Or.inr hd_par')
      · exact hij rfl
      · exact hno_par_pair _ _ _ k0 (hμ_all 1) (hμ_all 2) (hμ_all 0)
          (hX_pair (by decide)) (hX_pair (by decide)) (hX_pair (by decide)) (Or.inl hd_par')
      · exact hno_par_pair _ _ _ k0 (hμ_all 2) (hμ_all 0) (hμ_all 1)
          (hX_pair (by decide)) (hX_pair (by decide)) (hX_pair (by decide)) (Or.inl hd_par')
      · exact hno_par_pair _ _ _ k0 (hμ_all 1) (hμ_all 2) (hμ_all 0)
          (hX_pair (by decide)) (hX_pair (by decide)) (hX_pair (by decide)) (Or.inr hd_par')
      · exact hij rfl
    intro i j hij
    exact ⟨by simpa using hnot_par i j hij 1 one_ne_zero,
      by simpa using hnot_par i j hij (-1) (by norm_num)⟩
  choose F_g ρ_Fg hρ_Fg hFg_om hFg_sm hFg_hom hFg_jet hFg_on using fun j => (hdual_germ j).2.2.2.2.2.2.2
  have hFg_jet' : ∀ j m, iteratedFDeriv ℝ m (F_g j) (u_dual j) = iteratedFDeriv ℝ m (F : P → ℝ) (u_dual j) :=
    fun j m => by rw [← hcent_D]; exact hFg_jet j m
  obtain ⟨δ_F, hδ_F, hnear_F⟩ := near_of_sphere_deriv_close k hε
  obtain ⟨F', hF', hF'_eq, _, hF'_close⟩ :=
    cone_glue_symmetric le_rfl 3 hF u_dual (fun j => (hdual_germ j).1) hu_dual_pair
      F_g ρ_Fg hρ_Fg hFg_sm hFg_hom hFg_jet' k one_pos hδ_F
  have hF'_near : Near F F' k ε := by
    have hF_sg := strongGauge_of_smoothNorm hF
    have hF'_sg := strongGauge_of_smoothNorm hF'
    refine hnear_F (fun x hx => hF_sg.smooth x (by intro h0; simp [h0] at hx))
      (fun x hx => hF'_sg.smooth x (by intro h0; simp [h0] at hx)) ?_
    intro x hx m hm
    rw [dist_comm]; exact hF'_close x hx m hm
  obtain ⟨H', hH', hdualF', hF'H', hH'F'⟩ := dual_pair_of_norm le_rfl hF'
  have hH'_sg : StrongGauge (H' : P → ℝ) := strongGauge_of_smoothNorm hH'
  have ⟨_, hdual_F'_eq⟩ := centered_dualBody_eq hF' hH' hdualF' hF'H'
  have hD'_fr : frontier (StrongGauge.body (H' : P → ℝ) 0) = frontier (dualBody F') := by
    rw [hdualF', frontier_closure_ball_eq hH']
    ext x; rw [frontier_body_iff hH'_sg 0 x]; simp
  have hdual_rec : ∀ j : Fin 3,
      GraphAt (frontier (dualBody F')) (X (j, true)) (b (j, true)) (g (j, true)) ∧
      ContDiffAt ℝ ω (H' : P → ℝ) (X (j, true)) ∧
      (∀ m : ℕ, iteratedFDeriv ℝ m (H' : P → ℝ) (X (j, true)) =
        iteratedFDeriv ℝ m (H : P → ℝ) (X (j, true))) := by
    intro j
    have hF'_sg : StrongGauge (F' : P → ℝ) := strongGauge_of_smoothNorm hF'
    have hg0 : g (j, true) 0 = 0 := by
      have h0 := hjet 0 (j, true) 0 le_rfl; simp only [iteratedDeriv_zero] at h0
      rw [← h0, (hg (j, true)).2.1]
    have h_eq_N : ∀ᶠ t in 𝓝 (0 : ℝ), (F' : P → ℝ) (N_dual j t) = 1 := by
      have heq_N0 : (F' : P → ℝ) =ᶠ[𝓝 (N_dual j 0)] F_g j :=
        eventuallyEq_of_hom_unit (hdual_germ j).2.1 (fun t ht x => hF'_sg.hom t ht x)
          (hFg_hom j) (hF'_eq j)
      have hcont : Tendsto (N_dual j) (𝓝 0) (𝓝 (N_dual j 0)) := (hdual_germ j).2.2.2.2.2.1.continuousAt.tendsto
      filter_upwards [hcont.eventually heq_N0, hFg_on j] with t h1 h2
      rw [h1]; exact h2
    have hgr0 := (graphAt_of_support_eq hg0 (hg_an (j, true)) hF'_sg h_eq_N
      (hdual_germ j).2.2.2.1 (hdual_germ j).2.2.2.2.2.2.1).2
    rw [hdual_F'_eq] at hgr0
    have ⟨hom, hj⟩ := analytic_dual_of_graphAt hD_dom hD_pos hD_0 (hD_fr.symm ▸ hg (j, true))
      (hg_an (j, true)) (fun m => hjet m (j, true) m le_rfl) hH'_sg hgr0
    rw [hcent_D, hdual_F_eq] at hj
    exact ⟨hD'_fr ▸ hgr0, by simpa using hom, fun m => by simpa using hj m⟩
  -- Step 4: chain `analytic_billiard_step` 3 times from `(X_r0, P_r0, V_r0)` and close the 3-cycle!
  let X_a (j : ℕ) (y : P) : P := ((billiard F Ω)^[j] (S y)).1
  let V_a (j : ℕ) (y : P) : P := ((billiard F Ω)^[j] (S y)).2
  let P_a (j : ℕ) (y : P) : P := momVector F (V_a j y)
  have hXa_sm (j : ℕ) (hj : j ≤ 3) : ContDiffAt ℝ ∞ (X_a j) 0 :=
    contDiffAt_fst.comp 0 (hfc.path j hj).1
  have hVa_sm (j : ℕ) (hj : j ≤ 3) : ContDiffAt ℝ ∞ (V_a j) 0 :=
    contDiffAt_snd.comp 0 (hfc.path j hj).1
  have hPa_sm (j : ℕ) (hj : j ≤ 3) : ContDiffAt ℝ ∞ (P_a j) 0 :=
    (mom_smooth hF (hfc.path j hj).2.self_of_nhds.2.1).comp (g := momVector F) (f := V_a j) 0 (hVa_sm j hj)
  have hstep_a_all (j : Fin 3) : ∀ᶠ y in 𝓝 (0 : P),
      Step F (StrongGauge.body μ_tab o) (X_a j.val y, V_a j.val y) (X_a (j.val + 1) y, V_a (j.val + 1) y) ∧
      P_a j.val y = momVector F (V_a j.val y) ∧ P_a (j.val + 1) y = momVector F (V_a (j.val + 1) y) := by
    rw [hbody_tab]
    obtain ⟨B, -, -, hB_both⟩ := step_smooth_near hF hΩ (regular_step hs_tri j.isLt)
    have hcont : Tendsto ((billiard F Ω)^[j.val] ∘ S) (𝓝 0) (𝓝 ((billiard F Ω)^[j.val] s)) :=
      (hfc.path j.val j.isLt.le).1.continuousAt.tendsto.mono_right (by simp [hfc.base])
    filter_upwards [(hfc.path j.val j.isLt.le).2, hcont.eventually hB_both] with y hout hBb
    have ⟨hst, heq⟩ := hBb hout
    dsimp only [Function.comp_apply] at hst heq
    refine ⟨?_, rfl, rfl⟩
    change Step F Ω ((billiard F Ω)^[j.val] (S y)) ((billiard F Ω)^[j.val + 1] (S y))
    rw [iterate_succ_apply', heq]
    exact hst
  -- Initial analytic coordinates `X_r0, P_r0, V_r0`!
  let X_r0 : P → P := fun y => arc (X (0, false)) (b (0, false)) (g (0, false)) (y 0)
  let P_r0 : P → P := fun y => arc (X (0, true)) (b (0, true)) (g (0, true)) (y 1)
  let V_r0 : P → P := fun y => momVector H' (P_r0 y)
  have hXr0_om : ContDiffAt ℝ ω X_r0 0 :=
    (contDiffAt_const.add ((contDiffAt_id.smul contDiffAt_const).add
      ((hg_an (0, false)).contDiffAt.smul contDiffAt_const))).comp
      (g := arc (X (0, false)) (b (0, false)) (g (0, false))) (f := EuclideanSpace.proj (0 : Fin 2))
      (0 : P) (EuclideanSpace.proj (0 : Fin 2) : P →L[ℝ] ℝ).contDiff.contDiffAt
  have hPr0_om : ContDiffAt ℝ ω P_r0 0 :=
    (contDiffAt_const.add ((contDiffAt_id.smul contDiffAt_const).add
      ((hg_an (0, true)).contDiffAt.smul contDiffAt_const))).comp
      (g := arc (X (0, true)) (b (0, true)) (g (0, true))) (f := EuclideanSpace.proj (1 : Fin 2))
      (0 : P) (EuclideanSpace.proj (1 : Fin 2) : P →L[ℝ] ℝ).contDiff.contDiffAt
  have hPr0_0 : P_r0 0 = X (0, true) := by
    have hg0 : g (0, true) 0 = 0 := by
      have h0 := hjet 0 (0, true) 0 le_rfl; simp only [iteratedDeriv_zero] at h0
      rw [← h0, (hg (0, true)).2.1]
    simp [P_r0, arc, hg0]
  have hXr0_0 : X_r0 0 = X (0, false) := by
    have hg0 : g (0, false) 0 = 0 := by
      have h0 := hjet 0 (0, false) 0 le_rfl; simp only [iteratedDeriv_zero] at h0
      rw [← h0, (hg (0, false)).2.1]
    simp [X_r0, arc, hg0]
  have hVr0_om : ContDiffAt ℝ ω V_r0 0 :=
    (InnerProductSpace.toDual ℝ P).symm.contDiff.contDiffAt.comp 0
      ((hPr0_0.symm ▸ (hdual_rec 0).2.1).fderiv_right (by simp) |>.comp 0 hPr0_om)
  have hXr0_on : ∀ᶠ y in 𝓝 (0 : P), μ_tab' (X_r0 y - o) = 1 := by
    have hcont : Tendsto X_r0 (𝓝 0) (𝓝 (X (0, false))) := by
      simpa [hXr0_0] using hXr0_om.continuousAt.tendsto
    filter_upwards [hcont.eventually (htab_rec 0).1.2.2.2] with y hy
    have hmem : X_r0 y ∈ frontier Ω' := by
      rw [hy]
      have ha := arc_axes (X (0, false)) (b (0, false)) (g (0, false)) (y 0)
      rw [← axis_apply, ← axis_apply]
      change param (X (0, false)) (!b (0, false)) (X_r0 y) =
        g (0, false) (param (X (0, false)) (b (0, false)) (X_r0 y))
      rw [ha.1, ha.2]
    exact (frontier_body_iff hμ_tab'_sg o _).mp hmem
  have hPr0_on : ∀ᶠ y in 𝓝 (0 : P), H' (P_r0 y) = 1 := by
    have hcont : Tendsto P_r0 (𝓝 0) (𝓝 (X (0, true))) := by
      simpa [hPr0_0] using hPr0_om.continuousAt.tendsto
    filter_upwards [hcont.eventually (hdual_rec 0).1.2.2.2] with y hy
    have hmem : P_r0 y ∈ frontier (StrongGauge.body (H' : P → ℝ) 0) := by
      rw [hD'_fr, hy]
      have ha := arc_axes (X (0, true)) (b (0, true)) (g (0, true)) (y 1)
      rw [← axis_apply, ← axis_apply]
      change param (X (0, true)) (!b (0, true)) (P_r0 y) =
        g (0, true) (param (X (0, true)) (b (0, true)) (P_r0 y))
      rw [ha.1, ha.2]
    simpa using (frontier_body_iff hH'_sg 0 _).mp hmem
  -- Jet match at `j = 0`:
  have hX0_jet : ∀ m : ℕ, iteratedFDeriv ℝ m X_r0 0 = iteratedFDeriv ℝ m (X_a 0) 0 := by
    have hev : X_a 0 =ᶠ[𝓝 (0 : P)] fun y => arc (X (0, false)) (b (0, false)) (f (0, false)) (y 0) :=
      (hfc.point_near hg (0, false)).mono fun y hy => by
        simpa [X_a, X, point, contact, parameters, along, atContact, arc] using hy.symm
    intro m
    let L0 : P →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)
    have hg_sm : ContDiffAt ℝ ∞ (g (0, false)) 0 := (hg_an (0, false)).contDiffAt
    have hf_sm : ContDiffAt ℝ ∞ (f (0, false)) 0 := (hg (0, false)).2.2.1.self_of_nhds
    have hvan_1d : V3.VanishThrough (fun t : ℝ => g (0, false) t - f (0, false) t) 0 m := by
      intro j _
      have hsub := iteratedFDeriv_sub_at j (hg_sm.of_le (by simp : (j : ℕ∞ω) ≤ ∞))
        (hf_sm.of_le (by simp : (j : ℕ∞ω) ≤ ∞))
      have heq_d : iteratedDeriv j (g (0, false)) 0 = iteratedDeriv j (f (0, false)) 0 :=
        (hjet j (0, false) j le_rfl).symm
      have heq_fd : iteratedFDeriv ℝ j (g (0, false)) 0 = iteratedFDeriv ℝ j (f (0, false)) 0 := by
        refine ContinuousMultilinearMap.ext fun v => ?_
        have hv : v = fun i => v i • (1 : ℝ) := funext fun i => by simp
        rw [hv, ContinuousMultilinearMap.map_smul_univ, ContinuousMultilinearMap.map_smul_univ,
          ← iteratedDeriv_eq_iteratedFDeriv, ← iteratedDeriv_eq_iteratedFDeriv, heq_d]
      change iteratedFDeriv ℝ j (g (0, false) - f (0, false)) 0 = 0
      rw [hsub, heq_fd, sub_self]
    have hvan_p : V3.VanishThrough (fun y : P => g (0, false) (y 0) - f (0, false) (y 0)) 0 m :=
      hvan_1d.comp (f := fun t : ℝ => g (0, false) t - f (0, false) t) (τ := L0)
        (hg_sm.sub hf_sm) L0.contDiff.contDiffAt
    have hvan_vec : V3.VanishThrough (fun y : P => X_r0 y - X_a 0 y) 0 m := by
      have hsc : V3.VanishThrough (fun y : P => (g (0, false) (y 0) - f (0, false) (y 0)) • basisVec (!b (0, false))) 0 m :=
        hvan_p.bilinear_left (B := ContinuousLinearMap.lsmul ℝ ℝ (E := P))
          ((hg_sm.sub hf_sm).comp (f := L0) (0 : P) L0.contDiff.contDiffAt) contDiffAt_const
      refine hsc.congr (hev.mono fun y hy => ?_)
      dsimp only; rw [hy]; dsimp only [X_r0, arc]; rw [sub_smul]; abel
    have hsub := iteratedFDeriv_sub_at m (hXr0_om.of_le (by simp : (m : ℕ∞ω) ≤ ω))
      ((hXa_sm 0 (by decide)).of_le (by simp : (m : ℕ∞ω) ≤ ∞))
    exact sub_eq_zero.mp (hsub.symm.trans (hvan_vec m le_rfl))
  have hP0_jet : ∀ m : ℕ, iteratedFDeriv ℝ m P_r0 0 = iteratedFDeriv ℝ m (P_a 0) 0 := by
    have hev : P_a 0 =ᶠ[𝓝 (0 : P)] fun y => arc (X (0, true)) (b (0, true)) (f (0, true)) (y 1) :=
      (hfc.point_near hg (0, true)).mono fun y hy => by
        simpa [P_a, V_a, X, point, contact, parameters, along, atContact, arc] using hy.symm
    intro m
    let L1 : P →L[ℝ] ℝ := EuclideanSpace.proj (1 : Fin 2)
    have hg_sm : ContDiffAt ℝ ∞ (g (0, true)) 0 := (hg_an (0, true)).contDiffAt
    have hf_sm : ContDiffAt ℝ ∞ (f (0, true)) 0 := (hg (0, true)).2.2.1.self_of_nhds
    have hvan_1d : V3.VanishThrough (fun t : ℝ => g (0, true) t - f (0, true) t) 0 m := by
      intro j _
      have hsub := iteratedFDeriv_sub_at j (hg_sm.of_le (by simp : (j : ℕ∞ω) ≤ ∞))
        (hf_sm.of_le (by simp : (j : ℕ∞ω) ≤ ∞))
      have heq_d : iteratedDeriv j (g (0, true)) 0 = iteratedDeriv j (f (0, true)) 0 :=
        (hjet j (0, true) j le_rfl).symm
      have heq_fd : iteratedFDeriv ℝ j (g (0, true)) 0 = iteratedFDeriv ℝ j (f (0, true)) 0 := by
        refine ContinuousMultilinearMap.ext fun v => ?_
        have hv : v = fun i => v i • (1 : ℝ) := funext fun i => by simp
        rw [hv, ContinuousMultilinearMap.map_smul_univ, ContinuousMultilinearMap.map_smul_univ,
          ← iteratedDeriv_eq_iteratedFDeriv, ← iteratedDeriv_eq_iteratedFDeriv, heq_d]
      change iteratedFDeriv ℝ j (g (0, true) - f (0, true)) 0 = 0
      rw [hsub, heq_fd, sub_self]
    have hvan_p : V3.VanishThrough (fun y : P => g (0, true) (y 1) - f (0, true) (y 1)) 0 m :=
      hvan_1d.comp (f := fun t : ℝ => g (0, true) t - f (0, true) t) (τ := L1)
        (hg_sm.sub hf_sm) L1.contDiff.contDiffAt
    have hvan_vec : V3.VanishThrough (fun y : P => P_r0 y - P_a 0 y) 0 m := by
      have hsc : V3.VanishThrough (fun y : P => (g (0, true) (y 1) - f (0, true) (y 1)) • basisVec (!b (0, true))) 0 m :=
        hvan_p.bilinear_left (B := ContinuousLinearMap.lsmul ℝ ℝ (E := P))
          ((hg_sm.sub hf_sm).comp (f := L1) (0 : P) L1.contDiff.contDiffAt) contDiffAt_const
      refine hsc.congr (hev.mono fun y hy => ?_)
      dsimp only; rw [hy]; dsimp only [P_r0, arc]; rw [sub_smul]; abel
    have hsub := iteratedFDeriv_sub_at m (hPr0_om.of_le (by simp : (m : ℕ∞ω) ≤ ω))
      ((hPa_sm 0 (by decide)).of_le (by simp : (m : ℕ∞ω) ≤ ∞))
    exact sub_eq_zero.mp (hsub.symm.trans (hvan_vec m le_rfl))
  have hV0_jet : ∀ m : ℕ, iteratedFDeriv ℝ m V_r0 0 = iteratedFDeriv ℝ m (V_a 0) 0 := by
    have hPa0_0 : P_a 0 0 = X (0, true) := by simp [P_a, V_a, X, atContact, hfc.base]
    have hP0_ne : X (0, true) ≠ 0 := by
      have hH1 : H (X (0, true)) = 1 := (hFH _ (hstep_s 0).1.2.1).1
      exact fun h0 => by rw [h0, hH_sg.zero] at hH1; norm_num at hH1
    have hVa0_mom : V_a 0 =ᶠ[𝓝 (0 : P)] fun y => momVector H (P_a 0 y) :=
      hfc.read.mono fun y hy => (Chord.momentum_inverse hF hH hFH hy.1.2.1).1.symm
    have hjm := jet_grad_match (hPr0_0.trans hPa0_0.symm)
      (hPr0_0.symm ▸ (hdual_rec 0).2.1.of_le (by simp))
      (hPr0_0.symm ▸ hH_sg.smooth _ hP0_ne) (hPr0_om.of_le (by simp)) (hPa_sm 0 (by decide))
      (fun k => by rw [hPr0_0]; exact (hdual_rec 0).2.2 k) hP0_jet
    intro m
    rw [(hVa0_mom.iteratedFDeriv ℝ m).eq_of_nhds]
    exact hjm m
  -- Chain `analytic_billiard_step` for bounces 0 → 1 → 2 → 3!
  have hXa_0_eq (j : Fin 3) : X_a j.val 0 = X (j, false) := by simp [X_a, X, atContact, hfc.base]
  have hPa_0_eq (j : Fin 3) : P_a j.val 0 = X (j, true) := by simp [P_a, V_a, X, atContact, hfc.base]
  have hXa0_0 : X_a 0 0 = X (0, false) := hXa_0_eq 0
  have hXa1_0 : X_a 1 0 = X (1, false) := hXa_0_eq 1
  have hXa2_0 : X_a 2 0 = X (2, false) := hXa_0_eq 2
  have hPa1_0 : P_a 1 0 = X (1, true) := hPa_0_eq 1
  have hPa2_0 : P_a 2 0 = X (2, true) := hPa_0_eq 2
  have hXa_3_eq : X_a 3 0 = X (0, false) := by
    change ((billiard F Ω)^[3] (S 0)).1 = X (0, false)
    rw [hfc.base, hs_tri.2.1]; rfl
  have hPa_3_eq : P_a 3 0 = X (0, true) := by
    change momVector F ((billiard F Ω)^[3] (S 0)).2 = X (0, true)
    rw [hfc.base, hs_tri.2.1]; rfl
  obtain ⟨X_r1, P_r1, V_r1, hXr1_om, hPr1_om, hVr1_om, hX1_jet, hP1_jet, hV1_jet,
      hXr1_on, hPr1_on, hVr1_mom, hst01⟩ :=
    analytic_billiard_step hF hF' hH hH' hFH hH'F' hμ_tab_sg hμ_tab'_sg
      hXr0_om hPr0_om hVr0_om (hXa_sm 0 (by decide)) (hPa_sm 0 (by decide)) (hVa_sm 0 (by decide))
      (hXa_sm 1 (by decide)) (hPa_sm 1 (by decide)) (hVa_sm 1 (by decide))
      hX0_jet hP0_jet hV0_jet
      (by rw [hXa1_0]; exact (htab_rec 1).2.1)
      (by rw [hXa1_0]; exact (htab_rec 1).2.2)
      (by rw [hPa1_0]; exact (hdual_rec 1).2.1)
      (by rw [hPa1_0]; exact (hdual_rec 1).2.2)
      hXr0_on hPr0_on (Eventually.of_forall fun _ => rfl) (hstep_a_all 0)
  obtain ⟨X_r2, P_r2, V_r2, hXr2_om, hPr2_om, hVr2_om, hX2_jet, hP2_jet, hV2_jet,
      hXr2_on, hPr2_on, hVr2_mom, hst12⟩ :=
    analytic_billiard_step hF hF' hH hH' hFH hH'F' hμ_tab_sg hμ_tab'_sg
      hXr1_om hPr1_om hVr1_om (hXa_sm 1 (by decide)) (hPa_sm 1 (by decide)) (hVa_sm 1 (by decide))
      (hXa_sm 2 (by decide)) (hPa_sm 2 (by decide)) (hVa_sm 2 (by decide))
      hX1_jet hP1_jet hV1_jet
      (by rw [hXa2_0]; exact (htab_rec 2).2.1)
      (by rw [hXa2_0]; exact (htab_rec 2).2.2)
      (by rw [hPa2_0]; exact (hdual_rec 2).2.1)
      (by rw [hPa2_0]; exact (hdual_rec 2).2.2)
      hXr1_on hPr1_on hVr1_mom (hstep_a_all 1)
  obtain ⟨X_r3, P_r3, V_r3, hXr3_om, hPr3_om, hVr3_om, hX3_jet, hP3_jet, hV3_jet,
      _, _, _, hst23⟩ :=
    analytic_billiard_step hF hF' hH hH' hFH hH'F' hμ_tab_sg hμ_tab'_sg
      hXr2_om hPr2_om hVr2_om (hXa_sm 2 (by decide)) (hPa_sm 2 (by decide)) (hVa_sm 2 (by decide))
      (hXa_sm 3 (by decide)) (hPa_sm 3 (by decide)) (hVa_sm 3 (by decide))
      hX2_jet hP2_jet hV2_jet
      (by rw [hXa_3_eq]; exact (htab_rec 0).2.1)
      (by rw [hXa_3_eq]; exact (htab_rec 0).2.2)
      (by rw [hPa_3_eq]; exact (hdual_rec 0).2.1)
      (by rw [hPa_3_eq]; exact (hdual_rec 0).2.2)
      hXr2_on hPr2_on hVr2_mom (hstep_a_all 2)
  -- By analyticity + `hfc.flat`, `(X_r3, V_r3) = (X_r0, V_r0)` near `0`!
  have hclose_X : X_r3 =ᶠ[𝓝 (0 : P)] X_r0 := by
    have hvan : ∀ m : ℕ, iteratedFDeriv ℝ m (fun y => X_r3 y - X_r0 y) 0 = 0 := by
      intro m
      have hflat_X : iteratedFDeriv ℝ m (fun y => X_a 3 y - X_a 0 y) 0 = 0 := by
        have h1 := (hfc.flat m).clm_comp (L := ContinuousLinearMap.fst ℝ P P)
          ((hfc.path 3 le_rfl).1.sub hfc.smooth) m le_rfl
        exact h1
      have hsub_a := iteratedFDeriv_sub_at m ((hXa_sm 3 le_rfl).of_le (by simp : (m : ℕ∞ω) ≤ ∞))
        ((hXa_sm 0 (by decide)).of_le (by simp : (m : ℕ∞ω) ≤ ∞))
      have heq_a : iteratedFDeriv ℝ m (X_a 3) 0 = iteratedFDeriv ℝ m (X_a 0) 0 :=
        sub_eq_zero.mp (hsub_a.symm.trans hflat_X)
      have hsub_r := iteratedFDeriv_sub_at m (hXr3_om.of_le (by simp : (m : ℕ∞ω) ≤ ω))
        (hXr0_om.of_le (by simp : (m : ℕ∞ω) ≤ ω))
      change iteratedFDeriv ℝ m (X_r3 - X_r0) 0 = 0
      rw [hsub_r, hX3_jet m, heq_a, ← hX0_jet m, sub_self]
    exact (AnalyticAt.eventuallyEq_zero_of_iteratedFDeriv (hXr3_om.sub hXr0_om).analyticAt hvan).mono
      fun y hy => sub_eq_zero.mp hy
  have hclose_V : V_r3 =ᶠ[𝓝 (0 : P)] V_r0 := by
    have hvan : ∀ m : ℕ, iteratedFDeriv ℝ m (fun y => V_r3 y - V_r0 y) 0 = 0 := by
      intro m
      have hflat_V : iteratedFDeriv ℝ m (fun y => V_a 3 y - V_a 0 y) 0 = 0 := by
        have h1 := (hfc.flat m).clm_comp (L := ContinuousLinearMap.snd ℝ P P)
          ((hfc.path 3 le_rfl).1.sub hfc.smooth) m le_rfl
        exact h1
      have hsub_a := iteratedFDeriv_sub_at m ((hVa_sm 3 le_rfl).of_le (by simp : (m : ℕ∞ω) ≤ ∞))
        ((hVa_sm 0 (by decide)).of_le (by simp : (m : ℕ∞ω) ≤ ∞))
      have heq_a : iteratedFDeriv ℝ m (V_a 3) 0 = iteratedFDeriv ℝ m (V_a 0) 0 :=
        sub_eq_zero.mp (hsub_a.symm.trans hflat_V)
      have hsub_r := iteratedFDeriv_sub_at m (hVr3_om.of_le (by simp : (m : ℕ∞ω) ≤ ω))
        (hVr0_om.of_le (by simp : (m : ℕ∞ω) ≤ ω))
      change iteratedFDeriv ℝ m (V_r3 - V_r0) 0 = 0
      rw [hsub_r, hV3_jet m, heq_a, ← hV0_jet m, sub_self]
    exact (AnalyticAt.eventuallyEq_zero_of_iteratedFDeriv (hVr3_om.sub hVr0_om).analyticAt hvan).mono
      fun y hy => sub_eq_zero.mp hy
  -- Every `(X_r0 y, V_r0 y)` near `0` is in `triangles F' Ω'`!
  have h0_eq : ∀ {p q : P → P}, (∀ m, iteratedFDeriv ℝ m p 0 = iteratedFDeriv ℝ m q 0) → p 0 = q 0 :=
    fun hj => by simpa [iteratedFDeriv_zero_apply] using congrArg (fun M => M Fin.elim0) (hj 0)
  have htri_ev : ∀ᶠ y in 𝓝 (0 : P), (X_r0 y, V_r0 y) ∈ triangles F' Ω' := by
    have hne1 : ∀ᶠ y in 𝓝 (0 : P), (X_r1 y, V_r1 y) ≠ (X_r0 y, V_r0 y) := by
      have hc : ContinuousAt (fun y => X_r1 y - X_r0 y) 0 := hXr1_om.continuousAt.sub hXr0_om.continuousAt
      have hne0 : X_r1 0 - X_r0 0 ≠ 0 := by
        rw [h0_eq hX1_jet, h0_eq hX0_jet, hXa1_0, hXa0_0]
        exact sub_ne_zero.mpr (hX_pair (by decide))
      exact (hc.eventually (eventually_ne_nhds hne0)).mono fun y hy hEq =>
        hy (sub_eq_zero.mpr (congrArg Prod.fst hEq))
    have hne2 : ∀ᶠ y in 𝓝 (0 : P), (X_r2 y, V_r2 y) ≠ (X_r0 y, V_r0 y) := by
      have hc : ContinuousAt (fun y => X_r2 y - X_r0 y) 0 := hXr2_om.continuousAt.sub hXr0_om.continuousAt
      have hne0 : X_r2 0 - X_r0 0 ≠ 0 := by
        rw [h0_eq hX2_jet, h0_eq hX0_jet, hXa2_0, hXa0_0]
        exact sub_ne_zero.mpr (hX_pair (by decide))
      exact (hc.eventually (eventually_ne_nhds hne0)).mono fun y hy hEq =>
        hy (sub_eq_zero.mpr (congrArg Prod.fst hEq))
    filter_upwards [hst01, hst12, hst23, hclose_X, hclose_V, hne1, hne2] with
      y h01 h12 h23 hcX hcV h10 h20
    have hb1 : billiard F' Ω' (X_r0 y, V_r0 y) = (X_r1 y, V_r1 y) := h01.map_eq hF' hΩ'_dom.1.2.2.1
    have hb2 : (billiard F' Ω')^[2] (X_r0 y, V_r0 y) = (X_r2 y, V_r2 y) := by
      rw [iterate_succ_apply', iterate_one, hb1]; exact h12.map_eq hF' hΩ'_dom.1.2.2.1
    have hb3 : (billiard F' Ω')^[3] (X_r0 y, V_r0 y) = (X_r0 y, V_r0 y) := by
      rw [iterate_succ_apply', hb2, ← hcX, ← hcV]; exact h23.map_eq hF' hΩ'_dom.1.2.2.1
    refine ⟨by decide, hb3, ?_, fun i hi => ?_⟩
    · have hper : IsPeriodicPt (billiard F' Ω') 3 (X_r0 y, V_r0 y) := hb3
      refine (hper.minimalPeriod_le (by decide)).eq_of_not_lt fun hlt => ?_
      have hmp_pos : 0 < minimalPeriod (billiard F' Ω') (X_r0 y, V_r0 y) := hper.minimalPeriod_pos (by decide)
      have hmp_eq : (billiard F' Ω')^[minimalPeriod (billiard F' Ω') (X_r0 y, V_r0 y)] (X_r0 y, V_r0 y) =
          (X_r0 y, V_r0 y) := iterate_minimalPeriod
      interval_cases hmp : minimalPeriod (billiard F' Ω') (X_r0 y, V_r0 y)
      · rw [iterate_one, hb1] at hmp_eq; exact h10 hmp_eq
      · rw [hb2] at hmp_eq; exact h20 hmp_eq
    · interval_cases i
      · exact ⟨_, h01, fun _ hu => h01.unique hF' hΩ'_dom.1.2.2.1 hu |>.symm⟩
      · rw [iterate_one, hb1]; exact ⟨_, h12, fun _ hu => h12.unique hF' hΩ'_dom.1.2.2.1 hu |>.symm⟩
      · rw [hb2]; exact ⟨_, h23, fun _ hu => h23.unique hF' hΩ'_dom.1.2.2.1 hu |>.symm⟩
  -- Verify `s = (X_r0 0, V_r0 0)`, `atContact F' Ω' s = X`, and `LocalGraphs F' Ω' s b g`!
  have hs_eq0 : (X_r0 0, V_r0 0) = s := Prod.ext (by rw [h0_eq hX0_jet]; simp [X_a, hfc.base])
    (by rw [h0_eq hV0_jet]; simp [V_a, hfc.base])
  have hs_tri' : s ∈ triangles F' Ω' := hs_eq0 ▸ htri_ev.self_of_nhds
  have hat_eq : atContact F' Ω' s = X := by
    have hb1 : billiard F' Ω' s = (billiard F Ω)^[1] s := by
      conv_lhs => rw [← hs_eq0]
      rw [hst01.self_of_nhds.map_eq hF' hΩ'_dom.1.2.2.1]
      exact Prod.ext (by rw [h0_eq hX1_jet]; simp [X_a, hfc.base])
        (by rw [h0_eq hV1_jet]; simp [V_a, hfc.base])
    have hb2 : (billiard F' Ω')^[2] s = (billiard F Ω)^[2] s := by
      have h10 : (X_r1 0, V_r1 0) = (billiard F Ω)^[1] s := Prod.ext
        (by rw [h0_eq hX1_jet]; simp [X_a, hfc.base]) (by rw [h0_eq hV1_jet]; simp [V_a, hfc.base])
      rw [iterate_succ_apply', iterate_one, hb1, ← h10, hst12.self_of_nhds.map_eq hF' hΩ'_dom.1.2.2.1]
      exact Prod.ext (by rw [h0_eq hX2_jet]; simp [X_a, hfc.base])
        (by rw [h0_eq hV2_jet]; simp [V_a, hfc.base])
    have hmom_s (j : Fin 3) : momVector F' ((billiard F' Ω')^[j.val] s).2 = X (j, true) := by
      have hPj_eq : P_r0 0 = X (0, true) ∧ P_r1 0 = X (1, true) ∧ P_r2 0 = X (2, true) :=
        ⟨hPr0_0, by rw [h0_eq hP1_jet]; exact hPa_0_eq 1, by rw [h0_eq hP2_jet]; exact hPa_0_eq 2⟩
      fin_cases j
      · change momVector F' s.2 = X (0, true)
        rw [← hs_eq0]; dsimp only [V_r0]
        change (InnerProductSpace.toDual ℝ P).symm (momentum F' (momVector H' (P_r0 0))) = X (0, true)
        rw [(hH'F' _ hPr0_on.self_of_nhds).2]; exact ((InnerProductSpace.toDual ℝ P).symm_apply_apply _).trans hPj_eq.1
      · change momVector F' (billiard F' Ω' s).2 = X (1, true)
        have hV1_eq : (billiard F' Ω' s).2 = V_r1 0 := by
          rw [← hs_eq0, hst01.self_of_nhds.map_eq hF' hΩ'_dom.1.2.2.1]
        rw [hV1_eq, hVr1_mom.self_of_nhds]
        change (InnerProductSpace.toDual ℝ P).symm (momentum F' (momVector H' (P_r1 0))) = X (1, true)
        rw [(hH'F' _ hPr1_on.self_of_nhds).2]; exact ((InnerProductSpace.toDual ℝ P).symm_apply_apply _).trans hPj_eq.2.1
      · change momVector F' ((billiard F' Ω')^[2] s).2 = X (2, true)
        have hV2_eq : ((billiard F' Ω')^[2] s).2 = V_r2 0 := by
          rw [iterate_succ_apply', iterate_one, ← hs_eq0, hst01.self_of_nhds.map_eq hF' hΩ'_dom.1.2.2.1,
            hst12.self_of_nhds.map_eq hF' hΩ'_dom.1.2.2.1]
        rw [hV2_eq, hVr2_mom.self_of_nhds]
        change (InnerProductSpace.toDual ℝ P).symm (momentum F' (momVector H' (P_r2 0))) = X (2, true)
        rw [(hH'F' _ hPr2_on.self_of_nhds).2]; exact ((InnerProductSpace.toDual ℝ P).symm_apply_apply _).trans hPj_eq.2.2
    funext ⟨j, k⟩
    cases k with
    | false =>
      fin_cases j
      · rfl
      · simpa [atContact, X] using congrArg Prod.fst hb1
      · simpa [atContact, X] using congrArg Prod.fst hb2
    | true => exact hmom_s j
  have hlg' : LocalGraphs F' Ω' s b g := by
    intro ⟨j, k⟩
    rw [hat_eq]
    cases k with
    | false => exact (htab_rec j).1
    | true => exact (hdual_rec j).1
  -- Construct the open neighborhood `U` of `s` inside `triangles F' Ω'` via `readPair` + `writePair`!
  obtain ⟨δ_per, hδ_per, hball_per⟩ := Metric.mem_nhds_iff.mp htri_ev
  have hs_out' : s ∈ outgoing F' Ω' := RegularOrbit.mem_outgoing hs_tri'
  have hread_inv : ∀ᶠ t in 𝓝 s, t ∈ outgoing F' Ω' →
      (X_r0 (readPair X b F' t), V_r0 (readPair X b F' t)) = t := by
    have hc_mom : ContinuousAt (fun t : State 2 => momVector F' t.2) s :=
      ((mom_smooth hF' hs_out'.2.1).comp (g := momVector F') (f := Prod.snd) s contDiffAt_snd).continuousAt
    have hmom_s0 : momVector F' s.2 = X (0, true) := by
      have := congrArg (fun fn => fn (0, true)) hat_eq; simpa [atContact] using this
    have h0 := (htab_rec 0).1.localArc
    have h1 : ∀ᶠ y in 𝓝 (momVector F' s.2),
        y ∈ frontier (dualBody F') → LocalArc (frontier (dualBody F')) (X (0, true)) (b (0, true)) (g (0, true)) y := by
      rw [hmom_s0]; exact (hdual_rec 0).1.localArc
    filter_upwards [continuousAt_fst.eventually h0, hc_mom.eventually h1] with t ht0 ht1 hout
    have hX_at : X_r0 (readPair X b F' t) = t.1 := (ht0 hout.1).atPoint
    have hP_at : P_r0 (readPair X b F' t) = momVector F' t.2 := by
      have hp_fr : momVector F' t.2 ∈ frontier (dualBody F') := by
        rw [← hD'_fr]; exact hH'_sg.frontier_of_val (by simpa using (hF'H' _ hout.2.1).1)
      exact (ht1 hp_fr).atPoint
    have hV_at : V_r0 (readPair X b F' t) = t.2 := by
      dsimp only [V_r0]; rw [hP_at]
      exact (Chord.momentum_inverse hF' hH' hF'H' hout.2.1).1
    exact Prod.ext hX_at hV_at
  obtain ⟨δ_s, hδ_s, hball_s⟩ := Metric.mem_nhds_iff.mp hread_inv
  let W_open : Set (State 2) :=
    Metric.ball s δ_s ∩ {t : State 2 | t.2 ≠ 0 ∧ readPair X b F' t ∈ Metric.ball (0 : P) δ_per}
  have hW_open : IsOpen W_open := by
    refine Metric.isOpen_ball.inter ?_
    rw [isOpen_iff_mem_nhds]
    rintro ⟨x, v⟩ ⟨hv_ne, hr_mem⟩
    have hc_read : ContinuousAt (readPair X b F') (x, v) := by
      have h1 : ContinuousAt (fun t : State 2 => param (X (0, false)) (b (0, false)) t.1) (x, v) :=
        ((param_smooth _ _).continuous.comp continuous_fst).continuousAt
      have h2 : ContinuousAt (fun t : State 2 => param (X (0, true)) (b (0, true)) (momVector F' t.2)) (x, v) :=
        (param_smooth _ _).continuous.continuousAt.comp
          ((Chord.mom_smooth hF' hv_ne).continuousAt.comp (f := Prod.snd) continuousAt_snd)
      have hc : ContinuousAt (fun t : State 2 => WithLp.toLp 2
          ![param (X (0, false)) (b (0, false)) t.1,
            param (X (0, true)) (b (0, true)) (momVector F' t.2)]) (x, v) := by
        refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).continuousAt.comp ?_
        rw [continuousAt_pi]; intro i; fin_cases i
        · exact h1
        · exact h2
      exact hc
    exact Filter.inter_mem (continuousAt_snd.eventually (eventually_ne_nhds hv_ne))
      (hc_read.eventually (Metric.isOpen_ball.mem_nhds hr_mem))
  let U : Set (State 2) := W_open ∩ outgoing F' Ω'
  have hs_W : s ∈ W_open := by
    refine ⟨Metric.mem_ball_self hδ_s, unit_ne_zero hs_out'.2.1, ?_⟩
    have hr0 : readPair X b F' s = 0 := by
      ext i; fin_cases i
      · simp [readPair, X, atContact, param]
      · have hmom_s0 : momVector F' s.2 = X (0, true) := by
          have := congrArg (fun fn => fn (0, true)) hat_eq
          simpa [atContact] using this
        simp [readPair, hmom_s0, param]
    rw [hr0]; exact Metric.mem_ball_self hδ_per
  have hs_U : s ∈ U := ⟨hs_W, hs_out'⟩
  have hFam : Family F' Ω' 3 U := by
    refine ⟨⟨s, hs_U⟩, ⟨W_open, hW_open, rfl⟩, ?_⟩
    rintro t ⟨⟨ht_s, _, ht_r⟩, ht_out⟩
    have hEq := hball_s ht_s ht_out
    rw [← hEq]
    exact hball_per ht_r
  exact ⟨F', hF', hF'_near, Ω', hΩ'_dom, hΩ'_pos, hΩ'_near, U, hFam, s, hs_U, b, g, hlg', hg_an⟩

end Main

end MinkowskiBilliard.V4
