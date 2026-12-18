module

public import MinkowskiBilliardLean.V3.RigiditySpec
public import Mathlib.MeasureTheory.Covering.DensityTheorem
public import Mathlib.Analysis.Analytic.IteratedFDeriv
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! Lebesgue density points, vanishing of all iterated derivatives of smooth functions
at density points, and uniqueness of real analytic germs from their Taylor series.
Used in both `V4.Theorem4` (Section 15) and `V4.Theorem5` / `V4.Corollary2` (Section 14). -/

@[expose] public section
noncomputable section
open Set Filter Topology Function MeasureTheory Metric
open scoped ContDiff ENNReal
namespace MinkowskiBilliard.V4

section Density

/-- `x` is a Lebesgue density point of `S ⊆ E` with respect to `μ`. -/
def IsDensityPoint {E : Type*} [PseudoMetricSpace E] [MeasurableSpace E]
    (μ : Measure E) (S : Set E) (x : E) : Prop :=
  Tendsto (fun r : ℝ => μ (S ∩ closedBall x r) / μ (closedBall x r)) (𝓝[>] 0) (𝓝 1)

theorem ae_isDensityPoint {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [Measure.IsAddHaarMeasure μ] (S : Set E) :
    ∀ᵐ x ∂μ.restrict S, IsDensityPoint μ S x := by
  have h := IsUnifLocDoublingMeasure.ae_tendsto_measure_inter_div (μ := μ) S 1
  filter_upwards [h] with x hx
  apply hx (fun _ : ℝ => x) id tendsto_id
  filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
  simp [mem_closedBall, hr.le]

theorem measure_diff_density_eq_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [Measure.IsAddHaarMeasure μ] (S : Set E) :
    μ (S \ {x | IsDensityPoint μ S x}) = 0 := by
  let A : Set E := {x | ¬ IsDensityPoint μ S x}
  have h : μ.restrict S A = 0 := ae_isDensityPoint μ S
  let T := toMeasurable (μ.restrict S) A
  have hTm : MeasurableSet T := measurableSet_toMeasurable (μ.restrict S) A
  have hsub : S \ {x | IsDensityPoint μ S x} ⊆ T ∩ S := fun x ⟨hxS, hxn⟩ =>
    ⟨subset_toMeasurable (μ.restrict S) A hxn, hxS⟩
  have hT0 : μ (T ∩ S) = 0 := by
    rw [← Measure.restrict_apply hTm, measure_toMeasurable, h]
  exact measure_mono_null hsub hT0

theorem exists_density_point {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [Measure.IsAddHaarMeasure μ] {S : Set E} (hS : μ S ≠ 0) :
    ∃ x ∈ S, IsDensityPoint μ S x := by
  by_contra! hall
  have hsub : S ⊆ S \ {x | IsDensityPoint μ S x} := fun x hx => ⟨hx, hall x hx⟩
  exact hS (measure_mono_null hsub (measure_diff_density_eq_zero μ S))

theorem IsDensityPoint.mono_null {E : Type*} [PseudoMetricSpace E] [MeasurableSpace E]
    {μ : Measure E} {S T : Set E} {x : E}
    (hx : IsDensityPoint μ S x) (hTS : T ⊆ S) (hnull : μ (S \ T) = 0) :
    IsDensityPoint μ T x := by
  have heq (r : ℝ) : μ (T ∩ closedBall x r) = μ (S ∩ closedBall x r) := by
    apply le_antisymm (measure_mono (inter_subset_inter_left _ hTS))
    have h1 : S ∩ closedBall x r ⊆ (T ∩ closedBall x r) ∪ (S \ T) := by
      rintro y ⟨hyS, hyB⟩
      by_cases hyT : y ∈ T
      · exact Or.inl ⟨hyT, hyB⟩
      · exact Or.inr ⟨hyS, hyT⟩
    calc μ (S ∩ closedBall x r)
        ≤ μ ((T ∩ closedBall x r) ∪ (S \ T)) := measure_mono h1
      _ ≤ μ (T ∩ closedBall x r) + μ (S \ T) := measure_union_le _ _
      _ = μ (T ∩ closedBall x r) := by rw [hnull, add_zero]
  simpa only [IsDensityPoint, heq] using hx

theorem IsDensityPoint.inter_nhds {E : Type*} [PseudoMetricSpace E] [MeasurableSpace E]
    {μ : Measure E} {S U : Set E} {x : E}
    (hx : IsDensityPoint μ S x) (hU : U ∈ 𝓝 x) :
    IsDensityPoint μ (S ∩ U) x := by
  obtain ⟨r₀, hr₀, hball⟩ := Metric.mem_nhds_iff.mp hU
  refine hx.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hr₀] with r hr
  have hsub : closedBall x r ⊆ U := (closedBall_subset_ball hr.2).trans hball
  have heq : S ∩ U ∩ closedBall x r = S ∩ closedBall x r := by
    ext y; simp only [mem_inter_iff]
    exact ⟨fun ⟨⟨a, _⟩, c⟩ => ⟨a, c⟩, fun ⟨a, c⟩ => ⟨⟨a, hsub c⟩, c⟩⟩
  rw [heq]

theorem IsDensityPoint.mem_closure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [Measure.IsAddHaarMeasure μ]
    {S : Set E} {x : E} (hx : IsDensityPoint μ S x) :
    x ∈ closure S := by
  rw [Metric.mem_closure_iff]
  intro ε hε
  have hpos : ∀ᶠ r in 𝓝[>] (0 : ℝ), (0 : ℝ≥0∞) < μ (S ∩ closedBall x r) / μ (closedBall x r) :=
    hx.eventually (lt_mem_nhds zero_lt_one)
  obtain ⟨r, hgt, hr⟩ := (hpos.and (Ioo_mem_nhdsGT hε)).exists
  have hne : (S ∩ closedBall x r).Nonempty := by
    by_contra hempty
    rw [not_nonempty_iff_eq_empty.mp hempty, measure_empty, ENNReal.zero_div] at hgt
    exact lt_irrefl _ hgt
  obtain ⟨y, hyS, hyB⟩ := hne
  exact ⟨y, hyS, by rw [dist_comm]; exact lt_of_le_of_lt (mem_closedBall.mp hyB) hr.2⟩

theorem IsDensityPoint.apply_eq_zero {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F]
    {μ : Measure E} [Measure.IsAddHaarMeasure μ]
    {S : Set E} {x : E} {f : E → F} (hx : IsDensityPoint μ S x)
    (hc : ContinuousAt f x) (h0 : ∀ᶠ y in 𝓝 x, y ∈ S → f y = 0) :
    f x = 0 := by
  by_contra hne
  have hV : ∀ᶠ y in 𝓝 x, (y ∈ S → f y = 0) ∧ f y ≠ 0 := h0.and (hc.eventually_ne hne)
  obtain ⟨U, hsub, hUo, hxU⟩ := _root_.mem_nhds_iff.mp hV
  have hcl : x ∈ closure (S ∩ U) := (hx.inter_nhds (hUo.mem_nhds hxU)).mem_closure
  obtain ⟨y, hy, _⟩ := Metric.mem_closure_iff.mp hcl 1 one_pos
  exact (hsub hy.2).2 ((hsub hy.2).1 hy.1)

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem IsDensityPoint.fderiv_eq_zero {μ : Measure E} [Measure.IsAddHaarMeasure μ]
    {S : Set E} {x : E} {f : E → F} (hx : IsDensityPoint μ S x)
    (hd : DifferentiableAt ℝ f x) (h0 : ∀ᶠ y in 𝓝 x, y ∈ S → f y = 0) :
    fderiv ℝ f x = 0 := by
  by_contra hne
  have hfx : f x = 0 := hx.apply_eq_zero hd.continuousAt h0
  obtain ⟨v₀, hv₀⟩ : ∃ v₀ : E, fderiv ℝ f x v₀ ≠ 0 := by
    by_contra! hall; exact hne (ContinuousLinearMap.ext hall)
  have hv₀_ne : v₀ ≠ 0 := fun h => hv₀ (by simp [h])
  let v : E := ‖v₀‖⁻¹ • v₀
  have hv_norm : ‖v‖ = 1 := by
    simp [v, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv₀_ne)]
  let L := fderiv ℝ f x
  let c : ℝ := ‖L v‖
  have hc_pos : 0 < c := by
    dsimp [c, L, v]
    rw [map_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]
    exact mul_pos (inv_pos.mpr (norm_pos_iff.mpr hv₀_ne)) (norm_pos_iff.mpr hv₀)
  have hcont : ContinuousAt (fun w => ‖L w‖) v := (L.continuous.norm).continuousAt
  obtain ⟨ε₀, hε₀, hLball⟩ := Metric.mem_nhds_iff.mp
    (hcont.eventually (lt_mem_nhds (half_lt_self hc_pos)))
  let ε : ℝ := min (ε₀ / 2) (1 / 2)
  have hε_pos : 0 < ε := lt_min (half_pos hε₀) (by norm_num)
  have hε_lt : ε < ε₀ := (min_le_left _ _).trans_lt (half_lt_self hε₀)
  have hLw : ∀ w ∈ closedBall v ε, c / 2 ≤ ‖L w‖ := fun w hw =>
    le_of_lt (hLball ((closedBall_subset_ball hε_lt) hw))
  have ho := (hd.hasFDerivAt.isLittleO).bound (show 0 < c / (4 * (1 + ε)) by positivity)
  rw [Filter.eventually_iff] at ho
  obtain ⟨U, hUsub, hUo, hxU⟩ := _root_.mem_nhds_iff.mp (Filter.inter_mem h0 ho)
  obtain ⟨R, hR_pos, hRball⟩ := Metric.mem_nhds_iff.mp (hUo.mem_nhds hxU)
  let α : ℝ := (ε / (1 + ε)) ^ Module.finrank ℝ E
  have hα_pos : 0 < α := pow_pos (div_pos hε_pos (by linarith)) _
  have hα_lt : α < 1 := pow_lt_one₀ (by positivity) ((div_lt_one (by linarith)).mpr (by linarith))
    (by exact (Module.finrank_pos (R := ℝ) (M := E)).ne')
  have hbound : ∀ᶠ r in 𝓝[>] (0 : ℝ),
      μ (S ∩ closedBall x ((1 + ε) * r)) / μ (closedBall x ((1 + ε) * r)) ≤
        ENNReal.ofReal (1 - α) := by
    filter_upwards [Ioo_mem_nhdsGT (div_pos hR_pos (show 0 < 1 + ε by linarith))] with r hr
    have hr_pos : 0 < r := hr.1
    have hrad_lt : (1 + ε) * r < R := (lt_div_iff₀' (show 0 < 1 + ε by linarith)).mp hr.2
    have hBsub : closedBall (x + r • v) (ε * r) ⊆ closedBall x ((1 + ε) * r) := by
      intro y hy
      rw [mem_closedBall] at hy ⊢
      calc dist y x ≤ dist y (x + r • v) + dist (x + r • v) x := dist_triangle _ _ _
        _ ≤ ε * r + ‖r • v‖ := by gcongr; simp [dist_eq_norm]
        _ = (1 + ε) * r := by
            rw [norm_smul, Real.norm_of_nonneg hr_pos.le, hv_norm]; ring
    have hdisj : Disjoint (S ∩ closedBall x ((1 + ε) * r)) (closedBall (x + r • v) (ε * r)) := by
      rw [Set.disjoint_left]
      intro y hyS hyB
      have hyU : y ∈ U := hRball ((closedBall_subset_ball hrad_lt) (hBsub hyB))
      have hfy0 : f y = 0 := (hUsub hyU).1 hyS.1
      have hrem : ‖f y - f x - L (y - x)‖ ≤ c / (4 * (1 + ε)) * ‖y - x‖ := (hUsub hyU).2
      rw [hfy0, hfx, sub_zero, zero_sub, norm_neg] at hrem
      let w : E := r⁻¹ • (y - x)
      have hw_mem : w ∈ closedBall v ε := by
        rw [mem_closedBall, dist_eq_norm]
        have heq : w - v = r⁻¹ • (y - (x + r • v)) := by
          simp only [w, smul_sub, sub_add_eq_sub_sub, smul_smul, inv_mul_cancel₀ hr_pos.ne', one_smul]
        rw [heq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr_pos.le)]
        have h1 : ‖y - (x + r • v)‖ ≤ ε * r := by simpa [dist_eq_norm] using mem_closedBall.mp hyB
        calc r⁻¹ * ‖y - (x + r • v)‖ ≤ r⁻¹ * (ε * r) := by gcongr
          _ = ε := by field_simp [hr_pos.ne']
      have hyx_eq : y - x = r • w := by
        simp [w, smul_smul, mul_inv_cancel₀ hr_pos.ne']
      have hL_ge : r * (c / 2) ≤ ‖L (y - x)‖ := by
        rw [hyx_eq, map_smul, norm_smul, Real.norm_of_nonneg hr_pos.le]
        exact mul_le_mul_of_nonneg_left (hLw w hw_mem) hr_pos.le
      have hyx_le : ‖y - x‖ ≤ (1 + ε) * r := by
        simpa [dist_eq_norm] using mem_closedBall.mp (hBsub hyB)
      have hrem2 : ‖L (y - x)‖ ≤ r * (c / 4) := by
        calc ‖L (y - x)‖ ≤ c / (4 * (1 + ε)) * ‖y - x‖ := hrem
          _ ≤ c / (4 * (1 + ε)) * ((1 + ε) * r) := by gcongr
          _ = r * (c / 4) := by field_simp [show (1 + ε) ≠ 0 by linarith]
      nlinarith
    have hsub_diff : S ∩ closedBall x ((1 + ε) * r) ⊆
        closedBall x ((1 + ε) * r) \ closedBall (x + r • v) (ε * r) :=
      subset_sdiff.mpr ⟨inter_subset_right, hdisj⟩
    have hvol_unit_pos : 0 < μ (ball (0 : E) 1) := (Measure.IsOpenPosMeasure.open_pos _ isOpen_ball
      (Metric.nonempty_ball.mpr zero_lt_one)).bot_lt
    have hbig : μ (closedBall x ((1 + ε) * r)) =
        ENNReal.ofReal (((1 + ε) * r) ^ Module.finrank ℝ E) * μ (ball (0 : E) 1) :=
      μ.addHaar_closedBall x (by positivity)
    have hsmall : μ (closedBall (x + r • v) (ε * r)) =
        ENNReal.ofReal ((ε * r) ^ Module.finrank ℝ E) * μ (ball (0 : E) 1) :=
      μ.addHaar_closedBall (x + r • v) (by positivity)
    have hsmall_fin : μ (closedBall (x + r • v) (ε * r)) ≠ ⊤ := measure_closedBall_lt_top.ne
    have hbig_ne0 : μ (closedBall x ((1 + ε) * r)) ≠ 0 := by
      rw [hbig]
      exact mul_ne_zero (ENNReal.ofReal_pos.mpr (pow_pos (by positivity) _)).ne' hvol_unit_pos.ne'
    have hbig_fin : μ (closedBall x ((1 + ε) * r)) ≠ ⊤ := measure_closedBall_lt_top.ne
    have hmeas_le : μ (S ∩ closedBall x ((1 + ε) * r)) ≤
        μ (closedBall x ((1 + ε) * r)) - μ (closedBall (x + r • v) (ε * r)) := by
      calc μ (S ∩ closedBall x ((1 + ε) * r))
          ≤ μ (closedBall x ((1 + ε) * r) \ closedBall (x + r • v) (ε * r)) :=
            measure_mono hsub_diff
        _ = μ (closedBall x ((1 + ε) * r)) - μ (closedBall (x + r • v) (ε * r)) :=
            measure_sdiff hBsub measurableSet_closedBall.nullMeasurableSet hsmall_fin
    have hratio : μ (closedBall (x + r • v) (ε * r)) =
        ENNReal.ofReal α * μ (closedBall x ((1 + ε) * r)) := by
      rw [hsmall, hbig, ← mul_assoc, ← ENNReal.ofReal_mul hα_pos.le]
      congr 2
      dsimp [α]
      rw [← mul_pow]
      congr 1
      field_simp [show (1 + ε) ≠ 0 by linarith]
    have hdiff_eq : μ (closedBall x ((1 + ε) * r)) - μ (closedBall (x + r • v) (ε * r)) =
        ENNReal.ofReal (1 - α) * μ (closedBall x ((1 + ε) * r)) := by
      rw [hratio]
      have h1 : ENNReal.ofReal (1 - α) * μ (closedBall x ((1 + ε) * r)) +
          ENNReal.ofReal α * μ (closedBall x ((1 + ε) * r)) =
          μ (closedBall x ((1 + ε) * r)) := by
        rw [← add_mul, ← ENNReal.ofReal_add (by linarith) hα_pos.le]
        simp
      exact ENNReal.sub_eq_of_eq_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hbig_fin) h1.symm
    calc μ (S ∩ closedBall x ((1 + ε) * r)) / μ (closedBall x ((1 + ε) * r))
        ≤ (ENNReal.ofReal (1 - α) * μ (closedBall x ((1 + ε) * r))) /
            μ (closedBall x ((1 + ε) * r)) := by
          gcongr; exact hmeas_le.trans_eq hdiff_eq
      _ = ENNReal.ofReal (1 - α) := ENNReal.mul_div_cancel_right hbig_ne0 hbig_fin
  have htend : Tendsto (fun r : ℝ =>
      μ (S ∩ closedBall x ((1 + ε) * r)) / μ (closedBall x ((1 + ε) * r))) (𝓝[>] 0) (𝓝 1) := by
    have hscale : Tendsto (fun r : ℝ => (1 + ε) * r) (𝓝[>] 0) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · simpa using ((continuous_const_mul (1 + ε)).tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
        exact mul_pos (by linarith) hr
    exact hx.comp hscale
  have hle1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (1 - α) :=
    le_of_tendsto htend hbound
  have hlt1 : ENNReal.ofReal (1 - α) < 1 := by
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr (by linarith)
  exact hlt1.not_ge hle1

/-- At a Lebesgue density point of `S`, every iterated Fréchet derivative of order `k` of a
`C^k` function vanishing on `S` is zero. -/
theorem IsDensityPoint.iteratedFDeriv_eq_zero_of_contDiffAt {μ : Measure E} [Measure.IsAddHaarMeasure μ] :
    ∀ (k : ℕ) {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
      {S : Set E} {x : E} {f : E → F},
      IsDensityPoint μ S x → ContDiffAt ℝ (k : ℕ∞ω) f x →
      (∀ᶠ y in 𝓝 x, y ∈ S → f y = 0) →
      iteratedFDeriv ℝ k f x = 0
  | 0, F, _, _, S, x, f, hx, hf, h0 => by
    ext m
    rw [iteratedFDeriv_zero_apply]
    exact hx.apply_eq_zero hf.continuousAt h0
  | k + 1, F, _, _, S, x, f, hx, hf, h0 => by
    have hne : ((k + 1 : ℕ) : ℕ∞ω) ≠ (∞ : ℕ∞ω) := by simp
    obtain ⟨U₁, hU₁sub, hU₁o, hxU₁⟩ := _root_.mem_nhds_iff.mp (hf.eventually hne)
    obtain ⟨U₂, hU₂sub, hU₂o, hxU₂⟩ := _root_.mem_nhds_iff.mp h0
    let U := U₁ ∩ U₂
    have hUo : IsOpen U := hU₁o.inter hU₂o
    have hxU : x ∈ U := ⟨hxU₁, hxU₂⟩
    let S₀ := S ∩ U
    let S₁ := {y ∈ S₀ | IsDensityPoint μ S₀ y}
    have hxS₀ : IsDensityPoint μ S₀ x := hx.inter_nhds (hUo.mem_nhds hxU)
    have hdiff_eq : S₀ \ S₁ = S₀ \ {y | IsDensityPoint μ S₀ y} := by
      ext y; simp [S₁]
    have hxS₁ : IsDensityPoint μ S₁ x :=
      hxS₀.mono_null (fun _ hy => hy.1) (hdiff_eq ▸ measure_diff_density_eq_zero μ S₀)
    have hfd0 : ∀ᶠ y in 𝓝 x, y ∈ S₁ → fderiv ℝ f y = 0 := by
      filter_upwards [hUo.mem_nhds hxU] with y hyU hyS₁
      have hcf : ContDiffAt ℝ ((k + 1 : ℕ) : ℕ∞ω) f y := hU₁sub hyU.1
      have hdy : DifferentiableAt ℝ f y := hcf.differentiableAt (by positivity)
      refine hyS₁.2.fderiv_eq_zero hdy ?_
      filter_upwards [hUo.mem_nhds hyU] with z hzU hzS₀
      exact hU₂sub hzU.2 hzS₀.1
    have hfd_cd : ContDiffAt ℝ (k : ℕ∞ω) (fderiv ℝ f) x :=
      hf.fderiv_right (by norm_cast)
    have ih := IsDensityPoint.iteratedFDeriv_eq_zero_of_contDiffAt (μ := μ) k hxS₁ hfd_cd hfd0
    ext m
    rw [iteratedFDeriv_succ_eq_comp_right, comp_apply, ih]
    simp

theorem IsDensityPoint.iteratedFDeriv_eq_zero {μ : Measure E} [Measure.IsAddHaarMeasure μ]
    {S : Set E} {x : E} {f : E → F} (hx : IsDensityPoint μ S x)
    (hf : ContDiffAt ℝ ∞ f x) (h0 : ∀ᶠ y in 𝓝 x, y ∈ S → f y = 0) (k : ℕ) :
    iteratedFDeriv ℝ k f x = 0 :=
  hx.iteratedFDeriv_eq_zero_of_contDiffAt k (hf.of_le (by simp)) h0

theorem iteratedFDeriv_sub_at {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f g : E → F} {x : E} :
    ∀ (k : ℕ), ContDiffAt ℝ (k : ℕ∞ω) f x → ContDiffAt ℝ (k : ℕ∞ω) g x →
      iteratedFDeriv ℝ k (f - g) x = iteratedFDeriv ℝ k f x - iteratedFDeriv ℝ k g x
  | 0, _, _ => by ext m; simp [iteratedFDeriv_zero_apply]
  | k + 1, hf, hg => by
    have hne : ((k + 1 : ℕ) : ℕ∞ω) ≠ (∞ : ℕ∞ω) := by simp
    have hfe : fderiv ℝ (f - g) =ᶠ[𝓝 x] fderiv ℝ f - fderiv ℝ g := by
      filter_upwards [hf.eventually hne, hg.eventually hne] with y hfy hgy
      exact fderiv_sub (hfy.differentiableAt (by positivity)) (hgy.differentiableAt (by positivity))
    have hfd_f : ContDiffAt ℝ (k : ℕ∞ω) (fderiv ℝ f) x := hf.fderiv_right (by norm_cast)
    have hfd_g : ContDiffAt ℝ (k : ℕ∞ω) (fderiv ℝ g) x := hg.fderiv_right (by norm_cast)
    ext m
    rw [iteratedFDeriv_succ_eq_comp_right, iteratedFDeriv_succ_eq_comp_right,
      iteratedFDeriv_succ_eq_comp_right]
    simp only [comp_apply, sub_apply]
    rw [(hfe.iteratedFDeriv ℝ k).eq_of_nhds, iteratedFDeriv_sub_at (f := fderiv ℝ f) (g := fderiv ℝ g) k hfd_f hfd_g]
    simp

theorem IsDensityPoint.iteratedFDeriv_eq {μ : Measure E} [Measure.IsAddHaarMeasure μ]
    {S : Set E} {x : E} {f g : E → F} (hx : IsDensityPoint μ S x)
    (hf : ContDiffAt ℝ ∞ f x) (hg : ContDiffAt ℝ ∞ g x)
    (heq : ∀ᶠ y in 𝓝 x, y ∈ S → f y = g y) (k : ℕ) :
    iteratedFDeriv ℝ k f x = iteratedFDeriv ℝ k g x := by
  have h0 : iteratedFDeriv ℝ k (f - g) x = 0 :=
    hx.iteratedFDeriv_eq_zero (hf.sub hg) (heq.mono fun y hy hS => sub_eq_zero.mpr (hy hS)) k
  have hsub := iteratedFDeriv_sub_at k (hf.of_le (by simp)) (hg.of_le (by simp))
  exact sub_eq_zero.mp (hsub.symm.trans h0)

end Density

section AnalyticTaylor

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- A real analytic function all of whose iterated Fréchet derivatives vanish at `x`
vanishes identically on a neighborhood of `x`. -/
theorem AnalyticAt.eventuallyEq_zero_of_iteratedFDeriv {f : E → F} {x : E}
    (hf : AnalyticAt ℝ f x) (h0 : ∀ k, iteratedFDeriv ℝ k f x = 0) :
    f =ᶠ[𝓝 x] 0 := by
  obtain ⟨p, r, hp⟩ := hf
  have hp0 : ∀ n (v : E), p n (fun _ => v) = 0 := by
    intro n v
    have hsum := hp.iteratedFDeriv_eq_sum_of_completeSpace (n := n) (fun _ => v)
    rw [h0 n] at hsum
    simp only [zero_apply, Finset.sum_const, Finset.card_univ,
      Fintype.card_perm, Fintype.card_fin] at hsum
    have hsmul : ((n.factorial : ℕ) : ℝ) • p n (fun _ => v) = 0 := by
      simpa [Nat.cast_smul_eq_nsmul] using hsum.symm
    exact (smul_eq_zero.mp hsmul).resolve_left (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))
  filter_upwards [Metric.eball_mem_nhds x hp.r_pos] with y hy
  have hy' : y - x ∈ Metric.eball (0 : E) r := by
    simpa [Metric.mem_eball, edist_eq_enorm_sub] using hy
  have hhas := hp.hasSum hy'
  rw [add_sub_cancel] at hhas
  have hzero : HasSum (fun n => p n (fun _ => y - x)) 0 := by
    simpa only [hp0] using hasSum_zero
  exact hhas.unique hzero

theorem AnalyticAt.eventuallyEq_of_iteratedFDeriv {f g : E → F} {x : E}
    (hf : AnalyticAt ℝ f x) (hg : AnalyticAt ℝ g x)
    (h : ∀ k, iteratedFDeriv ℝ k f x = iteratedFDeriv ℝ k g x) :
    f =ᶠ[𝓝 x] g := by
  have h0 : (f - g) =ᶠ[𝓝 x] 0 :=
    AnalyticAt.eventuallyEq_zero_of_iteratedFDeriv (hf.sub hg) fun k => by
      rw [iteratedFDeriv_sub_at k ((hf.contDiffAt (n := ∞)).of_le (by simp))
        ((hg.contDiffAt (n := ∞)).of_le (by simp)), h k, sub_self]
  exact h0.mono fun y hy => sub_eq_zero.mp hy

end AnalyticTaylor

section CollisionDensity

open V3

/-- Any set with positive collision measure admits a regular chart and a Lebesgue density
point inside that chart. -/
theorem exists_chart_density_point {d : ℕ} (hd : 2 ≤ d) {F : Gauge d} {Ω : Set (V d)}
    {S : Set (State d)} (hS : ¬ CollisionNull F Ω S) :
    ∃ D φ, Chart F Ω D φ ∧ ∃ x ∈ D ∩ φ ⁻¹' S,
      IsDensityPoint (volume : Measure (Parameters d)) (D ∩ φ ⁻¹' S) x := by
  unfold CollisionNull at hS
  push Not at hS
  obtain ⟨D, φ, hC, hpos⟩ := hS
  have : Nonempty (Fin (2 * (d - 1))) := ⟨⟨0, by omega⟩⟩
  obtain ⟨x, hx, hdens⟩ := exists_density_point (volume : Measure (Parameters d)) hpos
  exact ⟨D, φ, hC, x, hx, hdens⟩

end CollisionDensity

end MinkowskiBilliard.V4
