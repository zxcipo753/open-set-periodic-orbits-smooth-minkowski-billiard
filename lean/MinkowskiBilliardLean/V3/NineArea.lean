module

public import MinkowskiBilliardLean.V3.NineJacobian
public import MinkowskiBilliardLean.V3.ExistenceSpec
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

@[expose] public section
noncomputable section
open Set Filter Topology Function MeasureTheory
open scoped ContDiff
namespace MinkowskiBilliard.Nine.Wide

open ConvexDraft (square)

theorem integral_xy_square :
    ∫ u in square, ConvexDraft.a * x u * y u = 4 * ConvexDraft.a * (1 / 50 : ℝ) ^ 2 := by
  have hcont_xy : Continuous (fun u : Param => ConvexDraft.a * x u * y u) := by
    have hx : Continuous x := (continuous_const.add continuous_snd).add continuous_fst
    have hy : Continuous y := (continuous_const.add continuous_snd).sub continuous_fst
    exact (continuous_const.mul hx).mul hy
  have hint : IntegrableOn (fun u : Param => ConvexDraft.a * x u * y u) square volume :=
    (hcont_xy.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
  rw [ConvexDraft.square, Measure.volume_eq_prod, setIntegral_prod _ (by rwa [← Measure.volume_eq_prod])]
  have hinner (t : ℝ) :
      ∫ z in Ioo (-(1/50:ℝ)) (1/50), ConvexDraft.a * x (t, z) * y (t, z) =
        ConvexDraft.a * (2/50 * (1 - t^2) + 2 / 3 * (1/50)^3) := by
    rw [setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le (by norm_num)]
    have hfun : (fun z => ConvexDraft.a * x (t, z) * y (t, z)) =
        fun z => ConvexDraft.a * ((1 - t^2) + 2 * z + z^2) := by
      funext z; unfold x y; ring
    rw [hfun]
    let F : ℝ → ℝ := fun z => ConvexDraft.a * ((1 - t^2) * z + z^2 + z^3 / 3)
    have hderiv : ∀ z ∈ uIcc (-(1/50:ℝ)) (1/50),
        HasDerivAt F (ConvexDraft.a * ((1 - t^2) + 2 * z + z^2)) z := by
      intro z _
      have hz := hasDerivAt_id' z
      convert ((((hz.const_mul (1 - t^2)).fun_add (hz.pow 2)).fun_add
        ((hz.pow 3).div_const 3)).const_mul ConvexDraft.a) using 1
      ring
    have hcont : Continuous (fun z : ℝ => ConvexDraft.a * ((1 - t^2) + 2 * z + z^2)) :=
      continuous_const.mul ((continuous_const.add (continuous_const.mul continuous_id)).add
        (continuous_id.pow 2))
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable _ _)]
    dsimp only [F]
    ring
  simp_rw [hinner]
  rw [setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le (by norm_num)]
  let G : ℝ → ℝ := fun t =>
    ConvexDraft.a * (2/50 * (t - t^3 / 3) + 2/3 * (1/50)^3 * t)
  have hderiv : ∀ t ∈ uIcc (-(1/50:ℝ)) (1/50),
      HasDerivAt G (ConvexDraft.a * (2/50 * (1 - t^2) + 2/3 * (1/50)^3)) t := by
    intro t _
    have ht := hasDerivAt_id' t
    convert ((((ht.fun_sub ((ht.pow 3).div_const 3)).const_mul (2/50)).fun_add
      (ht.const_mul (2/3 * (1/50)^3))).const_mul ConvexDraft.a) using 1
    ring
  have hcont : Continuous (fun t : ℝ => ConvexDraft.a * (2/50 * (1 - t^2) + 2/3 * (1/50)^3)) :=
    continuous_const.mul ((continuous_const.mul (continuous_const.sub (continuous_id.pow 2))).add
      continuous_const)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable _ _)]
  dsimp only [G]
  ring

theorem area_branch {F : Gauge 2} (hF : SmoothNorm F) (he : MatchesSquare F) (i : Idx) :
    ConvexDraft.area F γ perimeterL (branch F i) = 4 * ConvexDraft.a * (1 / 50 : ℝ) ^ 2 := by
  change volume.real (coords F (branch F i)) = _
  rw [coords_branch hF he i]
  have hvol : ∫ _ in chartPair i i '' square, (1 : ℝ) ∂volume =
      volume.real (chartPair i i '' square) := by
    rw [setIntegral_const, smul_eq_mul, mul_one]
  rw [← hvol, Measure.volume_eq_prod]
  rw [integral_image_eq_integral_abs_det_fderiv_smul (volume.prod volume) sq_open.measurableSet
    (fun a ha => ((pair_smooth ha i i).differentiableAt (by simp)).hasFDerivAt.hasFDerivWithinAt)
    (pair_inj hF he i) (fun _ => (1 : ℝ))]
  rw [← Measure.volume_eq_prod]
  have hcongr : EqOn (fun a => |(fderiv ℝ (chartPair i i) a).det| • (1 : ℝ))
      (fun a => ConvexDraft.a * x a * y a) square := by
    intro a ha
    dsimp only
    rw [smul_eq_mul, mul_one, abs_of_pos (det_pos ha i), det_formula ha i]
  rw [setIntegral_congr_fun sq_open.measurableSet hcongr, integral_xy_square]

theorem branches_disjoint {F : Gauge 2} :
    Pairwise (fun i j => Disjoint (branch F i) (branch F j)) := by
  intro i j hij
  rw [disjoint_left]
  rintro _ ⟨a, ha, rfl⟩ ⟨d, hd, h⟩
  have hp : pos i a = pos j d := (congrArg Prod.fst h).symm
  exact disjoint_left.mp (disjoint_patches hij) (pos_mem ha i) (hp ▸ pos_mem hd j)

theorem coords_disjoint {F : Gauge 2} :
    Pairwise (fun i j => Disjoint (coords F (branch F i)) (coords F (branch F j))) := by
  intro i j hij
  rw [disjoint_left]
  rintro p ⟨_, v, ⟨a, ha, h₁⟩, _⟩ ⟨_, w, ⟨d, hd, h₂⟩, _⟩
  have hp : pos i a = pos j d := (congrArg Prod.fst h₁).trans (congrArg Prod.fst h₂).symm
  exact disjoint_left.mp (disjoint_patches hij) (pos_mem ha i) (hp ▸ pos_mem hd j)

theorem coords_union {F : Gauge 2} :
    coords F (⋃ i : Idx, branch F i) = ⋃ i : Idx, coords F (branch F i) := by
  ext p
  simp only [coords, mem_ofPred_eq, mem_iUnion]
  constructor
  · rintro ⟨hs, v, ⟨i, hi⟩, hm⟩
    exact ⟨i, hs, v, hi, hm⟩
  · rintro ⟨i, hs, v, hi, hm⟩
    exact ⟨hs, v, ⟨i, hi⟩, hm⟩

theorem coords_outgoing_subset {F : Gauge 2} (hF : SmoothNorm F) (hc : Controlled F) :
    coords F (outgoing F Ω) ⊆ Ico 0 perimeterL ×ˢ Icc (-1.01 : ℝ) 1.01 := by
  rintro p ⟨hs, v, hv, hm⟩
  refine ⟨hs, abs_le.mp ?_⟩
  rw [hm]
  have hne := unit_ne_zero hv.2.1
  have h1 : momentum F v (deriv γ p.1) ≤ 1.01 := by
    calc momentum F v (deriv γ p.1) ≤ F (deriv γ p.1) := hF.support hne _
      _ ≤ 1.01 * ‖deriv γ p.1‖ := hc _
      _ = 1.01 := by rw [γ_unit, mul_one]
  have h2 : -(momentum F v (deriv γ p.1)) ≤ 1.01 := by
    rw [← map_neg]
    calc momentum F v (-deriv γ p.1) ≤ F (-deriv γ p.1) := hF.support hne _
      _ = F (deriv γ p.1) := hF.2.1 _
      _ ≤ 1.01 * ‖deriv γ p.1‖ := hc _
      _ = 1.01 := by rw [γ_unit, mul_one]
  exact abs_le.mpr ⟨by linarith, h1⟩

theorem rect_volume_ne_top :
    volume (Ico (0 : ℝ) perimeterL ×ˢ Icc (-1.01 : ℝ) 1.01) ≠ ⊤ := by
  rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ico, Real.volume_Icc]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top

theorem rect_volume_real :
    volume.real (Ico (0 : ℝ) perimeterL ×ˢ Icc (-1.01 : ℝ) 1.01) = 2.02 * perimeterL := by
  rw [measureReal_def, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ico, Real.volume_Icc,
    sub_zero, ENNReal.toReal_mul, ENNReal.toReal_ofReal length_pos.le,
    ENNReal.toReal_ofReal (by norm_num)]
  ring

theorem total_bounds {F : Gauge 2} (hF : SmoothNorm F) (hc : Controlled F) (he : MatchesSquare F) :
    4 * ConvexDraft.a * (1 / 50 : ℝ) ^ 2 ≤ ConvexDraft.area F γ perimeterL (outgoing F Ω) ∧
      ConvexDraft.area F γ perimeterL (outgoing F Ω) ≤ 21.21 := by
  have hsub1 : coords F (branch F 0) ⊆ coords F (outgoing F Ω) := by
    rintro p ⟨hs, v, ⟨a, ha, hst⟩, hm⟩
    exact ⟨hs, v, hst ▸ state_out hF he ha 0, hm⟩
  have hsub2 := coords_outgoing_subset hF hc
  have hne : volume (coords F (outgoing F Ω)) ≠ ⊤ :=
    ne_top_of_le_ne_top rect_volume_ne_top (measure_mono hsub2)
  constructor
  · rw [← area_branch hF he 0]
    exact measureReal_mono hsub1 hne
  · calc ConvexDraft.area F γ perimeterL (outgoing F Ω)
        ≤ volume.real (Ico 0 perimeterL ×ˢ Icc (-1.01 : ℝ) 1.01) :=
          measureReal_mono hsub2 rect_volume_ne_top
      _ = 2.02 * perimeterL := rect_volume_real
      _ ≤ 21.21 := by linarith [perimeter_bound]

theorem area_union {F : Gauge 2} (hF : SmoothNorm F) (hc : Controlled F) (he : MatchesSquare F) :
    ConvexDraft.area F γ perimeterL (⋃ i : Idx, branch F i) =
      9 * (4 * ConvexDraft.a * (1 / 50 : ℝ) ^ 2) := by
  change volume.real (coords F (⋃ i : Idx, branch F i)) = _
  rw [coords_union]
  have hmeas (i : Idx) : MeasurableSet (coords F (branch F i)) := by
    rw [coords_branch hF he i]
    exact (image_open i).measurableSet
  have hfin (i : Idx) : volume (coords F (branch F i)) ≠ ⊤ := by
    have hsub : coords F (branch F i) ⊆ coords F (outgoing F Ω) := by
      rintro p ⟨hs, v, ⟨a, ha, hst⟩, hm⟩
      exact ⟨hs, v, hst ▸ state_out hF he ha i, hm⟩
    exact ne_top_of_le_ne_top rect_volume_ne_top (measure_mono (hsub.trans (coords_outgoing_subset hF hc)))
  rw [measureReal_iUnion_fintype coords_disjoint hmeas hfin]
  have hterm (i : Idx) : volume.real (coords F (branch F i)) = 4 * ConvexDraft.a * (1 / 50 : ℝ) ^ 2 :=
    area_branch hF he i
  simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]

theorem a_lower : 1.1368 < ConvexDraft.a := by
  rw [const_eq]
  have hb := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 0.342) b_box.1.le 2
  have hg := mul_le_mul hb W_box.1.le (by norm_num) (sq_nonneg _)
  linarith

theorem theorem_2i : V3.Theorem2i := by
  obtain ⟨F, hF, hc, he⟩ := realization
  refine ⟨F, hF, Ω, table_convex, branch F 0, nonagon hF he, square_realized hF he,
    γ, perimeterL, arcLength, ?_⟩
  dsimp only
  have himg (i : Idx) : (billiard F Ω)^[i.val] '' branch F 0 = branch F i := image_eq hF he i
  have hunion : (⋃ i : Idx, (billiard F Ω)^[i.val] '' branch F 0) = ⋃ i : Idx, branch F i := by
    simp_rw [himg]
  have hbr := area_branch hF he 0
  have htot := total_bounds hF hc he
  have hpos : 0 < ConvexDraft.area F γ perimeterL (outgoing F Ω) := by
    linarith [a_bound, htot.1]
  refine ⟨?_, hpos, hbr, ?_, ?_, ?_⟩
  · intro i j hij
    rw [himg i, himg j]
    exact branches_disjoint hij
  · rw [hbr]; exact a_bound
  · rw [hbr, lt_div_iff₀ hpos]
    linarith [a_lower, htot.2]
  · rw [hunion, area_union hF hc he, lt_div_iff₀ hpos]
    linarith [a_lower, htot.2]

end MinkowskiBilliard.Nine.Wide

namespace MinkowskiBilliard.V3

theorem theorem_2i : Theorem2i := Nine.Wide.theorem_2i

end MinkowskiBilliard.V3
