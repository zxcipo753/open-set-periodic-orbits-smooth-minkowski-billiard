module

public import MinkowskiBilliardLean.V3.PlaneRound

/-! Convexity controls the sign of the differentiated jump at a moving contact. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff RealInnerProductSpace
namespace MinkowskiBilliard.V3.Triangle.Regular



open Tilt

theorem support_second {f g : ℝ → ℝ} {b : ℝ}
    (hf : ∀ᶠ t in 𝓝 0, HasDerivAt f (g t) t) (hm : ∀ᶠ t in 𝓝 0, f t ≤ f 0)
    (h0 : g 0 = 0) (hg : HasDerivAt g b 0) : b ≤ 0 := by
  by_contra! h
  have hh := (hasDerivAt_iff_tendsto_slope_zero.mp hg).eventually (lt_mem_nhds h)
  have he : ∀ᶠ t in 𝓝 (0:ℝ), 0 < t → 0 < g t := by
    filter_upwards [eventually_nhdsWithin_iff.mp hh] with t ht hp
    have hu := ht (show t ∈ ({0} : Set ℝ)ᶜ from hp.ne')
    simp only [zero_add,h0,sub_zero,smul_eq_mul] at hu
    exact pos_of_mul_pos_right hu (inv_nonneg.mpr hp.le)
  obtain ⟨δ,hδ,ht⟩ := Metric.eventually_nhds_iff.mp (hf.and (hm.and he))
  let x := δ/2
  have hx : 0 < x := by unfold x; positivity
  have hx' : x < δ := by unfold x;linarith
  have hu (y : ℝ) (hy : y ∈ Icc 0 x) : dist y 0 < δ := by
    rw [Real.dist_eq,sub_zero,abs_of_nonneg hy.1];exact hy.2.trans_lt hx'
  obtain ⟨y,hy,hg'⟩ := exists_hasDerivAt_eq_slope f g hx
    (fun t ht' => (ht (hu t ht')).1.continuousAt.continuousWithinAt)
    (fun t ht' => (ht (hu t (Ioo_subset_Icc_self ht'))).1)
  have hp := (ht (hu y (Ioo_subset_Icc_self hy))).2.2 hy.1
  rw [hg',sub_zero] at hp
  exact hp.not_ge (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr
    (ht (hu x ⟨hx.le,le_rfl⟩)).2.1) hx.le)

variable {d : ℕ} {Ω : Set (V d)} {F : Gauge d} {a b : State d}

theorem support_rate (hF : SmoothNorm F) (hΩ : Domain Ω) (ha : Step F Ω a b)
    (W : Wall Ω b.1) {γ : ℝ → U d} (hs : ContDiffAt ℝ ∞ γ 0) (h0 : γ 0 = 0)
    {J : ℝ → Cov d} (hj : DifferentiableAt ℝ J 0)
    (he : J 0 = momentum F a.2 - momentum F b.2)
    (h : ∀ w, Flat (fun s => J s (tangentField W w (γ s)))) :
    0 ≤ deriv J 0 (deriv (W.pt ∘ γ) 0) := by
  obtain ⟨g,hg,t,ht,ht'⟩ := Polar.jump_normal (ContinuousLinearEquiv.refl ℝ _) hF ha
  rw [Polar.jump,map_sub,Polar.loc,Polar.loc,ContinuousLinearEquiv.apply_symm_apply,
    ContinuousLinearEquiv.apply_symm_apply,← he] at ht'
  have hm := Polar.normal_max hΩ ha.2.1.1 hg ht ht'
  have hw : ContDiffAt ℝ ∞ W.pt (γ 0) := by rw [h0];exact W.smooth.self_of_nhds.1
  have hl := (hw.fderiv_right (by simp)).comp 0 hs
  have hd : ContDiffAt ℝ ∞ (deriv γ) 0 := (hs.fderiv_right (by simp)).clm_apply (contDiffAt_const (c := (1:ℝ)))
  let v := fun s => fderiv ℝ W.pt (γ s) (deriv γ s)
  have hv : DifferentiableAt ℝ v 0 := (hl.clm_apply hd).differentiableAt (by simp)
  have hflat : Flat (fun t => J t (v t)) :=
    varying_tangent hj (hl.differentiableAt (by simp)) (hd.differentiableAt (by simp)) h
  obtain ⟨hz,hr⟩ := flat_pair hj.hasDerivAt hv.hasDerivAt hflat
  have hc := hs.continuousAt.tendsto
  rw [h0] at hc
  have hv' : ∀ᶠ t in 𝓝 0, HasDerivAt (W.pt ∘ γ) (v t) t := by
    filter_upwards [hc.eventually W.smooth,(hs.of_le (by simp : (1:ℕ∞ω) ≤ ∞)).eventually
      (by simp)] with y hy hy'
    exact (hy.1.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt _
      (hy'.differentiableAt (by simp)).hasDerivAt
  have hu : J 0 (deriv v 0) ≤ 0 := by
    apply support_second (f := J 0 ∘ (W.pt ∘ γ)) (g := J 0 ∘ v) _ _ hz
      ((J 0).hasFDerivAt.comp_hasDerivAt 0 hv.hasDerivAt)
    · exact hv'.mono fun y hy => (J 0).hasFDerivAt.comp_hasDerivAt _ hy
    filter_upwards [hc.eventually W.smooth] with y hy
    simp only [comp_apply,h0,W.base]
    exact hm _ hy.2.1
  rw [hv'.self_of_nhds.deriv]
  linarith

end MinkowskiBilliard.V3.Triangle.Regular
