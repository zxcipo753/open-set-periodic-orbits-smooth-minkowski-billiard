module

public import Mathlib.Analysis.Calculus.Deriv.Mul
public import MinkowskiBilliardLean.V3.AnalyticPaths

/-! A solution of an analytic autonomous ODE is analytic. Apply the inverse function
theorem to the integral equation for the paths s ↦ f(ts) - f(0) on the unit interval. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function MeasureTheory
namespace MinkowskiBilliard.V3.AnalyticODE

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

theorem fixed {K : E → E} (hk : AnalyticAt ℝ K 0) {w : ℝ → E}
    (hw : Tendsto w (𝓝 0) (𝓝 0)) (he : ∀ᶠ t in 𝓝 0, w t = t • K (w t)) :
    AnalyticAt ℝ w 0 := by
  let H := fun p : ℝ × E => K p.2 - K 0
  let T := fun p : ℝ × E => (p.1,p.2 - p.1 • H p)
  let I := ContinuousLinearEquiv.refl ℝ (ℝ × E)
  have hh : AnalyticAt ℝ H 0 := (hk.comp (f := Prod.snd) analyticAt_snd).sub analyticAt_const
  have ha : AnalyticAt ℝ T 0 :=
    analyticAt_fst.prod (analyticAt_snd.sub (analyticAt_fst.smul hh))
  have hd : HasFDerivAt T I.toContinuousLinearMap 0 := by
    have ht := (hasFDerivAt_fst (𝕜 := ℝ)).prodMk
      (hasFDerivAt_snd.sub (hasFDerivAt_fst.smul hh.differentiableAt.hasFDerivAt))
    convert ht using 1
    ext v <;> simp [I,H]
  have ht : HasStrictFDerivAt T I.toContinuousLinearMap 0 := hd.fderiv ▸ ha.hasStrictFDerivAt
  let R := ht.toOpenPartialHomeomorph T
  have h0 : (0 : ℝ × E) ∈ R.source := ht.mem_toOpenPartialHomeomorph_source
  obtain ⟨p,hp⟩ := ha
  have hi : AnalyticAt ℝ R.symm (R 0) := by
    apply (R.hasFPowerSeriesAt_symm h0 hp (i := I) _).analyticAt
    exact (continuousMultilinearCurryFin1 ℝ (ℝ × E) (ℝ × E)).eq_symm_apply.mpr
      (hp.hasFDerivAt.unique hd)
  have hz : R 0 = ((0 : ℝ), (0 : ℝ) • K 0) := by
    change T 0 = _
    simp [T]
  rw [hz] at hi
  have hv := hi.comp (f := fun t : ℝ => (t,t • K 0))
    (analyticAt_id.prod (analyticAt_id.smul analyticAt_const))
  apply (analyticAt_snd.comp hv).congr
  have hm : Tendsto (fun t : ℝ => (t,w t)) (𝓝 0) (𝓝 (0 : ℝ × E)) :=
    tendsto_id.prodMk_nhds hw
  filter_upwards [hm.eventually (R.open_source.eventually_mem h0),he] with t h h'
  have hr : (t,t • K 0) = R (t,w t) := by
    change _ = T _
    simp only [T,H,smul_sub]
    rw [← h',sub_sub_cancel]
  exact congrArg Prod.snd ((congrArg R.symm hr).trans (R.left_inv h))

theorem uniform {p : ℝ → Prop} (h : ∀ᶠ x in 𝓝 0, p x) :
    ∀ᶠ t in 𝓝 (0 : ℝ), ∀ s : unitInterval, p (t*s.val) := by
  obtain ⟨δ,hδ,hd⟩ := Metric.mem_nhds_iff.mp h
  filter_upwards [Metric.ball_mem_nhds 0 hδ] with t ht s
  apply hd
  rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_mul,abs_of_nonneg s.property.1]
  exact lt_of_le_of_lt (mul_le_of_le_one_right (abs_nonneg _) s.property.2)
    (by simpa [Metric.mem_ball,Real.dist_eq] using ht)

omit [CompleteSpace E] [NormedSpace ℝ E] in
theorem paths {f : ℝ → E} (hc : ∀ᶠ x in 𝓝 0, ContinuousAt f x) :
    ∃ w : ℝ → Path E, Tendsto w (𝓝 0) (𝓝 0) ∧
      ∀ᶠ t in 𝓝 0, ∀ s : unitInterval, w t s = f (t*s.val) - f 0 := by
  classical
  let u := fun (t : ℝ) (s : unitInterval) => f (t*s.val) - f 0
  let w : ℝ → Path E := fun t => if h : Continuous (u t) then ⟨u t,h⟩ else 0
  have he : ∀ᶠ t in 𝓝 0, ∀ s, w t s = u t s := by
    filter_upwards [uniform hc] with t ht
    have h : Continuous (u t) := continuous_iff_continuousAt.mpr fun s =>
      ((ht s).comp (f := fun s : unitInterval => t*s.val) (by fun_prop)).sub continuousAt_const
    simp [w,h]
  refine ⟨w,Metric.tendsto_nhds.mpr ?_,he⟩
  intro ε hε
  have hl := hc.self_of_nhds.eventually (Metric.ball_mem_nhds (f 0) (half_pos hε))
  filter_upwards [uniform hl,he] with t ht he'
  rw [dist_zero_right]
  apply lt_of_le_of_lt _ (half_lt_self hε)
  apply (ContinuousMap.norm_le _ (half_pos hε).le).mpr
  intro s
  rw [he' s]
  simpa [u,dist_eq_norm] using (show dist (f (t*s.val)) (f 0) < ε/2 from ht s).le


theorem solution {F : E → E} {f : ℝ → E} (h : AnalyticAt ℝ F (f 0))
    (hd : ∀ᶠ t in 𝓝 0, HasDerivAt f (F (f t)) t) : AnalyticAt ℝ f 0 := by
  obtain ⟨G,hG,he⟩ := superposition h
  obtain ⟨w,hw,hu⟩ := paths (hd.mono fun _ h => h.continuousAt)
  have hk : AnalyticAt ℝ (primitive ∘ G) 0 := (primitive.analyticAt _).comp hG
  have hw' : AnalyticAt ℝ w 0 := by
    apply fixed hk hw
    filter_upwards [hu,hw.eventually he,uniform hd] with t ht hg hv
    ext s
    rw [ht s]
    let g := extend (G (w t))
    change _ = t • ∫ r in (0 : ℝ)..s.val, g r
    rw [← intervalIntegral.integral_smul]
    have hc : Continuous (fun r => t • g r) := continuous_const.smul (extend_cont _)
    have hh : ∀ r ∈ uIcc (0 : ℝ) s.val,
        HasDerivAt (fun r => f (t*r)) (t • g r) r := by
      intro r hr
      rw [uIcc_of_le s.property.1] at hr
      have hr' : r ∈ unitInterval := ⟨hr.1,hr.2.trans s.property.2⟩
      rw [show g r = F (f (t*r)) by
        unfold g extend
        rw [projIcc_of_mem zero_le_one hr',hg,ht,add_sub_cancel]]
      exact (hv ⟨r,hr'⟩).scomp (h := fun r => t*r) r
        (by simpa using (hasDerivAt_id' r).const_mul t)
    simpa using (intervalIntegral.integral_eq_sub_of_hasDerivAt hh
      (hc.intervalIntegrable _ _)).symm
  have heval := ((ContinuousMap.evalCLM ℝ (1 : unitInterval)).analyticAt _).comp hw'
  apply (heval.add (analyticAt_const (v := f 0))).congr
  filter_upwards [hu] with t ht
  change w t 1 + f 0 = f t
  simp [ht]

end MinkowskiBilliard.V3.AnalyticODE
