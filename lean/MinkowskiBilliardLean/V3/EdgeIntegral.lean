module

public import MinkowskiBilliardLean.V3.EdgeOps

@[expose] public section
noncomputable section
open Set Filter Topology Function Real
open scoped ContDiff RealInnerProductSpace
namespace MinkowskiBilliard.V3.Triangle.Regular.Edge

open Tilt

open MeasureTheory
open scoped Interval
variable {E F G H : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup H] [NormedSpace ℝ H]

def avg (f : E × ℝ → F) (x : E) := ∫ t in (0:ℝ)..1, f (x,t)
def partialD (f : E × ℝ → F) (p : E × ℝ) :=
  (fderiv ℝ f p).comp (ContinuousLinearMap.inl ℝ E ℝ)

variable [ProperSpace E] {f : E × ℝ → F} {x : E}

theorem avgD (h : ContDiff ℝ 1 f) :
    HasFDerivAt (avg f) (avg (partialD f) x) x := by
  have hd : Continuous (partialD f) :=
    (h.continuous_fderiv one_ne_zero).clm_comp continuous_const
  have hs := (isCompact_closedBall x 1).prod (isCompact_Icc (a := (0:ℝ)) (b := 1))
  obtain ⟨C,hC⟩ := hs.exists_bound_of_continuousOn hd.continuousOn
  have hc (y : E) : Continuous (fun t => f (y,t)) :=
    h.continuous.comp (continuous_const.prodMk continuous_id)
  have he : Continuous (fun t => partialD f (x,t)) :=
    hd.comp (continuous_const.prodMk continuous_id)
  apply hasFDerivAt_integral_of_dominated_of_fderiv_le'' (F := fun y t => f (y,t))
    (F' := fun y t => partialD f (y,t)) (bound := fun _ => C)
    (Metric.closedBall_mem_nhds x zero_lt_one)
    (Eventually.of_forall fun y => (hc y).aestronglyMeasurable)
    ((hc x).intervalIntegrable _ _) he.aestronglyMeasurable _ intervalIntegrable_const
  · refine Eventually.of_forall fun t y _ => ?_
    have ha := (hasFDerivAt_id (𝕜 := ℝ) y).prodMk (hasFDerivAt_const t y)
    exact ((h.differentiable one_ne_zero (y,t)).hasFDerivAt.comp y ha)
  rw [uIoc_of_le zero_le_one]
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht y hy
  exact hC (y,t) ⟨hy,ht.1.le,ht.2⟩

theorem avgDer (h : ContDiff ℝ 1 f) :
    fderiv ℝ (avg f) = avg (partialD f) := funext fun _ => (avgD h).fderiv

omit [ProperSpace E] [NormedSpace ℝ E] in
theorem avgLim {a : ℕ → E × ℝ → F} (ha : ∀ i, Continuous (a i))
    (hf : Continuous f) (h : ∀ t : ℝ, Lim a f (x,t)) :
    Lim (fun i => avg (a i)) (avg f) x := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have hp : ∀ᶠ p in At x ×ˢ 𝓝ˢ (Icc (0:ℝ) 1),
      ‖a p.1.1 (p.1.2,p.2) - f (x,p.2)‖ < ε/2 := by
    apply isCompact_Icc.mem_prod_nhdsSet_of_forall
    intro t _
    have ht : Tendsto (fun p : (ℕ × E) × ℝ => (p.1.1,(p.1.2,p.2))) (At x ×ˢ 𝓝 t) (At (x,t)) :=
      (tendsto_fst.comp tendsto_fst).prodMk ((tendsto_snd.comp tendsto_fst).prodMk_nhds tendsto_snd)
    have hu := ((Tendsto.comp (h t) ht).sub ((hf.tendsto (x,t)).comp
      (tendsto_const_nhds.prodMk_nhds (tendsto_snd (f := At x) (g := 𝓝 t))))).norm
    rw [sub_self,norm_zero] at hu
    exact hu.eventually (gt_mem_nhds (half_pos he))
  filter_upwards [hp.curry] with p hp'
  have ha' : Continuous (fun t => a p.1 (p.2,t)) :=
    (ha _).comp (continuous_const.prodMk continuous_id)
  have hf' : Continuous (fun t => f (x,t)) := hf.comp (continuous_const.prodMk continuous_id)
  rw [dist_eq_norm,avg,avg,← intervalIntegral.integral_sub
    (ha'.intervalIntegrable _ _) (hf'.intervalIntegrable _ _)]
  apply lt_of_le_of_lt (intervalIntegral.norm_integral_le_of_norm_le_const (C := ε/2) _)
  · simpa using half_lt_self he
  rw [uIoc_of_le zero_le_one]
  exact fun t ht => (hp'.self_of_nhdsSet t ⟨ht.1.le,ht.2⟩).le

omit [ProperSpace E] in
theorem partialCont (hf : ContDiff ℝ 2 f) : ContDiff ℝ 1 (partialD f) :=
  (hf.fderiv_right (by norm_num)).clm_comp contDiff_const

omit [ProperSpace E] in
theorem partialLim {a : ℕ → E × ℝ → F} {t : ℝ} (h : One a f (x,t)) :
    Lim (fun i => partialD (a i)) (partialD f) (x,t) := by
  have hc : Continuous (fun L : E × ℝ →L[ℝ] F => L.comp (ContinuousLinearMap.inl ℝ E ℝ)) :=
    continuous_id.clm_comp continuous_const
  exact (hc.tendsto _).comp h.slope

theorem avgOne {a : ℕ → E × ℝ → F} (ha : ∀ i, ContDiff ℝ 1 (a i))
    (hf : ContDiff ℝ 1 f) (h : ∀ t : ℝ, One a f (x,t)) :
    One (fun i => avg (a i)) (avg f) x := by
  refine ⟨Eventually.of_forall fun _ => (avgD (ha _)).differentiableAt,
    (avgD hf).differentiableAt,Eventually.of_forall fun _ => (avgD hf).differentiableAt,
    avgLim (fun i => (ha i).continuous) hf.continuous (fun t => (h t).val),?_⟩
  simp_rw [fun i => avgDer (ha i),avgDer hf]
  exact avgLim (fun i => ((ha i).continuous_fderiv one_ne_zero).clm_comp continuous_const)
    ((hf.continuous_fderiv one_ne_zero).clm_comp continuous_const) (fun t => partialLim (h t))

theorem avgTwo {a : ℕ → E × ℝ → F} (ha : ∀ i, ContDiff ℝ 2 (a i))
    (hf : ContDiff ℝ 2 f) (h : ∀ t : ℝ, TwoD a f (x,t)) :
    TwoD (fun i => avg (a i)) (avg f) x := by
  have h1 : (1 : ℕ∞ω) ≤ 2 := by norm_num
  refine ⟨avgOne (fun i => (ha i).of_le h1) (hf.of_le h1) (fun t => (h t).toOne),?_⟩
  simp_rw [fun i => avgDer ((ha i).of_le h1),avgDer (hf.of_le h1)]
  apply avgOne (fun i => partialCont (ha i)) (partialCont hf)
  intro t
  have hc : ContDiff ℝ 1 (fun L : E × ℝ →L[ℝ] F => L.comp (ContinuousLinearMap.inl ℝ E ℝ)) :=
    contDiff_id.clm_comp contDiff_const
  exact (One.fixed hc.contDiffAt).comp (h t).next

end MinkowskiBilliard.V3.Triangle.Regular.Edge
