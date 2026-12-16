module

public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Topology.UnitInterval
public import Mathlib.Topology.ContinuousMap.Compact

/-! Pointwise analytic functions and integration on the Banach space of continuous paths. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function MeasureTheory
open scoped ENNReal NNReal
namespace MinkowskiBilliard.V3.AnalyticODE

abbrev Path (E : Type) [TopologicalSpace E] := C(unitInterval,E)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}

def pointwise (p : E [×n]→L[ℝ] E) : MultilinearMap ℝ (fun _ : Fin n => Path E) (Path E) where
  toFun v := ⟨fun s => p (fun i => v i s),(map_continuous p).comp (continuous_pi fun i => (v i).continuous)⟩
  map_update_add' v i f g := by
    ext s
    exact (p.compContinuousLinearMap (fun _ => ContinuousMap.evalCLM ℝ s)).map_update_add v i f g
  map_update_smul' v i c f := by
    ext s
    exact (p.compContinuousLinearMap (fun _ => ContinuousMap.evalCLM ℝ s)).map_update_smul v i c f

theorem pointwise_bound (p : E [×n]→L[ℝ] E) (v : Fin n → Path E) :
    ‖pointwise p v‖ ≤ ‖p‖ * ∏ i, ‖v i‖ := by
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro s
  apply (p.le_opNorm (fun i => v i s)).trans
  gcongr with i
  exact (v i).norm_coe_le_norm s

def lift (p : FormalMultilinearSeries ℝ E E) : FormalMultilinearSeries ℝ (Path E) (Path E) :=
  fun k => (pointwise (p k)).mkContinuous ‖p k‖ (pointwise_bound _)

theorem lift_pos (p : FormalMultilinearSeries ℝ E E) (hp : 0 < p.radius) :
    0 < (lift p).radius := by
  obtain ⟨r,hr,hl⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hp
  apply hr.trans_le
  apply FormalMultilinearSeries.le_radius_of_summable
  apply Summable.of_nonneg_of_le (fun _ => by positivity) _ (p.summable_norm_mul_pow hl)
  intro k
  exact mul_le_mul_of_nonneg_right
    (MultilinearMap.mkContinuous_norm_le _ (norm_nonneg _) (pointwise_bound _)) (by positivity)

theorem superposition [CompleteSpace E] {F : E → E} {x : E} (h : AnalyticAt ℝ F x) :
    ∃ G : Path E → Path E, AnalyticAt ℝ G 0 ∧
      ∀ᶠ w in 𝓝 (0 : Path E), ∀ s, G w s = F (x + w s) := by
  obtain ⟨p,r,hp⟩ := h
  have hl := lift_pos p (hp.r_pos.trans_le hp.r_le)
  refine ⟨_,((lift p).hasFPowerSeriesOnBall hl).analyticAt,?_⟩
  filter_upwards [Metric.eball_mem_nhds _ hl, Metric.eball_mem_nhds _ hp.r_pos] with w hw hr s
  have hs : w s ∈ Metric.eball (0 : E) r := by
    simp only [Metric.mem_eball,edist_zero_right] at hr ⊢
    exact lt_of_le_of_lt (ENNReal.coe_le_coe.mpr (show ‖w s‖₊ ≤ ‖w‖₊ from w.norm_coe_le_norm s)) hr
  exact ((ContinuousMap.evalCLM ℝ s).hasSum ((lift p).hasSum hw)).unique (hp.hasSum hs)

def extend (w : Path E) (s : ℝ) := w (projIcc 0 1 zero_le_one s)

omit [NormedSpace ℝ E] in
theorem extend_cont (w : Path E) : Continuous (extend w) :=
  w.continuous.comp continuous_projIcc

def primitive : Path E →L[ℝ] Path E :=
  LinearMap.mkContinuous
    { toFun := fun w => ⟨fun s => ∫ r in (0 : ℝ)..s.val, extend w r,
        (intervalIntegral.continuous_primitive
          (fun _ _ => (extend_cont w).intervalIntegrable _ _) 0).comp continuous_subtype_val⟩
      map_add' := by
        intro w v
        ext s
        exact intervalIntegral.integral_add ((extend_cont w).intervalIntegrable _ _)
          ((extend_cont v).intervalIntegrable _ _)
      map_smul' := by
        intro c w
        ext s
        exact intervalIntegral.integral_smul c (extend w) }
    1 (by
      intro w
      rw [one_mul]
      apply (ContinuousMap.norm_le _ (norm_nonneg _)).mpr
      intro s
      apply (intervalIntegral.norm_integral_le_of_norm_le_const
        (a := 0) (b := s.val) (f := extend w) (C := ‖w‖) (fun _ _ => w.norm_coe_le_norm _)).trans
      rw [sub_zero,abs_of_nonneg s.property.1]
      exact mul_le_of_le_one_right (norm_nonneg _) s.property.2)

end MinkowskiBilliard.V3.AnalyticODE
