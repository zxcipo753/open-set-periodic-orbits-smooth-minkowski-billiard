module

public import MinkowskiBilliardLean.V3.SupportCurvature
public import MinkowskiBilliardLean.V3.RationalFlights
public import Mathlib.Analysis.Convex.Continuous

/-! Smooth unit balls and their polar tables. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff
namespace MinkowskiBilliard.V3.Polar

variable {d : ℕ} {F H : Gauge d} {v w : V d} {A : V d ≃L[ℝ] V d}

def ball (F : Gauge d) := {x | F x < 1}

def level (F : Gauge d) (v : V d) := F v - 1

theorem level_deriv (hF : SmoothNorm F) (hv : v ≠ 0) :
    fderiv ℝ (level F) v = momentum F v :=
  ((hF.diff hv).hasFDerivAt.sub_const 1).fderiv

theorem level_defining (hF : SmoothNorm F) (hv : F v = 1) :
    Defining (ball F) v (level F) := by
  refine ⟨sub_eq_zero.mpr hv,?_,?_⟩
  · rw [level_deriv hF (unit_ne_zero hv)]
    intro h
    have hh := (hF.euler (unit_ne_zero hv)).trans hv
    rw [h,zero_apply] at hh
    exact zero_ne_one hh
  filter_upwards [eventually_ne_nhds (unit_ne_zero hv)] with y hy
  exact ⟨(hF.2.2 _ hy).1.sub contDiffAt_const,sub_neg.symm⟩

theorem ball_frontier (hF : SmoothNorm F) : v ∈ frontier (ball F) ↔ F v = 1 := by
  have hc : Continuous F := F.convexOn.locallyLipschitz.continuous
  constructor
  · intro hv
    refine le_antisymm (show v ∈ {x | F x ≤ 1} from
      closure_minimal (s := ball F) (fun _ h => le_of_lt h) (isClosed_le hc continuous_const) hv.1)
      (le_of_not_gt fun h => hv.2 ?_)
    rw [show interior (ball F) = ball F from (isOpen_lt hc continuous_const).interior_eq]
    exact h
  exact fun hv => (Defining.frontier_iff (level_defining hF hv)).self_of_nhds.mpr
    (sub_eq_zero.mpr hv)

theorem ball_bounded (hd : 2 ≤ d) (hF : SmoothNorm F) : Bornology.IsBounded (ball F) := by
  have hc : Continuous F := F.convexOn.locallyLipschitz.continuous
  obtain ⟨u,hu,hm⟩ := (isCompact_sphere (0:V d) 1).exists_isMinOn
    ⟨sectionAxis hd,by simp [sectionAxis_norm]⟩ hc.continuousOn
  have hp := hF.pos (show u ≠ 0 from fun e => by simp [e] at hu)
  refine isBounded_iff_forall_norm_le.mpr ⟨(F u)⁻¹,fun y hy => ?_⟩
  by_cases hn : y = 0
  · simp [hn,hp.le]
  have hy' : ‖y‖⁻¹ • y ∈ Metric.sphere (0:V d) 1 := by
    simp [norm_smul,norm_ne_zero_iff.mpr hn]
  have he : F u ≤ F (‖y‖⁻¹ • y) := hm hy'
  rw [map_smul_eq_mul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hn)),
    le_inv_mul_iff₀ (norm_pos_iff.mpr hn)] at he
  rw [← one_div,le_div_iff₀ hp]
  exact he.trans (le_of_lt hy)

theorem ball_domain (hd : 2 ≤ d) (hF : SmoothNorm F) : Domain (ball F) := by
  have hc : Convex ℝ (ball F) := by rw [ball,← F.ball_zero_eq]; exact F.convex_ball _ _
  exact ⟨⟨ball_bounded hd hF,hc.isConnected ⟨0,by simp [ball]⟩,
    isOpen_lt F.convexOn.locallyLipschitz.continuous continuous_const,
    fun _ hx => ⟨_,level_defining hF ((ball_frontier hF).mp hx)⟩⟩,hc⟩

theorem ball_positive (hF : SmoothNorm F) : Positive (ball F) := by
  intro x hx
  have hu := (ball_frontier hF).mp hx
  have hn := unit_ne_zero hu
  refine ⟨_,level_defining hF hu,fun v hv h => ?_⟩
  have hd : fderiv ℝ (level F) =ᶠ[𝓝 x] fderiv ℝ F :=
    (eventually_ne_nhds hn).mono fun _ hy => level_deriv hF hy
  rw [hd.eq_of_nhds] at h
  have hp := (hF.2.2 x hn).2 _ hv
  rw [energy_hessian (hF.2.2 x hn).1,h,hu] at hp
  unfold hessianDiag
  rw [hd.fderiv_eq]
  simpa [hessianDiag] using hp

theorem ball_symmetric (F : Gauge d) : SymmetricAt (ball F) 0 := by
  intro x
  simp [ball,map_neg_eq_map]

theorem dual_norm (hd : 2 ≤ d) (hF : SmoothNorm F) (A : V d ≃L[ℝ] V d) :
    ∃ H : Gauge d, (H : V d → ℝ) = height (ball F) 0 A ∧ SmoothNorm H :=
  smooth_support (ball_domain hd hF) (ball_positive hF) (ball_symmetric F) A

def loc (A : V d ≃L[ℝ] V d) (F : Gauge d) (v : V d) :=
  (pull A).symm (momentum F v)

theorem loc_pair (A : V d ≃L[ℝ] V d) (F : Gauge d) (v w : V d) :
    inner ℝ (loc A F v) (A w) = momentum F v w := by
  rw [← pull_apply,loc,ContinuousLinearEquiv.apply_symm_apply]

theorem dual_contact (hd : 2 ≤ d) (hF : SmoothNorm F) (hH : SmoothNorm H)
    (he : (H : V d → ℝ) = height (ball F) 0 A) (hv : F v = 1) :
    H (loc A F v) = 1 ∧ momentum H (loc A F v) = innerSL ℝ (A v) := by
  have hx := (ball_frontier hF).mpr hv
  have hb := ball_domain hd hF
  have hm := normal_max hb hx (level_defining hF hv) zero_lt_one
    (show pull A (loc A F v) = (1:ℝ) • fderiv ℝ (level F) v by
      rw [level_deriv hF (unit_ne_zero hv),one_smul,loc,ContinuousLinearEquiv.apply_symm_apply])
  have heq := height_eq (o := 0) hb hx.1 hm
  have hu : H (loc A F v) = 1 := by
    rw [he,heq,sub_zero,pull_apply,loc_pair,hF.euler (unit_ne_zero hv),hv]
  have hh := hH.diff (unit_ne_zero hu)
  rw [he] at hh
  refine ⟨hu,?_⟩
  rw [momentum,he,height_deriv hb hx.1 heq hh,sub_zero]


theorem height_ball_le (hd : 2 ≤ d) (hF : SmoothNorm F) :
    height (ball F) 0 A v ≤ 1 ↔ ∀ y, pull A v y ≤ F y := by
  have hb := ball_domain hd hF
  constructor
  · intro he y
    by_cases hy : y = 0
    · simp [hy]
    have hx := (ball_frontier hF).mpr (hF.unit hy)
    have h := (height_ge hb hx.1).trans he
    rwa [sub_zero,normalized,map_smul,smul_eq_mul,inv_mul_le_iff₀ (hF.pos hy),mul_one] at h
  intro he
  obtain ⟨x,hx,hm⟩ := max_exists hb (pull A v)
  rw [height_eq hb hx hm,sub_zero]
  exact (he x).trans (show x ∈ {y | F y ≤ 1} from closure_minimal (s := ball F)
    (fun _ h => le_of_lt h) (isClosed_le F.convexOn.locallyLipschitz.continuous continuous_const) hx)

theorem ball_closure (hF : SmoothNorm F) : closure (ball F) = {x | F x ≤ 1} := by
  ext x
  rw [closure_eq_interior_union_frontier, (show IsOpen (ball F) from
    isOpen_lt F.convexOn.locallyLipschitz.continuous continuous_const).interior_eq,
    mem_union,ball_frontier hF]
  change (F x < 1 ∨ F x = 1) ↔ F x ≤ 1
  rw [le_iff_lt_or_eq]

theorem dual_body (hd : 2 ≤ d) (hF : SmoothNorm F) :
    ∃ H : Gauge d, SmoothNorm H ∧ dualBody F = closure (ball H) ∧
      ∀ v, F v = 1 → H (momVector F v) = 1 ∧ momentum H (momVector F v) = innerSL ℝ v := by
  obtain ⟨H,he,hH⟩ := dual_norm hd hF (ContinuousLinearEquiv.refl ℝ _)
  let I := ContinuousLinearEquiv.refl ℝ (V d)
  refine ⟨H,hH,?_,?_⟩
  · rw [ball_closure hH,he]
    ext x
    exact (height_ball_le (A := I) (v := x) hd hF).symm
  intro v hv
  have eq : loc I F v = momVector F v := by
    apply (pull I).injective
    rw [loc,ContinuousLinearEquiv.apply_symm_apply]
    apply ContinuousLinearMap.ext
    intro x
    rw [pull_apply,momVector,InnerProductSpace.toDual_symm_apply]
    rfl
  rw [← eq]
  exact dual_contact hd hF hH he hv

end MinkowskiBilliard.V3.Polar
