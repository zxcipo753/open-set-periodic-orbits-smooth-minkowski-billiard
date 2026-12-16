module

public import MinkowskiBilliardLean.V3.NormStability

/-! Convexity and translated unit sublevels for possibly asymmetric gauges. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff
namespace MinkowskiBilliard.V3.StrongGauge

variable {d : ℕ} {f : V d → ℝ} {x : V d} (hf : StrongGauge f)
include hf

theorem zero : f 0 = 0 := by simpa using hf.hom 0 le_rfl 0

theorem nonneg (x) : 0 ≤ f x := by
  by_cases hx : x = 0
  · rw [hx,hf.zero]
  exact (hf.pos x hx).le

theorem derivative_le (hx : x ≠ 0) (y : V d) : fderiv ℝ f x y ≤ f y := by
  let v := y - x
  have he := hf.hom.euler hf.smooth hx
  by_cases h : ∃ t ∈ Icc (0:ℝ) 1, x + t • v = 0
  · obtain ⟨t,ht,heq⟩ := h
    have ht' : 0 < t := lt_of_le_of_ne ht.1 fun e => by simp [← e,hx] at heq
    have hz := congrArg (fderiv ℝ f x) heq
    simp only [v,map_add,map_smul,map_sub,smul_eq_mul,map_zero,he] at hz
    apply le_trans _ (hf.nonneg y)
    exact nonpos_of_mul_nonpos_right (by nlinarith [hf.pos x hx,ht.2]) ht'
  push Not at h
  let g := fun t : ℝ => f (x + t • v)
  have hs (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) := hf.smooth _ (h t ht)
  have hd (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :=
    ((hs t ht).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t (line_hasDerivAt x v t)
  have hc : ConvexOn ℝ (Icc 0 1) g := by
    apply convexOn_of_deriv2_nonneg (convex_Icc _ _)
    · exact fun t ht => (hd t ht).continuousAt.continuousWithinAt
    · exact fun t ht => (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · exact fun t ht => (dd_line (hs t (interior_subset ht))).differentiableAt.differentiableWithinAt
    intro t ht
    change 0 ≤ deriv (deriv g) t
    rw [(dd_line (hs t (interior_subset ht))).deriv]
    have hn := h t (interior_subset ht)
    exact hf.hom.convex_hessian hf.smooth hn (hf.pos _ hn) (hf.curved _ hn) _
  have hz := left_mem_Icc.mpr (show (0:ℝ) ≤ 1 by norm_num)
  have hb := hc.le_slope_of_hasDerivAt hz (right_mem_Icc.mpr zero_le_one) zero_lt_one (hd 0 hz)
  simpa [slope_def_field,g,v,he] using hb

theorem convex : ConvexOn ℝ univ f := by
  refine ⟨convex_univ,?_⟩
  intro x _ y _ a b ha hb _
  by_cases h : a • x + b • y = 0
  · rw [h,hf.zero,smul_eq_mul,smul_eq_mul]
    exact add_nonneg (mul_nonneg ha (hf.nonneg x)) (mul_nonneg hb (hf.nonneg y))
  rw [← hf.hom.euler hf.smooth h,map_add,map_smul,map_smul]
  exact add_le_add (mul_le_mul_of_nonneg_left (hf.derivative_le h x) ha)
    (mul_le_mul_of_nonneg_left (hf.derivative_le h y) hb)

theorem continuous : Continuous f := hf.convex.locallyLipschitz.continuous

omit hf in
def body (f : V d → ℝ) (o : V d) := {x | f (x-o) < 1}

theorem body_mem (o : V d) : o ∈ body f o := by simp [body,hf.zero]

theorem body_bounded (hd : 2 ≤ d) (o : V d) : Bornology.IsBounded (body f o) := by
  obtain ⟨u,hu,hm⟩ := (isCompact_sphere (0:V d) 1).exists_isMinOn
    ⟨sectionAxis hd,by simp [sectionAxis_norm]⟩ hf.continuous.continuousOn
  have hp := hf.pos u (fun e => by simp [e] at hu)
  refine isBounded_iff_forall_norm_le.mpr ⟨(f u)⁻¹ + ‖o‖,fun y hy => ?_⟩
  apply (norm_le_norm_sub_add y o).trans
  apply add_le_add_left
  by_cases hn : y-o = 0
  · simp [hn,hp.le]
  have hy' : ‖y-o‖⁻¹ • (y-o) ∈ Metric.sphere (0:V d) 1 := by
    simp [norm_smul,norm_ne_zero_iff.mpr hn]
  have he : f u ≤ f (‖y-o‖⁻¹ • (y-o)) := hm hy'
  rw [hf.hom _ (by positivity),le_inv_mul_iff₀ (norm_pos_iff.mpr hn)] at he
  rw [← one_div,le_div_iff₀ hp]
  exact he.trans (le_of_lt hy)

variable {o : V d}

theorem body_convex (o : V d) : Convex ℝ (body f o) := by
  intro x hx y hy a b ha hb he
  change f (_ - o) < 1
  rw [show a • x + b • y - o = a • (x-o) + b • (y-o) by
    rw [smul_sub,smul_sub,sub_add_sub_comm,← add_smul,he,one_smul]]
  exact (hf.convex.convex_lt 1 ⟨mem_univ _,hx⟩ ⟨mem_univ _,hy⟩ ha hb he).2

theorem body_open (o : V d) : IsOpen (body f o) :=
  isOpen_lt (hf.continuous.comp (continuous_id.sub continuous_const)) continuous_const

theorem closure_le (hx : x ∈ closure (body f o)) : f (x-o) ≤ 1 :=
  closure_minimal (s := body f o) (t := {x | f (x-o) ≤ 1}) (fun y h => le_of_lt (show f (y-o) < 1 from h))
    (isClosed_le (hf.continuous.comp (continuous_id.sub continuous_const)) continuous_const) hx

theorem frontier_val (hx : x ∈ frontier (body f o)) : f (x-o) = 1 :=
  le_antisymm (hf.closure_le hx.1) (le_of_not_gt fun h => hx.2 (by
    rw [(hf.body_open o).interior_eq]; exact h))

theorem defining (hx : f (x-o) = 1) :
    Defining (body f o) x (fun y => f (y-o) - 1) ∧
    ∀ v, v ≠ 0 → fderiv ℝ (fun y => f (y-o) - 1) x v = 0 →
      0 < hessianDiag (fun y => f (y-o) - 1) x v := by
  have hn : x-o ≠ 0 := fun h => by rw [h,hf.zero] at hx; exact zero_ne_one hx
  have hnear : ∀ᶠ y in 𝓝 x, y-o ≠ 0 :=
    (continuous_id.sub continuous_const).continuousAt.eventually (eventually_ne_nhds hn)
  have he : fderiv ℝ (fun y => f (y-o) - 1) =ᶠ[𝓝 x] fun y => fderiv ℝ f (y-o) := by
    filter_upwards [hnear] with y hy
    exact ((((hf.smooth _ hy).differentiableAt (by simp)).hasFDerivAt.comp y
      ((hasFDerivAt_id y).sub_const o)).sub_const 1).fderiv
  refine ⟨⟨sub_eq_zero.mpr hx,?_,?_⟩,?_⟩
  · rw [he.eq_of_nhds]
    intro h
    have hh := (hf.hom.euler hf.smooth hn).trans hx
    rw [h,zero_apply] at hh
    exact zero_ne_one hh
  · filter_upwards [hnear] with y hy
    exact ⟨((hf.smooth _ hy).comp y (contDiffAt_id.sub contDiffAt_const)).sub contDiffAt_const,
      sub_neg.symm⟩
  intro v hv h
  rw [he.eq_of_nhds] at h
  have hp := hf.curved _ hn v hv
  unfold energy at hp
  rw [energy_hessian (hf.smooth _ hn),h,hx] at hp
  have hd := ((hf.smooth _ hn).fderiv_right (m := 1) (by simp)).differentiableAt one_ne_zero
  have hh := (hd.hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const o)).congr_of_eventuallyEq he
  unfold hessianDiag
  rw [hh.fderiv]
  simpa [hessianDiag] using hp

theorem body_domain (hd : 2 ≤ d) (o : V d) : Domain (body f o) :=
  ⟨⟨hf.body_bounded hd o,(hf.body_convex o).isConnected ⟨_,hf.body_mem o⟩,
    hf.body_open o,fun _ h => ⟨_,(hf.defining (hf.frontier_val h)).1⟩⟩,hf.body_convex o⟩

theorem body_positive (o : V d) : Positive (body f o) :=
  fun _ h => ⟨_,hf.defining (hf.frontier_val h)⟩

theorem frontier_of_val (hx : f (x-o) = 1) : x ∈ frontier (body f o) :=
  (Defining.frontier_iff (hf.defining hx).1).self_of_nhds.mpr (sub_eq_zero.mpr hx)

end MinkowskiBilliard.V3.StrongGauge
