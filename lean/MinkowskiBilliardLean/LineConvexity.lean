module

public import MinkowskiBilliardLean.SupportProfile

/-! Recover the triangle inequality from nonnegative line curvature off the origin. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff
namespace MinkowskiBilliard

variable {d : ℕ} {f : V d → ℝ} {x v : V d}

set_option maxHeartbeats 800000 in
theorem dd_line {t : ℝ} (h : ContDiffAt ℝ ∞ f (x + t • v)) :
    HasDerivAt (deriv (fun r : ℝ => f (x + r • v))) (hessianDiag f (x + t • v) v) t := by
  have hc : ContDiffAt ℝ 1 f (x + t • v) := h.of_le (by simp)
  have hn := (line_hasDerivAt x v t).continuousAt.eventually (hc.eventually (by simp))
  have hd : ContDiffAt ℝ 1 (fderiv ℝ f) (x + t • v) := h.fderiv_right (by simp)
  have he := ((hd.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt t
    (line_hasDerivAt x v t)).clm_apply (hasDerivAt_const t v)
  rw [map_zero,add_zero] at he
  refine he.congr_of_eventuallyEq ?_
  filter_upwards [hn] with r hr
  exact ((hr.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt r
    (line_hasDerivAt x v r)).deriv

theorem energy_hessian (h : ContDiffAt ℝ ∞ f x) (v : V d) :
    hessianDiag (fun y => f y ^ 2 / 2) x v =
      (fderiv ℝ f x v)^2 + f x * hessianDiag f x v := by
  let g := fun r : ℝ => f (x + r • v)
  have hn : ContDiffAt ℝ ∞ f (x + (0:ℝ) • v) := by simpa using h
  have hd := (hn.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt 0 (line_hasDerivAt x v 0)
  have hdd := dd_line hn
  have hq := dd_line ((hn.pow 2).div_const 2)
  have he : HasDerivAt (deriv (fun r : ℝ => g r ^ 2 / 2))
      (fderiv ℝ f (x + (0:ℝ) • v) v * deriv g 0 + g 0 * hessianDiag f (x + (0:ℝ) • v) v) 0 := by
    apply (hd.fun_mul hdd).congr_of_eventuallyEq
    have hc : ContDiffAt ℝ 1 f (x + (0:ℝ) • v) := hn.of_le (by simp)
    filter_upwards [(line_hasDerivAt x v 0).continuousAt.eventually
      (hc.eventually (by simp))] with t ht
    have dc : DifferentiableAt ℝ g t :=
      (ht.differentiableAt one_ne_zero).comp t (line_hasDerivAt x v t).differentiableAt
    rw [((dc.hasDerivAt.fun_pow 2).div_const 2).deriv]
    change _ = g t * deriv g t
    norm_num
    ring
  have hg : deriv g 0 = _ := hd.deriv
  simpa only [hg,zero_smul,add_zero,sq,show g 0 = f x by simp [g]] using hq.unique he

theorem triangle_of_curvature (hsmul : ∀ (a : ℝ) x, f (a • x) = ‖a‖ * f x)
    (hn : ∀ x, x ≠ 0 → 0 < f x ∧ ContDiffAt ℝ ∞ f x ∧ ∀ v, 0 ≤ hessianDiag f x v)
    (x y : V d) : f (x+y) ≤ f x + f y := by
  have hzero : f 0 = 0 := by simpa using hsmul 0 x
  by_cases hx : x = 0
  · simp [hx,hzero]
  let v := y - x
  by_cases h : ∃ t ∈ Icc (0:ℝ) 1, x + t • v = 0
  · obtain ⟨t,_,he⟩ := h
    have ht : t ≠ 0 := by intro e; simp [e,hx] at he
    have hv : v = t⁻¹ • (-x) := by
      rw [← eq_neg_of_add_eq_zero_right he, inv_smul_smul₀ ht]
    have hy : y = (1-t⁻¹) • x := by
      calc
        y = x + v := by unfold v; abel
        _ = _ := by rw [hv]; module
    rw [hy, show x + (1-t⁻¹) • x = (1 + (1-t⁻¹)) • x by module,hsmul,hsmul]
    have hb := mul_le_mul_of_nonneg_right (norm_add_le (1:ℝ) (1-t⁻¹)) (hn x hx).1.le
    simpa [add_mul] using hb
  push Not at h
  let g := fun t : ℝ => f (x + t • v)
  have hf (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) := (hn _ (h t ht)).2.1
  have hd (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : DifferentiableAt ℝ g t :=
    ((hf t ht).differentiableAt (by simp)).comp t (line_hasDerivAt x v t).differentiableAt
  have hc : ConvexOn ℝ (Icc 0 1) g := by
    apply convexOn_of_deriv2_nonneg (convex_Icc _ _)
    · exact fun t ht => (hd t ht).continuousAt.continuousWithinAt
    · exact fun t ht => (hd t (interior_subset ht)).differentiableWithinAt
    · exact fun t ht => (dd_line (hf t (interior_subset ht))).differentiableAt.differentiableWithinAt
    · intro t ht
      change 0 ≤ deriv (deriv g) t
      exact (hn _ (h t (interior_subset ht))).2.2 v |>.trans_eq
        (dd_line (hf t (interior_subset ht))).deriv.symm
  have hi := hc.2 (left_mem_Icc.mpr (show (0:ℝ) ≤ 1 by norm_num))
    (right_mem_Icc.mpr (by norm_num))
    (show (0:ℝ) ≤ 1/2 by norm_num) (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)
  have hm : g (1/2) = (1/2)*f (x+y) := by
    rw [show g (1/2) = f ((1/2:ℝ) • (x+y)) by unfold g v; congr 1; module,
      hsmul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<1/2)]
  have h₀ : g 0 = f x := by simp [g]
  have h₁ : g 1 = f y := by simp [g,v]
  rw [smul_eq_mul,smul_eq_mul,mul_zero,mul_one,zero_add,hm,
    smul_eq_mul,smul_eq_mul,h₀,h₁] at hi
  linarith

end MinkowskiBilliard
