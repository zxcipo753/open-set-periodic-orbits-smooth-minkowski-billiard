module

public import MinkowskiBilliardLean.ChartLine

/-! Norm criterion from local multidimensional perspectives in either orientation. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff
namespace MinkowskiBilliard

namespace Caps
open Real Smoothing

variable {d : ℕ} {x v : V d} {f g : V d → ℝ}


def Projected (f : V d → ℝ) (x : V d) : Prop :=
  ∃ (L : V d →L[ℝ] ℝ) (T : V d →L[ℝ] V d) (H : V d → ℝ), Strong H ∧ L x ≠ 0 ∧
    (∀ v, L v = 0 → T v = 0 → v = 0) ∧
    f =ᶠ[𝓝 x] (fun y => |L y| * H (coord L T y))

theorem Projected.orient (h : Projected f x) :
    ∃ (L : V d →L[ℝ] ℝ) (T : V d →L[ℝ] V d) (H : V d → ℝ), Strong H ∧ 0 < L x ∧
      (∀ v, L v = 0 → T v = 0 → v = 0) ∧ f =ᶠ[𝓝 x] liftChart L T H := by
  obtain ⟨L,T,H,hH,hx,hs,he⟩ := h
  rcases hx.lt_or_gt with h|h
  · refine ⟨-L,-T,H,hH,neg_pos.mpr h,?_,?_⟩
    · intro v hv ht
      exact hs v (by simpa using hv) (by simpa using ht)
    · filter_upwards [he,L.continuous.continuousAt.eventually (gt_mem_nhds h)] with y hy hn
      simp only [hy,abs_of_neg hn,liftChart,coord,neg_apply,inv_neg,neg_smul,smul_neg,neg_neg]
  · refine ⟨L,T,H,hH,h,hs,?_⟩
    filter_upwards [he,L.continuous.continuousAt.eventually (lt_mem_nhds h)] with y hy hn
    rw [hy,abs_of_pos hn]; rfl

theorem Projected.curvature (h : Projected f x) :
    0 < f x ∧ ContDiffAt ℝ ∞ f x ∧ (∀ v, 0 ≤ hessianDiag f x v) ∧
      ∀ v, v ≠ 0 → 0 < hessianDiag (fun y => f y ^ 2 / 2) x v := by
  obtain ⟨L,T,H,hH,hl,hs,he⟩ := h.orient
  have hf := (hH.lift T hl.ne').congr_of_eventuallyEq he
  refine ⟨by rw [he.eq_of_nhds]; exact mul_pos hl (hH _).1,hf,?_,?_⟩
  · intro v
    obtain ⟨R,G,hg,-,-,he'⟩ := hH.restrict hl.ne' T v
    rw [hessian_congr he,hessian_line_eq (hH.lift T hl.ne') (lift_smooth hg hl.ne') he',
      lift_hessian hg hl.ne']
    exact div_nonneg (mul_nonneg (hg.2 _).2.le (sq_nonneg _)) hl.le
  · intro v hv
    obtain ⟨R,G,hg,-,ht,he'⟩ := hH.restrict hl.ne' T v
    have he'' : (fun t : ℝ => (f (x+t • v))^2 / 2) =ᶠ[𝓝 0]
        (fun t : ℝ => (liftProfile L R G (x+t • v))^2 / 2) := by
      have hc : Tendsto (fun t : ℝ => x+t • v) (𝓝 0) (𝓝 x) := by
        simpa using (line_hasDerivAt x v 0).continuousAt.tendsto
      filter_upwards [hc.eventually he,he'] with t ht₁ ht₂
      rw [ht₁,ht₂]
    have hw := lift_smooth (T := R) hg hl.ne'
    rw [hessian_line_eq ((hf.pow 2).div_const 2) ((hw.pow 2).div_const 2) he'',
      energy_hessian hw,lift_hessian hg hl.ne',lift_fderiv hg hl.ne']
    have hh := hg.2 (ratio L R x)
    by_cases h₀ : R v - ratio L R x * L v = 0
    · have hn : L v ≠ 0 := by
        intro e
        exact hv (hs v e (ht e (by simpa [e] using h₀)))
      simp [variation,h₀]
      exact sq_pos_of_ne_zero (mul_ne_zero hn hh.1.ne')
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos (mul_pos hl hh.1)
        (div_pos (mul_pos hh.2 (sq_pos_of_ne_zero h₀)) hl))

theorem projected_norm (hs : ∀ (a : ℝ) x, f (a • x) = ‖a‖ * f x)
    (hp : ∀ x, x ≠ 0 → Projected f x) :
    ∃ F : Gauge d, SmoothNorm F ∧ (F : V d → ℝ) = f := by
  let F : Gauge d := Seminorm.of f (triangle_of_curvature hs
    (fun x hx => ⟨(hp x hx).curvature.1,(hp x hx).curvature.2.1,
      (hp x hx).curvature.2.2.1⟩)) hs
  refine ⟨F,⟨fun x => ?_,fun x => map_neg_eq_map F x,fun x hx =>
      ⟨(hp x hx).curvature.2.1,(hp x hx).curvature.2.2.2⟩⟩,rfl⟩
  exact ⟨fun he => Classical.byContradiction fun hx => (hp x hx).curvature.1.ne' he,
    fun he => he ▸ map_zero F⟩

end Caps
end MinkowskiBilliard
