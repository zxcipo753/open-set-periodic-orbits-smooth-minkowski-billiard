module

public import MinkowskiBilliardLean.Perspective

/-! Norm criterion using local perspectives, allowing both signs of the denominator. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff
namespace MinkowskiBilliard

namespace Smoothing
open Real

variable {d : ℕ} {x : V d} {f : V d → ℝ}

def LocalProfile (f : V d → ℝ) (x : V d) : Prop :=
  ∃ (L T : V d →L[ℝ] ℝ) (H : ℝ → ℝ), StrongProfile H ∧ L x ≠ 0 ∧
    (∀ v, L v = 0 → T v = 0 → v = 0) ∧
    f =ᶠ[𝓝 x] (fun y => |L y| * H (ratio L T y))

theorem LocalProfile.orient (h : LocalProfile f x) :
    ∃ (L T : V d →L[ℝ] ℝ) (H : ℝ → ℝ), StrongProfile H ∧ 0 < L x ∧
    (∀ v, L v = 0 → T v = 0 → v = 0) ∧ f =ᶠ[𝓝 x] liftProfile L T H := by
  obtain ⟨L,T,H,hH,hx,hs,he⟩ := h
  rcases hx.lt_or_gt with h|h
  · refine ⟨-L,-T,H,hH,neg_pos.mpr h,?_,?_⟩
    · intro v hv ht
      exact hs v (by simpa using hv) (by simpa using ht)
    · filter_upwards [he,L.continuous.continuousAt.eventually (gt_mem_nhds h)] with y hy hn
      simp only [hy,abs_of_neg hn,liftProfile,ratio,neg_apply,neg_div_neg_eq]
  · refine ⟨L,T,H,hH,h,hs,?_⟩
    filter_upwards [he,L.continuous.continuousAt.eventually (lt_mem_nhds h)] with y hy hn
    rw [hy,abs_of_pos hn]
    rfl

theorem hessian_congr {g : V d → ℝ} (he : f =ᶠ[𝓝 x] g) (v : V d) :
    hessianDiag f x v = hessianDiag g x v := by
  unfold hessianDiag
  rw [(he.fderiv (𝕜 := ℝ)).fderiv_eq (𝕜 := ℝ)]

theorem LocalProfile.properties (h : LocalProfile f x) :
    0 < f x ∧ ContDiffAt ℝ ∞ f x ∧ ∀ v, 0 ≤ hessianDiag f x v := by
  obtain ⟨L,T,H,hH,hx,_,he⟩ := h.orient
  refine ⟨?_,(lift_smooth hH hx.ne').congr_of_eventuallyEq he,fun v => ?_⟩
  · rw [he.eq_of_nhds]
    exact mul_pos hx (hH.2 _).1
  · rw [hessian_congr he, lift_hessian hH hx.ne']
    exact div_nonneg (mul_nonneg (hH.2 _).2.le (sq_nonneg _)) hx.le

theorem profile_norm (hs : ∀ (a : ℝ) x, f (a • x) = ‖a‖ * f x)
    (hp : ∀ x, x ≠ 0 → LocalProfile f x) :
    ∃ F : Gauge d, SmoothNorm F ∧ (F : V d → ℝ) = f := by
  let F : Gauge d := Seminorm.of f (triangle_of_curvature hs
    (fun x hx => (hp x hx).properties)) hs
  refine ⟨F, ⟨fun x => ?_, fun x => map_neg_eq_map F x,
    fun x hx => ⟨(hp x hx).properties.2.1, fun v hv => ?_⟩⟩,rfl⟩
  · exact ⟨fun he => Classical.byContradiction fun hx => (hp x hx).properties.1.ne' he,
      fun he => he ▸ map_zero F⟩
  · obtain ⟨L,T,H,hH,hx',hsep,he⟩ := (hp x hx).orient
    have he' : (fun y => F y ^ 2 / 2) =ᶠ[𝓝 x] (fun y => liftProfile L T H y ^ 2 / 2) :=
      he.mono fun y hy => congrArg (fun r : ℝ => r ^ 2 / 2) hy
    rw [hessian_congr he']
    exact lift_positive hH hx' hsep v hv

end Smoothing
end MinkowskiBilliard
