module

public import MinkowskiBilliardLean.V3.PlaneRotation

/-! Scalar first-order identities on a fixed-contact path. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff RealInnerProductSpace
namespace MinkowskiBilliard.V3.Triangle.Regular



open Tilt

structure Same (f g : ℝ → ℝ) : Prop where
  left : DifferentiableAt ℝ f 0
  right : DifferentiableAt ℝ g 0
  val : f 0 = g 0
  rate : deriv f 0 = deriv g 0

namespace Same
variable {f g h k : ℝ → ℝ}

theorem of_flat (hf : DifferentiableAt ℝ f 0) (hg : DifferentiableAt ℝ g 0)
    (he : Flat (fun t => f t - g t)) : Same f g :=
  ⟨hf,hg,sub_eq_zero.mp he.1,sub_eq_zero.mp ((hf.hasDerivAt.sub hg.hasDerivAt).unique he.2)⟩

theorem symm (h : Same f g) : Same g f := ⟨h.right,h.left,h.val.symm,h.rate.symm⟩

theorem trans (a : Same f g) (b : Same g h) : Same f h :=
  ⟨a.left,b.right,a.val.trans b.val,a.rate.trans b.rate⟩

theorem congr (a : Same f g) (hf : h =ᶠ[𝓝 0] f) (hg : k =ᶠ[𝓝 0] g) : Same h k :=
  ⟨a.left.congr_of_eventuallyEq hf,a.right.congr_of_eventuallyEq hg,
    hf.eq_of_nhds.trans (a.val.trans hg.eq_of_nhds.symm),
    hf.deriv_eq.trans (a.rate.trans hg.deriv_eq.symm)⟩

theorem times (a : Same f g) (hh : DifferentiableAt ℝ h 0) :
    Same (fun s => h s*f s) (fun s => h s*g s) := by
  refine ⟨hh.mul a.left,hh.mul a.right,congrArg (h 0 * ·) a.val,?_⟩
  rw [(hh.hasDerivAt.fun_mul a.left.hasDerivAt).deriv,(hh.hasDerivAt.fun_mul a.right.hasDerivAt).deriv,
    a.val,a.rate]

end Same

theorem det (q : Co) (z y u : Plane) :
    ⟪R z,u⟫ * q y - ⟪R y,u⟫ * q z = ⟪R z,y⟫ * q u := by
  have he : ⟪R z,u⟫ • y - ⟪R y,u⟫ • z = ⟪R z,y⟫ • u := by
    apply Isosceles.coords <;>
      simp only [map_sub,map_smul,smul_eq_mul,dot,rx,ry] <;> ring
  simpa only [map_sub,map_smul,smul_eq_mul] using congrArg q he

theorem det_rate {q : ℝ → Co} {z y u : ℝ → Plane}
    (hq : DifferentiableAt ℝ q 0) (hz : DifferentiableAt ℝ z 0) (hy : DifferentiableAt ℝ y 0)
    (hu : DifferentiableAt ℝ u 0) (ht : Flat (fun t => q t (u t))) :
    Same (fun t => ⟪R (z t),u t⟫ * q t (y t)) (fun t => ⟪R (y t),u t⟫ * q t (z t)) := by
  have hr := R.differentiableAt.comp 0 hz
  have hl := R.differentiableAt.comp 0 hy
  refine Same.of_flat ((hr.inner ℝ hu).mul (hq.clm_apply hy))
    ((hl.inner ℝ hu).mul (hq.clm_apply hz)) ?_
  apply (ht.mul (hr.inner ℝ hy)).congr
  exact Eventually.of_forall fun _ => det _ _ _ _

theorem annihilate {p m : ℝ → Co} (hp : DifferentiableAt ℝ p 0)
    (hm : DifferentiableAt ℝ m 0) (L : U 2 → ℝ → Plane) (hL : ∀ w, DifferentiableAt ℝ (L w) 0)
    {v : Plane} (hv : p 0 v ≠ 0) (hs : ∀ z, ∃ w, ∃ t : ℝ, z = L w 0 + t • v)
    (h₁ : ∀ w, Flat (fun s => p s (L w s))) (h₂ : ∀ w, Flat (fun s => m s (L w s))) :
    Flat (fun s => m s (rot (p s))) := by
  obtain ⟨a,b,ha,hb⟩ := moving hs hv hL hp.hasDerivAt hm.hasDerivAt h₁ h₂
  have hr := rot.hasFDerivAt.comp_hasDerivAt 0 hp.hasDerivAt
  have hz := (hp.hasDerivAt.clm_apply hr).unique ((hasDerivAt_const _ (0:ℝ)).congr_of_eventuallyEq
    (Eventually.of_forall fun t => rot_zero (p t)))
  have ht := hm.hasDerivAt.clm_apply hr
  simp only [comp_apply,ha,hb,add_apply,smul_apply,smul_eq_mul,rot_zero,mul_zero,add_zero] at ht
  simp only [comp_apply] at hz
  rw [← mul_add,hz,mul_zero] at ht
  exact ⟨by simp [ha,rot_zero],ht⟩

end MinkowskiBilliard.V3.Triangle.Regular
