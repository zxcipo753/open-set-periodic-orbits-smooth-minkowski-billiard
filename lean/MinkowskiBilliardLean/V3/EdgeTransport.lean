module

public import MinkowskiBilliardLean.V3.EdgeObstruction

@[expose] public section
noncomputable section
open Set Filter Topology Function Real
open scoped ContDiff RealInnerProductSpace
namespace MinkowskiBilliard.V3.Triangle.Regular.Edge

open Tilt

structure Congr (f g : ℝ → ℝ) : Prop where
  l : ContDiffAt ℝ ∞ f 0
  r : ContDiffAt ℝ ∞ g 0
  v : VanishThrough (fun t => f t - g t) 0 2

namespace Congr
variable {f g u v : ℝ → ℝ}
theorem same (h : ContDiffAt ℝ ∞ f 0) : Congr f f := by
  refine ⟨h,h,?_⟩
  intro j _
  simp

theorem mul (h : Congr f g) (k : Congr u v) :
    Congr (fun t => f t * u t) (fun t => g t * v t) := by
  have ha := h.v.bilinear_left (ContinuousLinearMap.mul ℝ ℝ) (h.l.sub h.r) k.l
  have hb := k.v.bilinear_left (ContinuousLinearMap.mul ℝ ℝ) (k.l.sub k.r) h.r
  refine ⟨h.l.mul k.l,h.r.mul k.r,?_⟩
  apply (ha.add ((h.l.sub h.r).mul k.l) ((k.l.sub k.r).mul h.r) hb).congr
  filter_upwards with t
  change (f t-g t)*u t+(u t-v t)*g t = _
  ring

theorem add (h : Congr f g) (k : Congr u v) :
    Congr (fun t => f t + u t) (fun t => g t + v t) := by
  refine ⟨h.l.add k.l,h.r.add k.r,?_⟩
  apply (h.v.add (h.l.sub h.r) (k.l.sub k.r) k.v).congr
  filter_upwards with t
  ring

theorem eq (h : Congr f g) (hf : f =ᶠ[𝓝 0] u) (hg : g =ᶠ[𝓝 0] v) : Congr u v :=
  ⟨h.l.congr_of_eventuallyEq hf.symm,h.r.congr_of_eventuallyEq hg.symm,h.v.congr (hf.sub hg)⟩

theorem trans (h : Congr f g) (k : Congr g v) : Congr f v := by
  refine ⟨h.l,k.r,?_⟩
  apply (h.v.add (h.l.sub h.r) (k.l.sub k.r) k.v).congr
  filter_upwards with t;ring

theorem symm (h : Congr f g) : Congr g f := by
  refine ⟨h.r,h.l,?_⟩
  apply h.v.neg.congr
  filter_upwards with t;ring
end Congr

def cr (x w : ℝ → Plane) (t : ℝ) := ⟪R (x t),w t⟫
def ev (j : ℝ → Co) (x : ℝ → Plane) (t : ℝ) := j t (x t)
variable {x y w : ℝ → Plane} {j : ℝ → Co}

theorem crS (hx : ContDiffAt ℝ ∞ x 0) (hw : ContDiffAt ℝ ∞ w 0) :
    ContDiffAt ℝ ∞ (cr x w) 0 := (R.contDiff.contDiffAt.comp 0 hx).inner ℝ hw

theorem transport (hx : ContDiffAt ℝ ∞ x 0) (hy : ContDiffAt ℝ ∞ y 0)
    (hw : ContDiffAt ℝ ∞ w 0) (hj : ContDiffAt ℝ ∞ j 0)
    (hv : VanishThrough (ev j w) 0 2) (ha : cr y w 0 ≠ 0) (hb : ev j y 0 ≠ 0) :
    Congr (fun t => cr x w t / cr y w t) (fun t => ev j x t / ev j y t) := by
  have hs : ContDiffAt ℝ ∞ (ev j y) 0 := hj.clm_apply hy
  have ht := crS hy hw
  refine ⟨(crS hx hw).div ht ha,(hj.clm_apply hx).div hs hb,?_⟩
  apply (hv.bilinear_left (ContinuousLinearMap.mul ℝ ℝ) (hj.clm_apply hw)
    ((crS hx hy).div (ht.mul hs) (mul_ne_zero ha hb))).congr
  filter_upwards [ht.continuousAt.eventually_ne ha,hs.continuousAt.eventually_ne hb] with t h₁ h₂
  change ev j w t * (cr x y t / (cr y w t * ev j y t)) = _
  have hh : cr x w t * ev j y t - cr y w t * ev j x t = cr x y t * ev j w t := det _ _ _ _
  field_simp
  linarith

end MinkowskiBilliard.V3.Triangle.Regular.Edge
