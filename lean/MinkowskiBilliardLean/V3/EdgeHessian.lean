module

public import MinkowskiBilliardLean.V3.EdgeLinear

@[expose] public section
noncomputable section
open Set Filter Topology Function Real
open scoped ContDiff RealInnerProductSpace
namespace MinkowskiBilliard.V3.Triangle.Regular.Edge

open Tilt

def straight (q v : Ang) (t : ℝ) := q + line v t
theorem straightD (q v : Ang) : HasDerivAt (straight q v) v 0 :=
  (lineD v).const_add q
@[simp] theorem straight0 (q v : Ang) : straight q v 0 = q := by simp [straight]

def basic (q : Ang) := 2*(1+cos (X q-Z q))^3 - 2*(cos (X q)+cos (Z q))^3
def slope (q v : Ang) :=
  2*(3*(1+cos (X q-Z q))^2*(-sin (X q-Z q)*(X v-Z v))) -
  2*(3*(cos (X q)+cos (Z q))^2*(-sin (X q)*X v + -sin (Z q)*Z v))

theorem basicGrad (q v : Ang) :
    fderiv ℝ basic q v = slope q v := by
  have hd : ContDiff ℝ 2 basic := by
    unfold basic
    have hx := dX;have hz := dZ
    fun_prop
  have h := ((hd.differentiable (by norm_num) _).hasFDerivAt.comp_hasDerivAt 0
    (straightD q v))
  rw [straight0] at h
  have hx : HasDerivAt (fun t => X (straight q v t)) (X v) 0 :=
    (lineT (X v)).rate.const_add (X q)
  have hz : HasDerivAt (fun t => Z (straight q v t)) (Z v) 0 :=
    (lineT (Z v)).rate.const_add (Z q)
  have k := (((((hx.fun_sub hz).cos.const_add 1).pow 3).const_mul 2).fun_sub
    (((hx.cos.fun_add hz.cos).pow 3).const_mul 2))
  simp only [straight0] at k
  exact (h.unique k).trans (by unfold slope;norm_num)

theorem basicDiff {q : Ang} (hx : X q = 0) (hz : Z q = 0) :
    fderiv ℝ basic q = 0 := by
  apply ContinuousLinearMap.ext
  intro v
  simp [basicGrad,slope,hx,hz]

theorem basicHess {q : Ang} (hx : X q = 0) (hz : Z q = 0) (v w : Ang) :
    fderiv ℝ (fderiv ℝ basic) q v w = 24*(X v*Z w+Z v*X w) := by
  have hd : ContDiff ℝ 2 basic := by
    unfold basic
    have hx' := dX;have hz' := dZ
    fun_prop
  have hh := ((((hd.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt
    0 (straightD q v)).clm_apply (hasDerivAt_const _ w))
  rw [straight0,map_zero,add_zero] at hh
  have h : HasDerivAt (fun t => X (straight q v t)) (X v) 0 :=
    (lineT (X v)).rate.const_add (X q)
  have k : HasDerivAt (fun t => Z (straight q v t)) (Z v) 0 :=
    (lineT (Z v)).rate.const_add (Z q)
  have u := h.fun_sub k
  have H := (((((u.cos.const_add 1).pow 2).const_mul 3).fun_mul
    (u.sin.neg.mul_const (X w-Z w))).const_mul 2).fun_sub
    (((((h.cos.fun_add k.cos).pow 2).const_mul 3).fun_mul
    ((h.sin.neg.mul_const (X w)).fun_add (k.sin.neg.mul_const (Z w)))).const_mul 2)
  have he := hh.unique (H.congr_of_eventuallyEq
    (Eventually.of_forall fun t => basicGrad (straight q v t) w))
  simp only [Pi.pow_apply,Pi.neg_apply,straight0,hx,hz,sub_zero,cos_zero,sin_zero] at he
  rw [he];norm_num;ring

theorem Data.coreEq (d : Data) : d.c.core 2 = basic :=
  funext (d.c.circle_core d.round)

theorem Data.flatErr (d : Data) {q : Ang} (h : |Y q-Z q| < π) (hb : 0 < 1+cos (X q-Y q)) :
    d.c.err =ᶠ[𝓝 q] fun _ => 0 := by
  filter_upwards [(dY.continuous.sub dZ.continuous).abs.continuousAt.eventually (gt_mem_nhds h),
    ((continuous_const (y := (1:ℝ))).add (continuous_cos.comp (dX.continuous.sub dY.continuous))).continuousAt.eventually
      (lt_mem_nhds hb)] with p hp hq
  exact d.c.circle_err d.round p hp hq

end MinkowskiBilliard.V3.Triangle.Regular.Edge
