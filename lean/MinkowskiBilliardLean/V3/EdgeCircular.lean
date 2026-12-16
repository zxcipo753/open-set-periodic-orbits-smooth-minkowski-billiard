module

public import MinkowskiBilliardLean.V3.EdgeRates

@[expose] public section
noncomputable section
open Set Filter Topology Function Real
open scoped ContDiff RealInnerProductSpace
namespace MinkowskiBilliard.V3.Triangle.Regular.Edge

open Tilt

namespace Data
variable (d : Data) {q : Ang}

theorem lfx : TwoD (fun i => (d.m i).fx) d.c.fx q := (d.lr dX).mul d.lnx
theorem lfz : TwoD (fun i => (d.m i).fz) d.c.fz q := (d.lr dZ).mul d.lnz

theorem lfL (h : 0 < 1+cos (X q-Y q)) : TwoD (fun i => (d.m i).fl) d.c.fl q := by
  have hn : d.c.bx q ≠ 0 := by
    rw [Model.bx,Model.B,d.pEq,d.pEq,sub_self,cos_zero,← cos_neg (Y q-X q),neg_sub]
    exact h.ne'
  exact (TwoD.fixed (x := q) (dY.sub dZ).sin.contDiffAt).mul (d.lby.div d.lbx hn)

theorem lfR (h : |Y q-Z q| < π) : TwoD (fun i => (d.m i).fr) d.c.fr q := by
  have hn : d.c.jz q ≠ 0 := by
    rw [Model.jz,d.rEq,momentSymm];exact (momentPos h).ne'
  exact (TwoD.fixed (x := q) (dY.sub dX).sin.contDiffAt).mul (d.ljy.div d.ljz hn)

theorem fxCircle (q : Ang) : d.c.fx q = 1+cos (X q-Z q) := by
  rw [Model.fx,Model.nx,Model.N,d.rEq,one_mul,d.pEq,d.pEq,sub_self,cos_zero,
    ← cos_neg (Z q-X q),neg_sub]
theorem fzCircle (q : Ang) : d.c.fz q = 1+cos (X q-Z q) := by
  rw [Model.fz,Model.nz,Model.N,d.rEq,one_mul,d.pEq,d.pEq,sub_self,cos_zero,add_comm]

theorem flatF (hx : X q = 0) (hz : Z q = 0) :
    fderiv ℝ d.c.fx q = 0 ∧ fderiv ℝ d.c.fz q = 0 := by
  have hf : d.c.fx = d.c.fz := funext fun t => (d.fxCircle _).trans (d.fzCircle _).symm
  suffices fderiv ℝ d.c.fx q = 0 by rw [← hf];exact ⟨this,this⟩
  apply ContinuousLinearMap.ext
  intro v
  have hd := (d.lfx (q := q)).base
  have hh := ((show DifferentiableAt ℝ d.c.fx (straight q v 0) by rwa [straight0]).hasFDerivAt.comp_hasDerivAt 0 (straightD _ _))
  rw [straight0] at hh
  have a : HasDerivAt (fun t => X (straight q v t)) (X v) 0 := (lineT _).rate.const_add _
  have b : HasDerivAt (fun t => Z (straight q v t)) (Z v) 0 := (lineT _).rate.const_add _
  have h := (a.fun_sub b).cos.const_add 1
  rw [straight0,hx,hz,sub_zero,sin_zero,neg_zero,zero_mul] at h
  exact hh.unique (h.congr_of_eventuallyEq (Eventually.of_forall fun _ => d.fxCircle _))

theorem flCircle (h : 0 < 1+cos (X q-Y q)) : d.c.fl =ᶠ[𝓝 q] Tn := by
  filter_upwards [((continuous_const (y := (1:ℝ))).add
    (continuous_cos.comp (dX.continuous.sub dY.continuous))).continuousAt.eventually
      (lt_mem_nhds h)] with v hv
  rw [Model.fl,Model.byy,Model.bx,Model.B,Model.B,d.pEq,d.pEq,d.pEq,d.pEq,
    sub_self,sub_self,cos_zero,← cos_neg (Y v-X v),neg_sub,add_comm (cos _),
    div_self (show 1+cos (X v-Y v) ≠ 0 from hv.ne'),mul_one]

theorem frCircle (h : |Y q-Z q| < π) : d.c.fr =ᶠ[𝓝 q] Uc := by
  filter_upwards [(dY.continuous.sub dZ.continuous).abs.continuousAt.eventually
    (gt_mem_nhds h)] with v hv
  rw [Model.fr,Model.jy,Model.jz,d.rEq,momentSymm (Z v) (Y v),
    div_self (momentPos (x := Y v) (y := Z v) hv).ne',mul_one]
end Data

theorem derivSine {q : Ang} (a b : Ang →L[ℝ] ℝ) (v : Ang) :
    fderiv ℝ (fun t => sin (a t-b t)) q v = cos (a q-b q)*(a v-b v) := by
  have h : DifferentiableAt ℝ (fun t => sin (a t-b t)) (straight q v 0) :=
    ((a.differentiableAt.sub b.differentiableAt).hasFDerivAt.sin).differentiableAt
  have hh := h.hasFDerivAt.comp_hasDerivAt 0 (straightD q v)
  have hk := ((a.hasFDerivAt.comp_hasDerivAt 0 (straightD q v)).fun_sub
    (b.hasFDerivAt.comp_hasDerivAt 0 (straightD q v))).sin
  rw [straight0] at hh
  simp only [comp_apply,straight0] at hk
  exact hh.unique hk

end MinkowskiBilliard.V3.Triangle.Regular.Edge
