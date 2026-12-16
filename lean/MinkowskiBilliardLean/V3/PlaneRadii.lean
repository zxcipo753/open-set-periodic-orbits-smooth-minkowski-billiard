module

public import MinkowskiBilliardLean.V3.PlaneSpin

/-! The transverse Hessian coefficient converges to one with zero first derivative. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff RealInnerProductSpace
namespace MinkowskiBilliard.V3.Triangle.Regular



open Tilt

theorem sphereJet {u : ℕ → Side 2} {x v : Plane}
    (h : Tendsto (fun i => (u i).dir 0) along (𝓝 x))
    (hd : Tendsto (fun i => (u i).spin) along (𝓝 v)) :
    Jet (fun i => (u i).dir) x v := Jet.mk' (fun i => (u i).dirD) h hd

namespace Run
variable (f : Run)

theorem radius {u : ℕ → Side 2} {x v : Plane} (hx : ‖x‖ = 1)
    (h : Tendsto (fun i => (u i).dir 0) along (𝓝 x))
    (hd : Tendsto (fun i => (u i).spin) along (𝓝 v)) :
    Jet (fun i => rad (f.p i).F (u i)) 1 0 := by
  have hv : ⟪x,v⟫ = 0 := lim_eq (h.inner hd) tendsto_const_nhds (fun i => (u i).orth)
  have he := split_unit hx v
  rw [hv,zero_smul,zero_add] at he
  have hj := f.jets (fun i => (u i).unit) hx h
  have hH : Jet (fun i t => H (f.p i).F ((u i).dir t)) (H f.G x) (fderiv ℝ (H f.G) x v) :=
    Jet.mk' (fun i => (u i).matrixD (f.p i).norm) hj.2.1 (hj.2.2 hd)
  have hR := (sphereJet (u := u) h hd).linear R
  have hh := (hH.eval hR).eval hR
  have h₁ : fderiv ℝ (H f.G) x v (R x) (R x) = 0 := by
    conv_lhs => arg 1; arg 1; arg 2; rw [he]
    rw [map_smul,smul_apply,smul_apply,smul_eq_mul,
      round_rate f.smooth f.round hx (unitR hx) (ortho x),neg_apply,round_unit f.round hx,
      ortho,neg_zero,mul_zero]
  have h₂ : H f.G x (R v) (R x) = 0 := by
    rw [round_eval f.smooth f.round hx,preserve,real_inner_comm x v,hv,ortho,mul_zero,sub_zero]
  rw [add_apply,h₁,h₂,zero_add,zero_add,round_tangent f.smooth f.round hx (ortho x),
    innerSL_apply_apply,real_inner_self_eq_norm_sq,unitR hx,one_pow,innerSL_apply_apply,
    preserve,hv] at hh
  exact hh

theorem ax_jet : Jet (fun i => ax (f.p i)) (-f.g) f.m := by
  have h := (Jet.const f.ln).eval (sphereJet (u := fun i => (f.p i).x) f.lx f.lx')
  rw [zero_apply,zero_add,sub_apply,sub_apply,innerSL_apply_apply,innerSL_apply_apply,
    innerSL_apply_apply,innerSL_apply_apply,ortho,sub_zero,real_inner_self_eq_norm_sq,
    f.hx,one_pow,real_inner_comm f.x f.z,real_inner_comm (R f.x) f.z,← neg_sub] at h
  exact h

theorem az_jet : Jet (fun i => az (f.p i)) f.g (-f.m) := by
  have h := (Jet.const f.ln).eval (sphereJet (u := fun i => (f.p i).z) f.lz f.lz')
  rw [zero_apply,zero_add,sub_apply,sub_apply,innerSL_apply_apply,innerSL_apply_apply,
    innerSL_apply_apply,innerSL_apply_apply,inner_neg_right,inner_neg_right,ortho,
    real_inner_self_eq_norm_sq,f.hz,one_pow,skew,neg_zero,zero_sub,neg_neg] at h
  exact h

end Run

end MinkowskiBilliard.V3.Triangle.Regular
