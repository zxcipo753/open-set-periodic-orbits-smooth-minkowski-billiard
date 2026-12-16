module

public import MinkowskiBilliardLean.V3.EdgeShape
public import MinkowskiBilliardLean.ActualTurns

@[expose] public section
noncomputable section
open Set Filter Topology Function Real
open scoped ContDiff RealInnerProductSpace
namespace MinkowskiBilliard.V3.Triangle.Regular.Edge

open Tilt

theorem rNeg {F : Gauge 2} (hf : SmoothNorm F) {x : Plane} (h : x ≠ 0) : r F (-x) = r F x := by
  have he : (fun y => momentum F (-y)) =ᶠ[𝓝 x] fun y => -momentum F y :=
    (eventually_ne_nhds h).mono fun _ hy => Circular.momentum_neg hf hy
  have hh := ((hf.momentum_diff (neg_ne_zero.mpr h)).hasFDerivAt.comp
    (f := fun y => -y) x (hasFDerivAt_id x).neg).unique
      ((hf.momentum_diff h).hasFDerivAt.neg.congr_of_eventuallyEq he)
  have h' := DFunLike.congr_fun hh (R x)
  change H F (-x) (-(R x)) = -(H F x (R x)) at h'
  rw [r,r,map_neg,h',neg_apply,map_neg,neg_neg]

namespace Orbit
variable (o : Orbit)
structure Match (u : ℝ) : Prop where
  nx : N o.p u (o.p.x.dir u) = -o.m.nx (o.g u)
  nz : N o.p u (o.p.z.dir u) = o.m.nz (o.g u)
  n0 : nn o.p u = o.m.n0 (o.g u)
  bx : B o.p u (o.p.x.dir u) = o.m.bx (o.g u)
  byy : B o.p u (o.p.y.dir u) = -o.m.byy (o.g u)
  cy : C o.p u (o.p.y.dir u) = o.m.cy (o.g u)
  cz : C o.p u (o.p.z.dir u) = -o.m.cz (o.g u)
  lx : rad o.p.F o.p.x u = o.m.L (X (o.g u))
  lz : rad o.p.F o.p.z u = o.m.L (Z (o.g u))
  ly : rad o.p.F o.p.y u = o.m.L (Y (o.g u))
  px : per o.p u = o.p.x.len u*o.m.nx (o.g u) + o.p.y.len u*o.m.cy (o.g u)
  pz : per o.p u = o.p.z.len u*o.m.nz (o.g u) + o.p.y.len u*o.m.byy (o.g u)

theorem matchesNear : ∀ᶠ u in 𝓝 0, o.Match u := by
  let p := o.p
  filter_upwards [o.rays,p.x.momentum_eq p.norm,p.y.momentum_eq p.norm,p.z.momentum_eq p.norm,
    p.x.smooth.continuousAt.eventually_ne p.x.nz,p.y.smooth.continuousAt.eventually_ne p.y.nz,
    p.z.smooth.continuousAt.eventually_ne p.z.nz,unit_near p.x] with u h hx hy hz ex ey' ez' ux
  have ax' : o.p.x.len u • o.p.x.dir u = o.p.x.edge u := smul_inv_smul₀ (norm_pos_iff.mpr ex).ne' _
  have ay' : o.p.y.len u • o.p.y.dir u = o.p.y.edge u := smul_inv_smul₀ (norm_pos_iff.mpr ey').ne' _
  have az' : o.p.z.len u • o.p.z.dir u = o.p.z.edge u := smul_inv_smul₀ (norm_pos_iff.mpr ez').ne' _
  have hx' : o.p.x.dir u ≠ 0 := norm_ne_zero_iff.mp (ux.trans_ne one_ne_zero)
  have evalLen (x : Side 2) (hh : x.len u • x.dir u = x.edge u) (L : Co) :
      x.len u * L (x.dir u) = L (x.edge u) := by rw [← hh,map_smul,smul_eq_mul]
  have ej (x : Side 2) (h : x.edge u ≠ 0) := o.p.norm.euler h
  have px' (x : Side 2) := congrArg (momentum o.p.F (x.edge u)) (o.p.closed u)
  have key : N o.p u (o.p.x.dir u) = -o.m.nx (o.g u) ∧
      N o.p u (o.p.z.dir u) = o.m.nz (o.g u) ∧ nn o.p u = o.m.n0 (o.g u) ∧
      B o.p u (o.p.x.dir u) = o.m.bx (o.g u) ∧ B o.p u (o.p.y.dir u) = -o.m.byy (o.g u) ∧
      C o.p u (o.p.y.dir u) = o.m.cy (o.g u) ∧ C o.p u (o.p.z.dir u) = -o.m.cz (o.g u) := by
    dsimp only [p] at hx hy hz
    simp only [nn,ev,ref,N,B,C,jump,sub_apply,hx,hy,hz,Model.nx,Model.nz,Model.n0,Model.bx,
      Model.byy,Model.cy_eq,Model.cz_eq,Model.N,Model.B,Model.P,proj,m,h.1,h.2.1,h.2.2,
      ray0,Circular.momentum_neg o.p.norm hx',map_neg,neg_apply]
    repeat' first | constructor | ring
  obtain ⟨h1,h2,h3,h4,h5,h6,h7⟩ := key
  refine ⟨h1,h2,h3,h4,h5,h6,h7,?_,?_,?_,?_,?_⟩
  · rw [Model.L,rho,m];dsimp only;rw [h.1,rNeg o.p.norm hx'];rfl
  · rw [Model.L,rho,m];dsimp only;rw [h.2.1];rfl
  · rw [Model.L,rho,m];dsimp only;rw [h.2.2];rfl
  · rw [← neg_eq_iff_eq_neg.mpr h1,← h6,per,N,C,jump,jump,sub_apply,sub_apply,
      mul_neg]
    have k := px' o.p.z
    simp only [map_add,map_zero] at k
    simp only [mul_sub,evalLen o.p.x ax',evalLen o.p.y ay']
    linarith [ej o.p.x ex,ej o.p.y ey',ej o.p.z ez']
  rw [← h2,← neg_eq_iff_eq_neg.mpr h5,per,N,B,jump,jump,sub_apply,sub_apply]
  have k := px' o.p.x
  simp only [map_add,map_zero] at k
  simp only [mul_neg,mul_sub,evalLen o.p.z az',evalLen o.p.y ay']
  linarith [ej o.p.x ex,ej o.p.y ey',ej o.p.z ez']
end Orbit

end MinkowskiBilliard.V3.Triangle.Regular.Edge
