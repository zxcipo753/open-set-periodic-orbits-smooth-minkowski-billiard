module

public import MinkowskiBilliardLean.V3.EdgeAngles

@[expose] public section
noncomputable section
open Set Filter Topology Function Real
open scoped ContDiff RealInnerProductSpace
namespace MinkowskiBilliard.V3.Triangle.Regular.Edge

open Tilt

structure Orbit where
  p : Track 2
  safe : Safe p
  ord : Arranged p
  third : Third p
  g : ℝ → Ang
  sm : ContDiffAt ℝ ∞ g 0
  as' : |X (g 0)| ≤ π
  at' : |Y (g 0)| ≤ π
  zero : Z (g 0) = 0
  rays : ∀ᶠ u in 𝓝 0, ray (p.z.dir 0) (X (g u)) = -p.x.dir u ∧
    ray (p.z.dir 0) (Z (g u)) = p.z.dir u ∧ ray (p.z.dir 0) (Y (g u)) = p.y.dir u
  speeds : deriv g =ᶠ[𝓝 0] fun u => (velocityAngle p.x u,velocityAngle p.z u,velocityAngle p.y u)
  one : angular p.x = 1

theorem orbit (p : Track 2) (hs : Safe p) (ho : Arranged p) (ht : Third p)
    (hx : p.x.spin = R (p.x.dir 0)) : ∃ o : Orbit, o.p = p := by
  obtain ⟨s,hs',he⟩ := rayExists p.z.unit (show ‖-p.x.dir 0‖ = 1 by rw [norm_neg,p.x.unit])
  obtain ⟨t,ht',hf⟩ := rayExists p.z.unit p.y.unit
  obtain ⟨x,dx,bx,rx',vx⟩ := anglePath p.z.unit (v := fun u => -p.x.dir u)
    (direction_smooth p.x).neg ((unit_near p.x).mono fun _ h => by rw [norm_neg,h]) he
  obtain ⟨z,dz,bz,rz',vz⟩ := anglePath p.z.unit (direction_smooth p.z) (unit_near p.z) (ray0 _)
  obtain ⟨y,dy,by',ry',vy⟩ := anglePath p.z.unit (direction_smooth p.y) (unit_near p.y) hf
  refine ⟨⟨p,hs,ho,ht,fun u => (x u,z u,y u),dx.prodMk (dz.prodMk dy),
    by simpa [X,bx],by simpa [Y,by'],bz,rx'.and (rz'.and ry'),?_,?_⟩,rfl⟩
  · filter_upwards [vx,vz,vy,(dx.of_le (by simp : (1:ℕ∞ω) ≤ ∞)).eventually (by simp),
      (dz.of_le (by simp : (1:ℕ∞ω) ≤ ∞)).eventually (by simp),
      (dy.of_le (by simp : (1:ℕ∞ω) ≤ ∞)).eventually (by simp)] with u hu hv hw h k l
    rw [((h.differentiableAt one_ne_zero).hasDerivAt.prodMk
      ((k.differentiableAt one_ne_zero).hasDerivAt.prodMk (l.differentiableAt one_ne_zero).hasDerivAt)).deriv,
      hu,hv,hw,map_neg,deriv.fun_neg,inner_neg_left,inner_neg_right,neg_neg];rfl
  rw [angular,hx,real_inner_self_eq_norm_sq,unitR p.x.unit,one_pow]

namespace Orbit
variable (o : Orbit)
def m : Model := ⟨o.p.F,o.p.z.dir 0,o.p.norm,o.p.z.unit⟩
def s := X (o.g 0)
def t := Y (o.g 0)
def w := angular o.p.z
def v := angular o.p.y
def r0 := o.p.y.len 0/o.p.x.len 0
def d0 := o.p.z.len 0/o.p.x.len 0

theorem base : o.g 0 = pt o.s o.t := by
  change _ = ((o.g 0).1,0,(o.g 0).2.2)
  exact Prod.ext rfl (Prod.ext o.zero rfl)

theorem speed : deriv o.g 0 = vel o.w o.v := by
  rw [o.speeds.eq_of_nhds]
  change (angular o.p.x,o.w,o.v) = _
  rw [o.one];rfl

theorem closed : ∀ᶠ u in 𝓝 0,
    o.p.x.len u • ray o.m.e (X (o.g u)) =
      o.p.y.len u • ray o.m.e (Y (o.g u)) + o.p.z.len u • ray o.m.e (Z (o.g u)) := by
  filter_upwards [o.rays,o.p.x.lenD.continuousAt.eventually_ne o.p.x.pos.ne',
    o.p.y.lenD.continuousAt.eventually_ne o.p.y.pos.ne',
    o.p.z.lenD.continuousAt.eventually_ne o.p.z.pos.ne'] with u h hx hy hz
  rw [show o.m.e = o.p.z.dir 0 from rfl,h.1,h.2.1,h.2.2,smul_neg,
    Side.dir,Side.dir,Side.dir,smul_inv_smul₀ hx,smul_inv_smul₀ hy,smul_inv_smul₀ hz]
  apply neg_eq_of_add_eq_zero_right
  rw [← add_assoc,o.p.closed]

theorem sine : ∀ᶠ u in 𝓝 0,
    o.p.x.len u*S (o.g u) = o.p.y.len u*Tn (o.g u) ∧
    o.p.x.len u*Uc (o.g u) = o.p.z.len u*Tn (o.g u) := by
  filter_upwards [o.closed] with u h
  have a := congrArg (fun v => ⟪R (ray o.m.e (Z (o.g u))),v⟫) h
  have b := congrArg (fun v => ⟪R (ray o.m.e (Y (o.g u))),v⟫) h
  simp only [inner_add_right,real_inner_smul_right,rayDet o.m.unit,sub_self,sin_zero,
    mul_zero,zero_add,add_zero] at a b
  refine ⟨a,?_⟩
  unfold Uc Tn
  rw [← neg_inj,← mul_neg,← mul_neg,← sin_neg,← sin_neg,neg_sub,neg_sub]
  exact b
end Orbit
end MinkowskiBilliard.V3.Triangle.Regular.Edge
