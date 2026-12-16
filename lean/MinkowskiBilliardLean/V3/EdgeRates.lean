module

public import MinkowskiBilliardLean.V3.EdgeTests

@[expose] public section
noncomputable section
open Set Filter Topology Function Real
open scoped ContDiff RealInnerProductSpace
namespace MinkowskiBilliard.V3.Triangle.Regular.Edge

open Tilt

namespace Model
variable (m : Model)
def fx (q : Ang) := m.L (X q) * m.nx q
def fz (q : Ang) := m.L (Z q) * m.nz q
def fl (q : Ang) := Tn q * (m.byy q / m.bx q)
def fr (q : Ang) := Uc q * (m.jy q / m.jz q)
end Model

theorem replaceN (p : Track 2) (x : Side 2) {μ : ℝ} (h : deriv (N p) 0 = μ • N p 0) :
    Same (fun t => (1 + μ*t) * N p 0 (x.dir t)) (fun t => N p t (x.dir t)) := by
  have hd := x.dirD
  have hf : DifferentiableAt ℝ (N p) 0 := (jumpD p.norm p.z p.x).differentiableAt
  have hl := ((hasDerivAt_id' (0:ℝ)).const_mul μ).const_add 1
  have hr := (N p 0).hasFDerivAt.comp_hasDerivAt 0 hd
  have hb := hl.fun_mul hr
  have hc := hf.hasDerivAt.clm_apply hd
  refine ⟨hb.differentiableAt,hc.differentiableAt,by simp,?_⟩
  rw [hc.deriv,h]
  exact (hb.deriv.trans (by simp [smul_apply,add_comm]))

namespace Orbit
variable (o : Orbit)
theorem reflect :
    Same (fun t => velocityAngle o.p.z t * o.m.fz (o.g t))
      (fun t => velocityAngle o.p.x t * (-o.m.fx (o.g t))) := by
  let p := o.p
  obtain ⟨μ,hμ⟩ := n_rate p
  have h (x : Side 2) := (replaceN p x hμ).times ((radD p.norm x).mul (da x))
  have hr := (reflection_jet p).times
    ((((hasDerivAt_id' (0:ℝ)).const_mul μ).const_add 1).differentiableAt)
  have hh := (h p.z).symm.trans ((hr.congr (h := fun t => rad p.F p.z t * velocityAngle p.z t *
      ((1+μ*t)*N p 0 (p.z.dir t))) (k := fun t => rad p.F p.x t * velocityAngle p.x t *
      ((1+μ*t)*N p 0 (p.x.dir t))) (by filter_upwards with t;unfold az;ring)
      (by filter_upwards with t;unfold ax;ring)).trans (h p.x))
  dsimp only [p] at hh
  apply hh.congr
  · filter_upwards [o.matchesNear] with t ht
    rw [Pi.mul_apply,ht.nz,ht.lz,Model.fz];ring
  filter_upwards [o.matchesNear] with t ht
  rw [Pi.mul_apply,ht.nx,ht.lx,Model.fx];ring

theorem close :
    Same (fun t => velocityAngle o.p.y t * S (o.g t))
      (fun t => velocityAngle o.p.x t * o.m.fl (o.g t) +
        velocityAngle o.p.z t * o.m.fr (o.g t)) := by
  have hc := closing_jet o.p o.safe.2.2.2.1 o.safe.2.2.2.2
  have hd : DifferentiableAt ℝ (fun t => -(Tn (o.g t))/o.p.x.len t) 0 :=
    ((o.sm.snd.snd.sub o.sm.snd.fst).sin.neg.differentiableAt (by simp)).div
      o.p.x.lenD.differentiableAt o.p.x.pos.ne'
  apply (hc.times hd).congr
  · filter_upwards [o.sine,o.p.x.lenD.continuousAt.eventually_ne o.p.x.pos.ne'] with t ht hx
    field_simp
    linear_combination velocityAngle o.p.y t * ht.1
  filter_upwards [o.sine,o.matchesNear,o.nearT,o.p.x.lenD.continuousAt.eventually_ne
    o.p.x.pos.ne'] with t ht h ht' hx
  have hn : Y (o.g t)-Z (o.g t) ≠ 0 := by intro e;apply ht';rw [Tn,e,sin_zero]
  have hj : o.m.cy (o.g t) / o.m.cz (o.g t) = o.m.jy (o.g t)/o.m.jz (o.g t) := by
    rw [Model.cz,Model.cy,mul_div_mul_left _ _ (pow_ne_zero 2 hn)]
  rw [h.byy,h.bx,h.cy,h.cz,Model.fl,Model.fr,← hj]
  rw [show Uc (o.g t) = o.p.z.len t*Tn (o.g t)/o.p.x.len t from
    (eq_div_iff hx).mpr ((mul_comm _ _).trans ht.2)]
  simp only [div_eq_mul_inv,inv_neg]
  field_simp
  ring

theorem zAcc : deriv (velocityAngle o.p.z) 0 = o.α + o.c0*o.w := by
  have h := cz.hasFDerivAt.comp_hasDerivAt 0 o.ddg
  have he : velocityAngle o.p.z =ᶠ[𝓝 0] cz ∘ deriv o.g := by
    filter_upwards [o.speeds] with t ht;rw [comp_apply,ht];rfl
  rw [he.deriv_eq,h.deriv,α,sub_add_cancel];rfl

theorem yAcc : deriv (velocityAngle o.p.y) 0 = o.β + o.c0*o.v := by
  have h := cy.hasFDerivAt.comp_hasDerivAt 0 o.ddg
  have he : velocityAngle o.p.y =ᶠ[𝓝 0] cy ∘ deriv o.g := by
    filter_upwards [o.speeds] with t ht;rw [comp_apply,ht];rfl
  rw [he.deriv_eq,h.deriv,β,sub_add_cancel];rfl

theorem xAcc : deriv (velocityAngle o.p.x) 0 = o.c0 := by
  have h := cx.hasFDerivAt.comp_hasDerivAt 0 o.ddg
  have he : velocityAngle o.p.x =ᶠ[𝓝 0] cx ∘ deriv o.g := by
    filter_upwards [o.speeds] with t ht;rw [comp_apply,ht];rfl
  rw [he.deriv_eq,h.deriv];rfl
theorem lawX : o.w * o.m.fz (o.g 0) = -o.m.fx (o.g 0) := by
  have h := o.reflect.val
  rw [show velocityAngle o.p.x 0 = 1 from o.one,one_mul] at h;exact h

theorem lawY : o.v * S (o.g 0) = o.m.fl (o.g 0) + o.w * o.m.fr (o.g 0) := by
  have h := o.close.val
  rw [show velocityAngle o.p.x 0 = 1 from o.one,one_mul] at h;exact h

theorem diffX (hx : DifferentiableAt ℝ o.m.fx (o.g 0))
    (hz : DifferentiableAt ℝ o.m.fz (o.g 0)) :
    o.α * o.m.fz (o.g 0) = -(D1 o.m.fx (o.g 0) o.dir + o.w * D1 o.m.fz (o.g 0) o.dir) := by
  have h := o.reflect.rate
  have ha := ((da o.p.z).hasDerivAt.fun_mul (hz.hasFDerivAt.comp_hasDerivAt 0 o.dg)).deriv
  have hb := ((da o.p.x).hasDerivAt.fun_mul (hx.hasFDerivAt.comp_hasDerivAt 0 o.dg).neg).deriv
  erw [ha,hb] at h
  simp only [o.xAcc,o.zAcc,comp_apply,Pi.neg_apply,show velocityAngle o.p.x 0 = 1 from o.one,
    show velocityAngle o.p.z 0 = o.w from rfl] at h
  unfold D1
  linear_combination h - o.c0 * o.lawX

theorem diffY (hl : DifferentiableAt ℝ o.m.fl (o.g 0))
    (hr : DifferentiableAt ℝ o.m.fr (o.g 0)) :
    o.accel = D1 o.m.fl (o.g 0) o.dir + o.α*o.m.fr (o.g 0) +
      o.w * D1 o.m.fr (o.g 0) o.dir - o.v * ds (o.g 0) o.dir := by
  have h := o.close.rate
  have ha := ((da o.p.y).hasDerivAt.fun_mul o.sineS.rate).deriv
  have hb := (((da o.p.x).hasDerivAt.fun_mul (hl.hasFDerivAt.comp_hasDerivAt 0 o.dg)).fun_add
    ((da o.p.z).hasDerivAt.fun_mul (hr.hasFDerivAt.comp_hasDerivAt 0 o.dg))).deriv
  erw [ha,hb] at h
  simp only [o.xAcc,o.zAcc,o.yAcc,comp_apply,show velocityAngle o.p.x 0 = 1 from o.one,
    show velocityAngle o.p.z 0 = o.w from rfl,show velocityAngle o.p.y 0 = o.v from rfl] at h
  unfold D1 accel
  linear_combination h - o.c0 * o.lawY
end Orbit

end MinkowskiBilliard.V3.Triangle.Regular.Edge
