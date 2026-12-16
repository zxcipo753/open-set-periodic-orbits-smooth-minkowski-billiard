module

public import MinkowskiBilliardLean.V3.EdgeMatch

@[expose] public section
noncomputable section
open Set Filter Topology Function Real
open scoped ContDiff RealInnerProductSpace
namespace MinkowskiBilliard.V3.Triangle.Regular.Edge

open Tilt

theorem factorLaw {x y z L s t u a b c f P Q W : ℝ} (hx : x ≠ 0) (hz : z ≠ 0)
    (hs : x*s = y*t) (hu : x*u = z*t) (hp : L = x*a + y*(t*f)) (hq : L = z*b + y*c) :
    u*(L*(Q/z + P/x - y/(x*z)*W)) =
      u*(a*P + b*Q) + s*(u*f*P+c*Q-(a+s*f)*W) := by
  have h₁ : L/x = a+s*f := by
    rw [div_eq_iff hx];linear_combination hp - f*hs
  have h₂ : u*(y/z) = s := by
    rw [← mul_div_assoc,div_eq_iff hz]
    apply mul_left_cancel₀ hx
    linear_combination y*hu-z*hs
  have h₃ : L/z = b+y/z*c := by rw [hq,add_div,mul_div_cancel_left₀ _ hz];ring
  calc
    _ = u*(L/z)*Q + u*(L/x)*P - u*(y/z)*(L/x)*W := by ring
    _ = _ := by rw [h₁,h₂,h₃];linear_combination c*Q*h₂

namespace Orbit
variable (o : Orbit)
theorem nonT : Tn (o.g 0) ≠ 0 := by rw [Tn,o.zero,sub_zero];exact o.sinT
theorem nonU : Uc (o.g 0) ≠ 0 := o.nu
theorem nonS : S (o.g 0) ≠ 0 := by rw [S,o.zero,sub_zero];exact o.ns
theorem cyN : o.m.cy (o.g 0) ≠ 0 := (o.matchesNear.self_of_nhds.cy.symm).trans_ne o.safe.2.2.1
theorem czN : o.m.cz (o.g 0) ≠ 0 := by
  have h := o.safe.2.2.2.2
  rw [o.matchesNear.self_of_nhds.cz,neg_ne_zero] at h
  exact h

theorem nearT : ∀ᶠ t in 𝓝 0, Tn (o.g t) ≠ 0 :=
  ((continuous_sin.comp (dY.continuous.sub dZ.continuous)).continuousAt.comp
    (f := o.g) (x := 0) o.sm.continuousAt).eventually_ne o.nonT

theorem profileNear (k : ℝ) : ∀ᶠ t in 𝓝 0,
    Uc (o.g t) * (law o.p t - k * (nn o.p t)^3) =
    Uc (o.g t) * o.m.core k (o.g t) + S (o.g t) * o.m.err (o.g t) := by
  filter_upwards [o.sine,o.matchesNear,o.nearT,o.p.x.lenD.continuousAt.eventually_ne o.p.x.pos.ne',
    o.p.z.lenD.continuousAt.eventually_ne o.p.z.pos.ne'] with t hs h ht hx hz
  have hp := h.px
  rw [← o.m.tail_eq _ ht] at hp
  have h₀ := factorLaw (P := o.m.px (o.g t)) (Q := o.m.pz (o.g t)) (W := o.m.mix (o.g t))
    hx hz hs.1 hs.2 hp h.pz
  have hn : Y (o.g t)-Z (o.g t) ≠ 0 := by intro e;apply ht;rw [Tn,e,sin_zero]
  have hc : o.m.cz (o.g t) / o.m.cy (o.g t) = o.m.jz (o.g t)/o.m.jy (o.g t) := by
    rw [Model.cz,Model.cy,mul_div_mul_left _ _ (pow_ne_zero 2 hn)]
  have he : law o.p t = per o.p t *
      (o.m.pz (o.g t)/o.p.z.len t + o.m.px (o.g t)/o.p.x.len t -
        o.p.y.len t/(o.p.x.len t*o.p.z.len t)*o.m.mix (o.g t)) := by
    rw [law,h.nx,h.nz,h.bx,h.byy,h.cy,h.cz,h.lx,h.ly,h.lz,neg_div,hc,
      Model.px,Model.pz,Model.mix]
    simp only [div_eq_mul_inv,mul_inv_rev,inv_neg]
    ring
  rw [mul_sub,he,h₀,h.n0,Model.core,Model.err]
  ring

def k := law o.p 0 / (nn o.p 0)^3
def expression (t : ℝ) :=
  Uc (o.g t) * o.m.core o.k (o.g t) + S (o.g t) * o.m.err (o.g t)

theorem stationary : ContDiffAt ℝ ∞ o.expression 0 ∧ VanishThrough o.expression 0 2 := by
  obtain ⟨c,hc⟩ := lawCongr o.p o.third o.safe.1 o.safe.2.1 o.safe.2.2.1
  have he : o.k = c := by
    rw [k,sub_eq_zero.mp hc.v.zero_apply,mul_div_cancel_right₀ _ (pow_ne_zero 3 (nnN o.p))]
  subst c
  have hu : ContDiffAt ℝ ∞ (fun t => Uc (o.g t)) 0 :=
    (o.sm.snd.snd.sub o.sm.fst).sin
  have hs := hu.mul (hc.l.sub hc.r)
  have hv := hc.v.bilinear_right (ContinuousLinearMap.mul ℝ ℝ) hu (hc.l.sub hc.r)
  exact ⟨hs.congr_of_eventuallyEq (EventuallyEq.symm (o.profileNear _)),hv.congr (o.profileNear _)⟩

theorem key : o.m.ratio (o.g 0) = o.k * (o.m.n0 (o.g 0))^3 := by
  have h := o.stationary.2.zero_apply
  unfold expression Model.core at h
  apply mul_left_cancel₀ o.nonU
  rw [Model.ratio,mul_add,← mul_assoc,mul_div_cancel₀ _ o.nonU]
  linarith
end Orbit

end MinkowskiBilliard.V3.Triangle.Regular.Edge
