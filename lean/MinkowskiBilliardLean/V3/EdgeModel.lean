module

public import MinkowskiBilliardLean.V3.EdgePolar

@[expose] public section
noncomputable section
open Set Filter Topology Function Real
open scoped ContDiff RealInnerProductSpace
namespace MinkowskiBilliard.V3.Triangle.Regular.Edge

open Tilt

/- The angles are taken in the frame of the initial incident direction.
X is the antipode of the outgoing direction. Z is the incoming direction.
Y is the closing direction. -/
abbrev Ang := ℝ × ℝ × ℝ
def X (q : Ang) := q.1
def Z (q : Ang) := q.2.1
def Y (q : Ang) := q.2.2
def S (q : Ang) := sin (X q-Z q)
def Tn (q : Ang) := sin (Y q-Z q)
def Uc (q : Ang) := sin (Y q-X q)

structure Model where
  F : Gauge 2
  e : Plane
  ok : SmoothNorm F
  unit : ‖e‖ = 1

namespace Model
variable (m : Model)
def P := proj m.F m.e
def L := rho m.F m.e
def N (q : Ang) (t : ℝ) := m.P (X q) t + m.P (Z q) t
def B (q : Ang) (t : ℝ) := m.P (X q) t + m.P (Y q) t
def nx (q : Ang) := m.N q (X q)
def nz (q : Ang) := m.N q (Z q)
def n0 (q : Ang) := m.N q 0
def bx (q : Ang) := m.B q (X q)
def byy (q : Ang) := m.B q (Y q)
def jy (q : Ang) := moment m.L (Y q,Z q)
def jz (q : Ang) := moment m.L (Z q,Y q)
def cy (q : Ang) := (Y q-Z q)^2 * m.jy q
def cz (q : Ang) := (Y q-Z q)^2 * m.jz q
def px (q : Ang) := m.L (X q)*m.nx q*m.nx q
def pz (q : Ang) := m.L (Z q)*m.nz q*m.nz q
def mix (q : Ang) := m.L (X q)*m.nx q*(m.L (Z q)*m.nz q) / m.L (Y q) *
  (m.bx q/m.byy q) * (m.jz q/m.jy q)
def tail (q : Ang) := (Y q-Z q)*m.jy q / sinc (Y q-Z q)

def core (k : ℝ) (q : Ang) :=
  m.nx q*m.px q + m.nz q*m.pz q - k*(m.n0 q*m.n0 q*m.n0 q)
def err (q : Ang) :=
  Uc q*m.tail q*m.px q + m.byy q*m.pz q - (m.nx q+S q*m.tail q)*m.mix q
def ratio (q : Ang) := m.nx q*m.px q + m.nz q*m.pz q + S q / Uc q * m.err q

theorem cy_eq (q : Ang) : m.cy q = m.P (Y q) (Y q) - m.P (Z q) (Y q) := by
  rw [cy,jy,show (Y q-Z q)^2=(Z q-Y q)^2 by ring]
  exact (project m.ok m.unit _ _).symm

theorem cz_eq (q : Ang) : m.cz q = m.P (Z q) (Z q) - m.P (Y q) (Z q) :=
  (project m.ok m.unit _ _).symm

theorem tail_eq (q : Ang) (ht : Tn q ≠ 0) : Tn q * m.tail q = m.cy q := by
  have hn : Y q-Z q ≠ 0 := by intro h;apply ht;rw [Tn,h,sin_zero]
  unfold Tn at ht
  rw [tail,sinc_of_ne_zero hn,Tn,cy]
  field_simp

theorem circle_core (hr : (m.F : Plane → ℝ) = Norm.norm) (q : Ang) :
    m.core 2 q = 2*(1+cos (X q-Z q))^3 - 2*(cos (X q)+cos (Z q))^3 := by
  simp only [core,px,pz,nx,nz,n0,N,P,L,roundRho m.ok hr m.unit,roundProj hr m.unit,
    sub_self,cos_zero,sub_zero,show cos (Z q-X q)=cos (X q-Z q) by rw [← cos_neg,neg_sub]]
  ring

theorem circle_err (hr : (m.F : Plane → ℝ) = Norm.norm) (q : Ang)
    (h : |Y q-Z q| < π) (hb : 0 < 1 + cos (X q-Y q)) : m.err q = 0 := by
  have h₁ : m.jy q = m.jz q := by
    rw [jy,jz,show m.L = fun _ => 1 from funext (roundRho m.ok hr m.unit),momentSymm]
  have h₂ : 0 < m.jy q := by
    rw [jy,show m.L = fun _ => 1 from funext (roundRho m.ok hr m.unit)]
    exact momentPos h
  have he : m.bx q = m.byy q := by
    simp only [bx,byy,B,P,roundProj hr m.unit,sub_self,cos_zero,
      show cos (Y q-X q)=cos (X q-Y q) by rw [← cos_neg,neg_sub],add_comm]
  have hn : m.nx q = m.nz q := by
    simp only [nx,nz,N,P,roundProj hr m.unit,sub_self,cos_zero,
      show cos (Z q-X q)=cos (X q-Z q) by rw [← cos_neg,neg_sub],add_comm]
  have hb' : m.byy q = 1+cos (X q-Y q) := by simp [byy,B,P,roundProj hr m.unit,add_comm]
  have hx : m.nx q = 1+cos (X q-Z q) := by
    simp [nx,N,P,roundProj hr m.unit,show cos (Z q-X q)=cos (X q-Z q) by rw [← cos_neg,neg_sub]]
  have hm : m.mix q = m.px q := by
    rw [mix,he,← h₁,div_self h₂.ne',div_self (hb' ▸ hb.ne' : m.byy q ≠ 0),
      px,← hn,show m.L = fun _ => 1 from funext (roundRho m.ok hr m.unit)]
    ring
  have hp : m.pz q = m.px q := by
    rw [pz,px,← hn,show m.L = fun _ => 1 from funext (roundRho m.ok hr m.unit)]
  have hk : (Uc q-S q)*m.tail q = cos (X q-Z q)-cos (X q-Y q) := by
    by_cases hq : Y q = Z q
    · simp [tail,hq]
    have ht : Tn q ≠ 0 := by
      rw [Tn,← sub_mul_sinc]
      exact mul_ne_zero (sub_ne_zero.mpr hq) (sinc_pos h).ne'
    apply mul_left_cancel₀ ht
    rw [mul_left_comm,tail_eq _ _ ht,cy_eq]
    simp only [P,roundProj hr m.unit,sub_self,cos_zero,Tn,Uc,S]
    rw [show Y q-X q=(Y q-Z q)-(X q-Z q) by ring,
      show X q-Y q=-((Y q-Z q)-(X q-Z q)) by ring,cos_neg,
      show Z q-Y q=-(Y q-Z q) by ring,cos_neg,sin_sub (Y q-Z q) (X q-Z q),cos_sub (Y q-Z q) (X q-Z q)]
    linear_combination sin (X q-Z q)*sin_sq_add_cos_sq (Y q-Z q)
  rw [err,hm,hp,hb',hx]
  linear_combination m.px q * hk
where
  sub_mul_sinc (t : ℝ) : t*sinc t = sin t := by
    by_cases ht : t = 0
    · simp [ht]
    rw [sinc_of_ne_zero ht,mul_div_cancel₀ _ ht]

end Model

end MinkowskiBilliard.V3.Triangle.Regular.Edge
