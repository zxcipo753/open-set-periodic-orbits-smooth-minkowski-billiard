module

public import MinkowskiBilliardLean.V3.TiltSide
public import MinkowskiBilliardLean.V3.MovingAnnihilator

/-! A first-order system in ambient coordinates. All side Hessians are evaluated at unit vectors. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff RealInnerProductSpace
namespace MinkowskiBilliard.V3.Triangle.Tilt

variable {d : ℕ}

def jump (F : Gauge d) (x y : Side d) (s : ℝ) :=
  momentum F (x.edge s) - momentum F (y.edge s)

def mixed (F : Gauge d) (x y : Side d) (T : V d) (D : ℝ → V d) (s : ℝ) :=
  H F (y.dir s) (D s) - H F (x.dir s) T

def form (F : Gauge d) (x y z : Side d) (T : V d) (D : ℝ → V d) (s : ℝ) :=
  (z.len s / y.len s) • H F (x.dir s) T +
    (x.len s / y.len s) • H F (z.dir s) T + H F (z.dir s) (D s)

structure Motion (d : ℕ) where
  F : Gauge d
  x : Side d
  y : Side d
  z : Side d
  v : V d
  T : V d
  W : V d
  D : ℝ → V d
  k : ℝ
  a : ℝ
  b : ℝ

namespace Motion
variable (m : Motion d)

def X := m.x.dir 0
def Y := m.y.dir 0
def Z := m.z.dir 0
def R := m.z.len 0 / m.y.len 0
def S := m.x.len 0 / m.y.len 0
def P := momentum m.F m.X - momentum m.F m.Y
def Q := momentum m.F m.Y - momentum m.F m.Z
def P' := H m.F m.X m.x.spin - H m.F m.Y m.y.spin
def Q' := H m.F m.Y m.y.spin - H m.F m.Z m.z.spin
def A := H m.F m.X
def B := H m.F m.Y
def C := H m.F m.Z
def A' := fderiv ℝ (H m.F) m.X m.x.spin
def B' := fderiv ℝ (H m.F) m.Y m.y.spin
def C' := fderiv ℝ (H m.F) m.Z m.z.spin
def U := m.D 0
def U' := deriv m.D 0
def K := m.R • m.A m.T + m.S • m.C m.T + m.C m.U
def K' := (m.R • m.A' m.T + (m.R * (m.z.rate - m.y.rate)) • m.A m.T) +
  (m.S • m.C' m.T + (m.S * (m.x.rate - m.y.rate)) • m.C m.T) +
  (m.C' m.U + m.C m.U')

structure Valid (ε : ℝ) : Prop where
  smooth : SmoothNorm m.F
  close : Circular.Close 3 ε m.F
  ordered : m.z.len 0 ≤ m.x.len 0 ∧ m.x.len 0 ≤ m.y.len 0
  closed : ∀ s, m.x.edge s + m.y.edge s + m.z.edge s = 0
  unit : ‖m.v‖ = 1
  perp : ⟪m.X,m.v⟫ = 0 ∧ ⟪m.Z,m.v⟫ = 0
  tilt : m.x.spin = m.v ∧ ‖m.z.spin - m.v‖ ≤ 11*ε
  first : ‖m.T - m.v‖ ≤ 8*ε
  second : ‖m.W - (m.X+m.Z)‖ ≤ 16*ε
  hitB : m.P (m.x.spin + m.x.rate • m.X) = 0
  hitC : m.Q (m.z.spin + m.z.rate • m.Z) = 0
  tangent : m.Q m.U = 0
  tangent' : m.Q' m.U + m.Q m.U' = 0
  block : m.B m.U - m.A m.T = m.a • m.P
  block' : m.B' m.U + m.B m.U' - m.A' m.T = m.a • m.P' + m.b • m.P
  diag : m.K' m.T = m.k * m.K m.T
  cross : m.K' m.W = m.k * m.K m.W

theorem formD (hF : SmoothNorm m.F) (hD : DifferentiableAt ℝ m.D 0) :
    HasDerivAt (form m.F m.x m.y m.z m.T m.D) m.K' 0 := by
  have ha := (m.x.matrixD hF).clm_apply (hasDerivAt_const (0:ℝ) m.T)
  have hc := (m.z.matrixD hF).clm_apply (hasDerivAt_const (0:ℝ) m.T)
  simp only [map_zero,add_zero] at ha hc
  exact (((m.z.ratioD m.y).smul ha).add ((m.x.ratioD m.y).smul hc)).add
    ((m.z.matrixD hF).clm_apply hD.hasDerivAt)

theorem mixedD (hF : SmoothNorm m.F) (hD : DifferentiableAt ℝ m.D 0) :
    HasDerivAt (mixed m.F m.x m.y m.T m.D) (m.B' m.U + m.B m.U' - m.A' m.T) 0 := by
  have ha := (m.x.matrixD hF).clm_apply (hasDerivAt_const (0:ℝ) m.T)
  simp only [map_zero,add_zero] at ha
  exact ((m.y.matrixD hF).clm_apply hD.hasDerivAt).sub ha

end Motion

end MinkowskiBilliard.V3.Triangle.Tilt
