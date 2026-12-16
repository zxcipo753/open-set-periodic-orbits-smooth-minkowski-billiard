module

public import MinkowskiBilliardLean.SpecGate
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! Additional targets from PROOF_V3.md. The separate 44-flight construction
does not replace the 50-flight assertion of Theorem 1b. -/

@[expose] public section
noncomputable section
open Set MeasureTheory
open scoped ContDiff
namespace MinkowskiBilliard.ConvexDraft

def BoundedPeriod : Prop :=
  (∀ d : ℕ, 3 ≤ d → ∃ F : Gauge d, SmoothNorm F ∧
    ∃ Ω, Table Ω ∧ Convex ℝ Ω ∧
      ∃ q ≤ 2*(d-1)*(4*(d-1)+7), OpenFamily F Ω q) ∧
  (∃ F : Gauge 3, SmoothNorm F ∧ ∃ Ω, Table Ω ∧ Convex ℝ Ω ∧ OpenFamily F Ω 44)

def Approximation : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∃ F : ℕ → Gauge d, (∀ n, SmoothNorm (F n)) ∧ SmoothLimit F ∧
    ∀ n, ∃ Ω, Table Ω ∧ Convex ℝ Ω ∧ ∃ q, OpenFamily (F n) Ω q

/-- One traversal by arclength. The half-open interval avoids double counting. -/
def Arclength (Ω : Set (V 2)) (γ : ℝ → V 2) (L : ℝ) : Prop :=
  0 < L ∧ ContDiff ℝ ∞ γ ∧ Function.Periodic γ L ∧
    BijOn γ (Ico 0 L) (frontier Ω) ∧ ∀ s, ‖deriv γ s‖ = 1

/-- Canonical area is Lebesgue area in (arclength, tangential momentum). -/
def area (F : Gauge 2) (γ : ℝ → V 2) (L : ℝ) (U : Set (State 2)) : ℝ :=
  volume.real {p : ℝ × ℝ | p.1 ∈ Ico 0 L ∧
    ∃ v, (γ p.1, v) ∈ U ∧ p.2 = momentum F v (deriv γ p.1)}

def square : Set (ℝ × ℝ) := Ioo (-(1/50)) (1/50) ×ˢ Ioo (-(1/50)) (1/50)

def b : ℝ := Real.sin (Real.pi / 9)
def c : ℝ := Real.cos (Real.pi / 9)
def h : ℝ := 2*b^2/c
def a : ℝ := 4*b^2*(5-(b/c)^2)/2

/-- At contact zero, e=(1,0), w=(0,1), and x=1+t+z. -/
def firstPoint (u : ℝ × ℝ) : V 2 :=
  let x := 1 + u.1 + u.2
  let f := 1 + a/6*(x^3-3*x+2)
  let fp := a/2*(x^2-1)
  !₂[-fp/h, ((x-1)*fp-f)/(2*b)]

def firstMomentum (t : ℝ) : V 2 := !₂[c+h*t*(1-t), b*(1-2*t)]

def SquareBranch (F : Gauge 2) (U : Set (State 2)) : Prop :=
  ∃ S : ℝ × ℝ → State 2, BijOn S square U ∧ ∀ u ∈ square,
    (S u).1 = firstPoint u ∧ ∀ v, momentum F (S u).2 v = inner ℝ (firstMomentum u.1) v

def Quantitative : Prop :=
  ∃ F : Gauge 2, SmoothNorm F ∧ ∃ Ω, Table Ω ∧ Convex ℝ Ω ∧
    ∃ U, Nonagon F Ω U ∧ SquareBranch F U ∧
    ∃ γ L, Arclength Ω γ L ∧
      let total := area F γ L (outgoing F Ω)
      let branch := area F γ L U
      let visits := ⋃ i : Fin 9, (billiard F Ω)^[i.val] '' U
      0 < total ∧ branch = 4*a*(1/50)^2 ∧ 9/5000 < branch ∧
        1/12000 < branch / total ∧ 1/1300 < area F γ L visits / total

end MinkowskiBilliard.ConvexDraft
