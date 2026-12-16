module

public import MinkowskiBilliardLean.V3.RigiditySpec
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Analysis.Complex.Basic

/-! Cartesian rational propagation. Polynomial irreducibility is required after
extension of scalars to the complex numbers. No algebraicity is imposed on
any intermediate wall. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff
namespace MinkowskiBilliard.V3

variable {d : ℕ}

def dualBody (F : Gauge d) : Set (V d) := {p | ∀ v, inner ℝ p v ≤ F v}

def momVector (F : Gauge d) (v : V d) : V d :=
  (InnerProductSpace.toDual ℝ (V d)).symm (momentum F v)

def phase (F : Gauge d) (s : State d) : State d := (s.1, momVector F s.2)

def algebraicPatch (A : Set (V d)) : Prop :=
  A.Nonempty ∧ ∃ (p : MvPolynomial (Fin d) ℝ) (W : Set (V d)), IsOpen W ∧
    Irreducible (MvPolynomial.map (algebraMap ℝ ℂ) p) ∧
    A = W ∩ {x | MvPolynomial.eval (fun i => x i) p = 0} ∧
    ∀ x ∈ A, ∃ i, MvPolynomial.eval (fun j => x j) (MvPolynomial.pderiv i p) ≠ 0

abbrev Vars (d : ℕ) := Bool × Fin d
def coord (s : State d) (j : Vars d) : ℝ := if j.1 then s.2 j.2 else s.1 j.2

def RationalOn (F : Gauge d) (U : Set (State d)) (f : State d → ℝ) : Prop :=
  ∃ p q : MvPolynomial (Vars d) ℝ, ∀ s ∈ U,
    MvPolynomial.eval (coord (phase F s)) q ≠ 0 ∧
    f s = MvPolynomial.eval (coord (phase F s)) p / MvPolynomial.eval (coord (phase F s)) q

def Propagates (F : Gauge d) (Ω : Set (V d)) (q : ℕ) (U : Set (State d)) : Prop :=
  ∀ n < q, ∀ j : Vars d, RationalOn F U
    (fun s => coord (phase F ((billiard F Ω)^[n] s)) j)

def Theorem4 : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ F : Gauge d, SmoothNorm F → ∀ Ω, Domain Ω → Positive Ω →
    ∀ q U, Family F Ω q U →
    ∀ A B : Set (V d), algebraicPatch A → algebraicPatch B →
      A ⊆ frontier Ω → B ⊆ frontier (dualBody F) →
      phase F '' U = A ×ˢ B → ¬ Propagates F Ω q U

theorem check_rational (F : Gauge d) (Ω : Set (V d)) (q : ℕ) (U : Set (State d)) :
    Propagates F Ω q U =
    (∀ n < q, ∀ j : Vars d, ∃ p r : MvPolynomial (Bool × Fin d) ℝ, ∀ s ∈ U,
      MvPolynomial.eval (coord (phase F s)) r ≠ 0 ∧
      coord (phase F ((billiard F Ω)^[n] s)) j =
        MvPolynomial.eval (coord (phase F s)) p / MvPolynomial.eval (coord (phase F s)) r) := rfl

theorem check_4 : Theorem4 =
    (∀ d : ℕ, 2 ≤ d → ∀ F : Gauge d, SmoothNorm F →
      ∀ Ω, (Table Ω ∧ Convex ℝ Ω) → Positive Ω → ∀ q U, Family F Ω q U →
      ∀ A B : Set (V d), algebraicPatch A → algebraicPatch B →
      A ⊆ frontier Ω → B ⊆ frontier {p | ∀ v, inner ℝ p v ≤ F v} →
        phase F '' U = A ×ˢ B → ¬ Propagates F Ω q U) := rfl

end MinkowskiBilliard.V3
