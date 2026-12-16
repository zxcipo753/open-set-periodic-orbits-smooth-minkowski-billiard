module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Convex.Segment
public import Mathlib.Dynamics.PeriodicPts.Defs
public import Mathlib.Analysis.Normed.Module.Seminorm.Basic
public import Mathlib.Topology.UniformSpace.UniformConvergence

@[expose] public section

/-!
The mathematical targets of main.tex, Theorems 1a–1d.
All states carry the **velocity** (unit for the chosen norm).
The differential of the norm supplies the covector at an impact.
-/
noncomputable section
open Set Filter Topology Function
open scoped ContDiff
namespace MinkowskiBilliard

abbrev V (d : ℕ) := EuclideanSpace ℝ (Fin d)
abbrev Gauge (d : ℕ) := Seminorm ℝ (V d)
abbrev State (d : ℕ) := V d × V d

variable {d : ℕ}

def hessianDiag (g : V d → ℝ) (x v : V d) : ℝ :=
  (fderiv ℝ (fderiv ℝ g) x v) v

/-- The ambient Euclidean structure is kept fixed as the norm varies. -/
def SmoothNorm (F : Gauge d) : Prop :=
  (∀ x, F x = 0 ↔ x = 0) ∧ (∀ x, F (-x) = F x) ∧
  ∀ x : V d, x ≠ 0 → ContDiffAt ℝ ∞ F x ∧
    ∀ v : V d, v ≠ 0 → 0 < hessianDiag (fun y => F y ^ 2 / 2) x v

/-- A regular defining function, negative on the free side. -/
def Defining (Ω : Set (V d)) (x : V d) (g : V d → ℝ) : Prop :=
  g x = 0 ∧ fderiv ℝ g x ≠ 0 ∧
  ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ g y ∧ (y ∈ Ω ↔ g y < 0)

def Table (Ω : Set (V d)) : Prop :=
  Bornology.IsBounded Ω ∧ IsConnected Ω ∧ IsOpen Ω ∧
  ∀ x ∈ frontier Ω, ∃ g, Defining Ω x g

def outgoing (F : Gauge d) (Ω : Set (V d)) : Set (State d) :=
  {s | s.1 ∈ frontier Ω ∧ F s.2 = 1 ∧
    ∃ g, Defining Ω s.1 g ∧ fderiv ℝ g s.1 s.2 < 0}

def momentum (F : Gauge d) (v : V d) : V d →L[ℝ] ℝ :=
  fderiv ℝ F v

def FirstFlight (Ω : Set (V d)) (x v y : V d) : Prop :=
  y ∈ frontier Ω ∧ ∃ t : ℝ, 0 < t ∧ y = x + t • v ∧
    ∀ s ∈ Ioo (0 : ℝ) t, x + s • v ∈ Ω

/-- The conormal is outward. Impose both strict signs and equality on
the entire tangent hyperplane, including at the last reflection. -/
def Reflects (F : Gauge d) (Ω : Set (V d)) (x v w : V d) : Prop :=
  ∃ g, Defining Ω x g ∧ 0 < fderiv ℝ g x v ∧ fderiv ℝ g x w < 0 ∧
    ∀ T, fderiv ℝ g x T = 0 → momentum F v T = momentum F w T

def Step (F : Gauge d) (Ω : Set (V d)) (s u : State d) : Prop :=
  s ∈ outgoing F Ω ∧ FirstFlight Ω s.1 s.2 u.1 ∧ F u.2 = 1 ∧
  Reflects F Ω u.1 s.2 u.2

/-- Totalization outside the regular domain is immaterial. Every step
of every orbit below must belong to the graph and have unique output. -/
def billiard (F : Gauge d) (Ω : Set (V d)) (s : State d) : State d := by
  classical
  exact if h : ∃ u, Step F Ω s u then h.choose else s

def RegularOrbit (F : Gauge d) (Ω : Set (V d)) (q : ℕ) (s : State d) : Prop :=
  0 < q ∧ IsPeriodicPt (billiard F Ω) q s ∧ minimalPeriod (billiard F Ω) s = q ∧
  ∀ i < q, ∃! u, Step F Ω ((billiard F Ω)^[i] s) u

def Family (F : Gauge d) (Ω : Set (V d)) (q : ℕ) (U : Set (State d)) : Prop :=
  U.Nonempty ∧ (∃ W, IsOpen W ∧ U = W ∩ outgoing F Ω) ∧
  ∀ s ∈ U, RegularOrbit F Ω q s

def OpenFamily (F : Gauge d) (Ω : Set (V d)) (q : ℕ) : Prop :=
  ∃ U, Family F Ω q U

def perimeter (F : Gauge d) (Ω : Set (V d)) (q : ℕ) (s : State d) : ℝ :=
  ∑ i ∈ Finset.range q, F (((billiard F Ω)^[i+1] s).1 - ((billiard F Ω)^[i] s).1)

def Curved (Ω A : Set (V 2)) : Prop :=
  ∀ x ∈ A, ∃ g, Defining Ω x g ∧
    ∀ v : V 2, v ≠ 0 → fderiv ℝ g x v = 0 → 0 < hessianDiag g x v

def Straight (A : Set (V 2)) : Prop :=
  ∃ x y : V 2, x ≠ y ∧ A = openSegment ℝ x y

/-- The starting branch and the other eight impact neighborhoods are fixed
across the family. Exactly two have positive inward curvature. -/
def Nonagon (F : Gauge 2) (Ω : Set (V 2)) (U : Set (State 2)) : Prop :=
  Family F Ω 9 U ∧ (∀ s ∈ U, perimeter F Ω 9 s = 9) ∧
  ∃ (A : Fin 9 → Set (V 2)) (C : Finset (Fin 9)), C.card = 2 ∧
    Pairwise (fun i j => Disjoint (A i) (A j)) ∧
    ∀ i, IsConnected (A i) ∧ (∃ W, IsOpen W ∧ A i = W ∩ frontier Ω) ∧
      (if i ∈ C then Curved Ω (A i) else Straight (A i)) ∧
      ∀ s ∈ U, ((billiard F Ω)^[i.val] s).1 ∈ A i

def InteriorObstacles (Ω : Set (V 2)) : Prop :=
  ∃ x ∈ interior Ωᶜ, Bornology.IsBounded (connectedComponentIn Ωᶜ x)

/-- Uniform convergence of each indicated order of the jets on the unit sphere.
The homogeneous degree-one extensions are the norms themselves. -/
def JetLimit (F : ℕ → Gauge d) (k : ℕ) : Prop :=
  TendstoUniformlyOn (fun n => iteratedFDeriv ℝ k (F n))
    (iteratedFDeriv ℝ k (fun x : V d => ‖x‖)) atTop (Metric.sphere 0 1)

def SmoothLimit (F : ℕ → Gauge d) : Prop := ∀ k, JetLimit F k

def Thm1a : Prop :=
  ∃ F : Gauge 2, SmoothNorm F ∧ ∃ Ω, Table Ω ∧ Convex ℝ Ω ∧ ∃ U, Nonagon F Ω U

def Thm1b : Prop :=
  (∀ d : ℕ, 3 ≤ d → ∃ F : Gauge d, SmoothNorm F ∧
    ∃ Ω, Table Ω ∧ IsConnected (frontier Ω) ∧
      ∃ q ≤ 2 * (d - 1) * (10 * d + 1), OpenFamily F Ω q) ∧
  (∃ F : Gauge 3, SmoothNorm F ∧
    ∃ Ω, Table Ω ∧ IsConnected (frontier Ω) ∧ OpenFamily F Ω 50)

def Thm1c : Prop :=
  (∃ F : ℕ → Gauge 2, (∀ n, SmoothNorm (F n)) ∧ (∀ k ≤ 2, JetLimit F k) ∧
    ∀ n ≥ 2, ∃ Ω, Table Ω ∧ Convex ℝ Ω ∧ OpenFamily (F n) Ω (4 * n + 1)) ∧
  (∃ F : ℕ → Gauge 2, (∀ n, SmoothNorm (F n)) ∧ SmoothLimit F ∧
    ∀ᶠ N in atTop, ∃ Ω, Table Ω ∧ InteriorObstacles Ω ∧ OpenFamily (F N) Ω (16 * N + 25))

def Thm1d : Prop :=
  ∀ d : ℕ, 3 ≤ d → ∃ F : ℕ → Gauge d, (∀ n, SmoothNorm (F n)) ∧ SmoothLimit F ∧
    ∀ n, ∃ Ω, Table Ω ∧ IsConnected (frontier Ω) ∧ ∃ q, OpenFamily (F n) Ω q

/-! Definitional tests, independent of the construction proofs. -/

theorem check_step (F : Gauge d) (Ω : Set (V d)) (s u : State d) :
    Step F Ω s u =
    (s ∈ outgoing F Ω ∧
      (u.1 ∈ frontier Ω ∧ ∃ t : ℝ, 0 < t ∧ u.1 = s.1 + t • s.2 ∧
        ∀ r ∈ Ioo (0 : ℝ) t, s.1 + r • s.2 ∈ Ω) ∧ F u.2 = 1 ∧
      ∃ g, Defining Ω u.1 g ∧ 0 < fderiv ℝ g u.1 s.2 ∧ fderiv ℝ g u.1 u.2 < 0 ∧
        ∀ T, fderiv ℝ g u.1 T = 0 → fderiv ℝ F s.2 T = fderiv ℝ F u.2 T) := rfl

theorem check_family (F : Gauge d) (Ω : Set (V d)) (q : ℕ) :
    OpenFamily F Ω q = (∃ U : Set (State d), U.Nonempty ∧
      (∃ W, IsOpen W ∧ U = W ∩ outgoing F Ω) ∧ ∀ s ∈ U,
      0 < q ∧ (billiard F Ω)^[q] s = s ∧ minimalPeriod (billiard F Ω) s = q ∧
      ∀ i < q, ∃! u, Step F Ω ((billiard F Ω)^[i] s) u) := rfl

theorem check_1a : Thm1a = (∃ F : Seminorm ℝ (EuclideanSpace ℝ (Fin 2)),
    SmoothNorm F ∧ ∃ Ω, Table Ω ∧ Convex ℝ Ω ∧ ∃ U, Nonagon F Ω U) := rfl

theorem check_1b : Thm1b =
    ((∀ d : ℕ, 3 ≤ d → ∃ F : Gauge d, SmoothNorm F ∧ ∃ Ω, Table Ω ∧
      IsConnected (frontier Ω) ∧ ∃ q ≤ 2*(d-1)*(10*d+1), ∃ U, Family F Ω q U) ∧
    (∃ F : Gauge 3, SmoothNorm F ∧ ∃ Ω, Table Ω ∧
      IsConnected (frontier Ω) ∧ ∃ U, Family F Ω 50 U)) := rfl

theorem check_1c : Thm1c =
    ((∃ F : ℕ → Gauge 2, (∀ n, SmoothNorm (F n)) ∧ (∀ k ≤ 2, JetLimit F k) ∧
      ∀ n ≥ 2, ∃ Ω, Table Ω ∧ Convex ℝ Ω ∧ ∃ U, Family (F n) Ω (4*n+1) U) ∧
    (∃ F : ℕ → Gauge 2, (∀ n, SmoothNorm (F n)) ∧ (∀ k, JetLimit F k) ∧
      ∀ᶠ N in atTop, ∃ Ω, Table Ω ∧ InteriorObstacles Ω ∧ ∃ U, Family (F N) Ω (16*N+25) U)) := rfl

theorem check_1d : Thm1d = (∀ d : ℕ, 3 ≤ d → ∃ F : ℕ → Gauge d,
    (∀ n, SmoothNorm (F n)) ∧ (∀ k, JetLimit F k) ∧
    ∀ n, ∃ Ω, Table Ω ∧ IsConnected (frontier Ω) ∧ ∃ q U, Family (F n) Ω q U) := rfl

end MinkowskiBilliard
