module

public import MinkowskiBilliardLean.ConvexTargets
public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

/-! Existence theorems. All regularity, first-hit, reflection and minimal-period
conditions are those of the original outgoing section. The exact field condition
concerns the actual reference vertices and the local momentum polynomials. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function MeasureTheory
open scoped ContDiff
namespace MinkowskiBilliard.V3

variable {d : ℕ}

def Domain (Ω : Set (V d)) := Table Ω ∧ Convex ℝ Ω

def Positive (Ω : Set (V d)) : Prop :=
  ∀ x ∈ frontier Ω, ∃ g, Defining Ω x g ∧
    ∀ v : V d, v ≠ 0 → fderiv ℝ g x v = 0 → 0 < hessianDiag g x v

def Theorem1 : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∃ (F : ℕ → Gauge d) (Ω : ℕ → Set (V d)),
    (∀ n, SmoothNorm (F n)) ∧ SmoothLimit F ∧
    ∀ n, Domain (Ω n) ∧ (d = 2 → IsSimplyConnected (Ω n)) ∧ ∃ q, OpenFamily (F n) (Ω n) q

open ConvexDraft in
def Theorem2i : Prop :=
  ∃ F : Gauge 2, SmoothNorm F ∧ ∃ Ω, Domain Ω ∧
    ∃ U, Nonagon F Ω U ∧ SquareBranch F U ∧
    ∃ γ L, Arclength Ω γ L ∧
      let total := area F γ L (outgoing F Ω)
      let branch := area F γ L U
      let B := fun i : Fin 9 => (billiard F Ω)^[i.val] '' U
      Pairwise (fun i j => Disjoint (B i) (B j)) ∧
      0 < total ∧ branch = 4*a*(1/50)^2 ∧ 9/5000 < branch ∧
        1/12000 < branch / total ∧ 1/1300 < area F γ L (⋃ i, B i) / total

def Theorem2ii : Prop :=
  ∃ F : ℕ → Gauge 2, (∀ n, SmoothNorm (F n)) ∧ (∀ k ≤ 2, JetLimit F k) ∧
    ∀ n ≥ 2, ∃ Ω, Domain Ω ∧ OpenFamily (F n) Ω (4*n+1)

def PeriodBound : Prop :=
  ∀ d : ℕ, 3 ≤ d → ∃ F : Gauge d, SmoothNorm F ∧
    ∃ Ω, Domain Ω ∧ ∃ q ≤ 2*(d-1)*(4*d+3), OpenFamily F Ω q

def InField (x : ℝ) : Prop := ∃ a b : ℚ, x = (a:ℝ) + (b:ℝ) * Real.sqrt 2

abbrev Four := Fin 2 × Bool

/-- Sums of polynomials of degree at most four in the individual variables. -/
def Quartic (p : (Four → ℝ) → ℝ) : Prop :=
  ∃ (c : ℝ) (A : Four → Fin 4 → ℝ), InField c ∧ (∀ j l, InField (A j l)) ∧
    ∀ x, p x = c + ∑ j, ∑ l : Fin 4, A j l * (x j)^(l.val+1)

def Exact44 (F : Gauge 3) (Ω : Set (V 3)) : Prop :=
  ∃ S : (Four → ℝ) → ℕ → State 3,
    ContDiffAt ℝ 1 (fun x => S x 0) 0 ∧ Injective (fderiv ℝ (fun x => S x 0) 0) ∧
    (∀ᶠ x in 𝓝 0, RegularOrbit F Ω 44 (S x 0) ∧
      ∀ j < 44, S x j = (billiard F Ω)^[j] (S x 0)) ∧
    ∀ j < 44, ∀ k : Fin 3, InField ((S 0 j).1 k) ∧
      ∃ p, Quartic p ∧ ∀ᶠ x in 𝓝 0,
        momentum F (S x j).2 (EuclideanSpace.single k 1) = p x

def Witness44 : Prop :=
  ∃ F : Gauge 3, SmoothNorm F ∧
    ∃ Ω, Domain Ω ∧ OpenFamily F Ω 44 ∧ Exact44 F Ω

def Theorem2iii := PeriodBound ∧ Witness44
def Theorem2 := Theorem2i ∧ Theorem2ii ∧ Theorem2iii

theorem check_domain (Ω : Set (V d)) : Domain Ω =
    ((Bornology.IsBounded Ω ∧ IsConnected Ω ∧ IsOpen Ω ∧
      ∀ x ∈ frontier Ω, ∃ g, Defining Ω x g) ∧ Convex ℝ Ω) := rfl

theorem check_positive (Ω : Set (V d)) : Positive Ω =
    (∀ x ∈ frontier Ω, ∃ g, Defining Ω x g ∧ ∀ v : V d, v ≠ 0 →
      fderiv ℝ g x v = 0 → 0 < fderiv ℝ (fderiv ℝ g) x v v) := rfl

theorem check_1 : Theorem1 =
    (∀ d : ℕ, 2 ≤ d → ∃ (F : ℕ → Seminorm ℝ (EuclideanSpace ℝ (Fin d)))
      (Ω : ℕ → Set (V d)), (∀ n, SmoothNorm (F n)) ∧
      (∀ k, TendstoUniformlyOn (fun n => iteratedFDeriv ℝ k (F n))
        (iteratedFDeriv ℝ k (fun x : V d => ‖x‖)) atTop (Metric.sphere 0 1)) ∧
      ∀ n, (Table (Ω n) ∧ Convex ℝ (Ω n)) ∧ (d = 2 → SimplyConnectedSpace (Ω n)) ∧
        ∃ q U, Family (F n) (Ω n) q U) := rfl

open ConvexDraft in
theorem check_2i : Theorem2i =
    (∃ F : Gauge 2, SmoothNorm F ∧ ∃ Ω, (Table Ω ∧ Convex ℝ Ω) ∧
      ∃ U, Nonagon F Ω U ∧ SquareBranch F U ∧ ∃ γ L, Arclength Ω γ L ∧
        let total := area F γ L (outgoing F Ω)
        let branch := area F γ L U
        let B := fun i : Fin 9 => (billiard F Ω)^[i.val] '' U
        Pairwise (fun i j => Disjoint (B i) (B j)) ∧ 0 < total ∧
          branch = 4*a*(1/50)^2 ∧ 9/5000 < branch ∧ 1/12000 < branch / total ∧
          1/1300 < area F γ L (⋃ i, B i) / total) := rfl

theorem check_2ii : Theorem2ii =
    (∃ F : ℕ → Gauge 2, (∀ n, SmoothNorm (F n)) ∧ (∀ k ≤ 2, JetLimit F k) ∧
      ∀ n ≥ 2, ∃ Ω, (Table Ω ∧ Convex ℝ Ω) ∧ ∃ U, Family (F n) Ω (4*n+1) U) := rfl

theorem check_2iii : Theorem2iii =
    ((∀ d : ℕ, 3 ≤ d → ∃ F : Gauge d, SmoothNorm F ∧ ∃ Ω, (Table Ω ∧ Convex ℝ Ω) ∧
      ∃ q ≤ 2*(d-1)*(4*d+3), ∃ U, Family F Ω q U) ∧
    (∃ F : Gauge 3, SmoothNorm F ∧ ∃ Ω, (Table Ω ∧ Convex ℝ Ω) ∧
      (∃ U, Family F Ω 44 U) ∧ Exact44 F Ω)) := rfl

end MinkowskiBilliard.V3
