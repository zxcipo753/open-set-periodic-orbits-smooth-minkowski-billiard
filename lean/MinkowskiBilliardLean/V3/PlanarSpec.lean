module

public import MinkowskiBilliardLean.V3.AlgebraicSpec
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Analytic.Basic

/-! The two ovals, graph germs, fourth jets and simultaneous genericity.
The support topology is specified by its finite derivative neighborhoods.
This keeps the two residual assertions independent of any default topology
on seminorms or on sets of points. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff
namespace MinkowskiBilliard.V3.Planar

abbrev P := V 2
abbrev Idx := Fin 3 × Bool
abbrev Axis := Idx → Bool
abbrev Arcs := Idx → ℝ → ℝ

def oval (F : Gauge 2) (Ω : Set P) (b : Bool) :=
  if b then frontier (dualBody F) else frontier Ω

def atContact (F : Gauge 2) (Ω : Set P) (s : State 2) (i : Idx) : P :=
  let a := (billiard F Ω)^[i.1.val] s
  if i.2 then momVector F a.2 else a.1

def along (b : Bool) (v : P) : ℝ := if b then v 1 else v 0

def GraphAt (A : Set P) (x : P) (b : Bool) (f : ℝ → ℝ) : Prop :=
  x ∈ A ∧ f 0 = 0 ∧ (∀ᶠ t in 𝓝 0, ContDiffAt ℝ ∞ f t) ∧
    ∀ᶠ y in 𝓝 x, y ∈ A ↔ along (!b) (y-x) = f (along b (y-x))

def AnalyticArc (A : Set P) : Prop :=
  ∃ x b f, GraphAt A x b f ∧ AnalyticAt ℝ f 0

def LocalGraphs (F : Gauge 2) (Ω : Set P) (s : State 2) (b : Axis) (f : Arcs) :=
  ∀ i, GraphAt (oval F Ω i.2) (atContact F Ω s i) (b i) (f i)

def SameJet (f g : Arcs) (k : ℕ) :=
  ∀ i, ∀ j ≤ k, iteratedDeriv j (f i) 0 = iteratedDeriv j (g i) 0

/-- A class of realizable jets on which four-jet truncation is injective. -/
def Determines (Good : (Idx → P) → Axis → Arcs → Prop) : Prop :=
  ∀ X b f g, Good X b f → Good X b g → SameJet f g 4 →
    (∀ j, SameJet f g j) ∧
      ((∀ i, AnalyticAt ℝ (f i) 0) → (∀ i, AnalyticAt ℝ (g i) 0) →
        ∀ i, f i =ᶠ[𝓝 0] g i)

def GoodPoint (Good : (Idx → P) → Axis → Arcs → Prop)
    (F : Gauge 2) (Ω : Set P) (s : State 2) : Prop :=
  (∃ b f, LocalGraphs F Ω s b f) ∧
    ∀ b f, LocalGraphs F Ω s b f → Good (atContact F Ω s) b f

def AnalyticPoint (F : Gauge 2) (Ω : Set P) (s : State 2) : Prop :=
  ∃ b f, LocalGraphs F Ω s b f ∧ ∀ i, AnalyticAt ℝ (f i) 0

def GermRigidity : Prop :=
  ∃ Good, Determines Good ∧
    ∀ F : Gauge 2, SmoothNorm F → ∀ Ω, Domain Ω → Positive Ω →
      CollisionNull F Ω {s ∈ triangles F Ω | ¬ GoodPoint Good F Ω s} ∧
      ∀ U, Family F Ω 3 U → ∃ W, IsOpen W ∧ CollisionNull F Ω (U \ W) ∧
        ∀ s ∈ U ∩ W, GoodPoint Good F Ω s ∧ AnalyticPoint F Ω s

def NoArc : Prop :=
  ∀ F : Gauge 2, SmoothNorm F → ∀ Ω, Domain Ω → Positive Ω →
    (¬ AnalyticArc (frontier Ω) ∨ ¬ AnalyticArc (frontier (dualBody F))) →
      ¬ OpenFamily F Ω 3

def direction (t : ℝ) : P := !₂[Real.cos t, Real.sin t]

def Near (g h : P → ℝ) (k : ℕ) (ε : ℝ) : Prop :=
  ∀ t : ℝ, ∀ j ≤ k, |iteratedDeriv j (g ∘ direction) t -
    iteratedDeriv j (h ∘ direction) t| < ε

def Generic {α : Type} (valid : α → Prop) (H : α → P → ℝ) (goal : α → Prop) : Prop :=
  ∃ U : ℕ → Set α,
    (∀ n, (∀ x, valid x → x ∈ U n → ∃ k ε, 0 < ε ∧
      ∀ y, valid y → Near (H x) (H y) k ε → y ∈ U n) ∧
      (∀ x, valid x → ∀ k ε, 0 < ε → ∃ y ∈ U n, valid y ∧ Near (H x) (H y) k ε)) ∧
    ∀ x, valid x → (∀ n, x ∈ U n) → goal x

def GenericNorms : Prop :=
  Generic (SmoothNorm (d := 2)) (fun F => F)
    (fun F => ∀ Ω, Domain Ω → Positive Ω → CollisionNull F Ω (triangles F Ω))

def GenericTables : Prop :=
  Generic (fun Ω : Set P => Domain Ω ∧ Positive Ω) support
    (fun Ω => ∀ F, SmoothNorm F → CollisionNull F Ω (triangles F Ω))

abbrev Inputs := Fin 36 → ℝ
abbrev JetList := Fin 3 → Fin 13 → ℝ

def FiniteObstruction : Prop :=
  ∃ (D : ℕ → Set Inputs) (θ : ℕ → Inputs → Fin 3 → ℝ) (J : ℕ → Inputs → JetList),
    (∀ n, IsOpen (D n) ∧ ContDiffOn ℝ ∞ (θ n) (D n) ∧ ContDiffOn ℝ ∞ (J n) (D n) ∧
      ∀ x ∈ D n, Pairwise (fun i j => direction (θ n x i) ≠ direction (θ n x j) ∧
        direction (θ n x i) ≠ -direction (θ n x j))) ∧
    ∀ F : Gauge 2, SmoothNorm F → ∀ Ω, Domain Ω → Positive Ω →
      ¬ CollisionNull F Ω (triangles F Ω) →
        ∃ n x, x ∈ D n ∧ ∀ i j, iteratedDeriv j.val ((F : P → ℝ) ∘ direction)
          (θ n x i) = J n x i j

end MinkowskiBilliard.V3.Planar

namespace MinkowskiBilliard.V3
open Planar

def Theorem5 : Prop :=
  GermRigidity ∧ NoArc ∧ GenericNorms ∧ FiniteObstruction ∧ GenericTables

theorem check_5 : Theorem5 =
    (GermRigidity ∧ NoArc ∧
      Generic (SmoothNorm (d := 2)) (fun F => F)
        (fun F => ∀ Ω, Domain Ω → Positive Ω → CollisionNull F Ω (triangles F Ω)) ∧
      FiniteObstruction ∧ Generic (fun Ω : Set P => Domain Ω ∧ Positive Ω) support
        (fun Ω => ∀ F, SmoothNorm F → CollisionNull F Ω (triangles F Ω))) := rfl

end MinkowskiBilliard.V3
