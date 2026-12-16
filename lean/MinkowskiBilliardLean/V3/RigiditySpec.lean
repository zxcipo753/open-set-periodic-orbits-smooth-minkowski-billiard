module

public import MinkowskiBilliardLean.V3.ExistenceSpec
public import MinkowskiBilliardLean.CompactJets
public import Mathlib.Analysis.InnerProductSpace.Dual

/-! Finite order and nullity on the outgoing section. We use regular charts
in the ambient position and unit velocity variables. Collision nullity is
Lebesgue nullity in every smooth chart (a smooth positive density has the
same null sets). Derivatives are those of the actual third iterate. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function MeasureTheory
open scoped ContDiff
namespace MinkowskiBilliard.V3

variable {d : ℕ}

abbrev Parameters (d : ℕ) := Fin (2*(d-1)) → ℝ
def triangles (F : Gauge d) (Ω : Set (V d)) : Set (State d) :=
  {s | RegularOrbit F Ω 3 s}

def Chart (F : Gauge d) (Ω : Set (V d)) (D : Set (Parameters d))
    (φ : Parameters d → State d) : Prop :=
  IsOpen D ∧ MapsTo φ D (outgoing F Ω) ∧
    ∀ x ∈ D, ContDiffAt ℝ ∞ φ x ∧ Injective (fderiv ℝ φ x)

def HasCharts (F : Gauge d) (Ω : Set (V d)) : Prop :=
  ∀ s ∈ outgoing F Ω, ∃ D φ, Chart F Ω D φ ∧ s ∈ φ '' D

def CollisionNull (F : Gauge d) (Ω : Set (V d)) (U : Set (State d)) : Prop :=
  ∀ D φ, Chart F Ω D φ → volume (D ∩ φ ⁻¹' U) = 0

def Hypersurfaces (F : Gauge d) (Ω : Set (V d)) (U : Set (State d)) : Prop :=
  ∃ (D : ℕ → Set (Parameters d)) (φ : ℕ → Parameters d → State d)
      (g : ℕ → Parameters d → ℝ),
    (∀ n, Chart F Ω (D n) (φ n) ∧ InjOn (φ n) (D n) ∧
      ∀ x ∈ D n, ContDiffAt ℝ ∞ (g n) x ∧ fderiv ℝ (g n) x ≠ 0) ∧
    U ⊆ ⋃ n, φ n '' {x ∈ D n | g n x = 0}

def NoInterior (F : Gauge d) (Ω : Set (V d)) (U : Set (State d)) : Prop :=
  ∀ W, IsOpen W → W ∩ outgoing F Ω ⊆ U → W ∩ outgoing F Ω = ∅

def defect (F : Gauge d) (Ω : Set (V d)) (φ : Parameters d → State d)
    (x : Parameters d) := (billiard F Ω)^[3] (φ x) - φ x

def OrderLE (F : Gauge d) (Ω : Set (V d)) (s : State d) (r : ℕ) : Prop :=
  ∀ D φ, Chart F Ω D φ → ∀ x ∈ D, φ x = s →
    ContDiffAt ℝ ∞ (defect F Ω φ) x ∧
      ∃ j : ℕ, 0 < j ∧ j ≤ r ∧ iteratedFDeriv ℝ j (defect F Ω φ) x ≠ 0

def ExactOrder (F : Gauge d) (Ω : Set (V d)) (s : State d) (r : ℕ) : Prop :=
  (∃ D φ, Chart F Ω D φ ∧ s ∈ φ '' D) ∧ OrderLE F Ω s r ∧
    ∀ D φ, Chart F Ω D φ → ∀ x ∈ D, φ x = s → ∀ j < r,
      iteratedFDeriv ℝ j (defect F Ω φ) x = 0

def controlOrder (d : ℕ) : ℕ := if d = 2 then 4 else 3
def returnOrder (d : ℕ) : ℕ := if d = 2 then 3 else 2

def Obstruction (F : Gauge d) (Ω : Set (V d)) : Prop :=
  HasCharts F Ω ∧ (∀ s ∈ triangles F Ω, OrderLE F Ω s (returnOrder d)) ∧
    Hypersurfaces F Ω (triangles F Ω) ∧ CollisionNull F Ω (triangles F Ω) ∧
      NoInterior F Ω (triangles F Ω)

def Sharp (d : ℕ) : Prop :=
  ∃ F : ℕ → Gauge d, (∀ n, SmoothNorm (F n)) ∧ SmoothLimit F ∧
    ∀ n, ∃ Ω, Domain Ω ∧ Positive Ω ∧
      ∃ s ∈ triangles (F n) Ω, ExactOrder (F n) Ω s (returnOrder d)

def Uniform (d : ℕ) (ε : ℝ) : Prop :=
  ∀ F : Gauge d, SmoothNorm F → Circular.Close (controlOrder d) ε F →
    ∀ Ω, Domain Ω → Obstruction F Ω

def Theorem3 : Prop :=
  ∀ d : ℕ, 2 ≤ d → (∃ ε : ℝ, 0 < ε ∧ Uniform d ε) ∧ Sharp d

def support (Ω : Set (V d)) (v : V d) : ℝ :=
  sSup ((fun x => inner ℝ v x) '' closure Ω)

def SymmetricAt (Ω : Set (V d)) (o : V d) : Prop :=
  ∀ x, x ∈ Ω ↔ o + (o - x) ∈ Ω

def DualUniform (d : ℕ) (ε : ℝ) : Prop :=
  ∀ Ω : Set (V d), Domain Ω → Positive Ω →
    ∀ o, SymmetricAt Ω o → ∀ A : V d ≃L[ℝ] V d,
      Circular.Close (controlOrder d) ε (support ((fun x => A (x-o)) '' Ω)) →
        ∀ F : Gauge d, SmoothNorm F → Obstruction F Ω

def Corollary1 : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∃ ε : ℝ, 0 < ε ∧ Uniform d ε ∧ DualUniform d ε

theorem check_order (F : Gauge d) (Ω : Set (V d)) (s : State d) (r : ℕ) :
    OrderLE F Ω s r =
    (∀ D φ, Chart F Ω D φ → ∀ x ∈ D, φ x = s →
      ContDiffAt ℝ ∞ (fun y => (billiard F Ω)^[3] (φ y) - φ y) x ∧
        ∃ j : ℕ, 0 < j ∧ j ≤ r ∧ iteratedFDeriv ℝ j
          (fun y => (billiard F Ω)^[3] (φ y) - φ y) x ≠ 0) := rfl

theorem check_3 : Theorem3 =
    (∀ d : ℕ, 2 ≤ d → (∃ ε : ℝ, 0 < ε ∧ ∀ F : Gauge d, SmoothNorm F →
      (∀ x ∈ Metric.sphere (0:V d) 1, ∀ j ≤ (if d = 2 then 4 else 3),
        dist (iteratedFDeriv ℝ j F x) (iteratedFDeriv ℝ j (fun y : V d => ‖y‖) x) < ε) →
      ∀ Ω, Domain Ω → HasCharts F Ω ∧
        (∀ s ∈ triangles F Ω, OrderLE F Ω s (if d = 2 then 3 else 2)) ∧
        Hypersurfaces F Ω (triangles F Ω) ∧ CollisionNull F Ω (triangles F Ω) ∧
          NoInterior F Ω (triangles F Ω)) ∧
      ∃ F : ℕ → Gauge d, (∀ n, SmoothNorm (F n)) ∧ (∀ k, JetLimit F k) ∧
        ∀ n, ∃ Ω, Domain Ω ∧ Positive Ω ∧
          ∃ s ∈ triangles (F n) Ω, ExactOrder (F n) Ω s (if d = 2 then 3 else 2)) := rfl

theorem check_dual : Corollary1 =
    (∀ d : ℕ, 2 ≤ d → ∃ ε : ℝ, 0 < ε ∧ Uniform d ε ∧
      ∀ Ω : Set (V d), Domain Ω → Positive Ω → ∀ o, SymmetricAt Ω o →
        ∀ A : V d ≃L[ℝ] V d, Circular.Close (controlOrder d) ε
          (support ((fun x => A (x-o)) '' Ω)) →
          ∀ F : Gauge d, SmoothNorm F → Obstruction F Ω) := rfl

end MinkowskiBilliard.V3
