module

public import MinkowskiBilliardLean.V3.SheetInputs

/-! Full-paper `v4.0.0` headline specifications and native Mathlib `rfl` Spec-Gates.
Every existing `v3.1.0` theorem remains untouched; these statements formalize the
stronger `v4.0.0` theorems, propositions, corollaries, and closing curvature rank bound. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function MeasureTheory
open scoped ContDiff
namespace MinkowskiBilliard.V4

open V3

variable {d : ℕ}

/-- **Theorem 1 (`v4.0.0`, Smooth approximation)**:
For every `d ≥ 2` and every sufficiently large `Q ≥ Q₀`, a SINGLE smooth reversible
strongly convex norm `F Q` realizes EVERY integer `q ≥ Q` as the least period of an
open family on some smooth bounded convex table (simply connected when `d = 2`),
with quantitative rate `O_{d,k}(Q^{-1/2})` in every `C^k(S^{d-1})`. -/
def Theorem1 : Prop :=
  ∀ d : ℕ, 2 ≤ d →
    ∃ (Q₀ : ℕ) (F : ℕ → Gauge d),
      (∀ Q, SmoothNorm (F Q)) ∧
      SmoothLimit F ∧
      (∀ k : ℕ, ∃ C : ℝ, ∀ Q ≥ Q₀, ∀ x ∈ Metric.sphere (0 : V d) 1,
        dist (iteratedFDeriv ℝ k (F Q) x) (iteratedFDeriv ℝ k (fun y : V d => ‖y‖) x) ≤
          C / Real.sqrt (Q : ℝ)) ∧
      (∀ Q ≥ Q₀, ∀ q ≥ Q,
        ∃ Ω, Domain Ω ∧ (d = 2 → IsSimplyConnected Ω) ∧ OpenFamily (F Q) Ω q)

open ConvexDraft in
/-- **Theorem 2(i) (`v4.0.0`, 18-branch collision area > 1/650)**:
Includes both the 9 forward branches and the 9 time-reversed branches, all 18 pairwise
disjoint open families of least period 9, with total normalized collision area > 1/650. -/
def Theorem2i : Prop :=
  ∃ F : Gauge 2, SmoothNorm F ∧ ∃ Ω, Domain Ω ∧
    ∃ U U_rev : Set (State 2),
      Nonagon F Ω U ∧ SquareBranch F U ∧ Family F Ω 9 U_rev ∧
      ∃ γ L, Arclength Ω γ L ∧
        let total := area F γ L (outgoing F Ω)
        let branch := area F γ L U
        let B := fun i : Fin 9 => (billiard F Ω)^[i.val] '' U
        let R := fun i : Fin 9 => (billiard F Ω)^[i.val] '' U_rev
        let all18 : Bool × Fin 9 → Set (State 2) := fun p => if p.1 then R p.2 else B p.2
        Pairwise (fun p q => Disjoint (all18 p) (all18 q)) ∧
        (∀ s ∈ ⋃ p, all18 p, RegularOrbit F Ω 9 s) ∧
        0 < total ∧ branch = 4 * a * (1 / 50) ^ 2 ∧ 9 / 5000 < branch ∧
          1 / 12000 < branch / total ∧
          1 / 1300 < area F γ L (⋃ i, B i) / total ∧
          1 / 650 < area F γ L (⋃ p, all18 p) / total

/-- **Theorem 2(ii) (`v4.0.0`, All odd periods `q ≥ 9` in `C^2` Euclidean limit)**:
Every odd integer `q ≥ 9` (both `4n+1` and `4n+3`, `n ≥ 2`) occurs on a smooth bounded
convex planar table with norms converging to Euclidean in `C^2(S^1)`. -/
def Theorem2ii : Prop :=
  ∃ F : ℕ → Gauge 2, (∀ n, SmoothNorm (F n)) ∧ (∀ k ≤ 2, JetLimit F k) ∧
    ∀ n ≥ 4, ∃ Ω, Domain Ω ∧ OpenFamily (F n) Ω (2 * n + 1)

/-- **Theorem 2(iii) (`v4.0.0`, Linear period tails + exact 44-flight witness)**:
For every `d ≥ 2` (`m = d - 1 ≥ 1`), every period `q ≥ 13m + 4` and every period
`q ≥ 13m - 4` with `q ≡ m (mod 2)` is realized on a smooth bounded convex table,
plus the exact 44-flight witness in dimension three over `ℚ(√2)`. -/
def LinearPeriodTails : Prop :=
  ∀ d : ℕ, 2 ≤ d →
    let m := d - 1
    (∀ q ≥ 13 * m + 4, ∃ F : Gauge d, SmoothNorm F ∧ ∃ Ω, Domain Ω ∧ OpenFamily F Ω q) ∧
    (∀ q ≥ 13 * m - 4, q % 2 = m % 2 →
      ∃ F : Gauge d, SmoothNorm F ∧ ∃ Ω, Domain Ω ∧ OpenFamily F Ω q)

def Theorem2iii : Prop := LinearPeriodTails ∧ Witness44
def Theorem2 : Prop := Theorem2i ∧ Theorem2ii ∧ Theorem2iii

/-- Closeness in `C^{m,α}(S^{d-1})`: uniform `< ε` bound on all derivatives of order
`≤ m` together with the `α`-Hölder seminorm of the `m`-th derivative of `F - ‖·‖`. -/
def HolderClose (m : ℕ) (α ε : ℝ) (F : Gauge d) : Prop :=
  Circular.Close m ε F ∧
    ∀ x ∈ Metric.sphere (0 : V d) 1, ∀ y ∈ Metric.sphere (0 : V d) 1, x ≠ y →
      ‖(iteratedFDeriv ℝ m F x - iteratedFDeriv ℝ m (fun z : V d => ‖z‖) x) -
        (iteratedFDeriv ℝ m F y - iteratedFDeriv ℝ m (fun z : V d => ‖z‖) y)‖ /
          dist x y ^ α < ε

/-- Agreement of the third return with the identity through order `r - 1`
(i.e. order at least `r`) in every regular chart. -/
def OrderGE (F : Gauge d) (Ω : Set (V d)) (s : State d) (r : ℕ) : Prop :=
  (∃ D φ, Chart F Ω D φ ∧ s ∈ φ '' D) ∧
    ∀ D φ, Chart F Ω D φ → ∀ x ∈ D, φ x = s →
      ContDiffAt ℝ ∞ (defect F Ω φ) x ∧
        ∀ j < r, iteratedFDeriv ℝ j (defect F Ω φ) x = 0

/-- **Proposition 1 (`v4.0.0`, Differentiability threshold `C^{k-1,α}`)**:
For every `d ≥ 2`, `0 < α < 1`, and `ε > 0`, there exist a smooth reversible strongly
convex norm within `ε` of Euclidean in `C^{k-1,α}(S^{d-1})` and a smooth positively
curved table admitting a regular triangular orbit of order `> r` (and `≥ 5` when `d = 2`). -/
def Proposition1 : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ α : ℝ, 0 < α → α < 1 → ∀ ε : ℝ, 0 < ε →
    ∃ F : Gauge d, SmoothNorm F ∧ HolderClose (controlOrder d - 1) α ε F ∧
      ∃ Ω, Domain Ω ∧ Positive Ω ∧
        ∃ s ∈ triangles F Ω, OrderGE F Ω s (if d = 2 then 5 else 3) ∧
          ¬ OrderLE F Ω s (returnOrder d)

/-- Regular fixed point of `B^q` (`q ≥ 1`), without requiring `q` to be the minimal period. -/
def RegularFixed (F : Gauge d) (Ω : Set (V d)) (q : ℕ) (s : State d) : Prop :=
  0 < q ∧ (billiard F Ω)^[q] s = s ∧ ∀ i < q, ∃! u, Step F Ω ((billiard F Ω)^[i] s) u

/-- **Theorem 4 (`v4.0.0`, Positive-measure rational propagation exclusion)**:
In every dimension `d ≥ 2`, for every smooth reversible strongly convex norm and every
positively curved table, no positive-collision-measure set of regular fixed points of
`B^q` (`q ≥ 1`) in a product of algebraic patches propagates rationally. -/
def Theorem4 : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ F : Gauge d, SmoothNorm F → ∀ Ω, Domain Ω → Positive Ω →
    ∀ q : ℕ, 1 ≤ q → ∀ S : Set (State d),
      (∀ s ∈ S, RegularFixed F Ω q s) →
      ¬ CollisionNull F Ω S →
      ∀ A B : Set (V d), algebraicPatch A → algebraicPatch B →
        A ⊆ frontier Ω → B ⊆ frontier (dualBody F) →
        phase F '' S ⊆ A ×ˢ B →
        ¬ Propagates F Ω q S

section PlanarV4
open Planar

/-- At `s`, all six local contact graph Taylor series converge to real analytic germs. -/
def ConvergentTaylorPoint (F : Gauge 2) (Ω : Set P) (s : State 2) : Prop :=
  ∃ b f, LocalGraphs F Ω s b f ∧
    ∃ g : Arcs, (∀ i, AnalyticAt ℝ (g i) 0) ∧ ∀ j, SameJet f g j

/-- **Theorem 5, Part 1 (`v4.0.0`, Germ rigidity + density-point convergent Taylor series)**. -/
def GermRigidityV4 : Prop :=
  ∃ Good, Determines Good ∧
    ∀ F : Gauge 2, SmoothNorm F → ∀ Ω, Domain Ω → Positive Ω →
      CollisionNull F Ω
        {s ∈ triangles F Ω | ¬ (GoodPoint Good F Ω s ∧ ConvergentTaylorPoint F Ω s)} ∧
      ∀ U, Family F Ω 3 U → ∃ W, IsOpen W ∧ CollisionNull F Ω (U \ W) ∧
        ∀ s ∈ U ∩ W, GoodPoint Good F Ω s ∧ AnalyticPoint F Ω s

/-- Uniform order-4 triangular obstruction (with smooth curve cover and collision nullity). -/
def ObstructionOrder4 (F : Gauge 2) (Ω : Set P) : Prop :=
  HasCharts F Ω ∧ (∀ s ∈ triangles F Ω, OrderLE F Ω s 4) ∧
    Hypersurfaces F Ω (triangles F Ω) ∧ CollisionNull F Ω (triangles F Ω) ∧
      NoInterior F Ω (triangles F Ω)

/-- Residual set of planar norms giving order `≤ 4` simultaneously on ALL smooth convex
tables (including flat contacts). -/
def GenericNormsOrder4 : Prop :=
  Generic (SmoothNorm (d := 2)) (fun F => F)
    (fun F => ∀ Ω, Domain Ω → ObstructionOrder4 F Ω)

/-- Residual set of positively curved planar tables giving order `≤ 4` simultaneously
for ALL smooth reversible strongly convex norms. -/
def GenericTablesOrder4 : Prop :=
  Generic (fun Ω : Set P => Domain Ω ∧ Positive Ω) support
    (fun Ω => ∀ F, SmoothNorm F → ObstructionOrder4 F Ω)

abbrev Inputs17 := Fin 17 → ℝ
abbrev JetList5 := Fin 3 → Fin 6 → ℝ

/-- Fifth-order support-jet finite obstruction (`≤ 17` parameters vs `18` fifth-jet entries),
allowing flat table contacts. -/
def FiniteObstruction5 : Prop :=
  ∃ (D : ℕ → Set Inputs17) (θ : ℕ → Inputs17 → Fin 3 → ℝ) (J : ℕ → Inputs17 → JetList5),
    (∀ n, IsOpen (D n) ∧ ContDiffOn ℝ ∞ (θ n) (D n) ∧ ContDiffOn ℝ ∞ (J n) (D n) ∧
      ∀ x ∈ D n, Pairwise (fun i j => direction (θ n x i) ≠ direction (θ n x j) ∧
        direction (θ n x i) ≠ -direction (θ n x j))) ∧
    ∀ F : Gauge 2, SmoothNorm F → ∀ Ω, Domain Ω →
      ∀ s ∈ triangles F Ω, ¬ OrderLE F Ω s 4 →
        ∃ n x, x ∈ D n ∧ ∀ i j, iteratedDeriv j.val ((F : P → ℝ) ∘ direction)
          (θ n x i) = J n x i j

/-- Sharpness of the generic order-4 bound for a nonempty open set of norms. -/
def SharpGenericNorms : Prop :=
  ∃ F₀ : Gauge 2, SmoothNorm F₀ ∧ ∃ k : ℕ, ∃ ε : ℝ, 0 < ε ∧
    ∀ F : Gauge 2, SmoothNorm F → Near F₀ F k ε →
      ∃ Ω, Domain Ω ∧ Positive Ω ∧ ∃ s ∈ triangles F Ω, ExactOrder F Ω s 4

/-- Sharpness of the generic order-4 bound for a nonempty open set of positively curved tables. -/
def SharpGenericTables : Prop :=
  ∃ Ω₀ : Set P, Domain Ω₀ ∧ Positive Ω₀ ∧ ∃ k : ℕ, ∃ ε : ℝ, 0 < ε ∧
    ∀ Ω : Set P, Domain Ω → Positive Ω → Near (support Ω₀) (support Ω) k ε →
      ∃ F : Gauge 2, SmoothNorm F ∧ ∃ s ∈ triangles F Ω, ExactOrder F Ω s 4

/-- **Theorem 5 (`v4.0.0`, Complete planar rigidity, uniform generic order-4 & sharpness)**. -/
def Theorem5 : Prop :=
  GermRigidityV4 ∧ Planar.NoArc ∧ GenericNormsOrder4 ∧ FiniteObstruction5 ∧
    GenericTablesOrder4 ∧ SharpGenericNorms ∧ SharpGenericTables

/-- **Corollary 2 (`v4.0.0`, From positive area to an open analytic family after `C^∞`-small perturbation)**. -/
def Corollary2 : Prop :=
  ∀ F : Gauge 2, SmoothNorm F → ∀ Ω : Set P, Domain Ω → Positive Ω →
    ¬ CollisionNull F Ω (triangles F Ω) →
    ∀ k : ℕ, ∀ ε : ℝ, 0 < ε →
      ∃ F' : Gauge 2, SmoothNorm F' ∧ Near F F' k ε ∧
        ∃ Ω' : Set P, Domain Ω' ∧ Positive Ω' ∧ Near (support Ω) (support Ω') k ε ∧
          ∃ U, Family F' Ω' 3 U ∧ ∃ s ∈ U, AnalyticPoint F' Ω' s

/-- The 36 real 4-jet coordinates of six planar contact graph germs. -/
def jetCoords (X : Idx → P) (f : Arcs) : Inputs := fun j =>
  let p := Sheet.slot.symm j
  Sum.elim (fun k => X p.1 k) (fun k => iteratedDeriv (k.val + 1) (f p.1) 0) p.2

/-- **Proposition 2 (`v4.0.0`, Finite real polynomial existence criterion with jet correspondence)**:
Existence of an open triangular family for a smooth positively curved planar pair is equivalent
to real feasibility of an explicit finite rational polynomial system of equations and strict
inequalities over the 36 fourth-jet coordinates (across the finitely many graph chart choices),
with exact bidirectional realization of the 36-tuple of 4-jets. -/
def Proposition2 : Prop :=
  ∃ (eqs ineqs : Axis → Finset (MvPolynomial (Fin 36) ℚ)),
    ((∃ F : Gauge 2, SmoothNorm F ∧ ∃ Ω, Domain Ω ∧ Positive Ω ∧ OpenFamily F Ω 3) ↔
      (∃ b : Axis, ∃ z : Inputs,
        (∀ p ∈ eqs b, MvPolynomial.aeval z p = 0) ∧
        (∀ q ∈ ineqs b, 0 < MvPolynomial.aeval z q))) ∧
    (∀ b : Axis, ∀ z : Inputs,
      (∀ p ∈ eqs b, MvPolynomial.aeval z p = 0) →
      (∀ q ∈ ineqs b, 0 < MvPolynomial.aeval z q) →
      ∃ F : Gauge 2, SmoothNorm F ∧ ∃ Ω, Domain Ω ∧ Positive Ω ∧
        ∃ U, Family F Ω 3 U ∧ ∃ s ∈ U, ∃ f : Arcs,
          LocalGraphs F Ω s b f ∧ jetCoords (atContact F Ω s) f = z) ∧
    (∀ F : Gauge 2, SmoothNorm F → ∀ Ω, Domain Ω → Positive Ω →
      ∀ U, Family F Ω 3 U →
        ∃ s ∈ U, ∃ b : Axis, ∃ f : Arcs, LocalGraphs F Ω s b f ∧
          let z := jetCoords (atContact F Ω s) f
          (∀ p ∈ eqs b, MvPolynomial.aeval z p = 0) ∧
          (∀ q ∈ ineqs b, 0 < MvPolynomial.aeval z q))

end PlanarV4

/-- Second fundamental form (as a linear map `T_x ∂Ω → (T_x ∂Ω)*`) of a defining function `g` at `x`. -/
def secondForm (g : V d → ℝ) (x : V d) :
    LinearMap.ker (fderiv ℝ g x).toLinearMap →ₗ[ℝ] (LinearMap.ker (fderiv ℝ g x).toLinearMap →ₗ[ℝ] ℝ) where
  toFun u :=
    { toFun := fun v => fderiv ℝ (fderiv ℝ g) x u.1 v.1
      map_add' := fun v w => map_add _ _ _
      map_smul' := fun c v => map_smul _ _ _ }
  map_add' u₁ u₂ := by ext v; simp
  map_smul' c u := by ext v; simp

/-- Rank of the second fundamental form of `g` at `x`. -/
def curvatureRank (g : V d → ℝ) (x : V d) : ℕ :=
  Module.finrank ℝ (LinearMap.range (secondForm g x))

/-- **Section 17 Closing Theorem (`v4.0.0`, Necessary Curvature Rank Bound)**:
At any regular fixed point of `B^q` (`q ≥ 1`) with `dB^q = I`, for every impact index `i`,
`∑_{j ≠ i} rank(II_{X_j}) ≥ d - 1`. -/
def CurvatureRankBound : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ F : Gauge d, SmoothNorm F → ∀ Ω, Domain Ω →
    ∀ q : ℕ, 1 ≤ q → ∀ D φ, Chart F Ω D φ → ∀ x ∈ D,
      let s := φ x
      RegularFixed F Ω q s →
      fderiv ℝ (fun y => (billiard F Ω)^[q] (φ y) - φ y) x = 0 →
      ∀ g : Fin q → V d → ℝ,
        (∀ j : Fin q, Defining Ω (((billiard F Ω)^[j.val] s).1) (g j)) →
        ∀ i : Fin q, d - 1 ≤ ∑ j ∈ Finset.univ.erase i,
          curvatureRank (g j) (((billiard F Ω)^[j.val] s).1)

/-- Immediate planar corollary of Section 17: every orbit in an open planar periodic family
hits at least two contacts of positive curvature. -/
def PlanarTwoCurved : Prop :=
  ∀ F : Gauge 2, SmoothNorm F → ∀ Ω, Domain Ω →
    ∀ q U, Family F Ω q U → ∀ s ∈ U,
      ∀ g : Fin q → V 2 → ℝ,
        (∀ j : Fin q, Defining Ω (((billiard F Ω)^[j.val] s).1) (g j)) →
        ∃ j₁ j₂ : Fin q, j₁ ≠ j₂ ∧
          0 < curvatureRank (g j₁) (((billiard F Ω)^[j₁.val] s).1) ∧
          0 < curvatureRank (g j₂) (((billiard F Ω)^[j₂.val] s).1)

/-! Native Mathlib `rfl` Spec-Gates for all `v4.0.0` headline statements. -/

theorem check_v4_thm1 : Theorem1 =
    (∀ d : ℕ, 2 ≤ d → ∃ (Q₀ : ℕ) (F : ℕ → Seminorm ℝ (EuclideanSpace ℝ (Fin d))),
      (∀ Q, SmoothNorm (F Q)) ∧
      (∀ k, TendstoUniformlyOn (fun n => iteratedFDeriv ℝ k (F n))
        (iteratedFDeriv ℝ k (fun x : V d => ‖x‖)) atTop (Metric.sphere 0 1)) ∧
      (∀ k : ℕ, ∃ C : ℝ, ∀ Q ≥ Q₀, ∀ x ∈ Metric.sphere (0 : V d) 1,
        dist (iteratedFDeriv ℝ k (F Q) x) (iteratedFDeriv ℝ k (fun y : V d => ‖y‖) x) ≤
          C / Real.sqrt (Q : ℝ)) ∧
      (∀ Q ≥ Q₀, ∀ q ≥ Q, ∃ Ω, (Table Ω ∧ Convex ℝ Ω) ∧
        (d = 2 → SimplyConnectedSpace Ω) ∧ ∃ U, Family (F Q) Ω q U)) := rfl

open ConvexDraft in
theorem check_v4_thm2i : Theorem2i =
    (∃ F : Gauge 2, SmoothNorm F ∧ ∃ Ω, (Table Ω ∧ Convex ℝ Ω) ∧
      ∃ U U_rev : Set (State 2),
        Nonagon F Ω U ∧ SquareBranch F U ∧ Family F Ω 9 U_rev ∧
        ∃ γ L, Arclength Ω γ L ∧
          let total := area F γ L (outgoing F Ω)
          let branch := area F γ L U
          let B := fun i : Fin 9 => (billiard F Ω)^[i.val] '' U
          let R := fun i : Fin 9 => (billiard F Ω)^[i.val] '' U_rev
          let all18 : Bool × Fin 9 → Set (State 2) := fun p => if p.1 then R p.2 else B p.2
          Pairwise (fun p q => Disjoint (all18 p) (all18 q)) ∧
          (∀ s ∈ ⋃ p, all18 p, RegularOrbit F Ω 9 s) ∧
          0 < total ∧ branch = 4 * a * (1 / 50) ^ 2 ∧ 9 / 5000 < branch ∧
            1 / 12000 < branch / total ∧
            1 / 1300 < area F γ L (⋃ i, B i) / total ∧
            1 / 650 < area F γ L (⋃ p, all18 p) / total) := rfl

theorem check_v4_thm2ii : Theorem2ii =
    (∃ F : ℕ → Gauge 2, (∀ n, SmoothNorm (F n)) ∧ (∀ k ≤ 2, JetLimit F k) ∧
      ∀ n ≥ 4, ∃ Ω, (Table Ω ∧ Convex ℝ Ω) ∧ ∃ U, Family (F n) Ω (2 * n + 1) U) := rfl

theorem check_v4_thm2iii : Theorem2iii =
    ((∀ d : ℕ, 2 ≤ d →
      let m := d - 1
      (∀ q ≥ 13 * m + 4, ∃ F : Gauge d, SmoothNorm F ∧
        ∃ Ω, (Table Ω ∧ Convex ℝ Ω) ∧ ∃ U, Family F Ω q U) ∧
      (∀ q ≥ 13 * m - 4, q % 2 = m % 2 →
        ∃ F : Gauge d, SmoothNorm F ∧
          ∃ Ω, (Table Ω ∧ Convex ℝ Ω) ∧ ∃ U, Family F Ω q U)) ∧
      Witness44) := rfl

theorem check_v4_prop1 : Proposition1 =
    (∀ d : ℕ, 2 ≤ d → ∀ α : ℝ, 0 < α → α < 1 → ∀ ε : ℝ, 0 < ε →
      ∃ F : Gauge d, SmoothNorm F ∧ HolderClose (controlOrder d - 1) α ε F ∧
        ∃ Ω, (Table Ω ∧ Convex ℝ Ω) ∧ Positive Ω ∧
          ∃ s ∈ triangles F Ω, OrderGE F Ω s (if d = 2 then 5 else 3) ∧
            ¬ OrderLE F Ω s (returnOrder d)) := rfl

theorem check_v4_thm4 : Theorem4 =
    (∀ d : ℕ, 2 ≤ d → ∀ F : Gauge d, SmoothNorm F →
      ∀ Ω, (Table Ω ∧ Convex ℝ Ω) → Positive Ω →
      ∀ q : ℕ, 1 ≤ q → ∀ S : Set (State d),
        (∀ s ∈ S, 0 < q ∧ (billiard F Ω)^[q] s = s ∧
          ∀ i < q, ∃! u, Step F Ω ((billiard F Ω)^[i] s) u) →
        ¬ CollisionNull F Ω S →
        ∀ A B : Set (V d), algebraicPatch A → algebraicPatch B →
          A ⊆ frontier Ω → B ⊆ frontier {p | ∀ v, inner ℝ p v ≤ F v} →
          phase F '' S ⊆ A ×ˢ B →
          ¬ Propagates F Ω q S) := rfl

open Planar in
theorem check_v4_thm5 : Theorem5 =
    (GermRigidityV4 ∧ NoArc ∧
      Generic (SmoothNorm (d := 2)) (fun F => F)
        (fun F => ∀ Ω, (Table Ω ∧ Convex ℝ Ω) → ObstructionOrder4 F Ω) ∧
      FiniteObstruction5 ∧
      Generic (fun Ω : Set P => Domain Ω ∧ Positive Ω) support
        (fun Ω => ∀ F, SmoothNorm F → ObstructionOrder4 F Ω) ∧
      SharpGenericNorms ∧ SharpGenericTables) := rfl

open Planar in
theorem check_v4_cor2 : Corollary2 =
    (∀ F : Gauge 2, SmoothNorm F → ∀ Ω : Set P, (Table Ω ∧ Convex ℝ Ω) → Positive Ω →
      ¬ CollisionNull F Ω (triangles F Ω) →
      ∀ k : ℕ, ∀ ε : ℝ, 0 < ε →
        ∃ F' : Gauge 2, SmoothNorm F' ∧ Near F F' k ε ∧
          ∃ Ω' : Set P, (Table Ω' ∧ Convex ℝ Ω') ∧ Positive Ω' ∧
            Near (support Ω) (support Ω') k ε ∧
            ∃ U, Family F' Ω' 3 U ∧ ∃ s ∈ U, AnalyticPoint F' Ω' s) := rfl

open Planar in
theorem check_v4_prop2 : Proposition2 =
    (∃ (eqs ineqs : Axis → Finset (MvPolynomial (Fin 36) ℚ)),
      ((∃ F : Gauge 2, SmoothNorm F ∧ ∃ Ω, Domain Ω ∧ Positive Ω ∧ OpenFamily F Ω 3) ↔
        (∃ b : Axis, ∃ z : Inputs,
          (∀ p ∈ eqs b, MvPolynomial.aeval z p = 0) ∧
          (∀ q ∈ ineqs b, 0 < MvPolynomial.aeval z q))) ∧
      (∀ b : Axis, ∀ z : Inputs,
        (∀ p ∈ eqs b, MvPolynomial.aeval z p = 0) →
        (∀ q ∈ ineqs b, 0 < MvPolynomial.aeval z q) →
        ∃ F : Gauge 2, SmoothNorm F ∧ ∃ Ω, Domain Ω ∧ Positive Ω ∧
          ∃ U, Family F Ω 3 U ∧ ∃ s ∈ U, ∃ f : Arcs,
            LocalGraphs F Ω s b f ∧ jetCoords (atContact F Ω s) f = z) ∧
      (∀ F : Gauge 2, SmoothNorm F → ∀ Ω, Domain Ω → Positive Ω →
        ∀ U, Family F Ω 3 U →
          ∃ s ∈ U, ∃ b : Axis, ∃ f : Arcs, LocalGraphs F Ω s b f ∧
            let z := jetCoords (atContact F Ω s) f
            (∀ p ∈ eqs b, MvPolynomial.aeval z p = 0) ∧
            (∀ q ∈ ineqs b, 0 < MvPolynomial.aeval z q))) := rfl

theorem check_v4_curvature_rank : CurvatureRankBound =
    (∀ d : ℕ, 2 ≤ d → ∀ F : Gauge d, SmoothNorm F → ∀ Ω, (Table Ω ∧ Convex ℝ Ω) →
      ∀ q : ℕ, 1 ≤ q → ∀ D φ, Chart F Ω D φ → ∀ x ∈ D,
        let s := φ x
        RegularFixed F Ω q s →
        fderiv ℝ (fun y => (billiard F Ω)^[q] (φ y) - φ y) x = 0 →
        ∀ g : Fin q → V d → ℝ,
          (∀ j : Fin q, Defining Ω (((billiard F Ω)^[j.val] s).1) (g j)) →
          ∀ i : Fin q, d - 1 ≤ ∑ j ∈ Finset.univ.erase i,
            Module.finrank ℝ (LinearMap.range (secondForm (g j) (((billiard F Ω)^[j.val] s).1)))) := rfl

end MinkowskiBilliard.V4
