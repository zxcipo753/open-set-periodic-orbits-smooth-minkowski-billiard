module

public import MinkowskiBilliardLean.ConvexApproximation
public import MinkowskiBilliardLean.SmoothExamples

/-! The two planar approximation statements, retaining every required period index. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff
namespace MinkowskiBilliard

/-- Smooth approximation with obstacles and least periods 16N+25 for all sufficiently large N. -/
theorem obstacle_approximation :
    ∃ F : ℕ → Gauge 2, (∀ n, SmoothNorm (F n)) ∧ SmoothLimit F ∧
      ∀ᶠ N in atTop, ∃ Ω, Table Ω ∧ InteriorObstacles Ω ∧ OpenFamily (F N) Ω (16*N+25) :=
  Circular.diagonal Circular.planar_approx

/-- Theorem 1c, including the convex sequence of least periods 4n+1 for every n ≥ 2. -/
theorem theorem_1c : Thm1c := ⟨convex_approximation,obstacle_approximation⟩

end MinkowskiBilliard
