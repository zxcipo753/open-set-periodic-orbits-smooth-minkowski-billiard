module

public import MinkowskiBilliardLean.SmoothExamples

/-! Smooth approximation with connected boundary in every dimension at least three. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff
namespace MinkowskiBilliard

/-- Theorem 1d. The sequence is indexed so that every term admits an open family. -/
theorem theorem_1d : Thm1d := by
  intro d hd
  cases d with
  | zero => omega
  | succ m => exact Circular.all_indices (Circular.higher_approx (m := m) (by omega))

end MinkowskiBilliard
