module

public import MinkowskiBilliardLean.V3.ConvexSequence
public import MinkowskiBilliardLean.V3.Witness
public import MinkowskiBilliardLean.V3.NineArea
public import MinkowskiBilliardLean.V3.Theorem1

/-! Existence results for convex tables and their original draft formulations. -/

public section
namespace MinkowskiBilliard.V3

theorem theorem_2 : Theorem2 := ⟨theorem_2i, theorem_2ii, theorem_2iii⟩

theorem existence_theorems : Theorem1 ∧ Theorem2 := ⟨theorem_1, theorem_2⟩

theorem convex_targets :
    ConvexDraft.Approximation ∧ ConvexDraft.Quantitative ∧ ConvexDraft.BoundedPeriod :=
  ⟨approximation_iff.mp theorem_1, quantitative_iff.mp theorem_2i, draft_bound⟩

end MinkowskiBilliard.V3
