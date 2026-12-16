module

public import MinkowskiBilliardLean.Theorem1a
public import MinkowskiBilliardLean.Theorem1b
public import MinkowskiBilliardLean.Theorem1c
public import MinkowskiBilliardLean.Theorem1d

/-! The four statements in the paper and their joint consequence in every dimension. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff
namespace MinkowskiBilliard

theorem main_theorems : Thm1a ∧ Thm1b ∧ Thm1c ∧ Thm1d :=
  ⟨theorem_1a,theorem_1b,theorem_1c,theorem_1d⟩

/-- Smooth approximation in every dimension, with a periodic family for each term. -/
theorem all_dimensions (d : ℕ) (hd : 2 ≤ d) :
    ∃ F : ℕ → Gauge d, (∀ n, SmoothNorm (F n)) ∧ SmoothLimit F ∧
      ∀ n, ∃ Ω, Table Ω ∧ ∃ q, OpenFamily (F n) Ω q := by
  by_cases h : d = 2
  · subst d
    refine Circular.all_indices (R := fun G : Gauge 2 => ∃ Ω, Table Ω ∧ ∃ q, OpenFamily G Ω q) ?_
    intro k ε hε
    filter_upwards [Circular.planar_approx k ε hε] with n hn
    obtain ⟨F,hF,hc,Ω,ht,-,hf⟩ := hn
    exact ⟨F,hF,hc,Ω,ht,16*n+25,hf⟩
  obtain ⟨F,hF,hc,hf⟩ := theorem_1d d (by omega)
  refine ⟨F,hF,hc,fun n => ?_⟩
  obtain ⟨Ω,ht,-,ho⟩ := hf n
  exact ⟨Ω,ht,ho⟩

end MinkowskiBilliard
