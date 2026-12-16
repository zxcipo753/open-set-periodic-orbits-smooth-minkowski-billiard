module

public import MinkowskiBilliardLean.BlockAssembly

/-! A common construction for the full bounded-period theorem, with a linear period in the dimension. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff
namespace MinkowskiBilliard


namespace Blocks

open Rank
variable [rk : Rank]

theorem realize :
    ∃ F : Gauge (m+1), SmoothNorm F ∧ ∃ Ω, Table Ω ∧ IsConnected (frontier Ω) ∧
      OpenFamily F Ω (25*m) := by
  let : Nonempty Edge := ⟨start ⟨false,0⟩⟩
  rw [← card_edge]
  exact assembly.realize_high (Nat.succ_le_succ m_ge) axes

end Blocks

/-- The two sweeps have respectively thirteen and twelve flights per coordinate. -/
theorem linear_period (d : ℕ) (hd : 3 ≤ d) :
    ∃ F : Gauge d, SmoothNorm F ∧ ∃ Ω, Table Ω ∧ IsConnected (frontier Ω) ∧
      OpenFamily F Ω (25*(d-1)) := by
  cases d with
  | zero => omega
  | succ k =>
    let : Blocks.Rank := ⟨k,by omega⟩
    exact Blocks.realize

/-- Bounded period in all higher dimensions, including the fifty-flight case. -/
theorem theorem_1b : Thm1b := by
  refine ⟨?_,linear_period 3 le_rfl⟩
  intro d hd
  obtain ⟨F,hF,Ω,hΩ,hc,ho⟩ := linear_period d hd
  refine ⟨F,hF,Ω,hΩ,hc,25*(d-1),?_,ho⟩
  rw [mul_right_comm 2 (d-1)]
  exact Nat.mul_le_mul_right (d-1) (by omega)

end MinkowskiBilliard
