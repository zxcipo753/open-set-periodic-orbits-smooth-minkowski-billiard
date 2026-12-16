module

public import MinkowskiBilliardLean.BlockDistinct
public import MinkowskiBilliardLean.ChoiceLengths

/-! Positive closure and nonincidence for every embedded block, including the two wrap-around transitions. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff
namespace MinkowskiBilliard

namespace Blocks

open Rank
variable [rk : Rank]


theorem row_step (a : Edge) (h : a.2.val+1 < len a.1.1) :
    (step a).1 = a.1 ∧ Turn (entry a) (entry (step a)) := by
  rw [show step a = ⟨a.1,⟨a.2.val+1,h⟩⟩ from step_inside edge_pos next a h]
  exact ⟨rfl,internal_turn _ _ _ h⟩

theorem point_initial (b : Node) : point (start b) = P b.1 • axis + R b.1 • e b.2 := by
  change embed b (row b.1 (next b).1 0).q = _
  rw [(initial_frame b.1 (next b).1).1]
  simp [embed]

theorem point_final (a : Edge) (h : a.2.val+1 = len a.1.1) :
    point a + (entry a).L • velocity a = point (step a) := by
  have he := (final_frame a.1.1 (next a.1).1 _ h).1
  rw [show step a = start (next a.1) from step_end edge_pos next a h,point_initial,point,velocity,
    ← embed_scale,← embed_plus]
  simp only [entry,rowK,key]
  rw [he]
  simp [embed]

theorem chord (a : Edge) : point (step a) - point a = (entry a).L • velocity a := by
  by_cases h : a.2.val+1 < len a.1.1
  · obtain ⟨hb,ht⟩ := row_step a h
    rw [point,point,velocity,hb,← ht.chord,embed_plus,embed_scale,add_sub_cancel_left]
  · have hh : a.2.val < len a.1.1 := a.2.isLt
    rw [← point_final a (by omega),add_sub_cancel_left]

theorem projected (a b : Edge) {t : ℝ} (he : point b - point a = t • velocity a) :
    t = 0 ∨ t = (entry a).L := by
  have h₁ : (entry b).q.x - (entry a).q.x = t*(entry a).v.x := by
    simpa only [point,velocity,inner_sub_right,inner_smul_right,axis_embed]
      using congrArg (fun z => inner ℝ axis z) he
  have h₂ : ((entry b).q.y+(entry b).q.z) - ((entry a).q.y+(entry a).q.z) =
      t*((entry a).v.y+(entry a).v.z) := by
    simpa only [point,velocity,map_sub,map_smul,smul_eq_mul,collapse_embed]
      using congrArg collapse he
  have hx : (entry a).v.area ((entry b).q.diff (entry a).q) = 0 := by
    simp only [Triple.area,Triple.diff]
    rw [h₁,show (entry b).q.y - (entry a).q.y + ((entry b).q.z - (entry a).q.z) =
      t*((entry a).v.y+(entry a).v.z) by linarith]
    ring
  have hh := (linked (key a) (key b)).cut hx
  change (entry a).q.x = (entry b).q.x ∨
    (entry a).q.x + (entry a).L*(entry a).v.x = (entry b).q.x at hh
  have hn : (entry a).v.x ≠ 0 := (data (key a)).nonzero
  rcases hh with h|h
  · exact .inl ((mul_eq_zero.mp (show t*(entry a).v.x = 0 by linarith)).resolve_right hn)
  · exact .inr (mul_right_cancel₀ hn (by linarith))

theorem reference : Lengths.Reference step velocity point (fun a => (entry a).L) := by
  refine ⟨fun a => (data (key a)).pos,chord,?_⟩
  intro b a hba hbs h
  obtain ⟨t,he⟩ := Submodule.mem_span_singleton.mp h
  rcases projected a b he.symm with e|e
  · subst t
    rw [zero_smul] at he
    exact hba (point_injective (sub_eq_zero.mp he.symm))
  · rw [e,← chord] at he
    exact hbs (point_injective (sub_left_inj.mp he.symm))

end Blocks
end MinkowskiBilliard
