module

public import MinkowskiBilliardLean.FrameWeights

/-! Choosing a closed reference polygon with fixed central totals, uniform positive lower bounds and arbitrarily short auxiliary flights. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff
namespace MinkowskiBilliard

namespace Circular

open Real

variable {m : ℕ} {F : Gauge (m+1)} {p : Control} {H : Repair m}
  {i : K m} {b : Bool} {a c : Pair} {g : U m → U m}

namespace Paths

variable (D : Paths m) {n : ℕ}


open Lengths

theorem signed_frame (j : J m) (k : Directions m) :
    ∃ a ∈ D.group j, D.speed a = frame k := by
  have hb (l : Fin (m+1)) : Both (marked j.1 j.2) (EuclideanSpace.single l 1) := by
    cases l using Fin.cases with
    | zero => exact marked_axis _ _
    | succ l => exact marked_axes _ _ l
  have he : ∃ x ∈ marked j.1 j.2, x.speed = frame k := by
    rcases k with ⟨l,_|_⟩
    · exact (hb l).1
    exact (hb l).2
  obtain ⟨x,hx,hv⟩ := he
  obtain ⟨a,ha,he⟩ := D.from_marked j hx
  exact ⟨a,ha,by rw [speed,he,hv]⟩

variable {D : Paths m}

structure Balanced (D : Paths m) (L : D.Edge → ℝ) (Q : D.Edge → E m) : Prop where
  ref : Reference D.step D.speed Q L
  sum : ∀ j, total (D.group j) L = central m

theorem Sound.lengths [NeZero m] (h : D.Sound p n) (hm : Model F p H) :
    ∃ lower : J m → D.Edge → ℝ, (∀ j, ∀ a ∈ D.group j, 0 < lower j a) ∧
      ∀ ε : ℝ, 0 < ε → ∃ (L : D.Edge → ℝ) (Q : D.Edge → E m), D.Balanced L Q ∧
        total (auxSet D.group) L < ε ∧ ∀ j, ∀ a ∈ D.group j, lower j a < L a := by
  choose T c hc using fun j => frame_center (D.signed_frame j)
  have he : Marked D.step D.speed D.group T c (fun _ => central m) :=
    ⟨D.cyclic,h.independent hm,D.group_disjoint,D.group_arc,hc,fun _ => central_pos m,D.copies⟩
  obtain ⟨l,hl,hh⟩ := he.choose_lengths
  refine ⟨l,fun j a ha => (hl j a ha).2,fun ε hε => ?_⟩
  obtain ⟨L,Q,hr,ht,hu,hb⟩ := hh ε hε
  exact ⟨L,Q,⟨hr,ht⟩,hu,hb⟩

def den (D : Paths m) (L : D.Edge → ℝ) (j : J m) := ∑ a ∈ D.group j, L a * price (D.shot a)

theorem den_pos (L : D.Edge → ℝ) (j : J m) (h : ∀ a ∈ D.group j, 0 < L a) : 0 < D.den L j := by
  apply Finset.sum_pos' (fun a ha => mul_nonneg (h a ha).le (center_flight 0 ha).nonneg)
  obtain ⟨x,hx,hp⟩ := marked_price j.1 j.2
  obtain ⟨a,ha,he⟩ := D.from_marked j hx
  exact ⟨a,ha,mul_pos (h a ha) (by rw [he]; exact hp)⟩

theorem den_mono {L M : D.Edge → ℝ} (j : J m) (h : ∀ a ∈ D.group j, L a < M a) :
    D.den L j ≤ D.den M j :=
  Finset.sum_le_sum fun a ha => mul_le_mul_of_nonneg_right (h a ha).le (center_flight 0 ha).nonneg

end Paths

end Circular
end MinkowskiBilliard
