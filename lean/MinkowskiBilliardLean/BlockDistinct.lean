module

public import MinkowskiBilliardLean.BlockEmbedding
public import MinkowskiBilliardLean.CoordinateChecks

/-! Reference sites and unoriented velocity directions remain distinct after embedding all the blocks. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff
namespace MinkowskiBilliard

namespace Blocks

open Rank
variable [rk : Rank]


theorem source_eq {a b : Edge} (hs : a.1.1 = b.1.1) (hk : a.2.val = b.2.val)
    (hi : a.1.2 = b.1.2) : a = b :=
  pieces_eq (pieces_eq hs (congrArg Fin.val hi)) hk

theorem target_eq {a b : Edge} (ha : a.2.val+1 = len a.1.1) (hb : b.2.val+1 = len b.1.1)
    (ht : (next a.1).1 = (next b.1).1) (hi : (next a.1).2 = (next b.1).2) : a = b := by
  have he : next a.1 = next b.1 := pieces_eq ht (congrArg Fin.val hi)
  exact (last_eq edge_pos a ha).trans ((congrArg (last edge_pos) (next.injective he)).trans
    (last_eq edge_pos b hb).symm)

theorem identify {a b : Edge} {x y : Triple ℝ} {c : ℝ} (hc : c ≠ 0)
    (he : embed a.1 x = c • embed b.1 y) (hl : Linked (key a) (key b))
    (hy : x.y = c*y.y)
    (ht : b.2.val+1 = len b.1.1 → y.y = 0 ∧ y.z ≠ 0)
    (hs : b.2.val+1 ≠ len b.1.1 → y.y ≠ 0 ∧ y.y ≠ y.z) : a = b := by
  rcases hl with ⟨h₁,h₂,h₃⟩|⟨-,h₂,h₃,h₄⟩
  · apply target_eq h₁ h₂ h₃
    by_contra hn
    have hh := congrArg (fun w => inner ℝ (e (next b.1).2) w) he
    have hx : x.y = 0 := by rw [hy,(ht h₂).1,mul_zero]
    change inner ℝ (e (next b.1).2) (embed a.1 x) = inner ℝ (e (next b.1).2) (c • embed b.1 y) at hh
    rw [inner_smul_right,target_embed,e_embed,hx,ite_self,ite_eq_right (Ne.symm hn),add_zero] at hh
    exact mul_ne_zero hc (ht h₂).2 hh.symm
  · apply source_eq h₃ h₄
    by_contra hn
    have hh := congrArg (fun w => inner ℝ (e a.1.2) w) he
    change inner ℝ (e a.1.2) (embed a.1 x) = inner ℝ (e a.1.2) (c • embed b.1 y) at hh
    rw [source_embed,hy,inner_smul_right,e_embed,ite_eq_right hn,zero_add] at hh
    have hh' := mul_left_cancel₀ hc hh
    split at hh'
    · exact (hs h₂).2 hh'
    · exact (hs h₂).1 hh'

theorem point_injective : Injective point := by
  intro a b he
  have hx : (entry a).q.x = (entry b).q.x := by
    simpa only [point,axis_embed] using congrArg (fun z => inner ℝ axis z) he
  apply identify (a := a) (b := b) (x := (entry a).q) (y := (entry b).q) one_ne_zero
    (by rw [one_smul]; exact he) ((linked (key a) (key b)).key (.inl hx))
  · rw [one_mul]; exact (coefficient (key a) (key b)).1 hx
  · intro h
    have hh := (data (key b)).last h
    exact ⟨hh.2.1,hh.2.2.2⟩
  · intro h
    have hh := (data (key b)).internal h
    exact ⟨hh.2.1,hh.2.2.2⟩

theorem axes : Caps.Axes velocity := by
  refine ⟨v_unit,?_⟩
  intro b a hne h
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp h
  have hn := congrArg norm hc
  rw [norm_smul,v_unit,v_unit,mul_one,Real.norm_eq_abs] at hn
  have h₀ : c ≠ 0 := fun e => by simp [e] at hn
  have hx : (entry a).v.x = c*(entry b).v.x := by
    simpa only [velocity,axis_embed,inner_smul_right] using congrArg (fun z => inner ℝ axis z) hc.symm
  have hk : Linked (key a) (key b) ∧ (entry a).v.y = c*(entry b).v.y := by
    have hl := (linked (key a) (key b)).key
    have hy := (coefficient (key a) (key b)).2
    rcases le_total 0 c with hpos|hneg
    · rw [abs_of_nonneg hpos] at hn
      rw [hn,one_mul] at hx ⊢
      exact ⟨hl (.inr (.inl hx)),hy.1 hx⟩
    rw [abs_of_nonpos hneg] at hn
    rw [show c = -1 by linarith,neg_one_mul] at hx ⊢
    exact ⟨hl (.inr (.inr hx)),hy.2 hx⟩
  apply hne.symm
  apply identify (a := a) (b := b) (x := (entry a).v) (y := (entry b).v) h₀ hc.symm hk.1 hk.2
  · intro hh
    have he := (data (key b)).last hh
    exact ⟨he.1,he.2.2.1⟩
  · intro hh
    have he := (data (key b)).internal hh
    exact ⟨he.1,he.2.2.1⟩

end Blocks
end MinkowskiBilliard
