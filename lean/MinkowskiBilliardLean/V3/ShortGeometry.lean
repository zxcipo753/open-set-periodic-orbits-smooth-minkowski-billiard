module

public import MinkowskiBilliardLean.V3.ShortOrder

/-! Embedding and incidences of the reference chords. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff
namespace MinkowskiBilliard.V3.Poly

open Blocks (Rank K J Node E next m_ge mpos active active_self active_next active_other
  different axis e embed Triple Row embed_inner embed_scale embed_plus axis_embed e_embed source_embed target_embed pieces_eq last last_eq step_inside step_end Turn)
open Blocks.Rank
variable [rk : Rank]

def velocity (a : Edge) := embed a.1 (entry a).v
def point (a : Edge) := embed a.1 (entry a).q
def acc (a : Edge) := embed a.1 (entry a).D
def corr (a : Edge) := embed a.1 (entry a).E

theorem v_unit (a : Edge) : ‖velocity a‖ = 1 := by
  have h : inner ℝ (velocity a) (velocity a) = 1 := (embed_inner _ _ _).trans (data (key a)).frame.1
  rw [real_inner_self_eq_norm_sq] at h
  nlinarith [norm_nonneg (velocity a)]

theorem radial (a : Edge) : inner ℝ (acc a) (velocity a) < 0 := by
  rw [acc,velocity,embed_inner]; exact (data (key a)).curved


theorem source_eq {a b : Edge} (hs : a.1.1 = b.1.1) (hk : a.2.val = b.2.val)
    (hi : a.1.2 = b.1.2) : a = b :=
  pieces_eq (pieces_eq hs (congrArg Fin.val hi)) hk

theorem target_eq {a b : Edge} (ha : a.2.val+1 = countEdge a.1) (hb : b.2.val+1 = countEdge b.1)
    (ht : (next a.1).1 = (next b.1).1) (hi : (next a.1).2 = (next b.1).2) : a = b := by
  have he : next a.1 = next b.1 := pieces_eq ht (congrArg Fin.val hi)
  exact (last_eq edge_pos a ha).trans ((congrArg (last edge_pos) (next.injective he)).trans
    (last_eq edge_pos b hb).symm)

theorem identify {a b : Edge} {x y : Triple ℝ} {c : ℝ} (hc : c ≠ 0)
    (he : embed a.1 x = c • embed b.1 y) (hl : Linked (key a) (key b))
    (hy : x.y = c*y.y)
    (ht : b.2.val+1 = countEdge b.1 → y.y = 0 ∧ y.z ≠ 0)
    (hs : b.2.val+1 ≠ countEdge b.1 → y.y ≠ 0 ∧ y.y ≠ y.z) : a = b := by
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
    have hl := (linked (key a) (key b)).1
    have hy := (linked (key a) (key b)).2
    rcases le_total 0 c with hpos|hneg
    · rw [abs_of_nonneg hpos] at hn
      rw [hn,one_mul] at hx ⊢
      exact ⟨hl (.inl hx),hy.1 hx⟩
    rw [abs_of_nonpos hneg] at hn
    rw [show c = -1 by linarith,neg_one_mul] at hx ⊢
    exact ⟨hl (.inr hx),hy.2 hx⟩
  apply hne.symm
  apply identify (a := a) (b := b) (x := (entry a).v) (y := (entry b).v) h₀ hc.symm hk.1 hk.2
  · intro hh
    have he := (data (key b)).last hh
    exact ⟨he.1,he.2.2.1⟩
  · intro hh
    have he := (data (key b)).internal hh
    exact ⟨he.1,he.2.2.1⟩


theorem row_step (a : Edge) (h : a.2.val+1 < countEdge a.1) :
    (step a).1 = a.1 ∧ Turn (entry a) (entry (step a)) := by
  rw [show step a = ⟨a.1,⟨a.2.val+1,h⟩⟩ from step_inside edge_pos next a h]
  exact ⟨rfl,internal_turn _ _ _ h⟩

theorem point_initial (b : Node) : point (start b) = P b.1 • axis + R b.1 • e b.2 := by
  change embed b (row b.1 (next b).1 0).q = _
  rw [(initial_frame b.1 (next b).1).1]
  simp [embed]

theorem point_final (a : Edge) (h : a.2.val+1 = countEdge a.1) :
    point a + (entry a).L • velocity a = point (step a) := by
  have he := (final_frame a.1.1 (next a.1).1 _ h).1
  rw [show step a = start (next a.1) from step_end edge_pos next a h,point_initial,point,velocity,
    ← embed_scale,← embed_plus]
  simp only [entry,rowK,key]
  rw [he]
  simp [embed]

theorem chord (a : Edge) : point (step a) - point a = (entry a).L • velocity a := by
  by_cases h : a.2.val+1 < countEdge a.1
  · obtain ⟨hb,ht⟩ := row_step a h
    rw [point,point,velocity,hb,← ht.chord,embed_plus,embed_scale,add_sub_cancel_left]
  · have hh : a.2.val < countEdge a.1 := a.2.isLt
    rw [← point_final a (by omega),add_sub_cancel_left]

end MinkowskiBilliard.V3.Poly
