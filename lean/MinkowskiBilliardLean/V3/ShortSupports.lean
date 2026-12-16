module

public import MinkowskiBilliardLean.V3.ShortGeometry

/-! Support inequalities after embedding consecutive ordered pairs of axes. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff
namespace MinkowskiBilliard.V3.Poly

open Blocks (Triple Row Frac)
def nrm (a : Key) := (outward witness a).cast

theorem height_pos (a : Key) : 0 < (nrm a).dot (rowK a).q := by
  have h := eachKey_spec height_ok a
  simp only [heightTest,Frac.ltb_true,Frac.zero,Triple.dot_cast] at h
  exact h

structure Supports (a b : Key) (n p q : Triple ℝ) : Prop where
  none : n.x*q.x < n.dot p
  same : (a.s = a.t ↔ b.s = b.t) → ¬(a.s = b.s ∧ a.k = b.k) → n.dot q < n.dot p
  left : ¬(a.s ≠ a.t ∧ b.s ≠ b.t) → n.x*q.x + n.y*q.z < n.dot p
  right : ¬(a.s ≠ a.t ∧ b.s ≠ b.t) → n.x*q.x + n.z*q.y < n.dot p
  swap : ¬(a.s = a.t ↔ b.s = b.t) → n.x*q.x + n.y*q.z + n.z*q.y < n.dot p

theorem margins (a b : Key) : Supports a b (nrm a) (rowK a).q (rowK b).q := by
  have h := support_checked a b
  simp only [supportTest,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',Frac.ltb_true,
    Frac.add,Frac.mul,Triple.dot_cast,Bool.beq_eq_decide_eq,decide_eq_true_eq,
    decide_eq_false_iff_not,decide_eq_decide] at h
  obtain ⟨⟨⟨⟨hu,hd⟩,hl⟩,hr⟩,hs⟩ := h
  exact ⟨hu,fun ha hb => hd.resolve_left (fun e => e.elim (fun h => h ha) hb),
    fun ha => hl.resolve_left ha,fun ha => hr.resolve_left ha,fun ha => hs.resolve_left ha⟩

open Blocks (Rank Node next m_ge different embed e_embed axis_embed embed_inner)
open Blocks.Rank
variable [rk : Rank]

theorem order_index (b : Node) :
    (b.1 = (next b).1 ↔ b.2.val+1 < m) ∧
    ((next b).2.val = if b.2.val+1 < m then b.2.val+1 else 0) := by
  have hb : b.2.val < m := b.2.isLt
  by_cases h : b.2.val+1 < m
  · rw [Blocks.node_inside b h]
    simp [h]
  rw [Blocks.node_end b (by omega)]
  simp [h]

theorem projected_height (a b : Edge) (hne : a ≠ b) :
    inner ℝ (embed a.1 (nrm (key a))) (point b) <
      inner ℝ (embed a.1 (nrm (key a))) (point a) := by
  let n := nrm (key a)
  let p := (entry a).q
  let q := (entry b).q
  have hh : Supports (key a) (key b) n p q := margins (key a) (key b)
  obtain ⟨ha,ha'⟩ := order_index a.1
  obtain ⟨hb,hb'⟩ := order_index b.1
  have ia : a.1.2.val < m := a.1.2.isLt
  have ib : b.1.2.val < m := b.1.2.isLt
  change inner ℝ (embed a.1 n) (embed b.1 q) < inner ℝ (embed a.1 n) (embed a.1 p)
  rw [embed_inner]
  conv_lhs => lhs; rw [embed]
  simp only [inner_add_left,real_inner_smul_left,axis_embed,e_embed]
  by_cases he : a.1.2 = b.1.2
  · have ei := congrArg Fin.val he
    have he' : (next a.1).2 = (next b.1).2 := Fin.ext (by rw [ha',hb',ei])
    have hl : (key a).s = (key a).t ↔ (key b).s = (key b).t :=
      ha.trans (by rw [ei]; exact hb.symm)
    have hnd : ¬ ((key a).s = (key b).s ∧ (key a).k = (key b).k) :=
      fun h => hne (source_eq h.1 h.2 he)
    simpa only [he,he',ite_eq_left rfl,ite_eq_right (different b.1),
      ite_eq_right (different b.1).symm,zero_add,add_zero,Triple.dot] using! hh.same hl hnd
  have hi : a.1.2.val ≠ b.1.2.val := fun e => he (Fin.ext e)
  have ne : (next a.1).2 ≠ (next b.1).2 := fun e => by
    have e' := congrArg Fin.val e
    rw [ha',hb'] at e'
    split_ifs at e' <;> omega
  have notBoth : ¬ ((key a).s ≠ (key a).t ∧ (key b).s ≠ (key b).t) := by
    change ¬ (a.1.1 ≠ (next a.1).1 ∧ b.1.1 ≠ (next b.1).1)
    rw [Ne,Ne,ha,hb]
    omega
  rw [ite_eq_right he,ite_eq_right ne,zero_add,add_zero]
  by_cases hl : a.1.2 = (next b.1).2
  · rw [ite_eq_left hl]
    by_cases hr : (next a.1).2 = b.1.2
    · rw [ite_eq_left hr]
      apply hh.swap
      change ¬ (a.1.1 = (next a.1).1 ↔ b.1.1 = (next b.1).1)
      rw [ha,hb]
      have hl' := congrArg Fin.val hl
      have hr' := congrArg Fin.val hr
      rw [hb'] at hl'
      rw [ha'] at hr'
      split_ifs at hl' hr' <;> omega
    rw [ite_eq_right hr,mul_zero,add_zero]
    exact hh.left notBoth
  rw [ite_eq_right hl,mul_zero,add_zero]
  by_cases hr : (next a.1).2 = b.1.2
  · rw [ite_eq_left hr]
    exact hh.right notBoth
  rw [ite_eq_right hr,mul_zero,add_zero]
  exact hh.none

end MinkowskiBilliard.V3.Poly
