module

public import MinkowskiBilliardLean.V3.ShortCertificate
public import MinkowskiBilliardLean.BlockLaws

/-! Exact geometric identities for every entry and every pair in the rational construction. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff
namespace MinkowskiBilliard

namespace V3.Poly
open Blocks (Triple Row Frac Table3 Frame Turn turn_real accum_cast)


structure Site (a : Key) (A : Row ℝ) : Prop where
  nonzero : A.v.x ≠ 0
  last : a.k+1 = len a.s a.t → A.v.y = 0 ∧ A.q.y = 0 ∧ A.v.z ≠ 0 ∧ A.q.z ≠ 0
  internal : a.k+1 ≠ len a.s a.t → A.v.y ≠ 0 ∧ A.q.y ≠ 0 ∧ A.v.y ≠ A.v.z ∧ A.q.y ≠ A.q.z
  frame : Frame A
  curved : A.D.dot A.v < 0
  pos : 0 < A.L

theorem site_real {r : Table3} {a : Key} (h : siteCheck r a = true) :
    Site a (keyRow r a).cast := by
  simp only [siteCheck,Bool.and_eq_true,Bool.not_eq_true',Frac.eqb_false,Frac.eqb_true,
    Frac.ltb_true,Frac.zero,Frac.one,Triple.dot_cast] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h₀,h₁⟩,e₁⟩,e₂⟩,e₃⟩,e₄⟩,e₅⟩,e₆⟩,h₂⟩,h₃⟩ := h
  refine ⟨h₀,?_,?_,⟨e₁,e₂,e₃,e₄,e₅,e₆⟩,h₂,h₃⟩
  · intro hh
    simpa [Key.last,hh,and_assoc] using! h₁
  · intro hh
    simpa [Key.last,hh,and_assoc] using! h₁

def Linked (a b : Key) :=
  (a.k+1 = len a.s a.t ∧ b.k+1 = len b.s b.t ∧ a.t = b.t) ∨
  (a.k+1 ≠ len a.s a.t ∧ b.k+1 ≠ len b.s b.t ∧ a.s = b.s ∧ a.k = b.k)

def row (s t : Bool) (k : ℕ) := (witness s t k).cast
def rowK (a : Key) := row a.s a.t a.k

def C (s : Bool) := (cosA s).coe
def S (s : Bool) := (sinA s).coe
def P (s : Bool) := (anchor s).1.coe
def R (s : Bool) := (anchor s).2.coe
def sign (s : Bool) : ℝ := if s then -1 else 1

theorem CS (s : Bool) : C s ^ 2 + S s ^ 2 = 1 := by
  cases s <;> norm_num [C,S,cosA,sinA,Frac.coe,Frac.den]

theorem data (a : Key) : Site a (rowK a) :=
  site_real (r := witness) (a := a) (by
    have h := local_checked a
    simp only [localCheck,Bool.and_eq_true] at h
    exact h.1.1)

theorem linked (a b : Key) :
    ((rowK a).v.x = (rowK b).v.x ∨ (rowK a).v.x = -(rowK b).v.x → Linked a b) ∧
    ((rowK a).v.x = (rowK b).v.x → (rowK a).v.y = (rowK b).v.y) ∧
    ((rowK a).v.x = -(rowK b).v.x → (rowK a).v.y = -(rowK b).v.y) := by
  have h := pair_checked a b
  simp only [pairCheck,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',Frac.eqb_false,
    Frac.eqb_true,Frac.neg] at h
  refine ⟨?_,fun e => h.1.2.resolve_left (not_not.mpr e),fun e => h.2.resolve_left (not_not.mpr e)⟩
  intro hi
  have hs : sameIndex a b = true := h.1.1.resolve_right fun hh => hi.elim hh.1 hh.2
  simpa [Linked,sameIndex,Key.last,and_assoc] using hs

theorem internal_turn (s t : Bool) (k : ℕ) (h : k+1 < len s t) :
    Turn (row s t k) (row s t (k+1)) := by
  have hh := local_checked ⟨s,t,k,Nat.lt_of_succ_lt h⟩
  simp only [localCheck,Key.last,h.ne,decide_false,Bool.false_eq_true,↓reduceIte,
    Bool.and_eq_true] at hh
  exact turn_real hh.2

theorem initial (s t : Bool) :
    outCheck s (witness s t 0) = true ∧ sumCheck (witness s t) (len s t) = true := by
  have hh := local_checked ⟨s,t,0,len_pos s t⟩
  simp only [localCheck,Bool.and_eq_true,↓reduceIte] at hh
  exact hh.1.2

theorem totals (s t : Bool) :
    (∑ k : Fin (len s t), (row s t k).L * (row s t k).D.dot (row s t k).v) = -2 ∧
    (∑ k : Fin (len s t), (row s t k).L * (row s t k).E.dot (row s t k).v) = 1 := by
  have hh := (initial s t).2
  simp only [sumCheck,Bool.and_eq_true,Frac.eqb_true,accum_cast,Frac.one,Frac.neg,Frac.add,
    Frac.mul,Triple.dot_cast,one_add_one_eq_two] at hh
  simpa only [row,Row.cast,← Fin.sum_univ_eq_sum_range] using hh

theorem initial_frame (s t : Bool) :
    let A := row s t 0
    let a : Triple ℝ := ⟨C s,-S s,0⟩
    let b : Triple ℝ := ⟨S s,C s,0⟩
    A.q = ⟨P s,R s,0⟩ ∧ A.v = b ∧ A.X = a.scale (sign s) ∧ A.Y = ⟨0,0,1⟩ ∧
      A.D = (a.plus b).scale (-2) ∧ A.E = ⟨0,0,0⟩ := by
  have h := (initial s t).1
  simp only [outCheck,Bool.and_eq_true,Triple.eqb_true,Triple.plus_cast,Triple.scale_cast,
    Frac.neg,Frac.add,Frac.one,one_add_one_eq_two,and_assoc] at h
  cases s <;> simpa only [sign,↓reduceIte,Bool.false_eq_true,Triple.scale_cast,Frac.neg,Frac.one,
    Triple.cast,Frac.zero,Triple.scale,mul_one,one_mul,Frac.mul] using! h

theorem final_frame (s t : Bool) (k : ℕ) (h : k+1 = len s t) :
    let A := row s t k
    let a : Triple ℝ := ⟨C t,0,-S t⟩
    let b : Triple ℝ := ⟨S t,0,C t⟩
    A.q.plus (A.v.scale A.L) = ⟨P t,0,R t⟩ ∧ A.v = a ∧ A.X = ⟨0,1,0⟩ ∧ A.Y = b.scale (-1) ∧
      A.D = (a.plus b).scale (-2) ∧ A.E = ⟨0,0,0⟩ := by
  have hh := local_checked ⟨s,t,k,by omega⟩
  simp only [localCheck,Key.last,h,decide_true,↓reduceIte,Bool.and_eq_true] at hh
  have hr := hh.2
  simp only [inCheck,Bool.and_eq_true,Triple.eqb_true,Triple.plus_cast,Triple.scale_cast,
    Frac.neg,Frac.add,Frac.one,one_add_one_eq_two,and_assoc] at hr
  simpa only [Triple.cast,Frac.zero,Frac.one,Frac.neg] using! hr

end V3.Poly
end MinkowskiBilliard
