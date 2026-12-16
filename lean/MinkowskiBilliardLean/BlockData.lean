module

public import MinkowskiBilliardLean.BlockCertificate
public import MinkowskiBilliardLean.BlockLaws

/-! Exact geometric identities for every entry and every pair in the rational construction. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff
namespace MinkowskiBilliard

namespace Blocks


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

theorem linked (a b : Key) : Apart a b (rowK a) (rowK b) :=
  pair_real (r := witness) (a := a) (b := b) (pair_checked a b)

theorem internal_turn (s t : Bool) (k : ℕ) (h : k+1 < len s) :
    Turn (row s t k) (row s t (k+1)) := by
  have hh := local_checked ⟨s,t,k,Nat.lt_of_succ_lt h⟩
  simp only [localCheck,Key.last,h.ne,decide_false,Bool.false_eq_true,↓reduceIte,
    Bool.and_eq_true] at hh
  exact turn_real hh.2

theorem initial (s t : Bool) :
    outCheck s (witness s t 0) = true ∧ sumCheck (witness s t) (len s) = true := by
  have hh := local_checked ⟨s,t,0,len_pos s⟩
  simp only [localCheck,Bool.and_eq_true,↓reduceIte] at hh
  exact hh.1.2

theorem totals (s t : Bool) :
    (∑ k : Fin (len s), (row s t k).L) = 1 ∧
    (∑ k : Fin (len s), (row s t k).L * (row s t k).D.dot (row s t k).v) = -2 ∧
    (∑ k : Fin (len s), (row s t k).L * (row s t k).E.dot (row s t k).v) = 1 := by
  have hh := (initial s t).2
  simp only [sumCheck,Bool.and_eq_true,Frac.eqb_true,accum_cast,Frac.one,Frac.neg,Frac.add,
    Frac.mul,Triple.dot_cast,one_add_one_eq_two,and_assoc] at hh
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

theorem final_frame (s t : Bool) (k : ℕ) (h : k+1 = len s) :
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

end Blocks
end MinkowskiBilliard
