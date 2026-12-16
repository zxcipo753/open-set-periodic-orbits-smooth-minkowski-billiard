module

public import MinkowskiBilliardLean.BlockTests

/-! Interpretation of the exact arithmetic tests in real coordinates. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff
namespace MinkowskiBilliard

namespace Blocks


namespace Triple
variable {a b : Triple Frac}
@[simp] theorem eqb_true : a.eqb b = true ↔ a.cast = b.cast := by
  simp [eqb,cast,and_assoc]

@[simp] theorem dot_cast : (a.dot b).coe = a.cast.dot b.cast := by simp [dot,cast]
@[simp] theorem plus_cast : (a.plus b).cast = a.cast.plus b.cast := by simp [plus,cast]
@[simp] theorem diff_cast : (a.diff b).cast = a.cast.diff b.cast := by simp [diff,cast]
@[simp] theorem scale_cast {t : Frac} : (a.scale t).cast = a.cast.scale t.coe := by simp [scale,cast]
@[simp] theorem area_cast : (a.area b).coe = a.cast.area b.cast := by simp [area,cast]

theorem parallel_real (h : a.parallel b = true) :
    ∃ t : ℝ, b.cast = a.cast.scale t := by
  simp only [parallel,Bool.and_eq_true,Bool.not_eq_true',Frac.eqb_false,Frac.eqb_true,Frac.mul,Frac.zero] at h
  obtain ⟨⟨hn,hy⟩,hz⟩ := h
  refine ⟨b.x.coe / a.x.coe,?_⟩
  simp only [cast,scale,Triple.mk.injEq]
  exact ⟨(div_mul_cancel₀ _ hn).symm,by field_simp; exact hy,by field_simp; exact hz⟩

end Triple

def Frame (A : Row ℝ) :=
  A.v.dot A.v = 1 ∧ A.X.dot A.X = 1 ∧ A.Y.dot A.Y = 1 ∧ A.v.dot A.X = 0 ∧
    A.v.dot A.Y = 0 ∧ A.X.dot A.Y = 0

structure Turn (A B : Row ℝ) : Prop where
  chord : A.q.plus (A.v.scale A.L) = B.q
  colX : ∃ t : ℝ, B.X.diff A.X = (B.v.diff A.v).scale t
  colY : ∃ t : ℝ, B.Y.diff A.Y = (B.v.diff A.v).scale t
  colD : ∃ t : ℝ, B.D.diff A.D = (B.v.diff A.v).scale t
  colE : ∃ t : ℝ, B.E.diff A.E = (B.v.diff A.v).scale t

theorem turn_real {A B : Row Frac} (h : turnCheck A B = true) : Turn A.cast B.cast := by
  simp only [turnCheck,Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨h₀,h₁⟩,h₂⟩,h₃⟩,h₄⟩ := h
  refine ⟨by simpa only [Triple.eqb_true,Triple.plus_cast,Triple.scale_cast] using! h₀,?_,?_,?_,?_⟩
  · simpa only [Triple.diff_cast] using! Triple.parallel_real h₁
  · simpa only [Triple.diff_cast] using! Triple.parallel_real h₂
  · simpa only [Triple.diff_cast] using! Triple.parallel_real h₃
  · simpa only [Triple.diff_cast] using! Triple.parallel_real h₄

structure Site (a : Key) (A : Row ℝ) : Prop where
  nonzero : A.v.x ≠ 0
  last : a.k+1 = len a.s → A.v.y = 0 ∧ A.q.y = 0 ∧ A.v.z ≠ 0 ∧ A.q.z ≠ 0
  internal : a.k+1 ≠ len a.s → A.v.y ≠ 0 ∧ A.q.y ≠ 0 ∧ A.v.y ≠ A.v.z ∧ A.q.y ≠ A.q.z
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
  (a.k+1 = len a.s ∧ b.k+1 = len b.s ∧ a.t = b.t) ∨
  (a.k+1 ≠ len a.s ∧ b.k+1 ≠ len b.s ∧ a.s = b.s ∧ a.k = b.k)

structure Apart (a b : Key) (A B : Row ℝ) : Prop where
  key : A.q.x = B.q.x ∨ A.v.x = B.v.x ∨ A.v.x = -B.v.x → Linked a b
  cut : A.v.area (B.q.diff A.q) = 0 → A.q.x = B.q.x ∨ A.q.x+A.L*A.v.x = B.q.x

theorem pair_real {r : Table3} {a b : Key} (h : pairCheck r a b = true) :
    Apart a b (keyRow r a).cast (keyRow r b).cast := by
  simp only [pairCheck,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',Frac.eqb_false,
    Frac.eqb_true,Frac.neg,Frac.zero,Frac.add,Frac.mul,Triple.area_cast,Triple.diff_cast] at h
  obtain ⟨h₁,h₂⟩ := h
  constructor
  · intro hi
    have hs : sameIndex a b = true :=
      h₁.resolve_right (fun hh => hi.elim hh.1.1 (fun he => he.elim hh.1.2 hh.2))
    simpa [Linked,sameIndex,Key.last,and_assoc] using hs
  · intro he
    exact Or.imp_left (fun e => e.resolve_left (not_not.mpr he)) h₂

theorem accum_cast (f : ℕ → Frac) (n : ℕ) :
    (accum f n).coe = ∑ k ∈ Finset.range n, (f k).coe := by
  induction n with
  | zero => simp [accum]
  | succ n ih => rw [accum,Frac.add,ih,Finset.sum_range_succ]

end Blocks
end MinkowskiBilliard
