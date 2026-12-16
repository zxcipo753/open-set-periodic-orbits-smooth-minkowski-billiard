module

public import MinkowskiBilliardLean.V3.RegularEquation
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-! Restriction to a line. Its top coefficient is independent of the base point. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff
namespace MinkowskiBilliard.V3.Chord
open MvPolynomial

variable {σ : Type} {p : MvPolynomial σ ℂ} {x v : σ → ℂ}

def alongLine (x v : σ → ℂ) :=
  aeval (R := ℂ) (fun i => Polynomial.C (x i) + Polynomial.X * Polynomial.C (v i))

theorem along_eval (p : MvPolynomial σ ℂ) (x v : σ → ℂ) (t : ℂ) :
    (alongLine x v p).eval t = eval (x+t • v) p := by
  induction p using MvPolynomial.induction_on with
  | C r => simp [alongLine,Polynomial.algebraMap_eq]
  | add _ _ h k => rw [map_add,Polynomial.eval_add,h,k,map_add]
  | mul_X _ i h =>
    rw [map_mul,Polynomial.eval_mul,h,map_mul,eval_X]
    simp [alongLine]
    exact Or.inl (mul_comm _ _)

def topForm (p : MvPolynomial σ ℂ) := homogeneousComponent p.totalDegree p

theorem top_nonzero (hp : p ≠ 0) : topForm p ≠ 0 := by
  obtain ⟨s,hs,e⟩ := Finset.exists_mem_eq_sup p.support (support_nonempty.mpr hp)
    (fun m => m.sum fun _ n => n)
  intro hz
  have h := congrArg (fun q : MvPolynomial σ ℂ => q.coeff s) hz
  change (topForm p).coeff s = (0 : MvPolynomial σ ℂ).coeff s at h
  rw [topForm,coeff_homogeneousComponent,ite_eq_left (show s.degree = p.totalDegree from e.symm)] at h
  exact (mem_support_iff.mp hs) h

theorem along_monomial (s : σ →₀ ℕ) (c : ℂ) (x v : σ → ℂ) :
    let m := monomial s c
    (alongLine x v m).natDegree ≤ m.totalDegree ∧
      (alongLine x v m).coeff m.totalDegree = eval v m := by
  refine MvPolynomial.induction_on_monomial (motive := fun m : MvPolynomial σ ℂ =>
    (alongLine x v m).natDegree ≤ m.totalDegree ∧
      (alongLine x v m).coeff m.totalDegree = eval v m) ?_ ?_ s c
  · intro r
    simp [alongLine,Polynomial.algebraMap_eq]
  intro m i ih
  by_cases h : m = 0
  · simp [h]
  have hd : (alongLine x v (X i)).natDegree ≤ 1 := by
    simp only [alongLine,aeval_X]
    exact Polynomial.natDegree_add_le_of_degree_le (by simp)
      (Polynomial.natDegree_mul_le.trans (by simp))
  rw [totalDegree_mul_of_isDomain h (X_ne_zero _),totalDegree_X,map_mul,map_mul]
  exact ⟨Polynomial.natDegree_mul_le.trans (Nat.add_le_add ih.1 hd),by
    rw [Polynomial.coeff_mul_add_eq_of_natDegree_le ih.1 hd,ih.2]
    simp [alongLine]⟩

theorem along_top (p : MvPolynomial σ ℂ) (x v : σ → ℂ) :
    (alongLine x v p).natDegree ≤ p.totalDegree ∧
    (alongLine x v p).coeff p.totalDegree = eval v (topForm p) := by
  have e := congrArg (alongLine x v) p.as_sum
  rw [map_sum] at e
  rw [e]
  constructor
  · apply Polynomial.natDegree_sum_le_of_forall_le
    intro s hs
    exact (along_monomial s _ x v).1.trans ((totalDegree_monomial_le _ _).trans (le_totalDegree hs))
  rw [Polynomial.finsetSum_coeff,topForm,homogeneousComponent_apply,map_sum,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro s hs
  have e' : (monomial s (p.coeff s)).totalDegree = s.degree :=
    totalDegree_monomial s (mem_support_iff.mp hs)
  obtain ⟨h,k⟩ := along_monomial s (p.coeff s) x v
  rw [e'] at h k
  split
  · rwa [← ‹s.degree = p.totalDegree›]
  exact Polynomial.coeff_eq_zero_of_natDegree_lt (h.trans_lt
    (lt_of_le_of_ne (le_totalDegree hs) ‹_›))

theorem along_degree (p : MvPolynomial σ ℂ) (x : σ → ℂ) (hv : eval v (topForm p) ≠ 0) :
    (alongLine x v p).natDegree = p.totalDegree ∧
    (alongLine x v p).leadingCoeff = eval v (topForm p) := by
  obtain ⟨h,e⟩ := along_top p x v
  have he := Polynomial.natDegree_eq_of_le_of_coeff_ne_zero h (e ▸ hv)
  exact ⟨he,by rw [Polynomial.leadingCoeff,he,e]⟩

end MinkowskiBilliard.V3.Chord
