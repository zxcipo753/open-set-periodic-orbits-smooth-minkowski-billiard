module

public import MinkowskiBilliardLean.V3.AlgebraicEscape
public import Mathlib.Algebra.MvPolynomial.NoZeroDivisors

/-! Real symmetric forms representing the real and imaginary parts of
complex polynomials of degree at most two. -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped RealInnerProductSpace
namespace MinkowskiBilliard.V3.Chord
open MvPolynomial
variable {d : ℕ}

def Represents (f : V d → ℝ) :=
  ∃ Q : Quadric d, ∀ x, f x = Q.value x - Q.level

theorem Represents.const (c : ℝ) : Represents (fun _ : V d => c) := by
  refine ⟨⟨0,0,-c,by simp⟩,fun x => ?_⟩
  simp [Quadric.value]

theorem Represents.add {f g : V d → ℝ} (hf : Represents f) (hg : Represents g) :
    Represents (fun x => f x + g x) := by
  obtain ⟨Q,hQ⟩ := hf
  obtain ⟨P,hP⟩ := hg
  refine ⟨⟨Q.A+P.A,Q.w+P.w,Q.level+P.level,fun x y => ?_⟩,fun x => ?_⟩
  · simp only [add_apply,inner_add_left,Q.symm x y,P.symm x y]
  dsimp only
  rw [hQ,hP]
  simp only [Quadric.value,add_apply,inner_add_left]
  ring

def axis (i : Fin d) : V d := (InnerProductSpace.toDual ℝ (V d)).symm
  (EuclideanSpace.proj i)

theorem axis_eq (i : Fin d) (x : V d) : ⟪axis i,x⟫ = x i :=
  InnerProductSpace.toDual_symm_apply

theorem Represents.cross (i : Fin d) (a : V d) (b : ℝ) :
    Represents (fun x : V d => (⟪a,x⟫ + b) * x i) := by
  let L := (innerSL ℝ a).smulRight (axis i) + (innerSL ℝ (axis i)).smulRight a
  let A := (1/2:ℝ) • L
  have h (x y : V d) : ⟪A x,y⟫ = (⟪a,x⟫ * y i + x i * ⟪a,y⟫)/2 := by
    simp only [A,L,smul_apply,add_apply,ContinuousLinearMap.smulRight_apply,
      real_inner_smul_left,inner_add_left,innerSL_apply_apply,axis_eq]
    ring
  refine ⟨⟨A,(b/2) • axis i,0,fun x y => by rw [h,h]; ring⟩,fun x => ?_⟩
  simp only [Quadric.value,h,real_inner_smul_left,axis_eq]
  ring

def component (l : ℂ →L[ℝ] ℝ) (p : MvPolynomial (Fin d) ℂ) (x : V d) :=
  l (eval (complexPoint x) p)

theorem component_mul (l : ℂ →L[ℝ] ℝ) (p : MvPolynomial (Fin d) ℂ) (i : Fin d) (x : V d) :
    component l (p * X i) x = component l p x * x i := by
  rw [component,map_mul,eval_X,mul_comm]
  change l (x i • eval (complexPoint x) p) = _
  rw [map_smul,smul_eq_mul,component,mul_comm]

theorem monomial_component (l : ℂ →L[ℝ] ℝ) (s : Fin d →₀ ℕ) (c : ℂ) :
    let p := monomial s c
    (p.totalDegree ≤ 1 → ∃ a : V d, ∃ b : ℝ, ∀ x, component l p x = ⟪a,x⟫ + b) ∧
    (p.totalDegree ≤ 2 → Represents (component l p)) := by
  refine MvPolynomial.induction_on_monomial (motive := fun p : MvPolynomial (Fin d) ℂ =>
    (p.totalDegree ≤ 1 → ∃ a : V d, ∃ b : ℝ, ∀ x, component l p x = ⟪a,x⟫ + b) ∧
    (p.totalDegree ≤ 2 → Represents (component l p))) ?_ ?_ s c
  · intro r
    constructor
    · exact fun _ => ⟨0,l r,fun _ => by simp [component]⟩
    · intro _
      unfold component
      simpa using (Represents.const (d := d) (l r))
  intro p i ih
  by_cases hp : p = 0
  · subst p
    constructor
    · exact fun _ => ⟨0,0,fun _ => by simp [component]⟩
    intro _
    unfold component
    simpa using (Represents.const (d := d) 0)
  have he : (p * X i).totalDegree = p.totalDegree + 1 := by
    rw [totalDegree_mul_of_isDomain hp (X_ne_zero i),totalDegree_X]
  constructor
  · intro h
    have h₀ : p.totalDegree = 0 := by omega
    refine ⟨l p.constantCoeff • axis i,0,fun x => ?_⟩
    rw [component_mul,component,(totalDegree_eq_zero_iff_eq_C.mp h₀),eval_C,
      real_inner_smul_left,axis_eq,add_zero]
    simp
  intro h
  obtain ⟨a,b,hh⟩ := ih.1 (by omega)
  have eq : component l (p * X i) = fun x => (⟪a,x⟫+b)*x i := by
    funext x
    rw [component_mul,hh]
  rw [eq]
  exact Represents.cross i a b


theorem quadratic_component (l : ℂ →L[ℝ] ℝ) {p : MvPolynomial (Fin d) ℂ}
    (hp : p.totalDegree ≤ 2) : Represents (component l p) := by
  classical
  suffices ∀ T : Finset (Fin d →₀ ℕ), T ⊆ p.support →
      Represents (component l (∑ s ∈ T, monomial s (p.coeff s))) by
    simpa only [← p.as_sum] using this p.support (Finset.Subset.refl _)
  intro T
  induction T using Finset.induction_on with
  | empty =>
    intro _
    unfold component
    simpa using (Represents.const (d := d) 0)
  | @insert i T hi ih =>
    intro ht
    have hs := ht (Finset.mem_insert_self i T)
    have hm := (monomial_component l i (p.coeff i)).2
      (by rw [totalDegree_monomial i (mem_support_iff.mp hs)]; exact (le_totalDegree hs).trans hp)
    have h := ih (Finset.Subset.trans (Finset.subset_insert _ _) ht)
    rw [Finset.sum_insert hi]
    unfold component at *
    simpa only [map_add] using hm.add h

theorem quadratic_model {p : MvPolynomial (Fin d) ℂ} (hp : p.totalDegree ≤ 2)
    (hn : p ≠ 0) : ∃ Q : Quadric d, (∃ x, Q.value x ≠ Q.level) ∧
      ∀ x, eval (complexPoint x) p = 0 → Q.value x = Q.level := by
  obtain ⟨x,hx⟩ : ∃ x, eval (complexPoint x) p ≠ 0 := by
    by_contra! h
    apply hn
    apply MvPolynomial.funext_set (fun _ => Set.range Complex.ofReal)
      (fun _ => Set.infinite_range_of_injective Complex.ofReal_injective)
    intro y hy
    choose z hz using fun i => hy i (Set.mem_univ i)
    have e : y = complexPoint (WithLp.toLp 2 z) := funext fun i => (hz i).symm
    rw [e,map_zero,h]
  obtain ⟨l,hl⟩ : ∃ l : ℂ →L[ℝ] ℝ, component l p x ≠ 0 := by
    by_contra! h
    apply hx
    exact Complex.ext (h Complex.reCLM) (h Complex.imCLM)
  obtain ⟨Q,hQ⟩ := quadratic_component l hp
  refine ⟨Q,⟨x,fun h => hl (by rw [hQ,h,sub_self])⟩,fun y hy => ?_⟩
  rw [← sub_eq_zero,← hQ,component,hy,map_zero]

end MinkowskiBilliard.V3.Chord
