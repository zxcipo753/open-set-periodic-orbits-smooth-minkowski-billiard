module

public import MinkowskiBilliardLean.V3.FiniteBranches

/-! Lifting a specialization across one algebraic coordinate. A resultant detects whether the specialized ideal contains one. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff
namespace MinkowskiBilliard.V3.Chord
open MvPolynomial

open Submodule.IsPrincipal
variable {α σ : Type} {U : Set α} {Z : α → σ → ℂ} {x : σ → ℂ} {w : α → ℂ}

def Specializes (U : Set α) (Z : α → σ → ℂ) (x : σ → ℂ) :=
  ∀ p : MvPolynomial σ ℂ, (∀ s ∈ U, eval (Z s) p = 0) → eval x p = 0

abbrev Over (σ : Type) := Polynomial (MvPolynomial σ ℂ)

def fiberIdeal (U : Set α) (Z : α → σ → ℂ) (x : σ → ℂ) (w : α → ℂ) :
    Ideal (Polynomial ℂ) where
  carrier := {g | ∃ f : Over σ, f.map (eval x) = g ∧
    ∀ s ∈ U, (f.map (eval (Z s))).eval (w s) = 0}
  add_mem' := by
    rintro _ _ ⟨p,rfl,hp⟩ ⟨q,rfl,hq⟩
    exact ⟨p+q,by simp,fun s hs => by simp [hp s hs,hq s hs]⟩
  zero_mem' := ⟨0,by simp⟩
  smul_mem' := by
    rintro r _ ⟨p,rfl,hp⟩
    obtain ⟨q,rfl⟩ := Polynomial.map_surjective (eval x) (fun c => ⟨C c,eval_C _⟩) r
    exact ⟨q*p,by simp,fun s hs => by simp [hp s hs]⟩

theorem Specializes.proper (h : Specializes U Z x) {f : Over σ}
    (hf : ∀ s ∈ U, (f.map (eval (Z s))).eval (w s) = 0)
    (hn : eval x f.leadingCoeff ≠ 0) :
    (1 : Polynomial ℂ) ∉ fiberIdeal U Z x w := by
  rintro ⟨g,hg,he⟩
  have hr : eval x (f.resultant g f.natDegree (g.natDegree+1)) = 0 := by
    apply h
    intro s hs
    obtain ⟨a,b,-,-,e⟩ := Polynomial.exists_mul_add_mul_eq_C_resultant f g le_rfl
      (Nat.le_succ _) (Or.inr (Nat.succ_ne_zero _))
    have hh := congrArg (fun t : Over σ => (t.map (eval (Z s))).eval (w s)) e
    simp only [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C,Polynomial.eval_add,
      Polynomial.eval_mul,Polynomial.eval_C,hf s hs,he s hs,zero_mul,add_zero] at hh
    exact hh.symm
  rw [← Polynomial.resultant_map_map,hg,Polynomial.resultant_one_right,Polynomial.coeff_map] at hr
  exact pow_ne_zero _ hn hr

theorem Specializes.lift (h : Specializes U Z x) {f : Over σ}
    (hf : ∀ s ∈ U, (f.map (eval (Z s))).eval (w s) = 0)
    (hn : eval x f.leadingCoeff ≠ 0) :
    ∃ b : ℂ, ∀ g : Over σ, (∀ s ∈ U, (g.map (eval (Z s))).eval (w s) = 0) →
      (g.map (eval x)).eval b = 0 := by
  let I := fiberIdeal U Z x w
  have hd : (generator I).degree ≠ 0 := by
    intro e
    have hu := Polynomial.isUnit_iff_degree_eq_zero.mpr e
    exact h.proper hf hn ((mem_iff_generator_dvd I).mpr hu.dvd)
  obtain ⟨b,hb⟩ := IsAlgClosed.exists_root _ hd
  refine ⟨b,fun g hg => ?_⟩
  obtain ⟨r,hr⟩ := (mem_iff_generator_dvd I).mp
    (show g.map (eval x) ∈ I from ⟨g,rfl,hg⟩)
  rw [hr,Polynomial.eval_mul,show (generator I).eval b = 0 from hb,zero_mul]

end MinkowskiBilliard.V3.Chord
