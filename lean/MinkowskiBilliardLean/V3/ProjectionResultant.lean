module

public import MinkowskiBilliardLean.V3.AlgebraicSpec
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import Mathlib.RingTheory.Polynomial.GaussLemma
public import Mathlib.RingTheory.Polynomial.UniqueFactorization
public import Mathlib.Algebra.MvPolynomial.Funext

/-! Elimination in one coordinate. A polynomial vanishing along a
projectively dense set of roots of an irreducible equation is a multiple
of that equation. -/

@[expose] public section
noncomputable section
namespace MinkowskiBilliard.V3.Chord
open MvPolynomial

theorem elim_dvd {R : Type} [CommRing R] [IsDomain R] [IsGCDMonoid R]
    {f g : Polynomial R} (hf : Irreducible f) (hd : f.natDegree ≠ 0)
    (hz : f.resultant g = 0) : f ∣ g := by
  let K := FractionRing R
  let e := algebraMap R K
  have hi := IsFractionRing.injective R K
  have hp := hf.isPrimitive hd
  have hr : Irreducible (f.map e) :=
    (hp.irreducible_iff_irreducible_map_fraction_map (K := K)).mp hf
  apply hp.dvd_of_fraction_map_dvd_fraction_map (K := K)
  apply hr.dvd_iff_not_isCoprime.mpr
  intro h
  have hn := Polynomial.resultant_ne_zero (f.map e) (g.map e) h
  rw [Polynomial.natDegree_map_eq_of_injective hi,Polynomial.natDegree_map_eq_of_injective hi,
    Polynomial.resultant_map_map,hz,map_zero] at hn
  exact hn rfl

variable {σ : Type} [DecidableEq σ] {K : Type} [Field K]

abbrev Rest (i : σ) := {j // j ≠ i}

def isolate (i : σ) : MvPolynomial σ K ≃ₐ[K] Polynomial (MvPolynomial (Rest i) K) :=
  (renameEquiv K (Equiv.optionSubtypeNe i).symm).trans (optionEquivLeft K (Rest i))

def dropCoord (i : σ) (x : σ → K) : Rest i → K := fun j => x j

theorem eval_isolate (i : σ) (x : σ → K) (p : MvPolynomial σ K) :
    Polynomial.eval (x i) ((isolate i p).map (eval (dropCoord i x))) = eval x p := by
  unfold isolate
  rw [AlgEquiv.trans_apply,← optionEquivLeft_elim_eval,renameEquiv_apply,eval_rename]
  congr 2
  ext j
  by_cases e : j = i
  · subst j
    simp
  simp [Equiv.optionSubtypeNe_symm_of_ne e,dropCoord]

theorem projection_dvd {i : σ} {p q : MvPolynomial σ K} (hp : Irreducible p)
    (hn : ∃ x y : σ → K, dropCoord i x = dropCoord i y ∧ eval x p ≠ eval y p)
    (hd : ∀ r : MvPolynomial (Rest i) K, r ≠ 0 →
      ∃ x : σ → K, eval x p = 0 ∧ eval x q = 0 ∧ eval (dropCoord i x) r ≠ 0) :
    p ∣ q := by
  let f := isolate i p
  let g := isolate i q
  have hf : Irreducible f := (MulEquiv.irreducible_iff (isolate i)).mpr hp
  have hdeg : f.natDegree ≠ 0 := by
    intro he
    obtain ⟨x,y,heq,hne⟩ := hn
    apply hne
    rw [← eval_isolate i x,← eval_isolate i y,heq]
    rw [show isolate i p = _ from Polynomial.eq_C_of_natDegree_eq_zero he]
    simp
  have hz : f.resultant g = 0 := by
    by_contra hne
    obtain ⟨x,h₁,h₂,h₃⟩ := hd _ hne
    rw [← eval_isolate i x] at h₁ h₂
    obtain ⟨u,v,-,-,he⟩ := Polynomial.exists_mul_add_mul_eq_C_resultant f g
      le_rfl le_rfl (Or.inl hdeg)
    have hh := congrArg (fun z : Polynomial (MvPolynomial (Rest i) K) =>
      Polynomial.eval (x i) (z.map (eval (dropCoord i x)))) he
    simp only [f,g,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C,Polynomial.eval_add,
      Polynomial.eval_mul,Polynomial.eval_C,h₁,h₂,zero_mul,add_zero] at hh
    exact h₃ hh.symm
  have hdvd := elim_dvd hf hdeg hz
  simpa only [f,g,AlgEquiv.symm_apply_apply] using map_dvd (isolate i).symm hdvd

end MinkowskiBilliard.V3.Chord
