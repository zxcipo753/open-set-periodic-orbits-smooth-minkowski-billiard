module

public import MinkowskiBilliardLean.V3.PrimePatch
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis

/-! Rational images of a hypersurface in the same ambient dimension
satisfy a polynomial equation. Work with functions on the real set itself
so no specialization of an abstract fraction field is needed. -/

@[expose] public section
noncomputable section
open Set
namespace MinkowskiBilliard.V3.Chord
open MvPolynomial

variable {α σ : Type} {z w : α → σ → ℂ}

def functions (z : α → σ → ℂ) : Subalgebra ℂ (α → ℂ) where
  carrier := {f | QuotientOn univ z f}
  add_mem' := fun h k => QuotientOn.add h k
  mul_mem' := fun h k => QuotientOn.mul h k
  zero_mem' := ⟨0,1,fun _ _ => by simp⟩
  one_mem' := ⟨1,1,fun _ _ => by simp⟩
  algebraMap_mem' c := ⟨C c,1,fun _ _ => by simp⟩

theorem functions_domain (hz : PrimeImage univ z) : NoZeroDivisors (functions z) := by
  constructor
  intro f g he
  by_contra! hn
  have witness (a : functions z) (ha : a ≠ 0) : ∃ s, a.val s ≠ 0 := by
    by_contra! h
    exact ha (Subtype.ext (funext h))
  obtain ⟨s,hs⟩ := witness f hn.1
  obtain ⟨t,ht⟩ := witness g hn.2
  obtain ⟨p,q,h⟩ := show QuotientOn univ z f.val from f.property
  obtain ⟨r,u,k⟩ := show QuotientOn univ z g.val from g.property
  rw [(h s trivial).2] at hs
  rw [(k t trivial).2] at ht
  obtain ⟨x,hx,ha,hb⟩ := hz p r ⟨s,trivial,fun e => hs (by rw [e,zero_div])⟩
    ⟨t,trivial,fun e => ht (by rw [e,zero_div])⟩
  have hzero : f.val x * g.val x = 0 := congrArg (fun a : functions z => a.val x) he
  rw [(h x hx).2,(k x hx).2] at hzero
  exact mul_ne_zero (div_ne_zero ha (h _ hx).1) (div_ne_zero hb (k _ hx).1) hzero

theorem evaluate_at (u : σ → functions z) (p : MvPolynomial σ ℂ) (s : α) :
    (aeval u p).val s = eval (fun i => (u i).val s) p := by
  induction p using MvPolynomial.induction_on with
  | C r => rw [aeval_C,eval_C]; rfl
  | add _ _ h k => rw [map_add,map_add,← h,← k]; rfl
  | mul_X _ i h => rw [map_mul,map_mul,eval_X,aeval_X,← h]; rfl

def generators (z : α → σ → ℂ) (i : σ) : functions z :=
  ⟨fun s => z s i,X i,1,fun _ _ => by simp⟩

theorem functions_algebraic [Nonempty α] (hz : PrimeImage univ z) :
    Algebra.IsAlgebraic (Algebra.adjoin ℂ (range (generators z))) (functions z) := by
  let := functions_domain hz
  let R := Algebra.adjoin ℂ (range (generators z))
  let lift (p : MvPolynomial σ ℂ) : R :=
    ⟨aeval (generators z) p,by
      unfold R
      rw [← aeval_range]
      exact ⟨p,rfl⟩⟩
  have ev (p : MvPolynomial σ ℂ) (s : α) : (lift p).val.val s = eval (z s) p :=
    evaluate_at _ p s
  constructor
  intro f
  obtain ⟨p,q,h⟩ := show QuotientOn univ z f.val from f.property
  have hn : lift q ≠ 0 := by
    obtain ⟨s⟩ := ‹Nonempty α›
    intro e
    exact (h s trivial).1 ((ev q s).symm.trans (congrArg (fun a : R => a.val.val s) e))
  have he : lift q • f = algebraMap R (functions z) (lift p) := by
    apply Subtype.ext
    funext s
    change (lift q).val.val s * f.val s = (lift p).val.val s
    rw [ev,ev,(h s trivial).2,mul_div_cancel₀ _ (h s trivial).1]
  exact IsAlgebraic.iff_exists_smul_integral.mpr ⟨lift q,hn,he.symm ▸ isIntegral_algebraMap⟩

theorem dependent_image [Nonempty α] [Finite σ] (hz : PrimeImage univ z)
    {p : MvPolynomial σ ℂ} (hp : p ≠ 0) (he : ∀ s, eval (z s) p = 0)
    (hw : ∀ i, QuotientOn univ z (fun s => w s i)) :
    ∃ q : MvPolynomial σ ℂ, q ≠ 0 ∧ ∀ s, eval (w s) q = 0 := by
  let := functions_domain hz
  let := functions_algebraic hz
  let u : σ → functions z := fun i => ⟨fun s => w s i,hw i⟩
  by_contra! hn
  have hi : AlgebraicIndependent ℂ u := by
    apply algebraicIndependent_iff.mpr
    intro q hq
    by_contra h
    obtain ⟨s,hs⟩ := hn q h
    apply hs
    exact (evaluate_at u q s).symm.trans (congrArg (fun a : functions z => a.val s) hq)
  have hb := Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite ℂ
    (generators z) hi.cardinalMk_le_trdeg
  apply hp
  apply algebraicIndependent_iff.mp hb.1
  apply Subtype.ext
  funext s
  exact (evaluate_at _ p s).trans (he s)

end MinkowskiBilliard.V3.Chord
