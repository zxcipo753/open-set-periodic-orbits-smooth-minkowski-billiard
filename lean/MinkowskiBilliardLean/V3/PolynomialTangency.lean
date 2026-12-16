module

public import MinkowskiBilliardLean.V3.PatchDensity
public import MinkowskiBilliardLean.V3.TransverseArc

/-! A transverse source and a tangent target exclude complete rational
splitting. Denominators may vanish at the chosen point of the source. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
namespace MinkowskiBilliard.V3.Chord
open MvPolynomial

variable {σ : Type} [Fintype σ] {ι : Type} [Fintype ι]

theorem eval_analytic (p : MvPolynomial σ ℂ) (x : σ → ℂ) :
    AnalyticAt ℂ (fun y => eval y p) x := by
  induction p using MvPolynomial.induction_on with
  | C r => simp [analyticAt_const]
  | add _ _ h k => simpa only [map_add] using h.fun_add k
  | mul_X _ i h =>
    simp only [map_mul,eval_X]
    exact h.fun_mul ((ContinuousLinearMap.proj i : (σ → ℂ) →L[ℂ] ℂ).analyticAt x)

theorem avoiding_polynomial {p q : MvPolynomial σ ℂ} {x v : σ → ℂ}
    (hp : Irreducible p) (hx : eval x p = 0)
    (hv : fderiv ℂ (fun y => eval y p) x v ≠ 0) (hq : ¬ p ∣ q) :
    ∃ᶠ y in 𝓝 x, eval y p = 0 ∧ eval y q ≠ 0 := by
  classical
  obtain ⟨i,hi⟩ : ∃ i, eval x (pderiv i p) ≠ 0 := by
    by_contra! hn
    apply hv
    have e : v = ∑ i, v i • Pi.single i (1:ℂ) := by
      ext j
      simp [Finset.sum_apply,Pi.single_apply]
    rw [e,map_sum]
    simp [map_smul,eval_partial,hn]
  intro h
  apply hq
  have e : MvPolynomial.map (RingHom.id ℂ) p = p := by
    clear h hx hv hp hq hi
    induction p using MvPolynomial.induction_on with
    | C r => simp
    | add _ _ h k => rw [map_add,h,k]
    | mul_X _ i h => rw [map_mul,h,map_X]
  have hp' : Irreducible (MvPolynomial.map (RingHom.id ℂ) p) := by rwa [e]
  suffices MvPolynomial.map (RingHom.id ℂ) p ∣ q by rwa [e] at this
  apply patch_dvd (RingHom.id ℂ) hp' hx hi
  filter_upwards [h] with y hy he
  exact not_ne_iff.mp (fun hne => hy ⟨he,hne⟩)

theorem no_polynomial_split {p g q : MvPolynomial σ ℂ} {x v : σ → ℂ}
    {a : ℂ} {c : ℂ → ℂ} {P : ι → MvPolynomial σ ℂ}
    (hp : Irreducible p) (hx : eval x p = 0)
    (hv : fderiv ℂ (fun y => eval y p) x v ≠ 0)
    (hy : eval (x+a • v) g = 0)
    (hl : fderiv ℂ (fun y => eval y g) (x+a • v) ≠ 0)
    (htan : fderiv ℂ (fun y => eval y g) (x+a • v) v = 0)
    (hq : ¬ p ∣ q) (hc : c a ≠ 0)
    (hs : ∀ y, eval y p = 0 → eval y q ≠ 0 → ∀ r : ℂ,
      eval (y+r • v) g = c r * ∏ i, (r - eval y (P i) / eval y q)) : False :=
  no_rational_split (eval_analytic p x) hx hv
    (eval_analytic g _).differentiableAt.hasFDerivAt hy hl htan
    (fun i => eval_analytic (P i) x) (eval_analytic q x)
    (avoiding_polynomial hp hx hv hq) hc (Eventually.of_forall hs)

end MinkowskiBilliard.V3.Chord
