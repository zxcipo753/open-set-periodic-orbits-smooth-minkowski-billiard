module

public import MinkowskiBilliardLean.V3.TransverseResidual

/-! Nonzero residual intersections in the distinct and the higher degree common cases. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff
namespace MinkowskiBilliard.V3.Chord
open MvPolynomial

theorem pure_power (q : Polynomial ℂ) (h : ∀ t : ℂ, q.eval t = 0 → t = 0) (t : ℂ) :
    q.eval t = q.leadingCoeff * t ^ q.natDegree := by
  have he := IsAlgClosed.splits q
  rw [he.eval_eq_prod_roots,he.natDegree_eq_card_roots]
  congr 1
  suffices ∀ m : Multiset ℂ, (∀ b ∈ m, b = 0) → (m.map (t - ·)).prod = t ^ m.card from
    this _ (fun b hb => h b (Polynomial.isRoot_of_mem_roots hb))
  intro m hm
  induction m using Multiset.induction_on with
  | empty => simp
  | @cons b m ih =>
    rw [Multiset.card_cons,pow_succ',Multiset.map_cons,Multiset.prod_cons,hm b (by simp),
      sub_zero,ih (fun c hc => hm c (by simp [hc]))]

variable {d : ℕ} {p : MvPolynomial (Fin d) ℂ} {y v : Fin d → ℂ}

theorem line_second (p : MvPolynomial (Fin d) ℂ) (y v : Fin d → ℂ) :
    deriv (deriv (fun t : ℂ => eval (y+t • v) p)) 0 =
      fderiv ℂ (fderiv ℂ (valueAt p)) y v v := by
  have hl (t : ℂ) : HasDerivAt (fun s : ℂ => y+s • v) v t := by
    simpa using! (((hasDerivAt_id' t).smul_const v).const_add y)
  have e : deriv (fun t : ℂ => eval (y+t • v) p) =
      fun t => fderiv ℂ (valueAt p) (y+t • v) v := by
    funext t
    exact ((eval_analytic p _).differentiableAt.hasFDerivAt.comp_hasDerivAt t (hl t)).deriv
  have hd := (((eval_analytic p _).fderiv.differentiableAt.hasFDerivAt.comp_hasDerivAt 0
    (hl 0)).clm_apply (hasDerivAt_const (0:ℂ) v)).deriv
  rw [e]
  simpa [valueAt] using hd

theorem residual_root (hd : 0 < p.totalDegree) (hv : eval v (topForm p) ≠ 0)
    (he : eval y p ≠ 0 ∨
      (2 < p.totalDegree ∧ fderiv ℂ (fderiv ℂ (valueAt p)) y v v ≠ 0)) :
    ∃ t : ℂ, t ≠ 0 ∧ eval (y+t • v) p = 0 := by
  by_contra! hn
  let k := eval v (topForm p)
  have h : (fun t : ℂ => eval (y+t • v) p) = fun t => k * t ^ p.totalDegree := by
    funext t
    rw [← along_eval,pure_power _ (fun s hs => by
      rw [along_eval] at hs
      exact not_ne_iff.mp fun h => hn s h hs), (along_degree p y hv).1,(along_degree p y hv).2]
  rcases he with he|⟨ht,he⟩
  · exact he (by simpa [zero_pow hd.ne'] using congrFun h 0)
  apply he
  rw [← line_second,h,deriv_const_mul_field',deriv_const_mul_field]
  have e : deriv (fun t : ℂ => t ^ p.totalDegree) =
      fun t => (p.totalDegree : ℂ) * t ^ (p.totalDegree-1) := funext fun t => deriv_pow_field _
  rw [e,deriv_const_mul_field,deriv_pow_field,zero_pow (by omega),mul_zero,mul_zero,mul_zero]

end MinkowskiBilliard.V3.Chord
