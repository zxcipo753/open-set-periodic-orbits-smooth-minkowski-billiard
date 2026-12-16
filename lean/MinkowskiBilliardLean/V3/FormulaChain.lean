module

public import MinkowskiBilliardLean.V3.LocalFormula

/-! Analytic dependence of the lower-order terms of the higher chain rule. -/

@[expose] public section
noncomputable section
open Filter Topology Function
open scoped ContDiff
namespace MinkowskiBilliard.V3.Planar.Formula

variable {A : Type} {z : A → Inputs} {a : A}
  {E H K : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup H] [NormedSpace ℝ H] [NormedAddCommGroup K] [NormedSpace ℝ K]
  {n : ℕ}

theorem applyL {L : A → E →L[ℝ] H} {f : A → E} (hl : Formula z a L) (hf : Formula z a f) :
    Formula z a (fun t => L t (f t)) :=
  (hl.pair hf).comp (T := fun p => p.1 p.2) (contDiffAt_fst.clm_apply contDiffAt_snd)

theorem multi {M : A → E [×n]→L[ℝ] H} {v : A → Fin n → E}
    (hm : Formula z a M) (hv : ∀ i, Formula z a (fun t => v t i)) :
    Formula z a (fun t => M t (v t)) := by
  induction n with
  | zero =>
    let L := continuousMultilinearCurryFin0 ℝ E H
    apply (hm.comp L.toContinuousLinearEquiv.contDiff.contDiffAt).congr
    intro t
    exact congrArg (M t) (Subsingleton.elim 0 (v t))
  | succ n ih =>
    let L := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n+1) => E) H
    have h := (hm.comp L.toContinuousLinearEquiv.contDiff.contDiffAt).applyL (hv 0)
    apply (ih (v := fun t => Fin.tail (v t)) h (fun i => hv i.succ)).congr
    intro t
    exact congrArg (M t) (Fin.cons_self_tail (v t))

theorem linear_zero (L : E →L[ℝ] H) (hn : 1 < n) (x : E) :
    iteratedFDeriv ℝ n L x = 0 := by
  cases n with
  | zero => omega
  | succ k =>
    apply ContinuousMultilinearMap.ext
    intro v
    rw [iteratedFDeriv_succ_apply_right,show (fun y => fderiv ℝ L y) = fun _ => L from
      funext fun _ => L.hasFDerivAt.fderiv,iteratedFDeriv_const_of_ne (by omega)]
    rfl

theorem chain_rest {u : A → E → H} {T : A → H → K} (hn : 0 < n)
    (hu : ∀ t, ContDiffAt ℝ ∞ (u t) 0)
    (ht : ∀ t, ContDiffAt ℝ ∞ (T t) (u t 0))
    (hj : ∀ m, 1 < m → m ≤ n → Formula z a (fun t => iteratedFDeriv ℝ m (T t) (u t 0)))
    (hp : ∀ m < n, ∀ v, Formula z a (fun t => iteratedFDeriv ℝ m (u t) 0 v))
    (v : Fin n → E) :
    Formula z a (fun t => iteratedFDeriv ℝ n (T t ∘ u t) 0 v -
      fderiv ℝ (T t) (u t 0) (iteratedFDeriv ℝ n (u t) 0 v)) := by
  let L := fun t => fderiv ℝ (T t) (u t 0)
  let G := fun t => T t - ⇑(L t)
  have hg (t) : ContDiffAt ℝ ∞ (G t) (u t 0) := (ht t).sub (L t).contDiff.contDiffAt
  have he (t) : iteratedFDeriv ℝ n (T t ∘ u t) 0 v -
      fderiv ℝ (T t) (u t 0) (iteratedFDeriv ℝ n (u t) 0 v) =
      iteratedFDeriv ℝ n (G t ∘ u t) 0 v := by
    rw [show G t ∘ u t = T t ∘ u t - L t ∘ u t from rfl,
      iteratedFDeriv_sub_apply (((ht t).comp _ (hu t)).of_le (by simp))
        (((L t).contDiff.contDiffAt.comp _ (hu t)).of_le (by simp)),
      (L t).iteratedFDeriv_comp_left (hu t) (by simp),sub_apply]
    rfl
  simp_rw [he,fun t => Jets.chain (hg t) (hu t) v]
  apply sum
  intro c
  by_cases h : c.length = 1
  · apply (const (0:K)).congr
    intro t
    have hz : iteratedFDeriv ℝ c.length (G t) (u t 0) = 0 := by
      rw [h]
      apply ContinuousMultilinearMap.ext
      intro w
      unfold G
      rw [iteratedFDeriv_one_apply,fderiv_sub ((ht t).differentiableAt (by simp))
        (L t).differentiableAt,(L t).hasFDerivAt.fderiv]
      exact DFunLike.congr_fun (sub_self (L t)) _
    rw [hz,zero_apply]
  have hl := lt_of_le_of_ne (c.length_pos hn) (Ne.symm h)
  have hG : Formula z a (fun t => iteratedFDeriv ℝ c.length (G t) (u t 0)) := by
    apply (hj _ hl c.length_le).congr
    intro t
    unfold G
    rw [iteratedFDeriv_sub_apply ((ht t).of_le (by simp)) (L t).contDiff.contDiffAt,
      linear_zero (L t) hl,sub_zero]
  apply multi hG
  intro i
  have := Jets.part_bound c i
  exact hp _ (by omega) _

theorem scalar_rest {u : A → E → ℝ} {T : A → ℝ → ℝ} (hn : 1 < n)
    (hu : ∀ t, ContDiffAt ℝ ∞ (u t) 0) (h0 : ∀ t, u t 0 = 0)
    (ht : ∀ t, ContDiffAt ℝ ∞ (T t) 0)
    (hj : ∀ m < n, Formula z a (fun t => iteratedDeriv m (T t) 0))
    (hp : ∀ m < n, ∀ v, Formula z a (fun t => iteratedFDeriv ℝ m (u t) 0 v))
    (v : Fin n → E) :
    Formula z a (fun t => iteratedFDeriv ℝ n (T t ∘ u t) 0 v -
      deriv (T t) 0 * iteratedFDeriv ℝ n (u t) 0 v -
      iteratedDeriv n (T t) 0 * ∏ i, fderiv ℝ (u t) 0 (v i)) := by
  let L := fun t => fderiv ℝ (T t) 0
  let G := fun t => T t - ⇑(L t)
  have hg (t) : ContDiffAt ℝ ∞ (G t) (u t 0) := by
    rw [h0]; exact (ht t).sub (L t).contDiff.contDiffAt
  have he (t) : iteratedFDeriv ℝ n (T t ∘ u t) 0 v -
      deriv (T t) 0 * iteratedFDeriv ℝ n (u t) 0 v =
      iteratedFDeriv ℝ n (G t ∘ u t) 0 v := by
    have ht' : ContDiffAt ℝ ∞ (T t) (u t 0) := by rw [h0]; exact ht t
    rw [show G t ∘ u t = T t ∘ u t - L t ∘ u t from rfl,
      iteratedFDeriv_sub_apply ((ht'.comp _ (hu t)).of_le (by simp))
        (((L t).contDiff.contDiffAt.comp _ (hu t)).of_le (by simp)),
      (L t).iteratedFDeriv_comp_left (hu t) (by simp),sub_apply]
    congr 1
    change L t 1 * _ = L t _
    rw [mul_comm,← smul_eq_mul,← map_smul,smul_eq_mul,mul_one]
    rfl
  have he' (t) (m) (hm : 1 < m) : iteratedFDeriv ℝ m (G t) 0 = iteratedFDeriv ℝ m (T t) 0 := by
    unfold G
    rw [iteratedFDeriv_sub_apply ((ht t).of_le (by simp)) (L t).contDiff.contDiffAt,
      linear_zero (L t) hm,sub_zero]
  let term := fun t (c : OrderedFinpartition n) => iteratedFDeriv ℝ c.length (G t) 0
    (fun i => iteratedFDeriv ℝ (c.partSize i) (u t) 0 (v ∘ c.emb i))
  let d := OrderedFinpartition.atomic n
  have ha (t) : term t d = iteratedDeriv n (T t) 0 * ∏ i, fderiv ℝ (u t) 0 (v i) := by
    change iteratedFDeriv ℝ n (G t) 0 (fun i => iteratedFDeriv ℝ 1 (u t) 0 (fun _ => v i)) = _
    simp only [he' t n hn,iteratedFDeriv_one_apply,iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod,
      smul_eq_mul,mul_comm]
  have hc (t) : iteratedFDeriv ℝ n (G t ∘ u t) 0 v = ∑ c, term t c := by
    rw [Jets.chain (hg t) (hu t),h0]
  simp_rw [he,hc,← ha]
  have hf : Formula z a (fun t => ∑ c : OrderedFinpartition n,
      if c = d then (0:ℝ) else term t c) := by
    apply sum
    intro c
    by_cases h : c = d
    · simp only [h,↓reduceIte]
      exact const _
    simp only [h,↓reduceIte]
    have hc' := lt_of_le_of_ne c.length_le (mt (Jets.maximal c) h)
    by_cases hl : c.length = 1
    · apply (const (0:ℝ)).congr
      intro t
      have hz : iteratedFDeriv ℝ c.length (G t) 0 = 0 := by
        unfold G
        rw [hl]
        apply ContinuousMultilinearMap.ext
        intro w
        rw [iteratedFDeriv_one_apply,fderiv_sub ((ht t).differentiableAt (by simp))
          (L t).differentiableAt,(L t).hasFDerivAt.fderiv]
        exact DFunLike.congr_fun (sub_self (L t)) _
      unfold term
      rw [hz,zero_apply]
    have hl' := lt_of_le_of_ne (c.length_pos (by omega)) (Ne.symm hl)
    unfold term
    simp_rw [fun t => he' t c.length hl',iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod,
      smul_eq_mul]
    apply Formula.mul _ (hj c.length hc')
    apply prod
    intro i
    have := Jets.part_bound c i
    exact hp _ (by omega) _
  apply hf.congr
  intro t
  rw [← Finset.add_sum_erase _ (fun c => term t c) (Finset.mem_univ d),add_sub_cancel_left]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ d),ite_eq_left rfl,zero_add]
  exact Finset.sum_congr rfl fun _ h => ite_eq_right (Finset.mem_erase.mp h).1

end MinkowskiBilliard.V3.Planar.Formula
