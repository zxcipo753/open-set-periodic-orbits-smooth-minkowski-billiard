module

public import MinkowskiBilliardLean.Action
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
public import Mathlib.GroupTheory.Perm.Cycle.Basic

/-! The position lemma. Complete the rectangular system by one column per parameter. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff
namespace MinkowskiBilliard

section Linear

variable {P Z Y L : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]

/-- B encodes the fixed dependencies among the rows. The columns of a
right inverse of B fill precisely the missing directions at the reference
configuration. Their coefficients in the solution vanish identically. -/
theorem solve_dependent {a : P} (A : P → Z →L[ℝ] Y) (b : P → Y) (B : Y →ₗ[ℝ] L)
    (dim : Module.finrank ℝ Z + Module.finrank ℝ L = Module.finrank ℝ Y)
    (onto : Surjective B) (inj : Injective (A a)) (base : b a = 0)
    (data : ∀ᶠ u in 𝓝 a, ContDiffAt ℝ ∞ A u ∧ ContDiffAt ℝ ∞ b u ∧
      ∀ z, B (A u z + b u) = 0) :
    ∃ f : P → Z, f a = 0 ∧ ∀ᶠ u in 𝓝 a, ContDiffAt ℝ ∞ f u ∧
      ∀ z, A u z + b u = 0 ↔ z = f u := by
  obtain ⟨s, hs⟩ := B.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr onto)
  let S : L →L[ℝ] Y := LinearMap.toContinuousLinearMap s
  have hS (l : L) : B (S l) = l := DFunLike.congr_fun hs l
  let T : P → Z × L →L[ℝ] Y := fun u =>
    (A u).comp (ContinuousLinearMap.fst ℝ Z L) + S.comp (ContinuousLinearMap.snd ℝ Z L)
  have Tapp (u : P) (x : Z × L) : T u x = A u x.1 + S x.2 := rfl
  have Tsm (u : P) (h : ContDiffAt ℝ ∞ A u) : ContDiffAt ℝ ∞ T u :=
    (h.clm_comp contDiffAt_const).add contDiffAt_const
  have iT : (T a).IsInvertible := by
    have he : ∀ z, B (A a z) = 0 := by simpa [base] using data.self_of_nhds.2.2
    have hk : (T a).toLinearMap.ker = ⊥ := by
      apply LinearMap.ker_eq_bot'.mpr
      rintro ⟨z,l⟩ h
      change A a z + S l = 0 at h
      have hl := congrArg B h
      rw [map_add, he, hS, map_zero, zero_add] at hl
      subst l
      rw [map_zero, add_zero] at h
      exact Prod.ext (inj (h.trans (map_zero (A a)).symm)) rfl
    have surj : Surjective (T a) :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := (T a).toLinearMap)
        (by rw [Module.finrank_prod, dim])).mp (LinearMap.ker_eq_bot.mp hk)
    exact ⟨ContinuousLinearEquiv.ofBijective (T a) hk (LinearMap.range_eq_top.mpr surj), rfl⟩
  let R := fun u => (T u).inverse (-b u)
  refine ⟨fun u => (R u).1, by simp [R, base], ?_⟩
  filter_upwards [data, (Tsm _ data.self_of_nhds.1).continuousAt.eventually
    iT.eventually_nhds] with u hu hit
  refine ⟨((hit.contDiffAt_map_inverse.comp u (Tsm u hu.1)).clm_apply hu.2.1.neg).fst, ?_⟩
  have hE : -b u = T u (R u) := hit.inverse_apply_eq.mp rfl
  rw [Tapp] at hE
  have hres : A u (R u).1 + b u + S (R u).2 = 0 := by
    rw [add_right_comm, ← hE, neg_add_cancel]
  have hz := congrArg B hres
  rw [map_add, hu.2.2, hS, map_zero, zero_add] at hz
  rw [hz, map_zero, add_zero] at hres
  intro z
  constructor
  · intro he
    have eq : R u = (z,0) := by
      apply hit.inverse_apply_eq.mpr
      rw [Tapp]
      simpa using (eq_neg_of_add_eq_zero_left he).symm
    exact (congrArg Prod.fst eq).symm
  · intro he
    exact he.symm ▸ hres

end Linear

section Labels
variable {I K J : Type} [Fintype I] [Fintype K] [DecidableEq J]

/-- For each parameter, sum all rows labelled by that parameter. -/
def rowSums (label : I → J) : (I → ℝ) →ₗ[ℝ] (J → ℝ) where
  toFun y j := ∑ i, if label i = j then y i else 0
  map_add' x y := by
    ext j
    simp only [Pi.add_apply, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by split <;> simp
  map_smul' r x := by
    ext j
    simp [Finset.mul_sum, mul_ite]

theorem rowSums_surjective {label : I → J} (h : Surjective label) :
    Surjective (rowSums label) := by
  classical
  obtain ⟨r, hr⟩ := h.hasRightInverse
  intro b
  refine ⟨fun i => if r (label i) = i then b (label i) else 0, ?_⟩
  ext j
  change (∑ i, if label i = j then (if r (label i) = i then b (label i) else 0) else 0) = b j
  rw [Finset.sum_eq_single (r j)]
  · simp [hr j]
  · intro i _ hi
    by_cases he : label i = j
    · simp [he, Ne.symm hi]
    · simp [he]
  · simp

/-- Disjoint row dependencies follow from differentiating constant action
in each parameter direction with the free coordinates fixed. -/
theorem rowSums_stationary {E P : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    (σ : Equiv.Perm I) {p : I → P → E →L[ℝ] ℝ} {X : I → P → E}
    {u : P} {C : ℝ} (label : I × K → J) (dir : J → P)
    (col : I → K → E →L[ℝ] ℝ)
    (hp : ∀ i, DifferentiableAt ℝ (p i) u) (hx : ∀ i, DifferentiableAt ℝ (X i) u)
    (hc : ∀ᶠ y in 𝓝 u, action σ (fun i => p i y) (fun i => X i y) = C)
    (ht : ∀ j i, p (σ.symm i) u (fderiv ℝ (X i) u (dir j)) =
        p i u (fderiv ℝ (X i) u (dir j)))
    (dc : ∀ i j, fderiv ℝ (p i) u (dir j) =
        ∑ k, if label (i,k) = j then col i k else 0) :
    rowSums label (fun r => col r.1 r.2 (X (σ r.1) u - X r.1 u)) = 0 := by
  ext j
  change (∑ r : I × K, if label r = j then col r.1 r.2 (X (σ r.1) u - X r.1 u) else 0) = 0
  rw [Fintype.sum_prod_type]
  refine Eq.trans ?_ (action_stationary σ hp hx hc (dir j) (ht j))
  apply Finset.sum_congr rfl
  intro i _
  rw [dc, sum_apply]
  exact Finset.sum_congr rfl fun k _ => by split <;> rfl

end Labels

section Transport
variable {I K E Z : Type} [Fintype I] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- Central injectivity. At a switch the slot in the switch plane
annihilates the free displacement. Transport then kills every slot.
The only remaining possible displacement would be parallel to a ray
and tangent to the wall simultaneously. -/
theorem transport_kernel (σ : Equiv.Perm I) (cyc : σ.IsCycleOn (↑(Finset.univ : Finset I)))
    (M : I → K → E →L[ℝ] ℝ) (ζ : I → Z →L[ℝ] E)
    (v : I → E) (n : I → E →L[ℝ] ℝ)
    (coords : ∀ z, (∀ i, ζ i z = 0) → z = 0)
    (matchCols : ∀ z i k, M (σ.symm i) k (ζ i z) = M i k (ζ i z))
    (switch : ∀ k, ∃ i, ∀ z, M i k (ζ i z) = 0)
    (ker : ∀ i y, (∀ k, M i k y = 0) → ∃ t : ℝ, y = t • v i)
    (tangent : ∀ i z, n i (ζ i z) = 0) (cross : ∀ i, n i (v i) ≠ 0)
    {z : Z} (zero : ∀ i k, M i k (ζ (σ i) z - ζ i z) = 0) : z = 0 := by
  let f (i : I) (k : K) := M i k (ζ i z)
  have step (i : I) (k : K) : f (σ i) k = f i k := by
    unfold f
    rw [← matchCols, Equiv.symm_apply_apply]
    exact sub_eq_zero.mp (by rw [← map_sub, zero])
  have vanish (i : I) (k : K) : f i k = 0 := by
    obtain ⟨j, hj⟩ := switch k
    obtain ⟨m, -, rfl⟩ := cyc.exists_pow_eq (Finset.mem_univ j) (Finset.mem_univ i)
    induction m with
    | zero => exact hj z
    | succ m ih => rw [pow_succ', Equiv.Perm.mul_apply, step, ih]
  apply coords z
  intro i
  obtain ⟨t, ht⟩ := ker i (ζ i z) (vanish i)
  have he := tangent i z
  rw [ht, map_smul, smul_eq_mul] at he
  rw [ht, (mul_eq_zero.mp he).resolve_right (cross i), zero_smul]

end Transport
end MinkowskiBilliard
