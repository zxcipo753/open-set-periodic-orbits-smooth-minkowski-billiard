module

public import MinkowskiBilliardLean.Duality

/-! Cyclic summation by parts and the parameter dependencies of the position equations. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff
namespace MinkowskiBilliard

variable {E P : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup P] [NormedSpace ℝ P] {ι : Type} [Fintype ι]

def action (σ : Equiv.Perm ι) (p : ι → E →L[ℝ] ℝ) (X : ι → E) : ℝ :=
  ∑ i, p i (X (σ i) - X i)

theorem action_jumps (σ : Equiv.Perm ι) (p : ι → E →L[ℝ] ℝ) (X : ι → E) :
    action σ p X = ∑ i, (p (σ.symm i) - p i) (X i) := by
  simp only [action, map_sub, sub_apply, Finset.sum_sub_distrib]
  congr 1
  simpa using Equiv.sum_comp σ (fun i => p (σ.symm i) (X i))

theorem action_shift (σ : Equiv.Perm ι) (p : ι → E →L[ℝ] ℝ) (Q X : ι → E) :
    action σ p X = action σ p Q + ∑ i, (p (σ.symm i) - p i) (X i - Q i) := by
  rw [action_jumps, action_jumps]
  simp only [map_sub, Finset.sum_sub_distrib, add_sub_cancel]

theorem action_tangent (σ : Equiv.Perm ι) (p : ι → E →L[ℝ] ℝ) (Q X : ι → E)
    (h : ∀ i, p (σ.symm i) (X i - Q i) = p i (X i - Q i)) :
    action σ p X = action σ p Q := by
  rw [action_shift σ p Q X]
  simp [h]

/-- Differentiate *before* choosing free positions. The terms containing
the derivatives of the contacts cancel with their cyclic predecessors. -/
theorem action_stationary (σ : Equiv.Perm ι) {p : ι → P → E →L[ℝ] ℝ} {X : ι → P → E}
    {u : P} {C : ℝ}
    (hp : ∀ i, DifferentiableAt ℝ (p i) u) (hx : ∀ i, DifferentiableAt ℝ (X i) u)
    (hc : ∀ᶠ y in 𝓝 u, action σ (fun i => p i y) (fun i => X i y) = C)
    (v : P) (ht : ∀ i, p (σ.symm i) u (fderiv ℝ (X i) u v) = p i u (fderiv ℝ (X i) u v)) :
    ∑ i, fderiv ℝ (p i) u v (X (σ i) u - X i u) = 0 := by
  have hd := HasFDerivAt.fun_sum (u := Finset.univ) (fun i _ =>
    (hp i).hasFDerivAt.clm_apply ((hx (σ i)).hasFDerivAt.sub (hx i).hasFDerivAt))
  have he := hd.unique ((hasFDerivAt_const C u).congr_of_eventuallyEq hc)
  have h := DFunLike.congr_fun he v
  simp only [sum_apply, add_apply,
    ContinuousLinearMap.comp_apply, sub_apply, ContinuousLinearMap.flip_apply,
    zero_apply, Finset.sum_add_distrib] at h
  have hz : action σ (fun i => p i u) (fun i => fderiv ℝ (X i) u v) = 0 := by
    rw [action_jumps]
    simp [ht]
  unfold action at hz
  rw [hz, zero_add] at h
  exact h

/-- In a planar chain, after intersecting the preceding flat lines, the
last stationarity equation fixes the chord to the prescribed switch. -/
theorem action_terminal (σ : Equiv.Perm ι) {p : ι → P → E →L[ℝ] ℝ} {X : ι → P → E}
    {u : P} {C : ℝ}
    (hp : ∀ i, DifferentiableAt ℝ (p i) u) (hx : ∀ i, DifferentiableAt ℝ (X i) u)
    (hc : ∀ᶠ y in 𝓝 u, action σ (fun i => p i y) (fun i => X i y) = C)
    (v : P) (ht : ∀ i, p (σ.symm i) u (fderiv ℝ (X i) u v) = p i u (fderiv ℝ (X i) u v))
    (j : ι) (hd : ∀ i, i ≠ j → fderiv ℝ (p i) u v (X (σ i) u - X i u) = 0) :
    fderiv ℝ (p j) u v (X (σ j) u - X j u) = 0 := by
  have h := action_stationary σ hp hx hc v ht
  rw [Finset.sum_eq_single j (fun i _ hi => hd i hi) (by simp)] at h
  exact h

def intersectFlat (m : E →L[ℝ] ℝ) (x q e : E) := q + (m (x - q) / m e) • e

theorem intersectFlat_normal (m : E →L[ℝ] ℝ) (x q e : E) (h : m e ≠ 0) :
    m (intersectFlat m x q e - x) = 0 := by
  rw [intersectFlat, map_sub, map_add, map_smul, smul_eq_mul, div_mul_cancel₀ _ h, map_sub]
  ring

theorem intersectFlat_center (m : E →L[ℝ] ℝ) (x q e : E) (h : m (q - x) = 0) :
    intersectFlat m x q e = q := by
  rw [intersectFlat, ← neg_sub q x, map_neg, h]
  simp

theorem intersectFlat_smooth {m : P → E →L[ℝ] ℝ} {x : P → E} {u : P} (q e : E)
    (hm : ContDiffAt ℝ ∞ m u) (hx : ContDiffAt ℝ ∞ x u) (h : m u e ≠ 0) :
    ContDiffAt ℝ ∞ (fun y => intersectFlat (m y) (x y) q e) u := by
  exact contDiffAt_const.add (((hm.clm_apply (hx.sub contDiffAt_const)).div
    (hm.clm_apply contDiffAt_const) h).smul contDiffAt_const)

end MinkowskiBilliard
