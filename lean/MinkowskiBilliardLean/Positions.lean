module

public import MinkowskiBilliardLean.PositionSystem
public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension

/-! Position equations for a cycle of contact planes and cylinders (main.tex, §7). -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff
namespace MinkowskiBilliard

variable {I K J E P Z : Type} [Fintype I] [Fintype K] [Fintype J] [DecidableEq J]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]

/-- I indexes flights, K slots and J the independent real parameters.
Q includes the prescribed switch curve but no free displacement.
M consists of the columns of the derivatives in the original slots,
regarded as covectors. n is the fixed reference wall conormal. -/
theorem position_equations
    (σ : Equiv.Perm I) (cyc : σ.IsCycleOn (↑(Finset.univ : Finset I)))
    (label : I × K → J) (used : Surjective label) (dir : J → P)
    (dim : Module.finrank ℝ Z + Fintype.card J = Fintype.card I * Fintype.card K)
    (p : I → P → E →L[ℝ] ℝ) (M : I → K → P → E →L[ℝ] ℝ)
    (Q v : I → P → E) (ζ : I → Z →L[ℝ] E) (n : I → E →L[ℝ] ℝ)
    (C : ℝ)
    (coords : ∀ z, (∀ i, ζ i z = 0) → z = 0)
    (matchCols : ∀ z i k, M (σ.symm i) k 0 (ζ i z) = M i k 0 (ζ i z))
    (switch : ∀ k, ∃ i, ∀ z, M i k 0 (ζ i z) = 0)
    (tangent : ∀ i z, n i (ζ i z) = 0) (cross : ∀ i, n i (v i 0) < 0)
    (center : ∀ i, ∃ t : ℝ, 0 < t ∧ Q (σ i) 0 - Q i 0 = t • v i 0)
    (vel : ∀ i, ContinuousAt (v i) 0)
    (normal : ∀ᶠ u in 𝓝 (0:P), ∀ i y, (∀ k, M i k u y = 0) ↔ ∃ t : ℝ, y = t • v i u)
    (smooth : ∀ᶠ u in 𝓝 (0:P), ∀ i, DifferentiableAt ℝ (p i) u ∧
      ContDiffAt ℝ ∞ (Q i) u ∧ ∀ k, ContDiffAt ℝ ∞ (M i k) u)
    (columns : ∀ᶠ u in 𝓝 (0:P), ∀ i j, fderiv ℝ (p i) u (dir j) =
      ∑ k, if label (i,k) = j then M i k u else 0)
    (free : ∀ᶠ u in 𝓝 (0:P), ∀ i z, p (σ.symm i) u (ζ i z) = p i u (ζ i z))
    (curve : ∀ᶠ u in 𝓝 (0:P), ∀ j i, p (σ.symm i) u (fderiv ℝ (Q i) u (dir j)) =
      p i u (fderiv ℝ (Q i) u (dir j)))
    (constant : ∀ᶠ u in 𝓝 (0:P), action σ (fun i => p i u) (fun i => Q i u) = C) :
    ∃ f : P → Z, f 0 = 0 ∧ ∀ᶠ u in 𝓝 (0:P), ContDiffAt ℝ ∞ f u ∧
      ∀ z, (∀ i, ∃ t : ℝ, 0 < t ∧
        (Q (σ i) u + ζ (σ i) z) - (Q i u + ζ i z) = t • v i u) ↔ z = f u := by
  let A : P → Z →L[ℝ] (I × K → ℝ) := fun u => ContinuousLinearMap.pi (fun r =>
    (M r.1 r.2 u).comp (ζ (σ r.1) - ζ r.1))
  let b := fun u (r : I × K) => M r.1 r.2 u (Q (σ r.1) u - Q r.1 u)
  have eval (u : P) (z : Z) (i : I) (k : K) :
      (A u z + b u) (i,k) =
        M i k u ((Q (σ i) u + ζ (σ i) z) - (Q i u + ζ i z)) := by
    change M i k u (ζ (σ i) z - ζ i z) + M i k u (Q (σ i) u - Q i u) = _
    rw [← map_add]
    congr 1
    abel
  have inj : Injective (A 0) := by
    apply (LinearMap.ker_eq_bot (f := (A 0).toLinearMap)).mp
    apply LinearMap.ker_eq_bot'.mpr
    intro z hz
    exact transport_kernel σ cyc (fun i k => M i k 0) ζ (fun i => v i 0) n coords matchCols switch
      (fun i y => (normal.self_of_nhds i y).mp) tangent (fun i => (cross i).ne)
      (fun i k => congrFun hz (i,k))
  have bz : b 0 = 0 := by
    ext ⟨i,k⟩
    obtain ⟨t,-,ht⟩ := center i
    exact (normal.self_of_nhds i _).mpr ⟨t,ht⟩ k
  have eqdim : Module.finrank ℝ Z + Module.finrank ℝ (J → ℝ) =
      Module.finrank ℝ (I × K → ℝ) := by simpa [Module.finrank_pi] using dim
  have data : ∀ᶠ u in 𝓝 (0:P), ContDiffAt ℝ ∞ A u ∧ ContDiffAt ℝ ∞ b u ∧
      ∀ z, rowSums label (A u z + b u) = 0 := by
    filter_upwards [smooth, columns, curve, eventually_eventually_nhds.mpr (free.and constant)]
      with u hs hd ht hh
    refine ⟨?_, ?_, ?_⟩
    · rw [← contDiffWithinAt_univ, contDiffWithinAt_clm_apply]
      intro z
      rw [contDiffWithinAt_univ, contDiffAt_pi]
      rintro ⟨i,k⟩
      exact ((hs i).2.2 k).clm_apply contDiffAt_const
    · apply contDiffAt_pi.mpr
      rintro ⟨i,k⟩
      exact ((hs i).2.2 k).clm_apply ((hs (σ i)).2.1.sub (hs i).2.1)
    · intro z
      let X (i : I) (y : P) := Q i y + ζ i z
      have hX (i : I) : HasFDerivAt (X i) (fderiv ℝ (Q i) u) u :=
        ((hs i).2.1.differentiableAt (by simp)).hasFDerivAt.add_const _
      have hA : ∀ᶠ y in 𝓝 u, action σ (fun i => p i y) (fun i => X i y) = C := by
        filter_upwards [hh] with y hy
        refine (action_tangent σ _ (fun i => Q i y) _ ?_).trans hy.2
        intro i
        simpa [X] using hy.1 i z
      have e : A u z + b u = fun r : I × K =>
          M r.1 r.2 u (X (σ r.1) u - X r.1 u) := funext fun ⟨i,k⟩ => eval u z i k
      rw [e]
      apply rowSums_stationary σ label dir (fun i k => M i k u) (fun i => (hs i).1)
        (fun i => (hX i).differentiableAt) hA _ hd
      intro j i
      rw [(hX i).fderiv, ht]
  obtain ⟨f, hf, hsol⟩ := solve_dependent A b (rowSums label) eqdim
    (rowSums_surjective used) inj bz data
  have sign : ∀ᶠ u in 𝓝 (0:P), ∀ i, n i (v i u) < 0 ∧
      n i ((Q (σ i) u + ζ (σ i) (f u)) - (Q i u + ζ i (f u))) < 0 := by
    apply eventually_all.mpr
    intro i
    have cX (j : I) : ContinuousAt (fun u => Q j u + ζ j (f u)) 0 :=
      (smooth.self_of_nhds j).2.1.continuousAt.add
        ((ζ j).continuous.continuousAt.comp hsol.self_of_nhds.1.continuousAt)
    refine (((n i).continuous.continuousAt.comp (vel i)).eventually (gt_mem_nhds (cross i))).and ?_
    refine ((n i).continuous.continuousAt.comp ((cX (σ i)).sub (cX i))).eventually (gt_mem_nhds ?_)
    obtain ⟨t,hpos,ht⟩ := center i
    simpa [Function.comp_def, hf, ht] using mul_neg_of_pos_of_neg hpos (cross i)
  refine ⟨f, hf, ?_⟩
  filter_upwards [hsol, normal, sign] with u hu hn hs
  refine ⟨hu.1, fun z => ?_⟩
  constructor
  · intro h
    apply (hu.2 z).mp
    ext ⟨i,k⟩
    obtain ⟨t,-,ht⟩ := h i
    rw [eval]
    exact (hn i _).mpr ⟨t,ht⟩ k
  · rintro rfl i
    have hz := (hu.2 (f u)).mpr rfl
    obtain ⟨t,ht⟩ := (hn i _).mp (fun k => (eval u (f u) i k).symm.trans (congrFun hz (i,k)))
    refine ⟨t, ?_, ht⟩
    have h := (hs i).2
    rw [ht, map_smul, smul_eq_mul] at h
    exact pos_of_mul_neg_left h (hs i).1.le

end MinkowskiBilliard
