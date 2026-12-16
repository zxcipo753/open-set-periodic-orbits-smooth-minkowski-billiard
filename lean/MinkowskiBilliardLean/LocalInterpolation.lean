module

public import MinkowskiBilliardLean.ClearProjection
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-! Smooth interpolation at finitely many points with a pointwise convexity constraint. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff
namespace MinkowskiBilliard

namespace Shear
variable {d : ℕ} {I : Type}

theorem projected_neighborhood {K : Set (V d)} (hc : IsCompact K) {q : V d} (w : V d)
    (hf : ∀ x ∈ K, base w x = base w q → x = q)
    {P : V d → Prop} (hp : ∀ᶠ x in 𝓝 q, P x) :
    ∀ᶠ y in 𝓝 (base w q), ∀ x ∈ K, base w x = y → P x := by
  obtain ⟨U,hU,ho,hq⟩ := mem_nhds_iff.mp hp
  have hm := ((hc.diff ho).image (base w).continuous).isClosed
  have hn : base w q ∈ (base w '' (K \ U))ᶜ := by
    rintro ⟨x,⟨hx,hxu⟩,he⟩
    exact hxu (by rw [hf x hx he]; exact hq)
  filter_upwards [hm.isOpen_compl.mem_nhds hn] with y hy
  intro x hx he
  exact hU (Classical.byContradiction fun h => hy ⟨x,⟨hx,h⟩,he⟩)

theorem interpolate [Fintype I] {Q : I → V d} (hi : Injective Q)
    (s : I → V d → ℝ) (P : V d → ℝ → Prop) (h₀ : ∀ y, P y 0)
    (hc : ∀ y a, P y a → ∀ t ∈ Icc (0:ℝ) 1, P y (t*a))
    (hs : ∀ i, ∀ᶠ y in 𝓝 (Q i), ContDiffAt ℝ ∞ (s i) y ∧ P y (s i y)) :
    ∃ S : V d → ℝ, ContDiff ℝ ∞ S ∧ (∀ i, S =ᶠ[𝓝 (Q i)] s i) ∧ ∀ y, P y (S y) := by
  have near (i : I) : ∀ᶠ y in 𝓝 (Q i), ∀ j, j ≠ i → dist y (Q i) < dist y (Q j) := by
    refine eventually_all.mpr fun j => ?_
    by_cases h : j = i
    · exact Eventually.of_forall fun _ h' => False.elim (h' h)
    have hlt : dist (Q i) (Q i) < dist (Q i) (Q j) := by
      rw [dist_self]; exact dist_pos.mpr (hi.ne (Ne.symm h))
    have hd (k : I) : ContinuousAt (fun y => dist y (Q k)) (Q i) :=
      continuousAt_id.dist continuousAt_const
    exact ((hd i).eventually_lt (hd j) hlt).mono fun _ hy _ => hy
  choose δ hd hgood using fun i => Metric.nhds_basis_closedBall.mem_iff.mp ((hs i).and (near i))
  let b (i : I) : ContDiffBump (Q i) := ⟨δ i / 2,δ i,half_pos (hd i),half_lt_self (hd i)⟩
  let f (i : I) := fun y => b i y * s i y
  have zero (i : I) (y : V d) (h : δ i < dist y (Q i)) :
      f i =ᶠ[𝓝 y] (fun _ => 0) := by
    filter_upwards [(continuousAt_id.dist continuousAt_const).eventually
      (lt_mem_nhds h)] with x hx
    exact mul_eq_zero_of_left ((b i).zero_of_le_dist (le_of_lt hx)) _
  have smooth (i : I) : ContDiff ℝ ∞ (f i) := by
    rw [contDiff_iff_contDiffAt]
    intro y
    rcases le_or_gt (dist y (Q i)) (δ i) with hy|hy
    · exact ((b i).contDiff (n := ⊤)).contDiffAt.mul (hgood i (Metric.mem_closedBall.mpr hy)).1.1
    · exact contDiffAt_const.congr_of_eventuallyEq (zero i y hy)
  let S := fun y => ∑ i, f i y
  have single (i : I) (y : V d) (hy : y ∈ Metric.closedBall (Q i) (δ i)) :
      S y = f i y := by
    apply Finset.sum_eq_single i
    · intro j _ hji
      have hlt : δ j < dist y (Q j) := by
        by_contra! hj
        have h₁ := (hgood i hy).2 j hji
        exact h₁.not_ge ((hgood j (Metric.mem_closedBall.mpr hj)).2 i hji.symm).le
      exact (zero j y hlt).eq_of_nhds
    · simp
  refine ⟨S,ContDiff.sum fun i _ => smooth i,fun i => ?_,fun y => ?_⟩
  · filter_upwards [(b i).eventuallyEq_one,Metric.closedBall_mem_nhds (Q i) (hd i)]
      with y hy hh
    rw [single i y hh]
    change b i y * s i y = _
    rw [show b i y = 1 from hy,one_mul]
  · by_cases h : ∃ i, y ∈ Metric.closedBall (Q i) (δ i)
    · obtain ⟨i,hi⟩ := h
      rw [single i y hi]
      exact hc _ _ (hgood i hi).1.2 (b i y) ⟨(b i).nonneg,(b i).le_one⟩
    · have he : S y = 0 := Finset.sum_eq_zero fun i _ => (zero i y
        (lt_of_not_ge fun hi => h ⟨i,Metric.mem_closedBall.mpr hi⟩)).eq_of_nhds
      rw [he]; exact h₀ _

end Shear
end MinkowskiBilliard
