module

public import MinkowskiBilliardLean.ChartGluing
public import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix

/-! Local inversion on a neighborhood, and stability of strict curvature. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff
namespace MinkowskiBilliard

namespace Caps
open Real Smoothing

variable {d : ℕ} {x v : V d} {f g : V d → ℝ}


section Inverse
variable {E Y : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]

theorem invertible (T : E →L[ℝ] Y) (hd : Module.finrank ℝ E = Module.finrank ℝ Y)
    (hi : ∀ x, T x = 0 → x = 0) : T.IsInvertible := by
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  let : CompleteSpace Y := FiniteDimensional.complete ℝ Y
  have hk : T.toLinearMap.ker = ⊥ := LinearMap.ker_eq_bot'.mpr hi
  have hs := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := T.toLinearMap) hd).mp (LinearMap.ker_eq_bot.mp hk)
  exact ⟨ContinuousLinearEquiv.ofBijective T hk (LinearMap.range_eq_top.mpr hs),rfl⟩

theorem inverse_germ {φ : E → Y} (h₀ : φ 0 = 0) (hs : ∀ᶠ x in 𝓝 0, ContDiffAt ℝ ∞ φ x)
    (hd : Module.finrank ℝ E = Module.finrank ℝ Y)
    (hi : ∀ x, fderiv ℝ φ 0 x = 0 → x = 0) :
    ∃ ψ : Y → E, ψ 0 = 0 ∧ (∀ᶠ x in 𝓝 0, ψ (φ x) = x) ∧
      ∀ᶠ y in 𝓝 0, ContDiffAt ℝ ∞ ψ y ∧ φ (ψ y) = y := by
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hv := invertible _ hd hi
  obtain ⟨e,he⟩ := hv
  have h₁ : HasStrictFDerivAt φ (e : E →L[ℝ] Y) 0 := by
    rw [he]
    exact hs.self_of_nhds.hasStrictFDerivAt (by simp)
  let ψ := h₁.localInverse φ e 0
  have hl : ∀ᶠ x in 𝓝 0, ψ (φ x) = x := h₁.eventually_left_inverse
  refine ⟨ψ,by rw [← h₀]; exact hl.self_of_nhds,hl,?_⟩
  have hc : ContDiffAt ℝ 1 (fderiv ℝ φ) 0 := hs.self_of_nhds.fderiv_right (by simp)
  have hi' := hc.continuousAt.eventually (invertible _ hd hi).eventually_nhds
  rw [← h₀,← h₁.map_nhds_eq_of_equiv,eventually_map]
  filter_upwards [hs,hi',eventually_eventually_nhds.mpr hl] with x hx hi' hl'
  refine ⟨?_,by rw [hl'.self_of_nhds]⟩
  obtain ⟨l,he'⟩ := hi'
  have hf : HasFDerivAt φ (l : E →L[ℝ] Y) x := by
    rw [he']; exact (hx.differentiableAt (by simp)).hasFDerivAt
  exact (hx.to_localInverse hf (by simp)).congr_of_eventuallyEq
    ((hx.hasStrictFDerivAt' hf (by simp)).localInverse_unique hl')

theorem dual_dim : Module.finrank ℝ (E →L[ℝ] ℝ) = Module.finrank ℝ E := by
  rw [← (LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := E) (F' := ℝ)).finrank_eq,
    Module.finrank_linearMap_self]

end Inverse

theorem stable_hessian (hs : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ f y)
    (hp : ∀ v, v ≠ 0 → 0 < hessianDiag f x v) : ∀ᶠ y in 𝓝 x, StrongAt f y := by
  let K := Metric.sphere (0:V d) 1
  let U : Set (V d × V d) := {p | 0 < hessianDiag f p.1 p.2}
  have hm : ({x} : Set (V d)) ×ˢ K ⊆ interior U := by
    rintro ⟨y,z⟩ ⟨rfl : y = x,hz⟩
    rw [mem_interior_iff_mem_nhds]
    have h₁ : ContDiffAt ℝ ∞ (fderiv ℝ f) y := hs.self_of_nhds.fderiv_right (by simp)
    have h₂ : ContDiffAt ℝ ∞ (fderiv ℝ (fderiv ℝ f)) y := h₁.fderiv_right (by simp)
    have hc := ((h₂.continuousAt.comp (continuousAt_fst (p := (y,z)))).clm_apply
      continuousAt_snd).clm_apply continuousAt_snd
    exact hc.eventually (lt_mem_nhds (hp z (by intro e; simp [K,e] at hz)))
  obtain ⟨W,T,ho,-,hw,ht,h⟩ := generalized_tube_lemma (isCompact_singleton (x := x))
    (isCompact_sphere (0:V d) 1) isOpen_interior hm
  filter_upwards [hs,ho.mem_nhds (hw (mem_singleton x))] with y hy hy'
  refine ⟨hy,fun z hz => ?_⟩
  have hn := norm_ne_zero_iff.mpr hz
  have he : ‖z‖⁻¹ • z ∈ K := by simp [K,norm_smul,hn]
  have hh : 0 < hessianDiag f y (‖z‖⁻¹ • z) := interior_subset (s := U) (h (show (y,‖z‖⁻¹ • z) ∈ W ×ˢ T from
    ⟨hy',ht he⟩))
  unfold hessianDiag at hh ⊢
  rw [map_smul,map_smul,smul_apply,smul_eq_mul,smul_eq_mul] at hh
  exact pos_of_mul_pos_right (pos_of_mul_pos_right hh (by positivity)) (by positivity)

end Caps
end MinkowskiBilliard
