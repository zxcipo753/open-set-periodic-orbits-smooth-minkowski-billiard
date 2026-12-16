module

public import MinkowskiBilliardLean.DualSupport

/-! A single smooth reversible strongly convex norm realizes an arbitrary finite collection of curved momentum patches. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff
namespace MinkowskiBilliard

namespace Caps
open Real Smoothing

variable {d : ℕ} {x v : V d} {f g : V d → ℝ}

open Shear

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  {p : P → V d →L[ℝ] ℝ} {n : P → V d}


variable {A : V d → P} {F : Gauge d}

theorem scale_side (hv : ‖v‖ = 1) (hy : height v x ≠ 0) :
    v + base v (side v x) = (height v x)⁻¹ • x ∧ height v (side v x) = 0 := by
  have h₀ : height v (side v x) = 0 := by
    rw [side,coord,map_smul,height_base hv,smul_zero]
  refine ⟨?_,h₀⟩
  rw [base_apply v (side v x),h₀,zero_smul,sub_zero,side,coord,base_apply,smul_sub,
    inv_smul_smul₀ hy]
  abel

theorem side_center (hv : ‖v‖ = 1) : side v v = 0 := by simp [side,coord,base_w hv]

omit [FiniteDimensional ℝ P] in
theorem Dual.retain (h : Dual v p) (hn : Normal v p n) (ha : Inverse v n A)
    (he : (F : V d → ℝ) =ᶠ[𝓝 v]
      (fun y => height v y * support v p A (side v y))) :
    momentum F ∘ n =ᶠ[𝓝 0] p := by
  have hl : height v v ≠ 0 := (unit_height h.unit).trans_ne one_ne_zero
  have ht : Tendsto (side v) (𝓝 v) (𝓝 0) := by
    have hc : ContinuousAt (side v) v := (coord_smooth _ hl).continuousAt
    simpa only [side_center h.unit] using hc.tendsto
  let U := A ∘ side v
  have eq : (F : V d → ℝ) =ᶠ[𝓝 v] (fun y => p (U y) y) := by
    filter_upwards [he,(height v).continuous.continuousAt.eventually_ne hl] with y hy h₁
    obtain ⟨hs,h₀⟩ := scale_side h.unit h₁
    rw [hy,support,hs,h₀,zero_mul,zero_mul,add_zero,map_smul,smul_eq_mul,← mul_assoc,
      mul_inv_cancel₀ h₁,one_mul]
    rfl
  have hu : ∀ᶠ y in 𝓝 v, DifferentiableAt ℝ U y ∧ DifferentiableAt ℝ p (U y) := by
    filter_upwards [ht.eventually ha.right,(ha.limit.comp ht).eventually h.smooth,
      (height v).continuous.continuousAt.eventually_ne hl] with y hy hp' hy'
    exact ⟨((hy.1.comp y (coord_smooth _ hy')).differentiableAt (by simp)),
      hp'.differentiableAt (by simp)⟩
  have hlim : Tendsto n (𝓝 0) (𝓝 v) := by simpa only [hn.zero] using
    hn.near.self_of_nhds.1.continuousAt.tendsto
  filter_upwards [hn.near,ha.left,hlim.eventually (eventually_eventually_nhds.mpr eq),
    hlim.eventually hu] with a hna hleft heq hdiff
  have he₀ : U (n a) = a := by
    simp [U,side,coord,hna.2.1,base_apply,hleft]
  have hd := (hdiff.2.hasFDerivAt.comp (n a) hdiff.1.hasFDerivAt).clm_apply
    (hasFDerivAt_id (𝕜 := ℝ) (n a))
  change fderiv ℝ F (n a) = _
  ext z
  rw [(hd.congr_of_eventuallyEq heq).fderiv]
  simp only [add_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.id_apply,comp_apply,id_eq,he₀]
  rw [(hna.2.2 _).mpr ⟨1,(one_smul ℝ _).symm⟩,add_zero]

theorem realize_dual {I : Type} [Fintype I] {u : I → V d}
    (ha : Axes u) (q : I → P → V d →L[ℝ] ℝ) (h : ∀ i, Dual (u i) (q i)) :
    ∃ (F : Gauge d) (N : I → P → V d), SmoothNorm F ∧ ∀ i,
      Normal (u i) (q i) (N i) ∧ momentum F ∘ N i =ᶠ[𝓝 0] q i := by
  choose N hn using fun i => (h i).normal
  choose A hi using fun i => (h i).coordinates (hn i)
  obtain ⟨F,hF,he⟩ := glue ha _ (fun i => (h i).local_support (hn i) (hi i))
  exact ⟨F,N,hF,fun i => ⟨hn i,(h i).retain (hn i) (hi i) (he i)⟩⟩

end Caps
end MinkowskiBilliard
