module

public import MinkowskiBilliardLean.V3.TiltObstruction

/-! Convert the specified norm topology into scale-invariant bounds on momenta and their derivatives. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff
namespace MinkowskiBilliard.V3.Triangle


open scoped RealInnerProductSpace
variable {d k : ℕ} {F G : Gauge d} {x z : V d} {ε : ℝ}

theorem jet_distance {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f g : V d → E) (x : V d) (n : ℕ) :
    dist (iteratedFDeriv ℝ (n+1) f x) (iteratedFDeriv ℝ (n+1) g x) =
    dist (iteratedFDeriv ℝ n (fderiv ℝ f) x) (iteratedFDeriv ℝ n (fderiv ℝ g) x) := by
  rw [iteratedFDeriv_succ_eq_comp_right,iteratedFDeriv_succ_eq_comp_right,
    comp_apply,comp_apply]
  exact (continuousMultilinearCurryRightEquiv' ℝ n (V d) E).symm.isometry.dist_eq _ _

theorem jet_zero {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f g : V d → E) (x : V d) :
    dist (iteratedFDeriv ℝ 0 f x) (iteratedFDeriv ℝ 0 g x) = dist (f x) (g x) := by
  rw [dist_eq_norm,dist_eq_norm]
  rw [← (continuousMultilinearCurryFin0 ℝ (V d) E).norm_map,map_sub]
  rfl

theorem unit_error (he : (G : V d → ℝ) = norm) (hk : 2 ≤ k)
    (hc : Circular.Close k ε F) (hx : ‖x‖ = 1) :
    ‖momentum F x - momentum G x‖ ≤ ε ∧ ‖H F x - H G x‖ ≤ ε := by
  have h : x ∈ Metric.sphere (0 : V d) 1 := by simpa using hx
  have hp := hc x h 1 (by omega)
  have hq := hc x h 2 hk
  rw [← he,jet_distance,jet_zero,dist_eq_norm] at hp
  rw [← he,jet_distance,jet_distance,jet_zero,dist_eq_norm] at hq
  exact ⟨hp.le,hq.le⟩

theorem H_scale (hF : SmoothNorm F) (hx : x ≠ 0) {t : ℝ} (ht : 0 < t) :
    H F x = t • H F (t • x) := by
  have he : (fun y => momentum F (t • y)) =ᶠ[𝓝 x] momentum F := by
    filter_upwards [eventually_ne_nhds hx] with y hy
    exact hF.homogeneous hy ht
  have hd := (hF.momentum_diff (smul_ne_zero ht.ne' hx)).hasFDerivAt.comp
    (f := fun y => t • y) x ((hasFDerivAt_id x).const_smul t)
  apply ContinuousLinearMap.ext
  intro u
  have h := DFunLike.congr_fun ((hF.momentum_diff hx).hasFDerivAt.unique
    (hd.congr_of_eventuallyEq he.symm)) u
  change H F x u = H F (t • x) (t • u) at h
  rw [h,map_smul,smul_apply]

theorem norm_scale_sub {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a : ℝ) (x y : E) : ‖a • x - a • y‖ = ‖a‖ * ‖x-y‖ := by rw [← smul_sub,norm_smul]

theorem annulus_error (hF : SmoothNorm F) (hG : SmoothNorm G)
    (he : (G : V d → ℝ) = norm) (hk : 2 ≤ k) (hc : Circular.Close k ε F)
    (hx : 1/2 ≤ ‖x‖) : ‖H F x - H G x‖ ≤ 2 * ε := by
  have hp : 0 < ‖x‖ := by linarith
  have hn := norm_ne_zero_iff.mp hp.ne'
  have ht := inv_pos.mpr hp
  have h := (unit_error he hk hc (x := ‖x‖⁻¹ • x) (by
    rw [norm_smul,Real.norm_of_nonneg ht.le,inv_mul_cancel₀ hp.ne'])).2
  rw [H_scale hF hn ht,H_scale hG hn ht,
    norm_scale_sub (E := V d →L[ℝ] Cov d) ‖x‖⁻¹ (H F (‖x‖⁻¹ • x)) (H G (‖x‖⁻¹ • x)),Real.norm_of_nonneg ht.le]
  exact mul_le_mul ((inv_le_iff_one_le_mul₀ hp).mpr (by linarith)) h (norm_nonneg (H F (‖x‖⁻¹ • x) - H G (‖x‖⁻¹ • x))) (by norm_num)

end MinkowskiBilliard.V3.Triangle
