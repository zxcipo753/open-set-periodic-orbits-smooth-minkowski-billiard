module

public import MinkowskiBilliardLean.V3.EdgeLinear

@[expose] public section
noncomputable section
open Set Filter Topology Function Real
open scoped ContDiff RealInnerProductSpace
namespace MinkowskiBilliard.V3.Triangle.Regular.Edge

open Tilt

variable {E F G H : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup H] [NormedSpace ℝ H]

open Metric
variable {f : ℕ → E → F} {g : E → F} {q : ℕ → E} {t : ℕ → ℝ} {v : E}

theorem One.nearby (h : One f g 0) {δ : ℝ} (hd : 0 < δ)
    (hq : Tendsto q along (𝓝 0)) :
    ∀ᶠ i in along, ∀ x ∈ closedBall (0:E) ‖q i‖, DifferentiableAt ℝ (f i) x ∧
      ‖fderiv ℝ (f i) x - fderiv ℝ g 0‖ ≤ δ := by
  obtain ⟨s,hs,u,hu,H⟩ := mem_prod_iff.mp (h.smooth.and
    ((Metric.tendsto_nhds.mp h.slope) δ hd))
  obtain ⟨r,hr,hr'⟩ := Metric.mem_nhds_iff.mp hu
  filter_upwards [hs,hq.eventually (ball_mem_nhds _ hr)] with i hi hk x hx
  have hx' : x ∈ u := hr' ((closedBall_subset_ball
    (show ‖q i‖ < r by simpa using hk)) hx)
  have hh := H (show (i,x) ∈ s ×ˢ u from ⟨hi,hx'⟩)
  exact ⟨hh.1,by simpa [dist_eq_norm] using hh.2.le⟩

theorem First (h : One f g 0) (ht : Tendsto t along (𝓝 0))
    (hn : ∀ᶠ i in along, t i ≠ 0)
    (hv : Tendsto (fun i => (t i)⁻¹ • q i) along (𝓝 v)) :
    Tendsto (fun i => (t i)⁻¹ • (f i (q i)-f i 0)) along (𝓝 (fderiv ℝ g 0 v)) := by
  have hq : Tendsto q along (𝓝 0) := by
    have hh := ht.smul hv
    rw [zero_smul] at hh
    exact hh.congr' (hn.mono fun i hi => smul_inv_smul₀ hi _)
  apply tendsto_of_tendsto_of_dist (((fderiv ℝ g 0).continuous.tendsto _).comp hv)
  apply Metric.tendsto_nhds.mpr
  intro ε he
  let B := ‖v‖+1
  have hb : 0 < B := by unfold B;positivity
  filter_upwards [h.nearby (div_pos he hb) hq,hv.norm.eventually (gt_mem_nhds
    (show ‖v‖ < B by unfold B;linarith))] with i hi hu
  have ha := (convex_closedBall (0:E) ‖q i‖).norm_image_sub_le_of_norm_fderiv_le'
    (fun x hx => (hi x hx).1) (fun x hx => (hi x hx).2)
    (mem_closedBall_self (norm_nonneg _)) (show q i ∈ closedBall (0:E) ‖q i‖ by simp)
  simp only [sub_zero] at ha
  rw [dist_zero_right,dist_comm,Real.norm_of_nonneg dist_nonneg,dist_eq_norm,comp_apply,map_smul,← smul_sub,norm_smul]
  rw [norm_smul] at hu
  calc
    _ ≤ ‖(t i)⁻¹‖ * (ε/B*‖q i‖) := mul_le_mul_of_nonneg_left ha (norm_nonneg _)
    _ = ε/B*(‖(t i)⁻¹‖*‖q i‖) := by ring
    _ < ε := (mul_lt_mul_of_pos_left hu (div_pos he hb)).trans_eq (div_mul_cancel₀ _ hb.ne')

theorem Second (h : TwoD f g 0) (hz : fderiv ℝ (fderiv ℝ g) 0 = 0)
    (ht : Tendsto t along (𝓝 0)) (hn : ∀ᶠ i in along, t i ≠ 0)
    (hv : Tendsto (fun i => (t i)⁻¹ • q i) along (𝓝 v)) :
    Tendsto (fun i => ((t i)^2)⁻¹ • (f i (q i)-f i 0-fderiv ℝ (f i) 0 (q i))) along (𝓝 0) := by
  have hq : Tendsto q along (𝓝 0) := by
    have hh := ht.smul hv
    rw [zero_smul] at hh
    exact hh.congr' (hn.mono fun i hi => smul_inv_smul₀ hi _)
  apply Metric.tendsto_nhds.mpr
  intro ε he
  let B := ‖v‖^2+1
  have hb : 0 < B := by unfold B;positivity
  filter_upwards [h.next.nearby (div_pos he hb) hq,h.toOne.nearby zero_lt_one hq,
    (hv.norm.pow 2).eventually (gt_mem_nhds (show ‖v‖^2 < B by unfold B;linarith))] with i hi hk hu
  have hc := convex_closedBall (0:E) ‖q i‖
  have h₀ : (0:E) ∈ closedBall (0:E) ‖q i‖ := mem_closedBall_self (norm_nonneg _)
  have h₁ (x) (hx : x ∈ closedBall (0:E) ‖q i‖) :
      ‖fderiv ℝ (f i) x - fderiv ℝ (f i) 0‖ ≤ ε/B*‖q i‖ := by
    have hd := hc.norm_image_sub_le_of_norm_fderiv_le'
      (fun y hy => (hi y hy).1) (fun y hy => (hi y hy).2) h₀ hx
    rw [hz,zero_apply,sub_zero,sub_zero] at hd
    exact hd.trans (mul_le_mul_of_nonneg_left (by simpa using hx) (div_pos he hb).le)
  have ha := hc.norm_image_sub_le_of_norm_fderiv_le' (fun x hx => (hk x hx).1) h₁ h₀
    (show q i ∈ closedBall (0:E) ‖q i‖ by simp)
  rw [sub_zero] at ha
  rw [dist_zero_right,norm_smul,← inv_pow,norm_pow]
  rw [norm_smul] at hu
  calc
    _ ≤ ‖(t i)⁻¹‖^2 * (ε/B*‖q i‖*‖q i‖) :=
      mul_le_mul_of_nonneg_left ha (sq_nonneg _)
    _ = ε/B*(‖(t i)⁻¹‖*‖q i‖)^2 := by ring
    _ < ε := (mul_lt_mul_of_pos_left hu (div_pos he hb)).trans_eq (div_mul_cancel₀ _ hb.ne')

end MinkowskiBilliard.V3.Triangle.Regular.Edge
