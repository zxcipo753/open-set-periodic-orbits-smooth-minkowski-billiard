module

public import MinkowskiBilliardLean.HighTable
public import MinkowskiBilliardLean.ConvexGluing

/-! A bounded convex obstacle with an exactly planar face and a connected exterior collar. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff
namespace MinkowskiBilliard

namespace Obstacle
open Smoothing Shear
variable {d : ℕ} {w x q : V d}

def level (w x : V d) := ramp (‖x‖^2-1) - height w x
def cap (w : V d) := {x | level w x ≤ 0}

theorem level_smooth (w : V d) : ContDiff ℝ ∞ (level w) :=
  (ramp_smooth.comp ((contDiff_norm_sq ℝ).sub contDiff_const)).sub (height w).contDiff

theorem level_convex (w : V d) : ConvexOn ℝ univ (level w) := by
  have h : ConvexOn ℝ univ (fun x : V d => ‖x‖^2-1) :=
    ((convexOn_norm convex_univ).pow (fun _ _ => norm_nonneg _) 2).sub
      (concaveOn_const (1:ℝ) convex_univ)
  exact (ramp_comp h).sub ((height w).toLinearMap.concaveOn convex_univ)

theorem cap_convex (w : V d) : Convex ℝ (cap w) := by
  simpa [cap] using (level_convex w).convex_le 0

theorem cap_closed (w : V d) : IsClosed (cap w) :=
  isClosed_le (level_smooth w).continuous continuous_const

theorem front (w : V d) (hx : ‖x‖ ≤ 1) : level w x = -height w x := by
  rw [level,ramp_vanish (by nlinarith [norm_nonneg x]),zero_sub]

theorem center (hw : ‖w‖ = 1) : level w w = -1 := by rw [front _ hw.le,unit_height hw]

theorem cap_height (hx : x ∈ cap w) : 0 ≤ height w x :=
  (ramp_nonneg _).trans (sub_nonpos.mp hx)

theorem cap_small (hw : ‖w‖ = 1) (hx : x ∈ cap w) : ‖x-w‖ < 4 := by
  have he : ‖x‖ < 3 := by
    by_contra! h
    have h₁ := ramp_linear le_rfl (show 1 ≤ ‖x‖^2-1 by nlinarith)
    have h₂ : height w x ≤ ‖x‖ := by
      simpa [height,hw] using (le_abs_self _).trans (abs_real_inner_le_norm w x)
    change ramp (‖x‖^2-1) - height w x ≤ 0 at hx
    nlinarith [ramp_nonneg 1]
  linarith [norm_sub_le x w]

theorem normal_ne (hw : ‖w‖ = 1) (hx : level w x = 0) : fderiv ℝ (level w) x ≠ 0 := by
  intro he
  have h := convex_deriv_bound (level_convex w) ((level_smooth w).differentiable (by simp) x) w
  rw [he,zero_apply,hx,center hw] at h
  linarith

theorem extend_ray (hw : ‖w‖ = 1) (hx : x ∉ cap w) {t : ℝ} (ht : 1 ≤ t) :
    w + t • (x-w) ∉ cap w := by
  have ht' : 0 < t := zero_lt_one.trans_le ht
  intro h
  have h₀ : w ∈ cap w := (center hw).trans_le (by norm_num)
  have hsub := (cap_convex w) h₀ h (sub_nonneg.mpr (inv_le_one_of_one_le₀ ht))
    (inv_pos.mpr ht').le (sub_add_cancel _ _)
  rw [smul_add,inv_smul_smul₀ ht'.ne',
    show (1-t⁻¹) • w + (t⁻¹ • w + (x-w)) = x by module] at hsub
  exact hx hsub

theorem collar_connected (hd : 2 ≤ d) (hw : ‖w‖ = 1) :
    IsConnected (Metric.ball w 6 \ cap w) := by
  have hdim : 1 < Module.rank ℝ (V d) := Module.one_lt_rank_of_one_lt_finrank (by simp [V]; omega)
  have hc := isConnected_sphere hdim w (by norm_num : (0:ℝ) ≤ 5)
  have hs : Metric.sphere w 5 ⊆ Metric.ball w 6 \ cap w := by
    intro z hz
    refine ⟨Metric.sphere_subset_ball (by norm_num : (5:ℝ) < 6) hz,fun he => ?_⟩
    rw [Metric.mem_sphere,dist_eq_norm] at hz
    linarith [cap_small hw he]
  obtain ⟨y,hy⟩ := hc.1
  refine ⟨⟨y,hs hy⟩,isPreconnected_of_forall y (fun z hz => ?_)⟩
  have hn : 0 < ‖z-w‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (fun h => hz.2
    (h.symm ▸ (show w ∈ cap w from (center hw).trans_le (by norm_num)))))
  let a := 5 / ‖z-w‖
  have ha : 0 < a := by unfold a; positivity
  have he : a * ‖z-w‖ = 5 := div_mul_cancel₀ _ hn.ne'
  let p := w + a • (z-w)
  have hp : p ∈ Metric.sphere w 5 := by
    rw [Metric.mem_sphere,dist_eq_norm]
    simpa [p,norm_smul,Real.norm_eq_abs,abs_of_pos ha] using he
  refine ⟨Metric.sphere w 5 ∪ segment ℝ z p,union_subset hs ?_,Or.inl hy,
    Or.inr (left_mem_segment ℝ _ _), hc.2.union p hp (right_mem_segment ℝ z p)
      (convex_segment z p).isPreconnected⟩
  intro u hu
  refine ⟨(convex_ball w (6:ℝ)).segment_subset hz.1 (hs hp).1 hu,?_⟩
  obtain ⟨s,t,hs',ht,hst,rfl⟩ := hu
  have eq : s • z + t • p = w + (s+t*a) • (z-w) := by
    unfold p
    calc
      _ = (s+t) • w + (s+t*a) • (z-w) := by module
      _ = _ := by rw [hst,one_smul]
  rw [eq]
  rcases le_or_gt 1 (s+t*a) with hl|hl
  · exact extend_ray hw hz.2 hl
  · intro h
    have hsmall := cap_small hw h
    rw [add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity)] at hsmall
    have hza : 5 ≤ ‖z-w‖ := by
      by_contra! h'
      have : 1 < a := (one_lt_div hn).mpr h'
      nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hza hs',congrArg (t * ·) he]

end Obstacle
end MinkowskiBilliard
