module

public import MinkowskiBilliardLean.V3.NineChart

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff
namespace MinkowskiBilliard.Nine.Wide

open Smoothing

/-- One convex potential, with an explicit radial barrier. -/
def rad (z : V 2) := ‖z‖^2 + (-2.23)
def term (i : Idx) (z : V 2) := ramp (level 0.1 i z + 0.005)
def potential (z : V 2) := ramp (rad z) + ∑ i, term i z
def Ω := {z | potential z < ramp 0.005}

theorem rad_smooth : ContDiff ℝ ∞ rad := (contDiff_id.norm_sq ℝ).add contDiff_const

theorem potential_smooth : ContDiff ℝ ∞ potential :=
  (ramp_smooth.comp rad_smooth).add (ContDiff.sum fun i _ =>
    ramp_smooth.comp ((level_smooth δ_box i).add contDiff_const))

theorem potential_convex : ConvexOn ℝ univ potential := by
  have h : ConvexOn ℝ univ rad :=
    (convexOn_univ_norm.pow (fun _ _ => norm_nonneg _) 2).add_const (-2.23)
  exact (ramp_comp h).add (sum_convex term (fun i =>
    ramp_comp ((level_convex δ_box i).add_const 0.005)))

theorem zero_mem : (0:V 2) ∈ Ω := by
  have h0 (i : Idx) : level 0.1 i 0 + 0.005 ≤ 0 := by
    rw [level,map_zero,graph_zero,mul_zero,zero_add,zero_sub,map_neg,wall_q]
    have h : 0.005 ≤ 1/(2*b) := by
      rw [le_div_iff₀ (mul_pos two_pos b_pos)]
      linarith [b_box.2]
    linarith
  have he : ∀ i, term i 0 = 0 := fun i => ramp_vanish (h0 i)
  change potential 0 < _
  rw [potential,ramp_vanish (show rad 0 ≤ 0 by norm_num [rad])]
  simp only [he,Finset.sum_const_zero,add_zero]
  exact (ramp_vanish le_rfl).symm.trans_lt ((ramp_lt (by norm_num : (0:ℝ) < 0.005)).mpr
    (by norm_num))

theorem bounded_radius : Ω ⊆ Metric.ball (0:V 2) 1.5 := by
  intro z hz
  have hs : 0 ≤ ∑ i, term i z := Finset.sum_nonneg fun _ _ => ramp_nonneg _
  have he := (ramp_lt (by norm_num : (0:ℝ) < 0.005)).mp
    (lt_of_le_of_lt (le_add_of_nonneg_right hs)
      (show ramp (rad z) + _ < ramp 0.005 from hz))
  rw [Metric.mem_ball,dist_zero_right]
  unfold rad at he
  nlinarith

theorem table_convex : Table Ω ∧ Convex ℝ Ω :=
  table_sublevel potential_smooth potential_convex (show potential 0 < ramp 0.005 from zero_mem)
    (Metric.isBounded_ball.subset bounded_radius)

theorem frontier_norm {z : V 2} (hz : z ∈ frontier Ω) : ‖z‖ ≤ 1.5 := by
  simpa using (closure_minimal (bounded_radius.trans Metric.ball_subset_closedBall)
    Metric.isClosed_closedBall hz.1 : z ∈ Metric.closedBall (0:V 2) 1.5)

theorem patch_local {i : Idx} {z : V 2} (hz : z ∈ patchSet i) :
    ∀ᶠ u in 𝓝 z, u ∈ Ω ↔ level 0.1 i u < 0 := by
  have hn : ∀ᶠ u in 𝓝 z, ∀ j, j ≠ i → term j u = 0 := by
    apply eventually_all.mpr
    intro j
    by_cases e : j = i
    · exact Eventually.of_forall (fun _ hn => (hn e).elim)
    have hh : Continuous (fun u => level 0.1 j u + 0.005) :=
      (level_smooth δ_box j).continuous.add continuous_const
    filter_upwards [hh.continuousAt.eventually (gt_mem_nhds (other_level e hz))] with u hu
    exact fun _ => ramp_vanish hu.le
  have hr : rad z < 0 := by unfold rad; linarith [(patch_bounds hz).2.2.2]
  filter_upwards [hn,rad_smooth.continuous.continuousAt.eventually (gt_mem_nhds hr)] with u hu h
  change ramp (rad u) + ∑ j, term j u < ramp 0.005 ↔ _
  rw [ramp_vanish h.le, zero_add, Finset.sum_eq_single i (fun j _ hj => hu j hj) (by simp)]
  unfold term
  rw [ramp_lt (by norm_num : (0:ℝ) < 0.005)]
  constructor <;> intro he <;> linarith

theorem patch_def {i : Idx} {z : V 2} (hz : z ∈ patchSet i) :
    Defining Ω z (level 0.1 i) := by
  refine ⟨(patch_bounds hz).1,?_,(patch_local hz).mono fun _ h =>
    ⟨(level_smooth δ_box i).contDiffAt,h⟩⟩
  rw [(level_deriv δ_box i z).fderiv]
  intro he
  have h := normal_w 0.1 i z
  rw [he,zero_apply] at h
  norm_num at h

theorem patch_boundary {i : Idx} : patchSet i ⊆ frontier Ω := by
  intro z hz
  refine frontier_of_defining (v := w i) (patch_def hz) ?_
  rw [(level_deriv δ_box i z).fderiv,normal_w]
  norm_num

theorem patch_open (i : Idx) : ∃ W, IsOpen W ∧ patchSet i = W ∩ frontier Ω := by
  let W := interior {z | z ∈ frontier Ω → z ∈ patchSet i}
  refine ⟨W,isOpen_interior,Set.Subset.antisymm (fun z hz => ⟨?_,patch_boundary hz⟩)
    (fun _ h => (interior_subset h.1) h.2)⟩
  have ht := (tangentCoord i).continuous.continuousAt (x := z)
  have hj : tangentCoord i z ∈ Ioo (-0.2) 0.2 := abs_lt.mp (patch_bounds hz).2.1
  apply mem_interior_iff_mem_nhds.mpr
  filter_upwards [ht (isOpen_Ioo.mem_nhds hj),
    (patch_def hz).frontier_zero table_convex.1.2.2.1] with u hu hg
  exact fun h => ⟨_,hu,chart_inverse _ _ _ (hg h)⟩

theorem patch_connected (i : Idx) : IsConnected (patchSet i) := by
  have h : IsConnected (Ioo (-0.2:ℝ) 0.2) := ⟨⟨0,by norm_num⟩,isPreconnected_Ioo⟩
  exact h.image _ (chart_cont δ_box i).continuousOn

theorem patch_shape (i : Idx) :
    if i ∈ switches then Curved Ω (patchSet i) else Straight (patchSet i) := by
  split
  · rename_i hi
    exact fun _ h => ⟨_,patch_def h,patch_curved hi h⟩
  · exact chart_segment _ (by assumption) (by norm_num)

end MinkowskiBilliard.Nine.Wide
