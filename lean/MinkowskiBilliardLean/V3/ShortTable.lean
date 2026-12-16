module

public import MinkowskiBilliardLean.V3.ShortWalls
public import MinkowskiBilliardLean.V3.ConvexMotion

/-! Realization on one bounded convex table. The cutoff shrinks only after
all sites and normals have been fixed. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff
namespace MinkowskiBilliard.V3.Poly

open Blocks (Rank K J Node E next mpos embed Triple Row embed_diff embed_inner Frac)
open Blocks.Rank Smoothing
variable [rk : Rank]

theorem embed_normal (a : Edge) : wallNormal a = embed a.1 (nrm (key a)) := by
  rw [nrm,outward,Triple.diff_cast,embed_diff]
  by_cases ha : a.2.val = 0
  · obtain ⟨b,rfl⟩ : ∃ b, a = start b := ⟨a.1,congrArg (Sigma.mk _) (Fin.ext ha)⟩
    rw [wall_start]
    change N b = embed b (preceding witness (key (start b))).cast - velocity (start b)
    rw [(at_start b).1,N,preceding,ite_eq_left (show (key (start b)).k = 0 from rfl)]
    simp only [Triple.cast,Frac.neg,Frac.zero,embed,zero_smul,add_zero]
    rfl
  let b := step.symm a
  have he : step b = a := step.apply_symm_apply a
  have hb : b.2.val+1 < countEdge b.1 := by
    by_contra h
    have hi : b.2.val < countEdge b.1 := b.2.isLt
    have hh := Blocks.step_end edge_pos next b (le_antisymm hi (le_of_not_gt h))
    exact ha (congrArg (fun i : Edge => i.2.val) (he.symm.trans hh))
  have he' : a = (⟨b.1,⟨b.2.val+1,hb⟩⟩ : Edge) := he.symm.trans (Blocks.step_inside edge_pos next b hb)
  have h₁ : a.1 = b.1 := by rw [he']
  have h₂ : a.2.val = b.2.val+1 :=
    by rw [he']
  change velocity b - velocity a = embed a.1 (preceding witness (key a)).cast - velocity a
  rw [preceding,ite_eq_right (show (key a).k ≠ 0 from ha)]
  simp only [key,h₁,h₂,Nat.add_sub_cancel]
  rfl

theorem support (a b : Edge) (hne : a ≠ b) :
    inner ℝ (wallNormal a) (point b - point a) < 0 := by
  rw [inner_sub_right,sub_neg,embed_normal]
  exact projected_height a b hne

theorem origin (a : Edge) : inner ℝ (wallNormal a) (0 - point a) < 0 := by
  rw [zero_sub,inner_neg_right,neg_lt_zero,embed_normal,point,embed_inner]
  exact height_pos _

theorem contact (δ : Radius) : ContactData step point (wall δ) := by
  refine supported_contacts next_ne (wall_smooth δ) (fun a => (center_wall δ a).1) ?_
  intro i j h
  rw [(center_wall δ _).2,innerSL_apply_apply]
  exact support i j h

theorem convex (δ : Radius) (a : Edge) : ConvexOn ℝ univ (wall δ a) := by
  refine ⟨convex_univ,?_⟩
  intro x _ y _ u v hu hv huv
  have he : u • x + v • y - point a = u • (x - point a) + v • (y - point a) := by
    rw [smul_sub,smul_sub,sub_add_sub_comm,← add_smul,huv,one_smul]
  unfold wall
  split
  · let r := fun z => 2/(m:ℝ)*inner ℝ (T a.1) (z - point a)
    have hh := (graph_convex δ.property).2 (mem_univ (r x)) (mem_univ (r y)) hu hv huv
    have hk := mul_le_mul_of_nonneg_left hh (show 0 ≤ (m:ℝ)/2 by positivity)
    simp only [level,he,inner_add_right,inner_smul_right,smul_eq_mul]
    rw [show 2/(m:ℝ) * (u*inner ℝ (T a.1) (x-point a) + v*inner ℝ (T a.1) (y-point a))
      = u*r x + v*r y by unfold r; ring]
    simp only [r,smul_eq_mul] at hk ⊢
    linear_combination hk
  simp only [he,inner_add_right,inner_smul_right,smul_eq_mul,le_refl]

theorem negative (a : Edge) (y : E) (h : inner ℝ (wallNormal a) (y - point a) < 0) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ ht : t ∈ Ioo (0:ℝ) (1/2), wall ⟨t,ht⟩ a y < 0 := by
  by_cases ha : a.2.val = 0
  · have hn : N a.1 = wallNormal a := by
      have hh : start a.1 = a := congrArg (Sigma.mk _) (Fin.ext ha.symm)
      exact (wall_start a.1).symm.trans (congrArg wallNormal hh)
    have hl := ((graph_limit (2/(m:ℝ)*inner ℝ (T a.1) (y-point a))).const_mul ((m:ℝ)/2)).const_add
      (inner ℝ (wallNormal a) (y-point a))
    rw [mul_zero,add_zero] at hl
    filter_upwards [hl.eventually (gt_mem_nhds h)] with t ht hδ
    rw [wall,ite_eq_left ha,level,hn]
    exact ht
  exact Eventually.of_forall fun t ht => by rw [wall,ite_eq_right ha]; exact h

theorem table : ∃ (δ : Radius) (Ω : Set E), Table Ω ∧ Convex ℝ Ω ∧
    ∀ a, Defining Ω (point a) (wall δ a) := by
  have he : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ i j, ∀ ht : t ∈ Ioo (0:ℝ) (1/2),
      i ≠ j → wall ⟨t,ht⟩ i (point j) < 0 := by
    apply eventually_all.mpr
    intro i
    apply eventually_all.mpr
    intro j
    by_cases hij : i = j
    · exact Eventually.of_forall fun _ _ h => (h hij).elim
    filter_upwards [negative i _ (support i j hij)] with t ht hδ _
    exact ht hδ
  obtain ⟨t,hδ,h₀,hs⟩ := ((eventually_mem_set.mpr (Ioo_mem_nhdsGT
    (by norm_num : (0:ℝ)<1/2))).and ((eventually_all.mpr fun i => negative i _ (origin i)).and he)).exists
  let δ : Radius := ⟨t,hδ⟩
  obtain ⟨Ω,ht,hc,hg⟩ := glue_finite point (wall δ) (wall_smooth δ) (convex δ)
    (fun i => h₀ i hδ) (fun i j => hs i j hδ)
  refine ⟨δ,Ω,ht,hc,fun a => ⟨(center_wall δ a).1,(contact δ).nonzero _,?_⟩⟩
  exact (hg a).mono fun _ h => ⟨(wall_smooth δ a).contDiffAt,h⟩

end MinkowskiBilliard.V3.Poly
