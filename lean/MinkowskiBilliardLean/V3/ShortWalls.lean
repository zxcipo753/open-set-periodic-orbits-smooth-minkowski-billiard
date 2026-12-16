module

public import MinkowskiBilliardLean.V3.ShortAction
public import MinkowskiBilliardLean.V3.ShortSupports
public import MinkowskiBilliardLean.SwitchGraph
public import MinkowskiBilliardLean.ConvexGluing

/-! Convex switch cylinders with a common variable cutoff radius. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff
namespace MinkowskiBilliard.V3.Poly

open Blocks (Rank K J Node E next m_ge mpos active active_self active_next active_other
  different axis e embed Triple Row embed_diff embed_inner Frac)
open Blocks.Rank
variable [rk : Rank]

open Smoothing

abbrev Radius := Ioo (0:ℝ) (1/2)
variable (δ : Radius)

def level (b : Node) (y : E) :=
  inner ℝ (N b) y + (m:ℝ)/2 * Smoothing.graph δ.val (2/(m:ℝ)*inner ℝ (T b) y)

theorem level_smooth (b : Node) : ContDiff ℝ ∞ (level δ b) := by
  have hg := graph_smooth δ.property
  exact (innerSL ℝ (N b)).contDiff.add (contDiff_const.mul
    (hg.comp (contDiff_const.mul (innerSL ℝ (T b)).contDiff)))

theorem level_diff (b : Node) (y : E) :
    HasFDerivAt (level δ b)
      (innerSL ℝ (N b + rise δ.val (2/(m:ℝ)*inner ℝ (T b) y) • T b)) y := by
  have hm : (m:ℝ) ≠ 0 := by exact_mod_cast mpos.ne'
  let L := (2/(m:ℝ)) • innerSL ℝ (T b)
  have hg := (graph_deriv δ.property (L y)).comp_hasFDerivAt y L.hasFDerivAt
  have hd := (innerSL ℝ (N b)).hasFDerivAt.add (hg.const_smul ((m:ℝ)/2))
  have he : innerSL ℝ (N b) + ((m:ℝ)/2) • (rise δ.val (L y) • L) =
      innerSL ℝ (N b + rise δ.val (L y) • T b) := by
    rw [map_add,map_smul]
    congr 1
    rw [smul_comm,show ((m:ℝ)/2) • L = innerSL ℝ (T b) by
      unfold L; rw [smul_smul,show (m:ℝ)/2*(2/(m:ℝ)) = 1 by field_simp,one_smul]]
  rw [he] at hd
  exact hd

theorem level_contact (b : Node) :
    ∀ᶠ r in 𝓝 (0:ℝ), ∀ z : E, inner ℝ (N b) z = 0 → inner ℝ (T b) z = 0 →
      level δ b (shift b r + z) = 0 ∧
      HasFDerivAt (level δ b) (innerSL ℝ (N b + r • T b)) (shift b r + z) := by
  filter_upwards [graph_local δ.property] with r hr
  intro z hn ht
  have hm : (m:ℝ) ≠ 0 := by exact_mod_cast mpos.ne'
  have he : 2/(m:ℝ) * inner ℝ (T b) (shift b r + z) = (1+r)^2-1 := by
    rw [inner_add_right,ht,add_zero,(shift_projections _ _).2,arg]
    field_simp
  constructor
  · rw [level,he,hr.2,inner_add_right,hn,(shift_projections _ _).1,height]
    ring
  have hd := level_diff δ b (shift b r + z)
  rwa [he,hr.1] at hd

def wall (a : Edge) : E → ℝ :=
  if a.2.val = 0 then fun y => level δ a.1 (y-point a)
  else fun y => inner ℝ (wallNormal a) (y-point a)

theorem wall_smooth (a : Edge) : ContDiff ℝ ∞ (wall δ a) := by
  have hl := level_smooth δ a.1
  unfold wall
  split
  · exact hl.comp (contDiff_id.sub contDiff_const)
  · exact (innerSL ℝ (wallNormal a)).contDiff.comp (contDiff_id.sub contDiff_const)

theorem wall_start_locus (b : Node) :
    ∀ᶠ r in 𝓝 (0:ℝ), ∀ z : free (start b),
      wall δ (start b) (point (start b) + shift b r + z.val) = 0 ∧
      fderiv ℝ (wall δ (start b)) (point (start b) + shift b r + z.val) =
        innerSL ℝ (N b + r • T b) := by
  filter_upwards [level_contact δ b] with r hr
  intro z
  obtain ⟨hn,ht⟩ := free_start b z.property
  obtain ⟨hz,hd⟩ := hr _ hn ht
  let y := point (start b) + shift b r + z.val
  have he : y - point (start b) = shift b r + z.val := by unfold y; abel
  rw [← he] at hz hd
  rw [wall,ite_eq_left (show (start b).2.val = 0 from rfl)]
  exact ⟨hz,(hd.comp y ((hasFDerivAt_id y).sub_const (point (start b)))).fderiv⟩

theorem wall_flat_locus (a : Edge) (ha : a.2.val ≠ 0) (z : free a) :
    wall δ a (point a + z.val) = 0 ∧
    fderiv ℝ (wall δ a) (point a + z.val) = innerSL ℝ (wallNormal a) := by
  rw [wall,ite_eq_right ha]
  refine ⟨?_,((innerSL ℝ (wallNormal a)).hasFDerivAt.comp _ ((hasFDerivAt_id
    (point a + z.val)).sub_const (point a))).fderiv⟩
  rw [add_sub_cancel_left]
  exact free_flat _ ha z.property

theorem center_wall (a : Edge) :
    wall δ a (point a) = 0 ∧ fderiv ℝ (wall δ a) (point a) = innerSL ℝ (wallNormal a) := by
  rcases a with ⟨b,⟨_|k,hk⟩⟩
  · change wall δ (start b) (point (start b)) = 0 ∧
      fderiv ℝ (wall δ (start b)) (point (start b)) = innerSL ℝ (wallNormal (start b))
    rw [wall_start]
    simpa [shift,rate,height,arg] using (wall_start_locus δ b).self_of_nhds 0
  simpa using wall_flat_locus δ ⟨b,⟨k+1,hk⟩⟩ (Nat.succ_ne_zero k) 0

end MinkowskiBilliard.V3.Poly
