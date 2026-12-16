module

public import MinkowskiBilliardLean.BlockLevel

/-! The full collection of contact planes and the finite assembly data in all dimensions at least three. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff
namespace MinkowskiBilliard

namespace Blocks

open Rank
variable [rk : Rank]



theorem center_wall (a : Edge) :
    wall a (point a) = 0 ∧ fderiv ℝ (wall a) (point a) = innerSL ℝ (wallNormal a) := by
  rcases a with ⟨b,⟨_|k,hk⟩⟩
  · change wall (start b) (point (start b)) = 0 ∧
      fderiv ℝ (wall (start b)) (point (start b)) = innerSL ℝ (wallNormal (start b))
    rw [wall_start]
    simpa [shift,rate,height,arg] using (wall_start_locus b).self_of_nhds 0
  simpa using wall_flat_locus ⟨b,⟨k+1,hk⟩⟩ (Nat.succ_ne_zero k) 0

theorem contact : ContactData step point wall := by
  refine reference.contact wall (fun a => Eventually.of_forall fun _ => (wall_smooth a).contDiffAt)
    (fun a => (center_wall a).1) ?_ ?_
  · intro i
    rw [(center_wall _).2]
    exact (crossing i).1
  intro i
  rw [(center_wall _).2]
  exact (crossing i).2

theorem on_walls : Assembly.OnWalls step (Assembly.pull label patch) place free wall := by
  constructor
  · simp only [place_zero]
    exact contact
  apply eventually_all.mpr
  intro a
  suffices hh : ∀ᶠ x in 𝓝 (0:Param), ∀ z : free a,
      wall a (place a x + z.val) = 0 ∧
      ∃ c : ℝ, innerSL ℝ (jump a x) = c • fderiv ℝ (wall a) (place a x + z.val) by
    filter_upwards [hh] with x hx
    exact ⟨(place_smooth a).contDiffAt,fun z => by rw [jump_apply]; exact hx z⟩
  by_cases ha : a.2.val = 0
  · obtain ⟨b,rfl⟩ : ∃ b, a = start b := by
      rcases a with ⟨b,k⟩
      exact ⟨b,congrArg (fun j => (⟨b,j⟩ : Edge)) (Fin.ext ha)⟩
    have hr : Tendsto (rate b) (𝓝 0) (𝓝 0) := by
      simpa [rate] using ((rate_smooth b).continuous.tendsto 0)
    filter_upwards [hr.eventually (wall_start_locus b)] with x hx
    intro z
    rw [place_start]
    exact ⟨(hx z).1,amp b x,by rw [jump_start,(hx z).2,map_smul]⟩
  apply Eventually.of_forall
  intro x z
  obtain ⟨c,hc⟩ := flat_jump a ha x
  obtain ⟨hz,hd⟩ := wall_flat_locus a ha z
  rw [place_flat a ha]
  exact ⟨hz,c,by rw [hc,hd,map_smul]⟩

theorem assembly : Assembly.Data step label velocity patch place free wall := by
  refine ⟨labels,cycle,patch_dual,on_walls,card_param,dimension,?_,2*(m:ℝ),
    Eventually.of_forall constant⟩
  intro a
  rw [place_zero,place_zero]
  exact ⟨_,(data (key a)).pos,chord a⟩

end Blocks
end MinkowskiBilliard
