module

public import MinkowskiBilliardLean.SwitchRank

/-! Translated switch cylinders and flat walls. Their gradients at the reference contacts give the strict incoming and outgoing signs. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff
namespace MinkowskiBilliard

namespace Circular

open Real

variable {m : ℕ} {F : Gauge (m+1)} {p : Control} {H : Repair m}
  {i : K m} {b : Bool} {a c : Pair} {g : U m → U m}

namespace Paths

variable (D : Paths m) {n : ℕ}


variable (Q : D.Edge → E m)

def wall (a : D.Edge) : E m → ℝ :=
  if a.2.val = 0 then fun y => level a.1 (y-Q a)
  else fun y => inner ℝ (D.normalAt a) (y-Q a)

theorem wall_smooth (a : D.Edge) : ∀ᶠ y in 𝓝 (Q a), ContDiffAt ℝ ∞ (D.wall Q a) y := by
  have ht : Tendsto (fun y => y - Q a) (𝓝 (Q a)) (𝓝 0) := by
    simpa using! (continuous_id.sub (continuous_const (y := Q a))).tendsto (Q a)
  filter_upwards [ht.eventually (level_smooth a.1)] with y hy
  unfold wall
  split
  · exact hy.comp y (contDiffAt_id.sub contDiffAt_const)
  exact (innerSL ℝ (D.normalAt a)).contDiff.contDiffAt.comp y (contDiffAt_id.sub contDiffAt_const)

theorem wall_start_locus (j : J m) :
    ∀ᶠ r in 𝓝 (0:ℝ), ∀ z : D.free (D.start j),
      D.wall Q (D.start j) (Q (D.start j) + shift j r + z.val) = 0 ∧
      fderiv ℝ (D.wall Q (D.start j)) (Q (D.start j) + shift j r + z.val) =
        innerSL ℝ (con j r) := by
  filter_upwards [level_contact j] with r hr
  intro z
  obtain ⟨hn,ht⟩ := D.free_start j z.property
  obtain ⟨hz,hd⟩ := hr _ hn ht
  let y := Q (D.start j) + shift j r + z.val
  have he : y - Q (D.start j) = shift j r + z.val := by unfold y; abel
  rw [← he] at hz hd
  rw [wall,ite_eq_left (show (D.start j).2.val = 0 from rfl)]
  exact ⟨hz,(hd.comp y ((hasFDerivAt_id y).sub_const (Q (D.start j)))).fderiv⟩

theorem wall_flat_locus (a : D.Edge) (ha : a.2.val ≠ 0) (z : D.free a) :
    D.wall Q a (Q a + z.val) = 0 ∧
    fderiv ℝ (D.wall Q a) (Q a + z.val) = innerSL ℝ (D.normalAt a) := by
  rw [wall,ite_eq_right ha]
  refine ⟨?_,((innerSL ℝ (D.normalAt a)).hasFDerivAt.comp _ ((hasFDerivAt_id
    (Q a + z.val)).sub_const (Q a))).fderiv⟩
  rw [add_sub_cancel_left]
  exact D.free_flat _ ha z.property

theorem center_wall (a : D.Edge) :
    D.wall Q a (Q a) = 0 ∧ fderiv ℝ (D.wall Q a) (Q a) = innerSL ℝ (D.normalAt a) := by
  rcases a with ⟨j,⟨_|k,hk⟩⟩
  · change D.wall Q (D.start j) (Q (D.start j)) = 0 ∧
      fderiv ℝ (D.wall Q (D.start j)) (Q (D.start j)) = innerSL ℝ (D.normalAt (D.start j))
    rw [switch_normal]
    simpa using (D.wall_start_locus Q j).self_of_nhds 0
  simpa using D.wall_flat_locus Q ⟨j,⟨k+1,hk⟩⟩ (Nat.succ_ne_zero k) 0

variable {D : Paths m} {Q : D.Edge → E m} {L : D.Edge → ℝ}

theorem Sound.contact (h : D.Sound p n) (hb : D.Balanced L Q) (hm : Model F p H) :
    ContactData D.step Q (D.wall Q) := by
  refine hb.ref.contact (D.wall Q) (D.wall_smooth Q) (fun a => (D.center_wall Q a).1) ?_ ?_
  · intro a
    rw [(D.center_wall Q a).2]
    exact (h.signs hm a).2
  intro a
  rw [(D.center_wall Q _).2,innerSL_apply_apply]
  simpa only [prev,Equiv.symm_apply_apply] using (h.signs hm (D.step a)).1

end Paths

end Circular
end MinkowskiBilliard
