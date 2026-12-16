module

public import MinkowskiBilliardLean.ParametricSupport

/-! The envelope derivative recovers the original momentum along the actual, possibly tilted, normal field. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff
namespace MinkowskiBilliard

namespace Circular

open Real

variable {m : ℕ} {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {v : E m} {q : P → U m → E m}

open Shear

open Caps
variable {A : P → E m → U m}

def lift (v : E m) (H : E m → ℝ) (x : E m) := height v x * H (side v x)

theorem Deform.local_momentum (h : Deform v q) (ha : Coordinates v q A) :
    ∀ᶠ z in 𝓝 (0:P × U m), fderiv ℝ (lift v (profile v q A z.1))
      (normal v (q z.1) z.2) = form (q z.1) z.2 := by
  have hs : Tendsto (fun z : P × U m => (z.1,normal v (q z.1) z.2-v)) (𝓝 0) (𝓝 0) :=
    continuousAt_fst.tendsto.prodMk_nhds (by
      simpa only [sub_self] using h.tendsto_normal.sub_const v)
  filter_upwards [h.near,ha.left,hs.eventually ha.right] with z hz hl hr
  let n := normal v (q z.1) z.2
  let G := A z.1 ∘ side v
  have hn : height v n = 1 := (normal_eq hz.2.1).2
  have hg : G n = z.2 := by
    rw [show G n = A z.1 (side v n) from rfl,unit_slice hn]
    exact hl
  have hd : ContDiffAt ℝ ∞ G n := by
    have hh : ContDiffAt ℝ ∞ (A z.1) (side v n) := by rw [unit_slice hn]; exact slice_diff hr.1
    exact hh.comp n (coord_smooth _ (hn.trans_ne one_ne_zero))
  have hp : ContDiffAt ℝ ∞ (form (q z.1)) (G n) := by
    rw [hg]
    exact (innerSL ℝ (E := E m)).contDiff.contDiffAt.comp _ (slice_diff hz.1)
  have he : lift v (profile v q A z.1) =ᶠ[𝓝 n] fun x => form (q z.1) (G x) x :=
    ((height v).continuous.continuousAt.eventually_ne (hn.trans_ne one_ne_zero)).mono
      fun x hx => profile_on_cone h.unit _ _ hx
  have hh := ((hp.differentiableAt (by simp)).hasFDerivAt.comp n
    (hd.differentiableAt (by simp)).hasFDerivAt).clm_apply (hasFDerivAt_id (𝕜 := ℝ) n)
  ext a
  rw [(hh.congr_of_eventuallyEq he).fderiv]
  simp only [add_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.id_apply,comp_apply,id_eq,hg]
  rw [(normal_eq hz.2.1).1 _,add_zero]

theorem Deform.retain (h : Deform v q) (ha : Coordinates v q A) :
    ∀ᶠ p in 𝓝 (0:P), ∀ F : Gauge (m+1),
      (F : E m → ℝ) =ᶠ[𝓝 (normal v (q p) 0)] lift v (profile v q A p) →
      momentum F ∘ normal v (q p) =ᶠ[𝓝 0] form (q p) := by
  filter_upwards [slices (p := (0:P)) (x := (0:U m)) (h.local_momentum ha),
    slices (p := (0:P)) (x := (0:U m)) h.near] with p hp hp'
  intro F he
  have hn : ContinuousAt (normal v (q p)) 0 :=
    (slice_diff (h := fun p => normal v (q p)) hp'.self_of_nhds.2.2).continuousAt
  filter_upwards [hp,hn.eventually (eventually_eventually_nhds.mpr he)] with u hu hu'
  exact (EventuallyEq.fderiv_eq (𝕜 := ℝ) hu').trans hu

end Circular
end MinkowskiBilliard
