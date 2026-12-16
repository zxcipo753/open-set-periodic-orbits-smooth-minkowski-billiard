module

public import MinkowskiBilliardLean.SmoothSelection

/-! Immersed momentum charts and their central normals are retained under regular changes of the tuple. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff
namespace MinkowskiBilliard

namespace Circular

open Real

open Caps Shear Assembly

variable {m : ℕ} {F : Gauge (m+1)} {v : E m} {w n : U m → E m} {g : U m → U m}

def Realized (F : Gauge (m+1)) (w : U m → E m) (v : E m) : Prop :=
  ∃ n, n 0 = v ∧ Immersed w n ∧ momentum F ∘ n =ᶠ[𝓝 0] form w

theorem Immersed.reparam (h : Immersed w n) (hg : Regular g) :
    Immersed (w ∘ g) (n ∘ g) := by
  have hi := Caps.invertible (fderiv ℝ g 0) rfl hg.ker
  have hh : ∀ᶠ a in 𝓝 0, ContDiffAt ℝ ∞ (form w) (g a) ∧
      ContDiffAt ℝ ∞ g a ∧ (fderiv ℝ g a).IsInvertible :=
    (hg.limit.eventually h.smooth).and (hg.smooth.and
      ((hg.smooth.self_of_nhds.fderiv_right (by simp : (∞:ℕ∞ω)+1 ≤ ∞)).continuousAt.eventually
        hi.eventually_nhds))
  have he : form (w ∘ g) = form w ∘ g := rfl
  refine ⟨hh.mono fun a ha => ha.1.comp _ ha.2.1,?_,?_⟩
  · intro a ha
    rw [he,fderiv_comp _ (hh.self_of_nhds.1.differentiableAt (by simp)) hg.diff,hg.zero,
      ContinuousLinearMap.comp_apply] at ha
    exact hg.ker _ (h.rank _ ha)
  filter_upwards [hh,hg.limit.eventually h.near] with u hu hn
  refine ⟨hn.1.comp _ hu.2.1,?_⟩
  intro y
  rw [he,fderiv_comp _ (hu.1.differentiableAt (by simp)) (hu.2.1.differentiableAt (by simp)),
    comp_apply,← hn.2]
  constructor
  · intro hy a
    obtain ⟨z,rfl⟩ := hu.2.2.surjective a
    exact hy z
  exact fun hy a => hy _

theorem Realized.comp (h : Realized F w v) (hg : Regular g) : Realized F (w ∘ g) v := by
  obtain ⟨n,hn,hi,hm⟩ := h
  exact ⟨n ∘ g,by simp [hg.zero,hn],hi.reparam hg,hg.limit.eventually hm⟩

theorem Realized.critical (h : Realized F w v) (hd : DifferentiableAt ℝ w 0) (a : U m) : inner ℝ (fderiv ℝ w 0 a) v = 0 := by
  obtain ⟨n,hn,hi,-⟩ := h
  have hh := (hi.near.self_of_nhds.2 v).mpr ⟨1,by rw [one_smul,hn]⟩ a
  rw [form_deriv hd,innerSL_apply_apply] at hh
  exact hh

theorem round_realized (hs : ∀ᶠ u in 𝓝 0, ContDiffAt ℝ ∞ w u)
    (hv : w 0 = v) (hn : ∀ᶠ u in 𝓝 0, ‖w u‖ = 1)
    (hk : ∀ y : E m, height v y = 0 → (∀ a, inner ℝ (fderiv ℝ w 0 a) y = 0) → y = 0)
    (hf : (F : E m → ℝ) =ᶠ[𝓝 v] fun x => ‖x‖) : Realized F w v := by
  let q : ℝ → U m → E m := fun _ => w
  have h : Deform v q := ⟨(continuousAt_snd.eventually hs).mono fun _ hu =>
    hu.comp _ contDiffAt_snd,hv,hn,hk⟩
  obtain ⟨A,ha⟩ := h.coordinates
  refine ⟨normal v w,h.normal_zero,h.immersed.self_of_nhds,
    (h.retain ha).self_of_nhds F ?_⟩
  rw [h.normal_zero]
  have hh : 0 < height v v := (unit_height h.unit).symm ▸ one_pos
  have ht : Tendsto (side v) (𝓝 v) (𝓝 0) := by
    simpa only [side_center h.unit] using
      (show ContinuousAt (side v) v from (coord_smooth _ hh.ne').continuousAt).tendsto
  filter_upwards [hf,ht.eventually (h.profile_round ha),
    (height v).continuous.continuousAt.eventually (lt_mem_nhds hh)] with x hx he hp
  rw [hx,lift,he,norm_from_side h.unit hp.ne',abs_of_pos hp]

end Circular
end MinkowskiBilliard
