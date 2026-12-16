module

public import MinkowskiBilliardLean.SphericalTarget

/-! Local changes of tuple with injective differential, including the inverse of the target change. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff
namespace MinkowskiBilliard

namespace Circular

open Real

variable {m : ℕ}


structure Regular (g : U m → U m) : Prop where
  zero : g 0 = 0
  smooth : ∀ᶠ u in 𝓝 (0:U m), ContDiffAt ℝ ∞ g u
  ker : ∀ x, fderiv ℝ g 0 x = 0 → x = 0

variable {g h : U m → U m}

theorem Regular.limit (hg : Regular g) : Tendsto g (𝓝 0) (𝓝 0) := by
  simpa only [hg.zero] using hg.smooth.self_of_nhds.continuousAt.tendsto

theorem Regular.diff (hg : Regular g) : DifferentiableAt ℝ g 0 :=
  hg.smooth.self_of_nhds.differentiableAt (by simp)

theorem Regular.comp (hg : Regular g) (hh : Regular h) : Regular (g ∘ h) := by
  refine ⟨by simp [hh.zero,hg.zero],?_,?_⟩
  · filter_upwards [hh.smooth,hh.limit.eventually hg.smooth] with u hu hv
    exact hv.comp _ hu
  intro x hx
  rw [fderiv_comp _ (by rw [hh.zero]; exact hg.diff) hh.diff,hh.zero,
    ContinuousLinearMap.comp_apply] at hx
  exact hh.ker _ (hg.ker _ hx)

theorem reg_id : Regular (id : U m → U m) := by
  exact ⟨rfl,Eventually.of_forall fun _ => contDiffAt_id,by simp⟩

theorem Regular.surj (hg : Regular g) : Surjective (fderiv ℝ g 0) := by
  obtain ⟨e,he⟩ := Caps.invertible (fderiv ℝ g 0) rfl hg.ker
  rw [← he]
  exact e.surjective

theorem Regular.inverse (hg : Regular g) :
    ∃ h, Regular h ∧ (∀ᶠ x in 𝓝 0, h (g x) = x) ∧ (∀ᶠ x in 𝓝 0, g (h x) = x) := by
  obtain ⟨h,h₀,hl,hr⟩ := Caps.inverse_germ hg.zero hg.smooth rfl hg.ker
  have he : g ∘ h =ᶠ[𝓝 0] id := hr.mono fun _ hx => hx.2
  refine ⟨h,⟨h₀,hr.mono fun _ hx => hx.1,?_⟩,hl,he⟩
  intro x hx
  have hh := he.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp _ (by rw [h₀]; exact hg.diff)
    (hr.self_of_nhds.1.differentiableAt (by simp))] at hh
  have hy := DFunLike.congr_fun hh x
  simpa [hx] using hy.symm

theorem adjust_regular (i : K m) {a : U m → ℝ} (hs : ∀ᶠ x in 𝓝 0, ContDiffAt ℝ ∞ a x)
    (ha : a 0 ≠ 0) : Regular (adjust i a) := by
  have hg : ∀ᶠ u in 𝓝 (0:U m), ContDiffAt ℝ ∞ (adjust i a) u :=
    hs.mono fun _ hx => smooth_dilate i hx contDiffAt_id
  refine ⟨adjust_zero _ _,hg,?_⟩
  intro x hx
  ext j
  let L : U m →L[ℝ] ℝ := ContinuousLinearMap.proj j
  have he : fderiv ℝ (L ∘ adjust i a) 0 x = 0 := by
    rw [fderiv_comp _ L.differentiableAt (hg.self_of_nhds.differentiableAt (by simp)),
      ContinuousLinearMap.comp_apply,hx,map_zero]
  by_cases h : j = i
  · have heq : L ∘ adjust i a = fun y => a y * L y := by
      ext y
      change dilate i (a y) y j = a y * y j
      rw [h,dilate_self]
    rw [heq,((hs.self_of_nhds.differentiableAt (by simp)).hasFDerivAt.fun_mul
      L.hasFDerivAt).fderiv,map_zero,zero_smul,add_zero,smul_apply,smul_eq_mul] at he
    exact (mul_eq_zero.mp he).resolve_left ha
  have heq : L ∘ adjust i a = L := funext fun y => dilate_other h _ y
  rw [heq,L.hasFDerivAt.fderiv] at he
  exact he

theorem target_regular (i : K m) (b : Bool) : Regular (target i b) :=
  adjust_regular i ((scale_near i b).mono fun _ h => h.1) (scale_pos i b).ne'

end Circular
end MinkowskiBilliard
