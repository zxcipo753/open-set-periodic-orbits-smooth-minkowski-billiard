module

public import MinkowskiBilliardLean.V3.StationaryCriterion
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! The second and third differentials of the perimeter as tests for the first
two derivatives of the triangular return. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff
namespace MinkowskiBilliard.V3.Triangle

section Calculus
variable {E Y Z : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]

def second (f : E → Y) := fderiv ℝ (fderiv ℝ f) 0

theorem second_comp {p : E → Y} {f : Y → Z} (h0 : p 0 = 0)
    (hp : ContDiffAt ℝ ∞ p 0) (hf : ContDiffAt ℝ ∞ f 0) (v w : E) :
    second (f ∘ p) v w = fderiv ℝ f 0 (second p v w) +
      second f (fderiv ℝ p 0 v) (fderiv ℝ p 0 w) := by
  have hf' : ContDiffAt ℝ ∞ f (p 0) := by rwa [h0]
  have hg : ContDiffAt ℝ ∞ (fderiv ℝ f) (p 0) := hf'.fderiv_right (by simp)
  have hh : ContDiffAt ℝ ∞ (fderiv ℝ p) 0 := hp.fderiv_right (by simp)
  have he : fderiv ℝ (f ∘ p) =ᶠ[𝓝 0] fun y => (fderiv ℝ f (p y)).comp (fderiv ℝ p y) := by
    filter_upwards [(hp.of_le (show (1:ℕ∞ω) ≤ ∞ by simp)).eventually (by simp),
      hp.continuousAt.eventually ((hf'.of_le (show (1:ℕ∞ω) ≤ ∞ by simp)).eventually (by simp))]
      with y h h'
    exact fderiv_comp _ (h'.differentiableAt (by simp)) (h.differentiableAt (by simp))
  have hd := ((hg.differentiableAt (by simp)).hasFDerivAt.comp 0
    (hp.differentiableAt (by simp)).hasFDerivAt).clm_comp
      (hh.differentiableAt (by simp)).hasFDerivAt
  rw [second,(hd.congr_of_eventuallyEq he).fderiv]
  simp only [comp_apply,h0]
  rfl

theorem vanish_two_iff {f : E → Y} : VanishThrough f 0 2 ↔
    f 0 = 0 ∧ fderiv ℝ f 0 = 0 ∧ second f = 0 := by
  constructor
  · intro h
    exact ⟨h.zero_apply,h.to_fderiv.zero_apply,h.to_fderiv.to_fderiv.zero_apply⟩
  rintro ⟨h0,h1,h2⟩
  apply VanishThrough.of_fderiv h0
  apply VanishThrough.of_fderiv h1
  intro j hj
  obtain rfl := Nat.eq_zero_of_le_zero hj
  exact (iteratedFDeriv_zero_eq_zero_iff _ _).mpr h2

end Calculus

variable {d : ℕ} {L : Three d → ℝ} {Z : Two d → U d}

def MaxKernel (L : Three d → ℝ) :=
  ∀ x y, ∃ z, second L (x,y,z) = 0

def CubicZero (L : Three d → ℝ) :=
  ∀ v w t, second L v = 0 → second L w = 0 → second L t = 0 →
    second (fderiv ℝ L) v w t = 0

structure MiddleGraph (L : Three d → ℝ) (Z : Two d → U d) : Prop where
  smooth : ContDiffAt ℝ ∞ L 0
  stationary : fderiv ℝ L 0 = 0
  base : Z 0 = 0
  regular : ContDiffAt ℝ ∞ Z 0
  mixed : (block L (middle d) (last d) 0).IsInvertible
  row_zero : VanishThrough (row (middle d) ∘ (fderiv ℝ L ∘ graph Z)) 0 2

namespace MiddleGraph
variable (h : MiddleGraph L Z)
include h

theorem restricted_smooth : ContDiffAt ℝ ∞ (fderiv ℝ L ∘ graph Z) 0 :=
  (show ContDiffAt ℝ ∞ (fderiv ℝ L) (graph Z 0) by
    rw [graph_base h.base]; exact h.smooth.fderiv_right (by simp)).comp 0 (graph_smooth h.regular)

theorem restricted_first (v : Two d) :
    fderiv ℝ (fderiv ℝ L ∘ graph Z) 0 v = second L (fderiv ℝ (graph Z) 0 v) := by
  have hs : ContDiffAt ℝ ∞ (fderiv ℝ L) (graph Z 0) := by
    rw [graph_base h.base]; exact h.smooth.fderiv_right (by simp)
  rw [fderiv_comp _ (hs.differentiableAt (by simp))
    ((graph_smooth h.regular).differentiableAt (by simp)),ContinuousLinearMap.comp_apply,
    graph_base h.base]
  rfl

theorem kernel (hk : MaxKernel L) (v : Three d)
    (hv : row (middle d) (second L v) = 0) : second L v = 0 := by
  obtain ⟨z,hz⟩ := hk v.1 v.2.1
  have he : v - (v.1,v.2.1,z) = last d (v.2.2-z) :=
    Prod.ext (sub_self _) (Prod.ext (sub_self _) rfl)
  have hh : block L (middle d) (last d) 0 (v.2.2-z) = 0 := by
    change row (middle d) (second L (last d (v.2.2-z))) = 0
    rw [← he,map_sub,hz,sub_zero,hv]
  have hz' := h.mixed.injective (hh.trans (map_zero _).symm)
  rw [← sub_eq_zero.mp hz'] at hz
  exact hz

theorem first_iff : VanishThrough (fderiv ℝ L ∘ graph Z) 0 1 ↔ MaxKernel L := by
  constructor
  · intro hv x y
    have hh := DFunLike.congr_fun hv.to_fderiv.zero_apply (x,y)
    rw [h.restricted_first,zero_apply] at hh
    have he := (hasFDerivAt_fst (𝕜 := ℝ) (p := (0 : Two d))).prodMk
      (hasFDerivAt_snd.prodMk (h.regular.differentiableAt (by simp)).hasFDerivAt)
    rw [show fderiv ℝ (graph Z) 0 = _ from he.fderiv] at hh
    exact ⟨fderiv ℝ Z 0 (x,y),hh⟩
  intro hk
  apply VanishThrough.of_fderiv (by rw [comp_apply,graph_base h.base,h.stationary])
  intro j hj
  obtain rfl := Nat.eq_zero_of_le_zero hj
  apply (iteratedFDeriv_zero_eq_zero_iff _ _).mpr
  apply ContinuousLinearMap.ext
  intro v
  rw [h.restricted_first,zero_apply]
  apply h.kernel hk
  rw [← h.restricted_first]
  have hh := (row (middle d)).hasFDerivAt.comp 0
    (h.restricted_smooth.differentiableAt (by simp)).hasFDerivAt
  exact DFunLike.congr_fun (hh.fderiv.symm.trans (h.row_zero.mono (show 1 ≤ 2 by decide)).to_fderiv.zero_apply) v

theorem tangent_iff (hk : MaxKernel L) (v : Three d) :
    second L v = 0 ↔ ∃ u, fderiv ℝ (graph Z) 0 u = v := by
  have hh (u) : second L (fderiv ℝ (graph Z) 0 u) = 0 := by
    rw [← h.restricted_first,(h.first_iff.mpr hk).to_fderiv.zero_apply,zero_apply]
  constructor
  · intro hv
    let u : Two d := (v.1,v.2.1)
    let w := fderiv ℝ (graph Z) 0 u
    have he := (hasFDerivAt_fst (𝕜 := ℝ) (p := (0 : Two d))).prodMk
      (hasFDerivAt_snd.prodMk (h.regular.differentiableAt (by simp)).hasFDerivAt)
    have hw : w - v = last d (w.2.2-v.2.2) := by
      unfold w
      rw [show fderiv ℝ (graph Z) 0 = _ from he.fderiv]
      exact Prod.ext (sub_self _) (Prod.ext (sub_self _) rfl)
    have hz : block L (middle d) (last d) 0 (w.2.2-v.2.2) = 0 := by
      change row (middle d) (second L (last d (w.2.2-v.2.2))) = 0
      rw [← hw,map_sub,show second L w = 0 from hh u,hv,sub_self,map_zero]
    have hn := h.mixed.injective (hz.trans (map_zero _).symm)
    exact ⟨u,sub_eq_zero.mp (hw.trans (by rw [hn,map_zero]))⟩
  rintro ⟨u,rfl⟩
  exact hh u

theorem covector_zero (hk : MaxKernel L) (f : Three d →L[ℝ] ℝ)
    (hm : row (middle d) f = 0) (hf : ∀ v, second L v = 0 → f v = 0) : f = 0 := by
  have he : f.comp (middle d) = 0 := (identify d).injective ((show identify d _ = 0 from hm).trans
    (map_zero _).symm)
  let M := (row (last d)).comp ((second L).comp (middle d))
  have hi : M.IsInvertible := by
    apply Caps.invertible _ rfl
    intro v hv
    have hz : (second L (middle d v)).comp (last d) = 0 :=
      (identify d).injective (hv.trans (map_zero _).symm)
    have hy : ∀ g : U d →L[ℝ] ℝ, g v = 0 := by
      intro g
      obtain ⟨u,hu⟩ := h.mixed.surjective (identify d g)
      have hg : (second L (last d u)).comp (middle d) = g := (identify d).injective hu
      rw [← hg,ContinuousLinearMap.comp_apply,second,h.smooth.isSymmSndFDerivAt (by simp) _ _]
      exact DFunLike.congr_fun hz u
    exact funext fun i => hy (ContinuousLinearMap.proj i)
  apply ContinuousLinearMap.ext
  intro t
  have hs : ((row (middle d)).comp ((second L).comp (middle d))).IsInvertible := by
    apply Caps.invertible _ rfl
    intro v hv
    have ht := h.kernel hk (middle d v) hv
    have hu : M v = 0 := by change row (last d) (second L (middle d v)) = 0; rw [ht,map_zero]
    exact hi.injective (hu.trans (map_zero _).symm)
  obtain ⟨u,hu⟩ := hs.surjective (row (middle d) (second L t))
  have h₂ : second L (t - middle d u) = 0 := by
    apply h.kernel hk
    rw [map_sub,map_sub]; exact sub_eq_zero.mpr hu.symm
  have ht := hf _ h₂
  rw [map_sub,show f (middle d u) = 0 from DFunLike.congr_fun he u,sub_zero] at ht
  exact ht

theorem restricted_second (v w t : Two d) (hk : MaxKernel L) :
    second (fderiv ℝ L ∘ graph Z) v w (fderiv ℝ (graph Z) 0 t) =
    second (fderiv ℝ L) (fderiv ℝ (graph Z) 0 v) (fderiv ℝ (graph Z) 0 w)
      (fderiv ℝ (graph Z) 0 t) := by
  have ht := (h.tangent_iff hk _).mpr ⟨t,rfl⟩
  rw [second_comp (graph_base h.base) (graph_smooth h.regular)
    (h.smooth.fderiv_right (by simp)),add_apply,h.smooth.isSymmSndFDerivAt (by simp) _ _,
    show fderiv ℝ (fderiv ℝ L) 0 _ = 0 from ht,zero_apply,zero_add]

theorem second_iff :
    VanishThrough (fderiv ℝ L ∘ graph Z) 0 2 ↔ MaxKernel L ∧ CubicZero L := by
  constructor
  · intro hv
    have hk := h.first_iff.mp (hv.mono (by decide))
    refine ⟨hk,fun v w t hv' hw ht => ?_⟩
    obtain ⟨v,rfl⟩ := (h.tangent_iff hk _).mp hv'
    obtain ⟨w,rfl⟩ := (h.tangent_iff hk _).mp hw
    obtain ⟨t,rfl⟩ := (h.tangent_iff hk _).mp ht
    rw [← h.restricted_second v w t hk,(vanish_two_iff.mp hv).2.2]
    rfl
  rintro ⟨hk,hc⟩
  have hv := h.first_iff.mpr hk
  apply vanish_two_iff.mpr
  refine ⟨hv.zero_apply,hv.to_fderiv.zero_apply,?_⟩
  apply ContinuousLinearMap.ext
  intro v
  apply ContinuousLinearMap.ext
  intro w
  apply h.covector_zero hk
  · have hh := DFunLike.congr_fun (DFunLike.congr_fun (vanish_two_iff.mp h.row_zero).2.2 v) w
    have hr : second (⇑(row (middle d))) = 0 := by
      unfold second
      rw [show fderiv ℝ (⇑(row (middle d))) = fun _ => row (middle d) from
        funext fun _ => (row (middle d)).hasFDerivAt.fderiv,fderiv_const_apply]
    rw [second_comp hv.zero_apply h.restricted_smooth (row (middle d)).contDiff.contDiffAt,
      hr,zero_apply,zero_apply,add_zero,ContinuousLinearMap.fderiv] at hh
    exact hh
  intro t ht
  obtain ⟨t,rfl⟩ := (h.tangent_iff hk _).mp ht
  rw [h.restricted_second _ _ _ hk]
  exact hc _ _ _ ((h.tangent_iff hk _).mpr ⟨v,rfl⟩)
    ((h.tangent_iff hk _).mpr ⟨w,rfl⟩) ((h.tangent_iff hk _).mpr ⟨t,rfl⟩)

end MiddleGraph
end MinkowskiBilliard.V3.Triangle
