module

public import MinkowskiBilliardLean.NormModel

/-! Separation of central momenta up to sign implies independent actual velocities and both strict crossing signs. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff
namespace MinkowskiBilliard

namespace Circular

open Real

open Caps Shear Assembly

variable {m : ℕ} {F : Gauge (m+1)} {v : E m} {w n : U m → E m} {g : U m → U m}

variable {z : E m} {s : U m → E m}

theorem cov_inj : Injective (innerSL ℝ (E := E m)) := by
  intro x y he
  have ht : inner ℝ (x-y) (x-y) = 0 := by
    rw [← innerSL_apply_apply,map_sub (innerSL ℝ) x y,he,sub_self,zero_apply]
  exact sub_eq_zero.mp (inner_self_eq_zero.mp ht)

theorem momentum_neg (h : SmoothNorm F) (hv : v ≠ 0) : momentum F (-v) = -momentum F v := by
  have hd := (h.diff (neg_ne_zero.mpr hv)).hasFDerivAt.comp v (hasFDerivAt_id (𝕜 := ℝ) v).neg
  have he : (F : E m → ℝ) = (F : E m → ℝ) ∘ (-id) := by ext x; simp
  have hh := (hd.congr_of_eventuallyEq (EventuallyEq.of_eq he)).unique (h.diff hv).hasFDerivAt
  ext x
  have hx := DFunLike.congr_fun hh x
  simp only [ContinuousLinearMap.comp_apply,neg_apply,ContinuousLinearMap.id_apply,map_neg] at hx
  exact (neg_eq_iff_eq_neg.mp hx)

theorem Realized.zero (h : Realized F w v) : momentum F v = innerSL ℝ (w 0) := by
  obtain ⟨n,rfl,-,he⟩ := h
  exact he.eq_of_nhds

theorem Realized.first (h : Realized F w v) (a : U m) :
    fderiv ℝ (form w) 0 a v = 0 := by
  obtain ⟨n,rfl,hi,-⟩ := h
  exact (hi.near.self_of_nhds.2 _).mpr ⟨1,(one_smul ℝ _).symm⟩ a

theorem dual_crossing (hf : SmoothNorm F) (hv : v ≠ 0) (hz : z ≠ 0)
    (hw : Realized F w v) (hs : Realized F s z) (hne : w 0 ≠ s 0) :
    0 < inner ℝ (w 0 - s 0) v := by
  have hi : normalized F z ≠ normalized F v := by
    intro he
    have hh := congrArg (momentum F) he
    rw [hf.momentum_unit hz,hf.momentum_unit hv,hw.zero,hs.zero] at hh
    exact hne (cov_inj hh.symm)
  have h := hf.strict_support (hf.unit hz) (hf.unit hv) hi
  rw [hf.momentum_unit hz,hs.zero,normalized,map_smul,smul_eq_mul,inv_mul_lt_iff₀ (hf.pos hv),
    mul_one] at h
  rw [inner_sub_left,← innerSL_apply_apply,← hw.zero,hf.euler hv]
  exact sub_pos.mpr h

theorem actual_turn (hf : SmoothNorm F) (hv : v ≠ 0) (hz : z ≠ 0)
    (hw : Realized F w v) (hs : Realized F s z) (ha : Apart (w 0) (s 0)) :
    LinearIndependent ℝ ![v,z] := by
  refine linearIndependent_fin2.mpr ⟨hz,?_⟩
  intro t he
  change t • z = v at he
  have ht : t ≠ 0 := fun h => hv (by rw [← he,h,zero_smul])
  rcases ht.lt_or_gt with h|h
  · have hh := hf.homogeneous (neg_ne_zero.mpr hz) (neg_pos.mpr h)
    rw [neg_smul,smul_neg,neg_neg,he,momentum_neg hf hz,hw.zero,hs.zero,← map_neg] at hh
    exact ha.2 (cov_inj hh)
  have hh := hf.homogeneous hz h
  rw [he,hw.zero,hs.zero] at hh
  exact ha.1 (cov_inj hh)

theorem Realized.loss (hw : Realized F w v) (hg : Regular g) :
    Critical (fun u => inner ℝ v (w 0 - w (g u))) := by
  obtain ⟨n,hn,hi,-⟩ := hw.comp hg
  have he : (fun u => inner ℝ v (w 0 - w (g u))) =
      fun u => form w 0 v - form (w ∘ g) u v := by
    ext u; rw [real_inner_comm,inner_sub_left]; rfl
  rw [he]
  constructor
  · simp [form,hg.zero]
  · filter_upwards [hi.smooth] with x hx
    exact contDiffAt_const.sub (hx.clm_apply contDiffAt_const)
  have hh := ((hi.smooth.self_of_nhds.differentiableAt (by simp)).hasFDerivAt.clm_apply
    (hasFDerivAt_const v 0)).const_sub (form w 0 v)
  rw [hh.fderiv]
  ext u
  have hz := (hi.near.self_of_nhds.2 v).mpr ⟨1,by rw [one_smul,hn]⟩ u
  simp only [neg_apply,add_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.flip_apply,
    zero_apply,map_zero,hz,add_zero,neg_zero]

end Circular
end MinkowskiBilliard
