module

public import MinkowskiBilliardLean.InverseNormal

/-! The support value is stationary in the momentum parameter. A positive quadratic term in the redundant coordinate makes the chart strictly convex. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff
namespace MinkowskiBilliard

namespace Caps
open Real Smoothing

variable {d : ℕ} {x v : V d} {f g : V d → ℝ}

open Shear

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  {p : P → V d →L[ℝ] ℝ} {n : P → V d}


variable {A : V d → P}

def support (v : V d) (p : P → V d →L[ℝ] ℝ) (A : V d → P) (y : V d) :=
  p (A y) (v + base v y) + height v y * height v y * (2:ℝ)⁻¹

omit [FiniteDimensional ℝ P] in
theorem Dual.support_smooth (h : Dual v p) (ha : Inverse v n A) :
    ∀ᶠ y in 𝓝 0, ContDiffAt ℝ ∞ (support v p A) y := by
  filter_upwards [ha.right,ha.limit.eventually h.smooth] with y hy hp
  exact ((hp.comp y hy.1).clm_apply (contDiffAt_const.add (base v).contDiff.contDiffAt)).add
    (((height v).contDiff.contDiffAt.mul (height v).contDiff.contDiffAt).mul contDiffAt_const)

omit [FiniteDimensional ℝ P] in
theorem Dual.support_deriv (h : Dual v p) (hn : Normal v p n) (ha : Inverse v n A) :
    ∀ᶠ y in 𝓝 0, ∀ z, fderiv ℝ (support v p A) y z =
      p (A y) (base v z) + height v y * height v z := by
  filter_upwards [ha.right,ha.limit.eventually h.smooth,ha.limit.eventually hn.near] with y hy hp hm
  intro z
  have hd := (hp.differentiableAt (by simp)).hasFDerivAt.comp y
    (hy.1.differentiableAt (by simp)).hasFDerivAt
  have df := hd.clm_apply ((base v).hasFDerivAt.const_add v)
  have dl := ((height v).hasFDerivAt.mul (height v).hasFDerivAt (x := y)).mul_const (2:ℝ)⁻¹
  have hh : HasFDerivAt (support v p A) _ y := df.add dl
  have hd₀ : fderiv ℝ p (A y) (fderiv ℝ A y z) (v+base v y) = 0 :=
    (hm.2.2 _).mpr ⟨1,by rw [one_smul,hy.2]⟩ _
  rw [hh.fderiv]
  simp only [add_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.flip_apply,
    smul_apply,smul_eq_mul,comp_apply,hd₀]
  ring

omit [FiniteDimensional ℝ P] in
theorem Dual.support_hessian (h : Dual v p) (hn : Normal v p n) (ha : Inverse v n A)
    (z : V d) : hessianDiag (support v p A) 0 z =
      fderiv ℝ p 0 (fderiv ℝ A 0 z) (base v z) + (height v z)^2 := by
  have hd : HasFDerivAt p (fderiv ℝ p 0) (A 0) := by
    rw [ha.zero]
    exact (h.smooth.self_of_nhds.differentiableAt (by simp)).hasFDerivAt
  have dp := hd.comp 0 (ha.right.self_of_nhds.1.differentiableAt (by simp)).hasFDerivAt
  have dl := (dp.clm_apply (hasFDerivAt_const (base v z) 0)).add
    ((height v).hasFDerivAt.mul_const (height v z))
  have dg := ((h.support_smooth ha).self_of_nhds.fderiv_right
    (by simp : (1:ℕ∞ω)+1 ≤ ∞)).differentiableAt one_ne_zero
  have eq := DFunLike.congr_fun ((dg.hasFDerivAt.clm_apply (hasFDerivAt_const z 0)).unique
    (dl.congr_of_eventuallyEq ((h.support_deriv hn ha).mono fun _ hy => hy z))) z
  simpa only [hessianDiag,add_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.flip_apply,
    zero_apply,map_zero,zero_add,smul_apply,smul_eq_mul,sq] using eq

omit [FiniteDimensional ℝ P] in
theorem Dual.local_support (h : Dual v p) (hn : Normal v p n) (ha : Inverse v n A) :
    Local (support v p A) := by
  refine ⟨stable_hessian (h.support_smooth ha) ?_,?_,?_⟩
  · intro z hz
    rw [h.support_hessian hn ha]
    by_cases he : fderiv ℝ A 0 z = 0
    · have hb := ha.deriv hn z
      rw [he,map_zero] at hb
      rw [he,map_zero,zero_apply,zero_add]
      exact sq_pos_of_ne_zero (fun hl => hz (separate v z hl hb.symm))
    rw [← ha.deriv hn z]
    exact add_pos_of_pos_of_nonneg (h.positive hn he) (sq_nonneg _)
  · simp [support,ha.zero,h.center,unit_height h.unit]
  · ext z
    rw [(h.support_deriv hn ha).self_of_nhds,ha.zero,h.center,height_base h.unit,map_zero,
      zero_mul,add_zero,zero_apply]

end Caps
end MinkowskiBilliard
