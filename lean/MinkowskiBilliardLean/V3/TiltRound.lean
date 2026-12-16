module

public import MinkowskiBilliardLean.V3.TiltSystem

/-! Euclidean Hessian and the derivative of the Hessian on a transverse vector. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff RealInnerProductSpace
namespace MinkowskiBilliard.V3.Triangle.Tilt

variable {d : ℕ}

variable {G : Gauge d} (hG : SmoothNorm G) (he : (G : V d → ℝ) = norm)
include hG he

theorem round_matrix {x : V d} (hx : x ≠ 0) (u : V d) :
    G x • H G x u + momentum G x u • momentum G x = innerSL ℝ u := by
  apply ContinuousLinearMap.ext
  intro w
  have hh : (fun y => G y * momentum G y w) =ᶠ[𝓝 x] fun y => ⟪w,y⟫ := by
    filter_upwards [eventually_ne_nhds hx] with y hy
    rw [he,Equilateral.momentum_norm he hy,real_inner_comm]
  have hd := (hG.diff hx).hasFDerivAt.mul ((hG.momentum_diff hx).hasFDerivAt.clm_apply
    (hasFDerivAt_const w x))
  have h := DFunLike.congr_fun (hd.unique
    ((innerSL ℝ w).hasFDerivAt.congr_of_eventuallyEq hh)) u
  change G x * (momentum G x 0 + H G x u w) + momentum G x w * momentum G x u = ⟪w,u⟫ at h
  rw [map_zero,zero_add,mul_comm (momentum G x w),real_inner_comm] at h
  exact h

theorem round_eval {x : V d} (hx : ‖x‖ = 1) (u w : V d) :
    H G x u w = ⟪u,w⟫ - ⟪x,u⟫ * ⟪x,w⟫ := by
  have h := DFunLike.congr_fun (round_matrix hG he (norm_ne_zero_iff.mp
    (show ‖x‖ ≠ 0 by rw [hx]; norm_num)) u) w
  rw [add_apply,smul_apply,smul_eq_mul,smul_apply,smul_eq_mul,
    show G x = 1 by rw [he,hx],one_mul,round_unit he hx,round_unit he hx,innerSL_apply_apply] at h
  exact eq_sub_of_add_eq h

theorem round_rate {x v : V d} (hx : ‖x‖ = 1) (hv : ‖v‖ = 1) (ht : ⟪x,v⟫ = 0) :
    fderiv ℝ (H G) x v v = -momentum G x := by
  let γ : ℝ → V d := fun t => x + t • v
  have hγ : HasDerivAt γ v 0 := by simpa only [one_smul] using! ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add x
  have h0 : γ 0 = x := by simp [γ]
  have hne : γ 0 ≠ 0 := by rw [h0]; exact norm_ne_zero_iff.mp (by rw [hx];norm_num)
  have hg := (hG.diff hne).hasFDerivAt.comp_hasDerivAt 0 hγ
  have hp := (hG.momentum_diff hne).hasFDerivAt.comp_hasDerivAt 0 hγ
  have hm := ((H_smooth hG hne).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt 0 hγ
  have hc := hasDerivAt_const (0:ℝ) v
  have hd := (hg.smul (hm.clm_apply hc)).add ((hp.clm_apply hc).smul hp)
  have hh := hd.unique ((hasDerivAt_const _ (innerSL ℝ v)).congr_of_eventuallyEq (by
    filter_upwards [hγ.continuousAt.eventually_ne hne] with t ht'
    exact round_matrix hG he ht' v))
  simp only [comp_apply,h0,map_zero,add_zero,show G x = 1 by rw [he,hx],one_smul] at hh
  change fderiv ℝ (H G) x v v + momentum G x v • H G x v +
    (momentum G x v • H G x v + H G x v v • momentum G x) = 0 at hh
  rw [round_unit he hx v,ht,zero_smul,add_zero,zero_add,round_tangent hG he hx ht,
    innerSL_apply_apply,real_inner_self_eq_norm_sq,hv,one_pow,one_smul] at hh
  exact eq_neg_of_add_eq_zero_left hh

end MinkowskiBilliard.V3.Triangle.Tilt
