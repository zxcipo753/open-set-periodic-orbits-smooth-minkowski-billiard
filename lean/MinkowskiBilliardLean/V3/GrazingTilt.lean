module

public import MinkowskiBilliardLean.V3.JumpBounds

/-! Stable linearized reflection even when the two incident directions coalesce. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff
namespace MinkowskiBilliard.V3.Triangle


open scoped RealInnerProductSpace
variable {d k : ℕ} {F G : Gauge d} {x z : V d} {ε : ℝ}

variable {u v : V d} {t : ℝ}

theorem round_tangent (hG : SmoothNorm G) (he : (G : V d → ℝ) = norm)
    (hx : ‖x‖ = 1) (hu : ⟪x,u⟫ = 0) : H G x u = innerSL ℝ u := by
  have hn : x ≠ 0 := norm_ne_zero_iff.mp (by rw [hx]; norm_num)
  apply ContinuousLinearMap.ext
  intro w
  have hh : (fun y => G y * momentum G y w) =ᶠ[𝓝 x] fun y => ⟪w,y⟫ := by
    filter_upwards [eventually_ne_nhds hn] with y hy
    rw [he,Equilateral.momentum_norm he hy,real_inner_comm]
  have hd := (hG.diff hn).hasFDerivAt.mul ((hG.momentum_diff hn).hasFDerivAt.clm_apply
    (hasFDerivAt_const w x))
  have h := DFunLike.congr_fun (hd.unique
    ((innerSL ℝ w).hasFDerivAt.congr_of_eventuallyEq hh)) u
  change G x * (momentum G x 0 + H G x u w) + momentum G x w * momentum G x u = ⟪w,u⟫ at h
  rw [map_zero,zero_add,he,hx,round_unit he hx u,hu,mul_zero,add_zero,one_mul,real_inner_comm] at h
  exact h

theorem tangent_error (hk : 2 ≤ k) (hc : Circular.Close k ε F)
    (hx : ‖x‖ = 1) (hu : ⟪x,u⟫ = 0) :
    ‖H F x u - innerSL ℝ u‖ ≤ ε * ‖u‖ := by
  obtain ⟨G,hG,he⟩ := Equilateral.round_exists d
  rw [← round_tangent hG he hx hu]
  change ‖(H F x - H G x) u‖ ≤ _
  exact ((H F x - H G x).le_opNorm u).trans
    (mul_le_mul_of_nonneg_right (unit_error he hk hc hx).2 (norm_nonneg _))

theorem multiplier_bound (hF : SmoothNorm F) (hk : 2 ≤ k) (hc : Circular.Close k ε F)
    (hε : 0 ≤ ε) (hε' : ε ≤ 1/32) (hx : ‖x‖ = 1) (hz : ‖z‖ = 1)
    (hne : z ≠ x) (hu : ⟪x,u⟫ = 0) (hu' : ⟪z,u⟫ = 0)
    (he : H F z v - H F x u = t • (momentum F z - momentum F x)) :
    |t| * ‖z-x‖ ≤ 4 * (ε * ‖u‖) := by
  let J := momentum F z - momentum F x
  have hd := (jump_bounds hF hk hc hε hε' hx hz).2
  have hn : 0 < ‖z-x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have hh : (H F x u - innerSL ℝ u) (z-x) = -(t * J z) := by
    have h := DFunLike.congr_fun he z
    have hx' : H F x u x = 0 := Assembly.momentum_radial hF (norm_ne_zero_iff.mp (by rw [hx]; norm_num)) _
    have hz' : H F z v z = 0 := Assembly.momentum_radial hF (norm_ne_zero_iff.mp (by rw [hz]; norm_num)) _
    rw [sub_apply,hz',zero_sub,smul_apply,smul_eq_mul] at h
    rw [sub_apply,map_sub,hx',sub_zero,innerSL_apply_apply,inner_sub_right,
      real_inner_comm z u,real_inner_comm x u,hu,hu',sub_zero,sub_zero]
    rw [show t * J z = _ from h.symm,neg_neg]
  have h₁ := ((H F x u - innerSL ℝ u).le_opNorm (z-x)).trans
    (mul_le_mul_of_nonneg_right (tangent_error hk hc hx hu) hn.le)
  rw [hh,Real.norm_eq_abs,abs_neg,abs_mul,abs_of_nonneg (show 0 ≤ J z from
    (show 0 ≤ ‖z-x‖^2 / 4 by positivity).trans hd)] at h₁
  apply le_of_mul_le_mul_right _ hn
  have h₂ := mul_le_mul_of_nonneg_left hd (abs_nonneg t)
  change |t| * (‖z-x‖^2 / 4) ≤ |t| * J z at h₂
  linarith

theorem grazing_tilt (hF : SmoothNorm F) (hk : 2 ≤ k) (hc : Circular.Close k ε F)
    (hε : 0 ≤ ε) (hε' : ε ≤ 1/32) (hx : ‖x‖ = 1) (hz : ‖z‖ = 1)
    (hne : z ≠ x) (hu : ⟪x,u⟫ = 0) (hu' : ⟪z,u⟫ = 0) (hv : ⟪z,v⟫ = 0)
    (he : H F z v - H F x u = t • (momentum F z - momentum F x)) :
    ‖v-u‖ ≤ 11 * ε * ‖u‖ := by
  have hm := multiplier_bound hF hk hc hε hε' hx hz hne hu hu' he
  have hb := (jump_bounds hF hk hc hε hε' hx hz).1
  have h₁ : ‖H F z v - H F x u‖ ≤ 8 * (ε * ‖u‖) := by
    rw [he,norm_smul,Real.norm_eq_abs]
    linarith [mul_le_mul_of_nonneg_left hb (abs_nonneg t)]
  have h₂ : ‖v-u‖ ≤ ε*‖v‖ + 8 * (ε*‖u‖) + ε*‖u‖ := by
    rw [← innerSL_apply_norm ℝ (v-u),map_sub]
    refine (norm_sub_le_norm_sub_add_norm_sub _ (H F x u) _).trans
      (add_le_add ?_ (tangent_error hk hc hx hu))
    exact (norm_sub_le_norm_sub_add_norm_sub _ (H F z v) _).trans
      (add_le_add (by rw [norm_sub_rev]; exact tangent_error hk hc hz hv) h₁)
  have h₃ : ‖v‖ ≤ ‖v-u‖ + ‖u‖ := by simpa using norm_sub_le_norm_sub_add_norm_sub v u 0
  linarith [mul_le_mul_of_nonneg_left h₃ hε,mul_le_mul_of_nonneg_right hε' (norm_nonneg (v-u)),
    mul_nonneg hε (norm_nonneg u)]

end MinkowskiBilliard.V3.Triangle
