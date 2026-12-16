module

public import MinkowskiBilliardLean.V3.TiltDerivative

/-! The cross entry forces a nonpositive projection, while the mixed equation makes it positive. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff RealInnerProductSpace
namespace MinkowskiBilliard.V3.Triangle.Tilt

variable {d : ℕ}

theorem incompatible {r s g h k X Y Z b : ℝ}
    (hr : 0 ≤ r) (hs : s ≤ 1) (ho : r ≤ s)
    (hg : -(1/2) ≤ g) (hg' : g ≤ 1) (hh : h < 0) (hk : k ≤ 0)
    (hc : Y = -(s*X + r*Z))
    (hb : 0 = -h - (s+r) + b*(h-1))
    (hm : Z - Y*k = -g - (s+r)*k + b*(g-k))
    (hq : Y-Z = s+r+1)
    (ht : X-g*Z = (s+r+1)*(1+g)) : False := by
  have hs' : 0 ≤ s := hr.trans ho
  have hl : 0 < s+r+1 := by linarith
  have h₁ : 0 < 1 + s*g + r := by nlinarith
  have h₂ : (1 + s*g + r) * Y = (r-s)*(s+r+1) := by
    linear_combination hc - s * ht + (s*g+r) * hq
  have h₃ : Y ≤ 0 := nonpos_of_mul_nonpos_right (h₂.trans_le
    (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ho) hl.le)) h₁
  have h₄ : 0 < s+r+b := by
    apply pos_of_mul_pos_left _ (show 0 ≤ 1-h by linarith)
    linarith [mul_neg_of_neg_of_pos hh hl]
  have h₅ : 0 < 1-b := by
    apply pos_of_mul_pos_left _ (show 0 ≤ 1-h by linarith)
    linarith
  have he : Y*(1-k) = (1-g)*(1-b) + (s+r+b)*(1-k) := by
    linear_combination hm + hq
  linarith [mul_nonneg (sub_nonneg.mpr hg') h₅.le,
    mul_pos h₄ (show 0 < 1-k by linarith),mul_nonpos_of_nonpos_of_nonneg h₃
      (show 0 ≤ 1-k by linarith)]

namespace Family
variable (f : Family d)

theorem xy_strict : ⟪f.x,f.y⟫ < 0 := by
  have hs : 0 < f.s := by
    by_contra! h
    have e := le_antisymm h f.hs.1
    have e' := le_antisymm (f.rs.trans h) f.hr.1
    have hy := f.hy
    rw [f.balance,e,e',zero_smul,zero_smul,add_zero,neg_zero,norm_zero] at hy
    norm_num at hy
  rw [f.balance,inner_neg_right,inner_add_right,real_inner_smul_right,real_inner_smul_right,
    real_inner_self_eq_norm_sq,f.hx]
  nlinarith [mul_le_mul_of_nonneg_left f.xz f.hr.1,f.rs]

include f in
theorem impossible : False := by
  obtain ⟨w,b,hw,he,hq⟩ := f.solve_rate
  have ht := f.cross_zero hw
  have hg : ⟪f.x,f.z⟫ ≤ 1 := by
    have h := real_inner_le_norm f.x f.z
    rwa [f.hx,f.hz,mul_one] at h
  have hc := congrArg (fun u => ⟪u,w⟫) f.balance
  simp only [inner_neg_left,inner_add_left,real_inner_smul_left] at hc
  apply incompatible f.hr.1 f.hs.2 f.rs f.xz hg f.xy_strict f.yz hc (b := b)
  · have h := DFunLike.congr_fun he f.y
    rw [H,Assembly.momentum_radial f.smooth (norm_ne_zero_iff.mp (by rw [f.hy];norm_num)),
      add_apply,sub_apply,neg_apply,smul_apply,smul_eq_mul,smul_apply,smul_eq_mul,
      round_unit f.round f.hx,round_unit f.round f.hy,f.pe,real_inner_self_eq_norm_sq,f.hy,one_pow,mul_one] at h
    exact h
  · have h := DFunLike.congr_fun he f.z
    rw [round_eval f.smooth f.round f.hy,real_inner_comm f.z w,add_apply,sub_apply,neg_apply,
      smul_apply,smul_eq_mul,smul_apply,smul_eq_mul,round_unit f.round f.hx,round_unit f.round f.hy,
      f.pe] at h
    exact h
  · rwa [f.qe] at hq
  simp only [finalForm,add_apply,smul_apply,smul_eq_mul,neg_apply,round_unit f.round f.hx,
    round_unit f.round f.hz,round_eval f.smooth f.round f.hz,inner_add_right,
    real_inner_self_eq_norm_sq,f.hx,f.hz] at ht
  rw [real_inner_comm f.x f.z,real_inner_comm f.x w,real_inner_comm f.z w] at ht
  linarith

end Family

end MinkowskiBilliard.V3.Triangle.Tilt
