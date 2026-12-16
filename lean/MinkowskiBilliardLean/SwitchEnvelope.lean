module

public import MinkowskiBilliardLean.SignedPath

/-! The two conormal curves and their support envelopes. Each envelope has the prescribed value and slope, and a regular scalar coordinate. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff
namespace MinkowskiBilliard

namespace Circular

open Real

variable {m : ℕ}


def con (j : J m) (r : ℝ) : E m :=
  if j.2 then (-S r) • axis + C r • e j.1 else (-C r) • axis + S r • e j.1

def tanVec (j : J m) (r : ℝ) : E m :=
  if j.2 then C r • axis + S r • e j.1 else (-S r) • axis + (-C r) • e j.1

@[simp] theorem con_zero (j : J m) : con j 0 = e j.1 - axis := by
  simp [con,sub_eq_add_neg,add_comm]

theorem con_smooth (j : J m) : ContDiff ℝ ∞ (con j) := by
  unfold con C S
  split <;> fun_prop

theorem tan_smooth (j : J m) : ContDiff ℝ ∞ (tanVec j) := by
  unfold tanVec C S
  split <;> fun_prop

theorem d_con (j : J m) (r : ℝ) : HasDerivAt (con j) (tanVec j r) r := by
  unfold con tanVec
  split
  · simpa only [neg_neg] using! ((dS r).neg.smul_const (axis (m := m))).fun_add
      ((dC r).smul_const (e j.1))
  exact ((dC r).neg.smul_const axis).fun_add ((dS r).smul_const (e j.1))

theorem d_tan (j : J m) (r : ℝ) : HasDerivAt (tanVec j) (-con j r) r := by
  unfold con tanVec
  split
  · simpa only [neg_add,neg_smul,neg_neg] using! ((dC r).smul_const (axis (m := m))).fun_add
      ((dS r).smul_const (e j.1))
  simpa only [neg_add,Pi.neg_apply,neg_smul,neg_neg] using! ((dS r).neg.smul_const (axis (m := m))).fun_add
    ((dC r).neg.smul_const (e j.1))

theorem con_frame (j : J m) (r : ℝ) :
    inner ℝ (con j r) (con j r) = 2 ∧ inner ℝ (tanVec j r) (tanVec j r) = 2 ∧
    inner ℝ (con j r) (tanVec j r) = 0 ∧ inner ℝ (tanVec j r) (con j r) = 0 := by
  unfold con tanVec
  split <;> simp only [inner_add_left,inner_add_right,real_inner_smul_left,inner_smul_right,
    axis_e,e_axis,e_same,axis_axis] <;> refine ⟨?_,?_,?_,?_⟩ <;> nlinarith [circle r]

theorem con_free (j : J m) (r : ℝ) {z : E m} (ha : inner ℝ axis z = 0) (he : inner ℝ (e j.1) z = 0) :
    inner ℝ (con j r) z = 0 ∧ inner ℝ (tanVec j r) z = 0 := by
  unfold con tanVec
  split <;> simp [inner_add_left,real_inner_smul_left,ha,he]

def shift (j : J m) (r : ℝ) := (f r/2) • con j r + (df r/2) • tanVec j r

@[simp] theorem shift_zero (j : J m) : shift j 0 = 0 := by simp [shift]

theorem shift_smooth (j : J m) : ContDiff ℝ ∞ (shift j) := by
  have hc := con_smooth j
  have ht := tan_smooth j
  unfold shift f df S C
  fun_prop

theorem shift_support (j : J m) (r : ℝ) :
    inner ℝ (con j r) (shift j r) = f r ∧ inner ℝ (tanVec j r) (shift j r) = df r := by
  obtain ⟨hn,ht,hnt,htn⟩ := con_frame j r
  simp only [shift,inner_add_right,inner_smul_right,hn,ht,hnt,htn]
  constructor <;> ring

theorem d_shift (j : J m) : HasDerivAt (shift j) (tanVec j 0) 0 := by
  have h := (((d_f 0).div_const 2).fun_smul (d_con j 0)).fun_add
    (((d_df 0).div_const 2).fun_smul (d_tan j 0))
  norm_num at h
  exact h

end Circular
end MinkowskiBilliard
