module

public import MinkowskiBilliardLean.V3.ThinGlue

/-! Outward conormals, strict supports and a global positive table for every small parameter. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff RealInnerProductSpace
namespace MinkowskiBilliard.V3.Triangle.Isosceles



variable {s i : ℝ} {u : E}

theorem smoothN (s i : ℝ) : ContDiff ℝ ∞ (normal s i) :=
  (X.contDiff.add contDiff_const).add
    (((contDiff_const.mul Y.contDiff).add contDiff_const).div_const _)

theorem smoothSide (s i : ℝ) : ContDiff ℝ ∞ (side s i) :=
  ((contDiff_const.mul (smoothN s i)).add
    (contDiff_const.mul ((X.contDiff.add contDiff_const).pow 2))).add
      (contDiff_const.mul ((smoothN s i).pow 2))

theorem smoothTip (s : ℝ) : ContDiff ℝ ∞ (tip s) :=
  ((contDiff_const.mul (X.contDiff.sub contDiff_const)).add
    (contDiff_const.mul (Y.contDiff.pow 2))).add
      (contDiff_const.mul ((X.contDiff.sub contDiff_const).pow 2))

theorem square_zero {f : E → ℝ} {L : E →L[ℝ] ℝ}
    (h : HasFDerivAt f L u) (h0 : f u = 0) : HasFDerivAt (fun x => f x ^ 2) (0 : E →L[ℝ] ℝ) u := by
  simpa only [pow_two,h0,zero_smul,add_zero] using! h.mul h

theorem normalD (s i : ℝ) (u : E) :
    HasFDerivAt (normal s i) (X + (1-s)⁻¹ • (i • Y)) u := by
  have h := (X.hasFDerivAt (x := u) |>.add_const (1/2:ℝ)).add
    (((Y.hasFDerivAt.const_smul i).add_const s).const_smul (1-s)⁻¹)
  apply h.congr_of_eventuallyEq
  filter_upwards with t
  rw [normal,left,div_eq_inv_mul (i * Y t + s)]
  rfl

theorem sideD (hl : left u = 0) (hn : normal s i u = 0) (t : E) :
    fderiv ℝ (side s i) u t = -2 * (X t + i * Y t / (1-s)) := by
  have h := (((normalD s i u).const_smul (-2:ℝ)).add
    ((square_zero (X.hasFDerivAt.add_const (1/2:ℝ)) hl).const_smul (1:ℝ))).add
    ((square_zero (normalD s i u) hn).const_smul (1/4:ℝ))
  rw [show fderiv ℝ (side s i) u = _ from h.fderiv]
  simp only [smul_zero,add_zero,smul_apply,smul_eq_mul,add_apply,div_eq_inv_mul]

theorem tipD (s : ℝ) (t : E) : fderiv ℝ (tip s) b t = X t := by
  have hd := X.hasFDerivAt (x := b) |>.sub_const (1/2:ℝ)
  have h := ((hd.const_smul (1:ℝ)).add
    ((square_zero Y.hasFDerivAt (show Y b = 0 by rfl)).const_smul (p s))).add
    ((square_zero hd (sub_self _)).const_smul (1/4:ℝ))
  rw [show fderiv ℝ (tip s) b = _ from h.fderiv,smul_zero,smul_zero,add_zero,add_zero,one_smul]

theorem side_neg {l n : ℝ} (hl : l^2 ≤ n) (hn : 0 < n) (hn' : n < 2) :
    -2*n+1*l^2+1/4*n^2 < 0 := by nlinarith

theorem fraction (hs : Small s) : 0 < s/(1-s) ∧ s/(1-s) < 1/4 :=
  ⟨div_pos hs.1 hs.sp,(div_lt_iff₀ hs.sp).mpr (by linarith [hs.2])⟩

theorem sideCap (hs : Small s) (hi : i^2 = 1) (hl : left u = 0)
    (hn : normal s i u = 0) (hu : ‖u‖^2 < 10) : Cap (side s i) u := by
  refine ⟨smoothSide s i,by rw [side,hl,hn];ring,?_,hu,?_,fun _ => side_convex hs hi⟩
  · intro e
    have h := sideD hl hn (pt 1 0)
    rw [e,zero_apply,px,py,mul_zero,zero_div,add_zero] at h
    norm_num at h
  apply side_neg
  all_goals simp only [normal,left,map_zero,mul_zero,zero_add]
  all_goals linarith [(fraction hs).1,(fraction hs).2]

theorem tipCap (hs : Small s) : Cap (tip s) b := by
  refine ⟨smoothTip s,by norm_num [tip,right,b],?_,by norm_num [norm_sq,b],
    by norm_num [tip,right],fun _ => tip_convex hs⟩
  intro e
  have h := tipD s (pt 1 0)
  rw [e,zero_apply,px] at h
  norm_num at h

theorem leftA (s : ℝ) : left (a s) = 0 := by norm_num [left,a]
theorem leftC (s : ℝ) : left (c s) = 0 := by norm_num [left,c]
theorem normalA (s : ℝ) : normal s 1 (a s) = 0 := by norm_num [normal,a,left]
theorem normalC (s : ℝ) : normal s (-1) (c s) = 0 := by norm_num [normal,c,left]

theorem table (hs : Small s) :
    ∃ Ω, Domain Ω ∧ Positive Ω ∧ Defining Ω (a s) (side s 1) ∧ Defining Ω b (tip s) ∧
      Defining Ω (c s) (side s (-1)) := by
  have h₁ := sideCap hs (by norm_num) (leftA s) (normalA s)
    (by rw [norm_sq,a,px,py];nlinarith [hs.1,hs.2])
  have h₂ := sideCap hs (by norm_num) (leftC s) (normalC s)
    (by rw [norm_sq,c,px,py];nlinarith [hs.1,hs.2])
  have ht : p s * s^2 < 1/2 := by
    nlinarith [mul_le_mul_of_nonneg_right hs.pp.2.le (sq_nonneg s),hs.1,hs.2]
  have hbc (i : ℝ) : side s i b < 0 := by
    apply side_neg
    all_goals simp only [b,normal,left,px,py,mul_zero,zero_add]
    all_goals linarith [(fraction hs).1,(fraction hs).2]
  have hf := fraction hs
  rw [div_eq_mul_inv] at hf
  refine h₁.assemble (tipCap hs) h₂ ⟨?_,?_⟩ ⟨hbc _,hbc _⟩ ⟨?_,?_⟩
  · rw [tip,right,a,px,py,neg_sq];linarith
  · apply side_neg
    all_goals rw [normal,leftA,a,py];ring_nf; linarith [hf.1,hf.2]
  · apply side_neg
    all_goals rw [normal,leftC,c,py];ring_nf; linarith [hf.1,hf.2]
  rw [tip,right,c,px,py];linarith

end MinkowskiBilliard.V3.Triangle.Isosceles
