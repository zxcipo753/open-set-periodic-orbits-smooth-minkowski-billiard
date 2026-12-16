module

public import MinkowskiBilliardLean.V3.ProjectionRatio

/-! Uniform speed control for all three directions, with no lower bound on side lengths or turns. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff RealInnerProductSpace
namespace MinkowskiBilliard.V3.Triangle.Regular



open Tilt

theorem closing_bounds {x y z a b c d e f v w L : ℝ}
    (hL : 1 ≤ L) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (ha : 0 < a) (hb : 0 < b) (_hc : 0 < c) (hd : 0 < d) (he : 0 < e) (_hf : 0 < f)
    (h1 : x*b ≤ L*(z*a)) (h2 : z*a ≤ L*(x*b))
    (h3 : x*c ≤ L*(y*d)) (h4 : z*f ≤ L*(y*e))
    (h5 : w * (z*a) = x*(-b))
    (h6 : 0 ≤ x*c - y*v*(-d))
    (h7 : w < 0 → y*v*e ≤ z*w*(-f)) :
    w < 0 ∧ |w+1| ≤ L-1 ∧ |v| ≤ L^2 := by
  have hza := mul_pos hz ha
  have hn : w < 0 := neg_of_mul_neg_left (h5.trans_lt (mul_neg_of_pos_of_neg hx (neg_neg_of_pos hb))) hza.le
  have hw : -w ≤ L := by apply le_of_mul_le_mul_right _ hza;linarith
  have hl : 1 ≤ L*(-w) := by
    apply le_of_mul_le_mul_right _ hza
    linear_combination h2 + L*h5
  have hv : v ≤ (-w)*L := by
    apply le_of_mul_le_mul_right _ (mul_pos hy he)
    linarith [h7 hn,mul_le_mul_of_nonneg_left h4 (neg_nonneg.mpr hn.le)]
  have hv' : -L ≤ v := by
    apply le_of_mul_le_mul_right _ (mul_pos hy hd)
    linarith
  refine ⟨hn,abs_le.mpr ⟨by linarith,?_⟩,abs_le.mpr ⟨by nlinarith,?_⟩⟩
  · by_cases hu : -w ≤ 1
    · nlinarith [mul_nonneg (sub_nonneg.mpr hL) (sub_nonneg.mpr hu)]
    linarith
  exact hv.trans ((mul_le_mul_of_nonneg_right hw (by linarith)).trans_eq (sq _).symm)

variable {ε : ℝ} {k : ℕ} (p : Track 2)
theorem nzC : C p 0 ≠ 0 := by
  have h := (Polar.jump_signs (ContinuousLinearEquiv.refl ℝ _) p.norm p.bc).1
  rw [Polar.jump,map_sub,Polar.loc,Polar.loc,ContinuousLinearEquiv.apply_symm_apply,
    ContinuousLinearEquiv.apply_symm_apply] at h
  rw [C,jump,p.baseY,p.baseZ,chord_momentum p.norm p.bc,chord_momentum p.norm p.ca]
  intro e
  rw [e,zero_apply] at h
  exact lt_irrefl _ h

set_option maxHeartbeats 600000 in
theorem angular_bounds (hx : p.x.spin = R (p.x.dir 0)) (hk : 2 ≤ k)
    (hc : Circular.Close k ε p.F) (hε : 0 ≤ ε) (he : ε ≤ 1/32) :
    angular p.z < 0 ∧ |angular p.z + 1| ≤ factor ε - 1 ∧ |angular p.y| ≤ (factor ε)^2 := by
  have hn : N p 0 ≠ 0 := by
    intro e;have h := n_pos p;rw [e,zero_apply] at h;exact lt_irrefl _ h
  have hb : B p 0 ≠ 0 := by
    intro e;apply p.nonzeroB;change B p 0 _ = 0;rw [e,zero_apply]
  have pair := projection_pair p.norm hk hc hε he
  obtain ⟨a,b,hab,hba⟩ := pair p.z p.x hn
  obtain ⟨c,d,hcd,-⟩ := pair p.x p.y hb
  obtain ⟨e,f,-,hfe⟩ := pair p.y p.z (nzC p)
  have rx := rad_error hk hc p.x
  have ry := rad_error hk hc p.y
  have rz := rad_error hk hc p.z
  have h₁ := compare hε he rx rz b hba
  have h₂ := compare hε he rz rx a hab
  have h₃ := compare hε he rx ry c hcd
  have h₄ := compare hε he rz ry f hfe
  apply closing_bounds _ _ _ _ a b c d e f h₁ h₂ h₃ h₄
  · rw [neg_neg];exact spin_relation p hx
  · rw [neg_neg];exact first_slope p hx c
  · rw [neg_neg];exact last_slope p f
  · unfold factor;nlinarith
  · linarith [abs_le.mp rx]
  · linarith [abs_le.mp ry]
  · linarith [abs_le.mp rz]

end MinkowskiBilliard.V3.Triangle.Regular
