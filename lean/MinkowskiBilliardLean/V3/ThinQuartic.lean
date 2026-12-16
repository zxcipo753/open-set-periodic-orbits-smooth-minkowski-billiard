module

public import MinkowskiBilliardLean.V3.ThinArc

/-! The exact quartic defect of the symmetric perimeter. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff RealInnerProductSpace
namespace MinkowskiBilliard.V3.Triangle.Isosceles



namespace Arc
theorem residual {s t L : ℝ} (hs : Small s)
    (hl : (L - 2*u s t)^2 = 4*(k s*(1-x t)^2 + (u s t)^2)) :
    (L - 2*(1+s)) * ((L - 4*u s t + 2*(1+s)) * (4+t^2)^2 / (-64*k s)) = t^4 := by
  have he : (L - 2*(1+s)) * (L - 4*u s t + 2*(1+s)) = -k s * (n t)^2 := by
    unfold u k at hl ⊢
    linear_combination hl + 4*(1-s^2)*identity t
  rw [← mul_div_assoc,← mul_assoc,he]
  have hk := hs.kp
  unfold n
  field_simp
  ring

theorem quartic {s : ℝ} {L : ℝ → ℝ} (hs : Small s)
    (hl : ContDiffAt ℝ ∞ L 0) (h0 : L 0 = 2*(1+s))
    (he : ∀ᶠ t in 𝓝 (0:ℝ), (L t - 2*u s t)^2 = 4*(k s*(1-x t)^2 + (u s t)^2)) :
    ¬ VanishThrough (fun t => L t - L 0) 0 4 := by
  intro hn
  let m := fun t => (L t - 4*u s t + 2*(1+s)) * (4+t^2)^2 / (-64*k s)
  have hm : ContDiffAt ℝ ∞ m 0 := by
    have hu := (smoothU s).contDiffAt (x := 0)
    unfold m
    fun_prop
  have h : VanishThrough (fun t : ℝ => t^4) 0 4 := by
    apply (hn.bilinear_left (ContinuousLinearMap.mul ℝ ℝ) (hl.sub contDiffAt_const) hm).congr
    filter_upwards [he] with t ht
    rw [h0]
    exact residual hs ht
  have h4 : iteratedDeriv 4 (fun t : ℝ => t^4) 0 = 0 := by
    rw [iteratedDeriv_eq_iteratedFDeriv,h 4 le_rfl]
    rfl
  rw [iteratedDeriv_fun_pow_zero] at h4
  norm_num [Nat.factorial] at h4

end Arc

end MinkowskiBilliard.V3.Triangle.Isosceles
