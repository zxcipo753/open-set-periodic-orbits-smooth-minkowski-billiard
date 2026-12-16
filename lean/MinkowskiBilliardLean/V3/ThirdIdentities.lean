module

public import MinkowskiBilliardLean.V3.ScalarThird

/-! Implicit Taylor calculations for the walls and positive square roots. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff RealInnerProductSpace
namespace MinkowskiBilliard.V3.Triangle.Isosceles



variable {f g : ℝ → ℝ} {x y z t : ℝ}

theorem J.replace (h : J f x y z t) {x' y' z' t' : ℝ}
    (hx : x=x') (hy : y=y') (hz : z=z') (ht : t=t') : J f x' y' z' t' := by
  rwa [← hx,← hy,← hz,← ht]

theorem J.root (hf : ContDiffAt ℝ ∞ f 0) (h0 : f 0 = x) (hx : 0 < x)
    (hg : J (fun r => f r ^ 2) (x^2) (2*x*y) (y^2+2*x*z) (2*x*t+2*y*z)) :
    J f x y z t := by
  have h := jets hf
  rw [h0] at h
  obtain ⟨-,h₁,h₂,h₃⟩ := h.sq.unique hg
  have hy := mul_left_cancel₀ (show 2*x ≠ 0 by positivity) h₁
  rw [hy,add_right_inj] at h₂
  have hz := mul_left_cancel₀ (show 2*x ≠ 0 by positivity) h₂
  rw [hy,hz,add_left_inj] at h₃
  rwa [hy,hz,mul_left_cancel₀ (show 2*x ≠ 0 by positivity) h₃] at h

theorem J.zero (h : J f x y z t) (he : ∀ᶠ r in 𝓝 0, f r = 0) :
    x = 0 ∧ y = 0 ∧ z = 0 ∧ t = 0 := h.unique ((J.const 0).congr he)

theorem implicit_wall {l m : ℝ} (hl : l ≠ 0)
    (h : J f 0 x y z) (hg : ContDiffAt ℝ ∞ g 0) (h0 : g 0 = 0)
    (he : ∀ᶠ r in 𝓝 0, l * g r + m * (f r)^2 + (1/4:ℝ) * (g r)^2 = 0) :
    J g 0 0 (-(m/l)*x^2) (-2*(m/l)*x*y) := by
  have G := jets hg
  rw [h0] at G
  obtain ⟨-,h₁,h₂,h₃⟩ := (((G.scale l).add (h.sq.scale m)).add (G.sq.scale (1/4))).zero he
  have ht : deriv g 0 = 0 := (mul_eq_zero.mp (show l * deriv g 0 = 0 by linarith)).resolve_left hl
  rw [ht] at G h₂ h₃
  apply G.replace rfl rfl
  · apply mul_left_cancel₀ hl
    rw [← mul_assoc,mul_neg,mul_div_cancel₀ _ hl]
    linarith
  apply mul_left_cancel₀ hl
  rw [show l * (-2 * (m/l) * x * y) = -2 * (l*(m/l)) * x * y by ring,mul_div_cancel₀ _ hl]
  linarith

end MinkowskiBilliard.V3.Triangle.Isosceles
