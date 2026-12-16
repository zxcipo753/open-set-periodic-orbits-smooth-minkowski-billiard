module

public import MinkowskiBilliardLean.V3.ReturnJets

/-! Contradictions from the limiting planar derivative equations and spatial tilt test. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
namespace MinkowskiBilliard.V3

/-- At a grazing limit the second equation fixes the possibly unbounded ratio
of the support perturbation to the small angle. Substitution in the first
equation rules out every limiting shape in the closed interval. -/
theorem grazing_incompatible {τ : ℝ} (hτ : τ ≤ 1/2)
    {a b c e r : ℕ → ℝ}
    (ha : Tendsto a atTop (𝓝 (-6 * τ)))
    (hb : Tendsto b atTop (𝓝 ((8*τ-4)/(3*(1-τ)))))
    (hc : Tendsto c atTop (𝓝 (-6)))
    (he : Tendsto e atTop (𝓝 (4/(3*(1-τ)))))
    (h₁ : ∀ᶠ n in atTop, a n + r n * b n = 0)
    (h₂ : ∀ᶠ n in atTop, c n + r n * e n = 0) : False := by
  have hp : 0 < 1 - τ := by linarith
  have hlim := (ha.mul he).sub (hc.mul hb)
  have hz : (fun n => a n * e n - c n * b n) =ᶠ[atTop] fun _ => 0 := by
    filter_upwards [h₁, h₂] with n h h'
    rw [eq_neg_of_add_eq_zero_left h, eq_neg_of_add_eq_zero_left h']
    ring
  have h := tendsto_nhds_unique hlim (tendsto_const_nhds.congr' hz.symm)
  field_simp at h
  linarith

/-- At a non-grazing limit the first equation forces zero sine.
The second then contradicts the nonvanishing cosine. -/
theorem nongrazing_incompatible {s c : ℝ} (hc : 0 < c) {a b : ℕ → ℝ}
    (ha : Tendsto a atTop (𝓝 (-6*c^2*s)))
    (hb : Tendsto b atTop (𝓝 (12*c*s^2-6*c^3)))
    (h₁ : Tendsto a atTop (𝓝 0)) (h₂ : Tendsto b atTop (𝓝 0)) : False := by
  have hs := (mul_eq_zero.mp (tendsto_nhds_unique ha h₁)).resolve_left (by positivity)
  have h := tendsto_nhds_unique hb h₂
  rw [hs] at h
  have : 0 < c^3 := by positivity
  linarith

/-- The two tilt entries cannot evolve by a common scalar multiplier.
The length ratios need only satisfy the triangle inequality. -/
theorem tilt_incompatible {s R U : ℝ} (hs : s^2 ≤ 1) (hl : 1 ≤ R+U)
    {a b da db : ℕ → ℝ}
    (ha : Tendsto a atTop (𝓝 (R+U+1))) (hb : Tendsto b atTop (𝓝 0))
    (hda : Tendsto da atTop (𝓝 0))
    (hdb : Tendsto db atTop (𝓝 (s^2*(R+U-1)-(R+U+1))))
    (hscale : ∀ᶠ n in atTop, ∃ k, da n = k * a n ∧ db n = k * b n) : False := by
  have hlim := (ha.mul hdb).sub (hb.mul hda)
  have hz : (fun n => a n * db n - b n * da n) =ᶠ[atTop] fun _ => 0 := by
    filter_upwards [hscale] with n hn
    obtain ⟨k, h, h'⟩ := hn
    rw [h, h']
    ring
  have h := tendsto_nhds_unique hlim (tendsto_const_nhds.congr' hz.symm)
  rw [zero_mul, sub_zero] at h
  have he := (mul_eq_zero.mp h).resolve_left (by linarith)
  linarith [mul_le_mul_of_nonneg_right hs (sub_nonneg.mpr hl)]

end MinkowskiBilliard.V3
