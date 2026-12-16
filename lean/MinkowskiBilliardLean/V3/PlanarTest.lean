module

public import MinkowskiBilliardLean.V3.PlanarDerivative

/-! A uniform planar test in the normalized frame. The error is measured
only at the selected contact. No interval of periodic states is required. -/

@[expose] public section
noncomputable section
open Set Filter Topology Real
namespace MinkowskiBilliard.V3.PlanarGap

theorem no_pair (M : ℝ) : ∃ δ : ℝ, 0 < δ ∧ ∀ (a t h j ε η r s : ℝ),
    0 < a → a ≤ 11/10 → 0 < t → t ≤ 11/20 → 0 ≤ ε → ε < δ →
    |η| < δ → |r| < δ → |s| < δ →
    |h-t| ≤ M*(a+ε) → |j| ≤ M*(a+ε) →
    a * (first a t + r) * scale t + η * left t h = 0 →
    a * (second a t + s) * scale t + η * right t h j = 0 → False := by
  obtain ⟨δ,hδ,hn⟩ := margin M
  refine ⟨δ,hδ,?_⟩
  intro a t h j ε η r s ha ha' ht ht' hε hε' hη hr hs hh hj h₁ h₂
  have hu : 0 < a + ε := by positivity
  have hm : ‖((ε,η),(r,s))‖ < δ := by
    simp only [Prod.norm_def,max_lt_iff,Real.norm_eq_abs,abs_of_nonneg hε]
    exact ⟨⟨hε',hη⟩,hr,hs⟩
  apply hn _ hm a ⟨ha.le,ha'⟩ t ⟨ht.le,ht'⟩ ((h-t)/(a+ε)) (j/(a+ε))
    (by rw [abs_div,abs_of_pos hu]; exact (div_le_iff₀ hu).mpr hh)
    (by rw [abs_div,abs_of_pos hu]; exact (div_le_iff₀ hu).mpr hj)
  have hs' : 0 < scale t := by
    have : 0 < 1-t := by linarith
    unfold scale
    positivity
  unfold system
  dsimp only
  rw [mul_div_cancel₀ _ hu.ne',mul_div_cancel₀ _ hu.ne',add_sub_cancel]
  refine ⟨h₁,h₂,?_⟩
  apply mul_left_cancel₀ (mul_ne_zero ha.ne' hs'.ne')
  linear_combination right t h j * h₁ - left t h * h₂

theorem nonflat_profile (M : ℝ) : ∃ δ : ℝ, 0 < δ ∧
    ∀ {a u R : ℝ → ℝ} {b t v ε η : ℝ},
    0 < a b → a b ≤ 11/10 → 0 < t → t ≤ 11/20 → b = a b * t →
    (∀ᶠ x in 𝓝 b, HasDerivAt a (u x) x) → HasDerivAt u v b →
    0 ≤ ε → ε < δ → |η| < δ →
    |t * u b - t| ≤ M * (a b + ε) → |a b * t^2 * v| ≤ M * (a b + ε) →
    (∀ᶠ x in 𝓝 b, DifferentiableAt ℝ R x) → DifferentiableAt ℝ (deriv R) b →
    |deriv R b| < δ * a b → |deriv (deriv R) b| < δ →
    deriv (profile η a + R) b ≠ 0 ∨ deriv (deriv (profile η a + R)) b ≠ 0 := by
  obtain ⟨δ,hδ,hn⟩ := no_pair M
  refine ⟨δ,hδ,?_⟩
  intro a u R b t v ε η ha ha' ht ht' hb hd hu hε hε' hη hh hj hr hs h₁ h₂
  have hlt : t < 1 := by linarith
  have he : a b-b ≠ 0 := by
    have h : a b-b = a b*(1-t) := by linear_combination -hb
    rw [h]
    exact mul_ne_zero ha.ne' (sub_pos.mpr hlt).ne'
  have heq : deriv (profile η a + R) =ᶠ[𝓝 b] fun x => slope η a u x + deriv R x := by
    filter_upwards [hd,hr,(hd.self_of_nhds.continuousAt.sub continuousAt_id).eventually_ne he]
      with x hx hx' hx''
    exact ((profile_diff η hx hx'').add hx'.hasDerivAt).deriv
  by_contra! hz
  obtain ⟨hz₁,hz₂⟩ := hz
  rw [heq.eq_of_nhds] at hz₁
  rw [heq.deriv_eq,((slope_diff η hd.self_of_nhds hu he).fun_add hs.hasDerivAt).deriv] at hz₂
  apply hn (a b) t (t*u b) (a b*t^2*v) ε η (deriv R b/a b) (deriv (deriv R) b)
    ha ha' ht ht' hε hε' hη (by rw [abs_div,abs_of_pos ha]; exact (div_lt_iff₀ ha).mpr h₁)
    h₂ hh hj
  · rw [mul_add (a b),mul_div_cancel₀ _ ha.ne']
    have h := scaled_slope (u := u) η ha ht hlt hb
    linear_combination scale t * hz₁ - h
  have h := scaled_bend η (u b) v ha hlt
  rw [← hb] at h
  linear_combination a b * scale t * hz₂ - h

end MinkowskiBilliard.V3.PlanarGap
