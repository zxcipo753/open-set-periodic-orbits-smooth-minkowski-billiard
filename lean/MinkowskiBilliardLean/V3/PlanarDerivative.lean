module

public import MinkowskiBilliardLean.V3.PlanarGap

/-! Differentiating the normalized curvature profile in the short-side angle.
The expression b f(b/a) is written using the single quotient b/(a-b). -/

@[expose] public section
noncomputable section
open Filter Topology Real
namespace MinkowskiBilliard.V3.PlanarGap

def profile (η : ℝ) (a : ℝ → ℝ) (b : ℝ) :=
  2 * cos b ^ 3 + η * (-(4/3)*b + (2/3)*b*(b/(a b-b)))

def slope (η : ℝ) (a u : ℝ → ℝ) (b : ℝ) :=
  -6 * cos b ^ 2 * sin b + η * (-(4/3) + (2/3) *
    (2 * (b/(a b-b)) - (b/(a b-b))^2 * (u b-1)))

def bend (η : ℝ) (a u v b : ℝ) :=
  12 * cos b * sin b ^ 2 - 6 * cos b ^ 3 + η * (2/3) *
    (2 * (1 - (b/(a-b)) * (u-1))^2 / (a-b) - (b/(a-b))^2 * v)

variable {a u : ℝ → ℝ} {b v : ℝ}

theorem profile_diff (η : ℝ) (ha : HasDerivAt a (u b) b) (hn : a b-b ≠ 0) :
    HasDerivAt (profile η a) (slope η a u b) b := by
  have h := hasDerivAt_id' b
  have hm := h.fun_div (ha.fun_sub h) hn
  convert ((((hasDerivAt_cos b).pow 3).const_mul 2).fun_add
    (((h.const_mul (-(4/3))).fun_add ((h.const_mul (2/3)).fun_mul hm)).const_mul η)) using 1
  · rfl
  unfold slope
  field_simp
  ring

theorem slope_diff (η : ℝ) (ha : HasDerivAt a (u b) b) (hu : HasDerivAt u v b)
    (hn : a b-b ≠ 0) : HasDerivAt (slope η a u) (bend η (a b) (u b) v b) b := by
  have h := hasDerivAt_id' b
  have hm := h.fun_div (ha.fun_sub h) hn
  convert (((((hasDerivAt_cos b).pow 2).const_mul (-6)).fun_mul (hasDerivAt_sin b)).fun_add
    (((((hm.const_mul 2).fun_sub ((hm.pow 2).fun_mul (hu.sub_const 1))).const_mul
      (2/3)).const_add (-(4/3))).const_mul η)) using 1
  · rfl
  unfold bend
  simp only [Pi.pow_apply]
  field_simp
  ring_nf
  all_goals field_simp; ring

theorem derivative_values (η : ℝ) (ha : ∀ᶠ x in 𝓝 b, HasDerivAt a (u x) x)
    (hu : HasDerivAt u v b) (hn : a b-b ≠ 0) :
    deriv (profile η a) b = slope η a u b ∧
    deriv (deriv (profile η a)) b = bend η (a b) (u b) v b := by
  have he : deriv (profile η a) =ᶠ[𝓝 b] slope η a u := by
    filter_upwards [ha,(ha.self_of_nhds.continuousAt.sub continuousAt_id).eventually_ne hn]
      with x h hx
    exact (profile_diff η h hx).deriv
  exact ⟨he.eq_of_nhds,he.deriv_eq.trans (slope_diff η ha.self_of_nhds hu hn).deriv⟩

theorem scaled_slope {t : ℝ} (η : ℝ) (ha : 0 < a b) (ht : 0 < t) (ht' : t < 1)
    (hb : b = a b * t) :
    slope η a u b * scale t =
      a b * first (a b) t * scale t + η * left t (t * u b) := by
  have e : b/(a b-b) = t/(1-t) := by
    have h : a b - b = a b * (1-t) := by linear_combination -hb
    rw [h]
    exact (congrArg (fun x => x / (a b * (1-t))) hb).trans (mul_div_mul_left _ _ ha.ne')
  have es : a b * sinc (a b*t) * t = sin b := by
    rw [sinc_of_ne_zero (by positivity),mul_right_comm, mul_div_cancel₀ _ (by positivity),← hb]
  unfold slope first left scale
  rw [e,← hb,← es]
  have he : sinc b = sinc (a b*t) := congrArg sinc hb
  rw [he]
  field_simp
  ring

theorem scaled_bend {t x : ℝ} (η y z : ℝ) (hx : 0 < x) (ht : t < 1) :
    x * bend η x y z (x*t) * scale t =
      x * second x t * scale t + η * right t (t*y) (x*t^2*z) := by
  unfold bend second scale right
  rw [show x-x*t = x*(1-t) by ring,mul_div_mul_left _ _ hx.ne']
  field_simp
  ring

end MinkowskiBilliard.V3.PlanarGap
