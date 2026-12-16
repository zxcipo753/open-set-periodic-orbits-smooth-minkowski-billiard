module

public import MinkowskiBilliardLean.V3.NineTransport
public import MinkowskiBilliardLean.NonagonTable

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff
namespace MinkowskiBilliard.Nine.Wide

open Real

theorem unit_norm {z : V 2} (h : inner ℝ z z = 1) : ‖z‖ = 1 := by
  rw [real_inner_self_eq_norm_sq] at h
  nlinarith [norm_nonneg z]

theorem en (i : Idx) : ‖e i‖ = 1 := unit_norm (ee i)
theorem wn (i : Idx) : ‖w i‖ = 1 := unit_norm (ww i)
theorem vn (i : Idx) : ‖v i‖ = 1 := unit_norm (vv i)
theorem Jn (i : Idx) : ‖Jv i‖ = 1 := unit_norm (JvJv i)

theorem proj_bound {z : V 2} (hz : ‖z‖ = 1) (u : V 2) : |inner ℝ z u| ≤ ‖u‖ := by
  simpa only [hz,one_mul] using abs_real_inner_le_norm z u

theorem sin_bound (n : ℤ) (hn : n % 9 ≠ 0) : b ≤ |sin ((n:ℝ)*α)| := by
  let k := n%9
  have h : 1 ≤ k ∧ k ≤ 8 := by unfold k; omega
  have he : n = k + (n/9)*9 := by unfold k; omega
  have he' : (n:ℝ) = k + ((n/9:ℤ):ℝ)*9 := by exact_mod_cast he
  have hπ : π = 9*α := by unfold α; ring
  rw [show (n:ℝ)*α = k*α + ((n/9:ℤ):ℝ)*π by
    linear_combination α*he' - ((n/9:ℤ):ℝ)*hπ, sin_add_int_mul_pi, abs_mul, abs_zpow,
    abs_neg, abs_one,one_zpow,one_mul]
  refine le_trans ?_ (le_abs_self _)
  have h₁ : (1:ℝ) ≤ k := by exact_mod_cast h.1
  have h₂ : (k:ℝ) ≤ 8 := by exact_mod_cast h.2
  have h₃ : α ≤ k * α := le_mul_of_one_le_left (by unfold α; positivity) h₁
  have h₄ : (k:ℝ) * α ≤ 8 * α := mul_le_mul_of_nonneg_right h₂ (by unfold α; positivity)
  by_cases ht : (k:ℝ) * α ≤ π/2
  · exact sin_le_sin_of_le_of_le_pi_div_two (by unfold α; linarith [pi_pos]) ht h₃
  rw [← sin_pi_sub]
  exact sin_le_sin_of_le_of_le_pi_div_two (by unfold α; linarith [pi_pos])
    (by linarith) (by linarith)

theorem spacing {i j : Idx} (h : i ≠ j) : wall i (q j - q i) ≤ -b := by
  have hi : i.val ≠ j.val := fun he => h (Fin.ext he)
  have hs := sin_bound ((i.val:ℤ)-j.val) (by omega)
  let θ : ℝ := (i.val-j.val:ℝ)*α
  push_cast at hs
  have hc : cos (2*θ) ≤ 1-2*b^2 := by
    rw [cos_two_mul']
    have h' : b ≤ |sin θ| := hs
    have hsq := pow_le_pow_left₀ b_pos.le h' 2
    rw [sq_abs] at hsq
    linarith [sin_sq_add_cos_sq θ]
  have hw : inner ℝ (w i) (w j) = cos (2*θ) := by
    rw [show 2*θ = 2*i.val*α-2*j.val*α by unfold θ; ring,cos_sub]
    simp [w,PiLp.inner_apply,Fin.sum_univ_two]
    ring
  rw [map_sub,wall_q,wall,neg_apply,q,innerSL_apply_apply,inner_smul_right,hw,neg_mul,neg_neg]
  have hb := b_pos
  field_simp
  linarith

theorem line_spacing {i j : Idx} (h : i ≠ j) : b ≤ |across i (v j)| := by
  have hi : i.val ≠ j.val := fun he => h (Fin.ext he)
  have hs := sin_bound (2*((j.val:ℤ)-i.val)) (by
    have hh : i.val < 9 := i.isLt
    have hg : j.val < 9 := j.isLt
    omega)
  have he : across i (v j) = det (v i) (v j) := by
    simp [across,det,PiLp.inner_apply,Fin.sum_univ_two,v,Jv,e,w]
    ring
  rw [he,v_det]
  push_cast at hs
  rwa [show 2*j.val*α - 2*i.val*α = 2*((j.val:ℝ)-i.val)*α by ring]

theorem separated : Separated 0.15 := by
  intro j u hu hj i hij
  let t := Smoothing.ratio (along j) (across j) u
  have ht : |t| ≤ 0.15 := cap_ratio hu hj
  have ha : |along i (v j)| ≤ 1 := (proj_bound (vn i) _).trans (vn j).le
  have hc : |along i (Jv j)| ≤ 1 := (proj_bound (vn i) _).trans (Jn j).le
  have hd : |across i (Jv j)| ≤ 1 := (proj_bound (Jn i) _).trans (Jn j).le
  have hh : 0.15 * |along i (v j + t • Jv j)| < |across i (v j + t • Jv j)| := by
    rw [map_add,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
    have he := abs_sub_abs_le_abs_add (a := across i (v j)) (b := t*across i (Jv j))
    linarith [aa ha (ma ht hc),ma ht hd,line_spacing hij,b_box.1]
  have hn := cap_ne hu hj
  have he : u = along j u • (v j + t • Jv j) := by
    simp only [smul_add,smul_smul,t,Smoothing.ratio,mul_div_cancel₀ _ hn,coordinates]
  rw [he,map_smul,map_smul,smul_eq_mul,smul_eq_mul,abs_mul,abs_mul,mul_left_comm]
  exact mul_lt_mul_of_pos_left hh (abs_pos.mpr hn)

end MinkowskiBilliard.Nine.Wide
