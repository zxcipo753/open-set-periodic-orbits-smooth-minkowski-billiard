module

public import MinkowskiBilliardLean.V3.EdgeIntegral
public import MinkowskiBilliardLean.V3.EdgeRay
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

@[expose] public section
noncomputable section
open Set Filter Topology Function Real
open scoped ContDiff RealInnerProductSpace
namespace MinkowskiBilliard.V3.Triangle.Regular.Edge

open Tilt

open MeasureTheory
def weight (R₀ : ℝ → ℝ) (p : (ℝ × ℝ) × ℝ) :=
  p.2 * sinc (p.2 * (p.1.2-p.1.1)) * R₀ (p.1.1 + p.2 * (p.1.2-p.1.1))
def moment (R₀ : ℝ → ℝ) := avg (weight R₀)
variable {R₀ : ℝ → ℝ} {F : Gauge 2} {e : Plane}

theorem weightSmooth (h : ContDiff ℝ ∞ R₀) : ContDiff ℝ 2 (weight R₀) := by
  apply ContDiff.of_le (n := (∞ : ℕ∞ω)) _ (by simp)
  have hs := sinc_smooth
  unfold weight
  fun_prop

theorem project (hf : SmoothNorm F) (he : ‖e‖ = 1) (x y : ℝ) :
    proj F e x x - proj F e y x = (y-x)^2 * moment (rho F e) (x,y) := by
  let f := fun u => -proj F e (x+u*(y-x)) x
  let g := fun u => (y-x)^2 * weight (rho F e) ((x,y),u)
  have hg : Continuous g := continuous_const.mul
    ((weightSmooth (rhoSmooth hf he)).continuous.comp (continuous_const.prodMk continuous_id))
  have hd (u : ℝ) : HasDerivAt f (g u) u := by
    have h := ((projD hf he (x+u*(y-x)) x).comp u
      (((hasDerivAt_id' u).mul_const (y-x)).const_add x)).neg
    convert h using 1
    · rfl
    simp only [g,weight,one_mul,show x-(x+u*(y-x)) = -(u*(y-x)) by ring,sin_neg]
    have hsin (v : ℝ) : v*sinc v = sin v := by
      by_cases hv : v = 0
      · simp [hv]
      rw [sinc_of_ne_zero hv,mul_div_cancel₀ _ hv]
    rw [← hsin]
    ring
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := (0:ℝ)) (b := 1) (fun t _ => hd t) (hg.intervalIntegrable _ _)
  simp only [g,f,intervalIntegral.integral_const_mul,one_mul,zero_mul,add_zero,
    add_sub_cancel,neg_sub_neg] at h
  exact h.symm

theorem momentDiag (R₀ : ℝ → ℝ) (x : ℝ) : moment R₀ (x,x) = R₀ x / 2 := by
  simp only [moment,avg,weight,sub_self,mul_zero,sinc_zero,mul_one,add_zero,
    intervalIntegral.integral_mul_const]
  norm_num [integral_id];ring

theorem momentPos {x y : ℝ} (h : |x-y| < π) :
    0 < moment (fun _ => 1) (x,y) := by
  have hc : Continuous (fun t => weight (fun _ => 1) ((x,y),t)) :=
    (weightSmooth contDiff_const).continuous.comp (continuous_const.prodMk continuous_id)
  have hh : ∀ u ∈ Ioc (0:ℝ) 1, 0 < weight (fun _ => 1) ((x,y),u) := by
    intro u hu
    simp only [weight,mul_one]
    apply mul_pos hu.1
    apply sinc_pos
    rw [abs_mul,abs_of_pos hu.1,abs_sub_comm]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (abs_nonneg _) hu.2) h
  exact intervalIntegral.integral_pos zero_lt_one hc.continuousOn (fun t ht => (hh t ht).le)
    ⟨1,⟨zero_le_one,le_rfl⟩,hh 1 ⟨zero_lt_one,le_rfl⟩⟩

theorem momentSymm (x y : ℝ) :
    moment (fun _ => 1) (x,y) = moment (fun _ => 1) (y,x) := by
  by_cases h : y = x
  · rw [h]
  obtain ⟨G,hG,hg⟩ := Equilateral.round_exists 2
  let e := Isosceles.pt 1 0
  have he : ‖e‖ = 1 := by nlinarith [show ‖e‖^2 = 1 by simp [e,Isosceles.norm_sq],norm_nonneg e]
  have h₁ := project hG he x y
  have h₂ := project hG he y x
  simp only [roundProj hg he,sub_self,show rho G e = fun _ => 1 from funext (roundRho hG hg he)] at h₁ h₂
  rw [show (x-y)^2=(y-x)^2 by ring,← cos_neg (x-y),neg_sub] at h₂
  exact mul_left_cancel₀ (pow_ne_zero 2 (sub_ne_zero.mpr h)) (h₁.symm.trans h₂)

end MinkowskiBilliard.V3.Triangle.Regular.Edge
