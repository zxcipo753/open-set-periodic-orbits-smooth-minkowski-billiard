module

public import MinkowskiBilliardLean.V3.EdgeAverage
public import Mathlib.Analysis.Calculus.Deriv.Prod

@[expose] public section
noncomputable section
open Set Filter Topology Function Real
open scoped ContDiff RealInnerProductSpace
namespace MinkowskiBilliard.V3.Triangle.Regular.Edge

open Tilt

open MeasureTheory
variable {R₀ : ℝ → ℝ}
theorem weightRate (h : ContDiff ℝ ∞ R₀) (u a b : ℝ) :
    partialD (weight R₀) ((0,0),u) (a,b) =
      deriv R₀ 0 * (a*u + (b-a)*u^2) := by
  let p := fun t : ℝ => ((t*a,t*b),u)
  have hp : HasDerivAt p ((a,b),0) 0 := by
    simpa using! (((hasDerivAt_id' (0:ℝ)).mul_const a).prodMk
      ((hasDerivAt_id' (0:ℝ)).mul_const b)).prodMk (hasDerivAt_const _ u)
  have hk := ((weightSmooth h).differentiable (by norm_num) (p 0)).hasFDerivAt.comp_hasDerivAt 0 hp
  have ha := (hasDerivAt_id' (0:ℝ)).mul_const a
  have hb := (hasDerivAt_id' (0:ℝ)).mul_const b
  have hc := (hb.fun_sub ha).const_mul u
  have hd := ha.fun_add hc
  have hs : HasDerivAt sinc 0 (u*(0*b-0*a)) := by simpa using sinc_rate
  have he := ((hs.comp 0 hc).const_mul u).mul
    ((h.differentiable (by simp) _).hasDerivAt.comp 0 hd)
  have hh := hk.unique he
  simp only [p,comp_apply,zero_mul,sub_zero,mul_zero,add_zero,sinc_zero,mul_one,one_mul,
    zero_add] at hh
  change fderiv ℝ (weight R₀) ((0,0),u) ((a,b),0) = _
  rw [hh];ring

theorem momentRate (h : ContDiff ℝ ∞ R₀) (a b : ℝ) :
    fderiv ℝ (moment R₀) (0,0) (a,b) = deriv R₀ 0 * (a/6+b/3) := by
  have hc : Continuous (fun u => partialD (weight R₀) ((0,0),u)) :=
    (partialCont (weightSmooth h)).continuous.comp (continuous_const.prodMk continuous_id)
  rw [moment,avgDer ((weightSmooth h).of_le (by norm_num)),avg,
    ContinuousLinearMap.intervalIntegral_apply (hc.intervalIntegrable _ _)]
  simp_rw [weightRate h]
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_add
    (by exact (continuous_const.mul continuous_id').intervalIntegrable _ _)
    (by exact (continuous_const.mul (continuous_id'.pow 2)).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,integral_id,integral_pow]
  congr 1
  norm_num;ring

theorem momentD (h : ContDiff ℝ ∞ R₀) {x y : ℝ → ℝ} {a b : ℝ}
    (hx : HasDerivAt x a 0) (hy : HasDerivAt y b 0) (h₀ : x 0 = 0) (h₁ : y 0 = 0) :
    HasDerivAt (fun t => moment R₀ (x t,y t)) (deriv R₀ 0 * (a/6+b/3)) 0 := by
  have hp : DifferentiableAt ℝ (moment R₀) (x 0,y 0) :=
    (avgD ((weightSmooth h).of_le (by norm_num))).differentiableAt
  have ht := hp.hasFDerivAt.comp_hasDerivAt (f := fun t => (x t,y t)) 0 (hx.prodMk hy)
  rw [h₀,h₁,momentRate h] at ht
  exact ht

end MinkowskiBilliard.V3.Triangle.Regular.Edge
