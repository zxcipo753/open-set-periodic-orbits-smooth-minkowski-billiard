module

public import MinkowskiBilliardLean.V3.ThinFit

/-! The three momentum covectors and the homogeneous vertical chord germ. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff RealInnerProductSpace
namespace MinkowskiBilliard.V3.Triangle.Isosceles



variable {s : ℝ} {F : Gauge 2}

theorem quadratic_unit {u : E} {l : ℝ} (hf : ∀ᶠ x in 𝓝 u, F x^2 = quad l x)
    (hu : quad l u = 1) : F u = 1 := by
  nlinarith [hf.self_of_nhds,apply_nonneg F u]

theorem quadratic_momentum (hF : SmoothNorm F) {u : E} {l : ℝ}
    (hf : ∀ᶠ x in 𝓝 u, F x^2 = quad l x) (hu : F u = 1) (t : E) :
    momentum F u t = l * X u * X t + Y u * Y t := by
  have hn : u ≠ 0 := by intro e;rw [e,map_zero] at hu;norm_num at hu
  have h := (hF.diff hn).hasFDerivAt
  have hx := X.hasFDerivAt (x := u)
  have hy := Y.hasFDerivAt (x := u)
  have he := DFunLike.congr_fun ((h.mul h).unique
    ((((hx.mul hx).const_smul l).add (hy.mul hy)).congr_of_eventuallyEq (by
      filter_upwards [hf] with x h'
      change F x * F x = l * (X x * X x) + Y x * Y x
      simpa only [pow_two,quad] using h'))) t
  simp only [add_apply,smul_apply,smul_eq_mul,hu] at he
  unfold momentum
  linarith

namespace Fits
variable (h : Fits F s)
include h

theorem unitV : F (v s) = 1 := quadratic_unit h.1 (by simp [quad,v,k])
theorem unitW : F (w s) = 1 := quadratic_unit h.2.1 (by simp [quad,w,k])
theorem unitZ : F z = 1 := quadratic_unit h.2.2 (by simp [quad,z])

theorem momV (hF : SmoothNorm F) (t : E) : momentum F (v s) t = k s * X t + s * Y t := by
  rw [quadratic_momentum hF h.1 h.unitV,v,px,py,mul_one]

theorem momW (hF : SmoothNorm F) (t : E) : momentum F (w s) t = -(k s) * X t + s * Y t := by
  rw [quadratic_momentum hF h.2.1 h.unitW,w,px,py,mul_neg_one]

theorem momZ (hF : SmoothNorm F) (t : E) : momentum F z t = -Y t := by
  rw [quadratic_momentum hF h.2.2 h.unitZ,z,px,py,mul_zero,zero_mul,zero_add,neg_one_mul]

theorem vertical (hs : Small s) :
    ∀ᶠ x in 𝓝 (a s - c s), F x ^ 2 = quad (Hs s) x := by
  have ht : 0 < 2*s := by linarith [hs.1]
  have he : ContinuousAt (fun x : E => (2*s)⁻¹ • x) (a s - c s) :=
    by fun_prop
  have hc := he.tendsto
  rw [show (2*s)⁻¹ • (a s - c s) = z by
    rw [ca,inv_smul_smul₀ ht.ne']] at hc
  filter_upwards [hc.eventually h.2.2] with x hx
  change F ((2*s)⁻¹ • x)^2 = _ at hx
  simp only [map_smul_eq_mul,Real.norm_of_nonneg (inv_pos.mpr ht).le,quad,map_smul,
    smul_eq_mul,mul_pow] at hx
  apply mul_left_cancel₀ (pow_ne_zero 2 (inv_ne_zero ht.ne'))
  unfold quad; linarith

end Fits

end MinkowskiBilliard.V3.Triangle.Isosceles
