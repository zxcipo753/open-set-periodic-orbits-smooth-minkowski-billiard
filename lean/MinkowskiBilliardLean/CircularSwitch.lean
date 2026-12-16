module

public import MinkowskiBilliardLean.SpecGate
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.Analytic.Order

/-! Orthogonal central directions at each switch. The two support contributions separate exactly. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff
namespace MinkowskiBilliard

namespace Circular

open Real


def C (t : ℝ) := cos t + sin t
def S (t : ℝ) := cos t - sin t
def f (t : ℝ) := sin t - t*S t
def df (t : ℝ) := sin t + t*C t
def loss (b : Bool) (x : ℝ) :=
  if b then 1 - cos x + sin x - x*cos x else cos x - 1 + x*sin x

@[simp] theorem C_zero : C 0 = 1 := by simp [C]
@[simp] theorem S_zero : S 0 = 1 := by simp [S]
@[simp] theorem f_zero : f 0 = 0 := by simp [f]
@[simp] theorem df_zero : df 0 = 0 := by simp [df]
@[simp] theorem loss_zero (b : Bool) : loss b 0 = 0 := by cases b <;> simp [loss]

theorem circle (r : ℝ) : S r ^ 2 + C r ^ 2 = 2 := by
  unfold S C
  linear_combination 2 * sin_sq_add_cos_sq r

theorem CC (x y : ℝ) : C x*C y = cos (x-y) + sin (x+y) := by
  rw [cos_sub,sin_add]; unfold C; ring

theorem SC (x y : ℝ) : S x*C y = cos (x+y) - sin (x-y) := by
  rw [cos_add,sin_sub]; unfold S C; ring

theorem sum_sin (x y : ℝ) :
    sin x*C y + sin y*C x = sin (x+y) + cos (x-y) - cos (x+y) := by
  rw [cos_sub,sin_add,cos_add]; unfold C; ring

theorem jumps (t z : ℝ) :
    C (z+t)*C (z-t) = cos (2*t)+sin (2*z) ∧
    S (z+t)*C (z-t) = cos (2*z)-sin (2*t) ∧
    S (z-t)*C (z+t) = cos (2*z)+sin (2*t) := by
  rw [CC,SC,SC,show z+t-(z-t) = 2*t by ring,show z+t+(z-t) = 2*z by ring,
    show z-t+(z+t) = 2*z by ring,show z-t-(z+t) = -(2*t) by ring,sin_neg,sub_neg_eq_add]
  exact ⟨rfl,rfl,rfl⟩

theorem separation (t z : ℝ) :
    C (z-t)*f (z+t) + C (z+t)*f (z-t) = loss false (2*t) + loss true (2*z) := by
  obtain ⟨-,h₁,h₂⟩ := jumps t z
  have h := sum_sin (z+t) (z-t)
  rw [show z+t-(z-t) = 2*t by ring,show z+t+(z-t) = 2*z by ring] at h
  simp only [f,loss,Bool.false_eq_true,↓reduceIte]
  linear_combination h - (z+t)*h₁ - (z-t)*h₂

theorem dC (t : ℝ) : HasDerivAt C (S t) t := by
  simpa only [S,C,sub_eq_add_neg,add_comm] using!
    (hasDerivAt_cos t).fun_add (hasDerivAt_sin t)

theorem dS (t : ℝ) : HasDerivAt S (-C t) t := by
  convert! (hasDerivAt_cos t).fun_sub (hasDerivAt_sin t) using 1
  unfold C; ring

theorem d_f (t : ℝ) : HasDerivAt f (df t) t := by
  convert! (hasDerivAt_sin t).fun_sub ((hasDerivAt_id' t).fun_mul (dS t)) using 1
  unfold df S; ring

theorem d_df (t : ℝ) : HasDerivAt df (2*C t - f t) t := by
  convert! (hasDerivAt_sin t).fun_add ((hasDerivAt_id' t).fun_mul (dC t)) using 1
  unfold f C; ring

end Circular
end MinkowskiBilliard
