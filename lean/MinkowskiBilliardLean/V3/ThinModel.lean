module

public import MinkowskiBilliardLean.V3.RigidityCriteria
public import MinkowskiBilliardLean.V3.NormStability

/-! Coordinates for thin isosceles triangles. Both long sides have norm one. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff RealInnerProductSpace
namespace MinkowskiBilliard.V3.Triangle.Isosceles



abbrev E := V 2
def X : E →L[ℝ] ℝ := EuclideanSpace.proj 0
def Y : E →L[ℝ] ℝ := EuclideanSpace.proj 1
def pt (x y : ℝ) : E := !₂[x,y]
@[simp] theorem px (x y : ℝ) : X (pt x y) = x := rfl
@[simp] theorem py (x y : ℝ) : Y (pt x y) = y := rfl

theorem coords {u v : E} (hx : X u = X v) (hy : Y u = Y v) : u = v := by
  ext i
  fin_cases i
  · exact hx
  exact hy

theorem norm_sq (u : E) : ‖u‖^2 = (X u)^2 + (Y u)^2 := by
  rw [EuclideanSpace.norm_eq,Fin.sum_univ_two,Real.sq_sqrt (by positivity)]
  simp only [Real.norm_eq_abs,sq_abs]
  rfl

def k (s : ℝ) := 1-s^2
def ratio (s : ℝ) := s*(1-2*s)/(1+s-3*s^2)
def p (s : ℝ) := (1-ratio s)/2
def Hs (s : ℝ) := k s * (1+s-3*s^2)/(1-2*s)

def Small (s : ℝ) := 0 < s ∧ s < 1/8

namespace Small
variable {s : ℝ} (h : Small s)
include h

theorem den : 0 < 1+s-3*s^2 := by nlinarith [h.1,h.2]
theorem kp : 0 < k s := by unfold k; nlinarith [h.1,h.2]
theorem sp : 0 < 1-s := by linarith [h.2]
theorem rp : 0 < ratio s := div_pos (mul_pos h.1 (by linarith [h.2])) h.den
theorem pp : 1/4 < p s ∧ p s < 1/2 := by
  have hr : ratio s < 1/2 := (div_lt_iff₀ h.den).mpr (by nlinarith [h.1,h.2])
  unfold p
  constructor <;> linarith [h.rp]
theorem hp : 0 < Hs s := div_pos (mul_pos h.kp h.den) (by linarith [h.2])
theorem link : Hs s * ratio s = k s * s := by
  have ha := h.den
  have hb : 0 < 1-2*s := by linarith [h.2]
  unfold Hs ratio
  rw [div_mul_eq_mul_div,← mul_div_assoc,div_eq_iff hb.ne',div_eq_iff ha.ne']
  ring

theorem tune : ratio s * (1+s-3*s^2) = s*(1-2*s) := div_mul_cancel₀ _ h.den.ne'

end Small

def a (s : ℝ) := pt (-1/2) (-s)
def b := pt (1/2) 0
def c (s : ℝ) := pt (-1/2) s
def v (s : ℝ) := pt 1 s
def w (s : ℝ) := pt (-1) s
def z := pt 0 (-1)

theorem ab (s : ℝ) : b - a s = v s := by apply coords <;> simp [a,b,v]; ring
theorem bc (s : ℝ) : c s - b = w s := by apply coords <;> simp [b,c,w]; ring
theorem ca (s : ℝ) : a s - c s = (2*s) • z := by
  apply coords <;> simp [a,c,z]; ring

def quad (l : ℝ) (u : E) := l * X u ^ 2 + Y u ^ 2

def Fits (F : Gauge 2) (s : ℝ) : Prop :=
  (∀ᶠ x in 𝓝 (v s), F x ^ 2 = quad (k s) x) ∧
  (∀ᶠ x in 𝓝 (w s), F x ^ 2 = quad (k s) x) ∧
  (∀ᶠ x in 𝓝 z, F x ^ 2 = quad (Hs s) x)

end MinkowskiBilliard.V3.Triangle.Isosceles
