module

public import MinkowskiBilliardLean.V3.EdgeConvergence
public import MinkowskiBilliardLean.V3.EdgeDiagonal

@[expose] public section
noncomputable section
open Set Filter Topology Function Real
open scoped ContDiff RealInnerProductSpace
namespace MinkowskiBilliard.V3.Triangle.Regular.Edge

open Tilt

structure Tang (f : ℝ → ℝ) (x v : ℝ) : Prop where
  val : f 0 = x
  rate : HasDerivAt f v 0

namespace Tang
variable {f g : ℝ → ℝ} {x v y w : ℝ}
theorem add (h : Tang f x v) (k : Tang g y w) : Tang (fun t => f t + g t) (x+y) (v+w) :=
  ⟨congrArg₂ (·+·) h.val k.val,h.rate.fun_add k.rate⟩
theorem sub (h : Tang f x v) (k : Tang g y w) : Tang (fun t => f t - g t) (x-y) (v-w) :=
  ⟨congrArg₂ (·-·) h.val k.val,h.rate.fun_sub k.rate⟩
theorem mul (h : Tang f x v) (k : Tang g y w) :
    Tang (fun t => f t * g t) (x*y) (v*y+x*w) :=
  ⟨congrArg₂ (·*·) h.val k.val,by rw [← h.val,← k.val];exact h.rate.fun_mul k.rate⟩
theorem div (h : Tang f x v) (k : Tang g y w) (hy : y ≠ 0) :
    Tang (fun t => f t / g t) (x/y) ((v*y-x*w)/y^2) :=
  ⟨congrArg₂ (·/·) h.val k.val,by rw [← h.val,← k.val];exact h.rate.fun_div k.rate (k.val.trans_ne hy)⟩
theorem const (x : ℝ) : Tang (fun _ => x) x 0 := ⟨rfl,hasDerivAt_const _ _⟩
theorem sin (h : Tang f 0 v) : Tang (fun t => Real.sin (f t)) 0 v := by
  refine ⟨by simp [h.val],?_⟩
  simpa only [h.val,cos_zero,one_mul] using h.rate.sin
theorem sinc (h : Tang f 0 v) : Tang (fun t => Real.sinc (f t)) 1 0 := by
  refine ⟨by simp [h.val],?_⟩
  have hs : HasDerivAt Real.sinc 0 (f 0) := h.val.symm ▸ sinc_rate
  simpa only [zero_mul] using! hs.comp 0 h.rate
theorem diff (h : Tang f 0 v) (k : Tang g 0 w) : Tang (fun t => f t - g t) 0 (v-w) :=
  by simpa only [sub_zero] using h.sub k
theorem eq (h : Tang f x v) {a b : ℝ} (ha : x = a) (hb : v = b) : Tang f a b :=
  by rwa [← ha,← hb]
end Tang

namespace Model
variable (m : Model)
def f0 := m.P 0 0
def l0 := momentum m.F m.e (R m.e)
def j0 := deriv m.L 0
def eta := 8*m.f0^2*(m.L 0*m.l0 + m.f0*m.j0/3)
variable {x y : ℝ → ℝ} {a b : ℝ}

theorem projTang (hx : Tang x 0 a) (hy : Tang y 0 b) :
    Tang (fun t => m.P (x t) (y t)) m.f0 (m.l0*b) := by
  refine ⟨by rw [hx.val,hy.val];rfl,?_⟩
  have hp := ((m.ok.momentum_diff (rayNe m.unit (x 0))).hasFDerivAt.comp_hasDerivAt (f := ray m.e ∘ x) 0
    ((rayD m.e (x 0)).scomp 0 hx.rate)).clm_apply ((rayD m.e (y 0)).scomp 0 hy.rate)
  simp only [comp_apply,hx.val,hy.val,ray0,map_smul,smul_apply,smul_eq_mul,
    show fderiv ℝ (momentum m.F) m.e = H m.F m.e from rfl,
    show H m.F m.e (R m.e) m.e = 0 from Assembly.momentum_radial m.ok (norm_ne_zero_iff.mp (m.unit.trans_ne one_ne_zero)) _,
    mul_zero,zero_add] at hp
  rw [mul_comm]
  exact hp

theorem sumTang (hx : Tang x 0 a) (hy : Tang y 0 b) {z : ℝ → ℝ} {c : ℝ}
    (hz : Tang z 0 c) :
    Tang (fun t => m.P (x t) (z t) + m.P (y t) (z t)) (2*m.f0) (2*m.l0*c) :=
  ((m.projTang hx hz).add (m.projTang hy hz)).eq (by ring) (by ring)
theorem radTang (hx : Tang x 0 a) :
    Tang (fun t => m.L (x t)) (m.L 0) (m.j0*a) := by
  refine ⟨by rw [hx.val],?_⟩
  have h : DifferentiableAt ℝ m.L (x 0) := (rhoSmooth m.ok m.unit).differentiable (by simp) _
  have k := h.hasDerivAt.comp 0 hx.rate
  rw [hx.val] at k
  exact k
theorem avgTang (hx : Tang x 0 a) (hy : Tang y 0 b) :
    Tang (fun t => moment m.L (x t,y t)) (m.L 0/2) (m.j0*(a/6+b/3)) := by
  refine ⟨by rw [hx.val,hy.val,momentDiag],?_⟩
  exact momentD (rhoSmooth m.ok m.unit) hx.rate hy.rate hx.val hy.val

theorem tailTang (hx : Tang x 0 a) (hy : Tang y 0 b) :
    Tang (fun t => (x t-y t)*moment m.L (x t,y t) / sinc (x t-y t)) 0 ((a-b)*m.L 0/2) :=
  (((hx.diff hy).mul (m.avgTang hx hy)).div (hx.diff hy).sinc one_ne_zero).eq (by ring) (by ring)
end Model

end MinkowskiBilliard.V3.Triangle.Regular.Edge
