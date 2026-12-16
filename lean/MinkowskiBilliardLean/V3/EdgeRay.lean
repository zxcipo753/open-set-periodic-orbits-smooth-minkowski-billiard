module

public import MinkowskiBilliardLean.V3.EdgeOps

@[expose] public section
noncomputable section
open Set Filter Topology Function Real
open scoped ContDiff RealInnerProductSpace
namespace MinkowskiBilliard.V3.Triangle.Regular.Edge

open Tilt

def ray (e : Plane) (t : ℝ) := cos t • e + sin t • R e
variable {e : Plane}

theorem rr (e : Plane) : R (R e) = -e := by apply Isosceles.coords <;> simp
theorem rayR (e : Plane) (t : ℝ) : R (ray e t) = cos t • R e - sin t • e := by
  simp [ray,rr,sub_eq_add_neg]

@[simp] theorem ray0 (e : Plane) : ray e 0 = e := by simp [ray]

theorem rayDot (he : ‖e‖ = 1) (x y : ℝ) : ⟪ray e x,ray e y⟫ = cos (x-y) := by
  simp only [ray,inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,
    unitR he,real_inner_comm e (R e),ortho,real_inner_self_eq_norm_sq,he,cos_sub]
  ring

theorem rayDet (he : ‖e‖ = 1) (x y : ℝ) : ⟪R (ray e x),ray e y⟫ = sin (y-x) := by
  rw [rayR]
  simp only [ray,inner_sub_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,
    unitR he,real_inner_comm e (R e),ortho,real_inner_self_eq_norm_sq,he,sin_sub]
  ring

theorem rayUnit (he : ‖e‖ = 1) (x : ℝ) : ‖ray e x‖ = 1 := by
  have h := rayDot he x x
  rw [real_inner_self_eq_norm_sq,sub_self,cos_zero] at h
  nlinarith [norm_nonneg (ray e x)]

theorem rayNe (he : ‖e‖ = 1) (x : ℝ) : ray e x ≠ 0 :=
  norm_ne_zero_iff.mp ((rayUnit he x).trans_ne one_ne_zero)

theorem raySmooth (e : Plane) : ContDiff ℝ ∞ (ray e) := by unfold ray;fun_prop

theorem rayD (e : Plane) (x : ℝ) : HasDerivAt (ray e) (R (ray e x)) x := by
  convert ((hasDerivAt_cos x).smul_const e).add ((hasDerivAt_sin x).smul_const (R e)) using 1
  · rfl
  rw [rayR,neg_smul,sub_eq_add_neg,add_comm]

def rho (F : Gauge 2) (e : Plane) (t : ℝ) := r F (ray e t)
def proj (F : Gauge 2) (e : Plane) (x y : ℝ) := momentum F (ray e x) (ray e y)

variable {F : Gauge 2}
theorem rhoSmooth (hf : SmoothNorm F) (he : ‖e‖ = 1) : ContDiff ℝ ∞ (rho F e) := by
  have h : ContDiff ℝ ∞ (H F ∘ ray e) :=
    contDiff_iff_contDiffAt.mpr fun x => (H_smooth hf (rayNe he x)).comp x (raySmooth e).contDiffAt
  have k := R.contDiff.comp (raySmooth e)
  exact (h.clm_apply k).clm_apply k

theorem projD (hf : SmoothNorm F) (he : ‖e‖ = 1) (x y : ℝ) :
    HasDerivAt (fun t => proj F e t y) (rho F e x * sin (y-x)) x := by
  have h := ((hf.momentum_diff (rayNe he x)).hasFDerivAt.comp_hasDerivAt x
    (rayD e x)).clm_apply (hasDerivAt_const x (ray e y))
  rw [map_zero,add_zero,show fderiv ℝ (momentum F) (ray e x) = H F (ray e x) from rfl,
    matrix hf (rayUnit he x),rayDet he,real_inner_self_eq_norm_sq,unitR (rayUnit he x),one_pow,
    mul_one] at h
  exact h

theorem roundRho (hf : SmoothNorm F) (hr : (F : Plane → ℝ) = Norm.norm)
    (he : ‖e‖ = 1) (t : ℝ) : rho F e t = 1 := by
  rw [rho,r,round_eval hf hr (rayUnit he t),ortho,real_inner_self_eq_norm_sq,
    unitR (rayUnit he t)];norm_num

theorem roundProj (hr : (F : Plane → ℝ) = Norm.norm)
    (he : ‖e‖ = 1) (x y : ℝ) : proj F e x y = cos (x-y) := by
  rw [proj,round_unit hr (rayUnit he x),rayDot he]

end MinkowskiBilliard.V3.Triangle.Regular.Edge
