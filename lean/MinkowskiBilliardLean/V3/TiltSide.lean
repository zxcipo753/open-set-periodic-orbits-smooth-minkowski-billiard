module

public import MinkowskiBilliardLean.V3.TiltFrames

/-! Normalized side directions, relative length rates and chord Hessians along a path. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff RealInnerProductSpace
namespace MinkowskiBilliard.V3.Triangle.Tilt

variable {d : ℕ}

abbrev Mat (d : ℕ) := V d →L[ℝ] Cov d

structure Side (d : ℕ) where
  edge : ℝ → V d
  smooth : ContDiffAt ℝ ∞ edge 0
  nz : edge 0 ≠ 0

namespace Side

variable (x : Side d)

def len (s : ℝ) := ‖x.edge s‖
def dir (s : ℝ) := (x.len s)⁻¹ • x.edge s
def rate := deriv x.len 0 / x.len 0
def spin := deriv x.dir 0

theorem pos : 0 < x.len 0 := norm_pos_iff.mpr x.nz

theorem lenD : HasDerivAt x.len (x.len 0 * x.rate) 0 := by
  rw [rate,mul_div_cancel₀ _ x.pos.ne']
  exact ((x.smooth.differentiableAt (by simp)).norm ℝ x.nz).hasDerivAt

theorem dirD : HasDerivAt x.dir x.spin 0 :=
  ((x.lenD.differentiableAt.inv x.pos.ne').smul
    (x.smooth.differentiableAt (by simp))).hasDerivAt

theorem unit : ‖x.dir 0‖ = 1 := by
  rw [dir,norm_smul,Real.norm_of_nonneg (inv_pos.mpr x.pos).le]
  exact inv_mul_cancel₀ x.pos.ne'

theorem dn : x.dir 0 ≠ 0 := norm_ne_zero_iff.mp (by rw [x.unit]; norm_num)

theorem expand : x.len 0 • x.dir 0 = x.edge 0 :=
  smul_inv_smul₀ x.pos.ne' _

theorem edgeD : HasDerivAt x.edge (x.len 0 • (x.spin + x.rate • x.dir 0)) 0 := by
  rw [smul_add,smul_smul]
  apply (x.lenD.smul x.dirD).congr_of_eventuallyEq
  filter_upwards [x.lenD.continuousAt.eventually_ne x.pos.ne'] with s hs
  exact (smul_inv_smul₀ hs (x.edge s)).symm

theorem orth : ⟪x.dir 0,x.spin⟫ = 0 := by
  obtain ⟨G,hG,he⟩ := Equilateral.round_exists d
  rw [← round_unit he x.unit]
  apply ((hG.diff x.dn).hasFDerivAt.comp_hasDerivAt 0 x.dirD).unique
  apply (hasDerivAt_const _ (1 : ℝ)).congr_of_eventuallyEq
  filter_upwards [x.lenD.continuousAt.eventually_ne x.pos.ne'] with s hs
  rw [comp_apply,he,dir,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (show 0 ≤ x.len s from norm_nonneg _))]
  exact inv_mul_cancel₀ hs

variable {F : Gauge d}

theorem momentum_eq (hF : SmoothNorm F) :
    (fun t => momentum F (x.edge t)) =ᶠ[𝓝 0] fun t => momentum F (x.dir t) := by
  filter_upwards [x.smooth.continuousAt.eventually_ne x.nz] with t ht
  exact (hF.homogeneous ht (inv_pos.mpr (norm_pos_iff.mpr ht))).symm

theorem momentumD (hF : SmoothNorm F) :
    HasDerivAt (fun t => momentum F (x.edge t)) (H F (x.dir 0) x.spin) 0 :=
  ((hF.momentum_diff x.dn).hasFDerivAt.comp_hasDerivAt 0 x.dirD).congr_of_eventuallyEq
    (x.momentum_eq hF)

theorem matrix_eq (hF : SmoothNorm F) :
    ∀ᶠ t in 𝓝 0, H F (x.dir t) = x.len t • H F (x.edge t) := by
  filter_upwards [x.smooth.continuousAt.eventually_ne x.nz] with t ht
  have hp : 0 < x.len t := norm_pos_iff.mpr ht
  rw [H_scale hF ht (inv_pos.mpr hp),smul_inv_smul₀ hp.ne']
  rfl

theorem matrixD (hF : SmoothNorm F) :
    HasDerivAt (fun t => H F (x.dir t)) (fderiv ℝ (H F) (x.dir 0) x.spin) 0 :=
  ((H_smooth hF x.dn).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt 0 x.dirD

theorem ratioD (y : Side d) : HasDerivAt (fun t => x.len t / y.len t)
    (x.len 0 / y.len 0 * (x.rate - y.rate)) 0 := by
  convert x.lenD.div y.lenD y.pos.ne' using 1
  have hy := y.pos
  field_simp

end Side

end MinkowskiBilliard.V3.Triangle.Tilt
