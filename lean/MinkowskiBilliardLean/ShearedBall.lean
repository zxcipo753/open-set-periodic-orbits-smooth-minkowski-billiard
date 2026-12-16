module

public import MinkowskiBilliardLean.Immersion
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Analysis.InnerProductSpace.Calculus

/-! A ball translated separately on each line parallel to a fixed vector. The boundary stays connected. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff
namespace MinkowskiBilliard

namespace Shear

variable {d : ℕ} {w : V d} {s : V d → ℝ} {R : ℝ}

def height (w : V d) : V d →L[ℝ] ℝ := innerSL ℝ w
def base (w : V d) : V d →L[ℝ] V d :=
  ContinuousLinearMap.id ℝ _ - (height w).smulRight w

theorem base_apply (w x : V d) : base w x = x - height w x • w := rfl
theorem split (w x : V d) : base w x + height w x • w = x := sub_add_cancel _ _
theorem unit_height (hw : ‖w‖ = 1) : height w w = 1 := by
  simp [height,hw]

theorem base_w (hw : ‖w‖ = 1) : base w w = 0 := by rw [base_apply,unit_height hw,one_smul,sub_self]

theorem height_base (hw : ‖w‖ = 1) (x : V d) : height w (base w x) = 0 := by
  rw [base_apply,map_sub,map_smul,unit_height hw,smul_eq_mul,mul_one,sub_self]

theorem pythagoras (hw : ‖w‖ = 1) (x : V d) (a : ℝ) :
    ‖x - a • w‖ ^ 2 = ‖base w x‖ ^ 2 + (height w x - a)^2 := by
  rw [base_apply,norm_sub_sq_real,norm_sub_sq_real,inner_smul_right,
    inner_smul_right,real_inner_comm w x,norm_smul,norm_smul,hw,
    Real.norm_eq_abs,Real.norm_eq_abs,mul_one,mul_one,sq_abs,sq_abs]
  simp only [height,innerSL_apply_apply]
  ring

theorem base_norm_le (hw : ‖w‖ = 1) (x : V d) : ‖base w x‖ ≤ ‖x‖ := by
  have h := pythagoras hw x 0
  rw [zero_smul,sub_zero,sub_zero] at h
  nlinarith [sq_nonneg (height w x),norm_nonneg x]

def move (w : V d) (s : V d → ℝ) (x : V d) := x - s (base w x) • w

theorem move_smooth (w : V d) (hs : ContDiff ℝ ∞ s) :
    ContDiff ℝ ∞ (move w s) :=
  contDiff_id.sub ((hs.comp (base w).contDiff).smul contDiff_const)

theorem base_move (hw : ‖w‖ = 1) (s : V d → ℝ) (x : V d) : base w (move w s x) = base w x := by
  rw [move,map_sub,map_smul,base_w hw,smul_zero,sub_zero]

def equiv (hw : ‖w‖ = 1) (hs : ContDiff ℝ ∞ s) : V d ≃ₜ V d where
  toFun := move w s
  invFun := move w (-s)
  left_inv := by
    intro x
    rw [move,base_move hw,Pi.neg_apply,move,neg_smul,sub_neg_eq_add,sub_add_cancel]
  right_inv := by
    intro x
    rw [move,base_move hw,move,Pi.neg_apply,neg_smul,sub_neg_eq_add,add_sub_cancel_right]
  continuous_toFun := (move_smooth w hs).continuous
  continuous_invFun := (move_smooth w hs.neg).continuous

def region (w : V d) (s : V d → ℝ) (R : ℝ) := move w s ⁻¹' Metric.ball 0 R

theorem mem_region (x : V d) : x ∈ region w s R ↔ ‖move w s x‖ < R := by
  simp [region,Metric.mem_ball]

theorem preimage_as_image (h : V d ≃ₜ V d) (A : Set (V d)) :
    h ⁻¹' A = h.symm '' A := by
  ext y
  constructor
  · exact fun hy => ⟨h y,hy,h.symm_apply_apply y⟩
  · rintro ⟨z,hz,rfl⟩
    simpa using hz

theorem regular (hw : ‖w‖ = 1) (hs : ContDiff ℝ ∞ s) (hr : 0 < R)
    {x : V d} (hx : ‖move w s x‖ = R) :
    Defining (region w s R) x (fun y => ‖move w s y‖^2 - R^2) := by
  let g := fun y => ‖move w s y‖^2 - R^2
  have hg : ContDiff ℝ ∞ g := ((contDiff_norm_sq ℝ).comp (move_smooth w hs)).sub contDiff_const
  refine ⟨by simp [hx],?_,Eventually.of_forall fun y => ⟨hg.contDiffAt,?_⟩⟩
  · intro he
    let h := equiv hw hs
    have hd := (hg.differentiable (by simp) x).hasFDerivAt
    change fderiv ℝ g x = 0 at he
    rw [he] at hd
    have hd' : DifferentiableAt ℝ h.symm (h x) :=
      (move_smooth w hs.neg).differentiable (by simp) _
    have heq : g ∘ h.symm = fun y => ‖y‖^2 - R^2 := by
      funext y
      change ‖h (h.symm y)‖^2 - R^2 = _
      rw [h.apply_symm_apply]
    have hh : HasFDerivAt g (0 : V d →L[ℝ] ℝ) (h.symm (h x)) := by
      rw [h.symm_apply_apply]; exact hd
    have hz := hh.comp (h x) hd'.hasFDerivAt
    rw [heq] at hz
    have hv := congrArg (fun l : V d →L[ℝ] ℝ => l (h x))
      (hz.unique ((hasStrictFDerivAt_norm_sq (h x)).hasFDerivAt.sub_const (R^2)))
    have he' : ‖h x‖ = R := hx
    simp [innerSL_apply_apply,he'] at hv
    exact hr.ne' hv
  · rw [mem_region]
    constructor <;> intro h <;> nlinarith [norm_nonneg (move w s y)]

theorem table (hd : 2 ≤ d) (hw : ‖w‖ = 1) (hs : ContDiff ℝ ∞ s) (hr : 0 < R) :
    Table (region w s R) ∧ IsConnected (frontier (region w s R)) := by
  let h := equiv hw hs
  have he : region w s R = h.symm '' Metric.ball 0 R := preimage_as_image h _
  have hf : frontier (region w s R) = h.symm '' Metric.sphere 0 R := by
    rw [he,← h.symm.image_frontier,frontier_ball _ hr.ne']
  have hc := (convex_ball (0:V d) R).isConnected ⟨0,Metric.mem_ball_self hr⟩
  have hdim : 1 < Module.rank ℝ (V d) := Module.one_lt_rank_of_one_lt_finrank (by simp [V]; omega)
  refine ⟨⟨?_,?_,Metric.isOpen_ball.preimage (move_smooth w hs).continuous,?_⟩,?_⟩
  · rw [he]
    exact ((isCompact_closedBall _ R).image h.symm.continuous).isBounded.subset
      (image_mono Metric.ball_subset_closedBall)
  · rw [he]; exact hc.image _ h.symm.continuous.continuousOn
  · intro x hx
    have hx' : x ∈ frontier (h ⁻¹' Metric.ball 0 R) := hx
    rw [← h.preimage_frontier,frontier_ball _ hr.ne',mem_preimage,Metric.mem_sphere,
      dist_zero_right] at hx'
    exact ⟨_,regular hw hs hr hx'⟩
  · rw [hf]
    exact (isConnected_sphere hdim 0 hr.le).image _ h.symm.continuous.continuousOn

end Shear
end MinkowskiBilliard
