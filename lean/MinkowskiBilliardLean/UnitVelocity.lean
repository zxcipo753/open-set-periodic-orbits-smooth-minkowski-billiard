module

public import MinkowskiBilliardLean.Immersion

/-! Positive scaling, unit-speed parametrization, and reflection by conormals. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff
namespace MinkowskiBilliard

variable {d : ℕ} {F : Gauge d} {v w : V d}

def normalized (F : Gauge d) (v : V d) := (F v)⁻¹ • v

theorem SmoothNorm.pos (hF : SmoothNorm F) (hv : v ≠ 0) : 0 < F v :=
  lt_of_le_of_ne (apply_nonneg F v) (Ne.symm (mt (hF.1 v).mp hv))

theorem SmoothNorm.unit (hF : SmoothNorm F) (hv : v ≠ 0) : F (normalized F v) = 1 := by
  rw [normalized,map_smul_eq_mul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (hF.pos hv)),
    inv_mul_cancel₀ (hF.pos hv).ne']

theorem SmoothNorm.homogeneous (hF : SmoothNorm F) (hv : v ≠ 0) {t : ℝ} (ht : 0 < t) :
    momentum F (t • v) = momentum F v := by
  have dh := (hF.diff (smul_ne_zero ht.ne' hv)).hasFDerivAt.comp v
    ((hasFDerivAt_id (𝕜 := ℝ) v).const_smul t)
  have e : (F ∘ (fun z : V d => t • z)) = t • (F : V d → ℝ) := by
    ext x
    simp [map_smul_eq_mul,Real.norm_eq_abs,abs_of_pos ht]
  have hdh := dh.congr_of_eventuallyEq (Filter.EventuallyEq.of_eq e.symm)
  have h := hdh.unique ((hF.diff hv).hasFDerivAt.const_smul t)
  ext x
  have he := DFunLike.congr_fun h x
  simpa [momentum,map_smul,ht.ne'] using he

theorem SmoothNorm.momentum_unit (hF : SmoothNorm F) (hv : v ≠ 0) :
    momentum F (normalized F v) = momentum F v :=
  hF.homogeneous hv (inv_pos.mpr (hF.pos hv))

theorem SmoothNorm.unit_smooth (hF : SmoothNorm F) (hv : v ≠ 0) :
    ContDiffAt ℝ ∞ (normalized F) v :=
  ((hF.2.2 v hv).1.inv (hF.pos hv).ne').fun_smul contDiffAt_id

theorem SmoothNorm.momentum_diff (hF : SmoothNorm F) (hv : v ≠ 0) :
    DifferentiableAt ℝ (momentum F) v :=
  ((hF.2.2 v hv).1.fderiv_right (m := 1) (by simp)).differentiableAt one_ne_zero

theorem SmoothNorm.flight_time (hF : SmoothNorm F) (hv : v ≠ 0) {t : ℝ}
    (ht : 0 < t) {x y : V d} (he : y - x = t • v) :
    ∃ s : ℝ, 0 < s ∧ y = x + s • normalized F v := by
  refine ⟨t * F v, mul_pos ht (hF.pos hv), ?_⟩
  rw [normalized,smul_smul,mul_assoc,mul_inv_cancel₀ (hF.pos hv).ne',mul_one,← he]
  abel

theorem reflection_from_jump (hF : SmoothNorm F) {Ω : Set (V d)} {x : V d}
    (hv : v ≠ 0) (hw : w ≠ 0) {g : V d → ℝ} (hg : Defining Ω x g)
    {t : ℝ} (ht : 0 < t)
    (he : momentum F v - momentum F w = t • fderiv ℝ g x)
    (hin : 0 < (momentum F v - momentum F w) v)
    (hout : (momentum F v - momentum F w) w < 0) :
    Reflects F Ω x (normalized F v) (normalized F w) := by
  rw [he,smul_apply,smul_eq_mul] at hin hout
  refine ⟨g,hg,?_,?_,?_⟩
  · rw [normalized,map_smul,smul_eq_mul]
    exact mul_pos (inv_pos.mpr (hF.pos hv)) (pos_of_mul_pos_right hin ht.le)
  · rw [normalized,map_smul,smul_eq_mul]
    exact mul_neg_of_pos_of_neg (inv_pos.mpr (hF.pos hw)) (neg_of_mul_neg_right hout ht.le)
  · intro T hT
    rw [hF.momentum_unit hv,hF.momentum_unit hw]
    apply sub_eq_zero.mp
    rw [← sub_apply,he,smul_apply,hT,smul_zero]

end MinkowskiBilliard
