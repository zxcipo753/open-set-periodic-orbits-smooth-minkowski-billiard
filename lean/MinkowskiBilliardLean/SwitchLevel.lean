module

public import MinkowskiBilliardLean.SwitchEnvelope
public import MinkowskiBilliardLean.NormalCoordinate

/-! A smooth local level function of a switch cylinder. The derivative terms from the scalar inverse cancel by the support identity. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff
namespace MinkowskiBilliard

namespace Circular

open Real

variable {m : ℕ}


def coord (j : J m) := innerSL ℝ (tanVec j 0)
def abscissa (j : J m) := coord j ∘ shift j

theorem inverse_coord (j : J m) :
    ∃ g : ℝ → ℝ, (∀ᶠ r in 𝓝 (0:ℝ), g (abscissa j r) = r) ∧
      ∀ᶠ t in 𝓝 (0:ℝ), ContDiffAt ℝ ∞ g t := by
  have he : HasDerivAt (abscissa j) 2 0 := by
    have h := (coord j).hasFDerivAt.comp_hasDerivAt 0 (d_shift j)
    rwa [show coord j (tanVec j 0) = 2 from (con_frame j 0).2.1] at h
  exact Nine.inverse_germ (Eventually.of_forall fun _ =>
    ((coord j).contDiff.comp (shift_smooth j)).contDiffAt) (by simp [abscissa])
    (by rw [he.deriv]; norm_num)

def recover (j : J m) (y : E m) := (inverse_coord j).choose (coord j y)
def level (j : J m) (y : E m) := inner ℝ (con j (recover j y)) y - f (recover j y)

theorem recover_smooth (j : J m) {y : E m}
    (h : ContDiffAt ℝ ∞ (inverse_coord j).choose (coord j y)) :
    ContDiffAt ℝ ∞ (recover j) y := h.comp y (coord j).contDiff.contDiffAt

theorem level_smooth (j : J m) : ∀ᶠ y in 𝓝 (0:E m), ContDiffAt ℝ ∞ (level j) y := by
  have ht : Tendsto (coord j) (𝓝 0) (𝓝 0) := by simpa using (coord j).continuous.tendsto 0
  filter_upwards [ht.eventually (inverse_coord j).choose_spec.2] with y hy
  have hs := recover_smooth j hy
  have hf : ContDiff ℝ ∞ f := by unfold f S; fun_prop
  exact (((con_smooth j).contDiffAt.comp y hs).inner ℝ contDiffAt_id).sub (hf.contDiffAt.comp y hs)

theorem level_diff (j : J m) (y : E m) (hs : ContDiffAt ℝ ∞ (recover j) y)
    (ht : inner ℝ (tanVec j (recover j y)) y = df (recover j y)) :
    HasFDerivAt (level j) (innerSL ℝ (con j (recover j y))) y := by
  have he := (hs.differentiableAt (by simp)).hasFDerivAt
  have hd := (((d_con j (recover j y)).hasFDerivAt.comp y he).inner ℝ
    (hasFDerivAt_id y)).fun_sub ((d_f (recover j y)).comp_hasFDerivAt y he)
  convert! hd using 1
  ext z
  simp only [sub_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.prod_apply,ContinuousLinearMap.id_apply,smul_apply,
    ContinuousLinearMap.toSpanSingleton_apply,fderivInnerCLM_apply,comp_apply,id_eq,
    real_inner_smul_left,ht,innerSL_apply_apply,smul_eq_mul]
  ring

theorem level_contact (j : J m) :
    ∀ᶠ r in 𝓝 (0:ℝ), ∀ z : E m, inner ℝ axis z = 0 → inner ℝ (e j.1) z = 0 →
      level j (shift j r + z) = 0 ∧
      HasFDerivAt (level j) (innerSL ℝ (con j r)) (shift j r + z) := by
  have ht : Tendsto (abscissa j) (𝓝 0) (𝓝 0) := by
    simpa [abscissa] using ((coord j).continuous.comp (shift_smooth j).continuous).tendsto 0
  filter_upwards [(inverse_coord j).choose_spec.1,ht.eventually (inverse_coord j).choose_spec.2]
    with r hr hs
  intro z ha he
  have hz : coord j z = 0 := (con_free j 0 ha he).2
  have hc : coord j (shift j r + z) = abscissa j r := by rw [map_add,hz,add_zero]; rfl
  have hl : recover j (shift j r + z) = r := by rw [recover,hc,hr]
  obtain ⟨hn,hu⟩ := con_free j r ha he
  obtain ⟨hv,hw⟩ := shift_support j r
  constructor
  · rw [level,hl,inner_add_right,hn,add_zero,hv,sub_self]
  have hd := level_diff j (shift j r + z) (recover_smooth j (by rwa [hc]))
    (by rw [hl,inner_add_right,hu,add_zero,hw])
  rwa [hl] at hd

end Circular
end MinkowskiBilliard
