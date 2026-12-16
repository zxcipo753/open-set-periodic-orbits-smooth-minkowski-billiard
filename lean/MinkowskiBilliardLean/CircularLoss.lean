module

public import MinkowskiBilliardLean.CircularSwitch

/-! Removal of the double zero of each angular loss in the sine coordinate. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff
namespace MinkowskiBilliard

namespace Circular

open Real


theorem loss_analytic (b : Bool) : AnalyticAt ℝ (loss b) 0 := by
  cases b
  · exact (analyticAt_cos.sub analyticAt_const).add (analyticAt_id.mul analyticAt_sin)
  · exact ((analyticAt_const.sub analyticAt_cos).add analyticAt_sin).sub
      (analyticAt_id.mul analyticAt_cos)

theorem loss_first (b : Bool) :
    deriv (loss b) = fun x => if b then sin x + x*sin x else x*cos x := by
  ext x
  have ha := hasDerivAt_cos x
  have hb := hasDerivAt_sin x
  have hi := hasDerivAt_id' x
  cases b
  · convert! (((ha.sub_const 1).fun_add (hi.fun_mul hb)).deriv) using 1
    simp
  · convert! ((((ha.const_sub 1).fun_add hb).fun_sub (hi.fun_mul ha)).deriv) using 1
    simp; ring

theorem loss_second (b : Bool) : iteratedDeriv 2 (loss b) 0 = 1 := by
  rw [iteratedDeriv_succ,iteratedDeriv_one,loss_first]
  cases b <;> simp

theorem loss_factor (b : Bool) :
    ∃ g : ℝ → ℝ, AnalyticAt ℝ g 0 ∧ g 0 = 1/2 ∧ ∀ x, loss b x = x^2 * g x := by
  obtain ⟨G,hG,he⟩ := (loss_analytic b).exists_eq_sum_add_pow_mul 3
  refine ⟨fun x => 1/2+x*G x,analyticAt_const.add (analyticAt_id.mul hG),by simp,?_⟩
  intro x
  rw [he]
  norm_num [Finset.sum_range_succ,iteratedDeriv_zero,iteratedDeriv_one,loss_first,loss_second,
    Nat.factorial]
  ring

theorem sin_factor :
    ∃ g : ℝ → ℝ, AnalyticAt ℝ g 0 ∧ g 0 = 1 ∧ ∀ x, sin x = x * g x := by
  obtain ⟨G,hG,he⟩ := (analyticAt_sin (x := 0)).exists_eq_sum_add_pow_mul 2
  refine ⟨fun x => 1+x*G x,analyticAt_const.add (analyticAt_id.mul hG),by simp,?_⟩
  intro x
  rw [he]
  norm_num [Finset.sum_range_succ,iteratedDeriv_zero,iteratedDeriv_one,(hasDerivAt_sin 0).deriv]
  ring

theorem smooth_division (b : Bool) :
    ∃ g : ℝ → ℝ, g 0 = 1/2 ∧
      ∀ᶠ x in 𝓝 (0:ℝ), ContDiffAt ℝ ∞ g x ∧ loss b (arcsin x) = x^2 * g x := by
  obtain ⟨G,hG,hG₀,hg⟩ := loss_factor b
  obtain ⟨H,hH,hH₀,hh⟩ := sin_factor
  have hp : H 0 ≠ 0 := hH₀.trans_ne one_ne_zero
  have ht : Tendsto arcsin (𝓝 0) (𝓝 0) := by simpa using continuous_arcsin.tendsto 0
  refine ⟨fun x => G (arcsin x) / H (arcsin x)^2,by simp [hG₀,hH₀],?_⟩
  filter_upwards [ht.eventually hG.eventually_analyticAt,ht.eventually hH.eventually_analyticAt,
    ht.eventually (hH.continuousAt.eventually_ne hp),Ioo_mem_nhds (by norm_num : (-1:ℝ)<0)
      (by norm_num : (0:ℝ)<1)] with x hg' hh' hne hx
  have hd : ContDiffAt ℝ ∞ arcsin x := contDiffAt_arcsin hx.1.ne' hx.2.ne
  refine ⟨(hg'.contDiffAt.comp x hd).div ((hh'.contDiffAt.comp x hd).pow 2) (pow_ne_zero _ hne),?_⟩
  have he : x = arcsin x * H (arcsin x) := (sin_arcsin hx.1.le hx.2.le).symm.trans (hh _)
  rw [hg]
  conv_rhs => lhs; rw [he]
  field_simp

def coeff (b : Bool) : ℝ → ℝ := (smooth_division b).choose

@[simp] theorem coeff_zero (b : Bool) : coeff b 0 = 1/2 := (smooth_division b).choose_spec.1

theorem coeff_law (b : Bool) :
    ∀ᶠ x in 𝓝 (0:ℝ), ContDiffAt ℝ ∞ (coeff b) x ∧ loss b (arcsin x) = x^2 * coeff b x :=
  (smooth_division b).choose_spec.2

end Circular
end MinkowskiBilliard
