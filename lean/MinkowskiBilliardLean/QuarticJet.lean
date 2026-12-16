module

public import MinkowskiBilliardLean.BlockFrame

/-! First and second derivatives of a covector patch determined by its restrictions to straight lines. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff
namespace MinkowskiBilliard

namespace Blocks


def quartic (a b c d e t : ℝ) := a + t*b + t^2*c + t^3*d + t^4*e
def slope (b c d e t : ℝ) := b + 2*t*c + 3*t^2*d + 4*t^3*e

theorem quartic_deriv (a b c d e t : ℝ) :
    HasDerivAt (quartic a b c d e) (slope b c d e t) t := by
  have ht := hasDerivAt_id' t
  have hh := (((((ht.mul_const b).const_add a).add ((ht.fun_pow 2).mul_const c)).add
    ((ht.fun_pow 3).mul_const d)).add ((ht.fun_pow 4).mul_const e))
  convert hh using 1 <;> try rfl
  unfold slope
  norm_num

theorem slope_zero (b c d e : ℝ) : HasDerivAt (slope b c d e) (2*c) 0 := by
  have ht := hasDerivAt_id' (0:ℝ)
  have hh := ((((ht.const_mul 2).mul_const c).const_add b).add
    (((ht.fun_pow 2).const_mul 3).mul_const d)).add (((ht.fun_pow 3).const_mul 4).mul_const e)
  convert hh using 1 <;> try rfl
  norm_num

variable {P X : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup X] [NormedSpace ℝ X]

theorem covector_jet {q : P → X →L[ℝ] ℝ} (h : ContDiff ℝ ∞ q) {u : P} {y : X}
    {a b c d e : ℝ} (he : ∀ t : ℝ, q (t • u) y = quartic a b c d e t) :
    fderiv ℝ q 0 u y = b ∧ fderiv ℝ (fderiv ℝ q) 0 u u y = 2*c := by
  have ht (t : ℝ) : HasDerivAt (fun s : ℝ => s • u) u t := by
    simpa using (hasDerivAt_id' t).smul_const u
  have hs (t : ℝ) : fderiv ℝ q (t • u) u y = slope b c d e t := by
    have hd := ((h.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t (ht t)).clm_apply
      (hasDerivAt_const t y)
    have hh := hd.unique ((quartic_deriv a b c d e t).congr_of_eventuallyEq (Eventually.of_forall he))
    simpa using hh
  refine ⟨by simpa [slope] using hs 0,?_⟩
  have hd : ContDiff ℝ 1 (fderiv ℝ q) := h.fderiv_right (by simp)
  have hd' := ((((hd.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt 0
    (ht 0)).clm_apply (hasDerivAt_const 0 u)).clm_apply (hasDerivAt_const 0 y))
  have hh := hd'.unique ((slope_zero b c d e).congr_of_eventuallyEq (Eventually.of_forall hs))
  simpa using hh

end Blocks
end MinkowskiBilliard
