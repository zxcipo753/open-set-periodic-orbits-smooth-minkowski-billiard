module

public import MinkowskiBilliardLean.LineConvexity

/-! The differential of the impact map along a parametrized family, without differentiating a choice of reflection multiplier. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff
namespace MinkowskiBilliard

namespace Assembly

variable {d : ℕ} {F : Gauge d} {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

theorem momentum_radial (hF : SmoothNorm F) {v : V d} (hv : v ≠ 0) (u : V d) :
    fderiv ℝ (momentum F) v u v = 0 := by
  have he : (fun y => momentum F y y) =ᶠ[𝓝 v] (F : V d → ℝ) := by
    filter_upwards [isOpen_ne.mem_nhds hv] with y hy
    exact hF.euler hy
  have hd := (hF.momentum_diff hv).hasFDerivAt.clm_apply (hasFDerivAt_id v)
  have ha := DFunLike.congr_fun (hd.fderiv.symm.trans (he.fderiv_eq (𝕜 := ℝ))) u
  change momentum F v u + fderiv ℝ (momentum F) v u v = momentum F v u at ha
  exact add_left_cancel (ha.trans (add_zero _).symm)

theorem unit_kernel (hF : SmoothNorm F) {W : P → V d} {a u : P}
    (hw : DifferentiableAt ℝ W a) (hu : ∀ᶠ z in 𝓝 a, F (W z) = 1)
    (hd : fderiv ℝ (momentum F ∘ W) a u = 0) : fderiv ℝ W a u = 0 := by
  have hn := unit_ne_zero hu.self_of_nhds
  have h₁ : fderiv ℝ F (W a) (fderiv ℝ W a u) = 0 :=
    DFunLike.congr_fun (((hF.diff hn).hasFDerivAt.comp a hw.hasFDerivAt).unique
      ((hasFDerivAt_const (1:ℝ) a).congr_of_eventuallyEq hu)) u
  rw [fderiv_comp a (hF.momentum_diff hn) hw,ContinuousLinearMap.comp_apply] at hd
  by_contra hh
  have h := (hF.2.2 _ hn).2 _ hh
  rw [energy_hessian (hF.2.2 _ hn).1,h₁] at h
  have he : hessianDiag F (W a) (fderiv ℝ W a u) = 0 :=
    DFunLike.congr_fun hd (fderiv ℝ W a u)
  rw [he] at h
  norm_num at h

theorem derivative_line {A B : P → V d →L[ℝ] ℝ} {a u : P} (v : V d)
    (hA : DifferentiableAt ℝ A a) (hB : DifferentiableAt ℝ B a)
    (he : ∀ᶠ z in 𝓝 a, ∃ c : ℝ, A z = c • B z) (hne : B a v ≠ 0)
    (hd : fderiv ℝ A a u v = 0) (hz : fderiv ℝ B a u = 0) :
    fderiv ℝ A a u = 0 := by
  have heq : (fun z => B z v) • A =ᶠ[𝓝 a] (fun z => A z v) • B := by
    filter_upwards [he] with z h
    obtain ⟨c,hc⟩ := h
    change B z v • A z = A z v • B z
    rw [hc,smul_apply,smul_eq_mul,smul_smul,mul_comm c]
  have dl := (hB.hasFDerivAt.clm_apply (hasFDerivAt_const v a)).smul hA.hasFDerivAt
  have dr := (hA.hasFDerivAt.clm_apply (hasFDerivAt_const v a)).smul hB.hasFDerivAt
  have hv := DFunLike.congr_fun (dl.unique (dr.congr_of_eventuallyEq heq)) u
  simp only [add_apply,smul_apply,ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.comp_apply,ContinuousLinearMap.flip_apply,zero_apply,map_zero,
    hd,hz,zero_smul,smul_zero,add_zero] at hv
  exact (smul_eq_zero.mp hv).resolve_left hne

theorem next_momentum (hF : SmoothNorm F)
    {X W : P → V d} {p : P → V d →L[ℝ] ℝ} {g : V d → ℝ} {a u : P}
    (hx : DifferentiableAt ℝ X a) (hw : DifferentiableAt ℝ W a)
    (hp : DifferentiableAt ℝ p a) (hg : ContDiffAt ℝ ∞ g (X a))
    (hn : W a ≠ 0) (hcross : fderiv ℝ g (X a) (W a) ≠ 0)
    (he : ∀ᶠ z in 𝓝 a, ∃ c : ℝ, p z - momentum F (W z) = c • fderiv ℝ g (X z))
    (hdx : fderiv ℝ X a u = 0) (hdp : fderiv ℝ p a u = 0) :
    fderiv ℝ (momentum F ∘ W) a u = 0 := by
  have hb : DifferentiableAt ℝ (fderiv ℝ g) (X a) :=
    (hg.fderiv_right (by simp : (1:ℕ∞ω)+1 ≤ ∞)).differentiableAt one_ne_zero
  have hq := (hF.momentum_diff hn).comp a hw
  have hd : fderiv ℝ (p - momentum F ∘ W) a u = 0 := by
    apply derivative_line (W a) (hp.sub hq) (hb.comp a hx) he hcross
    · rw [fderiv_sub hp hq,sub_apply,hdp,zero_sub,neg_apply,
        fderiv_comp a (hF.momentum_diff hn) hw,ContinuousLinearMap.comp_apply,
        momentum_radial hF hn,neg_zero]
    · rw [fderiv_comp a hb hx,ContinuousLinearMap.comp_apply,hdx,map_zero]
  rw [fderiv_sub hp hq,sub_apply,hdp,zero_sub,neg_eq_zero] at hd
  exact hd

end Assembly
end MinkowskiBilliard
