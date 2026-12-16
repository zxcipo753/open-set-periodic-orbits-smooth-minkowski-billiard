module

public import MinkowskiBilliardLean.V3.SecondVariation
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-! Restricting the cubic form of a stationary perimeter to a path tangent
to the Hessian kernel. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff
namespace MinkowskiBilliard.V3.Triangle

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem constant_third {f : ℝ → E →L[ℝ] ℝ} {p : ℝ → E} {l : ℝ → ℝ}
    (hf : ContDiffAt ℝ ∞ f 0) (hp : ContDiffAt ℝ ∞ p 0)
    (hl : ∀ᶠ t in 𝓝 0, HasDerivAt l (f t (p t)) t)
    (h0 : f 0 = 0) (h1 : fderiv ℝ f 0 = 0) (h2 : second f 1 1 (p 0) = 0) :
    VanishThrough (fun t => l t - l 0) 0 3 := by
  let g := fun t => f t (p t)
  have hh : VanishThrough g 0 2 := by
    have hd : HasFDerivAt g _ 0 := (hf.differentiableAt (by simp)).hasFDerivAt.clm_apply
      (hp.differentiableAt (by simp)).hasFDerivAt
    refine vanish_two_iff.mpr ⟨by simp [g,h0],by rw [hd.fderiv,h0,h1]; simp,?_⟩
    let F := fun t => fderiv ℝ f t 1
    let P := fun t => fderiv ℝ p t 1
    have he : (fun t => fderiv ℝ g t 1) =ᶠ[𝓝 0] fun t => f t (P t) + F t (p t) := by
      filter_upwards [(hf.of_le (show (1:ℕ∞ω) ≤ ∞ by simp)).eventually (by simp),
        (hp.of_le (show (1:ℕ∞ω) ≤ ∞ by simp)).eventually (by simp)] with t ht ht'
      have h : HasFDerivAt g _ t := (ht.differentiableAt one_ne_zero).hasFDerivAt.clm_apply
        (ht'.differentiableAt one_ne_zero).hasFDerivAt
      rw [h.fderiv]
      rfl
    have df : HasFDerivAt F _ 0 :=
      ((hf.fderiv_right (m := 1) (by simp)).differentiableAt one_ne_zero).hasFDerivAt.clm_apply
        (hasFDerivAt_const _ _)
    have dp : HasFDerivAt P _ 0 :=
      ((hp.fderiv_right (m := 1) (by simp)).differentiableAt one_ne_zero).hasFDerivAt.clm_apply
        (hasFDerivAt_const _ _)
    have dg := (((hf.differentiableAt (by simp)).hasFDerivAt.clm_apply dp).add
      (df.clm_apply (hp.differentiableAt (by simp)).hasFDerivAt)).congr_of_eventuallyEq he
    have hg : ContDiffAt ℝ ∞ g 0 := hf.clm_apply hp
    have hu := ((hg.fderiv_right (m := 1) (by simp)).differentiableAt one_ne_zero
      ).hasFDerivAt.clm_apply (hasFDerivAt_const (1:ℝ) 0)
    have h := DFunLike.congr_fun (hu.unique dg) (1:ℝ)
    change fderiv ℝ g 0 0 + second g 1 1 = f 0 _ + fderiv ℝ f 0 1 (P 0) +
      (F 0 _ + (fderiv ℝ f 0 0 + second f 1 1) (p 0)) at h
    simp only [F,h0,h1,map_zero,zero_apply,zero_add,add_zero,h2] at h
    ext
    simpa using h
  refine VanishThrough.of_fderiv (r := 2) (sub_self _) ?_
  let I := ContinuousLinearMap.id ℝ ℝ
  apply (hh.clm_comp (I.smulRight I) (hf.clm_apply hp)).congr
  filter_upwards [hl] with t ht
  rw [(ht.sub_const (l 0)).hasFDerivAt.fderiv]
  ext
  simp [I]

theorem CubicZero.path {d : ℕ} {L : Three d → ℝ} {γ : ℝ → Three d}
    (hc : CubicZero L) (hl : ContDiffAt ℝ ∞ L 0) (hs : fderiv ℝ L 0 = 0)
    (hγ : ContDiffAt ℝ ∞ γ 0) (h0 : γ 0 = 0) (hk : second L (fderiv ℝ γ 0 1) = 0) :
    VanishThrough (fun t => L (γ t) - L (γ 0)) 0 3 := by
  let p := fun t => fderiv ℝ γ t 1
  have hl' : ContDiffAt ℝ ∞ (fderiv ℝ L) (γ 0) := by rw [h0]; exact hl.fderiv_right (by simp)
  have hp : ContDiffAt ℝ ∞ p 0 := (hγ.fderiv_right (by simp)).clm_apply contDiffAt_const
  refine constant_third (l := L ∘ γ) (hl'.comp 0 hγ) hp ?_ (by rw [comp_apply,h0,hs]) ?_ ?_
  · have h : ContDiffAt ℝ ∞ L (γ 0) := by rwa [h0]
    filter_upwards [(hγ.of_le (show (1:ℕ∞ω) ≤ ∞ by simp)).eventually (by simp),
      hγ.continuousAt.eventually ((h.of_le (show (1:ℕ∞ω) ≤ ∞ by simp)).eventually (by simp))]
      with t ht h'
    exact (h'.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt t
      (ht.differentiableAt one_ne_zero).hasFDerivAt.hasDerivAt
  · rw [fderiv_comp _ (hl'.differentiableAt (by simp)) (hγ.differentiableAt (by simp)),h0]
    ext1
    exact hk
  rw [second_at_comp hγ hl',h0,add_apply]
  change second L (second γ 1 1) (p 0) + second (fderiv ℝ L) (p 0) (p 0) (p 0) = 0
  rw [hc (p 0) (p 0) (p 0) hk hk hk,add_zero]
  exact (hl.isSymmSndFDerivAt (by simp) _ _).trans (DFunLike.congr_fun hk _)

end MinkowskiBilliard.V3.Triangle
