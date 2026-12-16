module

public import MinkowskiBilliardLean.V3.ContactLift

/-! Varying a point of tangency in response to a moving source point. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff
namespace MinkowskiBilliard.V3.Chord
open MvPolynomial

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  [FiniteDimensional ℂ E] {f : E → ℂ} {y v x : E} {a : ℂ}

structure CurvedContact (f : E → ℂ) (y v : E) : Prop where
  zero : f y = 0
  regular : fderiv ℂ f y ≠ 0
  tangent : fderiv ℂ f y v = 0
  bend : fderiv ℂ (fderiv ℂ f) y v v ≠ 0

omit [CompleteSpace E] [FiniteDimensional ℂ E] in
theorem CurvedContact.near (h : CurvedContact f y v) (hf : AnalyticAt ℂ f y) :
    ∀ᶠ u : E × E in 𝓝 (y,v), f u.1 = 0 → fderiv ℂ f u.1 u.2 = 0 →
      CurvedContact f u.1 u.2 := by
  have hc : ContinuousAt (fun u : E × E => fderiv ℂ f u.1) (y,v) :=
    hf.fderiv.continuousAt.comp continuousAt_fst
  have hd : ContinuousAt (fun u : E × E => fderiv ℂ (fderiv ℂ f) u.1 u.2 u.2) (y,v) :=
    ((hf.fderiv.fderiv.continuousAt.comp continuousAt_fst).clm_apply
      continuousAt_snd).clm_apply continuousAt_snd
  filter_upwards [hc.eventually_ne h.regular,hd.eventually_ne h.bend] with u hu hu' h₀ h₁
  exact ⟨h₀,hu,h₁,hu'⟩

theorem contact_lift (h : CurvedContact f y v) (hf : AnalyticAt ℂ f y)
    (ha : a ≠ 0) (hx : x = y + a • v) :
    ∃ B : E → E, B x = y ∧ HasFDerivAt B (fderiv ℂ B x) x ∧ fderiv ℂ B x v = 0 ∧
      ∀ᶠ z in 𝓝 x, f (B z) = 0 ∧ fderiv ℂ f (B z) (z - B z) = 0 := by
  obtain ⟨Y,hy,hs,hd,he⟩ := wall_curve hf h.zero h.regular h.tangent
  let H := fun b : E × ℂ => fderiv ℂ f (Y b.2) (b.1 - Y b.2)
  have hF : AnalyticAt ℂ (fderiv ℂ f) (Y 0) := by rw [hy]; exact hf.fderiv
  have hY : AnalyticAt ℂ (fun b : E × ℂ => Y b.2) (x,0) := hs.comp (f := Prod.snd) (x := (x,(0:ℂ))) analyticAt_snd
  have hH : AnalyticAt ℂ H (x,0) :=
    ((hF.comp (f := fun b : E × ℂ => Y b.2) (x := (x,0)) hY).contDiffAt.clm_apply
      (analyticAt_fst.fun_sub hY).contDiffAt).analyticAt
  have dy := hd.hasFDerivAt.comp (f := Prod.snd) (x,(0:ℂ)) hasFDerivAt_snd
  have dh := (hF.differentiableAt.hasFDerivAt.comp (f := fun b : E × ℂ => Y b.2)
    (x,0) dy).clm_apply (hasFDerivAt_fst.sub dy)
  have e (w : E) (b : ℂ) : fderiv ℂ H (x,0) (w,b) =
      fderiv ℂ f y (w-b • v) + fderiv ℂ (fderiv ℂ f) y (b • v) (a • v) := by
    rw [show fderiv ℂ H (x,0) = _ from dh.fderiv]
    change fderiv ℂ f (Y 0) (w-b • v) + fderiv ℂ (fderiv ℂ f) (Y 0) (b • v) (x-Y 0) = _
    rw [hy,hx,add_sub_cancel_left]
  have ht : fderiv ℂ H (x,0) (0,1) ≠ 0 := by
    rw [e,one_smul,zero_sub,map_neg,h.tangent,neg_zero,zero_add,map_smul,smul_eq_mul]
    exact mul_ne_zero ha h.bend
  have hz : H (x,0) = 0 := by simp [H,hy,hx,h.tangent]
  obtain ⟨T,h0,hT,hk⟩ := implicit_scalar hH hz ht
  have dt := hk.self_of_nhds.2 v (by rw [h0,e]; simp [h.tangent])
  have hu : DifferentiableAt ℂ Y (T x) := by rw [h0]; exact hs.differentiableAt
  have hb := hu.hasFDerivAt.comp x hT.differentiableAt.hasFDerivAt
  refine ⟨Y ∘ T,by simp [h0,hy],hb.differentiableAt.hasFDerivAt,?_,?_⟩
  · rw [hb.fderiv,ContinuousLinearMap.comp_apply,dt,map_zero]
  have hl : Tendsto T (𝓝 x) (𝓝 0) := h0 ▸ hT.continuousAt.tendsto
  filter_upwards [hl.eventually he,hk] with z hz' hh
  exact ⟨hz',hh.1⟩

end MinkowskiBilliard.V3.Chord
