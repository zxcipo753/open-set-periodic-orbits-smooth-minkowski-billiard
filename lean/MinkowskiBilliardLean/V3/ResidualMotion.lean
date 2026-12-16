module

public import MinkowskiBilliardLean.V3.TangentMotion

/-! Moving a tangent residual intersection with first derivative equal to the line direction and zero first derivative of the direction. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff
namespace MinkowskiBilliard.V3.Chord
open MvPolynomial

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  [FiniteDimensional ℂ E] {f g : E → ℂ} {x v : E}

def Residual (f g : E → ℂ) (z : E × E) :=
  f z.1 = 0 ∧ fderiv ℂ f z.1 ≠ 0 ∧ ∃ y, CurvedContact g y z.2 ∧
    ∃ a : ℂ, a ≠ 0 ∧ z.1 = y + a • z.2

theorem residual_motion (hf : ∀ z, AnalyticAt ℂ f z) (hg : ∀ z, AnalyticAt ℂ g z)
    (h : Residual f g (x,v)) (hv : fderiv ℂ f x v = 0) :
    ∃ P : ℂ → E × E, P 0 = (x,v) ∧ HasDerivAt P (v,0) 0 ∧
      ∀ᶠ t in 𝓝 0, Residual f g (P t) := by
  obtain ⟨hx,hr,y,hy,a,ha,he⟩ := h
  change x = y + a • v at he
  obtain ⟨X,h0,hs,hd,hX⟩ := wall_curve (hf x) hx hr hv
  obtain ⟨B,hb,hB,db,hh⟩ := contact_lift hy (hg y) ha he
  let Y := B ∘ X
  have hy0 : Y 0 = y := by simp [Y,h0,hb]
  have dy : HasDerivAt Y 0 0 := by
    have h' : HasFDerivAt B (fderiv ℂ B x) (X 0) := by rwa [h0]
    simpa only [db] using h'.comp_hasDerivAt 0 hd
  let V := fun t : ℂ => (a+t)⁻¹ • (X t - Y t)
  have hs0 : X 0 - Y 0 = a • v := by rw [h0,hy0,he,add_sub_cancel_left]
  have hv0 : V 0 = v := by simp only [V,add_zero,hs0,inv_smul_smul₀ ha]
  have dv : HasDerivAt V 0 0 := by
    have d := ((((hasDerivAt_id' (0:ℂ)).const_add a).inv (by simpa using ha)).smul
      (hd.sub dy))
    simp only [Pi.inv_apply,Pi.sub_apply,add_zero,sub_zero,hs0,smul_smul] at d
    convert d using 1
    rw [← add_smul,show a⁻¹ + -1 / a ^ 2 * a = 0 by field_simp; ring,zero_smul]
  refine ⟨fun t => (X t,V t),by simp [h0,hv0],hd.prodMk dv,?_⟩
  have ht : Tendsto X (𝓝 0) (𝓝 x) := hd.continuousAt.tendsto.mono_right (by rw [h0])
  have hlim : Tendsto (fun t => (Y t,V t)) (𝓝 0) (𝓝 (y,v)) :=
    (dy.continuousAt.tendsto.prodMk_nhds dv.continuousAt.tendsto).mono_right (by rw [hy0,hv0])
  have hn : ∀ᶠ t : ℂ in 𝓝 0, a+t ≠ 0 :=
    (continuous_const.add continuous_id).continuousAt.eventually_ne (by simpa using ha)
  filter_upwards [hX,ht.eventually ((hf x).fderiv.continuousAt.eventually_ne hr),
    ht.eventually hh,hlim.eventually (hy.near (hg y)),hn] with t ht hr' hh' hnear hn'
  refine ⟨ht,hr',Y t,hnear hh'.1 ?_,a+t,hn',?_⟩
  · change fderiv ℂ g (B (X t)) ((a+t)⁻¹ • (X t - B (X t))) = 0
    rw [map_smul,hh'.2,smul_zero]
  change X t = Y t + (a+t) • V t
  rw [show V t = _ from rfl,smul_inv_smul₀ hn',add_sub_cancel]

end MinkowskiBilliard.V3.Chord
