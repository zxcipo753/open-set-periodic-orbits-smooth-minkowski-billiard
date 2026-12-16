module

public import MinkowskiBilliardLean.V3.SmoothLocus

/-! Analytic implicit lifts and contact curves at a smooth complex point. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff
namespace MinkowskiBilliard.V3.Chord
open MvPolynomial

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  [FiniteDimensional ℂ E] {f : E → ℂ} {x v : E}

theorem implicit_scalar {H : E × ℂ → ℂ}
    (ha : AnalyticAt ℂ H (x,0)) (hz : H (x,0) = 0)
    (ht : fderiv ℂ H (x,0) (0,1) ≠ 0) :
    ∃ T : E → ℂ, T x = 0 ∧ AnalyticAt ℂ T x ∧
      ∀ᶠ z in 𝓝 x, H (z,T z) = 0 ∧
        ∀ w : E, fderiv ℂ H (z,T z) (w,0) = 0 → fderiv ℂ T z w = 0 := by
  obtain ⟨P,hp,hs,he,-⟩ := projection ha hz ht
  let L := fun z : E => (z-x,(0:ℂ))
  have hl : AnalyticAt ℂ L x := (analyticAt_id.fun_sub analyticAt_const).prod analyticAt_const
  have h0 : L x = 0 := by simp [L]
  let T := fun z => (P (L z)).2
  have hT : AnalyticAt ℂ T x := analyticAt_snd.comp (f := P ∘ L)
    ((show AnalyticAt ℂ P (L x) by rwa [h0]).comp hl)
  have hx : T x = 0 := by simp [T,h0,hp]
  have heq : ∀ᶠ z in 𝓝 x, H (z,T z) = 0 := by
    filter_upwards [hl.continuousAt.tendsto.eventually (h0.symm ▸ he :
      ∀ᶠ y in 𝓝 (L x), H (P y) = 0 ∧ ∃ a : ℂ, P y = (x,0)+y+a • (0,1))] with z h
    obtain ⟨a,ea⟩ := h.2
    have e : (z,T z) = P (L z) := Prod.ext (by simp [ea,L]) rfl
    rw [e]
    exact h.1
  have hlim : Tendsto (fun z => (z,T z)) (𝓝 x) (𝓝 (x,0)) :=
    (tendsto_id.prodMk_nhds hT.continuousAt.tendsto).mono_right (by rw [hx])
  have hn := (ha.fderiv.continuousAt.clm_apply continuousAt_const).eventually_ne ht
  refine ⟨T,hx,hT,?_⟩
  filter_upwards [eventually_eventually_nhds.mpr heq,hlim.eventually hn,
    hlim.eventually ha.eventually_analyticAt,hT.eventually_analyticAt] with z h hne hH hT'
  refine ⟨h.self_of_nhds,fun w hw => ?_⟩
  have hh := hH.differentiableAt.hasFDerivAt.comp (f := fun z => (z,T z)) z
    ((hasFDerivAt_id (𝕜 := ℂ) z).prodMk hT'.differentiableAt.hasFDerivAt)
  have e : fderiv ℂ H (z,T z) (w,fderiv ℂ T z w) = 0 :=
    DFunLike.congr_fun (hh.unique ((hasFDerivAt_const (0:ℂ) z).congr_of_eventuallyEq h)) w
  rw [show (w,fderiv ℂ T z w) = (w,(0:ℂ)) + fderiv ℂ T z w • ((0:E),(1 : ℂ)) by simp,
    map_add,hw,zero_add,map_smul,smul_eq_mul] at e
  exact (mul_eq_zero.mp e).resolve_right hne

omit [CompleteSpace E] [FiniteDimensional ℂ E] in
theorem wall_curve (hf : AnalyticAt ℂ f x) (hx : f x = 0)
    (hr : fderiv ℂ f x ≠ 0) (hv : fderiv ℂ f x v = 0) :
    ∃ Y : ℂ → E, Y 0 = x ∧ AnalyticAt ℂ Y 0 ∧ HasDerivAt Y v 0 ∧
      ∀ᶠ t in 𝓝 0, f (Y t) = 0 := by
  obtain ⟨u,hu⟩ : ∃ u, fderiv ℂ f x u ≠ 0 := by
    by_contra! h
    exact hr (ContinuousLinearMap.ext h)
  let J := fun a : ℂ × ℂ => x + a.1 • v + a.2 • u
  have h0 : J (0,0) = x := by simp [J]
  have hj : AnalyticAt ℂ J (0,0) :=
    (analyticAt_const.fun_add (analyticAt_fst.fun_smul analyticAt_const)).fun_add
      (analyticAt_snd.fun_smul analyticAt_const)
  have hh : AnalyticAt ℂ f (J (0,0)) := h0.symm ▸ hf
  have hd := hh.differentiableAt.hasFDerivAt.comp (f := J) (0,0)
    (((hasFDerivAt_fst.smul_const v).const_add x).add (hasFDerivAt_snd.smul_const u))
  have de (a b : ℂ) : fderiv ℂ (f ∘ J) (0,0) (a,b) = fderiv ℂ f x (a • v + b • u) := by
    rw [hd.fderiv,h0]
    rfl
  obtain ⟨T,ht,ha,he⟩ := implicit_scalar (hh.comp hj) (by simp [h0,hx])
    (by simpa only [de,zero_smul,one_smul,zero_add] using hu)
  have hT : HasDerivAt T 0 0 := by
    have e := he.self_of_nhds.2 1 (by rw [ht,de,one_smul,zero_smul,add_zero,hv])
    simpa only [e] using ha.differentiableAt.hasFDerivAt.hasDerivAt
  refine ⟨fun t => x + t • v + T t • u,by simp [ht],
    (analyticAt_const.fun_add (analyticAt_id.fun_smul analyticAt_const)).fun_add
      (ha.fun_smul analyticAt_const),?_,he.mono fun _ h => h.1⟩
  simpa using! ((((hasDerivAt_id' (0:ℂ)).smul_const v).const_add x).add (hT.smul_const u))

end MinkowskiBilliard.V3.Chord
