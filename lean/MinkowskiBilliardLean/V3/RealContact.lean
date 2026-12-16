module

public import MinkowskiBilliardLean.V3.TangentDirections
public import MinkowskiBilliardLean.V3.SecondVariation

/-! Positive curvature of a real wall implies nonzero complex second derivative along each real tangent at a regular point of its equation. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff
namespace MinkowskiBilliard.V3.Chord
open MvPolynomial

open Triangle
variable {d : ℕ} {Ω : Set (V d)} {x : V d} {p : MvPolynomial (Fin d) ℂ}

def toComplex (d : ℕ) : V d →L[ℝ] (Fin d → ℂ) :=
  ContinuousLinearMap.pi fun i => Complex.ofRealCLM.comp (EuclideanSpace.proj i)

theorem complex_axis (i : Fin d) :
    toComplex d (EuclideanSpace.single i 1) = Pi.single i 1 := by
  ext j
  by_cases e : j = i <;> simp [toComplex,e]

theorem complex_tangent (A : Wall Ω x)
    (he : ∀ᶠ z in 𝓝 x, z ∈ frontier Ω → eval (complexPoint z) p = 0) (u : U d) :
    ∀ᶠ z in 𝓝 0, fderiv ℂ (valueAt p) (toComplex d (A.pt z))
      (toComplex d (fderiv ℝ A.pt z u)) = 0 := by
  have ht : Tendsto A.pt (𝓝 0) (𝓝 x) :=
    A.smooth.self_of_nhds.1.continuousAt.tendsto.mono_right (by rw [A.base])
  have hh : valueAt p ∘ toComplex d ∘ A.pt =ᶠ[𝓝 0] fun _ => 0 := by
    filter_upwards [ht.eventually he,A.smooth] with z hz hs
    exact hz hs.2
  filter_upwards [A.smooth,eventually_eventually_nhds.mpr hh] with z hs hz
  have hd := ((eval_analytic p _).differentiableAt.hasFDerivAt.restrictScalars ℝ).comp z
    ((toComplex d).hasFDerivAt.comp z (hs.1.differentiableAt (by simp)).hasFDerivAt)
  exact DFunLike.congr_fun (hd.unique ((hasFDerivAt_const _ _).congr_of_eventuallyEq hz)) u

theorem complex_second (A : Wall Ω x)
    (he : ∀ᶠ z in 𝓝 x, z ∈ frontier Ω → eval (complexPoint z) p = 0) (u : U d) :
    let L := fderiv ℂ (valueAt p)
    let v := toComplex d (fderiv ℝ A.pt 0 u)
    L (toComplex d x) (toComplex d (second A.pt u u)) +
      fderiv ℂ L (toComplex d x) v v = 0 := by
  let R := ContinuousLinearMap.restrictScalarsL ℂ (Fin d → ℂ) ℂ ℝ ℝ
  have hs := A.smooth.self_of_nhds.1
  have ht := (toComplex d).hasFDerivAt.comp 0 (hs.differentiableAt (by simp)).hasFDerivAt
  have hd := R.hasFDerivAt.comp 0
    (((eval_analytic p _).fderiv.differentiableAt.hasFDerivAt.restrictScalars ℝ).comp 0 ht)
  have hv := (toComplex d).hasFDerivAt.comp 0
    (((hs.fderiv_right (m := 1) (by simp)).differentiableAt one_ne_zero).hasFDerivAt.clm_apply
      (hasFDerivAt_const u 0))
  have e := DFunLike.congr_fun ((hd.clm_apply hv).unique
    ((hasFDerivAt_const _ _).congr_of_eventuallyEq (complex_tangent A he u))) u
  let L := fderiv ℂ (valueAt p)
  let v := toComplex d (fderiv ℝ A.pt 0 u)
  change L (toComplex d (A.pt 0)) (toComplex d (fderiv ℝ A.pt 0 0 + second A.pt u u)) +
    fderiv ℂ L (toComplex d (A.pt 0)) v v = 0 at e
  rwa [A.base,map_zero,zero_add] at e

theorem curved_real_contact (hd : 2 ≤ d) (hΩ : Domain Ω) (hc : Positive Ω)
    (hx : x ∈ frontier Ω) (hr : RealRegular p x)
    (he : ∀ᶠ z in 𝓝 x, z ∈ frontier Ω → eval (complexPoint z) p = 0) :
    ∃ v, CurvedContact (valueAt p) (complexPoint x) v := by
  obtain ⟨i,hi⟩ := hr
  obtain ⟨A⟩ := wall_exists hd hΩ hx
  obtain ⟨g,hg,hpos⟩ := hc x hx
  let u : U d := fun _ => 1
  have hn : fderiv ℝ A.pt 0 u ≠ 0 := by
    intro e
    have h := congrFun (A.rank (e.trans (map_zero _).symm)) ⟨0,by omega⟩
    exact one_ne_zero h
  let L := fderiv ℂ (valueAt p) (complexPoint x)
  have hl : L (Pi.single i 1) ≠ 0 := by unfold L valueAt; rwa [eval_partial]
  have ht (b : U d) : L (toComplex d (fderiv ℝ A.pt 0 b)) = 0 := by
    have h := (complex_tangent A he b).self_of_nhds
    rw [A.base] at h
    exact h
  refine ⟨_,he.self_of_nhds hx,fun h => hl (DFunLike.congr_fun h _),ht u,?_⟩
  have hv := A.tangent hΩ A.smooth (show Defining Ω (A.pt 0) g by rwa [A.base]) u
  rw [A.base] at hv
  have hh := hpos _ hn hv
  have hz : g ∘ A.pt =ᶠ[𝓝 0] fun _ => 0 := by
    have ht' : Tendsto A.pt (𝓝 0) (𝓝 x) :=
      A.smooth.self_of_nhds.1.continuousAt.tendsto.mono_right (by rw [A.base])
    filter_upwards [ht'.eventually (hg.frontier_zero hΩ.1.2.2.1),A.smooth] with z hz h
    exact hz h.2
  have ej := second_at_comp A.smooth.self_of_nhds.1
    (show ContDiffAt ℝ ∞ g (A.pt 0) by rw [A.base]; exact hg.2.2.self_of_nhds.1) u u
  have ez : second (g ∘ A.pt) = 0 := by
    unfold second
    rw [(hz.fderiv (𝕜 := ℝ)).fderiv_eq (𝕜 := ℝ)]
    simp
  rw [ez,A.base,zero_apply,zero_apply] at ej
  have hm : fderiv ℝ g x (second A.pt u u) ≠ 0 := by
    intro h
    rw [h,zero_add] at ej
    exact hh.ne ej
  intro hb
  have hk := complex_second A he u
  dsimp only at hk
  rw [show toComplex d x = complexPoint x from rfl,hb,add_zero] at hk
  obtain ⟨b,t,e⟩ := A.span hd hΩ hg hm (EuclideanSpace.single i 1)
  apply hl
  rw [← complex_axis,e,map_add,map_smul,map_add,ht,zero_add]
  change (L.restrictScalars ℝ) (t • toComplex d (second A.pt u u)) = 0
  rw [map_smul,show L.restrictScalars ℝ _ = 0 from hk,smul_zero]

end MinkowskiBilliard.V3.Chord
