module

public import MinkowskiBilliardLean.V3.EndpointDensity

/-! The normalized direction of a real chord is the corresponding ratio of partial derivatives of the parameter equation. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff
namespace MinkowskiBilliard.V3.Chord
open MvPolynomial

open Triangle
open scoped RealInnerProductSpace

variable {d : ℕ} {D Ω A : Set (V d)} {w v : V d}
  {p : MvPolynomial (Fin d) ℂ} {i : Fin d} {F : Gauge d}
  {U : Set (State d)} {X W Y : State d → V d}

theorem normal_ratios (hd : 2 ≤ d) (hD : Domain D) (hw : w ∈ frontier D)
    (hv : Directed D w v)
    (he : ∀ᶠ z in 𝓝 w, z ∈ frontier D → eval (complexPoint z) p = 0)
    (hi : eval (complexPoint w) (pderiv i p) ≠ 0) :
    v i ≠ 0 ∧ ∀ j, (v j : ℂ) / (v i : ℂ) =
      eval (complexPoint w) (pderiv j p) / eval (complexPoint w) (pderiv i p) := by
  obtain ⟨g,hg,t,ht,et⟩ := hv
  obtain ⟨B⟩ := wall_exists hd hD hw
  let L := fderiv ℂ (valueAt p) (complexPoint w)
  have hL (u : Triangle.U d) : L (toComplex d (fderiv ℝ B.pt 0 u)) = 0 := by
    have h := (complex_tangent B he u).self_of_nhds
    rw [B.base] at h
    exact h
  obtain ⟨r,hr⟩ : ∃ r, fderiv ℝ g w r ≠ 0 := by
    by_contra! hn
    exact hg.2.1 (ContinuousLinearMap.ext hn)
  have hvr : ⟪v,r⟫ ≠ 0 := by
    rw [← innerSL_apply_apply ℝ,et,smul_apply,smul_eq_mul]
    exact mul_ne_zero ht hr
  have e (j : Fin d) :
      eval (complexPoint w) (pderiv j p) * (⟪v,r⟫ : ℂ) = (v j : ℂ) * L (toComplex d r) := by
    obtain ⟨u,s,hu⟩ := B.span hd hD hg hr (EuclideanSpace.single j 1)
    have hz := B.tangent hD B.smooth (show Defining D (B.pt 0) g by rwa [B.base]) u
    rw [B.base] at hz
    have h₁ : v j = s * ⟪v,r⟫ := by
      have h : ⟪v,fderiv ℝ B.pt 0 u⟫ = 0 := by
        rw [← innerSL_apply_apply ℝ,et,smul_apply,hz,smul_zero]
      have h' := congrArg (innerSL ℝ v) hu
      simpa [inner_add_right,real_inner_smul_right,h,EuclideanSpace.inner_single_right] using h'
    have h₂ : eval (complexPoint w) (pderiv j p) = (s:ℂ) * L (toComplex d r) := by
      rw [← eval_partial,← complex_axis,hu,map_add,map_smul,map_add,hL,zero_add]
      exact (L.restrictScalars ℝ).map_smul s _ |>.trans Complex.real_smul
    rw [h₁,h₂,Complex.ofReal_mul]
    ring
  have h₀ : v i ≠ 0 := by
    intro h
    have h' := e i
    rw [h,Complex.ofReal_zero,zero_mul] at h'
    exact mul_ne_zero hi (Complex.ofReal_ne_zero.mpr hvr) h'
  refine ⟨h₀,fun j => (div_eq_div_iff (Complex.ofReal_ne_zero.mpr h₀) hi).mpr ?_⟩
  apply mul_right_cancel₀ (Complex.ofReal_ne_zero.mpr hvr)
  linear_combination (v j : ℂ) * e i - (v i : ℂ) * e j

theorem Incidence.ratios (h : Incidence F U Ω D X W Y) (hd : 2 ≤ d)
    (hw : Equation (W '' U) p) {s : State d} (hs : s ∈ U)
    (hi : eval (complexPoint (W s)) (pderiv i p) ≠ 0) :
    (X s - Y s) i ≠ 0 ∧ ∀ j, ((X s - Y s) j : ℂ) / ((X s - Y s) i : ℂ) =
      eval (complexPoint (W s)) (pderiv j p) / eval (complexPoint (W s)) (pderiv i p) := by
  refine normal_ratios hd h.other (h.hit.parameter s hs) (h.hit.direction s hs) ?_ hi
  filter_upwards [(h.covers s hs).2] with z hz hf
  obtain ⟨t,ht,rfl⟩ := hz hf
  exact hw.vanish (mem_image_of_mem _ ht.1)

end MinkowskiBilliard.V3.Chord
