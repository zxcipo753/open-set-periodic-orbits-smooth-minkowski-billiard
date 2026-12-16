module

public import MinkowskiBilliardLean.V3.PlanarCurvature

/-! Perimeter-scaled planar curvature is stationary to second order along every smooth fixed-contact path. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff
namespace MinkowskiBilliard.V3.Triangle


variable {r : ℕ} {Ω : Set (V 2)} {F : Gauge 2} {a b c : State 2}
  {A : Wall Ω a.1} {B : Wall Ω b.1} {C : Wall Ω c.1} {Z : Two 2 → U 2}

def scaledRatio (F : Gauge 2) {i j k : V 2} (A : Wall Ω i) (B : Wall Ω j) (C : Wall Ω k)
    (Z : Two 2 → U 2) (v : V 2) (y : U 2) : ℝ :=
  length F A B C (graph Z (0,y)) * geometricRatio F A B C Z v y

theorem scaled_jet (hF : SmoothNorm F) (hΩ : Domain Ω)
    (ha : Step F Ω a b) (hb : Step F Ω b c) (hc : Step F Ω c a)
    (h : Stationary F A B C (graph Z) 0 (r+1)) :
    let R := scaledRatio F A B C Z c.2
    ContDiffAt ℝ ∞ R 0 ∧ VanishThrough (fun y => R y - R 0) 0 r := by
  have hz : Z 0 = 0 := congrArg (fun q : Three 2 => q.2.2) h.base
  have hs : ContDiffAt ℝ ∞ Z 0 := h.smooth.snd.snd
  have hl := length_smooth hF ha hb hc A B C
  have hL : ContDiffAt ℝ ∞ (length F A B C ∘ graph Z) 0 :=
    (show ContDiffAt ℝ ∞ (length F A B C) (graph Z 0) by rw [h.base]; exact hl).comp 0 h.smooth
  have hτ : ContDiffAt ℝ ∞ (fun y : U 2 => ((0 : U 2),y)) 0 := contDiffAt_const.prodMk contDiffAt_id
  have h₁ := hL.comp (f := fun y => (0,y)) 0 hτ
  obtain ⟨h₂,hv⟩ := geometric_jet hF hΩ ha hb hc h
  refine ⟨h₁.mul h₂,length_product h₁ h₂ ?_ hv⟩
  have hw := (restricted_length hl hz hs h.grad).mono (show r ≤ r+1+1 by omega)
  have he := on_second (hL.sub (contDiffAt_const (c := length F A B C 0))) hw
  change VanishThrough (fun y => length F A B C (graph Z (0,y)) - length F A B C (graph Z 0)) 0 r
  rw [h.base]
  exact he

theorem two_derivatives {g : ℝ → ℝ} {x : ℝ} (hs : ContDiffAt ℝ ∞ g x)
    (h : VanishThrough (fun y => g y - g x) x 2) :
    deriv g x = 0 ∧ deriv (deriv g) x = 0 := by
  have ht : ContDiffAt ℝ ∞ (fun y => g y - g x) x := hs.sub contDiffAt_const
  have h₁ : VanishThrough (deriv g) x 1 := by
    apply (h.to_fderiv.clm_comp (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ))
      (ht.fderiv_right (by simp))).congr
    filter_upwards [(hs.of_le (by simp : (1:ℕ∞ω) ≤ ∞)).eventually (by simp)] with t h'
    exact ((h'.differentiableAt (by simp)).hasDerivAt.sub_const (g x)).deriv
  refine ⟨h₁.zero_apply,?_⟩
  exact DFunLike.congr_fun h₁.to_fderiv.zero_apply 1

theorem flat_path (hF : SmoothNorm F) (hΩ : Domain Ω)
    (ha : Step F Ω a b) (hb : Step F Ω b c) (hc : Step F Ω c a)
    (h : Stationary F A B C (graph Z) 0 3)
    {γ : ℝ → U 2} {x : ℝ} (hγ : ContDiffAt ℝ ∞ γ x) (hx : γ x = 0)
    (m : ℝ) :
    let g := fun t => m * scaledRatio F A B C Z c.2 (γ t)
    deriv g x = 0 ∧ deriv (deriv g) x = 0 := by
  obtain ⟨hs,hv⟩ := scaled_jet hF hΩ ha hb hc h
  rw [← hx] at hs hv
  apply two_derivatives (contDiffAt_const.mul (hs.comp x hγ))
  have hv' := hv.comp (hs.sub contDiffAt_const) hγ
  apply (hv'.bilinear_left (ContinuousLinearMap.mul ℝ ℝ)
    ((hs.sub contDiffAt_const).comp x hγ) (contDiffAt_const (c := m))).congr
  filter_upwards with y
  change (_ - _) * m = _
  simp only [comp_apply]
  ring

end MinkowskiBilliard.V3.Triangle
