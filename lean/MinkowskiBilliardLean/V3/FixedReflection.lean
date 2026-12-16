module

public import MinkowskiBilliardLean.V3.GrazingTilt

/-! Linearized reflection for the normalized chords of the stationary graph. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff
namespace MinkowskiBilliard.V3.Triangle


variable {d r : ℕ} {Ω : Set (V d)} {F : Gauge d} {a b c : State d}
  {A : Wall Ω a.1} {B : Wall Ω b.1} {C : Wall Ω c.1} {Z : Two d → U d}

open scoped RealInnerProductSpace

theorem fixed_jump_rate (hd : 2 ≤ d) (hΩ : Domain Ω) (hF : SmoothNorm F)
    (ha : Step F Ω a b) (hb : Step F Ω b c) (hc : Step F Ω c a)
    (h : Stationary F A B C (graph Z) 0 (r+1)) (u : U d) :
    let J := fun y => impulse F A B C (graph Z) (0,y)
    ∃ t : ℝ, fderiv ℝ J 0 u = t • J 0 := by
  let J := fun y => impulse F A B C (graph Z) (0,y)
  have hτ : ContDiffAt ℝ ∞ (fun y : U d => ((0 : U d),y)) 0 := contDiffAt_const.prodMk contDiffAt_id
  have hs := h.impulse_smooth hF ha hc
  have hj : ContDiffAt ℝ ∞ J 0 := hs.comp (f := fun y => (0,y)) 0 hτ
  have hv (w : U d) : VanishThrough (fun y => J y (tangentField A w 0)) 0 1 := by
    have ht := (tangentField_smooth A w).comp (f := @Prod.fst (U d) (U d)) 0 contDiffAt_fst
    exact on_second (hs.clm_apply ht) ((h.tangent_jet hF ha hb hc w).mono (by omega))
  obtain ⟨g,hg,hin,-,-⟩ := hc.2.2.2
  have hp : 0 < J 0 c.2 := incoming_positive hF ha hc h
  refine ⟨fderiv ℝ J 0 u c.2 / J 0 c.2,?_⟩
  apply ContinuousLinearMap.ext
  intro v
  obtain ⟨w,s,hw⟩ := A.span hd hΩ hg hin.ne' v
  have he : fderiv ℝ J 0 u (tangentField A w 0) = 0 := by
    have he := DFunLike.congr_fun (hv w).to_fderiv.zero_apply u
    have hh := (hj.differentiableAt (by simp)).hasFDerivAt.clm_apply (hasFDerivAt_const (tangentField A w 0) 0)
    rw [hh.fderiv] at he
    change J 0 0 + _ = (0 : ℝ) at he
    rwa [map_zero,zero_add] at he
  change v = tangentField A w 0 + s • c.2 at hw
  change fderiv ℝ J 0 u v = (_ • J 0 : Cov d) v
  rw [hw,smul_apply,smul_eq_mul,map_add,map_add,he,(hv w).zero_apply,map_smul,map_smul,
    smul_eq_mul,smul_eq_mul,zero_add,zero_add]
  field_simp

theorem sphere_velocity {X : U d → V d} (hs : ContDiffAt ℝ ∞ X 0)
    (hu : ∀ᶠ y in 𝓝 0, ‖X y‖ = 1) (u : U d) : ⟪X 0,fderiv ℝ X 0 u⟫ = 0 := by
  obtain ⟨G,hG,he⟩ := Equilateral.round_exists d
  have hn : X 0 ≠ 0 := norm_ne_zero_iff.mp (by rw [hu.self_of_nhds]; norm_num)
  have hh := (hG.diff hn).hasFDerivAt.comp 0 (hs.differentiableAt (by simp)).hasFDerivAt
  have hev : G ∘ X =ᶠ[𝓝 0] fun _ => (1 : ℝ) := by rw [he]; exact hu
  rw [← round_unit he hu.self_of_nhds]
  exact DFunLike.congr_fun (hh.unique ((hasFDerivAt_const (1 : ℝ) 0).congr_of_eventuallyEq hev)) u

theorem actual_tilt {k : ℕ} {ε : ℝ} (hd : 2 ≤ d) (hΩ : Domain Ω) (hF : SmoothNorm F)
    (ha : Step F Ω a b) (hb : Step F Ω b c) (hc : Step F Ω c a)
    (h : Stationary F A B C (graph Z) 0 (r+1)) (hk : 2 ≤ k) (hcl : Circular.Close k ε F)
    (hε : 0 ≤ ε) (hε' : ε ≤ 1/32)
    {X W : U d → V d} (hx : ContDiffAt ℝ ∞ X 0) (hw : ContDiffAt ℝ ∞ W 0)
    (hx' : ∀ᶠ y in 𝓝 0, ‖X y‖ = 1) (hw' : ∀ᶠ y in 𝓝 0, ‖W y‖ = 1)
    (he : ∀ᶠ y in 𝓝 0, impulse F A B C (graph Z) (0,y) = momentum F (W y) - momentum F (X y))
    (u : U d) (hu : ⟪W 0,fderiv ℝ X 0 u⟫ = 0) :
    ‖fderiv ℝ W 0 u - fderiv ℝ X 0 u‖ ≤ 11 * ε * ‖fderiv ℝ X 0 u‖ := by
  have hn : W 0 ≠ X 0 := by
    intro e
    have hp := incoming_positive hF ha hc h
    change 0 < impulse F A B C (graph Z) (0,0) c.2 at hp
    rw [he.self_of_nhds,e,sub_self,zero_apply] at hp
    exact lt_irrefl _ hp
  obtain ⟨t,ht⟩ := fixed_jump_rate hd hΩ hF ha hb hc h u
  apply grazing_tilt (t := t) hF hk hcl hε hε' hx'.self_of_nhds hw'.self_of_nhds hn
    (sphere_velocity hx hx' u) hu (sphere_velocity hw hw' u)
  have dx := (hF.momentum_diff (show X 0 ≠ 0 from norm_ne_zero_iff.mp
    (by rw [hx'.self_of_nhds]; norm_num))).hasFDerivAt.comp 0 (hx.differentiableAt (by simp)).hasFDerivAt
  have dw := (hF.momentum_diff (show W 0 ≠ 0 from norm_ne_zero_iff.mp
    (by rw [hw'.self_of_nhds]; norm_num))).hasFDerivAt.comp 0 (hw.differentiableAt (by simp)).hasFDerivAt
  have hh := (dw.sub dx).congr_of_eventuallyEq (f₁ := fun y => impulse F A B C (graph Z) (0,y)) he
  rw [← he.self_of_nhds,← ht,hh.fderiv]
  rfl

end MinkowskiBilliard.V3.Triangle
