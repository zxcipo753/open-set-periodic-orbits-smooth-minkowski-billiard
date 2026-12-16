module

public import MinkowskiBilliardLean.V3.FixedCurvature

/-! Necessary fixed-contact identities for the original return map in every dimension. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff
namespace MinkowskiBilliard.V3.Triangle


variable {d r : ℕ} {Ω : Set (V d)} {F : Gauge d} {a b c : State d}
  {A : Wall Ω a.1} {B : Wall Ω b.1} {C : Wall Ω c.1} {Z : Two d → U d}

def fixedK (F : Gauge d) {i j k : V d} (A : Wall Ω i) (B : Wall Ω j) (C : Wall Ω k)
    (Z : Two d → U d) (v : V d) (u w : U d) :=
  response (impulse F A B C (graph Z)) u (tangentField A w 0) v

theorem incoming_positive (hF : SmoothNorm F)
    (ha : Step F Ω a b) (hc : Step F Ω c a)
    (h : Stationary F A B C (graph Z) 0 r) :
    0 < impulse F A B C (graph Z) 0 c.2 := by
  have hs := (Polar.jump_signs (ContinuousLinearEquiv.refl ℝ _) hF hc).1
  rw [Polar.jump,map_sub,Polar.loc,Polar.loc,ContinuousLinearEquiv.apply_symm_apply,
    ContinuousLinearEquiv.apply_symm_apply] at hs
  rw [h.impulse_base hF ha hc]
  exact hs

structure FixedContact (F : Gauge d) {i j k : V d} (A : Wall Ω i) (B : Wall Ω j)
    (C : Wall Ω k) (Z : Two d → U d) (v : V d) (r : ℕ) : Prop where
  nonzero : 0 < impulse F A B C (graph Z) 0 v
  smooth : ∀ u w, ContDiffAt ℝ ∞ (fixedK F A B C Z v u w) 0
  constant : ∀ u w, VanishThrough
    (fun y => fixedK F A B C Z v u w y - fixedK F A B C Z v u w 0) 0 r
  middle : ∀ u w, VanishThrough (fun y => fderiv ℝ
    (impulse F B C A (rotate d ∘ graph Z)) (0,y) (u,0) (tangentField B w y)) 0 r
  last : ∀ w, VanishThrough (fun y => impulse F C A B (rotate d ∘ rotate d ∘ graph Z)
    (0,y) (tangentField C w (Z (0,y)))) 0 (r+1)

theorem Stationary.fixed (h : Stationary F A B C (graph Z) 0 (r+1))
    (hd : 2 ≤ d) (hΩ : Domain Ω) (hF : SmoothNorm F)
    (ha : Step F Ω a b) (hb : Step F Ω b c) (hc : Step F Ω c a) :
    FixedContact F A B C Z c.2 r := by
  have hn := incoming_positive hF ha hc h
  have hj := h.impulse_smooth hF ha hc
  have h' := h.cycle hF ha hb hc
  have h'' := h'.cycle hF hb hc ha
  refine ⟨hn,fun u w => response_smooth hj _ _ hn.ne',?_,?_,?_⟩
  · obtain ⟨g,hg,hin,-,-⟩ := hc.2.2.2
    exact constant_response (W := A) hd hΩ hg hin.ne' hj hn.ne' (h.tangent_jet hF ha hb hc)
  · intro u w
    exact vary_second (h'.impulse_smooth hF hb ha) (tangentField_smooth B w)
      (h'.tangent_jet hF hb hc ha w) u
  intro w
  have ht : ContDiffAt ℝ ∞ (tangentField C w) ((rotate d ∘ rotate d ∘ graph Z) 0).1 := by
    rw [show (rotate d ∘ rotate d ∘ graph Z) 0 = 0 from h''.base]
    exact tangentField_smooth C w
  exact on_second ((h''.impulse_smooth hF hc hb).clm_apply
    (ht.comp (f := fun q => (rotate d ∘ rotate d ∘ graph Z) q |>.1) 0 h''.smooth.fst))
      (h''.tangent_jet hF hc ha hb w)

theorem fixed_of_return (hd : 2 ≤ d) (hΩ : Domain Ω) (hF : SmoothNorm F)
    (hs : a ∈ triangles F Ω) (hn : ¬ OrderLE F Ω a (r+1))
    (ha : Step F Ω a b) (hb : Step F Ω b c) (hc : Step F Ω c a)
    (A : Wall Ω a.1) (B : Wall Ω b.1) (C : Wall Ω c.1) :
    ∃ Z, Stationary F A B C (graph Z) 0 (r+1) ∧ FixedContact F A B C Z c.2 r := by
  obtain ⟨Z,h⟩ := (stationary_iff hd hF hΩ hs ha hb hc A B C).mp hn
  exact ⟨Z,h,h.fixed hd hΩ hF ha hb hc⟩

end MinkowskiBilliard.V3.Triangle
