module

public import MinkowskiBilliardLean.V3.TiltDirection

/-! Prescribe any transverse tilt of the first side and control the incident side, without a lower bound on the turn. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff
namespace MinkowskiBilliard.V3.Triangle


variable {d r : ℕ} {Ω : Set (V d)} {F : Gauge d} {a b c : State d}
  {A : Wall Ω a.1} {B : Wall Ω b.1} {C : Wall Ω c.1} {Z : Two d → U d}

open scoped RealInnerProductSpace

theorem graph_tilt {k : ℕ} {ε : ℝ} (hd : 2 ≤ d) (hΩ : Domain Ω) (hF : SmoothNorm F)
    (ha : Step F Ω a b) (hb : Step F Ω b c) (hc : Step F Ω c a)
    (h : Stationary F A B C (graph Z) 0 (r+1)) (hk : 2 ≤ k) (hcl : Circular.Close k ε F)
    (hε : 0 ≤ ε) (hε' : ε ≤ 1/32) {G : Gauge d} (hG : SmoothNorm G) (he : (G : V d → ℝ) = norm)
    (v : V d) (hv : ⟪b.1-a.1,v⟫ = 0) (hv' : ⟪a.1-c.1,v⟫ = 0) :
    let X := fun y => normalized G (B.pt y - a.1)
    let W := fun y => normalized G (a.1 - C.pt (Z (0,y)))
    ∃ u : U d, fderiv ℝ X 0 u = v ∧ ‖fderiv ℝ W 0 u - v‖ ≤ 11 * ε * ‖v‖ := by
  let X := fun y => normalized G (B.pt y - a.1)
  let W := fun y => normalized G (a.1 - C.pt (Z (0,y)))
  obtain ⟨u,hu⟩ := outgoing_tilt hd hΩ ha B hG he v (by
    rw [normalized,real_inner_smul_left,hv,mul_zero])
  have hz : Z (0,0) = 0 := congrArg (fun q : Three d => q.2.2) h.base
  have hτ : ContDiffAt ℝ ∞ (fun y : U d => ((0 : U d),y)) 0 := contDiffAt_const.prodMk contDiffAt_id
  have hs : ContDiffAt ℝ ∞ (fun y => Z (0,y)) 0 :=
    (show ContDiffAt ℝ ∞ Z 0 from h.smooth.snd.snd).comp (f := fun y => (0,y)) 0 hτ
  have hC : ContDiffAt ℝ ∞ (fun y => C.pt (Z (0,y))) 0 :=
    (show ContDiffAt ℝ ∞ C.pt (Z (0,0)) by rw [hz]; exact C.smooth.self_of_nhds.1).comp
      (f := fun y => Z (0,y)) 0 hs
  have hn : B.pt 0 - a.1 ≠ 0 := by rw [B.base]; exact chord_ne ha
  have hm : a.1 - C.pt (Z (0,0)) ≠ 0 := by rw [hz,C.base]; exact chord_ne hc
  have hx := B.smooth.self_of_nhds.1.sub (contDiffAt_const (c := a.1))
  have hw := (contDiffAt_const (c := a.1)).sub hC
  have hX : ContDiffAt ℝ ∞ X 0 := (hG.unit_smooth hn).comp (f := fun y => B.pt y - a.1) 0 hx
  have hW : ContDiffAt ℝ ∞ W 0 := (hG.unit_smooth hm).comp (f := fun y => a.1 - C.pt (Z (0,y))) 0 hw
  have hn' := hx.continuousAt.eventually_ne hn
  have hm' := hw.continuousAt.eventually_ne hm
  have hp : ∀ᶠ y in 𝓝 0, impulse F A B C (graph Z) (0,y) = momentum F (W y) - momentum F (X y) := by
    filter_upwards [hn',hm'] with y hy hy'
    change momentum F (A.pt 0 - C.pt (Z (0,y))) - momentum F (B.pt y - A.pt 0) = _
    rw [A.base]
    exact congrArg₂ (· - ·) (hF.homogeneous hy' (inv_pos.mpr (hG.pos hy'))).symm
      (hF.homogeneous hy (inv_pos.mpr (hG.pos hy))).symm
  refine ⟨u,hu,?_⟩
  rw [← hu]
  apply actual_tilt hd hΩ hF ha hb hc h hk hcl hε hε' hX hW _ _ hp
  · rw [hu]
    unfold W
    rw [hz,C.base,normalized,real_inner_smul_left,hv',mul_zero]
  · filter_upwards [hn'] with y hy
    rw [← he]
    exact hG.unit hy
  filter_upwards [hm'] with y hy
  rw [← he]
  exact hG.unit hy

end MinkowskiBilliard.V3.Triangle
