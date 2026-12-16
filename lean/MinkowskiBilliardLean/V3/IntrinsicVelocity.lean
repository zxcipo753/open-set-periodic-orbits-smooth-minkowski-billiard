module

public import MinkowskiBilliardLean.V3.TransverseBlock

/-! The incoming variation at the third wall is determined to the required jet order by the three chords. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff
namespace MinkowskiBilliard.V3.Triangle


variable {d r : ℕ} {Ω : Set (V d)} {F : Gauge d} {a b c : State d}
  {A : Wall Ω a.1} {B : Wall Ω b.1} {C : Wall Ω c.1} {Z : Two d → U d}

def transfer (F : Gauge d) {i j k : V d} (A : Wall Ω i) (B : Wall Ω j) (C : Wall Ω k)
    (Z : Two d → U d) (u y : U d) :=
  (transverseBlock F B C y (Z (0,y))).inverse (incomingBlock F A B u y)

def velocity (Z : Two d → U d) (u y : U d) := fderiv ℝ Z (0,y) (u,0)

theorem velocity_jet (hd : 2 ≤ d) (hΩ : Domain Ω) (hF : SmoothNorm F)
    (ha : Step F Ω a b) (hb : Step F Ω b c) (hc : Step F Ω c a)
    (h : Stationary F A B C (graph Z) 0 (r+1)) (u : U d) :
    let D := fun y => velocity Z u y + transfer F A B C Z u y
    ContDiffAt ℝ ∞ D 0 ∧ VanishThrough D 0 r := by
  let P := incomingBlock F A B u
  let Q := fun y => transverseBlock F B C y (Z (0,y))
  let V₀ := velocity Z u
  have hz : Z (0,0) = 0 := congrArg (fun q : Three d => q.2.2) h.base
  have hs : ContDiffAt ℝ ∞ Z 0 := h.smooth.snd.snd
  have hτ : ContDiffAt ℝ ∞ (fun y : U d => ((0 : U d),y)) 0 := contDiffAt_const.prodMk contDiffAt_id
  have hp := incoming_smooth hF ha A B u
  have hq : ContDiffAt ℝ ∞ Q 0 := transverse_smooth hF hb B C (z := fun y => Z (0,y)) hz
    (hs.comp (f := fun y => (0,y)) 0 hτ)
  have hi : (Q 0).IsInvertible := by
    unfold Q
    rw [hz]
    exact transverse_inverse hd hΩ hF hb B C
  have hv : ContDiffAt ℝ ∞ V₀ 0 :=
    (((show ContDiffAt ℝ ∞ (fderiv ℝ Z) 0 from hs.fderiv_right (by simp)).comp
      (f := fun y => (0,y)) 0 hτ).clm_apply contDiffAt_const)
  have ht : ContDiffAt ℝ ∞ (fun y => (Q y).inverse) 0 := hi.contDiffAt_map_inverse.comp 0 hq
  have hD := hv.add (ht.clm_apply hp)
  refine ⟨hD,VanishThrough.of_clm_apply_inv hq hi hD ?_⟩
  have he : VanishThrough (fun y => P y + Q y (V₀ y)) 0 r := by
    apply covector_jet (hp.add (hq.clm_apply hv))
    intro w
    apply ((h.fixed hd hΩ hF ha hb hc).middle u w).neg.congr
    filter_upwards [impulse_variation hF ha hb hc h u] with y hy
    simp only [hy.2,neg_apply,neg_neg,add_apply]
    rfl
  apply he.congr
  filter_upwards [hq.continuousAt.eventually hi.eventually_nhds] with y hy
  change P y + Q y (V₀ y) = Q y (V₀ y + (Q y).inverse (P y))
  rw [map_add,(hy.inverse_apply_eq.mp rfl).symm,add_comm]

end MinkowskiBilliard.V3.Triangle
