module

public import MinkowskiBilliardLean.V3.RigidityCriteria
public import MinkowskiBilliardLean.V3.PlanarTest

/-! Extract ambient momentum jumps from a stationary graph, including its rotated charts. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff
namespace MinkowskiBilliard.V3.Triangle


variable {d r : ℕ} {Ω : Set (V d)} {F : Gauge d} {a b c : State d}
  {A : Wall Ω a.1} {B : Wall Ω b.1} {C : Wall Ω c.1} {Z : Two d → U d}

abbrev Cov (d : ℕ) := V d →L[ℝ] ℝ

def impulse (F : Gauge d) {i j k : V d} (A : Wall Ω i) (B : Wall Ω j) (C : Wall Ω k)
    (p : Two d → Three d) (q : Two d) : Cov d :=
  momentum F (A.pt (p q).1 - C.pt (p q).2.2) -
    momentum F (B.pt (p q).2.1 - A.pt (p q).1)

namespace Stationary
variable {p : Two d → Three d} (h : Stationary F A B C p 0 r)
    (hF : SmoothNorm F) (ha : Step F Ω a b) (hb : Step F Ω b c) (hc : Step F Ω c a)
include h hF ha hc

theorem impulse_smooth : ContDiffAt ℝ ∞ (impulse F A B C p) 0 := by
  have h1 : ContDiffAt ℝ ∞ A.pt (p 0).1 := by rw [h.base]; exact A.smooth.self_of_nhds.1
  have h2 : ContDiffAt ℝ ∞ B.pt (p 0).2.1 := by rw [h.base]; exact B.smooth.self_of_nhds.1
  have h3 : ContDiffAt ℝ ∞ C.pt (p 0).2.2 := by rw [h.base]; exact C.smooth.self_of_nhds.1
  have hx := h1.comp (f := fun q => (p q).1) 0 h.smooth.fst
  have hy := h2.comp (f := fun q => (p q).2.1) 0 h.smooth.snd.fst
  have hz := h3.comp (f := fun q => (p q).2.2) 0 h.smooth.snd.snd
  have hm {u : V d} (hu : u ≠ 0) : ContDiffAt ℝ ∞ (momentum F) u :=
    (hF.2.2 _ hu).1.fderiv_right (by simp)
  have hu : A.pt (p 0).1 - C.pt (p 0).2.2 ≠ 0 := by
    rw [h.base]; change A.pt 0 - C.pt 0 ≠ 0; rw [A.base,C.base]; exact chord_ne hc
  have hv : B.pt (p 0).2.1 - A.pt (p 0).1 ≠ 0 := by
    rw [h.base]; change B.pt 0 - A.pt 0 ≠ 0; rw [A.base,B.base]; exact chord_ne ha
  exact ((hm hu).comp (f := fun q => A.pt (p q).1 - C.pt (p q).2.2) 0 (hx.sub hz)).sub
    ((hm hv).comp (f := fun q => B.pt (p q).2.1 - A.pt (p q).1) 0 (hy.sub hx))

theorem impulse_base : impulse F A B C p 0 = momentum F c.2 - momentum F a.2 := by
  unfold impulse
  rw [h.base]
  change momentum F (A.pt 0 - C.pt 0) - momentum F (B.pt 0 - A.pt 0) = _
  rw [A.base,B.base,C.base,chord_momentum hF ha,chord_momentum hF hc]

include hb in
theorem tangent_jet (w : U d) :
    VanishThrough (fun q => impulse F A B C p q (fderiv ℝ A.pt (p q).1 w)) 0 r := by
  have hs : ContDiffAt ℝ ∞ (fderiv ℝ (length F A B C)) (p 0) := by
    rw [h.base]; exact (length_smooth hF ha hb hc A B C).fderiv_right (by simp)
  have ht : Tendsto p (𝓝 0) (𝓝 0) := h.smooth.continuousAt.tendsto.mono_right (by rw [h.base])
  apply (h.grad.clm_comp (ContinuousLinearMap.apply ℝ ℝ (first d w)) (hs.comp 0 h.smooth)).congr
  suffices h' : ∀ᶠ t in 𝓝 (0 : Three d), fderiv ℝ (length F A B C) t (first d w) =
      (momentum F (A.pt t.1 - C.pt t.2.2) - momentum F (B.pt t.2.1 - A.pt t.1))
        (fderiv ℝ A.pt t.1 w) from ht.eventually h'
  have hx : ContinuousAt (fun t : Three d => A.pt t.1) 0 :=
    A.smooth.self_of_nhds.1.continuousAt.comp (f := fun t : Three d => t.1) (x := 0) continuousAt_fst
  have hy : ContinuousAt (fun t : Three d => B.pt t.2.1) 0 :=
    B.smooth.self_of_nhds.1.continuousAt.comp (f := fun t : Three d => t.2.1) (x := 0) continuousAt_snd.fst
  have hz : ContinuousAt (fun t : Three d => C.pt t.2.2) 0 :=
    C.smooth.self_of_nhds.1.continuousAt.comp (f := fun t : Three d => t.2.2) (x := 0) continuousAt_snd.snd
  have h12 : B.pt 0 - A.pt 0 ≠ 0 := by rw [A.base,B.base]; exact chord_ne ha
  have h23 : C.pt 0 - B.pt 0 ≠ 0 := by rw [B.base,C.base]; exact chord_ne hb
  have h31 : A.pt 0 - C.pt 0 ≠ 0 := by rw [C.base,A.base]; exact chord_ne hc
  filter_upwards [continuousAt_fst.eventually A.smooth,continuousAt_snd.fst.eventually B.smooth,
    continuousAt_snd.snd.eventually C.smooth,(hy.sub hx).eventually_ne h12,
    (hz.sub hy).eventually_ne h23,(hx.sub hz).eventually_ne h31] with t h1 h2 h3 hu hv hw
  change fderiv ℝ (length F A B C) (t.1,t.2.1,t.2.2) (w,0,0) = _
  rw [length_deriv hF h1.1 h2.1 h3.1 hu hv hw]
  simp only [combine,add_apply,ContinuousLinearMap.comp_apply]
  change force A _ _ _ w + (force B _ _ _ 0 + force C _ _ _ 0) = _
  rw [map_zero,map_zero,add_zero,add_zero]
  rfl

end Stationary

end MinkowskiBilliard.V3.Triangle
