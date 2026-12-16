module

public import MinkowskiBilliardLean.ChartBowl

/-! Extend a local strictly convex chart to a global chart with a prescribed round exterior. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff
namespace MinkowskiBilliard

namespace Caps
open Real Smoothing

variable {d : ℕ} {x v : V d} {f g : V d → ℝ}


theorem Local.control (hf : Local f) {b : ℝ} (hb : 0 < b) :
    ∀ᶠ y in 𝓝 0, StrongAt f y ∧ f y ≤ 1+b*‖y‖ := by
  have hd := (hf.near.self_of_nhds.1.differentiableAt (by simp)).hasFDerivAt
  filter_upwards [hf.near,hd.isLittleO.bound hb] with y hy h
  rw [hf.one,hf.critical,zero_apply,sub_zero,sub_zero,Real.norm_eq_abs] at h
  exact ⟨hy,by linarith [(abs_le.mp h).2]⟩

def bridge (b r : ℝ) (y : V d) := 1-2*b*r + b*bowl r y

theorem Local.extend (hf : Local f) {b s : ℝ} (hb : 0 < b) (hs : 0 < s) :
    ∃ g : V d → ℝ, (∀ y, StrongAt g y) ∧ g =ᶠ[𝓝 0] f ∧
      ∀ y, s ≤ ‖y‖ → g y ≤ 1 + b*‖y‖ := by
  obtain ⟨R,hR,hf'⟩ := Metric.eventually_nhds_iff.mp (hf.control (by positivity : 0 < b/4))
  let r := min R s / 10
  have hr : 0 < r := by unfold r; positivity
  have hrR : 8*r < R := by unfold r; linarith [min_le_left R s]
  have hrs : 8*r < s := by unfold r; linarith [min_le_right R s]
  let w : V d → ℝ := bridge b r
  let δ := b*r/2
  have hδ : 0 < δ := by unfold δ; positivity
  have hw (y : V d) : StrongAt w y := (bowl_strong hr y).affine _ hb
  have hl (y : V d) (hy : ‖y‖ < 8*r) := hf' (y := y) (by rw [dist_zero_right]; linarith)
  let g := fun y => if ‖y‖ < 8*r then join δ f w y else w y
  have he (y : V d) (hy : 4*r < ‖y‖) : g y = w y := by
    unfold g
    split
    · next ht =>
        apply join_right hδ
        have hw' := mul_le_mul_of_nonneg_left (bowl_bounds hr y).1 hb.le
        unfold δ w bridge
        nlinarith [(hl y ht).2,mul_lt_mul_of_pos_left hy hb,mul_pos hb hr]
    · rfl
  refine ⟨g,?_,?_,?_⟩
  · intro y
    by_cases hy : ‖y‖ < 8*r
    · apply (join_strong hδ (hl y hy).1 (hw y)).congr
      filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds hy)] with z hz
      exact ite_eq_left hz
    apply (hw y).congr
    have hy' : 4*r < ‖y‖ := by linarith
    filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds hy')] with z hz
    exact he z hz
  · have hw₀ : w 0 = 1-b*r := by unfold w bridge; rw [bowl_zero hr]; ring
    have hgap : δ < f 0 - w 0 := by rw [hw₀,hf.one]; unfold δ; nlinarith [mul_pos hb hr]
    have hc := hf.near.self_of_nhds.1.continuousAt.sub (hw 0).1.continuousAt
    filter_upwards [hc.eventually (lt_mem_nhds hgap),continuous_norm.continuousAt.eventually
      (gt_mem_nhds (show ‖(0:V d)‖ < 8*r by simpa using hr))] with y hy ht
    exact (ite_eq_left ht).trans (join_left hδ hy.le)
  · intro y hy
    rw [he y (by linarith)]
    unfold w bridge
    nlinarith [mul_le_mul_of_nonneg_left (bowl_bounds hr y).2 hb.le,mul_pos hb hr]

theorem exterior_bound {s t : ℝ} (hs : 0 < s) (hs' : s ≤ 1) (ht : s ≤ t) :
    1 + (s/4)*t ≤ √(1+t^2) := by
  have ht' := hs.trans_le ht
  rw [← sq_le_sq₀ (by positivity) (sqrt_nonneg _),sq_sqrt (by positivity)]
  have he := mul_le_mul_of_nonneg_right (show s^2 ≤ 1 by nlinarith) (sq_nonneg t)
  nlinarith [mul_le_mul_of_nonneg_right ht ht'.le]

theorem Local.round (hf : Local f) {s : ℝ} (hs : 0 < s) (hs' : s ≤ 1) :
    ∃ H : V d → ℝ, Strong H ∧ H =ᶠ[𝓝 0] f ∧
      ∀ y, s ≤ ‖y‖ → H y = (1-s^2/16)*bowl 1 y := by
  obtain ⟨g,hg,he,hb⟩ := hf.extend (by positivity : 0 < s/16) hs
  let c := 1-s^2/16
  have hc : 3/4 ≤ c := by unfold c; nlinarith
  have hc' : 0 < c := by linarith
  let w := fun y : V d => c*bowl 1 y
  have hw (y : V d) : StrongAt w y := by simpa [w] using (bowl_strong one_pos y).affine 0 hc'
  let δ := s^2/32
  have hδ : 0 < δ := by unfold δ; positivity
  refine ⟨join δ g w,fun y => ⟨join_pos hδ (mul_pos hc' (bowl_pos one_pos _)),
    join_strong hδ (hg y) (hw y)⟩,?_,?_⟩
  · have hgap : δ < g 0 - w 0 := by
      rw [he.eq_of_nhds,hf.one]
      unfold w c δ
      rw [bowl_zero one_pos]
      nlinarith
    filter_upwards [he,((hg 0).1.continuousAt.sub (hw 0).1.continuousAt).eventually
      (lt_mem_nhds hgap)] with y hy ht
    exact (join_left hδ ht.le).trans hy
  · intro y hy
    apply join_right hδ
    have hh : 1+(s/4)*‖y‖ ≤ bowl 1 y := by simpa [bowl] using exterior_bound hs hs' hy
    have hh' := mul_le_mul_of_nonneg_left hh hc'.le
    have hh'' := mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ s/4*‖y‖)
    unfold w δ
    nlinarith [hb y hy,mul_le_mul_of_nonneg_left hy hs.le,show c = 1-s^2/16 from rfl]

end Caps
end MinkowskiBilliard
