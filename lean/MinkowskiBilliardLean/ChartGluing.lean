module

public import MinkowskiBilliardLean.AxisCones

/-! Gluing arbitrary finitely many strictly convex local chart germs at distinct unoriented axes. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff
namespace MinkowskiBilliard

namespace Caps
open Real Smoothing

variable {d : ℕ} {x v : V d} {f g : V d → ℝ}

open Shear

variable {I : Type} [Fintype I] {u : I → V d} {r c : ℝ} {i j : I}


variable {H : I → V d → ℝ}

def correction (c : ℝ) (u : I → V d) (H : I → V d → ℝ) (x : V d) (i : I) :=
  |height (u i) x| * (H i (side (u i) x) - c * bowl 1 (side (u i) x))

def patched (c : ℝ) (u : I → V d) (H : I → V d → ℝ) (x : V d) :=
  c * ‖x‖ + ∑ i, correction c u H x i

def Round (r c : ℝ) (H : I → V d → ℝ) : Prop :=
  ∀ i y, r ≤ ‖y‖ → H i y = c * bowl 1 y

theorem side_scale (v x : V d) {a : ℝ} (ha : a ≠ 0) :
    side v (a • x) = side v x := by
  rw [side,side,coord,coord,map_smul,map_smul,smul_eq_mul,mul_inv_rev,smul_smul,
    mul_assoc,inv_mul_cancel₀ ha,mul_one]

theorem patched_hom (a : ℝ) (x : V d) : patched c u H (a • x) = ‖a‖ * patched c u H x := by
  by_cases ha : a = 0
  · simp [ha,patched,correction]
  rw [patched,patched,mul_add,Finset.mul_sum,norm_smul,mul_left_comm]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [correction,side_scale _ _ ha,map_smul,smul_eq_mul,abs_mul,Real.norm_eq_abs,mul_assoc]

omit [Fintype I] in
theorem correction_vanish (hout : Round r c H)
    (hx : r * |height (u i) x| < ‖base (u i) x‖) : correction c u H x i = 0 := by
  by_cases h : height (u i) x = 0
  · simp [correction,h]
  have ht : r ≤ ‖side (u i) x‖ := by
    rw [side_norm,le_div_iff₀ (abs_pos.mpr h)]
    exact hx.le
  rw [correction,hout _ _ ht,sub_self,mul_zero]

omit [Fintype I] in
theorem correction_near (hout : Round r c H)
    (hx : r * |height (u i) x| < ‖base (u i) x‖) :
    ∀ᶠ y in 𝓝 x, correction c u H y i = 0 := by
  have hc : Continuous (fun y => r * |height (u i) y|) :=
    continuous_const.mul (height (u i)).continuous.abs
  exact (hc.continuousAt.eventually_lt (base (u i)).continuous.norm.continuousAt hx).mono
    fun _ hy => correction_vanish hout hy

theorem patched_cone (ha : Axes u) (hout : Round r c H) (hs : Separated r u)
    (hx : x ≠ 0) (hj : Cone r (u j) x) :
    patched c u H =ᶠ[𝓝 x] (fun y => |height (u j) y| * H j (side (u j) y)) := by
  have he : ∀ᶠ y in 𝓝 x, ∀ i, i ≠ j → correction c u H y i = 0 := by
    refine eventually_all.mpr fun i => ?_
    by_cases h : i = j
    · exact Eventually.of_forall fun _ hne => False.elim (hne h)
    exact (correction_near hout (hs j x hx hj i h)).mono fun _ hy _ => hy
  filter_upwards [he,(height (u j)).continuous.continuousAt.eventually_ne (cone_ne hx hj)] with y hy hn
  rw [patched,Finset.sum_eq_single j (fun i _ hij => hy i hij) (by simp),
    norm_from_side (ha.1 j) hn,correction]
  ring

theorem round_profile (hc : 0 < c) (hx : x ≠ 0) (he : f =ᶠ[𝓝 x] fun y => c*‖y‖) :
    Projected f x := by
  let w := ‖x‖⁻¹ • x
  have hn := norm_ne_zero_iff.mpr hx
  have hw : ‖w‖ = 1 := by simp [w,norm_smul,hn]
  have h₁ : height w x ≠ 0 := by
    simp [height,w,hn]
  refine ⟨height w,base w,fun y => c*bowl 1 y,?_,h₁,separate w,?_⟩
  · intro y
    exact ⟨mul_pos hc (bowl_pos one_pos _),by simpa using (bowl_strong one_pos y).affine 0 hc⟩
  · filter_upwards [he,(height w).continuous.continuousAt.eventually_ne h₁] with y hy hn'
    rw [hy,norm_from_side hw hn',mul_left_comm]
    rfl

theorem glue (ha : Axes u) (h : I → V d → ℝ) (hh : ∀ i, Local (h i)) :
    ∃ F : Gauge d, SmoothNorm F ∧
      ∀ i, (F : V d → ℝ) =ᶠ[𝓝 (u i)] (fun y => height (u i) y * h i (side (u i) y)) := by
  obtain ⟨s,hs,hs',hsep⟩ := ha.separated
  let c := 1-s^2/16
  have hc : 0 < c := by unfold c; nlinarith
  choose G hG he hout using fun i => (hh i).round hs hs'
  have hr : Round s c G := hout
  have hp (x : V d) (hx : x ≠ 0) : Projected (patched c u G) x := by
    by_cases e : ∃ i, Cone s (u i) x
    · obtain ⟨i,hi⟩ := e
      exact ⟨_,_,_,hG i,cone_ne hx hi,separate (u i),patched_cone ha hr hsep hx hi⟩
    push Not at e
    apply round_profile hc hx
    filter_upwards [eventually_all.mpr (fun i => correction_near hr (lt_of_not_ge (e i)))] with y hy
    simp [patched,hy]
  obtain ⟨F,hF,hf⟩ := projected_norm patched_hom hp
  refine ⟨F,hF,fun i => ?_⟩
  rw [hf]
  have hn : u i ≠ 0 := norm_ne_zero_iff.mp ((ha.1 i).trans_ne one_ne_zero)
  have hi : Cone s (u i) (u i) := by simp [Cone,base_w (ha.1 i),unit_height (ha.1 i),hs.le]
  have hpos : 0 < height (u i) (u i) := (unit_height (ha.1 i)).symm ▸ one_pos
  have hlim : Tendsto (side (u i)) (𝓝 (u i)) (𝓝 0) := by
    have h₁ : ContinuousAt (side (u i)) (u i) := (coord_smooth _ hpos.ne').continuousAt
    simpa [side,coord,base_w (ha.1 i)] using h₁.tendsto
  filter_upwards [patched_cone ha hr hsep hn hi,hlim.eventually (he i),
    (height (u i)).continuous.continuousAt.eventually (lt_mem_nhds hpos)] with y hy hy' hny
  rw [hy,hy',abs_of_pos hny]

end Caps
end MinkowskiBilliard
