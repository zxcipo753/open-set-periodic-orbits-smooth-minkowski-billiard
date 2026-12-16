module

public import MinkowskiBilliardLean.V3.EdgeStationary
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

@[expose] public section
noncomputable section
open Set Filter Topology Function Real
open scoped ContDiff RealInnerProductSpace
namespace MinkowskiBilliard.V3.Triangle.Regular.Edge

open Tilt

theorem splitSq {e v : Plane} (he : ‖e‖ = 1) (hv : ‖v‖ = 1) :
    ⟪e,v⟫^2 + ⟪R e,v⟫^2 = 1 := by
  have h := congrArg (fun w => ⟪w,v⟫) (split_unit he v)
  simp only [inner_add_left,real_inner_smul_left,real_inner_self_eq_norm_sq,hv] at h
  linarith

theorem rayExists {e v : Plane} (he : ‖e‖ = 1) (hv : ‖v‖ = 1) :
    ∃ t : ℝ, |t| ≤ π ∧ ray e t = v := by
  have h := splitSq he hv
  have hc := cos_arccos (x := ⟪e,v⟫) (by nlinarith [sq_nonneg ⟪R e,v⟫])
    (by nlinarith [sq_nonneg ⟪R e,v⟫])
  have hs := sin_arccos ⟪e,v⟫
  rw [show 1-⟪e,v⟫^2 = ⟪R e,v⟫^2 by linarith,sqrt_sq_eq_abs] at hs
  have ha := arccos_nonneg ⟪e,v⟫
  have hb := arccos_le_pi ⟪e,v⟫
  rcases le_total 0 ⟪R e,v⟫ with hp|hp
  · refine ⟨_,by rw [abs_of_nonneg ha];exact hb,?_⟩
    rw [ray,hc,hs,abs_of_nonneg hp];exact (split_unit he v).symm
  refine ⟨-arccos ⟪e,v⟫,by rw [abs_neg,abs_of_nonneg ha];exact hb,?_⟩
  rw [ray,cos_neg,sin_neg,hc,hs,abs_of_nonpos hp,neg_neg]
  exact (split_unit he v).symm

theorem rayAdd (e : Plane) (x y : ℝ) : ray e (x+y) = ray (ray e x) y := by
  simp only [ray,cos_add,sin_add,map_add,map_smul,rr]
  module

theorem anglePath {e : Plane} (he : ‖e‖ = 1) {v : ℝ → Plane} {x : ℝ}
    (h : ContDiffAt ℝ ∞ v 0) (hv : ∀ᶠ t in 𝓝 0, ‖v t‖ = 1) (h0 : ray e x = v 0) :
    ∃ a : ℝ → ℝ, ContDiffAt ℝ ∞ a 0 ∧ a 0 = x ∧
      (∀ᶠ t in 𝓝 0, ray e (a t) = v t) ∧
      deriv a =ᶠ[𝓝 0] (fun t => ⟪R (v t),deriv v t⟫) := by
  let u := v 0
  let f := fun t => ⟪R u,v t⟫
  let a := fun t => x+arcsin (f t)
  have hu : ‖u‖ = 1 := hv.self_of_nhds
  have hf : ContDiffAt ℝ ∞ f 0 := contDiffAt_const.inner ℝ h
  have hf0 : f 0 = 0 := by unfold f u;rw [real_inner_comm,ortho]
  have ha : ContDiffAt ℝ ∞ a 0 :=
    contDiffAt_const.add ((contDiffAt_arcsin (by rw [hf0];norm_num)
      (by rw [hf0];norm_num)).comp 0 hf)
  have hg : 0 < ⟪u,v 0⟫ := by change 0 < ⟪u,u⟫;rw [real_inner_self_eq_norm_sq,hu];norm_num
  have heq : (ray e ∘ a) =ᶠ[𝓝 0] v := by
    filter_upwards [hv,((continuousAt_const (y := u)).inner (𝕜 := ℝ) h.continuousAt).eventually
      (lt_mem_nhds hg)] with t ht ht'
    have hs := splitSq hu ht
    have h1 := sin_arcsin (x := ⟪R u,v t⟫) (by nlinarith [sq_nonneg ⟪u,v t⟫])
      (by nlinarith [sq_nonneg ⟪u,v t⟫])
    have h2 : cos (arcsin ⟪R u,v t⟫) = ⟪u,v t⟫ := by
      rw [cos_arcsin,show 1-⟪R u,v t⟫^2 = ⟪u,v t⟫^2 by linarith,sqrt_sq ht'.le]
    rw [comp_apply];unfold a;rw [rayAdd,h0,ray];unfold f;rw [h1,h2]
    exact (split_unit hu _).symm
  refine ⟨a,ha,by simp [a,hf0],heq,?_⟩
  filter_upwards [heq,heq.deriv,(ha.of_le (by simp : (1:ℕ∞ω) ≤ ∞)).eventually
    (by simp)] with t ht hd ht'
  have hh := ((rayD e (a t)).scomp t (ht'.differentiableAt one_ne_zero).hasDerivAt).deriv
  rw [← hd,hh,← ht,comp_apply,real_inner_smul_right,real_inner_self_eq_norm_sq,
    unitR (rayUnit he _),one_pow,mul_one]

end MinkowskiBilliard.V3.Triangle.Regular.Edge
