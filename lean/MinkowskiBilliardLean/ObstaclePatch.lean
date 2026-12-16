module

public import MinkowskiBilliardLean.StraightenWall

/-! An arbitrarily small obstacle matching a prescribed contact, with a connected surrounding neighborhood. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff
namespace MinkowskiBilliard

namespace Obstacle
open Smoothing Shear
variable {d : ℕ} {w x q : V d}

structure Patch (q : V d) (g : V d → ℝ) where
  f : V d → ℝ
  U : Set (V d)
  smooth : ContDiff ℝ ∞ f
  regular : ∀ x, f x = 0 → fderiv ℝ f x ≠ 0
  neighborhood : U ∈ 𝓝 q
  isOpen : IsOpen U
  interior : ∃ x, f x < 0
  small : ∀ x, f x ≤ 0 → x ∈ U
  collar : IsConnected (U \ {y | f y ≤ 0})
  local_eq : ∀ᶠ x in 𝓝 q, 0 < f x ↔ g x < 0
  free : ∀ x ∈ U, g x < 0 → 0 < f x

theorem noncritical_comp {A : V d ≃ₜ V d} (ha : ContDiff ℝ ∞ A) (hi : ContDiff ℝ ∞ A.symm)
    {f : V d → ℝ} (hf : ContDiff ℝ ∞ f) (hn : fderiv ℝ f (A x) ≠ 0) :
    fderiv ℝ (f ∘ A) x ≠ 0 := by
  intro he
  have hd := ((hf.comp ha).differentiable (by simp) x).hasFDerivAt
  rw [he] at hd
  have hd' : HasFDerivAt (f ∘ A) (0 : V d →L[ℝ] ℝ) (A.symm (A x)) := by
    rw [A.symm_apply_apply]; exact hd
  have hs := hd'.comp (A x) (hi.differentiable (by simp) (A x)).hasFDerivAt
  rw [show (f ∘ A) ∘ A.symm = f by ext; simp] at hs
  exact hn hs.fderiv

theorem patch_exists {v : V d} {g : V d → ℝ} {W : Set (V d)}
    (hd : 2 ≤ d) (hz : g q = 0) (hg : ∀ᶠ y in 𝓝 q, ContDiffAt ℝ ∞ g y)
    (hn : fderiv ℝ g q v < 0) (hu : W ∈ 𝓝 q) :
    ∃ p : Patch q g, p.U ⊆ W := by
  have hv : v ≠ 0 := by intro e; rw [e,map_zero] at hn; exact lt_irrefl _ hn
  let w := -‖v‖⁻¹ • v
  have hw : ‖w‖ = 1 := by
    simp only [w,norm_smul,Real.norm_eq_abs,abs_neg,abs_of_pos (by positivity : 0 < ‖v‖⁻¹)]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)
  have hpos : 0 < fderiv ℝ g q w := by
    rw [show w = -‖v‖⁻¹ • v by rfl,map_smul,smul_eq_mul]
    exact mul_pos_of_neg_of_neg (by have := norm_pos_iff.mpr hv; exact neg_lt_zero.mpr (by positivity)) hn
  obtain ⟨A,ha,hi,hq,he⟩ := straighten hw hz hg hpos
  obtain ⟨B,hb,hbi,hbq,hs,hsub⟩ := shrink_chart ha hi hq hw (inter_mem hu he)
  let f := level w ∘ B
  let U := B ⁻¹' Metric.ball w 6
  have hm : ∀ x ∈ U, g x < 0 ↔ height w (B x) < 0 := fun x hx =>
    (hsub hx).2.trans (hs x)
  have ho : IsOpen U := Metric.isOpen_ball.preimage B.continuous
  have hU : U ∈ 𝓝 q := ho.mem_nhds (by simp [U,Metric.mem_ball,hbq,dist_eq_norm,hw])
  have heq : U \ {y | f y ≤ 0} = B.symm '' (Metric.ball w 6 \ cap w) :=
    preimage_as_image B (Metric.ball w 6 \ cap w)
  have hl (x : V d) (hx : x ∈ U) (hg' : g x < 0) : 0 < f x :=
    lt_of_not_ge fun h => ((hm x hx).mp hg').not_ge (cap_height h)
  refine ⟨⟨f,U,(level_smooth w).comp hb,fun x hx =>
    noncritical_comp hb hbi (level_smooth w) (normal_ne hw hx),hU,ho,?_,?_,?_,?_,hl⟩,
    fun x hx => (hsub hx).1⟩
  · exact ⟨B.symm w,by simp only [f,comp_apply,B.apply_symm_apply,center hw]; norm_num⟩
  · intro x hx
    rw [show U = B ⁻¹' Metric.ball w 6 by rfl,mem_preimage,Metric.mem_ball,dist_eq_norm]
    exact (cap_small hw hx).trans (by norm_num)
  · rw [heq]
    exact (collar_connected hd hw).image _ B.symm.continuous.continuousOn
  · filter_upwards [hU,B.continuous.norm.continuousAt.eventually (gt_mem_nhds
      (show ‖B q‖ < 1 by rw [hbq,norm_zero]; norm_num))] with x hx hnx
    rw [hm x hx]
    change 0 < level w (B x) ↔ _
    rw [front _ (le_of_lt hnx),neg_pos]

end Obstacle
end MinkowskiBilliard
