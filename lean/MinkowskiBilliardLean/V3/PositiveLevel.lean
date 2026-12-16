module

public import MinkowskiBilliardLean.V3.ExistenceSpec
public import MinkowskiBilliardLean.ConvexGluing
public import MinkowskiBilliardLean.LineConvexity

/-! Positive curvature for a squared Euclidean norm plus a smooth convex penalty. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff RealInnerProductSpace
namespace MinkowskiBilliard.V3.Triangle

variable {d : ℕ} {f : V d → ℝ}

theorem convex_second_nonneg (hs : ContDiff ℝ ∞ f) (hc : ConvexOn ℝ univ f)
    (x v : V d) : 0 ≤ hessianDiag f x v := by
  let g := fun t : ℝ => f (x + t • v)
  have hg : ConvexOn ℝ univ g := by
    refine ⟨convex_univ,fun a _ b _ r s hr hv he => ?_⟩
    unfold g
    rw [show x + (r • a + s • b) • v = r • (x+a • v) + s • (x+b • v) by
      rw [smul_add,smul_add,add_add_add_comm (r • x),← add_smul,he,one_smul]; module]
    exact hc.2 (mem_univ _) (mem_univ _) hr hv he
  have hm : Monotone (deriv g) := monotoneOn_univ.mp (hg.monotoneOn_deriv fun t _ =>
    (hs.differentiable (by simp) _).comp t (line_hasDerivAt x v t).differentiableAt)
  have h : HasDerivAt (deriv g) (hessianDiag f (x + (0:ℝ) • v) v) 0 := dd_line hs.contDiffAt
  simpa only [h.deriv,zero_smul,add_zero] using (show 0 ≤ deriv (deriv g) 0 from hm.deriv_nonneg)

theorem positive_level (hs : ContDiff ℝ ∞ f) (hc : ConvexOn ℝ univ f)
    (hn : ∀ x, 0 ≤ f x) {t : ℝ} (ht : f 0 < t) :
    let Ω := {x : V d | ‖x‖^2 + f x < t}
    Domain Ω ∧ Positive Ω := by
  let g := fun x : V d => ‖x‖^2 + f x
  have hg : ContDiff ℝ ∞ g := (contDiff_id.norm_sq ℝ).add hs
  have cv : ConvexOn ℝ univ g :=
    (convexOn_univ_norm.pow (fun _ _ => norm_nonneg _) 2).add hc
  have h0 : g 0 < t := by simpa [g] using ht
  have hb : Bornology.IsBounded {x | g x < t} := by
    apply (Metric.isBounded_ball (x := (0:V d)) (r := t+1)).subset
    intro x hx
    rw [Metric.mem_ball,dist_zero_right]
    change ‖x‖^2 + f x < t at hx
    nlinarith [hn x,sq_nonneg (‖x‖-1)]
  have hΩ := table_sublevel hg cv h0 hb
  refine ⟨hΩ,fun x hx => ?_⟩
  have ho := hΩ.1.2.2.1
  have he : g x = t := le_antisymm
    (closure_lt_subset_le hg.continuous continuous_const hx.1)
    (le_of_not_gt (fun h => hx.2 (by rw [ho.interior_eq]; exact h)))
  let G := fun y => g y - t
  have hd (y : V d) : fderiv ℝ G y = 2 • innerSL ℝ y + fderiv ℝ f y :=
    ((((hasStrictFDerivAt_norm_sq y).hasFDerivAt.add
      (hs.differentiable (by simp) y).hasFDerivAt).sub_const t).fderiv)
  refine ⟨G,⟨sub_eq_zero.mpr he,?_,Eventually.of_forall fun y =>
    ⟨hg.contDiffAt.sub contDiffAt_const,sub_neg.symm⟩⟩,fun v hv _ => ?_⟩
  · rw [show fderiv ℝ G x = fderiv ℝ g x from
      ((hg.differentiable (by simp) x).hasFDerivAt.sub_const t).fderiv]
    intro hz
    have h := convex_deriv_bound cv (hg.differentiable (by simp) x) 0
    rw [hz,zero_apply,he] at h
    linarith
  have hh := (((innerSL ℝ (E := V d)).hasFDerivAt (x := x)).const_smul (2:ℕ)).add
    ((hs.fderiv_right (m := 1) (by simp)).differentiable one_ne_zero x).hasFDerivAt
  have hd' := (hh.congr_of_eventuallyEq (Eventually.of_forall hd)).fderiv
  unfold hessianDiag
  rw [hd']
  rw [two_smul,add_apply,add_apply,add_apply,add_apply]
  change ⟪v,v⟫ + ⟪v,v⟫ + _ > 0
  rw [real_inner_self_eq_norm_sq]
  have h := convex_second_nonneg hs hc x v
  unfold hessianDiag at h
  nlinarith [norm_pos_iff.mpr hv]

end MinkowskiBilliard.V3.Triangle
