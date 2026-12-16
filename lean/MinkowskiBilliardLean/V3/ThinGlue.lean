module

public import MinkowskiBilliardLean.V3.ThinWalls

/-! A common positive level that agrees locally with each quadratic wall. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff RealInnerProductSpace
namespace MinkowskiBilliard.V3.Triangle.Isosceles



open Smoothing

def body (M : ℝ) (f g h : E → ℝ) :=
  {x : E | ‖x‖^2 + (ramp (adjust M f x) + ramp (adjust M g x) + ramp (adjust M h x)) <
    10 + ramp 1}

theorem rotate_body (M : ℝ) (f g h : E → ℝ) : body M f g h = body M g h f := by
  ext x
  simp only [body,mem_ofPred_eq]
  rw [add_comm _ (ramp (adjust M f x)),add_assoc]

theorem shut {f : E → ℝ} {u : E} (h : f u < 0) :
    ∀ᶠ M in atTop, adjust M f u < 0 := by
  filter_upwards [eventually_gt_atTop (11/(-f u))] with M hm
  unfold adjust
  linarith [(div_lt_iff₀ (neg_pos.mpr h)).mp hm,sq_nonneg ‖u‖]

theorem adj_smooth (M : ℝ) {f : E → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (adjust M f) :=
  ((contDiff_const.mul hf).sub (contDiff_id.norm_sq ℝ)).add contDiff_const

structure Cap (g : E → ℝ) (u : E) : Prop where
  smooth : ContDiff ℝ ∞ g
  zero : g u = 0
  reg : fderiv ℝ g u ≠ 0
  bound : ‖u‖^2 < 10
  inside : g 0 < 0
  convex : ∀ M, 8 ≤ M → ConvexOn ℝ univ (adjust M g)

variable {f g h : E → ℝ} {u v w : E}

theorem Cap.localize (hf : Cap f u) (hg : Cap g v) (hh : Cap h w)
    (h₁ : g u < 0) (h₂ : h u < 0) :
    ∀ᶠ M in atTop, Defining (body M f g h) u f := by
  filter_upwards [eventually_gt_atTop (0:ℝ),shut h₁,shut h₂] with M hm hv hw
  have he : 1 < adjust M f u := by rw [adjust,hf.zero,mul_zero];linarith [hf.bound]
  refine ⟨hf.zero,hf.reg,?_⟩
  filter_upwards [(adj_smooth M hf.smooth).continuous.continuousAt.eventually (lt_mem_nhds he),
    (adj_smooth M hg.smooth).continuous.continuousAt.eventually (gt_mem_nhds hv),
    (adj_smooth M hh.smooth).continuous.continuousAt.eventually (gt_mem_nhds hw)] with x hx hy hz
  refine ⟨hf.smooth.contDiffAt,?_⟩
  change 1 < adjust M f x at hx
  have hl := ramp_linear le_rfl hx.le
  simp only [body,mem_ofPred_eq,ramp_vanish (le_of_lt hy),ramp_vanish (le_of_lt hz),add_zero]
  unfold adjust at hl ⊢
  rw [← (show M * f x < M * 0 ↔ f x < 0 from mul_lt_mul_iff_right₀ hm),mul_zero]
  constructor <;> intro ht <;> linarith

theorem Cap.assemble (hf : Cap f u) (hg : Cap g v) (hh : Cap h w)
    (hu : g u < 0 ∧ h u < 0) (hv : h v < 0 ∧ f v < 0) (hw : f w < 0 ∧ g w < 0) :
    ∃ Ω, Domain Ω ∧ Positive Ω ∧ Defining Ω u f ∧ Defining Ω v g ∧ Defining Ω w h := by
  have all : ∀ᶠ M in atTop, Domain (body M f g h) ∧ Positive (body M f g h) := by
    filter_upwards [eventually_ge_atTop (8:ℝ),shut hf.inside,shut hg.inside,shut hh.inside]
      with M hm hf₀ hg₀ hh₀
    apply positive_level (f := fun x => ramp (adjust M f x) + ramp (adjust M g x) +
      ramp (adjust M h x))
    · exact ((ramp_smooth.comp (adj_smooth M hf.smooth)).add
        (ramp_smooth.comp (adj_smooth M hg.smooth))).add (ramp_smooth.comp (adj_smooth M hh.smooth))
    · exact ((ramp_comp (hf.convex M hm)).add (ramp_comp (hg.convex M hm))).add
        (ramp_comp (hh.convex M hm))
    · exact fun _ => add_nonneg (add_nonneg (ramp_nonneg _) (ramp_nonneg _)) (ramp_nonneg _)
    rw [ramp_vanish hf₀.le,ramp_vanish hg₀.le,ramp_vanish hh₀.le];linarith [ramp_nonneg 1]
  obtain ⟨M,⟨hd,hp⟩,ha,hb,hc⟩ := (all.and ((hf.localize hg hh hu.1 hu.2).and
    ((hg.localize hh hf hv.1 hv.2).and (hh.localize hf hg hw.1 hw.2)))).exists
  exact ⟨_,hd,hp,ha,by rwa [rotate_body],by rwa [rotate_body,rotate_body M g]⟩

end MinkowskiBilliard.V3.Triangle.Isosceles
