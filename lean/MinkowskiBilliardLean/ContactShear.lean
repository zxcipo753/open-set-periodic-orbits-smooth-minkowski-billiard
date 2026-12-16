module

public import MinkowskiBilliardLean.VerticalChart
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! Moving the correct endpoint of a ball fiber onto a given smooth contact germ. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff
namespace MinkowskiBilliard

namespace Shear

variable {d : ℕ} {w q : V d} {g : V d → ℝ}

open Real

def width (R : ℝ) (y : V d) := √(R^2-‖y‖^2)

theorem vertical_interval {R : ℝ} (hw : ‖w‖ = 1) (hr : 0 < R)
    {x : V d} (h : ‖base w x‖ < R) (c : ℝ) :
    ‖x - c • w‖ < R ↔ |height w x - c| < width R (base w x) := by
  have hp : 0 < R^2-‖base w x‖^2 := by nlinarith [norm_nonneg (base w x)]
  rw [← sq_lt_sq₀ (norm_nonneg _) hr.le,pythagoras hw,width,
    ← sq_lt_sq₀ (abs_nonneg _) (sqrt_nonneg _),sq_abs,sq_sqrt hp.le]
  constructor <;> intro <;> linarith

theorem endpoint_side {a b c s : ℝ} (hb : b ≠ 0) (hs : |a-c| < s) :
    |a - (c - (if 0 < b then s else -s))| < s ↔ (a-c)*b < 0 := by
  rw [abs_lt] at hs ⊢
  rcases hb.lt_or_gt with h|h
  · rw [ite_eq_right (not_lt.mpr h.le),mul_neg_iff]
    constructor
    · intro hu; exact Or.inl ⟨by linarith,h⟩
    · rintro (h'|h') <;> constructor <;> linarith
  · rw [ite_eq_left h,mul_neg_iff]
    constructor
    · intro hu; exact Or.inr ⟨by linarith,h⟩
    · rintro (h'|h') <;> constructor <;> linarith

theorem contact_germ {R : ℝ} (hw : ‖w‖ = 1) (hr : ‖q‖ < R) (hz : g q = 0)
    (hg : ∀ᶠ x in 𝓝 q, ContDiffAt ℝ ∞ g x) (hn : fderiv ℝ g q w ≠ 0) :
    ∃ s : V d → ℝ, (∀ᶠ y in 𝓝 (base w q), ContDiffAt ℝ ∞ s y) ∧
      ∀ᶠ x in 𝓝 q, ‖move w s x‖ < R ↔ g x < 0 := by
  obtain ⟨Y,hy,hY⟩ := chart_inverse hw hz hg hn
  have hr' := (base_norm_le hw q).trans_lt hr
  have hr₀ := (norm_nonneg q).trans_lt hr
  have ht : Tendsto (Y ∘ base w) (𝓝 q) (𝓝 q) := by
    have h := hY.self_of_nhds.1.continuousAt.comp ((base w).continuous.continuousAt (x := q))
    simpa only [comp_apply,hy] using h.tendsto
  have he : ∀ᶠ x in 𝓝 q, base w ((Y ∘ base w) x) = base w x ∧ g ((Y ∘ base w) x) = 0 := by
    filter_upwards [(base w).continuous.continuousAt.eventually hY] with x hx
    have heq := hx.2
    rw [chart] at heq
    have h := congrArg (height w) heq
    rw [map_add,height_base hw,height_base hw,map_smul,unit_height hw,smul_eq_mul,mul_one,
      zero_add] at h
    rw [h,zero_smul,add_zero] at heq
    exact ⟨heq,h⟩
  have hd := graph_side hw hg.self_of_nhds hn ht he
  have hc : ∀ᶠ y in 𝓝 (base w q), ContDiffAt ℝ ∞ (width R) y := by
    filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds hr')] with y hy'
    exact (contDiffAt_const.sub (contDiff_norm_sq ℝ).contDiffAt).sqrt
      (by change R^2-‖y‖^2 ≠ 0; have hh : ‖y‖ < R := hy'; nlinarith [norm_nonneg y])
  let s := fun y => height w (Y y) - (if 0 < fderiv ℝ g q w then width R y else -width R y)
  refine ⟨s,?_,?_⟩
  · filter_upwards [hY,hc] with y h₁ h₂
    have hh := (height w).contDiff.contDiffAt.comp y h₁.1
    unfold s
    split_ifs
    · exact hh.sub h₂
    · exact hh.sub h₂.neg
  · have hp : 0 < width R (base w q) := sqrt_pos.mpr (by nlinarith [norm_nonneg (base w q)])
    have hs : ∀ᶠ x in 𝓝 q, |height w x - height w (Y (base w x))| < width R (base w x) := by
      have h₁ := (height w).continuous.continuousAt (x := q)
      have h₂ := (height w).continuous.continuousAt.comp
        (hY.self_of_nhds.1.continuousAt.comp ((base w).continuous.continuousAt (x := q)))
      exact (h₁.sub h₂).abs.eventually_lt (hc.self_of_nhds.continuousAt.comp
        (base w).continuous.continuousAt) (by simpa only [Pi.sub_apply,comp_apply,hy,sub_self,abs_zero] using hp)
    filter_upwards [hd,hs,(base w).continuous.norm.continuousAt.eventually
      (gt_mem_nhds hr')] with x hx hxt hxr
    rw [move,vertical_interval hw hr₀ hxr,hx]
    exact endpoint_side hn hxt

end Shear
end MinkowskiBilliard
