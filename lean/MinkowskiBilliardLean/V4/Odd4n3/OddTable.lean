module

public import MinkowskiBilliardLean.V4.Odd4n3.OddPatches
public import MinkowskiBilliardLean.V4.Odd4n3.OddReturn

/-! Exact realization of the prescribed polygon by one bounded smooth convex table. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff
namespace MinkowskiBilliard

namespace V4.Many4n3
open Real Size
variable [sz : Size]

open Smoothing
variable {δ : ℝ}

theorem switch_arg (i : Idx) (h : σ i ^ 2 = 1) (r : ℝ) :
    arg i (q i + shift i (σ i) (1+r)) = (1+r)^2-1 := by
  rw [map_add,arg_q,zero_add,arg,smul_apply,smul_eq_mul,tangentCoord,innerSL_apply_apply,
    shift,inner_add_right,inner_smul_right,inner_smul_right,ee,ew,mul_one,mul_zero,add_zero]
  unfold slope
  have hc := c_pos
  have hw := weight_pos
  field_simp
  linear_combination ((1+r)^2-1)*h

theorem switch_level (hδ : δ ∈ Ioo (0:ℝ) (1/2)) (i : Idx) (hi : σ i ^ 2 = 1) :
    ∀ᶠ r in 𝓝 (0:ℝ), level δ i (q i + shift i (σ i) (1+r)) = 0 ∧
      innerSL ℝ (D i (σ i) (1+r)) =
        (2*b) • normal δ i (q i + shift i (σ i) (1+r)) := by
  filter_upwards [graph_local hδ] with r hr
  constructor
  · rw [level,switch_arg i hi,hr.2,add_sub_cancel_left,wall,neg_apply,innerSL_apply_apply,
      shift,inner_add_right,inner_smul_right,inner_smul_right,we,ww]
    unfold slope gain
    ring
  · ext u
    rw [normal,switch_arg i hi,hr.1,smul_apply,smul_eq_mul,add_apply,
      smul_apply,smul_eq_mul,arg,smul_apply,smul_eq_mul,tangentCoord,wall,neg_apply,
      innerSL_apply_apply,innerSL_apply_apply,innerSL_apply_apply,D,inner_add_left,
      real_inner_smul_left,real_inner_smul_left]
    have hc := c_pos
    have hw := weight_pos
    rw [add_sub_cancel_left]
    field_simp
    linear_combination σ i*r*inner ℝ (e i) u*ratio

theorem contact_limit (i : Idx) : Tendsto (contact i) (𝓝 (0:ℝ)) (𝓝 (q i)) := by
  have h : Continuous (contact i) := by
    unfold contact
    split_ifs
    · unfold shift gain slope; fun_prop
    · unfold shift gain slope; fun_prop
    · fun_prop
  have h0 : contact i 0 = q i := by
    unfold contact
    split_ifs <;> norm_num [shift,gain,slope]
  exact h0 ▸ h.continuousAt.tendsto

theorem contact_level (hδ : δ ∈ Ioo (0:ℝ) (1/2)) (i : Idx) :
    ∀ᶠ r in 𝓝 (0:ℝ), level δ i (contact i r) = 0 ∧
      ∃ k : ℝ, 0 < k ∧ conormal i r = k • normal δ i (contact i r) := by
  by_cases hi : i ∈ switches
  · have hσ : σ i ^ 2 = 1 := by
      simp only [switches,Finset.mem_insert,Finset.mem_singleton] at hi
      rcases hi with rfl|rfl <;> norm_num [σ]
    filter_upwards [switch_level hδ i hσ] with r hr
    refine ⟨?_,2*b,mul_pos two_pos b_pos,?_⟩
    all_goals
      simp only [switches,Finset.mem_insert,Finset.mem_singleton] at hi
      rcases hi with rfl|rfl <;> norm_num [contact,conormal,σ] at hr ⊢ <;> tauto
  · simp only [switches,Finset.mem_insert,Finset.mem_singleton,not_or] at hi
    have he : arg i = 0 := by simp [arg,σ,hi.1,hi.2]
    refine Eventually.of_forall (fun r => ⟨?_,1,one_pos,?_⟩)
    · rw [contact,ite_eq_right hi.1,ite_eq_right hi.2,level,he,zero_apply,graph_zero,
        mul_zero,zero_add,add_sub_cancel_left,wall,neg_apply,innerSL_apply_apply,
        inner_smul_right,we,mul_zero,neg_zero]
    · rw [conormal,ite_eq_right hi.1,ite_eq_right hi.2,normal,he,smul_zero,zero_add,one_smul]

theorem convex_table : ∃ Ω : Set (V 2), Table Ω ∧ Convex ℝ Ω ∧ ∃ A, WallExtension Ω A := by
  obtain ⟨δ,Ω,hd,ht,hc,hg⟩ := level_table
  choose A hA using fun i => patch hd i ht.2.2.1 (hg i)
  refine ⟨Ω,ht,hc,A,?_,fun i => (hA i).1, fun i => (hA i).2.1,fun i => (hA i).2.2.1,?_⟩
  · intro i j hij
    rw [disjoint_left]
    intro u hi hj
    exact (hA i).2.2.2.1 u hi j hij |>.not_ge <|
      ((hA j).2.2.2.1 u hj i hij.symm).le
  · intro i
    filter_upwards [(contact_limit i).eventually (hA i).2.2.2.2,contact_level hd i] with r hr hh
    obtain ⟨hz,k,hk,he⟩ := hh
    obtain ⟨ha,hdef⟩ := hr hz
    exact ⟨ha,level δ i,hdef,k,hk,by rw [(level_deriv hd i _).fderiv,he]⟩

theorem convex_family_of_dual {F : Gauge 2} (hF : SmoothNorm F) (he : DualExtension F) :
    ∃ Ω, Table Ω ∧ Convex ℝ Ω ∧ OpenFamily F Ω count := by
  obtain ⟨Ω,ht,hc,A,hA⟩ := convex_table
  exact ⟨Ω,ht,hc,polygon_of_extensions hF he ht hc hA⟩

end V4.Many4n3
end MinkowskiBilliard
