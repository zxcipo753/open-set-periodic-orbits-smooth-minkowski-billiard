module

public import MinkowskiBilliardLean.V4.Odd4n3.OddWalls
public import MinkowskiBilliardLean.SwitchGraph

/-! The global convex inequalities for the seven lines and the two curved contact patches. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff
namespace MinkowskiBilliard

namespace V4.Many4n3
open Real Size
variable [sz : Size]

open Smoothing
def σ (i : Idx) : ℝ := if i = 0 then -1 else if i = mid then 1 else 0

theorem weight_pos : 0 < weight R := by unfold weight; linarith [ratio_small,n_real]

def tangentCoord (i : Idx) : Cov := innerSL ℝ (e i)
def arg (i : Idx) : Cov := (σ i / (c*weight R)) • tangentCoord i

def level (δ : ℝ) (i : Idx) (y : V 2) : ℝ :=
  b*weight R*graph δ (arg i y) + wall i (y - q i)

def normal (δ : ℝ) (i : Idx) (y : V 2) : Cov :=
  (b*weight R*rise δ (arg i y)) • arg i + wall i

variable {δ : ℝ}

theorem tangent_q (i : Idx) : tangentCoord i (q i) = 0 := by
  rw [tangentCoord,q,innerSL_apply_apply,inner_smul_right,ew,mul_zero]

theorem arg_q (i : Idx) : arg i (q i) = 0 := by rw [arg,smul_apply,tangent_q,smul_zero]

theorem arg_w (i : Idx) : arg i (w i) = 0 := by
  rw [arg,smul_apply,tangentCoord,innerSL_apply_apply,ew,smul_zero]

theorem level_smooth (hδ : δ ∈ Ioo (0:ℝ) (1/2)) (i : Idx) : ContDiff ℝ ∞ (level δ i) :=
  (contDiff_const.mul ((graph_smooth hδ).comp (arg i).contDiff)).add
    ((wall i).contDiff.comp (contDiff_id.sub contDiff_const))

theorem level_convex (hδ : δ ∈ Ioo (0:ℝ) (1/2)) (i : Idx) :
    ConvexOn ℝ univ (level δ i) := by
  refine ⟨convex_univ,?_⟩
  intro x _ y _ u v hu hv huv
  have hg := (graph_convex hδ).2 (mem_univ (arg i x)) (mem_univ (arg i y)) hu hv huv
  have hh := mul_le_mul_of_nonneg_left hg (mul_pos b_pos weight_pos).le
  simp only [level,map_add,map_smul,map_sub,smul_eq_mul] at hh ⊢
  linear_combination hh + wall i (q i)*huv

theorem level_deriv (hδ : δ ∈ Ioo (0:ℝ) (1/2)) (i : Idx) (y : V 2) :
    HasFDerivAt (level δ i) (normal δ i y) y := by
  have h := (graph_deriv hδ (arg i y)).comp_hasFDerivAt y (arg i).hasFDerivAt
  have hd := (h.const_smul (b*weight R)).add
    ((wall i).hasFDerivAt.comp y ((hasFDerivAt_id (𝕜 := ℝ) y).sub_const (q i)))
  rw [smul_smul] at hd
  exact hd

theorem normal_w (δ : ℝ) (i : Idx) (y : V 2) : normal δ i y (w i) = -1 := by
  rw [normal,add_apply,smul_apply,arg_w,smul_zero,zero_add,wall,neg_apply,innerSL_apply_apply,ww]

theorem level_hessian (hδ : δ ∈ Ioo (0:ℝ) (1/2)) (i : Idx) (y : V 2)
    {r : ℝ} (hr : HasDerivAt (rise δ) r (arg i y)) (u : V 2) :
    hessianDiag (level δ i) y u = b*weight R*r*(arg i u)^2 := by
  have he : fderiv ℝ (level δ i) = normal δ i := funext fun x => (level_deriv hδ i x).fderiv
  have hh := (((hr.comp_hasFDerivAt y (arg i).hasFDerivAt).const_smul
    (b*weight R)).smul_const (arg i)).add_const (wall i)
  have h : HasFDerivAt (normal δ i)
      (((b*weight R) • r • arg i).smulRight (arg i)) y := hh
  rw [hessianDiag,he,h.fderiv,ContinuousLinearMap.smulRight_apply,
    smul_apply,smul_apply,smul_apply,smul_eq_mul,smul_eq_mul,smul_eq_mul]
  ring

theorem level_curved (hδ : δ ∈ Ioo (0:ℝ) (1/2)) {i : Idx} (hi : i ∈ switches) :
    ∀ᶠ y in 𝓝 (q i), ∀ u : V 2, u ≠ 0 → fderiv ℝ (level δ i) y u = 0 →
      0 < hessianDiag (level δ i) y u := by
  have ha : σ i ≠ 0 := by
    simp only [switches,Finset.mem_insert,Finset.mem_singleton] at hi
    rcases hi with rfl|rfl <;> norm_num [σ]
  have ht := (arg i).continuous.continuousAt (x := q i)
  rw [ContinuousAt,arg_q] at ht
  filter_upwards [ht.eventually (rise_deriv hδ.1)] with y hy
  intro u hu he
  have hne : arg i u ≠ 0 := by
    intro h
    rw [(level_deriv hδ i y).fderiv,normal,add_apply,smul_apply,h,smul_zero,
      zero_add,wall,neg_apply,innerSL_apply_apply,neg_eq_zero] at he
    rw [arg,smul_apply,smul_eq_mul] at h
    have ht' : inner ℝ (e i) u = 0 :=
      (mul_eq_zero.mp h).resolve_left (div_ne_zero ha (mul_pos c_pos weight_pos).ne')
    have h' := basis_ew i u
    rw [ht',he,zero_smul,zero_smul,zero_add] at h'
    exact hu h'.symm
  rw [level_hessian hδ i y hy.1]
  exact mul_pos (mul_pos (mul_pos b_pos weight_pos)
    (one_div_pos.mpr (mul_pos two_pos (sqrt_pos.mpr hy.2)))) (sq_pos_of_ne_zero hne)

theorem wall_q (i : Idx) : wall i (q i) = 1/(2*b) := by
  rw [wall,q,neg_apply,innerSL_apply_apply,inner_smul_right,ww,mul_one,neg_neg]

theorem wall_margin {i j : Idx} (h : i ≠ j) : wall i (q j - q i) < 0 := by
  have hw : w i ≠ w j := fun h' => h (q_injective (by rw [q,q,h']))
  have hp := real_inner_self_pos.mpr (sub_ne_zero.mpr hw)
  rw [inner_sub_left,inner_sub_right,inner_sub_right,ww,ww,real_inner_comm (w i) (w j)] at hp
  have hs : inner ℝ (w i) (w j) < 1 := by linarith
  rw [map_sub,wall_q,wall,neg_apply,q,innerSL_apply_apply,inner_smul_right,neg_mul,neg_neg]
  exact sub_neg.mpr (mul_lt_of_lt_one_right (one_div_pos.mpr (mul_pos two_pos b_pos)) hs)

theorem level_table :
    ∃ (δ : ℝ) (Ω : Set (V 2)), δ ∈ Ioo (0:ℝ) (1/2) ∧ Table Ω ∧ Convex ℝ Ω ∧
      ∀ i, ∀ᶠ y in 𝓝 (q i), y ∈ Ω ↔ level δ i y < 0 := by
  have h₀ (δ : ℝ) (i : Idx) : level δ i 0 < 0 := by
    rw [level,map_zero,graph_zero,mul_zero,zero_add,zero_sub,map_neg,wall_q]
    exact neg_lt_zero.mpr (one_div_pos.mpr (mul_pos two_pos b_pos))
  have hh : ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ i j, i ≠ j → level δ i (q j) < 0 := by
    apply eventually_all.mpr
    intro i
    apply eventually_all.mpr
    intro j
    by_cases h : i = j
    · exact Eventually.of_forall fun _ hi => (hi h).elim
    have lim : Tendsto (fun δ => level δ i (q j)) (𝓝[>] (0:ℝ)) (𝓝 (wall i (q j-q i))) := by
      simpa [level] using! ((graph_limit (arg i (q j))).const_mul (b*weight R)).add_const
        (wall i (q j-q i))
    exact (lim.eventually (gt_mem_nhds (wall_margin h))).mono fun _ h' _ => h'
  obtain ⟨δ,hd,h⟩ := ((eventually_mem_set.mpr
    (Ioo_mem_nhdsGT (by norm_num : (0:ℝ) < 1/2))).and hh).exists
  obtain ⟨Ω,ht,hc,hg⟩ := glue_finite q (level δ) (level_smooth hd) (level_convex hd) (h₀ δ) h
  exact ⟨δ,Ω,hd,ht,hc,hg⟩

end V4.Many4n3
end MinkowskiBilliard
