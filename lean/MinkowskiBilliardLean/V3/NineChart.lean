module

public import MinkowskiBilliardLean.V3.NineSpacing

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff
namespace MinkowskiBilliard.Nine.Wide

open Smoothing Real

theorem δ_box : (0.1:ℝ) ∈ Ioo (0:ℝ) (1/2) := by norm_num
def patchSet (i : Idx) := chart 0.1 i '' Ioo (-0.2) 0.2

theorem sigma_box (i : Idx) : |σ i| ≤ 1 := by
  unfold σ
  split_ifs <;> norm_num

theorem radius_bound : 1/(2*b) ≤ 1.463 := by
  rw [div_le_iff₀ (mul_pos two_pos b_pos)]
  linarith [b_box.1]

theorem arg_bound (i : Idx) (z : V 2) : |arg i z| ≤ 0.44 * |tangentCoord i z| := by
  rw [arg,smul_apply,smul_eq_mul,abs_mul,abs_div,abs_of_pos (mul_pos c_pos weight_pos)]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  rw [div_le_iff₀ (mul_pos c_pos weight_pos)]
  have hh := mul_le_mul c_box.1.le W_box.1.le (by norm_num) c_pos.le
  linarith [sigma_box i]

theorem graph_height (i : Idx) (z : V 2) :
    |b*weight R*graph 0.1 (arg i z)| ≤ 0.074 * |tangentCoord i z| := by
  have h := (graph_bound δ_box (arg i z)).trans
    (mul_le_mul_of_nonneg_left (arg_bound i z) (by norm_num))
  exact (ma (ma ba Wa) h).trans (by
    linarith [abs_nonneg (tangentCoord i z)])

theorem chart_form (i : Idx) (t : ℝ) : chart 0.1 i t =
    q i + (t • e i + (b*weight R*graph 0.1 (arg i (chart 0.1 i t))) • w i) := by
  rw [arg,smul_apply,smul_eq_mul,chart_coord]
  rfl

theorem patch_bounds {i : Idx} {z : V 2} (hz : z ∈ patchSet i) :
    level 0.1 i z = 0 ∧ |tangentCoord i z| < 0.2 ∧
      ‖z-q i‖ < 0.215 ∧ ‖z‖^2 < 2.23 := by
  obtain ⟨t,ht,rfl⟩ := hz
  have th : |t| < 0.2 := abs_lt.mpr ht
  refine ⟨chart_level _ _ _,by rwa [chart_coord],?_⟩
  let u := b*weight R*graph 0.1 (arg i (chart 0.1 i t))
  have hu : |u| < 0.015 := by
    have h := graph_height i (chart 0.1 i t)
    rw [chart_coord] at h
    exact h.trans_lt (by linarith)
  constructor
  · rw [chart_form,add_sub_cancel_left]
    apply lt_of_le_of_lt (norm_add_le _ _)
    rw [norm_smul,norm_smul,en,wn,Real.norm_eq_abs,Real.norm_eq_abs]
    change |t| * 1 + |u| * 1 < _
    linarith
  · have he : chart 0.1 i t = t • e i + (u-1/(2*b)) • w i := by
      rw [chart_form,q]
      change -(1/(2*b)) • w i + (t • e i + u • w i) = _
      module
    have h₁ : |u-1/(2*b)| ≤ 1.478 := (sa hu.le
      ((ca (one_div_pos.mpr (mul_pos two_pos b_pos)).le).trans radius_bound)).trans (by norm_num)
    have h₂ := pa h₁ 2
    have h₃ := pa th.le 2
    rw [abs_of_nonneg (sq_nonneg _)] at h₂ h₃
    rw [← real_inner_self_eq_norm_sq,he,frame]
    nlinarith

theorem patch_norm {i : Idx} {z : V 2} (hz : z ∈ patchSet i) : ‖z‖ < 1.5 := by
  nlinarith [(patch_bounds hz).2.2.2]

theorem other_level {i j : Idx} (h : i ≠ j) {z : V 2} (hz : z ∈ patchSet j) :
    level 0.1 i z + 0.005 < 0 := by
  have ht : |tangentCoord i z| < 1.5 := (proj_bound (en i) z).trans_lt (patch_norm hz)
  have hg := (abs_le.mp (graph_height i z)).2
  have hw : wall i (z-q j) < 0.215 := by
    rw [wall,neg_apply,innerSL_apply_apply]
    exact (neg_le_abs _).trans_lt ((proj_bound (wn i) _).trans_lt (patch_bounds hz).2.2.1)
  rw [level,show z - q i = z-q j + (q j-q i) by abel,map_add]
  linarith [spacing h,b_box.1]

theorem disjoint_patches : Pairwise (fun i j => Disjoint (patchSet i) (patchSet j)) := by
  refine fun i j hij => disjoint_left.mpr fun z hz h => ?_
  linarith [other_level hij h,(patch_bounds hz).1]

theorem rise_exact {t : ℝ} (ht : |t| < 0.1) : rise 0.1 t = √(1+t) - 1 := by
  have h : |t/0.1| ≤ 1 := by rw [abs_div,abs_of_pos δ_box.1]; exact (div_le_one δ_box.1).mpr ht.le
  rw [rise,clipped,clip_id h,mul_div_cancel₀ _ δ_box.1.ne']

theorem rise_rate {t : ℝ} (ht : |t| < 0.1) :
    HasDerivAt (rise 0.1) (1/(2*√(1+t))) t ∧ 0 < 1+t := by
  have hp : 0 < 1+t := by linarith [(abs_lt.mp ht).1]
  refine ⟨?_,hp⟩
  have hd := ((((hasDerivAt_id' t).const_add 1).sqrt hp.ne').sub_const 1)
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [continuous_abs.continuousAt.eventually (gt_mem_nhds ht)] with x hx
  exact rise_exact hx

theorem patch_curved {i : Idx} (hi : i ∈ switches) {z : V 2} (hz : z ∈ patchSet i)
    (u : V 2) (hu : u ≠ 0) (he : fderiv ℝ (level 0.1 i) z u = 0) :
    0 < hessianDiag (level 0.1 i) z u := by
  have ha : σ i ≠ 0 := by
    simp only [switches,Finset.mem_insert,Finset.mem_singleton] at hi
    rcases hi with rfl|rfl <;> norm_num [σ]
  have hy := rise_rate (show |arg i z| < 0.1 by
    linarith [arg_bound i z,(patch_bounds hz).2.1])
  have hne : arg i u ≠ 0 := by
    intro h
    rw [(level_deriv δ_box i z).fderiv,normal,add_apply,smul_apply,h,smul_zero,
      zero_add,wall,neg_apply,innerSL_apply_apply,neg_eq_zero] at he
    rw [arg,smul_apply,smul_eq_mul] at h
    have ht : inner ℝ (e i) u = 0 :=
      (mul_eq_zero.mp h).resolve_left (div_ne_zero ha (mul_pos c_pos weight_pos).ne')
    have h' := basis_ew i u
    rw [ht,he,zero_smul,zero_smul,zero_add] at h'
    exact hu h'.symm
  rw [level_hessian δ_box i z hy.1]
  exact mul_pos (mul_pos (mul_pos b_pos weight_pos)
    (one_div_pos.mpr (mul_pos two_pos (sqrt_pos.mpr hy.2)))) (sq_pos_of_ne_zero hne)

end MinkowskiBilliard.Nine.Wide
