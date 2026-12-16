module

public import MinkowskiBilliardLean.V3.NineFixed

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff
namespace MinkowskiBilliard.Nine.Wide

open Smoothing Real

theorem switch_bound {r : ℝ} (hr : |r| < 0.041) : |(1+r)^2-1| < 0.084 := by
  rw [show (1+r)^2-1 = 2*r+r^2 by ring]
  exact (aa (ma (ca (by norm_num : (0:ℝ) ≤ 2)) hr.le) (pa hr.le 2)).trans_lt (by norm_num)

theorem graph_exact {r : ℝ} (hr : |r| ≤ 0.04) :
    rise 0.1 ((1+r)^2-1) = r ∧ graph 0.1 ((1+r)^2-1) = r^2 + 2*r^3/3 := by
  let f := fun r : ℝ => graph 0.1 ((1+r)^2-1)
  let g := fun r : ℝ => r^2 + 2*r^3/3
  have hsub {s : ℝ} (hs : s ∈ Metric.ball (0:ℝ) 0.041) : rise 0.1 ((1+s)^2-1) = s := by
    rw [Metric.mem_ball,dist_zero_right,Real.norm_eq_abs] at hs
    rw [rise_exact ((switch_bound hs).trans (by norm_num)),add_sub_cancel,
      sqrt_sq (by linarith [(abs_lt.mp hs).1])]
    ring
  have hε : (0:ℝ) < 0.041 := by norm_num
  have hf : ContDiff ℝ ∞ f := (graph_smooth δ_box).comp
    (show ContDiff ℝ ∞ (fun r : ℝ => (1+r)^2-1) by fun_prop)
  have hg : ContDiff ℝ ∞ g := by unfold g; fun_prop
  have hd : EqOn (deriv f) (deriv g) (Metric.ball 0 0.041) := by
    intro r hr
    have h := hasDerivAt_id' r
    have h₁ := (graph_deriv δ_box ((1+r)^2-1)).comp r (((h.const_add 1).fun_pow 2).sub_const 1)
    have h₂ := (h.fun_pow 2).add (((h.fun_pow 3).const_mul 2).div_const 3)
    refine h₁.deriv.trans (Eq.trans ?_ h₂.deriv.symm)
    have hr' : rise 0.1 ((1+r)^2-1) = r := hsub hr
    simp only [hr']
    norm_num
    ring
  have heq := Metric.isOpen_ball.eqOn_of_deriv_eq (convex_ball (0:ℝ) 0.041).isPreconnected
    (hf.differentiable (by simp)).differentiableOn (hg.differentiable (by simp)).differentiableOn
    hd (Metric.mem_ball_self hε) (by simp [f,g])
  have h : r ∈ Metric.ball (0:ℝ) 0.041 := by
    rw [Metric.mem_ball,dist_zero_right,Real.norm_eq_abs]
    linarith
  exact ⟨hsub h,heq h⟩

theorem switch_exact (i : Idx) (hi : σ i ^ 2 = 1) {r : ℝ} (h : |r| ≤ 0.04) :
    level 0.1 i (q i + shift i (σ i) (1+r)) = 0 ∧
      innerSL ℝ (D i (σ i) (1+r)) =
        (2*b) • normal 0.1 i (q i + shift i (σ i) (1+r)) := by
  have hr := graph_exact h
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


theorem switch_mem (i : Idx) (hi : σ i ^ 2 = 1) {r : ℝ} (h : |r| ≤ 0.04) :
    q i + shift i (σ i) (1+r) ∈ patchSet i := by
  refine ⟨_,?_,chart_inverse _ _ _ (switch_exact i hi h).1⟩
  apply abs_lt.mp
  rw [map_add,tangent_q,zero_add,tangentCoord,innerSL_apply_apply,shift,inner_add_right,
    inner_smul_right,inner_smul_right,ee,ew,mul_one,mul_zero,add_zero,slope]
  have he := switch_bound (show |r| < 0.041 by linarith)
  have hw : |weight R/2| ≤ 1.22 := by rw [abs_div,abs_of_pos (two_pos : (0:ℝ) < 2)]; linarith [Wa]
  exact (ma (ma (ma (ca (by norm_num : (0:ℝ) ≤ 2)) ca') (sigma_box i))
    (ma hw he.le)).trans_lt (by norm_num)

theorem pos_mem {a : Param} (ha : a ∈ ConvexDraft.square) (i : Idx) : pos i a ∈ patchSet i := by
  obtain ⟨h,g⟩ := sq_param ha
  by_cases h₀ : i = 0
  · subst i
    have he := switch_mem 0 (by norm_num [σ]) ((aa g.le h.le).trans (by norm_num : (0.02:ℝ)+0.02 ≤ 0.04))
    simpa [pos₀,x,σ,add_assoc] using he
  by_cases h₅ : i = 5
  · subst i
    have he := switch_mem 5 (by norm_num [σ]) ((sa g.le h.le).trans (by norm_num : (0.02:ℝ)+0.02 ≤ 0.04))
    simpa [pos₅,y,σ,sub_eq_add_neg,add_assoc] using he
  rw [pos_flat ⟨h₀,h₅⟩]
  exact ⟨_,abs_lt.mp (travel_box ha ⟨i,h₀,h₅⟩),by simp [chart,σ,h₀,h₅]⟩

theorem jump_normal {a : Param} (ha : a ∈ ConvexDraft.square) (i : Idx) :
    ∃ k : ℝ, jump i a = k • normal 0.1 i (pos i a) := by
  obtain ⟨h,g⟩ := sq_param ha
  by_cases h₀ : i = 0
  · subst i
    have he := (switch_exact 0 (by norm_num [σ]) ((aa g.le h.le).trans (by norm_num :
      (0.02:ℝ)+0.02 ≤ 0.04))).2
    refine ⟨y a*(2*b),?_⟩
    rw [jump,show step.symm 0 = 8 by rfl,mom,mom,p,p,← map_sub,(jumps a.1 a.2).1,
      map_smul, mul_smul,pos₀]
    simpa [x,y,σ,add_assoc] using congrArg (fun f : Cov => y a • f) he
  by_cases h₅ : i = 5
  · subst i
    have he := (switch_exact 5 (by norm_num [σ]) ((sa g.le h.le).trans (by norm_num :
      (0.02:ℝ)+0.02 ≤ 0.04))).2
    refine ⟨x a*(2*b),?_⟩
    rw [jump,show step.symm 5 = 4 by rfl,mom,mom,p,p,← map_sub,(jumps a.1 a.2).2,
      map_smul, mul_smul,pos₅]
    simpa [x,y,σ,sub_eq_add_neg,add_assoc] using congrArg (fun f : Cov => x a • f) he
  exact ⟨-jump i a (w i),by simpa [normal,arg,σ,h₀,h₅] using (flat_jump ⟨h₀,h₅⟩ a)⟩

end MinkowskiBilliard.Nine.Wide
