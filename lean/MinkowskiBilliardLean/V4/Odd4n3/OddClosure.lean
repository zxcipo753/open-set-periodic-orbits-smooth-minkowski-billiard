module

public import MinkowskiBilliardLean.V4.Odd4n3.OddData

/-! Local closure of the polygon. No existence or realization data are assumed. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff
namespace MinkowskiBilliard

namespace V4.Many4n3
open Real Size
variable [sz : Size]

def x (a : Param) := 1+a.2+a.1
def y (a : Param) := 1+a.2-a.1

theorem base₀ (a : Param) : base 0 a = q 0 + shift 0 (-1) (x a) := by
  simp [base,X,move,x]

theorem baseₘ (a : Param) : base mid a = q mid + shift mid 1 (y a) := by
  simp [base,X,move,y]

theorem base_flat {j : Idx} (h : j ≠ 0 ∧ j ≠ mid) (a : Param) : base j a = q j := by
  simp [base,X,move,h.1,h.2]

theorem dbase₀ (a d : Param) : fderiv ℝ (base 0) a d =
    (d.2+d.1) • dShift 0 (-1) (x a) := by
  have h := ((hasFDerivAt_snd (𝕜 := ℝ) (p := a)).const_add 1).add hasFDerivAt_fst
  have hd := (((shift_deriv 0 (-1) (x a)).hasFDerivAt.comp a h).const_add (q 0))
  rw [funext base₀]
  exact DFunLike.congr_fun hd.fderiv d

theorem dbaseₘ (a d : Param) : fderiv ℝ (base mid) a d =
    (d.2-d.1) • dShift mid 1 (y a) := by
  have h := ((hasFDerivAt_snd (𝕜 := ℝ) (p := a)).const_add 1).sub hasFDerivAt_fst
  have hd := (((shift_deriv mid 1 (y a)).hasFDerivAt.comp a h).const_add (q mid))
  rw [funext baseₘ]
  exact DFunLike.congr_fun hd.fderiv d

theorem curve_tangent (a d : Param) (i : Idx) :
    mom (step.symm i) a (fderiv ℝ (base i) a d) = mom i a (fderiv ℝ (base i) a d) := by
  by_cases h₀ : i = 0
  · subst i
    apply sub_eq_zero.mp
    rw [dbase₀, prev_zero, mom,mom,p,p,
      innerSL_apply_apply,innerSL_apply_apply,← inner_sub_left, (jumps a.1 a.2).1]
    unfold x
    rw [real_inner_smul_left, inner_smul_right,tangent _ _ _ (by norm_num),mul_zero,mul_zero]
  by_cases hₘ : i = mid
  · subst i
    apply sub_eq_zero.mp
    rw [dbaseₘ, prev_mid, mom,mom,p,p,
      innerSL_apply_apply,innerSL_apply_apply,← inner_sub_left, (jumps a.1 a.2).2]
    unfold y
    rw [real_inner_smul_left, inner_smul_right,tangent _ _ _ (by norm_num),mul_zero,mul_zero]
  rw [funext (base_flat ⟨h₀,hₘ⟩)]
  simp

def point (f : Param → Free) (i : Idx) (a : Param) := base i a + free i (f a)

theorem action_constant (f : Param → Free) (a : Param) :
    action step (fun i => mom i a) (fun i => point f i a) = (count:ℝ) := by
  refine (action_tangent step _ (fun i => base i a) _ ?_).trans (polygon_action a.1 a.2 0)
  intro i
  simpa [point] using flat_free a i (f a)

theorem center (i : Idx) : base (step i) 0 - base i 0 = vel i 0 := by
  rw [base_zero,base_zero,chord,vel,map_zero,ray_zero]

def Closes (a : Param) (z : Free) : Prop :=
  ∀ i, ∃ t : ℝ, 0 < t ∧
    (base (step i) a + free (step i) z) - (base i a + free i z) = t • vel i a

theorem closure :
    ∃ f : Param → Free, f 0 = 0 ∧ ∀ᶠ a in 𝓝 (0:Param), ContDiffAt ℝ ∞ f a ∧
      ∀ z, Closes a z ↔ z = f a := by
  have used : Surjective label := by
    rintro (_|_)
    · exact ⟨(mid,()),by simp [label]⟩
    · exact ⟨(0,()),by simp [label,show 0 < cut by have := cut_large; omega]⟩
  refine position_equations step cyclic label used dir free_dim mom col base vel free wall (count:ℝ)
    free_coords match_cols (fun _ => ⟨0,fun z => by simp⟩) free_tangent wall_cross
    (fun i => ⟨1,one_pos,by rw [one_smul,center]⟩)
    (fun i => (vel_smooth i).self_of_nhds.1.continuousAt) ?_ ?_
    (Eventually.of_forall columns) (Eventually.of_forall flat_free)
    (Eventually.of_forall fun a j i => curve_tangent a (dir j) i)
    (Eventually.of_forall fun a => polygon_action a.1 a.2 0)
  · exact eventually_all.mpr (fun i => (vel_smooth i).mono fun _ h => h.2)
  · exact Eventually.of_forall fun a i =>
      ⟨mom_diff i a, (base_smooth i).contDiffAt,
        fun _ => ((M_smooth i).comp (slot i).contDiff).contDiffAt⟩

def jump (j : Idx) (a : Param) : Cov := mom (step.symm j) a - mom j a

theorem jump_zero (j : Idx) : jump j 0 = (2*b) • wall j := by
  have h (i : Idx) : mom i 0 = innerSL ℝ (v i) := arc_zero i
  ext u
  rw [jump,h,h,sub_apply,innerSL_apply_apply,innerSL_apply_apply,← inner_sub_left,
    v_in (step.symm j), Equiv.apply_symm_apply,v]
  have he : c • e j - b • w j - (c • e j + b • w j) = (-2*b) • w j := by module
  rw [he,real_inner_smul_left,smul_apply,smul_eq_mul,wall,neg_apply,innerSL_apply_apply]
  ring

theorem crossings : ∀ᶠ a in 𝓝 (0:Param), ∀ i,
    0 < jump i a (vel (step.symm i) a) ∧ jump i a (vel i a) < 0 := by
  apply eventually_all.mpr
  intro i
  have hc : ContinuousAt (jump i) 0 :=
    (mom_diff _ _).continuousAt.sub (mom_diff _ _).continuousAt
  have hv (j : Idx) := (vel_smooth j).self_of_nhds.1.continuousAt
  have h₁ : 0 < jump i 0 (vel (step.symm i) 0) := by
    rw [jump_zero,smul_apply,smul_eq_mul,wall,neg_apply,innerSL_apply_apply,vel,
      map_zero,ray_zero, v_in,Equiv.apply_symm_apply,inner_sub_right,inner_smul_right,
      inner_smul_right,we,ww,mul_zero,mul_one,zero_sub,neg_neg]
    have := b_pos
    positivity
  have h₂ : jump i 0 (vel i 0) < 0 := by
    rw [jump_zero,smul_apply,smul_eq_mul]
    exact mul_neg_of_pos_of_neg (mul_pos two_pos b_pos) (wall_cross i)
  exact ((hc.clm_apply (hv (step.symm i))).eventually (lt_mem_nhds h₁)).and
    ((hc.clm_apply (hv i)).eventually (gt_mem_nhds h₂))

end V4.Many4n3
end MinkowskiBilliard
