module

public import MinkowskiBilliardLean.V3.PositiveLevel

/-! A globally convex table with three prescribed second fundamental forms. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff RealInnerProductSpace
namespace MinkowskiBilliard.V3.Triangle.Equilateral
open Smoothing

variable {d : ℕ} {a b c : V d}

structure Frame (a b c : V d) : Prop where
  unit : ⟪a,a⟫ = 1
  next : ⟪b,b⟫ = 1
  last : ⟪c,c⟫ = 1
  ab : ⟪a,b⟫ = -1/2
  bc : ⟪b,c⟫ = -1/2
  ca : ⟪c,a⟫ = -1/2
  sum : a+b+c = 0

theorem Frame.rot (h : Frame a b c) : Frame b c a :=
  ⟨h.next,h.last,h.unit,h.bc,h.ca,h.ab,by rw [add_comm _ a,← add_assoc,h.sum]⟩

theorem frame_exists (hd : 2 ≤ d) : ∃ a b c : V d, Frame a b c := by
  let i : Fin d := ⟨0,by omega⟩
  let j : Fin d := ⟨1,by omega⟩
  let x : V d := EuclideanSpace.single i 1
  let y : V d := EuclideanSpace.single j 1
  have hij : i ≠ j := by simp [i,j]
  have hx : ⟪x,x⟫ = 1 := by simp [x]
  have hy : ⟪y,y⟫ = 1 := by simp [y]
  have hz : ⟪x,y⟫ = 0 := by simp [x,y,EuclideanSpace.inner_single_left,hij]
  have hw : ⟪y,x⟫ = 0 := (real_inner_comm _ _).trans hz
  refine ⟨x,(-1/2:ℝ) • x + (Real.sqrt 3/2) • y,
    (-1/2:ℝ) • x - (Real.sqrt 3/2) • y,hx,?_,?_,?_,?_,?_,by module⟩
  all_goals
    simp only [inner_add_left,inner_add_right,inner_sub_left,inner_sub_right,
      real_inner_smul_left,real_inner_smul_right,hx,hy,hz,hw]
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)]

def perp (a b c : V d) : V d →L[ℝ] V d :=
  ContinuousLinearMap.id ℝ _ - (2/3:ℝ) •
    ((innerSL ℝ a).smulRight a + (innerSL ℝ b).smulRight b + (innerSL ℝ c).smulRight c)

theorem perp_apply (x : V d) : perp a b c x = x - (2/3:ℝ) •
    (⟪a,x⟫ • a + ⟪b,x⟫ • b + ⟪c,x⟫ • c) := rfl

theorem perp_rot (a b c : V d) : perp b c a = perp a b c := by
  ext1 x
  rw [perp_apply,perp_apply,add_comm _ (⟪a,x⟫ • a),← add_assoc]

theorem Frame.zero (h : Frame a b c) : perp a b c a = 0 := by
  rw [perp_apply,h.unit,h.ca,real_inner_comm a b,h.ab,
    show c = -(a+b) from eq_neg_of_add_eq_zero_right h.sum]
  module

def cap (a x : V d) := ramp (6 * ⟪a,x⟫)

def penalty (a b c x : V d) :=
  3 * ‖perp a b c x‖^2 + (cap a x + cap b x + cap c x)

def table (a b c : V d) :=
  {x : V d | ‖x‖^2 + penalty a b c x < 1 + ramp 6}

theorem table_rot (a b c : V d) : table b c a = table a b c := by
  ext x
  simp only [table,mem_ofPred_eq,penalty,perp_rot a b c,add_comm _ (cap a x),← add_assoc]

theorem table_positive (a b c : V d) :
    Domain (table a b c) ∧ Positive (table a b c) := by
  have hcap (v : V d) : ContDiff ℝ ∞ (cap v) :=
    ramp_smooth.comp (contDiff_const.mul (innerSL ℝ v).contDiff)
  have cv (v : V d) : ConvexOn ℝ univ (cap v) := by
    apply ramp_comp (g := fun x => 6 * ⟪v,x⟫)
    refine ⟨convex_univ,fun x _ y _ r s _ _ _ => le_of_eq ?_⟩
    dsimp only
    rw [inner_add_right,real_inner_smul_right,real_inner_smul_right,smul_eq_mul,smul_eq_mul]
    ring
  apply positive_level (f := penalty a b c)
  · exact (contDiff_const.mul ((perp a b c).contDiff.norm_sq ℝ)).add
      (((hcap a).add (hcap b)).add (hcap c))
  · refine ConvexOn.add ?_ (((cv a).add (cv b)).add (cv c))
    refine ⟨convex_univ,fun x _ y _ r s hr hs he => ?_⟩
    dsimp only
    rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
    have h := (convexOn_univ_norm.pow (fun _ _ => norm_nonneg _) 2).2
      (mem_univ (perp a b c x)) (mem_univ (perp a b c y)) hr hs he
    simp only [smul_eq_mul,Pi.pow_apply] at h
    linarith
  · intro x
    unfold penalty cap
    exact add_nonneg (by positivity) (add_nonneg (add_nonneg (ramp_nonneg _) (ramp_nonneg _))
      (ramp_nonneg _))
  · simp only [penalty,cap,map_zero,norm_zero,inner_zero_right,mul_zero,ramp_vanish le_rfl]
    linarith [ramp_nonneg 6]

def localLevel (P : V d →L[ℝ] V d) (a x : V d) :=
  ‖x‖^2 + 3 * ‖P x‖^2 + 6 * ⟪a,x⟫ - 7

theorem local_smooth (P : V d →L[ℝ] V d) (a : V d) : ContDiff ℝ ∞ (localLevel P a) :=
  (((contDiff_id.norm_sq ℝ).add (contDiff_const.mul (P.contDiff.norm_sq ℝ))).add
    (contDiff_const.mul (innerSL ℝ a).contDiff)).sub contDiff_const

theorem local_deriv (P : V d →L[ℝ] V d) (a x : V d) :
    fderiv ℝ (localLevel P a) x =
      2 • innerSL ℝ x + (3:ℝ) • (2 • (innerSL ℝ (P x)).comp P) + (6:ℝ) • innerSL ℝ a :=
  ((((hasStrictFDerivAt_norm_sq x).hasFDerivAt.add (P.hasFDerivAt.norm_sq.const_smul (3:ℝ))).add
    ((innerSL ℝ a).hasFDerivAt.const_smul (6:ℝ))).sub_const 7).fderiv

theorem at_center (P : V d →L[ℝ] V d) (ha : P a = 0) (v : V d) :
    fderiv ℝ (localLevel P a) a v = 8 * ⟪a,v⟫ := by
  rw [local_deriv,ha,map_zero]
  simp [two_smul]
  ring

theorem Frame.defining (h : Frame a b c) :
    Defining (table a b c) a (localLevel (perp a b c) a) := by
  have hu := h.unit
  rw [real_inner_self_eq_norm_sq] at hu
  refine ⟨by unfold localLevel; rw [h.zero,hu,h.unit,norm_zero]; norm_num,?_,?_⟩
  · intro hz
    have he := at_center _ h.zero a
    rw [hz,zero_apply,h.unit] at he
    norm_num at he
  have hc (v : V d) : Continuous (fun x => 6 * ⟪v,x⟫) :=
    continuous_const.mul (innerSL ℝ v).continuous
  filter_upwards [(hc a).continuousAt.eventually (lt_mem_nhds
    (show 1 < 6 * ⟪a,a⟫ by rw [h.unit]; norm_num)),
    (hc b).continuousAt.eventually (gt_mem_nhds
    (show 6 * ⟪b,a⟫ < 0 by rw [real_inner_comm,h.ab]; norm_num)),
    (hc c).continuousAt.eventually (gt_mem_nhds
    (show 6 * ⟪c,a⟫ < 0 by rw [h.ca]; norm_num))] with x hx hy hz
  refine ⟨(local_smooth _ _).contDiffAt,?_⟩
  change 1 < 6 * ⟪a,x⟫ at hx
  simp only [table,mem_ofPred_eq,penalty,cap,localLevel,ramp_vanish (le_of_lt hy),
    ramp_vanish (le_of_lt hz)]
  have he := ramp_linear (by norm_num : (1:ℝ) ≤ 6) hx.le
  constructor <;> intro hh <;> linarith

end MinkowskiBilliard.V3.Triangle.Equilateral
