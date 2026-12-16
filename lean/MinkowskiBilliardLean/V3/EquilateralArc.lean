module

public import MinkowskiBilliardLean.V3.EquilateralAgreement

/-! A rational arc on each equilateral contact, with the opposite vertex fixed. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff RealInnerProductSpace
namespace MinkowskiBilliard.V3.Triangle.Equilateral

variable {d : ℕ} {a b c : V d}

def shift (t : ℝ) := -24*t^2/(1+3*t^2)
def slide (t : ℝ) := 8*t/(1+3*t^2)

theorem shift_relation (t : ℝ) :
    8 * shift t + shift t ^ 2 + 3 * slide t ^ 2 = 0 := by
  unfold shift slide
  field_simp
  ring

theorem shift_smooth : ContDiff ℝ ∞ shift := by
  unfold shift
  fun_prop (disch := intro; positivity)

theorem slide_smooth : ContDiff ℝ ∞ slide := by
  unfold slide
  fun_prop (disch := intro; positivity)

def move (a b c : V d) (t : ℝ) := (1 + shift t) • a + slide t • (b-c)

theorem move_smooth (a b c : V d) : ContDiff ℝ ∞ (move a b c) :=
  ((contDiff_const.add shift_smooth).smul contDiff_const).add (slide_smooth.smul contDiff_const)

@[simp] theorem move_zero (a b c : V d) : move a b c 0 = a := by simp [move,shift,slide]

theorem move_deriv (a b c : V d) :
    HasDerivAt (move a b c) ((8:ℝ) • (b-c)) 0 := by
  have h := hasDerivAt_id' (0:ℝ)
  have h₁ : HasDerivAt shift 0 0 := by
    simpa [-neg_mul] using! (((h.pow 2).const_mul (-24)).div
      (((h.pow 2).const_mul 3).const_add 1) (by norm_num))
  have h₂ : HasDerivAt slide 8 0 := by
    simpa using! ((h.const_mul 8).div
      (((h.pow 2).const_mul 3).const_add 1) (by norm_num))
  simpa using! (((h₁.const_add 1).smul_const a).add (h₂.smul_const (b-c)))

theorem Frame.swap (h : Frame a b c) : Frame b a c :=
  ⟨h.next,h.unit,h.last,(real_inner_comm _ _).trans h.ab,(real_inner_comm _ _).trans h.ca,
    (real_inner_comm _ _).trans h.bc,by rw [add_comm b a,h.sum]⟩

theorem table_swap (a b c : V d) : table b a c = table a b c := by
  have h : perp b a c = perp a b c := by
    unfold perp
    rw [add_comm ((innerSL ℝ b).smulRight b)]
  ext x
  simp only [table,mem_ofPred_eq,penalty,h,add_comm (cap b x) (cap a x)]

theorem Frame.level (h : Frame a b c) (t : ℝ) :
    localLevel (perp a b c) a (move a b c t) = 0 := by
  have hb := h.rot.zero
  have hc := h.rot.rot.zero
  rw [perp_rot] at hb
  rw [perp_rot,perp_rot] at hc
  unfold localLevel move
  rw [map_add,map_smul,map_smul,map_sub,h.zero,hb,hc,sub_zero,smul_zero,smul_zero,add_zero,
    norm_zero,← real_inner_self_eq_norm_sq]
  simp only [inner_add_left,inner_add_right,inner_sub_left,inner_sub_right,
    real_inner_smul_left,real_inner_smul_right,h.unit,h.next,h.last,h.ab,h.bc,h.ca,
    real_inner_comm a b,real_inner_comm b c,real_inner_comm c a]
  linear_combination shift_relation t

theorem Frame.on_table (h : Frame a b c) :
    ∀ᶠ t in 𝓝 (0:ℝ), move a b c t ∈ frontier (table a b c) := by
  let G := localLevel (perp a b c) a
  have ht : Tendsto (move a b c) (𝓝 0) (𝓝 a) :=
    (move_smooth a b c).continuous.continuousAt.tendsto.mono_right (by rw [move_zero])
  have hn : Continuous (fun x => fderiv ℝ G x (ray a b)) :=
    ((local_smooth _ _).continuous_fderiv (by simp)).clm_apply continuous_const
  filter_upwards [ht.eventually (hn.continuousAt.eventually (gt_mem_nhds h.outward)),
    ht.eventually (eventually_eventually_nhds.mpr h.defining.2.2)] with t hneg hh
  exact frontier_of_defining ⟨h.level t,fun e =>
    (ne_of_lt hneg) (DFunLike.congr_fun e (ray a b)),hh⟩ hneg

theorem Frame.distance (h : Frame a b c) (t : ℝ) :
    ‖move a b c t - c‖^2 = 3 + 3 * slide t - 5 * shift t := by
  rw [← real_inner_self_eq_norm_sq,move]
  simp only [inner_add_left,inner_add_right,inner_sub_left,inner_sub_right,
    real_inner_smul_left,real_inner_smul_right,h.unit,h.next,h.last,h.ab,h.bc,h.ca,
    real_inner_comm a b,real_inner_comm b c,real_inner_comm c a]
  linear_combination shift_relation t

theorem Frame.perimeter (h : Frame a b c) :
    ∀ᶠ t in 𝓝 (0:ℝ),
    let L := ‖move b a c t - move a b c t‖ +
      ‖c - move b a c t‖ + ‖move a b c t - c‖
    (L - Real.sqrt 3 * (1 + shift t - slide t))^2 = 4 * (3 + 3 * slide t - 5 * shift t) := by
  have hs : Continuous (fun t => 1 + shift t - slide t) :=
    (continuous_const.add shift_smooth.continuous).sub slide_smooth.continuous
  filter_upwards [hs.continuousAt.eventually (lt_mem_nhds
    (show 0 < 1 + shift 0 - slide 0 by norm_num [shift,slide]))] with t ht
  have he : move b a c t - move a b c t = (1 + shift t - slide t) • (b-a) := by
    unfold move
    module
  have hn : ‖c - move b a c t‖ = ‖move a b c t - c‖ := by
    rw [norm_sub_rev]
    nlinarith [h.distance t,h.swap.distance t,norm_nonneg (move b a c t-c),
      norm_nonneg (move a b c t-c)]
  dsimp only
  rw [he,norm_smul,h.edge,Real.norm_of_nonneg (le_of_lt ht),hn]
  linear_combination 4 * h.distance t

end MinkowskiBilliard.V3.Triangle.Equilateral
