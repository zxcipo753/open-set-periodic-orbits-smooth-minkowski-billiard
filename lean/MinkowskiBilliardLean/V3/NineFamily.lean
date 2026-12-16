module

public import MinkowskiBilliardLean.V3.NineRealization

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff
namespace MinkowskiBilliard.Nine.Wide

open ConvexDraft (square)

theorem sq_open : IsOpen square := isOpen_Ioo.prod isOpen_Ioo
theorem sq_zero : (0:Param) ∈ square := by norm_num [ConvexDraft.square]

def state (F : Gauge 2) (i : Idx) (a : Param) : State 2 :=
  (pos i a, normalized F (vel i a))

def branch (F : Gauge 2) (i : Idx) := state F i '' square

variable {F : Gauge 2} {a : Param}

theorem state_iter (hF : SmoothNorm F) (he : MatchesSquare F) (ha : a ∈ square) (i : Idx) :
    (billiard F Ω)^[i.val] (state F 0 a) = state F i a := by
  have h := (square_polygon hF he ha).iterate hF table_convex.1.2.2.1 _ i.isLt.le
  unfold flight at h
  rw [ix_val] at h
  exact h

theorem state_out (hF : SmoothNorm F) (he : MatchesSquare F) (ha : a ∈ square) (i : Idx) :
    state F i a ∈ outgoing F Ω := by
  have h := ((square_polygon hF he ha).steps _ i.isLt).1
  unfold flight at h
  rw [ix_val] at h
  exact h

theorem state_mom (hF : SmoothNorm F) (he : MatchesSquare F) (ha : a ∈ square) (i : Idx) :
    momentum F (state F i a).2 = mom i a :=
  (hF.momentum_unit (vel_ne _ _)).trans (he a ha i)

theorem state_diff (hF : SmoothNorm F) (ha : a ∈ square) (i : Idx) :
    ContDiffAt ℝ ∞ (state F i) a :=
  (pos_smooth ha i).prodMk ((hF.unit_smooth (vel_ne i a)).comp a (vel_diff ha i))

theorem x_pos (ha : a ∈ square) : 0 < x a := by linarith [(abs_le.mp (sq_x ha)).1]
theorem y_pos (ha : a ∈ square) : 0 < y a := by linarith [(abs_le.mp (sq_y ha)).1]

theorem switch_fast (ha : a ∈ square) : dShift 0 (-1) (x a) ≠ 0 := by
  intro h
  have he := congrArg (inner ℝ (e 0)) h
  rw [dShift,inner_add_right,inner_smul_right,inner_smul_right,ee,ew,
    inner_zero_right,mul_one,mul_zero,add_zero] at he
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero c_pos.ne') (neg_ne_zero.mpr one_ne_zero))
    (mul_ne_zero weight_pos.ne' (x_pos ha).ne')) he

theorem dmom (i : Idx) (a d : Param) :
    fderiv ℝ (mom i) a d = slot i d • M i (slot i a) := by
  rw [mom_slot]
  have h := ((arc_smooth i).differentiable (by simp) (slot i a)).hasDerivAt.hasFDerivAt
  rw [(h.comp a (slot i).hasFDerivAt).fderiv]
  rfl

theorem injective_deriv (hF : SmoothNorm F) (he : MatchesSquare F) (ha : a ∈ square) :
    Injective (fderiv ℝ (state F 0) a) := by
  have hd := ((state_diff hF ha 0).differentiableAt (by simp)).hasFDerivAt
  have hg : (momentum F ∘ (fun t => (state F 0 t).2)) =ᶠ[𝓝 a] mom 0 := by
    filter_upwards [sq_open.mem_nhds ha] with t ht
    exact state_mom hF he ht 0
  have hunit := (state_out hF he ha 0).2.1
  have hdm := ((hF.momentum_diff (unit_ne_zero hunit)).hasFDerivAt.comp a hd.snd)
  have hp : (fun t => (state F 0 t).1) = base 0 := by
    funext t
    simp [state,pos,point]
  apply (LinearMap.ker_eq_bot (f := (fderiv ℝ (state F 0) a).toLinearMap)).mp
  apply LinearMap.ker_eq_bot'.mpr
  intro d hz
  change fderiv ℝ (state F 0) a d = 0 at hz
  have hv : fderiv ℝ (mom 0) a d = 0 := by
    rw [← hg.fderiv_eq,hdm.fderiv,ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply,hz,map_zero,map_zero]
  rw [dmom] at hv
  have hm : M 0 (slot 0 a) ≠ 0 := fun h =>
    MJ_ne 0 ((sq_slot ha 0).le.trans (by norm_num)) (by rw [h,zero_apply])
  have ht : d.1 = 0 := (smul_eq_zero.mp hv).resolve_right hm
  have hx : fderiv ℝ (base 0) a d = 0 := by
    rw [← hp,hd.fst.fderiv,ContinuousLinearMap.comp_apply,hz,map_zero]
  rw [dbase₀,ht,add_zero] at hx
  exact Prod.ext ht ((smul_eq_zero.mp hx).resolve_right (switch_fast ha))

theorem state_inj (hF : SmoothNorm F) (he : MatchesSquare F) : InjOn (state F 0) square := by
  intro a ha d hd h
  have h₁ : mom 0 a = mom 0 d := by rw [← state_mom hF he ha,← state_mom hF he hd,h]
  have hm := DFunLike.congr_fun h₁ (w 0)
  rw [mom,mom,p,p,(endpoints a.1 a.2).1,(endpoints d.1 d.2).1,innerSL_apply_apply,
    innerSL_apply_apply,parabola,parabola,inner_add_left,inner_add_left,real_inner_smul_left,
    real_inner_smul_left,real_inner_smul_left,real_inner_smul_left,ew,ww,mul_zero,zero_add,mul_one,
    mul_zero,zero_add,mul_one] at hm
  have ht : a.1 = d.1 := by linarith [mul_left_cancel₀ b_pos.ne' hm]
  have hp : pos 0 a = pos 0 d := congrArg Prod.fst h
  have h₂ := congrArg (inner ℝ (e 0)) hp
  rw [pos₀,pos₀,inner_add_right,inner_add_right,add_right_inj,shift,shift,
    inner_add_right,inner_add_right,inner_smul_right,inner_smul_right,inner_smul_right,
    inner_smul_right,ee,ew,mul_one,mul_zero,add_zero,mul_one,mul_zero,add_zero] at h₂
  have h₃ := mul_left_cancel₀ (mul_ne_zero (mul_ne_zero two_ne_zero c_pos.ne')
    (neg_ne_zero.mpr one_ne_zero)) h₂
  unfold slope at h₃
  have h₄ := mul_left_cancel₀ (div_ne_zero weight_pos.ne' two_ne_zero) h₃
  have hx := (sq_eq_sq₀ (x_pos ha).le (x_pos hd).le).mp (sub_left_inj.mp h₄)
  unfold x at hx
  exact Prod.ext ht (by linarith)

theorem family (hF : SmoothNorm F) (he : MatchesSquare F) : Family F Ω 9 (branch F 0) := by
  refine ⟨⟨_,0,sq_zero,rfl⟩,?_,?_⟩
  · let W := interior {s | s ∈ outgoing F Ω → s ∈ branch F 0}
    refine ⟨W,isOpen_interior,Subset.antisymm ?_ (fun _ h => (interior_subset h.1) h.2)⟩
    rintro _ ⟨a,ha,rfl⟩
    have hd : Module.finrank ℝ Param = 2*(2-1) := by simp [Param,Module.finrank_prod]
    obtain ⟨U,hu,hm,hs⟩ := section_lift (by decide) hF table_convex.1.2.2.1 hd
      ((state_diff hF ha 0).of_le (by simp)) (injective_deriv hF he ha)
      ((sq_open.eventually_mem ha).mono fun _ h => state_out hF he h 0)
      (p := fun s => s ∈ branch F 0)
      ((sq_open.eventually_mem ha).mono fun t h => ⟨t,h,rfl⟩)
    exact ⟨mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset (hu.mem_nhds hm)
      (fun t ht ho => hs t ⟨ht,ho⟩)),state_out hF he ha 0⟩
  · rintro _ ⟨a,ha,rfl⟩
    exact (square_polygon hF he ha).regular hF table_convex.1.2.2.1

theorem nonagon (hF : SmoothNorm F) (he : MatchesSquare F) : Nonagon F Ω (branch F 0) := by
  refine ⟨family hF he,?_,patchSet,switches,by decide,disjoint_patches,
    fun i => ⟨patch_connected i,patch_open i,patch_shape i,?_⟩⟩
  · rintro _ ⟨a,ha,rfl⟩
    exact perimeter_nine hF table_convex.1.2.2.1 (he a ha) (square_polygon hF he ha)
  · rintro _ ⟨a,ha,rfl⟩
    rw [state_iter hF he ha]
    exact pos_mem ha i

end MinkowskiBilliard.Nine.Wide
