module

public import MinkowskiBilliardLean.NonagonClosure
public import MinkowskiBilliardLean.UnitVelocity

/-! The required local germs, apart from the billiard dynamics. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff
namespace MinkowskiBilliard

namespace Nine
open Real

/-- The nine covector arcs to be retained by the norm. -/
def DualExtension (F : Gauge 2) : Prop :=
  ∀ j, ∀ᶠ s in 𝓝 (0:ℝ), momentum F (ray j s) = arc j s

def contact (j : Idx) (r : ℝ) : V 2 :=
  q j + if j = 0 then shift 0 (-1) (1+r) else if j = 5 then shift 5 1 (1+r) else r • e j

def conormal (j : Idx) (r : ℝ) : Cov :=
  if j = 0 then innerSL ℝ (D 0 (-1) (1+r)) else
  if j = 5 then innerSL ℝ (D 5 1 (1+r)) else wall j

def switches : Finset Idx := {0,5}

/-- Prescribed boundary germs and their outward conormals.
The local chart multiplier may vary with the point. -/
structure WallExtension (Ω : Set (V 2)) (A : Idx → Set (V 2)) : Prop where
  separate : Pairwise (fun i j => Disjoint (A i) (A j))
  conn : ∀ i, IsConnected (A i)
  patches : ∀ i, ∃ W, IsOpen W ∧ A i = W ∩ frontier Ω
  shape : ∀ i, if i ∈ switches then Curved Ω (A i) else Straight (A i)
  germ : ∀ i, ∀ᶠ r in 𝓝 (0:ℝ), contact i r ∈ A i ∧
    ∃ g, Defining Ω (contact i r) g ∧ ∃ k : ℝ, 0 < k ∧
      conormal i r = k • fderiv ℝ g (contact i r)

variable {f : Param → Free} {F : Gauge 2} {Ω : Set (V 2)} {A : Idx → Set (V 2)}

theorem WallExtension.boundary (ha : WallExtension Ω A) {j : Idx} {u : V 2} (h : u ∈ A j) :
    u ∈ frontier Ω := by
  obtain ⟨W,-,hw⟩ := ha.patches j
  rw [hw] at h
  exact h.2

def offset (f : Param → Free) (j : Idx) (a : Param) : ℝ :=
  if h : j ≠ 0 ∧ j ≠ 5 then f a ⟨j,h⟩ else if j = 0 then a.2+a.1 else a.2-a.1

theorem on_patch (f : Param → Free) (i : Idx) (a : Param) :
    point f i a = contact i (offset f i a) := by
  by_cases h : i ≠ 0 ∧ i ≠ 5
  · rw [point,base_flat h,free_flat h]
    simp [contact,offset,h.1,h.2]
  · push Not at h
    by_cases hz : i = 0
    · subst i
      simp [point,base₀,contact,offset,x,add_assoc]
    · have hi := h hz
      subst i
      simp [point,base₅,contact,offset,y,sub_eq_add_neg,add_assoc]

theorem offset_limit (hf : f 0 = 0) (hc : ContinuousAt f 0) (i : Idx) :
    Tendsto (offset f i) (𝓝 0) (𝓝 0) := by
  unfold offset
  by_cases h : i ≠ 0 ∧ i ≠ 5
  · have hd : ContinuousAt (fun a => f a ⟨i,h⟩) 0 :=
      (continuous_apply _).continuousAt.comp hc
    simpa [h.1,h.2,ContinuousAt,hf] using hd
  · push Not at h
    by_cases hz : i = 0
    · subst i
      simpa [ContinuousAt] using! (continuousAt_snd (p := (0:Param))).add continuousAt_fst
    · have hi := h hz
      subst i
      simpa [ContinuousAt] using! (continuousAt_snd (p := (0:Param))).sub continuousAt_fst

theorem flat_jump {i : Idx} (hi : i ≠ 0 ∧ i ≠ 5) (a : Param) :
    jump i a = (-jump i a (w i)) • wall i := by
  have h : jump i a (e i) = 0 := sub_eq_zero.mpr (flat a.1 a.2 i hi.1 hi.2)
  ext u
  have he := congrArg (jump i a) (basis_ew i u)
  rw [map_add,map_smul,map_smul,h,smul_zero,zero_add,smul_eq_mul] at he
  rw [← he,smul_apply,smul_eq_mul,wall,neg_apply,innerSL_apply_apply]
  ring

theorem jump_factor (f : Param → Free) (i : Idx) :
    ∀ᶠ a in 𝓝 (0:Param), ∃ k : ℝ, 0 < k ∧ jump i a = k • conormal i (offset f i a) := by
  by_cases h₀ : i = 0
  · subst i
    have h : Continuous y := by unfold y; fun_prop
    filter_upwards [h.continuousAt.eventually (lt_mem_nhds (by norm_num [y] : 0 < y 0))]
      with a ha
    refine ⟨y a,ha,?_⟩
    ext u
    rw [jump,show step.symm 0 = 8 by rfl,sub_apply,mom,mom,p,p,
      innerSL_apply_apply,innerSL_apply_apply,← inner_sub_left,(jumps a.1 a.2).1,real_inner_smul_left]
    simp [conormal,offset,y,add_assoc]
  by_cases h₅ : i = 5
  · subst i
    have h : Continuous x := by unfold x; fun_prop
    filter_upwards [h.continuousAt.eventually (lt_mem_nhds (by norm_num [x] : 0 < x 0))]
      with a ha
    refine ⟨x a,ha,?_⟩
    ext u
    rw [jump,show step.symm 5 = 4 by rfl,sub_apply,mom,mom,p,p,
      innerSL_apply_apply,innerSL_apply_apply,← inner_sub_left,(jumps a.1 a.2).2,real_inner_smul_left]
    simp [conormal,offset,x,sub_eq_add_neg,add_assoc]
  have hc : ContinuousAt (jump i) 0 :=
    (mom_diff _ _).continuousAt.sub (mom_diff _ _).continuousAt
  have hn : jump i 0 (w i) < 0 := by
    rw [jump_zero,smul_apply,smul_eq_mul,wall,neg_apply,innerSL_apply_apply,ww]
    linarith [b_pos]
  filter_upwards [(hc.clm_apply continuousAt_const).eventually (gt_mem_nhds hn)] with a ha
  exact ⟨_,neg_pos.mpr ha,by rw [conormal,ite_eq_right h₀,ite_eq_right h₅]; exact flat_jump ⟨h₀,h₅⟩ a⟩

theorem walls_near (ha : WallExtension Ω A) (hf : f 0 = 0) (hc : ContinuousAt f 0) :
    ∀ᶠ a in 𝓝 (0:Param), ∀ i, point f i a ∈ A i ∧
      ∃ g, Defining Ω (point f i a) g ∧ ∃ k : ℝ, 0 < k ∧
        jump i a = k • fderiv ℝ g (point f i a) := by
  apply eventually_all.mpr
  intro i
  filter_upwards [(offset_limit hf hc i).eventually (ha.germ i),jump_factor f i] with a h h'
  obtain ⟨hmem,g,hg,k,hk,he⟩ := h
  obtain ⟨l,hl,hl'⟩ := h'
  rw [on_patch]
  exact ⟨hmem,g,hg,l*k,mul_pos hl hk,by rw [hl',he,smul_smul]⟩

theorem arcs_near (he : DualExtension F) :
    ∀ᶠ a in 𝓝 (0:Param), ∀ i, momentum F (vel i a) = mom i a := by
  apply eventually_all.mpr
  intro i
  have h := (slot i).continuous.continuousAt (x := (0:Param))
  rw [ContinuousAt,map_zero] at h
  rw [mom_slot]
  exact h.eventually (he i)

end Nine
end MinkowskiBilliard
