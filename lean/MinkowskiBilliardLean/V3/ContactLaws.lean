module

public import MinkowskiBilliardLean.V3.ContactChart

/-! Writing the two equations of each flight in the six graph coordinates. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff
namespace MinkowskiBilliard.V3.Planar

variable {F : Gauge 2} {Ω : Set P} {s : State 2} {b : Axis} {f : Arcs}

def phasePoint (F : Gauge 2) (a : State 2) (k : Bool) : P :=
  if k then momVector F a.2 else a.1

def stepIndex (i : Idx) : Fin 3 := if i.2 then i.1 else i.1-1

def start (F : Gauge 2) (a t : State 2) (k : Bool) := phasePoint F (if k then a else t) k

def forceVec (F : Gauge 2) (a t : State 2) (k : Bool) : P :=
  phasePoint F t (!k) - phasePoint F a (!k)

def law (F : Gauge 2) (X : Idx → P) (b : Axis) (f : Arcs) (i : Idx)
    (a t : State 2) : ℝ :=
  sign i * inner ℝ (velocity (b i) (deriv (f i) (param (X i) (b i) (start F a t i.2))))
    (forceVec F a t i.2)

theorem phasePoint_smooth (hF : SmoothNorm F) {a : State 2} (ha : a ∈ outgoing F Ω)
    (k : Bool) : ContDiffAt ℝ ∞ (fun z => phasePoint F z k) a := by
  cases k
  · exact contDiffAt_fst
  exact (mom_smooth hF ha.2.1).comp a contDiffAt_snd

theorem phasePoint_mem (hF : SmoothNorm F) {a : State 2} (ha : a ∈ outgoing F Ω)
    (k : Bool) : phasePoint F a k ∈ oval F Ω k := by
  cases k
  · exact ha.1
  obtain ⟨H,-,-,h⟩ := Polar.dual_frontier le_rfl hF
  exact (h _ ha.2.1).1

theorem mom_apply (F : Gauge 2) (v w : P) :
    inner ℝ (momVector F v) w = momentum F v w :=
  DFunLike.congr_fun ((InnerProductSpace.toDual ℝ P).apply_symm_apply _) w

theorem law_zero (hF : SmoothNorm F) {a t : State 2} (h : Step F Ω a t)
    {X : Idx → P} (i : Idx)
    (hl : LocalArc (oval F Ω i.2) (X i) (b i) (f i) (start F a t i.2)) :
    law F X b f i a t = 0 := by
  unfold law
  apply mul_eq_zero_of_right
  let T := velocity (b i) (deriv (f i) (param (X i) (b i) (start F a t i.2)))
  change inner ℝ T (forceVec F a t i.2) = 0
  rcases i with ⟨j,k⟩
  cases k
  · obtain ⟨g,hg,-,-,hr⟩ := h.2.2.2
    have he : momentum F a.2 T = momentum F t.2 T := hr _ (hl.tangent hg)
    change inner ℝ T (momVector F t.2 - momVector F a.2) = 0
    rw [real_inner_comm,inner_sub_left,mom_apply,mom_apply,he,sub_self]
  obtain ⟨H,hH,he,hp⟩ := Polar.dual_frontier le_rfl hF
  have hu := h.1.2.1
  have hunit := (Polar.ball_frontier hH).mp (he ▸ (hp _ hu).1)
  change LocalArc (frontier (dualBody F)) _ _ _ (momVector F a.2) at hl
  rw [he] at hl
  have hh := hl.tangent (Polar.level_defining hH hunit)
  rw [Polar.level_deriv hH (unit_ne_zero hunit),(hp _ hu).2,innerSL_apply_apply] at hh
  obtain ⟨r,-,hr,-⟩ := h.2.1.2
  change inner ℝ T (t.1 - a.1) = 0
  rw [hr,add_sub_cancel_left,inner_smul_right,real_inner_comm]
  exact mul_eq_zero_of_right _ hh

theorem law_smooth (hF : SmoothNorm F) {a t : State 2} (ha : a ∈ outgoing F Ω)
    (ht : t ∈ outgoing F Ω) {X : Idx → P} (i : Idx)
    (hx : start F a t i.2 = X i) (hf : ContDiffAt ℝ ∞ (f i) 0) :
    ContDiffAt ℝ ∞ (uncurry (law F X b f i)) (a,t) := by
  have hs : ContDiffAt ℝ ∞ (fun p : State 2 × State 2 => start F p.1 p.2 i.2) (a,t) := by
    unfold start
    split
    · exact (phasePoint_smooth hF ha _).comp (a,t) contDiffAt_fst
    exact (phasePoint_smooth hF ht _).comp (a,t) contDiffAt_snd
  have hn : ContDiffAt ℝ ∞ (fun p : State 2 × State 2 => forceVec F p.1 p.2 i.2) (a,t) :=
    ((phasePoint_smooth hF ht (!i.2)).comp (a,t) contDiffAt_snd).sub
      ((phasePoint_smooth hF ha (!i.2)).comp (a,t) contDiffAt_fst)
  have hd : ContDiffAt ℝ ∞ (deriv (f i)) (param (X i) (b i) (start F a t i.2)) := by
    rw [hx,param,sub_self,map_zero]
    exact (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const
  have h := hd.comp (a,t) ((param_smooth (X i) (b i)).contDiffAt.comp (a,t) hs)
  exact contDiffAt_const.mul ((contDiffAt_const.add (h.smul contDiffAt_const)).inner ℝ hn)

def cycle (F : Gauge 2) (Ω : Set P) (s : State 2) (j : Fin 3) := (billiard F Ω)^[j.val] s

theorem cycle_step (hs : s ∈ triangles F Ω) (j : Fin 3) :
    Step F Ω (cycle F Ω s j) (cycle F Ω s (j+1)) := by
  obtain ⟨ha,hb,hc⟩ := Polar.three_steps hs
  fin_cases j
  · exact ha
  · exact hb
  exact hc

theorem start_cycle (F : Gauge 2) (Ω : Set P) (s : State 2) (i : Idx) :
    start F (cycle F Ω s (stepIndex i)) (cycle F Ω s (stepIndex i + 1)) i.2 =
      atContact F Ω s i := by
  rcases i with ⟨j,_|_⟩ <;> simp [start,phasePoint,cycle,stepIndex,atContact]

theorem force_cycle (F : Gauge 2) (Ω : Set P) (s : State 2) (i : Idx) :
    forceVec F (cycle F Ω s (stepIndex i)) (cycle F Ω s (stepIndex i + 1)) i.2 =
      atContact F Ω s (forward i) - atContact F Ω s (back i) := by
  rcases i with ⟨j,_|_⟩ <;> simp [forceVec,phasePoint,cycle,stepIndex,atContact,forward,back]

def adjacentDiff (X : Idx → P) (i : Idx) := X (forward i) - X (back i)

theorem adjacent_transverse (hF : SmoothNorm F) (hs : s ∈ triangles F Ω) (i : Idx) :
    inner ℝ (adjacentDiff (atContact F Ω s) i)
      (adjacentDiff (atContact F Ω s) (forward i)) ≠ 0 := by
  let C := cycle F Ω s
  let p := fun j => momVector F (C j).2
  have hj (j : Fin 3) : 0 < inner ℝ (p j - p (j+1)) (C j).2 ∧
      inner ℝ (p j - p (j+1)) (C (j+1)).2 < 0 :=
    Polar.jump_signs (ContinuousLinearEquiv.refl ℝ _) hF (cycle_step hs j)
  rcases i with ⟨j,k⟩
  obtain ⟨r,hr,he,-⟩ := (cycle_step hs j).2.1.2
  have hc : (C (j+1)).1 - (C j).1 = r • (C j).2 := by
    change (C (j+1)).1 = (C j).1 + r • (C j).2 at he
    rw [he,add_sub_cancel_left]
  cases k
  · change inner ℝ (p j - p (j-1)) ((C (j+1)).1 - (C j).1) ≠ 0
    have h := (hj (j-1)).2
    rw [sub_add_cancel] at h
    rw [hc,inner_smul_right,← neg_sub (p (j-1)),inner_neg_left]
    exact mul_ne_zero hr.ne' (neg_ne_zero.mpr h.ne)
  change inner ℝ ((C (j+1)).1 - (C j).1) (p (j+1) - p (j+1-1)) ≠ 0
  rw [add_sub_cancel_right,hc,real_inner_comm,inner_smul_right,← neg_sub (p j),inner_neg_left]
  exact mul_ne_zero hr.ne' (neg_ne_zero.mpr (hj j).1.ne')

theorem nonzero_blocks (hF : SmoothNorm F) (hs : s ∈ triangles F Ω)
    (hg : LocalGraphs F Ω s b f) :
    (∀ i, normalCoeff (atContact F Ω s) b i ≠ 0) ∧ ∀ i, edge b f i ≠ 0 := by
  let X := atContact F Ω s
  have hsign (i : Idx) : sign i ≠ 0 := by unfold sign; split <;> norm_num
  have ht (i : Idx) : inner ℝ (dir b f i) (adjacentDiff X i) = 0 := by
    have h := law_zero (b := b) (f := f) (X := X) hF (cycle_step hs (stepIndex i)) i
      (by dsimp only [X]; rw [start_cycle]; exact (hg i).localArc.self_of_nhds (hg i).1)
    rw [law,start_cycle,force_cycle] at h
    have he : param (X i) (b i) (atContact F Ω s i) = 0 := by simp [param,X]
    rw [he] at h
    exact (mul_eq_zero.mp h).resolve_left (hsign i)
  constructor
  · intro i
    have hn : adjacentDiff X i ≠ 0 := fun he => adjacent_transverse hF hs i (by
      change inner ℝ (adjacentDiff X i) _ = 0
      rw [he,inner_zero_left])
    exact mul_ne_zero (hsign i) (orthogonal_ne (ht i) hn)
  intro i
  exact mul_ne_zero (hsign i) (edge_ne_of_normals (ht i) (ht (forward i))
    (adjacent_transverse hF hs i))

end MinkowskiBilliard.V3.Planar
