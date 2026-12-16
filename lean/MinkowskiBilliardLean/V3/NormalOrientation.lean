module

public import MinkowskiBilliardLean.V3.RecordLists

/-! Orienting the angular chart with the outward conormal of a graph. -/

@[expose] public section
noncomputable section
open Filter Topology Function Real Set
open scoped ContDiff
namespace MinkowskiBilliard.V3.Planar

variable {Ω : Set P} {x : P} {k : Bool} {f : ℝ → ℝ}

def IsOuter (Ω : Set P) (x N : P) :=
  ∃ g, Defining Ω x g ∧ ∃ r : ℝ, 0 < r ∧ innerSL ℝ N = r • fderiv ℝ g x

theorem outward_support {v : P} (hΩ : Domain Ω) (hx : x ∈ frontier Ω)
    (hv : IsOuter Ω x v) : support Ω v = inner ℝ v x := by
  obtain ⟨g,hg,r,hr,he⟩ := hv
  have hm := Polar.normal_max hΩ hx hg hr he
  exact IsGreatest.csSup_eq ⟨⟨x,hx.1,rfl⟩,by rintro _ ⟨y,hy,rfl⟩; exact hm _ hy⟩

theorem orient_arc (hΩ : Domain Ω) (hf : GraphAt (frontier Ω) x k f)
    {N : P} (hn : IsOuter Ω x N) :
    ∃ neg : Bool, (∃ r : ℝ, 0 < r ∧ N = r • direction (normalAngle k neg f 0)) ∧
    ∀ᶠ t in 𝓝 0, support Ω (direction (normalAngle k neg f t)) =
      inner ℝ (direction (normalAngle k neg f t)) (arc x k f t) := by
  obtain ⟨g,hg,r,hr,he⟩ := hn
  let A := arc x k f
  let M := fun y => (InnerProductSpace.toDual ℝ P).symm (fderiv ℝ g y)
  have hm (y) : innerSL ℝ (M y) = fderiv ℝ g y :=
    (InnerProductSpace.toDual ℝ P).apply_symm_apply _
  have ha : A 0 = x := by simp [A,arc,hf.2.1]
  have ht : Tendsto A (𝓝 0) (𝓝 x) :=
    (arc_smooth hf).continuousAt.tendsto.mono_right (by change 𝓝 (A 0) ≤ _; rw [ha])
  have hnear := (hf.localArc.self_of_nhds hf.1).inside
  rw [param,sub_self,map_zero] at hnear
  have hh : ∀ᶠ t in 𝓝 0, Defining Ω (A t) g ∧
      M (A t) = axisMap (!k) (M (A t)) • (basisVec (!k) - deriv f t • basisVec k) := by
    filter_upwards [ht.eventually hg.near_zero,ht.eventually (Defining.frontier_iff hg),
      ht.eventually hf.localArc,hnear] with t ht' hh hl hy
    have hg' := ht' (hh.mp hy)
    refine ⟨hg',orthogonal_eq ?_⟩
    rw [real_inner_comm,← innerSL_apply_apply,hm]
    have h := (hl hy).tangent hg'
    rwa [(arc_axes x k f t).1] at h
  let c := fun t => axisMap (!k) (M (A t))
  have hc : ContinuousAt c 0 := by
    have hd : ContDiffAt ℝ ∞ (fderiv ℝ g) (A 0) := by
      rw [ha]; exact hg.2.2.self_of_nhds.1.fderiv_right (by simp)
    exact (axisMap (!k)).continuous.continuousAt.comp
      ((InnerProductSpace.toDual ℝ P).symm.continuous.continuousAt.comp
        (hd.continuousAt.comp (arc_smooth hf).continuousAt))
  have hn0 : c 0 ≠ 0 := by
    intro e
    have h := hh.self_of_nhds.2
    change M (A 0) = c 0 • _ at h
    rw [e,zero_smul,ha] at h
    exact hg.2.1 (by rw [← hm,h,map_zero])
  let neg : Bool := decide (c 0 < 0)
  let q := fun t => (if neg then (-1:ℝ) else 1) * Real.cos (Real.arctan (deriv f t))
  have hp : ∀ᶠ t in 𝓝 0, 0 < c t / q t := by
    rcases hn0.lt_or_gt with h|h
    · filter_upwards [hc.eventually (gt_mem_nhds h)] with t ht'
      apply div_pos_of_neg_of_neg ht'
      simp [q,neg,h,Real.cos_arctan_pos]
    filter_upwards [hc.eventually (lt_mem_nhds h)] with t ht'
    exact div_pos ht' (by simp [q,neg,h.not_gt,Real.cos_arctan_pos])
  have hv : ∀ᶠ t in 𝓝 0, innerSL ℝ (direction (normalAngle k neg f t)) =
      (c t / q t)⁻¹ • fderiv ℝ g (A t) := by
    filter_upwards [hp,hh] with t h h'
    have hq : q t ≠ 0 := by intro e; rw [e,div_zero] at h; exact lt_irrefl _ h
    have hu : (c t / q t) • direction (normalAngle k neg f t) = M (A t) := by
      rw [normalAngle,comp_apply,angle_direction,smul_smul,← show q t = _ from rfl,
        div_mul_cancel₀ _ hq]
      exact h'.2.symm
    rw [← hm,← hu,map_smul,inv_smul_smul₀ h.ne']
  refine ⟨neg,⟨r * (c 0 / q 0),mul_pos hr hp.self_of_nhds,?_⟩,?_⟩
  · apply (InnerProductSpace.toDual ℝ P).injective
    change innerSL ℝ N = innerSL ℝ _
    have hh' := hv.self_of_nhds
    rw [ha] at hh'
    rw [he,map_smul,hh',mul_smul,smul_inv_smul₀ hp.self_of_nhds.ne']
  filter_upwards [hv,hp,hh,hnear] with t ht' hp' hg' hy
  exact outward_support hΩ hy ⟨g,hg'.1,_,inv_pos.mpr hp',ht'⟩

end MinkowskiBilliard.V3.Planar
