module

public import MinkowskiBilliardLean.V3.NinePerimeter

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff
namespace MinkowskiBilliard.Nine.Wide

open ConvexDraft (square)

def loc := invFunOn γ (Ico 0 perimeterL)
def chartS (i : Idx) := loc ∘ pos i
def chartPair (i j : Idx) (a : Param) : Param :=
  (chartS i a, mom j a (deriv γ (chartS i a)))

variable {a : Param}

theorem loc_spec {z : V 2} (hz : z ∈ frontier Ω) :
    loc z ∈ Ico 0 perimeterL ∧ γ (loc z) = z := by
  obtain ⟨t,ht,rfl⟩ := γ_bij.2.2 hz
  have he : loc (γ t) = t := γ_bij.invOn_invFunOn.1 ht
  rw [he]
  exact ⟨ht,rfl⟩

theorem chartS_spec (ha : a ∈ square) (i : Idx) :
    chartS i a ∈ Ico 0 perimeterL ∧ γ (chartS i a) = pos i a :=
  loc_spec (patch_boundary (pos_mem ha i))

theorem chartS_cont (ha : a ∈ square) (i : Idx) : ContinuousAt (chartS i) a := by
  have h := chartS_spec ha i
  have hn : pos i a ≠ γ 0 := fun he => γ_seam i (he ▸ pos_mem ha i)
  intro S hS
  let T := Icc 0 perimeterL \ interior S
  have hc : IsClosed (γ '' T) :=
    ((isCompact_Icc.diff isOpen_interior).image γ_smooth.continuous).isClosed
  have hne : pos i a ∈ (γ '' T)ᶜ := by
    rintro ⟨s,⟨hs,hns⟩,he⟩
    rcases hs.2.eq_or_lt with rfl | hlt
    · have he' : γ perimeterL = γ 0 := by simpa using γ_period 0
      exact hn (he.symm.trans he')
    · have e := γ_bij.2.1 (show s ∈ Ico 0 perimeterL from ⟨hs.1,hlt⟩) h.1
        (he.trans h.2.symm)
      exact hns (e.symm ▸ mem_interior_iff_mem_nhds.mpr hS)
  have ht := (pos_smooth ha i).continuousAt (hc.isOpen_compl.mem_nhds hne)
  rw [mem_map] at ht ⊢
  filter_upwards [sq_open.mem_nhds ha,ht] with b hb hnb
  have hg := chartS_spec hb i
  by_contra hno
  exact hnb ⟨_,⟨Ico_subset_Icc_self hg.1,fun hm => hno (interior_subset (s := S) hm)⟩,hg.2⟩

theorem chartS_smooth (ha : a ∈ square) (i : Idx) : ContDiffAt ℝ ∞ (chartS i) a := by
  let t := chartS i a
  let p := innerSL ℝ (deriv γ t)
  have hf : ContDiffAt ℝ ∞ (p ∘ γ) t := p.contDiff.contDiffAt.comp t γ_smooth.contDiffAt
  have hd := p.hasFDerivAt.comp_hasDerivAt t (γ_smooth.differentiable (by simp) t).hasDerivAt
  have hn : p (deriv γ t) ≠ 0 := by
    rw [show p = innerSL ℝ (deriv γ t) by rfl,innerSL_apply_apply,
      real_inner_self_eq_norm_sq,γ_unit,one_pow]
    exact one_ne_zero
  have de := hd.hasFDerivAt_equiv hn
  have inv := hf.to_localInverse de (by simp)
  have hl := (hf.hasStrictFDerivAt' de (by simp)).eventually_left_inverse
  have he : (p ∘ pos i) a = (p ∘ γ) t := congrArg p (chartS_spec ha i).2.symm
  rw [← he] at inv
  apply (inv.comp a (p.contDiff.contDiffAt.comp _ (pos_smooth ha i))).congr_of_eventuallyEq
  filter_upwards [sq_open.mem_nhds ha,(chartS_cont ha i).eventually hl] with b hb h
  rw [comp_apply,comp_apply,← (chartS_spec hb i).2]
  exact h.symm

theorem tangent_smooth : ContDiff ℝ ∞ (deriv γ) :=
  (contDiff_infty_iff_deriv.mp γ_smooth).2

theorem mom_smooth (i : Idx) : ContDiff ℝ ∞ (mom i) := by
  rw [mom_slot]
  exact (arc_smooth i).comp (slot i).contDiff

theorem pair_smooth (ha : a ∈ square) (i j : Idx) : ContDiffAt ℝ ∞ (chartPair i j) a :=
  (chartS_smooth ha i).prodMk ((mom_smooth j).contDiffAt.clm_apply
    (tangent_smooth.contDiffAt.comp _ (chartS_smooth ha i)))

theorem dpos_chart (ha : a ∈ square) (i : Idx) (u : Param) :
    fderiv ℝ (pos i) a u = fderiv ℝ (chartS i) a u • deriv γ (chartS i a) := by
  have he : pos i =ᶠ[𝓝 a] γ ∘ chartS i :=
    (sq_open.eventually_mem ha).mono fun _ h => (chartS_spec h i).2.symm
  have hd := (γ_smooth.differentiable (by simp) (chartS i a)).hasDerivAt.hasFDerivAt.comp a
    ((chartS_smooth ha i).differentiableAt (by simp)).hasFDerivAt
  rw [he.fderiv_eq,hd.fderiv]
  rfl

end MinkowskiBilliard.Nine.Wide
