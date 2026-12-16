module

public import MinkowskiBilliardLean.V3.RealContact

/-! Near a transverse arc through a tangent hit, a meromorphic candidate cannot give any nearby hit on the punctured arc. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff
namespace MinkowskiBilliard.V3.Chord
open MvPolynomial

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {X : ℂ → E} {g : E → ℂ} {v : E} {a : ℂ} {b : ℂ → ℂ}

theorem avoid_branch (hx : AnalyticAt ℂ X 0)
    (hg : AnalyticAt ℂ g (X 0 + a • v))
    (hc : CurvedContact g (X 0 + a • v) v)
    (ht : fderiv ℂ g (X 0 + a • v) (deriv X 0) ≠ 0)
    (hb : MeromorphicAt b 0) :
    ∀ᶠ u in 𝓝[≠] (0:ℂ) ×ˢ 𝓝 a, u.2 = b u.1 → g (X u.1 + u.2 • v) ≠ 0 := by
  have h₁ : Tendsto Prod.fst (𝓝[≠] (0:ℂ) ×ˢ 𝓝 a) (𝓝[≠] 0) := tendsto_fst
  have h₂ : Tendsto Prod.snd (𝓝[≠] (0:ℂ) ×ˢ 𝓝 a) (𝓝 a) := tendsto_snd
  by_cases hn : meromorphicOrderAt b 0 < 0
  · have hl := (tendsto_norm_atTop_iff_cobounded.mpr
      (tendsto_cobounded_of_meromorphicOrderAt_neg hn)).comp h₁
    filter_upwards [hl.eventually (eventually_gt_atTop (‖a‖+1)),
      h₂.norm.eventually (gt_mem_nhds (show ‖a‖ < ‖a‖+1 by linarith))] with u h k e
    change ‖a‖+1 < ‖b u.1‖ at h
    exact ((ne_of_lt ((show ‖u.2‖ < ‖a‖+1 from k).trans h)) (congrArg norm e)).elim
  obtain ⟨B,hB,he⟩ := hb.meromorphicOrderAt_nonneg_iff.mp (le_of_not_gt hn)
  by_cases ha : B 0 = a
  · subst a
    have hh := hg.comp (f := fun z => X z + B z • v)
      (hx.fun_add (hB.fun_smul analyticAt_const))
    have hne := hh.eventually_eq_zero_or_eventually_ne_zero.resolve_left (fun h =>
      tangent_root_impossible hg.differentiableAt.hasFDerivAt hx.differentiableAt.hasDerivAt
        hB.differentiableAt.hasDerivAt hc.tangent ht h)
    filter_upwards [h₁.eventually he,h₁.eventually hne] with u hu hu' e
    rw [e,show b u.1 = B u.1 from hu]
    exact hu'
  have hl := (hB.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).comp h₁
  obtain ⟨s,t,hs,ht',hm,hk,hd⟩ := t2_separation ha
  filter_upwards [hl.eventually (hs.eventually_mem hm),h₂.eventually (ht'.eventually_mem hk),
    h₁.eventually he] with u hu hu' he' e
  exact (Set.disjoint_left.mp hd hu (show B u.1 ∈ t by rw [← show b u.1 = B u.1 from he',← e]; exact hu')).elim

end MinkowskiBilliard.V3.Chord
