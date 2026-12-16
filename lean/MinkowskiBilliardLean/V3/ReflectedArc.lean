module

public import MinkowskiBilliardLean.V3.PlanarExamples

/-! Transfer a stationary graph to any arc satisfying the exact middle reflection law. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff RealInnerProductSpace
namespace MinkowskiBilliard.V3.Triangle.Isosceles



variable {d r : ℕ} {Ω : Set (V d)} {F : Gauge d} {a b c : State d}
  {A : Wall Ω a.1} {B : Wall Ω b.1} {C : Wall Ω c.1} {Z : Two d → U d}

set_option maxHeartbeats 600000 in
theorem reflected_arc (hd : 2 ≤ d) (hF : SmoothNorm F) (hΩ : Domain Ω)
    (ha : Step F Ω a b) (hb : Step F Ω b c) (hc : Step F Ω c a)
    (h : Stationary F A B C (graph Z) 0 r)
    {p : ℝ → Three d} (hp : ContDiffAt ℝ ∞ p 0) (hp0 : p 0 = 0)
    (ht : ∀ᶠ t in 𝓝 0, turn F A B C (p t) = 0) :
    VanishThrough (fun t => length F A B C (p t) - length F A B C (p 0)) 0 (r+1) := by
  let L := length F A B C
  let M := fderiv ℝ L
  let T := record F A B C
  have hl : ContDiffAt ℝ ∞ L 0 := length_smooth hF ha hb hc A B C
  have hm : ContDiffAt ℝ ∞ M 0 := hl.fderiv_right (by simp)
  have hT : ContDiffAt ℝ ∞ T 0 := contDiffAt_fst.prodMk
    (contDiffAt_snd.fst.prodMk ((row (middle d)).contDiff.contDiffAt.comp _ hm))
  let τ := fun t => ((p t).1,(p t).2.1)
  have hτ : ContDiffAt ℝ ∞ τ 0 := hp.fst.prodMk hp.snd.fst
  have h0 : τ 0 = 0 := by simp [τ,hp0]
  let q := graph Z ∘ τ
  have hq : ContDiffAt ℝ ∞ q 0 :=
    (show ContDiffAt ℝ ∞ (graph Z) (τ 0) by rw [h0]; exact h.smooth).comp _ hτ
  have hq0 : q 0 = 0 := by unfold q; rw [comp_apply,h0,h.base]
  have hg : VanishThrough (M ∘ q) 0 r := by
    have hx : ContDiffAt ℝ ∞ (M ∘ graph Z) 0 :=
      (show ContDiffAt ℝ ∞ M (graph Z 0) by rwa [h.base]).comp 0 h.smooth
    have hy := h.grad
    rw [← h0] at hx hy
    have h' := hy.comp hx hτ
    exact h'
  have hmq : ContDiffAt ℝ ∞ M (q 0) := by rwa [hq0]
  have hmp : ContDiffAt ℝ ∞ M (p 0) := by rwa [hp0]
  have hv : VanishThrough (fun t => T (q t) - T (p t)) 0 r := by
    apply (hg.clm_comp ((last d).comp (row (middle d))) (hmq.comp _ hq)).congr
    filter_upwards [ht] with t h'
    change (0,0,turn F A B C (q t)) = ((p t).1,(p t).2.1,turn F A B C (q t)) -
      ((p t).1,(p t).2.1,turn F A B C (p t))
    rw [h']
    exact Prod.ext (sub_self _).symm (Prod.ext (sub_self _).symm (sub_zero _).symm)
  obtain ⟨R,hr,he⟩ := record_inverse hd hF hΩ ha hb hc A B C
  have hu : VanishThrough (fun t => q t - p t) 0 r := by
    have h₁ : ContDiffAt ℝ ∞ T (q 0) := by rwa [hq0]
    have h₂ : ContDiffAt ℝ ∞ T (p 0) := by rwa [hp0]
    have h₃ : ContDiffAt ℝ ∞ R ((T ∘ p) 0) := by rw [comp_apply,hp0];exact hr
    apply (VanishThrough.postcomp (h₁.comp _ hq) (h₂.comp _ hp) h₃ hv).congr
    have tq := hq.continuousAt.tendsto
    have tp := hp.continuousAt.tendsto
    rw [hq0] at tq
    rw [hp0] at tp
    filter_upwards [tq.eventually he,tp.eventually he] with t h₁' h₂'
    exact congrArg₂ (· - ·) h₁' h₂'
  have hw := VanishThrough.postcomp hq hp hmp hu
  have hg' : VanishThrough (M ∘ p) 0 r := by
    apply (hg.sub (hmq.comp _ hq) ((hmq.comp _ hq).sub (hmp.comp _ hp)) hw).congr
    exact Eventually.of_forall fun t => sub_sub_cancel _ _
  have hL : ContDiffAt ℝ ∞ L (p 0) := by rwa [hp0]
  apply VanishThrough.of_fderiv (by rw [sub_self])
  apply (hg'.bilinear_left (ContinuousLinearMap.compL ℝ ℝ (Three d) ℝ)
    (hmp.comp _ hp) (hp.fderiv_right (by simp))).congr
  filter_upwards [(hp.of_le (by simp : (1:ℕ∞ω) ≤ ∞)).eventually (by simp),
    hp.continuousAt.eventually ((hL.of_le (by simp : (1:ℕ∞ω) ≤ ∞)).eventually (by simp))]
    with y hy hy'
  exact (((hy'.differentiableAt one_ne_zero).hasFDerivAt.comp y
    (hy.differentiableAt one_ne_zero).hasFDerivAt).sub_const (L (p 0))).fderiv.symm

end MinkowskiBilliard.V3.Triangle.Isosceles
