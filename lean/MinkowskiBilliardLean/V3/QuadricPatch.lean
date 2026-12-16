module

public import MinkowskiBilliardLean.V3.QuadricReturn
public import MinkowskiBilliardLean.V3.MixedBlock

/-! Recover the normal, its orientation and the curvature of a regular
quadric from agreement with patches of a positively curved table. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff
namespace MinkowskiBilliard.V3.Quadric

variable {d : ℕ} {Ω S : Set (V d)} {x y v : V d} {Q : Quadric d} {g : V d → ℝ}

theorem strict_normal (hΩ : Domain Ω) (hp : Positive Ω)
    (hx : x ∈ frontier Ω) (hy : y ∈ frontier Ω) (hne : y ≠ x) (hg : Defining Ω x g) :
    fderiv ℝ g x (y-x) < 0 := by
  have hm := Polar.normal_max hΩ hx hg one_pos (one_smul ℝ (fderiv ℝ g x)).symm
  have hn := hm y hy.1
  rw [map_sub]
  refine sub_neg.mpr (lt_of_le_of_ne hn ?_)
  intro he
  let v := y-x
  have hl (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) : x + t • v ∈ frontier Ω := by
    have hz : x + t • v ∈ closure Ω := by
      apply hΩ.2.closure.segment_subset hx.1 hy.1
      rw [segment_eq_image']
      exact ⟨t,⟨ht.1.le,ht.2.le⟩,rfl⟩
    apply Polar.max_frontier hg.2.1 hz
    intro z h
    rw [map_add,map_smul,show fderiv ℝ g x v = 0 by simp [v,he],smul_zero,add_zero]
    exact hm z h
  have ht : (1/2:ℝ) ∈ Ioo (0:ℝ) 1 := by constructor <;> norm_num
  obtain ⟨f,hf,hc⟩ := hp _ (hl _ ht)
  have hz : ∀ᶠ r in 𝓝 (1/2:ℝ), f (x+r • v) = 0 ∧ ContDiffAt ℝ ∞ f (x+r • v) := by
    have h := (line_hasDerivAt x v (1/2)).continuousAt
    filter_upwards [isOpen_Ioo.mem_nhds ht,h.eventually (hf.frontier_zero hΩ.1.2.2.1),
      h.eventually hf.2.2] with r hr h1 h2
    exact ⟨h1 (hl _ hr),h2.1⟩
  have ht' : fderiv ℝ f (x+(1/2:ℝ) • v) v = 0 :=
    (((hz.self_of_nhds.2.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt _
      (line_hasDerivAt x v (1/2))).unique
        ((hasDerivAt_const _ _).congr_of_eventuallyEq (hz.mono fun _ h => h.1)))
  exact (hc v (sub_ne_zero.mpr hne) ht').ne' (hessian_line_const hz)

theorem value_deriv (Q : Quadric d) (x : V d) :
    HasFDerivAt Q.value ((2:ℝ) • innerSL ℝ (Q.normal x)) x := by
  have h := (Q.A.hasFDerivAt.inner ℝ (hasFDerivAt_id x)).add
    (((innerSL ℝ Q.w).hasFDerivAt).const_mul 2)
  convert h using 1
  · rfl
  apply ContinuousLinearMap.ext
  intro v
  simp only [normal,id_eq,smul_apply,smul_eq_mul,add_apply,ContinuousLinearMap.comp_apply,
    fderivInnerCLM_apply,ContinuousLinearMap.prod_apply,ContinuousLinearMap.id_apply,
    innerSL_apply_apply,inner_add_left,Q.symm v x]
  ring

def Patch (Q : Quadric d) (Ω : Set (V d)) (x : V d) : Prop :=
  x ∈ frontier Ω ∧ Q.normal x ≠ 0 ∧
    ∀ᶠ y in 𝓝 x, y ∈ frontier Ω → Q.value y = Q.level

theorem Patch.eq (h : Q.Patch Ω x) : Q.value x = Q.level := h.2.2.self_of_nhds h.1

theorem Patch.conormal (h : Q.Patch Ω x) (hd : 2 ≤ d) (hΩ : Domain Ω)
    (hg : Defining Ω x g) :
    ∃ t : ℝ, t ≠ 0 ∧ innerSL ℝ (Q.normal x) = t • fderiv ℝ g x := by
  obtain ⟨A⟩ := Triangle.wall_exists hd hΩ h.1
  have hzero : Q.value ∘ A.pt =ᶠ[𝓝 0] fun _ => Q.level := by
    have ht : Tendsto A.pt (𝓝 0) (𝓝 x) :=
      A.smooth.self_of_nhds.1.continuousAt.tendsto.mono_right (by rw [A.base])
    filter_upwards [ht.eventually h.2.2,A.smooth] with z hz hs
    exact hz hs.2
  have he := ((Q.value_deriv _).comp 0
    (A.smooth.self_of_nhds.1.differentiableAt (by simp)).hasFDerivAt).unique
      ((hasFDerivAt_const _ _).congr_of_eventuallyEq hzero)
  have hz (u : Triangle.U d) : inner ℝ (Q.normal x) (fderiv ℝ A.pt 0 u) = 0 := by
    have hh := DFunLike.congr_fun he u
    rw [ContinuousLinearMap.comp_apply,smul_apply,smul_eq_mul,innerSL_apply_apply,A.base,
      zero_apply] at hh
    linarith
  obtain ⟨v,hv⟩ : ∃ v, fderiv ℝ g x v ≠ 0 := by
    by_contra! hn
    exact hg.2.1 (ContinuousLinearMap.ext hn)
  let t := inner ℝ (Q.normal x) v / fderiv ℝ g x v
  have eq : innerSL ℝ (Q.normal x) = t • fderiv ℝ g x := by
    apply ContinuousLinearMap.ext
    intro w
    obtain ⟨u,s,hu⟩ := A.span hd hΩ hg hv w
    have ht := A.tangent hΩ A.smooth (show Defining Ω (A.pt 0) g by rwa [A.base]) u
    rw [A.base] at ht
    rw [hu,innerSL_apply_apply,inner_add_right,hz,real_inner_smul_right,smul_apply,map_add,
      ht,map_smul,smul_eq_mul,smul_eq_mul,zero_add,zero_add]
    dsimp only [t]
    field_simp
  refine ⟨t,?_,eq⟩
  intro ht
  have hh := DFunLike.congr_fun eq (Q.normal x)
  rw [ht,zero_smul,zero_apply,innerSL_apply_apply] at hh
  exact (inner_self_ne_zero.mpr h.2.1) hh


theorem Patch.curvature (h : Q.Patch Ω x) (hd : 2 ≤ d) (hΩ : Domain Ω)
    (hg : Defining Ω x g) {t : ℝ} (he : innerSL ℝ (Q.normal x) = t • fderiv ℝ g x)
    (hv : fderiv ℝ g x v = 0) :
    inner ℝ (Q.A v) v = t * hessianDiag g x v := by
  obtain ⟨A⟩ := Triangle.wall_exists hd hΩ h.1
  obtain ⟨w,hw⟩ : ∃ w, fderiv ℝ g x w ≠ 0 := by
    by_contra! hn
    exact hg.2.1 (ContinuousLinearMap.ext hn)
  obtain ⟨u,hu⟩ : ∃ u, fderiv ℝ A.pt 0 u = v := by
    obtain ⟨u,s,hs⟩ := A.span hd hΩ hg hw v
    have ht := A.tangent hΩ A.smooth (show Defining Ω (A.pt 0) g by rwa [A.base]) u
    rw [A.base] at ht
    rw [hs,map_add,ht,zero_add,map_smul,smul_eq_mul] at hv
    rw [(mul_eq_zero.mp hv).resolve_right hw,zero_smul,add_zero] at hs
    exact ⟨u,hs.symm⟩
  let D := fun z => innerSL ℝ (Q.normal z) - t • fderiv ℝ g z
  have hd0 : D (A.pt 0) = 0 := by simp only [D,A.base,he,sub_self]
  have hs := A.smooth.self_of_nhds.1
  have ht : Tendsto A.pt (𝓝 0) (𝓝 x) := hs.continuousAt.tendsto.mono_right (by rw [A.base])
  have hnear : ∀ᶠ y in 𝓝 0, g (A.pt y) = 0 ∧ Q.value (A.pt y) = Q.level ∧
      ContDiffAt ℝ ∞ g (A.pt y) ∧ ContDiffAt ℝ ∞ A.pt y := by
    filter_upwards [ht.eventually (hg.frontier_zero hΩ.1.2.2.1),ht.eventually h.2.2,
      ht.eventually hg.2.2,A.smooth] with y h1 h2 h3 h4
    exact ⟨h1 h4.2,h2 h4.2,h3.1,h4.1⟩
  have hzero : ∀ᶠ y in 𝓝 0, D (A.pt y) (fderiv ℝ A.pt y u) = 0 := by
    filter_upwards [eventually_eventually_nhds.mpr hnear] with y hy
    obtain ⟨-, -,hg',ha⟩ := hy.self_of_nhds
    have da := (ha.differentiableAt (by simp)).hasFDerivAt
    have h1 := DFunLike.congr_fun (((hg'.differentiableAt (by simp)).hasFDerivAt.comp y da).unique
      ((hasFDerivAt_const (0:ℝ) y).congr_of_eventuallyEq (hy.mono fun _ h => h.1))) u
    have h2 := DFunLike.congr_fun (((Q.value_deriv _).comp y da).unique
      ((hasFDerivAt_const Q.level y).congr_of_eventuallyEq (hy.mono fun _ h => h.2.1))) u
    rw [ContinuousLinearMap.comp_apply,smul_apply,smul_eq_mul,zero_apply] at h2
    rw [ContinuousLinearMap.comp_apply,zero_apply] at h1
    simp only [D,sub_apply,smul_apply,h1,smul_zero,sub_zero]
    linarith
  have hg' : ContDiffAt ℝ ∞ (fderiv ℝ g) (A.pt 0) :=
    hnear.self_of_nhds.2.2.1.fderiv_right (by simp)
  have dD := ((innerSL ℝ (E := V d)).hasFDerivAt.comp (f := Q.normal) (A.pt 0)
    (Q.A.hasFDerivAt.add_const Q.w)).sub
    ((hg'.differentiableAt (by simp)).hasFDerivAt.const_smul t)
  have dA : ContDiffAt ℝ ∞ (fderiv ℝ A.pt) 0 := hs.fderiv_right (by simp)
  have dh := (dD.comp 0 (hs.differentiableAt (by simp)).hasFDerivAt).clm_apply
    ((dA.differentiableAt (by simp)).hasFDerivAt.clm_apply (hasFDerivAt_const u 0))
  have hh := DFunLike.congr_fun (dh.unique ((hasFDerivAt_const (0:ℝ) 0).congr_of_eventuallyEq hzero)) u
  change D (A.pt 0) _ + _ = (0:ℝ) at hh
  rw [hd0,zero_apply,zero_add] at hh
  change inner ℝ (Q.A (fderiv ℝ A.pt 0 u)) (fderiv ℝ A.pt 0 u) -
    t * hessianDiag g (A.pt 0) (fderiv ℝ A.pt 0 u) = 0 at hh
  rw [hu,A.base] at hh
  exact sub_eq_zero.mp hh


def rescale (Q : Quadric d) (r : ℝ) : Quadric d where
  A := r • Q.A
  w := r • Q.w
  level := r * Q.level
  symm := by intro u v; rw [smul_apply,smul_apply,real_inner_smul_left,real_inner_smul_left,Q.symm]

theorem rescale_normal (Q : Quadric d) (r : ℝ) :
    (Q.rescale r).normal x = r • Q.normal x := (smul_add r (Q.A x) Q.w).symm

theorem Patch.rescale (h : Q.Patch Ω x) {r : ℝ} (hr : r ≠ 0) :
    (Q.rescale r).Patch Ω x := by
  refine ⟨h.1,by rw [rescale_normal]; exact smul_ne_zero hr h.2.1,?_⟩
  filter_upwards [h.2.2] with y hy hf
  have he := hy hf
  simp only [value,Quadric.rescale,smul_apply,real_inner_smul_left,← he]
  ring

def Outward (Q : Quadric d) (Ω : Set (V d)) (x : V d) : Prop :=
  Q.Patch Ω x ∧ ∀ g, Defining Ω x g → ∃ t : ℝ, 0 < t ∧ innerSL ℝ (Q.normal x) = t • fderiv ℝ g x

theorem orient (hd : 2 ≤ d) (hΩ : Domain Ω) (hp : Positive Ω)
    (h : ∀ x ∈ S, Q.Patch Ω x) (hs : S.Nonempty) :
    ∃ Q' : Quadric d, ∀ x ∈ S, Q'.Outward Ω x := by
  obtain ⟨x,hx⟩ := hs
  obtain ⟨g,hg⟩ := hΩ.1.2.2.2 x (h x hx).1
  obtain ⟨t,ht,he⟩ := (h x hx).conormal hd hΩ hg
  let R := Q.rescale t⁻¹
  have hh (y : V d) (hy : y ∈ S) : R.Patch Ω y := (h y hy).rescale (inv_ne_zero ht)
  have hx' : innerSL ℝ (R.normal x) = fderiv ℝ g x := by
    rw [show R.normal x = _ from Q.rescale_normal t⁻¹,map_smul,he,inv_smul_smul₀ ht]
  refine ⟨R,fun y hy => ⟨hh y hy,fun f hf => ?_⟩⟩
  by_cases eq : y = x
  · subst y
    rw [hx']
    exact Polar.max_normal hf hg.2.1
      (Polar.normal_max hΩ (h x hx).1 hg one_pos (one_smul ℝ _).symm)
  obtain ⟨s,-,es⟩ := (hh y hy).conormal hd hΩ hf
  refine ⟨s,?_,es⟩
  have hneg := strict_normal hΩ hp (h x hx).1 (h y hy).1 eq hg
  have hneg' := strict_normal hΩ hp (h y hy).1 (h x hx).1 (Ne.symm eq) hf
  have heq := R.secant ((hh y hy).eq.trans (hh x hx).eq.symm)
  have heq' := R.secant ((hh x hx).eq.trans (hh y hy).eq.symm)
  rw [← innerSL_apply_apply ℝ (R.normal x),hx'] at heq
  rw [← innerSL_apply_apply ℝ (R.normal y),es,smul_apply,smul_eq_mul] at heq'
  conv at heq' =>
    lhs
    rw [← neg_sub y x,map_neg,inner_neg_left,inner_neg_right,neg_neg]
  by_contra! hn
  linarith [mul_nonneg_of_nonpos_of_nonpos hn hneg'.le]

theorem on_of_outward (hd : 2 ≤ d) (hΩ : Domain Ω) (hp : Positive Ω)
    (h : ∀ x ∈ S, Q.Outward Ω x) : Q.On S := by
  refine ⟨fun x hx => (h x hx).1.eq,fun x hx => (h x hx).1.2.1,?_,?_⟩
  · intro x hx y hy
    obtain ⟨g,hg⟩ := hΩ.1.2.2.2 _ (h x hx).1.1
    obtain ⟨t,ht,he⟩ := (h x hx).2 g hg
    have hm := Polar.normal_max hΩ (h x hx).1.1 hg ht he _ (h y hy).1.1.1
    rwa [← innerSL_apply_apply,map_sub,sub_nonpos]
  intro x hx u hu hn
  obtain ⟨g,hg,hc⟩ := hp _ (h x hx).1.1
  obtain ⟨t,ht,he⟩ := (h x hx).2 g hg
  rw [← innerSL_apply_apply,he,smul_apply,smul_eq_mul] at hn
  have hz := (mul_eq_zero.mp hn).resolve_left ht.ne'
  rw [(h x hx).1.curvature hd hΩ hg he hz]
  exact mul_pos ht (hc u hu hz)

end MinkowskiBilliard.V3.Quadric
