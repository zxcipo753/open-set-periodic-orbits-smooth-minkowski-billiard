module

public import MinkowskiBilliardLean.V3.GraphTilt
public import MinkowskiBilliardLean.V3.ProfileObstruction

/-! Reparametrize a stationary graph over the next two vertices, preserving every jet order. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff
namespace MinkowskiBilliard.V3.Triangle


variable {d r : ℕ} {Ω : Set (V d)} {F : Gauge d} {a b c : State d}
  {A : Wall Ω a.1} {B : Wall Ω b.1} {C : Wall Ω c.1} {Z : Two d → U d}

theorem incoming_injective (hd : 2 ≤ d) (hΩ : Domain Ω) (hF : SmoothNorm F)
    (ha : Step F Ω a b) (A : Wall Ω a.1) (B : Wall Ω b.1)
    {u : U d} (hu : incomingBlock F A B u 0 = 0) : u = 0 := by
  obtain ⟨g,hg,ho⟩ := ha.1.2.2
  obtain ⟨f,hf,hi,-,-⟩ := ha.2.2.2
  obtain ⟨t,ht,he,-⟩ := ha.2.1.2
  have hc : b.1 - a.1 = t • a.2 := by rw [he,add_sub_cancel_left]
  have hin : fderiv ℝ f b.1 (b.1-a.1) ≠ 0 := by
    rw [hc,map_smul,smul_eq_mul]; exact mul_ne_zero ht.ne' hi.ne'
  have hout : fderiv ℝ g a.1 (b.1-a.1) ≠ 0 := by
    rw [hc,map_smul,smul_eq_mul]; exact mul_ne_zero ht.ne' ho.ne
  have hh : H F (b.1-a.1) (tangentField A u 0) = 0 := by
    apply ContinuousLinearMap.ext
    intro w
    obtain ⟨y,s,rfl⟩ := B.span hd hΩ hf hin w
    unfold incomingBlock at hu
    rw [B.base] at hu
    rw [map_add,map_smul,show H F (b.1-a.1) (tangentField A u 0) (b.1-a.1) = 0 from
      Assembly.momentum_radial hF (chord_ne ha) _,smul_zero,add_zero]
    exact DFunLike.congr_fun hu y
  obtain ⟨s,hs⟩ := radial_kernel hF (chord_ne ha) hh
  exact (A.transverse hΩ hg hout hs).1

theorem Stationary.relabel (h : Stationary F A B C (graph Z) 0 (r+1))
    (hd : 2 ≤ d) (hΩ : Domain Ω) (hF : SmoothNorm F)
    (ha : Step F Ω a b) (hb : Step F Ω b c) (hc : Step F Ω c a) :
    ∃ W, Stationary F B C A (graph W) 0 (r+1) := by
  let T := fun q : Two d => (q.2,Z q)
  have hz : Z (0,0) = 0 := congrArg (fun q : Three d => q.2.2) h.base
  have h0 : T 0 = 0 := Prod.ext rfl hz
  have hs : ContDiffAt ℝ ∞ Z 0 := h.smooth.snd.snd
  have ht : ContDiffAt ℝ ∞ T 0 := contDiffAt_snd.prodMk hs
  have hi : (fderiv ℝ T 0).IsInvertible := by
    apply Caps.invertible _ rfl
    rintro ⟨u,w⟩ hu
    have he := (hasFDerivAt_snd (𝕜 := ℝ) (p := (0 : Two d))).prodMk
      (hs.differentiableAt (by simp)).hasFDerivAt
    rw [show fderiv ℝ T 0 = _ from he.fderiv] at hu
    have hw : w = 0 := congrArg Prod.fst hu
    subst w
    have hv : velocity Z u 0 = 0 := congrArg Prod.snd hu
    have ht' : velocity Z u 0 + transfer F A B C Z u 0 = 0 :=
      (velocity_jet hd hΩ hF ha hb hc h u).2.zero_apply
    unfold transfer at ht'
    rw [hv,zero_add,hz] at ht'
    have he' := (transverse_inverse hd hΩ hF hb B C).inverse_apply_eq.mp ht'
    rw [map_zero] at he'
    exact Prod.ext (incoming_injective hd hΩ hF ha A B he') rfl
  obtain ⟨e,he⟩ := hi
  have hh : HasFDerivAt T e.toContinuousLinearMap 0 := by
    rw [he]; exact (ht.differentiableAt (by simp)).hasFDerivAt
  have hT := ht.hasStrictFDerivAt' hh (by simp)
  let P := hT.localInverse T e 0
  have hP : ContDiffAt ℝ ∞ P 0 := by rw [← h0]; exact ht.to_localInverse hh (by simp)
  have hp : P 0 = 0 := (congrArg P h0.symm).trans hT.eventually_left_inverse.self_of_nhds
  have heq : ∀ᶠ q in 𝓝 0, T (P q) = q := by rw [← h0]; exact hT.eventually_right_inverse
  let W := fun q => (P q).1
  refine ⟨W,graph_base (congrArg Prod.fst hp),graph_smooth hP.fst,?_⟩
  have h' := h.cycle hF ha hb hc
  have hg : ContDiffAt ℝ ∞ (fderiv ℝ (length F B C A) ∘ (rotate d ∘ graph Z)) 0 := by
    have hf : ContDiffAt ℝ ∞ (fderiv ℝ (length F B C A)) ((rotate d ∘ graph Z) 0) := by
      rw [h'.base]; exact (length_smooth hF hb hc ha B C A).fderiv_right (by simp)
    exact hf.comp 0 h'.smooth
  have hv := h'.grad
  rw [← hp] at hg hv
  apply (hv.comp hg hP).congr
  filter_upwards [heq] with q hq
  have h1 : (P q).2 = q.1 := congrArg Prod.fst hq
  have h2 : Z (P q) = q.2 := congrArg Prod.snd hq
  exact congrArg (fderiv ℝ (length F B C A))
    (show rotate d (graph Z (P q)) = graph W q from
      Prod.ext h1 (Prod.ext h2 rfl))

end MinkowskiBilliard.V3.Triangle
