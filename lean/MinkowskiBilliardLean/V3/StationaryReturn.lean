module

public import MinkowskiBilliardLean.V3.ReflectionInverse

/-! A stationary perimeter graph through order r gives agreement of the third
billiard iterate with the identity through the same order. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff
namespace MinkowskiBilliard.V3.Triangle

variable {d r : ℕ} {Ω : Set (V d)} {F : Gauge d} {a b c : State d} {i j k : V d}

def rotate (d : ℕ) : Three d →L[ℝ] Three d :=
  LinearMap.toContinuousLinearMap
    { toFun := fun p => (p.2.1,p.2.2,p.1)
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }

def launch (F : Gauge d) (A : Wall Ω i) (B : Wall Ω j) (p : Three d) :=
  shot F A B (p.1,p.2.1)

theorem launch_near (hF : SmoothNorm F) (hΩ : Domain Ω)
    (ha : Step F Ω a b) (A : Wall Ω a.1) (B : Wall Ω b.1) :
    ContDiffAt ℝ ∞ (launch F A B) 0 ∧ launch F A B 0 = a ∧
      ∀ᶠ p in 𝓝 0, launch F A B p ∈ outgoing F Ω := by
  obtain ⟨hs,he⟩ := shot_near hF hΩ ha A B
  have hp : ContDiffAt ℝ ∞ (fun p : Three d => (p.1,p.2.1)) 0 :=
    contDiffAt_fst.prodMk contDiffAt_snd.fst
  exact ⟨hs.comp (f := fun p : Three d => (p.1,p.2.1)) 0 hp,shot_at ha A B,hp.continuousAt.eventually (he.mono fun _ h => h.1)⟩

theorem rotate_gradient (hF : SmoothNorm F)
    (ha : Step F Ω a b) (hb : Step F Ω b c) (hc : Step F Ω c a)
    (A : Wall Ω a.1) (B : Wall Ω b.1) (C : Wall Ω c.1) :
    ∀ᶠ p in 𝓝 (0 : Three d),
      fderiv ℝ (length F B C A) (rotate d p) =
        (fderiv ℝ (length F A B C) p).comp ((rotate d).comp (rotate d)) := by
  let T := (rotate d).comp (rotate d)
  have he : length F B C A = length F A B C ∘ T := by
    funext p
    change length F B C A p = length F A B C (p.2.2,p.1,p.2.1)
    simp only [length]
    ring
  have hd := ((length_smooth hF ha hb hc A B C).of_le
    (by simp : (1:ℕ∞ω) ≤ ∞)).eventually (by simp)
  filter_upwards [hd] with p hp
  have ht : T (rotate d p) = p := rfl
  have hh : DifferentiableAt ℝ (length F A B C) (T (rotate d p)) :=
    hp.differentiableAt (by simp)
  rw [he,fderiv_comp _ hh T.differentiableAt,T.hasFDerivAt.fderiv,ht]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {p : E → Three d} {x : E}

structure Stationary (F : Gauge d) (A : Wall Ω i) (B : Wall Ω j) (C : Wall Ω k)
    (p : E → Three d) (x : E) (r : ℕ) : Prop where
  base : p x = 0
  smooth : ContDiffAt ℝ ∞ p x
  grad : VanishThrough (fderiv ℝ (length F A B C) ∘ p) x r

namespace Stationary

variable {A : Wall Ω a.1} {B : Wall Ω b.1} {C : Wall Ω c.1}
    (h : Stationary F A B C p x r) (hF : SmoothNorm F)
    (ha : Step F Ω a b) (hb : Step F Ω b c) (hc : Step F Ω c a)
include h hF ha hb hc

theorem cycle : Stationary F B C A (rotate d ∘ p) x r := by
  have hs : ContDiffAt ℝ ∞ (fderiv ℝ (length F A B C)) (p x) := by
    rw [h.base]; exact (length_smooth hF ha hb hc A B C).fderiv_right (by simp)
  have ht : Tendsto p (𝓝 x) (𝓝 0) := h.smooth.continuousAt.tendsto.mono_right (by rw [h.base])
  refine ⟨by rw [comp_apply,h.base,map_zero],(rotate d).contDiff.contDiffAt.comp _ h.smooth,?_⟩
  apply (h.grad.clm_comp (((rotate d).comp (rotate d)).precomp ℝ) (hs.comp x h.smooth)).congr
  exact (ht.eventually (rotate_gradient hF ha hb hc A B C)).mono fun _ he => he.symm

theorem step (hd : 2 ≤ d) (hΩ : Domain Ω) :
    VanishThrough (fun y => launch F B C (rotate d (p y)) -
      billiard F Ω (launch F A B (p y))) x r := by
  obtain ⟨K,hk,he⟩ := reflection_solver hd hF hΩ ha hb hc A B C
  have hs : ContDiffAt ℝ ∞ (fderiv ℝ (length F A B C)) (p x) := by
    rw [h.base]; exact (length_smooth hF ha hb hc A B C).fderiv_right (by simp)
  have ht : Tendsto p (𝓝 x) (𝓝 0) := h.smooth.continuousAt.tendsto.mono_right (by rw [h.base])
  let g := fun y => ((p y).1,(p y).2.1,(0 : U d))
  have hg : ContDiffAt ℝ ∞ g x := h.smooth.fst.prodMk (h.smooth.snd.fst.prodMk contDiffAt_const)
  have hf : ContDiffAt ℝ ∞ (record F A B C ∘ p) x := h.smooth.fst.prodMk (h.smooth.snd.fst.prodMk
    ((row (middle d)).contDiff.contDiffAt.comp _ (hs.comp x h.smooth)))
  have hv : VanishThrough (fun y => (record F A B C ∘ p) y - g y) x r := by
    apply (h.grad.clm_comp ((last d).comp (row (middle d))) (hs.comp x h.smooth)).congr
    exact Eventually.of_forall fun _ => Prod.ext (sub_self _).symm
      (Prod.ext (sub_self _).symm (sub_zero _).symm)
  apply (VanishThrough.postcomp hf hg (T := K) (by simp [g,h.base]; exact hk) hv).congr
  filter_upwards [ht.eventually he] with y hy
  rw [comp_apply,hy.1,show K (g y) = _ from hy.2]
  rfl

theorem propagate (hd : 2 ≤ d) (hΩ : Domain Ω)
    {w : E → State d} (hw : ContDiffAt ℝ ∞ w x)
    (ho : ∀ᶠ y in 𝓝 x, w y ∈ outgoing F Ω)
    (hv : VanishThrough (fun y => launch F A B (p y) - w y) x r) :
    ContDiffAt ℝ ∞ (billiard F Ω ∘ w) x ∧
    (∀ᶠ y in 𝓝 x, billiard F Ω (w y) ∈ outgoing F Ω) ∧
    VanishThrough (fun y => launch F B C (rotate d (p y)) - billiard F Ω (w y)) x r := by
  obtain ⟨G,hs,-,he⟩ := step_smooth_near hF hΩ ha
  obtain ⟨hl,hl0,hlo⟩ := launch_near hF hΩ ha A B
  let f := launch F A B ∘ p
  let g := launch F B C ∘ (rotate d ∘ p)
  have hf : ContDiffAt ℝ ∞ f x := (show ContDiffAt ℝ ∞ (launch F A B) (p x) by
    rwa [h.base]).comp x h.smooth
  have hg : ContDiffAt ℝ ∞ g x := (show ContDiffAt ℝ ∞ (launch F B C) (rotate d (p x)) by
    rw [h.base,map_zero]; exact (launch_near hF hΩ hb B C).1).comp x (h.cycle hF ha hb hc).smooth
  have hf0 : f x = a := by simp only [f,comp_apply,h.base,hl0]
  have hw0 : w x = a := (sub_eq_zero.mp hv.zero_apply).symm.trans hf0
  have tf : Tendsto f (𝓝 x) (𝓝 a) := hf.continuousAt.tendsto.mono_right (by rw [hf0])
  have tw : Tendsto w (𝓝 x) (𝓝 a) := hw.continuousAt.tendsto.mono_right (by rw [hw0])
  have tp : Tendsto p (𝓝 x) (𝓝 0) := h.smooth.continuousAt.tendsto.mono_right (by rw [h.base])
  have ew : billiard F Ω ∘ w =ᶠ[𝓝 x] G ∘ w := (ho.and (tw.eventually he)).mono
    fun _ hy => (hy.2 hy.1).2
  have ef : billiard F Ω ∘ f =ᶠ[𝓝 x] G ∘ f :=
    ((tp.eventually hlo).and (tf.eventually he)).mono fun _ hy => (hy.2 hy.1).2
  have hs₁ : ContDiffAt ℝ ∞ G (f x) := by rw [hf0]; exact hs.self_of_nhds
  have hs₂ : ContDiffAt ℝ ∞ G (w x) := by rw [hw0]; exact hs.self_of_nhds
  refine ⟨(hs₂.comp x hw).congr_of_eventuallyEq ew,?_,?_⟩
  · filter_upwards [ho,tw.eventually he] with y hy hh
    rw [(hh hy).2]; exact (hh hy).1.out
  have hv₁ : VanishThrough (fun y => g y - G (f y)) x r := by
    apply (h.step hF ha hb hc hd hΩ).congr
    exact ef.mono fun _ eq => congrArg (_ - ·) eq
  have hv₂ := VanishThrough.postcomp hf hw hs₂ hv
  apply (hv₁.add (hg.sub (hs₁.comp x hf)) ((hs₁.comp x hf).sub (hs₂.comp x hw)) hv₂).congr
  filter_upwards [ew] with y hy
  rw [sub_add_sub_cancel,← hy]
  rfl

theorem returns (hd : 2 ≤ d) (hΩ : Domain Ω) :
    VanishThrough (fun y => (billiard F Ω)^[3] (launch F A B (p y)) - launch F A B (p y)) x r := by
  obtain ⟨hl,_,ho⟩ := launch_near hF hΩ ha A B
  have tp : Tendsto p (𝓝 x) (𝓝 0) := h.smooth.continuousAt.tendsto.mono_right (by rw [h.base])
  have hf : ContDiffAt ℝ ∞ (launch F A B ∘ p) x := (show ContDiffAt ℝ ∞ (launch F A B) (p x) by
    rwa [h.base]).comp x h.smooth
  obtain ⟨h₁,o₁,v₁⟩ := h.propagate hF ha hb hc hd hΩ hf (tp.eventually ho)
    (by intro j _; simp)
  have h' := h.cycle hF ha hb hc
  obtain ⟨h₂,o₂,v₂⟩ := h'.propagate hF hb hc ha hd hΩ h₁ o₁ v₁
  have h'' := h'.cycle hF hb hc ha
  obtain ⟨_,_,v₃⟩ := h''.propagate hF hc ha hb hd hΩ h₂ o₂ v₂
  apply v₃.neg.congr
  exact Eventually.of_forall fun _ => neg_sub _ _

end Stationary
end MinkowskiBilliard.V3.Triangle
