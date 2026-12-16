module

public import MinkowskiBilliardLean.V3.RotateGraph

/-! Time reversal at a finite stationary jet, with reflected states and the original first-hit condition. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff
namespace MinkowskiBilliard.V3.Triangle


variable {d r : ℕ} {Ω : Set (V d)} {F : Gauge d} {a b c : State d}
  {A : Wall Ω a.1} {B : Wall Ω b.1} {C : Wall Ω c.1} {Z : Two d → U d}

theorem momentum_odd (hF : SmoothNorm F) {x : V d} (hx : x ≠ 0) :
    momentum F (-x) = -momentum F x := by
  have hd := (hF.diff (neg_ne_zero.mpr hx)).hasFDerivAt.comp x (hasFDerivAt_id (𝕜 := ℝ) x).neg
  have he : (F : V d → ℝ) = (F : V d → ℝ) ∘ (-id) := by ext y; simp
  have hh := (hd.congr_of_eventuallyEq (EventuallyEq.of_eq he)).unique (hF.diff hx).hasFDerivAt
  apply ContinuousLinearMap.ext
  intro w
  have hw := DFunLike.congr_fun hh w
  simp only [ContinuousLinearMap.comp_apply,neg_apply,ContinuousLinearMap.id_apply,map_neg] at hw
  exact neg_eq_iff_eq_neg.mp hw

def backwardState (a b : State d) : State d := (b.1,-a.2)

theorem backward_step (hF : SmoothNorm F) (ha : Step F Ω a b) (hc : Step F Ω c a) :
    Step F Ω (backwardState a b) (backwardState c a) := by
  obtain ⟨g,hg,hin,-,-⟩ := ha.2.2.2
  obtain ⟨f,hf,hi,ho,ht⟩ := hc.2.2.2
  refine ⟨⟨ha.2.1.1,?_,g,hg,?_⟩,⟨ha.1.1,?_⟩,?_,f,hf,?_,?_,?_⟩
  · change F (-a.2) = 1
    rw [hF.2.1,ha.1.2.1]
  · change fderiv ℝ g b.1 (-a.2) < 0
    rw [map_neg]; exact neg_neg_of_pos hin
  · obtain ⟨t,hp,he,hseg⟩ := ha.2.1.2
    change ∃ s : ℝ, 0 < s ∧ a.1 = b.1 + s • (-a.2) ∧
      ∀ r ∈ Ioo (0:ℝ) s, b.1 + r • (-a.2) ∈ Ω
    refine ⟨t,hp,by rw [he,smul_neg,add_neg_cancel_right],?_⟩
    intro s hs
    rw [he,add_assoc,smul_neg,← sub_eq_add_neg,← sub_smul]
    exact hseg (t-s) ⟨sub_pos.mpr hs.2,sub_lt_self _ hs.1⟩
  · change F (-c.2) = 1
    rw [hF.2.1,hc.1.2.1]
  · change 0 < fderiv ℝ f a.1 (-a.2)
    rw [map_neg]; exact neg_pos.mpr ho
  · change fderiv ℝ f a.1 (-c.2) < 0
    rw [map_neg]; exact neg_neg_of_pos hi
  intro w hw
  change momentum F (-a.2) w = momentum F (-c.2) w
  rw [momentum_odd hF (unit_ne_zero ha.1.2.1),
    momentum_odd hF (unit_ne_zero hc.1.2.1),neg_apply,neg_apply,ht w hw]

def swapFirst (d : ℕ) : Three d →L[ℝ] Three d :=
  LinearMap.toContinuousLinearMap
    { toFun := fun p => (p.2.1,p.1,p.2.2)
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }

theorem Stationary.backward (h : Stationary F A B C (graph Z) 0 r)
    (hF : SmoothNorm F) (ha : Step F Ω a b) (hb : Step F Ω b c) (hc : Step F Ω c a) :
    Stationary F B A C (graph (Z ∘ Prod.swap)) 0 r := by
  let T := swapFirst d
  let L := length F A B C
  have hs : ContDiffAt ℝ ∞ L 0 := length_smooth hF ha hb hc A B C
  have he : length F B A C = L ∘ T := by
    funext q
    change length F B A C q = length F A B C (q.2.1,q.1,q.2.2)
    simp only [length]
    rw [← hF.2.1 (A.pt q.2.1 - B.pt q.1),← hF.2.1 (C.pt q.2.2 - A.pt q.2.1),
      ← hF.2.1 (B.pt q.1 - C.pt q.2.2),neg_sub,neg_sub,neg_sub]
    ring
  have hτ : ContDiffAt ℝ ∞ (@Prod.swap (U d) (U d)) 0 := contDiffAt_snd.prodMk contDiffAt_fst
  have hz : Z 0 = 0 := congrArg (fun q : Three d => q.2.2) h.base
  have hZ : ContDiffAt ℝ ∞ Z 0 := h.smooth.snd.snd
  refine ⟨graph_base hz,graph_smooth (hZ.comp (f := Prod.swap) 0 hτ),?_⟩
  have hd : ContDiffAt ℝ ∞ (fderiv ℝ L) (graph Z 0) := by
    rw [h.base]; exact hs.fderiv_right (by simp)
  have hv := h.grad.clm_comp (T.precomp ℝ) (hd.comp 0 h.smooth)
  have hw : ContDiffAt ℝ ∞ (fun q => (fderiv ℝ L (graph Z q)).comp T) 0 :=
    (hd.comp 0 h.smooth).clm_comp contDiffAt_const
  apply (VanishThrough.comp (τ := Prod.swap) hw hτ hv).congr
  have hn : Tendsto (graph Z ∘ Prod.swap) (𝓝 0) (𝓝 0) :=
    (h.smooth.comp (f := Prod.swap) 0 hτ).continuousAt.tendsto.mono_right (by
      change 𝓝 (graph Z 0) ≤ 𝓝 0; rw [h.base])
  filter_upwards [hn.eventually ((hs.of_le (by simp : (1:ℕ∞ω) ≤ ∞)).eventually (by simp))] with q hq
  have hh : DifferentiableAt ℝ L (T (graph (Z ∘ Prod.swap) q)) := hq.differentiableAt (by simp)
  rw [he,comp_apply (f := fderiv ℝ (L ∘ T)),fderiv_comp _ hh T.differentiableAt,T.hasFDerivAt.fderiv]
  rfl

end MinkowskiBilliard.V3.Triangle
