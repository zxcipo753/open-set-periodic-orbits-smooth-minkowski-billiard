module

public import MinkowskiBilliardLean.V3.FixedContact

/-! Expand the two differentiated jumps as ambient Hessians of three nonzero chords. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff
namespace MinkowskiBilliard.V3.Triangle


variable {d r : ℕ} {Ω : Set (V d)} {F : Gauge d} {a b c : State d}
  {A : Wall Ω a.1} {B : Wall Ω b.1} {C : Wall Ω c.1} {Z : Two d → U d}

def H (F : Gauge d) (x : V d) := fderiv ℝ (momentum F) x

theorem H_smooth (hF : SmoothNorm F) {x : V d} (hx : x ≠ 0) :
    ContDiffAt ℝ ∞ (H F) x :=
  (show ContDiffAt ℝ ∞ (momentum F) x from
    (hF.2.2 _ hx).1.fderiv_right (by simp)).fderiv_right (by simp)

def thirdMove {i : V d} (C : Wall Ω i) (Z : Two d → U d) (u y : U d) :=
  tangentField C (fderiv ℝ Z (0,y) (u,0)) (Z (0,y))

theorem impulse_variation (hF : SmoothNorm F)
    (ha : Step F Ω a b) (hb : Step F Ω b c) (hc : Step F Ω c a)
    (h : Stationary F A B C (graph Z) 0 r) (u : U d) :
    ∀ᶠ y in 𝓝 (0 : U d),
    let X := H F (B.pt y - a.1)
    let Y := H F (C.pt (Z (0,y)) - B.pt y)
    let W := H F (a.1 - C.pt (Z (0,y)))
    let T := tangentField A u 0
    let D := thirdMove C Z u y
    fderiv ℝ (impulse F A B C (graph Z)) (0,y) (u,0) = W (T-D) + X T ∧
    fderiv ℝ (impulse F B C A (rotate d ∘ graph Z)) (0,y) (u,0) = -(X T + Y D) := by
  have hz : Z 0 = 0 := congrArg (fun q : Three d => q.2.2) h.base
  have hs : ContDiffAt ℝ ∞ Z 0 := h.smooth.snd.snd
  have ht : Tendsto (fun y => Z (0,y)) (𝓝 0) (𝓝 0) :=
    (hs.continuousAt.comp (f := fun y => (0,y)) (x := 0)
      (continuousAt_const.prodMk continuousAt_id)).tendsto.mono_right (by rw [comp_apply,show Z (0,0) = 0 from hz])
  have h₁ := B.smooth.self_of_nhds.1.continuousAt
  have h₂ : ContinuousAt (fun y => C.pt (Z (0,y))) 0 :=
    (C.smooth.self_of_nhds.1.continuousAt.tendsto.comp ht).mono_right (by
      change 𝓝 (C.pt 0) ≤ 𝓝 (C.pt (Z (0,0))); rw [show Z (0,0) = 0 from hz])
  have h12 : B.pt 0 - a.1 ≠ 0 := by rw [B.base]; exact chord_ne ha
  have h23 : C.pt (Z (0,0)) - B.pt 0 ≠ 0 := by rw [show Z (0,0) = 0 from hz,B.base,C.base]; exact chord_ne hb
  have h31 : a.1 - C.pt (Z (0,0)) ≠ 0 := by rw [show Z (0,0) = 0 from hz,C.base]; exact chord_ne hc
  have hτ : ContinuousAt (fun y : U d => ((0 : U d),y)) 0 := continuousAt_const.prodMk continuousAt_id
  filter_upwards [B.smooth,ht.eventually C.smooth,
    hτ.eventually ((hs.of_le (by simp : (1:ℕ∞ω) ≤ ∞)).eventually (by simp)),
    (h₁.sub continuousAt_const).eventually_ne h12,(h₂.sub h₁).eventually_ne h23,
    (continuousAt_const.sub h₂).eventually_ne h31] with y hy hw hz' hx he hf
  let q : Two d := (0,y)
  have da := (A.smooth.self_of_nhds.1.differentiableAt (by simp)).hasFDerivAt.comp
    (f := Prod.fst) q hasFDerivAt_fst
  have db := (hy.1.differentiableAt (by simp)).hasFDerivAt.comp (f := Prod.snd) q hasFDerivAt_snd
  have dc := (hw.1.differentiableAt (by simp)).hasFDerivAt.comp (f := Z) q
    (hz'.differentiableAt (by simp)).hasFDerivAt
  have dx := (hF.momentum_diff (show B.pt y - A.pt 0 ≠ 0 by rwa [A.base])).hasFDerivAt.comp
    (f := fun p : Two d => B.pt p.2 - A.pt p.1) q (db.sub da)
  have dy := (hF.momentum_diff he).hasFDerivAt.comp
    (f := fun p : Two d => C.pt (Z p) - B.pt p.2) q (dc.sub db)
  have dz := (hF.momentum_diff (show A.pt 0 - C.pt (Z (0,y)) ≠ 0 by rwa [A.base])).hasFDerivAt.comp
    (f := fun p : Two d => A.pt p.1 - C.pt (Z p)) q (da.sub dc)
  have hsnd : ContinuousLinearMap.snd ℝ (U d) (U d) (u,0) = 0 := rfl
  constructor
  · refine (DFunLike.congr_fun (dz.sub dx).fderiv (u,0)).trans ?_
    simp only [sub_apply,ContinuousLinearMap.comp_apply,hsnd,
      map_zero,zero_sub,map_neg,sub_neg_eq_add,A.base]
    rfl
  refine (DFunLike.congr_fun (dx.sub dy).fderiv (u,0)).trans ?_
  simp only [sub_apply,ContinuousLinearMap.comp_apply,hsnd,
    map_zero,zero_sub,map_neg,sub_zero,A.base]
  rw [neg_add,sub_eq_add_neg]
  rfl

end MinkowskiBilliard.V3.Triangle
