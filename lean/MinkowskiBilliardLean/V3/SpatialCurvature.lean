module

public import MinkowskiBilliardLean.V3.IntrinsicVelocity

/-! Eliminate the velocity to obtain the fixed-wall bilinear form in arbitrary dimension. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff
namespace MinkowskiBilliard.V3.Triangle


variable {d r : ℕ} {Ω : Set (V d)} {F : Gauge d} {a b c : State d}
  {A : Wall Ω a.1} {B : Wall Ω b.1} {C : Wall Ω c.1} {Z : Two d → U d}

def ambientForm (F : Gauge d) {i j k : V d} (A : Wall Ω i) (B : Wall Ω j) (C : Wall Ω k)
    (Z : Two d → U d) (u w y : U d) : ℝ :=
  let T := tangentField A u 0
  let D := tangentField C (transfer F A B C Z u y) (Z (0,y))
  (H F (i - C.pt (Z (0,y))) (T + D) + H F (B.pt y - i) T) (tangentField A w 0)

theorem constant_correction {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K D R : E → ℝ} (hk : ContDiffAt ℝ ∞ K 0) (hd : ContDiffAt ℝ ∞ D 0)
    (hv : VanishThrough (fun y => K y - K 0) 0 r) (hw : VanishThrough D 0 r)
    (he : R =ᶠ[𝓝 0] fun y => K y + D y) :
    ContDiffAt ℝ ∞ R 0 ∧ VanishThrough (fun y => R y - R 0) 0 r := by
  refine ⟨(hk.add hd).congr_of_eventuallyEq he,?_⟩
  apply (hv.add (hk.sub contDiffAt_const) hd hw).congr
  filter_upwards [he] with y hy
  rw [hy,he.eq_of_nhds,hw.zero_apply]
  ring

theorem ambient_jet (hd : 2 ≤ d) (hΩ : Domain Ω) (hF : SmoothNorm F)
    (ha : Step F Ω a b) (hb : Step F Ω b c) (hc : Step F Ω c a)
    (h : Stationary F A B C (graph Z) 0 (r+1)) (u w : U d) :
    let K := fun y => ambientForm F A B C Z u w y / impulse F A B C (graph Z) (0,y) c.2
    ContDiffAt ℝ ∞ K 0 ∧ VanishThrough (fun y => K y - K 0) 0 r := by
  let z := fun y => Z (0,y)
  let N := fun y => impulse F A B C (graph Z) (0,y) c.2
  let L := fun y => (H F (a.1 - C.pt (z y))).comp (fderiv ℝ C.pt (z y))
  let D := fun y => velocity Z u y + transfer F A B C Z u y
  let T := tangentField A w 0
  let G := fun y => L y (D y) T
  have ht := h.fixed hd hΩ hF ha hb hc
  have hz : z 0 = 0 := congrArg (fun q : Three d => q.2.2) h.base
  have hτ : ContDiffAt ℝ ∞ (fun y : U d => ((0 : U d),y)) 0 := contDiffAt_const.prodMk contDiffAt_id
  have hs : ContDiffAt ℝ ∞ z 0 := (show ContDiffAt ℝ ∞ Z 0 from h.smooth.snd.snd).comp
    (f := fun y => (0,y)) 0 hτ
  have hC : ContDiffAt ℝ ∞ C.pt (z 0) := by rw [hz]; exact C.smooth.self_of_nhds.1
  have hW := (H_smooth hF (show a.1 - C.pt (z 0) ≠ 0 by rw [hz,C.base]; exact chord_ne hc)).comp
    (f := fun y => a.1 - C.pt (z y)) 0 (contDiffAt_const.sub (hC.comp 0 hs))
  have hL : ContDiffAt ℝ ∞ L 0 :=
    hW.clm_comp ((show ContDiffAt ℝ ∞ (fderiv ℝ C.pt) (z 0) from hC.fderiv_right (by simp)).comp 0 hs)
  have hN : ContDiffAt ℝ ∞ N 0 :=
    ((h.impulse_smooth hF ha hc).comp (f := fun y => (0,y)) 0 hτ).clm_apply contDiffAt_const
  obtain ⟨hD,hv⟩ := velocity_jet hd hΩ hF ha hb hc h u
  have hG : ContDiffAt ℝ ∞ G 0 := (hL.clm_apply hD).clm_apply contDiffAt_const
  have h₁ : VanishThrough G 0 r :=
    (hv.bilinear_right (ContinuousLinearMap.id ℝ (U d →L[ℝ] Cov d)) hL hD).clm_comp
      (ContinuousLinearMap.apply ℝ ℝ T) (hL.clm_apply hD)
  apply constant_correction (ht.smooth u w) (hG.mul (hN.inv ht.nonzero.ne')) (ht.constant u w)
    (h₁.bilinear_left (ContinuousLinearMap.mul ℝ ℝ) hG (hN.inv ht.nonzero.ne'))
  filter_upwards [impulse_variation hF ha hb hc h u] with y hy
  change ambientForm F A B C Z u w y / N y =
    fderiv ℝ (impulse F A B C (graph Z)) (0,y) (u,0) T / N y + G y * (N y)⁻¹
  rw [hy.1,div_eq_mul_inv,div_eq_mul_inv,← add_mul]
  congr 1
  simp only [ambientForm,G,L,D,z,T,thirdMove,tangentField,velocity,ContinuousLinearMap.comp_apply,
    map_add,map_sub,add_apply,sub_apply]
  ring

end MinkowskiBilliard.V3.Triangle
