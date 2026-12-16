module

public import MinkowskiBilliardLean.V3.ChordVariation

/-! Intrinsic mixed block and elimination of the moving third tangent in arbitrary dimension. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff
namespace MinkowskiBilliard.V3.Triangle


variable {d r : ℕ} {Ω : Set (V d)} {F : Gauge d} {a b c : State d}
  {A : Wall Ω a.1} {B : Wall Ω b.1} {C : Wall Ω c.1} {Z : Two d → U d}

abbrev Cot (d : ℕ) := U d →L[ℝ] ℝ

def transverseBlock (F : Gauge d) {j k : V d} (B : Wall Ω j) (C : Wall Ω k) (y z : U d) :
    U d →L[ℝ] Cot d :=
  ((fderiv ℝ B.pt y).precomp ℝ).comp ((H F (C.pt z - B.pt y)).comp (fderiv ℝ C.pt z))

def incomingBlock (F : Gauge d) {i j : V d} (A : Wall Ω i) (B : Wall Ω j) (u y : U d) :
    Cot d :=
  (H F (B.pt y - i) (tangentField A u 0)).comp (fderiv ℝ B.pt y)

theorem transverse_inverse (hd : 2 ≤ d) (hΩ : Domain Ω) (hF : SmoothNorm F)
    (hb : Step F Ω b c) (B : Wall Ω b.1) (C : Wall Ω c.1) :
    (transverseBlock F B C 0 0).IsInvertible := by
  apply Caps.invertible _ Caps.dual_dim.symm
  intro u hu
  apply edge_nondegenerate hd hΩ hF hb B C
  unfold transverseBlock at hu
  rw [C.base,B.base] at hu
  intro w
  exact DFunLike.congr_fun hu w

theorem smooth_linear (X Y : Type) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (L : X →L[ℝ] Y) : ContDiff ℝ ∞ L := L.contDiff

theorem smooth_pre {E X Y : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {f : E → (X →L[ℝ] Y)} (h : ContDiffAt ℝ ∞ f 0) :
    ContDiffAt ℝ ∞ (fun y => ((f y).precomp ℝ : (Y →L[ℝ] ℝ) →L[ℝ] (X →L[ℝ] ℝ))) 0 := by
  let L := (ContinuousLinearMap.compL ℝ X Y ℝ).flip
  have hs := smooth_linear (X →L[ℝ] Y) ((Y →L[ℝ] ℝ) →L[ℝ] (X →L[ℝ] ℝ)) L
  exact hs.contDiffAt.comp 0 h

theorem transverse_smooth (hF : SmoothNorm F) (hb : Step F Ω b c)
    (B : Wall Ω b.1) (C : Wall Ω c.1) {z : U d → U d}
    (hz : z 0 = 0) (hs : ContDiffAt ℝ ∞ z 0) :
    ContDiffAt ℝ ∞ (fun y => transverseBlock F B C y (z y)) 0 := by
  have hb' := B.smooth.self_of_nhds.1
  have hc' : ContDiffAt ℝ ∞ C.pt (z 0) := by rw [hz]; exact C.smooth.self_of_nhds.1
  have hn : C.pt (z 0) - B.pt 0 ≠ 0 := by rw [hz,C.base,B.base]; exact chord_ne hb
  have hH := (H_smooth hF hn).comp (f := fun y => C.pt (z y) - B.pt y) 0 ((hc'.comp 0 hs).sub hb')
  have hd : ContDiffAt ℝ ∞ (fderiv ℝ B.pt) 0 := hb'.fderiv_right (by simp)
  have he : ContDiffAt ℝ ∞ (fderiv ℝ C.pt) (z 0) := hc'.fderiv_right (by simp)
  have hp : ContDiffAt ℝ ∞ (fun y => (fderiv ℝ B.pt y).precomp ℝ) 0 :=
    smooth_pre hd
  exact hp.clm_comp (hH.clm_comp (he.comp 0 hs))

theorem incoming_smooth (hF : SmoothNorm F) (ha : Step F Ω a b)
    (A : Wall Ω a.1) (B : Wall Ω b.1) (u : U d) :
    ContDiffAt ℝ ∞ (incomingBlock F A B u) 0 := by
  have hs := B.smooth.self_of_nhds.1
  have hn : B.pt 0 - a.1 ≠ 0 := by rw [B.base]; exact chord_ne ha
  have hH := (H_smooth hF hn).comp (f := fun y => B.pt y - a.1) 0 (hs.sub contDiffAt_const)
  exact (hH.clm_apply contDiffAt_const).clm_comp (hs.fderiv_right (by simp))

theorem covector_jet {f : U d → Cot d} (hs : ContDiffAt ℝ ∞ f 0)
    (h : ∀ w, VanishThrough (fun y => f y w) 0 r) : VanishThrough f 0 r := by
  intro n hn
  apply ContinuousMultilinearMap.ext
  intro v
  apply ContinuousLinearMap.ext
  intro w
  let L := ContinuousLinearMap.apply ℝ ℝ w
  have he : iteratedFDeriv ℝ n (L ∘ f) 0 = 0 := h w n hn
  rw [L.iteratedFDeriv_comp_left hs (by simp)] at he
  exact DFunLike.congr_fun he v

end MinkowskiBilliard.V3.Triangle
