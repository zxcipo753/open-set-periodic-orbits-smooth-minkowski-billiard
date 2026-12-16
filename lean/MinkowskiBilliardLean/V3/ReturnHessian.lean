module

public import MinkowskiBilliardLean.V3.StationaryGraph
public import MinkowskiBilliardLean.V3.TriangleIdentities

/-! The two Hessian rows on a stationary graph. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff
namespace MinkowskiBilliard.V3.Triangle

variable {d : ℕ} {r : ℕ} {L : Three d → ℝ} {Z : Two d → U d}

abbrev Slot (d : ℕ) := U d →L[ℝ] Three d
abbrev Block (d : ℕ) := U d →L[ℝ] U d

def first (d : ℕ) : Slot d := ContinuousLinearMap.inl ℝ _ _
def middle (d : ℕ) : Slot d :=
  (ContinuousLinearMap.inr ℝ _ _).comp (ContinuousLinearMap.inl ℝ _ _)
def last (d : ℕ) : Slot d :=
  (ContinuousLinearMap.inr ℝ _ _).comp (ContinuousLinearMap.inr ℝ _ _)

def identify (d : ℕ) : (U d →L[ℝ] ℝ) ≃L[ℝ] U d :=
  (FiniteDimensional.nonempty_continuousLinearEquiv_of_finrank_eq Caps.dual_dim).some

def row (I : Slot d) : (Three d →L[ℝ] ℝ) →L[ℝ] U d :=
  (identify d).toContinuousLinearMap.comp (I.precomp ℝ)

def block (L : Three d → ℝ) (I J : Slot d) (q : Three d) : Block d :=
  (row I).comp ((fderiv ℝ (fderiv ℝ L) q).comp J)

def changeThird (Z : Two d → U d) (y : Two d) : Block d :=
  (fderiv ℝ Z y).comp (ContinuousLinearMap.inl ℝ _ _)

theorem graph_base (hz : Z 0 = 0) : graph Z 0 = 0 :=
  Prod.ext rfl (Prod.ext rfl hz)

theorem graph_smooth (hs : ContDiffAt ℝ ∞ Z 0) : ContDiffAt ℝ ∞ (graph Z) 0 :=
  contDiffAt_fst.prodMk (contDiffAt_snd.prodMk hs)

theorem block_smooth (hl : ContDiffAt ℝ ∞ L 0) (hz : Z 0 = 0) (hs : ContDiffAt ℝ ∞ Z 0)
    (I J : Slot d) : ContDiffAt ℝ ∞ (block L I J ∘ graph Z) 0 := by
  have h1 : ContDiffAt ℝ ∞ (fderiv ℝ L) 0 := hl.fderiv_right (by simp)
  have h2 : ContDiffAt ℝ ∞ (fderiv ℝ (fderiv ℝ L)) (graph Z 0) := by
    rw [graph_base hz]; exact h1.fderiv_right (by simp)
  exact contDiffAt_const.clm_comp ((h2.comp 0 (graph_smooth hs)).clm_comp contDiffAt_const)

theorem hessian_row (hl : ContDiffAt ℝ ∞ L 0) (hz : Z 0 = 0) (hs : ContDiffAt ℝ ∞ Z 0)
    (hv : VanishThrough (fderiv ℝ L ∘ graph Z) 0 (r+1)) (I : Slot d) :
    VanishThrough (fun y => block L I (first d) (graph Z y) +
      (block L I (last d) (graph Z y)).comp (changeThird Z y)) 0 r := by
  have hg := graph_smooth hs
  have h1 : ContDiffAt ℝ ∞ (fderiv ℝ L) (graph Z 0) := by
    rw [graph_base hz]; exact hl.fderiv_right (by simp)
  let T : (Two d →L[ℝ] Three d →L[ℝ] ℝ) →L[ℝ] Block d :=
    (ContinuousLinearMap.compL ℝ (U d) (Three d →L[ℝ] ℝ) (U d) (row I)).comp
      ((ContinuousLinearMap.inl ℝ (U d) (U d)).precomp (Three d →L[ℝ] ℝ))
  apply (hv.to_fderiv.clm_comp T ((h1.comp 0 hg).fderiv_right (by simp))).congr
  filter_upwards [(hs.of_le (by simp : (1:ℕ∞ω) ≤ ∞)).eventually (by simp),
    hg.continuousAt.eventually ((h1.of_le (by simp : (1:ℕ∞ω) ≤ ∞)).eventually (by simp))]
    with y hy hy'
  have de := (hasFDerivAt_fst (𝕜 := ℝ) (p := y)).prodMk
    (hasFDerivAt_snd.prodMk (hy.differentiableAt one_ne_zero).hasFDerivAt)
  have eq (u : U d) : fderiv ℝ (graph Z) y (u,0) = first d u + last d (changeThird Z y u) := by
    rw [show fderiv ℝ (graph Z) y = _ from de.fderiv]
    exact Prod.ext (add_zero _).symm (Prod.ext (add_zero _).symm (zero_add _).symm)
  have dg : DifferentiableAt ℝ (graph Z) y := de.differentiableAt
  rw [fderiv_comp y (hy'.differentiableAt one_ne_zero) dg]
  apply ContinuousLinearMap.ext
  intro u
  change row I (fderiv ℝ (fderiv ℝ L) (graph Z y) (fderiv ℝ (graph Z) y (u,0))) = _
  rw [eq,map_add,map_add]
  rfl

def schur (L : Three d → ℝ) (q : Three d) : Block d :=
  block L (first d) (first d) q - (block L (first d) (last d) q).comp
    ((block L (middle d) (last d) q).inverse.comp (block L (middle d) (first d) q))

theorem schur_on_graph (hl : ContDiffAt ℝ ∞ L 0) (hz : Z 0 = 0) (hs : ContDiffAt ℝ ∞ Z 0)
    (hv : VanishThrough (fderiv ℝ L ∘ graph Z) 0 (r+1))
    (hi : (block L (middle d) (last d) 0).IsInvertible) :
    VanishThrough (schur L ∘ graph Z) 0 r := by
  have hb := block_smooth hl hz hs
  have hd : ContDiffAt ℝ ∞ (fderiv ℝ Z) 0 := hs.fderiv_right (by simp)
  exact schur_jet (hb (first d) (first d)) (hb (first d) (last d))
    (hb (middle d) (first d)) (hb (middle d) (last d))
    (show ContDiffAt ℝ ∞ (changeThird Z) 0 from hd.clm_comp contDiffAt_const)
    (by rwa [graph_base hz]) (hessian_row hl hz hs hv (first d))
    (hessian_row hl hz hs hv (middle d))

end MinkowskiBilliard.V3.Triangle
