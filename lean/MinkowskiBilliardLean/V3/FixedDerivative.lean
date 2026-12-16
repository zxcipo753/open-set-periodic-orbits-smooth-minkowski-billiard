module

public import MinkowskiBilliardLean.V3.ImpactJump

/-! One jet order is spent on an independent displacement of the first impact. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff
namespace MinkowskiBilliard.V3.Triangle


variable {d r : ℕ} {Ω : Set (V d)} {F : Gauge d} {a b c : State d}
  {A : Wall Ω a.1} {B : Wall Ω b.1} {C : Wall Ω c.1} {Z : Two d → U d}

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem on_second {f : Two d → E} (hs : ContDiffAt ℝ ∞ f 0) (h : VanishThrough f 0 r) :
    VanishThrough (fun y => f (0,y)) 0 r :=
  VanishThrough.comp (τ := fun y => (0,y)) hs (contDiffAt_const.prodMk contDiffAt_id) h

theorem first_variation {f : Two d → E} (hs : ContDiffAt ℝ ∞ f 0)
    (h : VanishThrough f 0 (r+1)) (u : U d) :
    VanishThrough (fun y => fderiv ℝ f (0,y) (u,0)) 0 r := by
  have hs' : ContDiffAt ℝ ∞ (fderiv ℝ f) 0 := hs.fderiv_right (by simp)
  exact on_second (hs'.clm_apply contDiffAt_const)
    (h.to_fderiv.clm_comp (ContinuousLinearMap.apply ℝ E (u,0)) hs')

end

variable {J : Two d → Cov d} {T : U d → V d}

theorem vary_first (hJ : ContDiffAt ℝ ∞ J 0) (hT : ContDiffAt ℝ ∞ T 0)
    (h : VanishThrough (fun q => J q (T q.1)) 0 (r+1)) (u : U d) :
    VanishThrough (fun y => fderiv ℝ J (0,y) (u,0) (T 0) + J (0,y) (fderiv ℝ T 0 u)) 0 r := by
  have ht : ContDiffAt ℝ ∞ (fun q : Two d => T q.1) 0 :=
    hT.comp (f := Prod.fst) 0 contDiffAt_fst
  apply (first_variation (hJ.clm_apply ht) h u).congr
  have hj := (hJ.of_le (by simp : (1:ℕ∞ω) ≤ ∞)).eventually (by simp)
  filter_upwards [(show ContinuousAt (fun y : U d => ((0 : U d),y)) 0 from continuousAt_const.prodMk continuousAt_id).eventually hj] with y hy
  have hd := (hT.differentiableAt (by simp)).hasFDerivAt.comp (f := Prod.fst) (0,y) hasFDerivAt_fst
  refine (DFunLike.congr_fun ((hy.differentiableAt (by simp)).hasFDerivAt.clm_apply hd).fderiv (u,0)).trans ?_
  exact add_comm _ _

theorem vary_second (hJ : ContDiffAt ℝ ∞ J 0) (hT : ContDiffAt ℝ ∞ T 0)
    (h : VanishThrough (fun q => J q (T q.2)) 0 (r+1)) (u : U d) :
    VanishThrough (fun y => fderiv ℝ J (0,y) (u,0) (T y)) 0 r := by
  have ht : ContDiffAt ℝ ∞ (fun q : Two d => T q.2) 0 :=
    hT.comp (f := Prod.snd) 0 contDiffAt_snd
  apply (first_variation (hJ.clm_apply ht) h u).congr
  have hj := (hJ.of_le (by simp : (1:ℕ∞ω) ≤ ∞)).eventually (by simp)
  filter_upwards [(show ContinuousAt (fun y : U d => ((0 : U d),y)) 0 from continuousAt_const.prodMk continuousAt_id).eventually hj,
    (hT.of_le (by simp : (1:ℕ∞ω) ≤ ∞)).eventually (by simp)] with y hy hy'
  have hd := (hy'.differentiableAt (by simp)).hasFDerivAt.comp (f := Prod.snd) ((0 : U d),y) hasFDerivAt_snd
  refine (DFunLike.congr_fun ((hy.differentiableAt (by simp)).hasFDerivAt.clm_apply hd).fderiv (u,0)).trans ?_
  change J (0,y) (fderiv ℝ T y 0) + _ = _
  rw [map_zero,map_zero,zero_add]
  rfl

end MinkowskiBilliard.V3.Triangle
