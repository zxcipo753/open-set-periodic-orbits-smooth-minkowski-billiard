module

public import MinkowskiBilliardLean.V3.FixedDerivative

/-! Eliminate the second derivative of the wall by resolving it in a fixed transverse frame. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff
namespace MinkowskiBilliard.V3.Triangle


variable {d r : ℕ} {Ω : Set (V d)} {F : Gauge d} {a b c : State d}
  {A : Wall Ω a.1} {B : Wall Ω b.1} {C : Wall Ω c.1} {Z : Two d → U d}

def tangentField {x : V d} (W : Wall Ω x) (w : U d) (y : U d) := fderiv ℝ W.pt y w

theorem tangentField_smooth {x : V d} (W : Wall Ω x) (w : U d) :
    ContDiffAt ℝ ∞ (tangentField W w) 0 :=
  (W.smooth.self_of_nhds.1.fderiv_right (by simp)).clm_apply contDiffAt_const

def response (J : Two d → Cov d) (u : U d) (w v : V d) (y : U d) :=
  fderiv ℝ J (0,y) (u,0) w / J (0,y) v

theorem response_smooth {J : Two d → Cov d} (hJ : ContDiffAt ℝ ∞ J 0)
    (u : U d) (w : V d) {v : V d} (hv : J 0 v ≠ 0) :
    ContDiffAt ℝ ∞ (response J u w v) 0 := by
  have hτ : ContDiffAt ℝ ∞ (fun y : U d => ((0 : U d),y)) 0 := contDiffAt_const.prodMk contDiffAt_id
  have hd : ContDiffAt ℝ ∞ (fderiv ℝ J) 0 := hJ.fderiv_right (by simp)
  exact (((hd.comp (f := fun y => (0,y)) 0 hτ).clm_apply contDiffAt_const).clm_apply
    contDiffAt_const).div ((hJ.comp (f := fun y => (0,y)) 0 hτ).clm_apply contDiffAt_const) hv

theorem constant_response {J : Two d → Cov d} {x v : V d} {W : Wall Ω x}
    (hd : 2 ≤ d) (hΩ : Domain Ω) {g : V d → ℝ} (hg : Defining Ω x g)
    (hv : fderiv ℝ g x v ≠ 0) (hJ : ContDiffAt ℝ ∞ J 0) (hn : J 0 v ≠ 0)
    (h : ∀ w, VanishThrough (fun q => J q (tangentField W w q.1)) 0 (r+1))
    (u w : U d) :
    let K := response J u (tangentField W w 0) v
    VanishThrough (fun y => K y - K 0) 0 r := by
  let T := tangentField W w
  let D := fun y => fderiv ℝ J (0,y) (u,0) (T 0)
  let N := fun y => J (0,y) v
  obtain ⟨z,t,he⟩ := W.span hd hΩ hg hv (fderiv ℝ T 0 u)
  have hτ : ContDiffAt ℝ ∞ (fun y : U d => ((0 : U d),y)) 0 := contDiffAt_const.prodMk contDiffAt_id
  have hs := hJ.comp (f := fun y => (0,y)) 0 hτ
  have hN : ContDiffAt ℝ ∞ N 0 := hs.clm_apply contDiffAt_const
  have hD : ContDiffAt ℝ ∞ D 0 :=
    (((show ContDiffAt ℝ ∞ (fderiv ℝ J) 0 from hJ.fderiv_right (by simp)).comp
      (f := fun y => (0,y)) 0 hτ).clm_apply contDiffAt_const).clm_apply contDiffAt_const
  have hz : VanishThrough (fun y => J (0,y) (fderiv ℝ W.pt 0 z)) 0 r := by
    have ht := (tangentField_smooth W z).comp (f := @Prod.fst (U d) (U d)) 0 contDiffAt_fst
    exact on_second (hJ.clm_apply ht) ((h z).mono (Nat.le_succ _))
  have h₁ := vary_first hJ (tangentField_smooth W w) (h w) u
  have h₂ : VanishThrough (fun y => D y + t * N y) 0 r := by
    apply (h₁.sub (hD.add (hs.clm_apply contDiffAt_const)) (hs.clm_apply contDiffAt_const) hz).congr
    filter_upwards with y
    change D y + J (0,y) (fderiv ℝ T 0 u) - _ = _
    rw [he,map_add,map_smul,smul_eq_mul]
    simp only [N,comp_apply]
    ring
  have h₃ : VanishThrough (fun y => D y / N y + t) 0 r := by
    apply (h₂.bilinear_left (ContinuousLinearMap.mul ℝ ℝ)
      (hD.add (contDiffAt_const.mul hN)) (hN.inv hn)).congr
    filter_upwards [hN.continuousAt.eventually_ne (show N 0 ≠ 0 from hn)] with y hy
    change (D y + t * N y) * (N y)⁻¹ = _
    field_simp
  change VanishThrough (fun y => D y / N y - D 0 / N 0) 0 r
  apply h₃.congr
  filter_upwards with y
  rw [eq_neg_of_add_eq_zero_left h₃.zero_apply,sub_neg_eq_add]

end MinkowskiBilliard.V3.Triangle
