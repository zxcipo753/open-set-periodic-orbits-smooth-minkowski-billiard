module

public import MinkowskiBilliardLean.ModelObstacle

/-! Global smooth changes of coordinates with a prescribed local flat face. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff
namespace MinkowskiBilliard

namespace Obstacle
open Smoothing Shear
variable {d : ℕ} {w x q : V d}

theorem straighten {g : V d → ℝ} (hw : ‖w‖ = 1) (hz : g q = 0)
    (hg : ∀ᶠ y in 𝓝 q, ContDiffAt ℝ ∞ g y) (hn : 0 < fderiv ℝ g q w) :
    ∃ A : V d ≃ₜ V d, ContDiff ℝ ∞ A ∧ ContDiff ℝ ∞ A.symm ∧ A q = 0 ∧
      ∀ᶠ x in 𝓝 q, g x < 0 ↔ height w (A x) < 0 := by
  obtain ⟨Y,hy,hY⟩ := chart_inverse hw hz hg hn.ne'
  have ht : Tendsto (Y ∘ base w) (𝓝 q) (𝓝 q) := by
    have h := hY.self_of_nhds.1.continuousAt.comp ((base w).continuous.continuousAt (x := q))
    simpa only [comp_apply,hy] using h.tendsto
  have he : ∀ᶠ x in 𝓝 q, base w ((Y ∘ base w) x) = base w x ∧ g ((Y ∘ base w) x) = 0 := by
    filter_upwards [(base w).continuous.continuousAt.eventually hY] with x hx
    have heq := hx.2
    rw [chart] at heq
    have h := congrArg (height w) heq
    rw [map_add,height_base hw,height_base hw,map_smul,unit_height hw,smul_eq_mul,mul_one,
      zero_add] at h
    rw [h,zero_smul,add_zero] at heq
    exact ⟨heq,h⟩
  have hd := graph_side hw hg.self_of_nhds hn.ne' ht he
  obtain ⟨S,hS,hnear,-⟩ := interpolate
    (show Injective (fun _ : Unit => base w q) from fun _ _ _ => Subsingleton.elim _ _)
    (fun _ => height w ∘ Y) (fun _ _ => True) (fun _ => trivial)
    (fun _ _ _ _ _ => trivial) (fun _ => hY.mono fun y h =>
      ⟨(height w).contDiff.contDiffAt.comp y h.1,trivial⟩)
  have hl : S =ᶠ[𝓝 (base w q)] height w ∘ Y := hnear ()
  let A := (Shear.equiv hw hS).trans (Homeomorph.subRight (base w q))
  have ha (x : V d) : A x = move w S x - base w q := rfl
  have hi (x : V d) : A.symm x = move w (-S) (x + base w q) := rfl
  refine ⟨A,?_,?_,?_,?_⟩
  · rw [funext ha]
    exact (move_smooth w hS).sub contDiff_const
  · rw [funext hi]
    exact (move_smooth w hS.neg).comp (contDiff_id.add contDiff_const)
  · rw [ha,move,hl.eq_of_nhds,comp_apply,hy,← base_apply,sub_self]
  · filter_upwards [hd,(base w).continuous.continuousAt.eventually hl] with x hx hh
    rw [ha,map_sub,height_base hw,sub_zero,move,map_sub,map_smul,unit_height hw,smul_eq_mul,
      mul_one,hh,comp_apply,hx,comp_apply,mul_neg_iff]
    simp [hn,not_lt.mpr hn.le]

theorem shrink_chart {A : V d ≃ₜ V d} (ha : ContDiff ℝ ∞ A)
    (hi : ContDiff ℝ ∞ A.symm) (hz : A q = 0) (hw : ‖w‖ = 1)
    {U : Set (V d)} (hu : U ∈ 𝓝 q) :
    ∃ B : V d ≃ₜ V d, ContDiff ℝ ∞ B ∧ ContDiff ℝ ∞ B.symm ∧ B q = 0 ∧
      (∀ x, height w (A x) < 0 ↔ height w (B x) < 0) ∧ B ⁻¹' Metric.ball w 6 ⊆ U := by
  have ht : Tendsto A.symm (𝓝 0) (𝓝 q) := by
    rw [← hz]
    simpa using A.symm.continuous.continuousAt (x := A q) |>.tendsto
  obtain ⟨r,hr,hsub⟩ := Metric.mem_nhds_iff.mp (ht hu)
  let a := 8/r
  have hp : 0 < a := by unfold a; positivity
  let B := A.trans (Homeomorph.smulOfNeZero a hp.ne')
  have hb (x : V d) : B x = a • A x := by simp [B,Homeomorph.smulOfNeZero_apply]
  have hb' (x : V d) : B.symm x = A.symm (a⁻¹ • x) := by
    simp [B,Homeomorph.smulOfNeZero_symm_apply]
  refine ⟨B,?_,?_,by rw [hb,hz,smul_zero],?_,?_⟩
  · rw [funext hb]; exact (contDiff_const (c := a)).smul ha
  · rw [funext hb']; exact hi.comp (show ContDiff ℝ ∞ (fun x : V d => a⁻¹ • x) by fun_prop)
  · intro x
    rw [hb,map_smul,smul_eq_mul,mul_neg_iff]
    simp [hp,not_lt.mpr hp.le]
  · intro x hx
    have hx' : ‖B x - w‖ < 6 := by simpa [Metric.mem_ball,dist_eq_norm] using hx
    have hh : a * ‖A x‖ < 8 := by
      rw [← abs_of_pos hp,← Real.norm_eq_abs,← norm_smul,← hb]
      linarith [norm_sub_norm_le (B x) w]
    have hmem : A x ∈ Metric.ball (0:V d) r := by
      rw [Metric.mem_ball,dist_zero_right]
      apply lt_of_mul_lt_mul_left _ hp.le
      rw [show a*r=8 from div_mul_cancel₀ _ hr.ne']
      exact hh
    have h' : A.symm (A x) ∈ U := hsub hmem
    simpa using h'

end Obstacle
end MinkowskiBilliard
