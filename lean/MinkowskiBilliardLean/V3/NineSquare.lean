module

public import MinkowskiBilliardLean.V3.NineFamily

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff
namespace MinkowskiBilliard.Nine.Wide

theorem const_eq : ConvexDraft.a = 4*b^2*weight R := by
  change 4*b^2*(5-R)/2 = _
  unfold weight
  ring

theorem a_bound : 9/5000 < 4*ConvexDraft.a*(1/50)^2 := by
  rw [const_eq]
  have hb := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 0.342) b_box.1.le 2
  have hg := mul_le_mul hb W_box.1.le (by norm_num) (sq_nonneg _)
  linarith

theorem first_pos (a : Param) : pos 0 a = ConvexDraft.firstPoint a := by
  have hc := c_pos.ne'
  have hb := b_pos.ne'
  have h : ConvexDraft.h = 2*b^2/c := rfl
  rw [pos₀,ConvexDraft.firstPoint,h,const_eq]
  change _ = !₂[-(4*b^2*weight R/2*((1+a.1+a.2)^2-1))/(2*b^2/c),
    ((1+a.1+a.2-1)*(4*b^2*weight R/2*((1+a.1+a.2)^2-1))-
      (1+4*b^2*weight R/6*((1+a.1+a.2)^3-3*(1+a.1+a.2)+2)))/(2*b)]
  ext i
  fin_cases i <;> simp [q,shift,e,w,slope,gain,x] <;> field_simp <;> ring

theorem first_mom (a : Param) : vector a.1 a.2 0 = ConvexDraft.firstMomentum a.1 := by
  rw [(endpoints a.1 a.2).1,ConvexDraft.firstMomentum]
  change _ = !₂[c+2*b^2/c*a.1*(1-a.1),b*(1-2*a.1)]
  ext i
  fin_cases i <;> simp [parabola,e,w]
  have hc := c_pos.ne'
  field_simp
  linear_combination 2*a.1*(1-a.1)*ratio

theorem square_realized {F : Gauge 2} (hF : SmoothNorm F) (he : MatchesSquare F) :
    ConvexDraft.SquareBranch F (branch F 0) := by
  refine ⟨state F 0,⟨mapsTo_image _ _,state_inj hF he,surjOn_image _ _⟩,?_⟩
  intro a ha
  refine ⟨first_pos a,fun z => ?_⟩
  rw [state_mom hF he ha,mom,p,first_mom,innerSL_apply_apply]

theorem image_eq {F : Gauge 2} (hF : SmoothNorm F) (he : MatchesSquare F) (i : Idx) :
    (billiard F Ω)^[i.val] '' branch F 0 = branch F i := by
  rw [branch,branch,image_image]
  exact image_congr fun _ h => state_iter hF he h i

end MinkowskiBilliard.Nine.Wide
