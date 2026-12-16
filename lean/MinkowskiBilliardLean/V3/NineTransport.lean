module

public import MinkowskiBilliardLean.V3.NineOffsets

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff
namespace MinkowskiBilliard.Nine.Wide

abbrev pos (i : Idx) := point travel i

theorem pos_smooth {a : Param} (ha : a ∈ ConvexDraft.square) (i : Idx) :
    ContDiffAt ℝ ∞ (pos i) a :=
  (base_smooth i).contDiffAt.add ((free i).contDiff.contDiffAt.comp a (travel_smooth ha))

theorem pos_deriv {a : Param} (ha : a ∈ ConvexDraft.square) (i : Idx) (d : Param) :
    fderiv ℝ (pos i) a d = fderiv ℝ (base i) a d + free i (fderiv ℝ travel a d) := by
  have hd := ((base_smooth i).differentiable (by simp) a).hasFDerivAt.add
    ((free i).hasFDerivAt.comp a ((travel_smooth ha).differentiableAt (by simp)).hasFDerivAt)
  exact DFunLike.congr_fun hd.fderiv d

theorem pos_tangent {a : Param} (ha : a ∈ ConvexDraft.square) (d : Param) (i : Idx) :
    mom (step.symm i) a (fderiv ℝ (pos i) a d) = mom i a (fderiv ℝ (pos i) a d) := by
  rw [pos_deriv ha,map_add,map_add,curve_tangent,flat_free]

theorem projection₀ (a : Param) :
    M 0 a.1 (shift 0 (-1) (x a)) = 2*b^2*num a 0 := by
  have he : M 0 a.1 (e 0)*c = 2*b^2*(1-2*a.1) := by
    rw [Me]
    norm_num [L,B,H,K,tau,signC,eps]
    linear_combination 2*b^2*(1-2*a.1)*scale
  have hw : M 0 a.1 (w 0) = -(2*b) := by
    rw [Mw]
    norm_num [L,B,H,K,tau,signC,eps]
    linear_combination -2*b*scale + 4*b*a.1*ratio
  rw [shift,map_add,map_smul,map_smul,hw]
  norm_num [num,ksum,hsum,start]
  linear_combination -2*slope (weight R) (x a)*he

theorem projection₅ (a : Param) :
    M 5 a.2 (shift 5 1 (y a)) = 2*b^2*num a 5 := by
  have he : M 5 a.2 (e 5)*c = -(2*b^2)*(1+2*a.2) := by
    rw [Me]
    norm_num [L,B,H,K,tau,signC,eps]
    linear_combination -2*b^2*(1+2*a.2)*scale
  have hw : M 5 a.2 (w 5) = 2*b := by
    rw [Mw]
    norm_num [L,B,H,K,tau,signC,eps]
    linear_combination 2*b*scale + 4*b*a.2*ratio
  rw [shift,map_add,map_smul,map_smul,hw]
  norm_num [num,ksum,hsum,start]
  linear_combination 2*slope (weight R) (y a)*he

theorem pos₀ (a : Param) : pos 0 a = q 0 + shift 0 (-1) (x a) := by
  simp [pos,point,base₀]

theorem pos₅ (a : Param) : pos 5 a = q 5 + shift 5 1 (y a) := by
  simp [pos,point,base₅]

theorem pos_flat {i : Idx} (hi : i ≠ 0 ∧ i ≠ 5) (a : Param) :
    pos i a = q i + travel a ⟨i,hi⟩ • e i := by
  rw [pos,point,base_flat hi,free_flat hi]

theorem projection {a : Param} (ha : a ∈ ConvexDraft.square) (i : Idx) :
    M i (slot i a) (pos i a - q i) = 2*b^2*num a i := by
  by_cases h : i = 0
  · subst i
    rw [pos₀,add_sub_cancel_left]
    exact projection₀ a
  by_cases g : i = 5
  · subst i
    rw [pos₅,add_sub_cancel_left]
    exact projection₅ a
  rw [pos_flat ⟨h,g⟩,add_sub_cancel_left,map_smul,Me,smul_eq_mul]
  change num a i / den a i * (2*b^2*den a i) = _
  rw [mul_left_comm,div_mul_cancel₀ _ (den_ne ha i)]

theorem station_flat {a : Param} (ha : a ∈ ConvexDraft.square) {i : Idx}
    (hi : i ≠ 4 ∧ i ≠ 8) :
    M i (slot i a) (pos (step i) a - pos i a) = 0 := by
  have hj : step i ≠ 0 ∧ step i ≠ 5 := by
    exact ⟨fun h => hi.2 (step.injective (show step i = step 8 from h)),
      fun h => hi.1 (step.injective (show step i = step 4 from h))⟩
  have he : slot i = slot (step i) := by
    obtain ⟨h,g⟩ := hi
    fin_cases i <;> first | rfl | contradiction
  have hf := M_flat (step i) hj (slot i a)
  have hn := num_rec hj a
  rw [Equiv.symm_apply_apply] at hf hn
  have hproj : M i (slot i a) (pos (step i) a - q (step i)) = 2*b^2*num a (step i) := by
    have hg := projection ha (step i)
    rw [← he] at hg
    rw [← hg,pos_flat hj,add_sub_cancel_left,map_smul,map_smul,hf]
  rw [show pos (step i) a - pos i a =
       (pos (step i) a - q (step i)) + (q (step i) - q i) - (pos i a - q i) by abel,
      chord,map_sub,map_add,hproj,projection ha,Mv,hn]
  ring

theorem station {a : Param} (ha : a ∈ ConvexDraft.square) (i : Idx) :
    M i (slot i a) (pos (step i) a - pos i a) = 0 := by
  by_cases hi : i ≠ 4 ∧ i ≠ 8
  · exact station_flat ha hi
  have cols (j : Idx) : fderiv ℝ (mom j) a (dir (label (i,()))) =
      if label (j,()) = label (i,()) then M j (slot j a) else 0 := by
    simpa [col] using columns a j (label (i,()))
  have h := action_terminal step (p := mom) (X := pos) (u := a) (C := 9)
    (fun j => mom_diff j a) (fun j => (pos_smooth ha j).differentiableAt (by simp))
    (Eventually.of_forall (action_nine travel)) (dir (label (i,())))
    (pos_tangent ha _) i
  rw [cols,ite_eq_left rfl] at h
  apply h
  intro j hj
  rw [cols]
  split
  · rename_i he
    apply station_flat ha
    by_contra g
    have case' (k : Idx) (hk : ¬(k ≠ 4 ∧ k ≠ 8)) : k = 4 ∨ k = 8 := by tauto
    rcases case' i hi with rfl|rfl <;> rcases case' j g with rfl|rfl <;>
      first | exact hj rfl | contradiction
  · rfl

end MinkowskiBilliard.Nine.Wide
