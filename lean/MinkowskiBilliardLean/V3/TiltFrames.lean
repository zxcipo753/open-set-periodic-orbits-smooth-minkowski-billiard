module

public import MinkowskiBilliardLean.V3.OrderedRigidity

/-! An orthogonal test vector and stable tangential lifts at the fixed wall. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff RealInnerProductSpace
namespace MinkowskiBilliard.V3.Triangle.Tilt

variable {d : ℕ}

theorem normal_exists (hd : 3 ≤ d) (x z : V d) :
    ∃ v : V d, ‖v‖ = 1 ∧ ⟪x,v⟫ = 0 ∧ ⟪z,v⟫ = 0 := by
  classical
  let S : Set (V d) := {x,z}
  let K := Submodule.span ℝ S
  have hk : Module.finrank ℝ K ≤ 2 := by
    apply (finrank_span_le_card S).trans
    simp only [S,Set.toFinset_insert,Set.toFinset_singleton]
    exact (Finset.card_insert_le _ _).trans (by simp)
  have he := K.finrank_add_finrank_orthogonal
  rw [show Module.finrank ℝ (V d) = d by simp [V]] at he
  have : Nontrivial Kᗮ := Module.finrank_pos_iff.mp (show 0 < Module.finrank ℝ Kᗮ by omega)
  obtain ⟨w,hw⟩ := exists_ne (0 : Kᗮ)
  have hn : ‖(w : V d)‖ ≠ 0 := norm_ne_zero_iff.mpr (fun h => hw (Subtype.ext h))
  have hp := (K.mem_orthogonal _).mp w.property
  refine ⟨‖(w : V d)‖⁻¹ • (w : V d),?_,?_,?_⟩
  · rw [norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ hn]
  · rw [real_inner_smul_right,hp x (Submodule.subset_span (by simp [S])),mul_zero]
  rw [real_inner_smul_right,hp z (Submodule.subset_span (by simp [S])),mul_zero]

variable {F G : Gauge d} {x z : V d} {ε : ℝ}

theorem lift_bound (hF : SmoothNorm F) (hG : SmoothNorm G) (he : (G : V d → ℝ) = norm)
    (hc : Circular.Close 3 ε F) (hε : 0 ≤ ε) (he' : ε ≤ 1/32)
    (hx : ‖x‖ = 1) (hz : ‖z‖ = 1) (hn : z ≠ x)
    (w : V d) (hw : ⟪z-x,w⟫ = 0) :
    ∃ u, (momentum F z - momentum F x) u = 0 ∧ ‖u-w‖ ≤ 8*ε*‖w‖ := by
  let p := momentum F z - momentum F x
  let n := z-x
  have hn' : 0 < ‖n‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hn)
  have herr (t : V d) : |p t - ⟪n,t⟫| ≤ 4*ε*‖n‖*‖t‖ := by
    have h := ((errorP F G z - errorP F G x).le_opNorm t).trans
      (mul_le_mul_of_nonneg_right (turn_error hF hG he (by decide) hc hε hx hz).1 (norm_nonneg _))
    rw [Real.norm_eq_abs,sub_apply,errorP,errorP,sub_apply,sub_apply,round_unit he hx,round_unit he hz] at h
    unfold p n
    rw [sub_apply,inner_sub_left,show momentum F z t - momentum F x t - (⟪z,t⟫ - ⟪x,t⟫) =
      momentum F z t - ⟪z,t⟫ - (momentum F x t - ⟪x,t⟫) by ring]
    exact h
  have hp : ‖n‖^2/2 ≤ p n := by
    have h := (abs_le.mp (herr n)).1
    rw [real_inner_self_eq_norm_sq] at h
    linarith [sq_nonneg ‖n‖,mul_le_mul_of_nonneg_right he' (sq_nonneg ‖n‖)]
  have hp' : 0 < p n := lt_of_lt_of_le (by positivity) hp
  refine ⟨w - (p w / p n) • n,?_,?_⟩
  · change p _ = 0
    rw [map_sub,map_smul,smul_eq_mul,div_mul_cancel₀ _ hp'.ne',sub_self]
  have h := herr w
  rw [show ⟪n,w⟫ = 0 from hw,sub_zero] at h
  rw [sub_right_comm,sub_self,zero_sub,norm_neg,norm_smul,Real.norm_eq_abs,abs_div,abs_of_pos hp',
    div_mul_eq_mul_div,(div_le_iff₀ hp')]
  linarith [mul_le_mul_of_nonneg_right h hn'.le,
    mul_le_mul_of_nonneg_left hp (show 0 ≤ 8*ε*‖w‖ by positivity)]

end MinkowskiBilliard.V3.Triangle.Tilt
