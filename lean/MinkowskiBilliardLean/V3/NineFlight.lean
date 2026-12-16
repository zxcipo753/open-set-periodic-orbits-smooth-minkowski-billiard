module

public import MinkowskiBilliardLean.V3.NineContacts

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff
namespace MinkowskiBilliard.Nine.Wide

open Smoothing

theorem vel_diff {a : Param} (ha : a ∈ ConvexDraft.square) (j : Idx) :
    ContDiffAt ℝ ∞ (vel j) a :=
  (ray_smooth j _ (MJ_ne j ((sq_slot ha j).le.trans (by norm_num)))).comp a
    (slot j).contDiff.contDiffAt

theorem vel_error {a : Param} (ha : a ∈ ConvexDraft.square) (j : Idx) :
    ‖vel j a - v j‖ ≤ 0.023 := by
  rw [vel,ray_tilt,add_sub_cancel_left,norm_smul,Jn,mul_one,Real.norm_eq_abs]
  exact (tilt_box j ((sq_slot ha j).le.trans (by norm_num))).le

theorem crossing_bound {a : Param} (ha : a ∈ ConvexDraft.square) (i j : Idx) (z : V 2) :
    |normal 0.1 i z (vel j a) + inner ℝ (w i) (v j)| ≤ 0.1 := by
  have hn : ‖vel j a‖ ≤ 1.023 := by
    linarith [norm_sub_norm_le (vel j a) (v j),vel_error ha j,vn j]
  have ht : |tangentCoord i (vel j a)| ≤ 1.023 := (proj_bound (en i) _).trans hn
  have he := ma (ma (ma ba Wa) (rise_bound δ_box (arg i z)))
    ((arg_bound i _).trans (mul_le_mul_of_nonneg_left ht (by norm_num)))
  have hw := (proj_bound (wn i) _).trans (vel_error ha j)
  rw [normal,add_apply,smul_apply,smul_eq_mul,wall,neg_apply,innerSL_apply_apply]
  rw [inner_sub_right] at hw
  rw [show ∀ x y z : ℝ, x + -y + z = x - (y-z) by intros; ring]
  exact (sa he hw).trans (by norm_num)

theorem outgoing_sign {a : Param} (ha : a ∈ ConvexDraft.square) (i : Idx) :
    normal 0.1 i (pos i a) (vel i a) < 0 := by
  have he := (abs_le.mp (crossing_bound ha i i (pos i a))).2
  rw [departure] at he
  linarith [b_box.1]

theorem incoming_sign {a : Param} (ha : a ∈ ConvexDraft.square) (i : Idx) :
    0 < normal 0.1 i (pos i a) (vel (step.symm i) a) := by
  have he := (abs_le.mp (crossing_bound ha i (step.symm i) (pos i a))).1
  have hg := arrival (step.symm i)
  rw [Equiv.apply_symm_apply] at hg
  rw [hg] at he
  linarith [b_box.1]

theorem closes {a : Param} (ha : a ∈ ConvexDraft.square) : Closes a (travel a) := by
  intro i
  obtain ⟨t,ht⟩ := (kernel_line _ _ (MJ_ne i ((sq_slot ha i).le.trans (by norm_num))) _).mp
    (station ha i)
  refine ⟨t,?_,ht⟩
  have dh (j : Idx) := abs_lt.mp ((proj_bound (vn i) _).trans_lt
    (patch_bounds (pos_mem ha j)).2.2.1)
  have he := congrArg (inner ℝ (v i)) ht
  rw [inner_smul_right,projective_normal,mul_one,
    show pos (step i) a - pos i a =
      (pos (step i) a - q (step i)) + (q (step i) - q i) - (pos i a - q i) by abel,
    chord,inner_sub_right,inner_add_right,vv] at he
  linarith [(dh (step i)).1,(dh i).2]

def MatchesSquare (F : Gauge 2) := ∀ a ∈ ConvexDraft.square, ∀ i, momentum F (vel i a) = mom i a

variable {F : Gauge 2}

theorem reflects (hF : SmoothNorm F) (he : MatchesSquare F) {a : Param}
    (ha : a ∈ ConvexDraft.square) (i : Idx) :
    Reflects F Ω (pos i a) (normalized F (vel (step.symm i) a)) (normalized F (vel i a)) := by
  refine ⟨_,patch_def (pos_mem ha i),?_,?_,?_⟩
  · rw [(level_deriv δ_box i _).fderiv,normalized,map_smul,smul_eq_mul]
    exact mul_pos (inv_pos.mpr (hF.pos (vel_ne _ _))) (incoming_sign ha i)
  · rw [(level_deriv δ_box i _).fderiv,normalized,map_smul,smul_eq_mul]
    exact mul_neg_of_pos_of_neg (inv_pos.mpr (hF.pos (vel_ne _ _))) (outgoing_sign ha i)
  · intro T hT
    rw [(level_deriv δ_box i _).fderiv] at hT
    rw [hF.momentum_unit (vel_ne _ _),hF.momentum_unit (vel_ne _ _),he a ha,he a ha]
    obtain ⟨k,hk⟩ := jump_normal ha i
    apply sub_eq_zero.mp
    change jump i a T = 0
    rw [hk,smul_apply,hT,smul_zero]

theorem square_polygon (hF : SmoothNorm F) (he : MatchesSquare F) {a : Param}
    (ha : a ∈ ConvexDraft.square) : Polygon F Ω 9 (flight F travel a) := by
  have hb (j : Idx) := patch_boundary (pos_mem ha j)
  have ho := table_convex.1.2.2.1
  have hc := table_convex.2
  have href := reflects hF he ha
  have hcl := closes ha
  refine ⟨by decide,rfl,?_,?_⟩
  · intro i hi hi' h
    have hne : ix i ≠ 0 := by
      intro e
      have hval := congrArg Fin.val e
      change i % 9 = 0 at hval
      rw [Nat.mod_eq_of_lt hi'] at hval
      omega
    change pos (ix i) a = pos 0 a at h
    exact disjoint_left.mp (disjoint_patches hne) (pos_mem ha (ix i)) (by rw [h]; exact pos_mem ha 0)
  · intro i _
    let j : Idx := ix i
    have hj : ix (i+1) = step j := ix_succ i
    obtain ⟨g,hg,-,hout,-⟩ := href j
    have r := href (step j)
    rw [Equiv.symm_apply_apply] at r
    obtain ⟨t,ht,ht'⟩ := hcl j
    obtain ⟨s,hs,hs'⟩ := hF.flight_time (vel_ne j a) ht
      (show point travel (step j) a - point travel j a = _ from ht')
    unfold flight
    rw [hj]
    refine ⟨⟨hb j,hF.unit (vel_ne j a),g,hg,hout⟩, ?_,hF.unit (vel_ne _ _),r⟩
    change FirstFlight Ω (point travel j a) (normalized F (vel j a)) (point travel (step j) a)
    rw [hs']
    exact convex_firstFlight ho hc hg hout hs (hs' ▸ hb (step j))

end MinkowskiBilliard.Nine.Wide
