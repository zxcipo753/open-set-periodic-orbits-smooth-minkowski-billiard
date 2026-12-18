module

public import MinkowskiBilliardLean.V4.Odd4n3.OddJets

/-! From covector derivatives to smooth oriented normals on all polygon_action arcs. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff
namespace MinkowskiBilliard

namespace V4.Many4n3
open Real Size
variable [sz : Size]

theorem JvJv (j : Idx) : inner ℝ (Jv j) (Jv j) = 1 := by
  rw [Jv,frame]
  nlinarith [unit]

theorem basis_ew (j : Idx) (y : V 2) :
    inner ℝ (e j) y • e j + inner ℝ (w j) y • w j = y := by
  ext i
  fin_cases i
  · simp [e,w, PiLp.inner_apply, Fin.sum_univ_two]
    linear_combination y 0 * (sin_sq_add_cos_sq (2*j.val*α))
  · simp [e,w, PiLp.inner_apply, Fin.sum_univ_two]
    linear_combination y 1 * (sin_sq_add_cos_sq (2*j.val*α))

theorem basis_v (j : Idx) (y : V 2) :
    inner ℝ (v j) y • v j + inner ℝ (Jv j) y • Jv j = y := by
  unfold v Jv
  simp only [inner_add_left,real_inner_smul_left]
  calc
    _ = (b^2+c^2) • (inner ℝ (e j) y • e j + inner ℝ (w j) y • w j) := by module
    _ = _ := by rw [unit,one_smul,basis_ew]

def ray (j : Idx) (s : ℝ) :=
  v j - (M j s (v j) / M j s (Jv j)) • Jv j

theorem M_Jv_ne (j : Idx) : M j 0 (Jv j) ≠ 0 := by
  rw [M_zero, smul_apply, innerSL_apply_apply, JvJv, smul_eq_mul,mul_one]
  exact rate_ne j

theorem M_v_zero (j : Idx) : M j 0 (v j) = 0 := by
  rw [M_zero,smul_apply,innerSL_apply_apply,Jvv,smul_zero]

theorem ray_zero (j : Idx) : ray j 0 = v j := by simp [ray,M_v_zero]

theorem ray_smooth (j : Idx) (s : ℝ) (h : M j s (Jv j) ≠ 0) :
    ContDiffAt ℝ ∞ (ray j) s := by
  have hm := (M_smooth j).contDiffAt (x := s)
  exact contDiffAt_const.sub (((hm.clm_apply contDiffAt_const).div
    (hm.clm_apply contDiffAt_const) h).smul contDiffAt_const)

theorem kernel_line (j : Idx) (s : ℝ) (h : M j s (Jv j) ≠ 0) (y : V 2) :
    M j s y = 0 ↔ ∃ t : ℝ, y = t • ray j s := by
  constructor
  · intro he
    have hy := congrArg (M j s) (basis_v j y)
    rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,he] at hy
    have hcoef : inner ℝ (Jv j) y = -(inner ℝ (v j) y * (M j s (v j) / M j s (Jv j))) := by
      rw [← mul_div_assoc, ← neg_div,eq_div_iff h]
      linarith
    refine ⟨inner ℝ (v j) y, ?_⟩
    have hb := basis_v j y
    rw [hcoef,neg_smul,← sub_eq_add_neg] at hb
    rw [ray,smul_sub,smul_smul,hb]
  · rintro ⟨t,rfl⟩
    rw [ray,map_smul,map_sub,map_smul,smul_eq_mul,smul_eq_mul,div_mul_cancel₀ _ h,sub_self,mul_zero]

theorem projective_normal (j : Idx) (s : ℝ) :
    inner ℝ (v j) (ray j s) = 1 := by
  rw [ray,inner_sub_right,inner_smul_right,real_inner_comm (Jv j),Jvv,vv,mul_zero,sub_zero]

theorem ray_ne (j : Idx) (s : ℝ) : ray j s ≠ 0 := by
  intro he
  have h := projective_normal j s
  rw [he,inner_zero_right] at h
  exact zero_ne_one h

theorem support_pos (j : Idx) : ∀ᶠ s in 𝓝 (0:ℝ), 0 < arc j s (ray j s) := by
  have hc := ((arc_smooth j).contDiffAt (x := 0)).clm_apply (ray_smooth j 0 (M_Jv_ne j))
  refine hc.continuousAt.eventually (lt_mem_nhds ?_)
  change 0 < arc j 0 (ray j 0)
  rw [arc_zero,ray_zero,innerSL_apply_apply,vv]
  norm_num

theorem rate_in (j : Idx) :
    M j 0 (e (step j)) = 2*b*c*(1+R)*eps j*b := by
  rw [M_zero,smul_apply,innerSL_apply_apply,Jv_in,inner_add_left,real_inner_smul_left,
    real_inner_smul_left,ee,we,mul_zero,mul_one,add_zero,smul_eq_mul]

theorem denominator (j : Idx) : M j 0 (e (step j)) ≠ 0 := by
  rw [rate_in]
  exact mul_ne_zero (rate_ne j) b_pos.ne'

end V4.Many4n3
end MinkowskiBilliard
