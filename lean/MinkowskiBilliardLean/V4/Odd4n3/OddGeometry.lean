module

public import MinkowskiBilliardLean.Action
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Positivity

/-! The regular reference polygon and its two moving orthonormal frames. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff
namespace MinkowskiBilliard

namespace V4.Many4n3
open Real

/-- Half-block parameter. Every choice n ≥ 2 defines a separate polygon. -/
class Size where
  n : ℕ
  large : 2 ≤ n

open Size
variable [sz : Size]

abbrev count := 4*n+3
abbrev Idx := Fin count
def step : Equiv.Perm Idx := Equiv.addRight 1

theorem n_large : 2 ≤ n := sz.large
theorem n_real : (2:ℝ) ≤ n := by exact_mod_cast n_large
theorem count_large : 11 ≤ count := by unfold count; have := n_large; omega
theorem count_pos : (0:ℝ) < count := by exact_mod_cast (by have := count_large; omega : 0 < count)

def cut := 2*n+1
def mid : Idx := ⟨cut,by unfold cut count; have := n_large; omega⟩
def lastA : Idx := ⟨2*n,by unfold count; omega⟩
def lastB : Idx := ⟨4*n+2,by unfold count; omega⟩

@[simp] theorem val_mid : mid.val = cut := rfl
@[simp] theorem val_A : lastA.val = 2*n := rfl
@[simp] theorem val_B : lastB.val = 4*n+2 := rfl
@[simp] theorem mid_ne : mid ≠ 0 := by intro h; have hh := congrArg Fin.val h; simp [cut] at hh

theorem step_val (j : Idx) : (step j).val = (j.val+1)%count := by
  change (j.val+(1:Idx).val)%count = _
  rw [show (1:Idx).val = 1 from Nat.mod_eq_of_lt (by have := count_large; omega : 1 < count)]

theorem step_inc (j : Idx) (h : j.val + 1 < count) : (step j).val = j.val + 1 := by
  rw [step_val,Nat.mod_eq_of_lt h]

@[simp] theorem step_B : step lastB = 0 := by
  ext
  rw [step_val,val_B,Fin.val_zero]
  exact Nat.mod_self count

@[simp] theorem step_A : step lastA = mid := by
  ext
  rw [step_inc lastA (by rw [val_A]; unfold count; have := n_large; omega)]
  rfl

@[simp] theorem prev_zero : step.symm 0 = lastB := step.symm_apply_eq.mpr step_B.symm
@[simp] theorem prev_mid : step.symm mid = lastA := step.symm_apply_eq.mpr step_A.symm

theorem prev_val (i : Idx) (h : i ≠ 0) : (step.symm i).val + 1 = i.val := by
  have hi : (step.symm i).val + 1 < count := by
    by_contra! hn
    have hh : step.symm i = lastB := by
      ext
      rw [val_B]
      have := (step.symm i).isLt
      unfold count at *
      omega
    exact h ((step.symm_apply_eq.mp hh).trans step_B)
  rw [← step_inc _ hi,Equiv.apply_symm_apply]

def α : ℝ := π / count
def b : ℝ := sin α
def c : ℝ := cos α
def R : ℝ := (b/c)^2

theorem α_pos : 0 < α := div_pos pi_pos count_pos

theorem α_small : α < π / 6 :=
  div_lt_div_of_pos_left pi_pos (by norm_num) (by exact_mod_cast (by have := count_large; omega : 6 < count))

theorem b_pos : 0 < b :=
  sin_pos_of_pos_of_lt_pi α_pos (by linarith [α_small,pi_pos])

theorem b_small : b < 1/2 := by
  rw [← sin_pi_div_six]
  exact sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [α_pos,pi_pos]) (by linarith [pi_pos]) α_small

theorem c_pos : 0 < c :=
  cos_pos_of_mem_Ioo (by constructor <;> linarith [pi_pos,α_pos,α_small])

theorem unit : b^2 + c^2 = 1 := sin_sq_add_cos_sq α

theorem ratio : c^2 * R = b^2 := by
  have hc := c_pos.ne'
  unfold R
  field_simp

theorem scale : c^2 * (1+R) = 1 := by linarith [unit, ratio]

theorem ratio_small : R < 1/3 := by
  have h : b^2 < 1/4 := by nlinarith [b_pos,b_small]
  apply lt_of_mul_lt_mul_left _ (sq_nonneg c)
  rw [ratio]
  linarith [unit]

def e (j : Idx) : V 2 := !₂[cos (2*j.val*α), sin (2*j.val*α)]
def w (j : Idx) : V 2 := !₂[-sin (2*j.val*α), cos (2*j.val*α)]
def q (j : Idx) : V 2 := (-(1/(2*b))) • w j
def v (j : Idx) : V 2 := c • e j + b • w j
def Jv (j : Idx) : V 2 := (-b) • e j + c • w j

theorem e_step (j : Idx) : e (step j) = (2*c^2-1) • e j + (2*b*c) • w j := by
  have h : e (step j) = !₂[cos (2*j.val*α + 2*α), sin (2*j.val*α + 2*α)] := by
    by_cases hj : j = lastB
    · subst j
      have ha : 2*(lastB.val:ℝ)*α + 2*α = 2*π := by
        have hcount : (lastB.val:ℝ) + 1 = count := by
          exact_mod_cast (show lastB.val + 1 = count from rfl)
        rw [show 2*(lastB.val:ℝ)*α+2*α = 2*((lastB.val:ℝ)+1)*α by ring,hcount,α]
        have := count_pos.ne'
        field_simp
      rw [ha,step_B]
      simp [e,cos_two_pi,sin_two_pi]
    · have he : (step j).val = j.val + 1 := by
        apply step_inc
        have hh : j.val ≠ 4*n+2 := fun eq => hj (Fin.ext eq)
        have := j.isLt
        unfold count at *
        omega
      unfold e
      rw [he, Nat.cast_add, Nat.cast_one, show 2*((j.val:ℝ)+1)*α = 2*j.val*α + 2*α by ring]
  rw [h]
  ext i
  fin_cases i <;> simp [e,w,cos_add,sin_add,cos_two_mul,sin_two_mul,c,b] <;> ring

theorem w_step (j : Idx) : w (step j) = (2*c^2-1) • w j - (2*b*c) • e j := by
  have h := e_step j
  have h₁ := congrArg (fun x : V 2 => x 0) h
  have h₂ := congrArg (fun x : V 2 => x 1) h
  ext i
  fin_cases i
  · simpa [e,w,sub_eq_add_neg,add_comm] using congrArg Neg.neg h₂
  · simpa [e,w,sub_eq_add_neg] using h₁

theorem chord (j : Idx) : q (step j) - q j = v j := by
  have hb := b_pos.ne'
  have h : 2*c^2-1 = 1-2*b^2 := by linarith [unit]
  unfold q v
  rw [w_step,h,smul_sub,smul_smul,smul_smul]
  rw [show -(1/(2*b)) * (2*b*c) = -c by field_simp]
  rw [show -(1/(2*b)) * (1-2*b^2) = -(1/(2*b)) + b by field_simp; ring]
  module

theorem v_in (j : Idx) : v j = c • e (step j) - b • w (step j) := by
  rw [e_step, w_step, smul_add, smul_sub, smul_smul, smul_smul, smul_smul, smul_smul]
  rw [show b*(2*b*c) = c - c*(2*c^2-1) by linear_combination 2*c*unit]
  unfold v
  module

theorem Jv_in (j : Idx) : Jv j = b • e (step j) + c • w (step j) := by
  rw [e_step, w_step, smul_add, smul_sub, smul_smul, smul_smul, smul_smul, smul_smul]
  rw [show b*(2*b*c) = c - c*(2*c^2-1) by linear_combination 2*c*unit]
  unfold Jv
  module

@[simp] theorem ee (j : Idx) : inner ℝ (e j) (e j) = 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp [e]

@[simp] theorem ww (j : Idx) : inner ℝ (w j) (w j) = 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp [w]

@[simp] theorem ew (j : Idx) : inner ℝ (e j) (w j) = 0 := by
  simp [e,w, PiLp.inner_apply, Fin.sum_univ_two]
  ring

@[simp] theorem we (j : Idx) : inner ℝ (w j) (e j) = 0 := by rw [real_inner_comm, ew]

theorem frame (j : Idx) (a d x y : ℝ) :
    inner ℝ (a • e j + d • w j) (x • e j + y • w j) = a*x+d*y := by
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, inner_smul_right, ee, ww, ew, we]
  ring

@[simp] theorem vv (j : Idx) : inner ℝ (v j) (v j) = 1 := by
  rw [v,frame]
  nlinarith [unit]

@[simp] theorem Jvv (j : Idx) : inner ℝ (Jv j) (v j) = 0 := by
  rw [Jv,v,frame]
  ring

theorem departure (j : Idx) : inner ℝ (w j) (v j) = b := by
  rw [v, inner_add_right, inner_smul_right, inner_smul_right, we, ww]
  ring

theorem arrival (j : Idx) : inner ℝ (w (step j)) (v j) = -b := by
  rw [v_in]
  rw [inner_sub_right, inner_smul_right, inner_smul_right, we, ww]
  ring

theorem angle_separated {i j : Idx} (h : i ≠ j) :
    sin (2*i.val*α - 2*j.val*α) ≠ 0 := by
  rw [Ne, sin_eq_zero_iff]
  rintro ⟨k,hk⟩
  have he : (count:ℝ)*k = 2*i.val-2*j.val := by
    apply mul_right_cancel₀ pi_pos.ne'
    have hc : (count:ℝ)*α = π := mul_div_cancel₀ _ count_pos.ne'
    linear_combination (count:ℝ)*hk + (2*i.val-2*j.val)*hc
  have hi : (count:ℤ)*k = 2*(i.val:ℤ) - 2*(j.val:ℤ) := by exact_mod_cast he
  have hv : i.val ≠ j.val := fun hval => h (Fin.ext hval)
  have hu := i.isLt
  have hl := j.isLt
  have hp : (0:ℤ) ≤ count := by positivity
  have ho : k = -1 ∨ k = 0 ∨ k = 1 := by
    have h₁ : -2 < k := by
      by_contra! hh
      have := mul_le_mul_of_nonneg_left hh hp
      omega
    have h₂ : k < 2 := by
      by_contra! hh
      have := mul_le_mul_of_nonneg_left hh hp
      omega
    omega
  unfold count at *
  rcases ho with rfl|rfl|rfl <;> simp only [Nat.cast_add,Nat.cast_mul,
    Nat.cast_ofNat,mul_neg,mul_one,mul_zero] at hi <;> omega

def det (x y : V 2) : ℝ := x 0 * y 1 - x 1 * y 0

theorem v_det (i j : Idx) :
    det (v j) (v i) = sin (2*i.val*α-2*j.val*α) := by
  simp [det, v, e, w, sin_sub]
  linear_combination
    (sin (2*i.val*α)*cos (2*j.val*α)-cos (2*i.val*α)*sin (2*j.val*α))*unit

theorem v_separated {i j : Idx} (h : i ≠ j) (t : ℝ) : v i ≠ t • v j := by
  intro he
  apply angle_separated h
  rw [← v_det, he]
  simp [det]
  ring

theorem q_injective : Injective q := by
  intro i j he
  by_contra h
  have hw : w i = w j := by
    apply smul_right_injective (M := V 2) (show -(1/(2*b)) ≠ 0 by exact neg_ne_zero.mpr (div_ne_zero one_ne_zero (mul_ne_zero two_ne_zero b_pos.ne')))
    exact he
  have e₁ : det (w j) (w i) = sin (2*i.val*α-2*j.val*α) := by
    simp [w,det,sin_sub]
    ring
  apply angle_separated h
  rw [← e₁, hw]
  unfold det
  ring

end V4.Many4n3
end MinkowskiBilliard
