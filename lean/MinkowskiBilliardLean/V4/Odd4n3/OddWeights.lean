module

public import MinkowskiBilliardLean.V4.Odd4n3.OddGeometry
public import Mathlib.Algebra.Ring.GeomSum

/-! The alternating coefficients for both blocks of length 2n+1 and 2n. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff
namespace MinkowskiBilliard

namespace V4.Many4n3
open Real Size
variable [sz : Size]

def weight (r2 : ℝ) := (2*(n:ℝ)+1-r2)/2
def offset (r2 : ℝ) := -(1+r2)/(2*(n:ℝ))
def extra (r2 : ℝ) (i : ℕ) := if i = cut ∨ i = 4*n+2 then 0 else offset r2
def firstK (r2 : ℝ) (i : ℕ) := 1+(((-1:ℝ)^i-1)/2)*(r2/n)
def coeff (r2 : ℝ) (i : ℕ) := if i < cut then firstK r2 i else 1 + extra r2 i
def K (r2 : ℝ) (j : Idx) := coeff r2 j.val

def tau (r2 : ℝ) (j : Idx) :=
  if j.val < cut then (-1:ℝ)^j.val*(r2-j.val*(r2/n))
  else -((-1:ℝ)^j.val)*(r2+extra r2 j.val)

def eps (j : Idx) : ℝ := -((-1:ℝ)^j.val)
def u (t z : ℝ) (j : Idx) : ℝ := if j.val < cut then t else z

theorem n_pos : (0:ℝ) < n := by linarith [n_real]
theorem den_pos : (0:ℝ) < 2*(n:ℝ) := by linarith [n_real]
theorem cut_large : 5 ≤ cut := by have := n_large; unfold cut; omega
theorem end_large : cut+2 < 4*n+2 := by have := n_large; unfold cut; omega

@[simp] theorem pow_A : (-1:ℝ)^(2*n) = 1 := (even_two_mul n).neg_one_pow
@[simp] theorem pow_B : (-1:ℝ)^(4*n+2) = 1 := by
  rw [show 4*n+2 = 2*(2*n+1) by omega]
  exact (even_two_mul _).neg_one_pow
@[simp] theorem pow_cut : (-1:ℝ)^cut = -1 := by rw [cut,pow_succ,pow_A,one_mul]

theorem eps_sq (j : Idx) : eps j ^ 2 = 1 := by
  unfold eps
  rcases neg_one_pow_eq_or ℝ j.val with h|h <;> rw [h] <;> norm_num

theorem K_pos (j : Idx) : 0 < K R j := by
  have ho : -(1/2:ℝ) < offset R := by
    unfold offset
    rw [lt_div_iff₀ den_pos]
    linarith [n_real, ratio_small]
  unfold K coeff
  split
  · unfold firstK
    have hr : R/n < 1 := (div_lt_one n_pos).mpr (by linarith [n_real,ratio_small])
    rcases neg_one_pow_eq_or ℝ j.val with h|h <;> rw [h] <;> linarith
  · unfold extra; split <;> linarith

theorem prev_block (j : Idx) (h₀ : j ≠ 0) (hm : j ≠ mid) :
    (step.symm j).val < cut ↔ j.val < cut := by
  have hh : j.val ≠ cut := fun h => hm (Fin.ext h)
  have hp := prev_val j h₀
  omega

theorem prev_pow (j : Idx) (h₀ : j ≠ 0) :
    (-1:ℝ)^j.val = -((-1:ℝ)^(step.symm j).val) := by
  rw [← prev_val j h₀,pow_succ,mul_neg_one]

theorem tau_recurrence (r2 : ℝ) (j : Idx) (h₀ : j ≠ 0) (hm : j ≠ mid) :
    tau r2 j = K r2 (step.symm j) - K r2 j - tau r2 (step.symm j) := by
  have hp := prev_val j h₀
  have he := prev_pow j h₀
  unfold tau K coeff
  by_cases hj : j.val < cut
  · rw [ite_eq_left hj,ite_eq_left hj,ite_eq_left ((prev_block j h₀ hm).mpr hj),
      ite_eq_left ((prev_block j h₀ hm).mpr hj),firstK,firstK,← hp,pow_succ,Nat.cast_add,Nat.cast_one]
    ring
  · have hn := mt (prev_block j h₀ hm).mp hj
    rw [ite_eq_right hj,ite_eq_right hj,ite_eq_right hn,ite_eq_right hn]
    by_cases hx : extra r2 (step.symm j).val = extra r2 j.val
    · rw [he,hx]; ring
    have hj' : (-1:ℝ)^j.val = 1 := by
      have hi : j.val ≠ cut := fun h => hm (Fin.ext h)
      have ht := j.isLt
      unfold count at ht
      have hs : (step.symm j).val = cut ∨ j.val = 4*n+2 := by
        by_contra! ha
        simp only [extra,ite_eq_right (show ¬((step.symm j).val = cut ∨
          (step.symm j).val = 4*n+2) by omega),ite_eq_right (show ¬(j.val = cut ∨
          j.val = 4*n+2) by omega)] at hx
        exact hx trivial
      rcases hs with h|h
      · rw [← hp,h,pow_succ,pow_cut]; norm_num
      · rw [h,pow_B]
    rw [hj'] at he
    rw [hj',show (-1:ℝ)^(step.symm j).val = -1 by linarith]
    ring

theorem first_sum (r2 : ℝ) :
    ∑ i ∈ Finset.range cut, firstK r2 i = 2*weight r2 := by
  have h := geom_sum_mul (-1:ℝ) cut
  rw [pow_cut] at h
  have he : (∑ i ∈ Finset.range cut, (-1:ℝ)^i) = 1 := by linarith
  simp only [firstK,Finset.sum_add_distrib,← Finset.sum_mul,← Finset.sum_div,
    Finset.sum_sub_distrib,he,Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  unfold weight cut
  push_cast
  have := n_pos.ne'
  field_simp
  ring

theorem second_sum (r2 : ℝ) :
    ∑ i ∈ Finset.range (2*n+2), (1 + extra r2 (cut+i)) = 2*weight r2 := by
  have hh : 2*n+2 = 2*n+1+1 := by omega
  rw [hh,Finset.sum_range_succ,Finset.sum_range_succ']
  have he : ∑ i ∈ Finset.range (2*n), (1 + extra r2 (cut+(i+1))) =
      ∑ _i ∈ Finset.range (2*n), (1 + offset r2) := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mem_range] at hi
    unfold extra
    rw [ite_eq_right (by unfold cut; omega : ¬(cut+(i+1) = cut ∨ cut+(i+1) = 4*n+2))]
  rw [he,Finset.sum_const,Finset.card_range,nsmul_eq_mul,
    show cut + (2*n+1) = 4*n+2 by unfold cut; omega,Nat.add_zero]
  simp only [extra,or_true,true_or,ite_true,offset,weight]
  push_cast
  rw [mul_add, mul_div_cancel₀ _ den_pos.ne']
  ring

end V4.Many4n3
end MinkowskiBilliard
