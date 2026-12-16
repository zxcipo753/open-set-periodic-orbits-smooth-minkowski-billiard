module

public import MinkowskiBilliardLean.NonagonReturn
public import MinkowskiBilliardLean.NormalCaps
public import MinkowskiBilliardLean.ConvexTargets

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff
namespace MinkowskiBilliard.Nine.Wide

open Real

theorem c_box : 0.93969 < c ∧ c < 0.939693 := by
  have hc : 4*c^3-3*c = 1/2 := by
    rw [c, ← cos_three_mul, α, show 3 * (π/9) = π/3 by ring, cos_pi_div_three]
  have h : 0.8 < c := by nlinarith [unit, b_pos, b_small, c_pos]
  constructor
  · by_contra! he
    nlinarith [mul_nonneg (sub_nonneg.mpr he)
      (show 0 ≤ 4*c^2+4*c*0.93969+4*0.93969^2-3 by nlinarith)]
  · by_contra! he
    nlinarith [mul_nonneg (sub_nonneg.mpr he)
      (show 0 ≤ 4*c^2+4*c*0.939693+4*0.939693^2-3 by nlinarith)]

theorem b_box : 0.342 < b ∧ b < 0.343 := by
  obtain ⟨h,g⟩ := c_box
  constructor <;> nlinarith [unit,b_pos]

theorem R_box : 0.132 < R ∧ R < 0.134 := by
  obtain ⟨h,g⟩ := c_box
  constructor
  · apply lt_of_mul_lt_mul_left _ (sq_nonneg c)
    rw [ratio]
    nlinarith [unit]
  · apply lt_of_mul_lt_mul_left _ (sq_nonneg c)
    rw [ratio]
    nlinarith [unit]

theorem W_box : 2.43 < weight R ∧ weight R < 2.44 := by
  unfold weight
  constructor <;> linarith [R_box.1, R_box.2]

theorem K_box (j : Idx) : 0.93 < K R j ∧ K R j ≤ 1.44 := by
  fin_cases j <;> norm_num [K] <;> constructor <;> linarith [R_box.1,R_box.2]

theorem tau_box (j : Idx) : |tau R j| ≤ 0.57 := by
  fin_cases j <;> norm_num [tau,abs_le] <;> constructor <;> linarith [R_box.1,R_box.2]

theorem sign_box (j : Idx) : |signC j| ≤ 1 := by
  fin_cases j <;> norm_num [signC]

theorem eps_box (j : Idx) : |eps j| = 1 := by fin_cases j <;> norm_num [eps]

theorem ma {x y a d : ℝ} (h : |x| ≤ a) (g : |y| ≤ d) : |x*y| ≤ a*d :=
  (abs_mul x y).le.trans (mul_le_mul h g (abs_nonneg _) ((abs_nonneg _).trans h))

theorem aa {x y a d : ℝ} (h : |x| ≤ a) (g : |y| ≤ d) : |x+y| ≤ a+d :=
  (abs_add_le _ _).trans (add_le_add h g)

theorem sa {x y a d : ℝ} (h : |x| ≤ a) (g : |y| ≤ d) : |x-y| ≤ a+d := by
  rw [sub_eq_add_neg]
  exact aa h (by rwa [abs_neg])

theorem pa {x a : ℝ} (h : |x| ≤ a) (n : ℕ) : |x^n| ≤ a^n := by
  rw [abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) h _

theorem ca {a : ℝ} (h : 0 ≤ a) : |a| ≤ a := (abs_of_nonneg h).le

theorem Wa : |weight R| ≤ 2.44 := (ca (show 0 ≤ weight R by linarith [W_box.1])).trans W_box.2.le
theorem ba : |b| ≤ 0.343 := (ca b_pos.le).trans b_box.2.le
theorem ca' : |c| ≤ 0.94 := (ca c_pos.le).trans (by linarith [c_box.2])

theorem Ka (i : Idx) : |K R i| ≤ 1.44 := (ca (K_pos i).le).trans (K_box i).2

theorem sq_param {a : Param} (ha : a ∈ ConvexDraft.square) :
    |a.1| < 0.02 ∧ |a.2| < 0.02 := by
  change a.1 ∈ Ioo _ _ ∧ a.2 ∈ Ioo _ _ at ha
  simpa only [mem_Ioo,abs_lt,show (0.02:ℝ) = 1/50 by norm_num] using ha

theorem sq_slot {a : Param} (ha : a ∈ ConvexDraft.square) (i : Idx) :
    |slot i a| < 0.02 := by
  unfold slot
  split
  · exact (sq_param ha).1
  · exact (sq_param ha).2

theorem sq_x {a : Param} (ha : a ∈ ConvexDraft.square) : |x a - 1| ≤ 0.04 := by
  obtain ⟨h,g⟩ := sq_param ha
  rw [x,show 1+a.2+a.1-1 = a.2+a.1 by ring]
  exact (aa g.le h.le).trans (by norm_num)

theorem sq_y {a : Param} (ha : a ∈ ConvexDraft.square) : |y a - 1| ≤ 0.04 := by
  obtain ⟨h,g⟩ := sq_param ha
  rw [y,show 1+a.2-a.1-1 = a.2-a.1 by ring]
  exact (sa g.le h.le).trans (by norm_num)

end MinkowskiBilliard.Nine.Wide
