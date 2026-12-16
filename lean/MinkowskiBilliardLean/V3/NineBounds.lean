module

public import MinkowskiBilliardLean.V3.NineRates

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff
namespace MinkowskiBilliard.Nine.Wide

theorem W3 : |weight R / 3| ≤ 0.814 := by
  rw [abs_div, abs_of_pos (by norm_num : (0:ℝ) < 3)]
  linarith [Wa]

theorem H_box {s : ℝ} (hs : |s| ≤ 0.021) :
    |H₁ s| ≤ 0.0044 ∧ |H₂ s| ≤ 0.0044 ∧ |H₁' s| ≤ 0.42 ∧ |H₂' s| ≤ 0.42 := by
  have h₂ := ma (ca (by norm_num : (0:ℝ) ≤ 12)) (pa hs 2)
  have h₃ := ma (ca (by norm_num : (0:ℝ) ≤ 4)) (pa hs 3)
  have h₄ := ma (ca (by norm_num : (0:ℝ) ≤ 24)) hs
  have hw : |-(weight R/3)| ≤ 0.814 := by rw [abs_neg]; exact W3
  exact ⟨(ma W3 h₃).trans (by norm_num), (ma hw (aa h₂ h₃)).trans (by norm_num),
    (ma W3 h₂).trans (by norm_num), (ma hw (aa h₄ h₂)).trans (by norm_num)⟩

theorem H_bounds (i : Idx) {s : ℝ} (hs : |s| ≤ 0.021) :
    |H i s| ≤ 0.0044 ∧ |H' i s| ≤ 0.42 := by
  obtain ⟨h,g,k,l⟩ := H_box hs
  fin_cases i <;> first | exact ⟨h,k⟩ | exact ⟨g,l⟩ | norm_num [H,H']

theorem L_box (i : Idx) {s : ℝ} (hs : |s| ≤ 0.021) : |L i s| ≤ 0.066 := by
  have hk : |-(2*K R i)| ≤ 2*1.44 := by
    rw [abs_neg]
    exact ma (ca (by norm_num)) (Ka i)
  exact (aa (ma hk hs) (H_bounds i hs).1).trans (by norm_num)

theorem L'_box (i : Idx) {s : ℝ} (hs : |s| ≤ 0.021) : L' i s ≤ -1.44 := by
  unfold L'
  linarith [(abs_le.mp (H_bounds i hs).2).2, (K_box i).1]

theorem B_box (i : Idx) {s : ℝ} (hs : |s| ≤ 0.021) :
    1.10 < |B i s| ∧ |B i s| < 1.17 := by
  have g := aa (ma (ma (ca (by norm_num : (0:ℝ) ≤ 2)) (tau_box i)) hs)
    (ma (sign_box i) (H_bounds i hs).1)
  have h : |(1+R)*eps i| = 1+R := by
    rw [abs_mul, eps_box, mul_one, abs_of_pos (by linarith [R_box.1] : 0 < 1+R)]
  unfold B
  rw [add_assoc]
  constructor
  · linarith [R_box.1, abs_sub_abs_le_abs_add (a := (1+R)*eps i)
      (b := 2*tau R i*s + signC i*H i s)]
  · exact (aa h.le g).trans_lt (by linarith [R_box.2])

theorem B'_box (i : Idx) {s : ℝ} (hs : |s| ≤ 0.021) : |B' i s| ≤ 1.56 :=
  (aa (ma (ca (by norm_num : (0:ℝ) ≤ 2)) (tau_box i))
    (ma (sign_box i) (H_bounds i hs).2)).trans (by norm_num)

theorem div_box (i : Idx) {s : ℝ} (hs : |s| ≤ 0.021) :
    0.97 < |c * (L i s - B i s)| := by
  have ht := abs_sub_le (B i s) (L i s) 0
  rw [sub_zero,sub_zero,abs_sub_comm (B i s)] at ht
  have h : 1.034 < |L i s - B i s| := by linarith [L_box i hs,(B_box i hs).1]
  rw [abs_mul,abs_of_pos c_pos]
  exact lt_trans (by norm_num : (0.97:ℝ) < 0.93969*1.034)
    (mul_lt_mul_of_pos_of_nonneg' c_box.1 h.le (by norm_num) c_pos.le)

theorem MJ_ne (i : Idx) {s : ℝ} (hs : |s| ≤ 0.021) : M i s (Jv i) ≠ 0 := by
  rw [MJ]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero b_pos.ne') c_pos.ne')
    (abs_pos.mp (by linarith [(B_box i hs).1]))

theorem tilt_eq (i : Idx) : tilt i = fun s => -(b/c * (L i s / B i s)) := by
  ext s
  rw [tilt, Mv, MJ]
  have hb := b_pos.ne'
  have hc := c_pos.ne'
  simp only [div_eq_mul_inv,mul_inv_rev,pow_two]
  field_simp

theorem tilt_box (i : Idx) {s : ℝ} (hs : |s| ≤ 0.021) : |tilt i s| < 0.023 := by
  have g := (B_box i hs).1
  rw [tilt_eq,abs_neg,abs_mul,abs_div,abs_div,abs_of_pos b_pos,abs_of_pos c_pos]
  have ht : b/c < 0.37 := (div_lt_iff₀ c_pos).mpr (by linarith [c_box.1,b_box.2])
  have he : |L i s| / |B i s| ≤ 0.06 := (div_le_iff₀ (by linarith)).mpr
    (by linarith [L_box i hs])
  exact (mul_le_mul ht.le he (by positivity) (by norm_num)).trans_lt (by norm_num)

theorem tilt_diff (i : Idx) {s : ℝ} (hs : |s| ≤ 0.021) : ContDiffAt ℝ ∞ (tilt i) s := by
  have hm := (M_smooth i).contDiffAt (x := s)
  exact ((hm.clm_apply contDiffAt_const).div (hm.clm_apply contDiffAt_const) (MJ_ne i hs)).neg

theorem tilt_pos_on (i : Idx) {s : ℝ} (hs : |s| ≤ 0.021) :
    0 < deriv (tilt i) s * M i s (Jv i) := by
  have hn : B i s ≠ 0 := abs_pos.mp (by linarith [(B_box i hs).1])
  have he := (((L_rate i s).fun_div (B_rate i s) hn).const_mul (b/c)).neg
  have hp : |L i s * B' i s / B i s| ≤ 0.1 := by
    rw [abs_div,div_le_iff₀ (abs_pos.mpr hn)]
    linarith [ma (L_box i hs) (B'_box i hs), (B_box i hs).1]
  have h : 0 < L i s * B' i s / B i s - L' i s := by
    linarith [(abs_le.mp hp).1, L'_box i hs]
  have heq : tilt i = -(fun y => b / c * (L i y / B i y)) := tilt_eq i
  rw [heq,he.deriv,MJ]
  convert mul_pos (mul_pos (show (0:ℝ) < 2 by norm_num) (pow_pos b_pos 2)) h using 1
  have hc := c_pos.ne'
  field_simp
  ring

theorem tilt_ne (i : Idx) {s : ℝ} (hs : |s| ≤ 0.021) : deriv (tilt i) s ≠ 0 :=
  left_ne_zero_of_mul (tilt_pos_on i hs).ne'

end MinkowskiBilliard.Nine.Wide
