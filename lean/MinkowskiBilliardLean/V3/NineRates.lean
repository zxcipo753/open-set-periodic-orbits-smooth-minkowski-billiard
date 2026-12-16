module

public import MinkowskiBilliardLean.V3.NineEstimates

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff
namespace MinkowskiBilliard.Nine.Wide

def H₁ (s : ℝ) := weight R / 3 * (4*s^3)
def H₂ (s : ℝ) := -(weight R / 3) * (12*s^2 + 4*s^3)
def H (j : Idx) (s : ℝ) := (![0,H₁ s,H₁ s,0,0,0,H₂ s,H₂ s,0] : Idx → ℝ) j
def H₁' (s : ℝ) := weight R / 3 * (12*s^2)
def H₂' (s : ℝ) := -(weight R / 3) * (24*s + 12*s^2)
def H' (j : Idx) (s : ℝ) := (![0,H₁' s,H₁' s,0,0,0,H₂' s,H₂' s,0] : Idx → ℝ) j
def L (j : Idx) (s : ℝ) := -(2*K R j)*s + H j s
def B (j : Idx) (s : ℝ) := (1+R)*eps j + 2*tau R j*s + signC j*H j s
def L' (j : Idx) (s : ℝ) := -(2*K R j) + H' j s
def B' (j : Idx) (s : ℝ) := 2*tau R j + signC j*H' j s

theorem C_rate (i : Idx) (s : ℝ) : HasDerivAt (fun x => C R x x i) (H i s) s := by
  have ht := hasDerivAt_id' s
  have h₁ : HasDerivAt (C₁ R) (H₁ s) s := by
    convert ((ht.fun_pow 4).const_mul (weight R)).div_const 3 using 1
    · rfl
    norm_num [H₁]
    ring
  have h₂ : HasDerivAt (C₂ R) (H₂ s) s := by
    convert ((((ht.fun_pow 3).const_mul 4).add (ht.fun_pow 4)).const_mul (-weight R)).div_const 3 using 1
    · rfl
    norm_num [H₂]
    ring
  fin_cases i <;> first | exact h₁ | exact h₂ | exact hasDerivAt_const s (0:ℝ)

theorem H_rate (i : Idx) (s : ℝ) : HasDerivAt (H i) (H' i s) s := by
  have ht := hasDerivAt_id' s
  have h₁ : HasDerivAt H₁ (H₁' s) s := by
    convert ((ht.fun_pow 3).const_mul 4).const_mul (weight R / 3) using 1
    · rfl
    norm_num [H₁']
    left
    ring
  have h₂ : HasDerivAt H₂ (H₂' s) s := by
    convert (((ht.fun_pow 2).const_mul 12).add ((ht.fun_pow 3).const_mul 4)).const_mul
      (-(weight R / 3)) using 1
    · rfl
    norm_num [H₂']
    left
    ring
  fin_cases i <;> first | exact h₁ | exact h₂ | exact hasDerivAt_const s (0:ℝ)

theorem L_rate (i : Idx) (s : ℝ) : HasDerivAt (L i) (L' i s) s := by
  simpa only [L,L',mul_one] using! ((hasDerivAt_id' s).const_mul (-(2*K R i))).add (H_rate i s)

theorem B_rate (i : Idx) (s : ℝ) : HasDerivAt (B i) (B' i s) s := by
  simpa [B,B'] using! (((hasDerivAt_id' s).const_mul (2*tau R i)).const_add
    ((1+R)*eps i)).add ((H_rate i s).const_mul (signC i))

theorem M_formula (j : Idx) (s : ℝ) : M j s =
    innerSL ℝ ((2*b^2*L j s) • v j + (2*b*c*B j s) • Jv j) := by
  have ht := hasDerivAt_id' s
  have hS : HasDerivAt (fun x => S R x x j) (2*R*L j s) s := by
    unfold S
    simp_rw [diag_u]
    convert ((ht.fun_pow 2).const_mul (-2*R*K R j)).add
      ((C_rate j s).const_mul (2*R)) using 1
    norm_num [L]
    ring
  have hT : HasDerivAt (fun x => T R x x j) (2*B j s) s := by
    unfold T
    simp_rw [diag_u]
    convert ((ht.const_mul (2*(1+R)*eps j)).add
      ((ht.fun_pow 2).const_mul (2*tau R j))).add ((C_rate j s).const_mul (2*signC j)) using 1
    norm_num [B]
    ring
  have hV : HasDerivAt (fun x => vector x x j)
      ((2*b^2*L j s) • v j + (2*b*c*B j s) • Jv j) s := by
    rw [show 2*b^2*L j s = c^2*(2*R*L j s) by linear_combination -2*L j s*ratio,
      show 2*b*c*B j s = b*c*(2*B j s) by ring]
    exact (((hS.const_add (1+R)).const_mul (c^2)).smul_const (v j)).add
      ((hT.const_mul (b*c)).smul_const (Jv j))
  let D : V 2 →L[ℝ] Cov := innerSL ℝ
  exact (D.hasFDerivAt.comp_hasDerivAt s hV).deriv

theorem Mv (j : Idx) (s : ℝ) : M j s (v j) = 2*b^2*L j s := by
  simp only [M_formula,innerSL_apply_apply,inner_add_left,real_inner_smul_left,Jvv,vv,mul_one,mul_zero,add_zero]

theorem MJ (j : Idx) (s : ℝ) : M j s (Jv j) = 2*b*c*B j s := by
  simp only [M_formula,innerSL_apply_apply,inner_add_left,real_inner_smul_left,mul_one,mul_zero,zero_add,
    show inner ℝ (v j) (Jv j) = 0 by rw [real_inner_comm,Jvv],JvJv]

theorem Me (j : Idx) (s : ℝ) : M j s (e j) = 2*b^2*(c*(L j s - B j s)) := by
  simp only [M_formula,v,Jv,innerSL_apply_apply,inner_add_left,real_inner_smul_left,ee,we]
  ring

theorem Mw (j : Idx) (s : ℝ) : M j s (w j) = 2*b*(b^2*L j s + c^2*B j s) := by
  simp only [M_formula,v,Jv,innerSL_apply_apply,inner_add_left,real_inner_smul_left,ew,ww]
  ring

theorem Me_in (j : Idx) (s : ℝ) :
    M j s (e (step j)) = 2*b^2*(c*(L j s + B j s)) := by
  rw [M_formula, v_in, Jv_in]
  simp only [innerSL_apply_apply,inner_add_left,inner_sub_left,real_inner_smul_left,ee,we]
  ring

theorem Mw_in (j : Idx) (s : ℝ) :
    M j s (w (step j)) = 2*b*(-b^2*L j s + c^2*B j s) := by
  rw [M_formula, v_in, Jv_in]
  simp only [innerSL_apply_apply,inner_add_left,inner_sub_left,real_inner_smul_left,ew,ww]
  ring

theorem M_flat (j : Idx) (hj : j ≠ 0 ∧ j ≠ 5) (s : ℝ) :
    M (step.symm j) s (e j) = M j s (e j) := by
  have d (i : Idx) : HasDerivAt (fun t => arc i t (e j)) (M i s (e j)) s := by
    simpa [M] using! ((arc_smooth i).differentiable (by simp) s).hasDerivAt.clm_apply
      (hasDerivAt_const s (e j))
  have he : (fun t => arc (step.symm j) t (e j)) = fun t => arc j t (e j) :=
    funext fun t => flat t t j hj.1 hj.2
  exact ((he ▸ d (step.symm j)) : HasDerivAt (fun t => arc j t (e j))
    (M (step.symm j) s (e j)) s).unique (d j)

end MinkowskiBilliard.Nine.Wide
