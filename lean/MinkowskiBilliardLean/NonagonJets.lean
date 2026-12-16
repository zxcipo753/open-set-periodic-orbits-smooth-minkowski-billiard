module

public import MinkowskiBilliardLean.NonagonAction
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Add

/-! Dual arc jets and switch tangency in the nonagon. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff
namespace MinkowskiBilliard

namespace Nine
open Real

def arc (j : Idx) (s : ℝ) := p s s j
def M (j : Idx) := deriv (arc j)

theorem arc_single (j : Idx) (t z : ℝ) :
    p t z j = arc j (if j.val < 5 then t else z) := by
  unfold arc p vector S T
  fin_cases j <;> norm_num [u,C]

theorem diag_u (i : Idx) (s : ℝ) : u s s i = s := by fin_cases i <;> rfl

theorem correction (j : Idx) :
    ∃ f g : ℝ, ∀ s : ℝ, C R s s j = f*s^3 + g*s^4 := by
  fin_cases j
  · exact ⟨0,0,fun s => by norm_num [C]⟩
  · exact ⟨0,weight R/3,fun s => by norm_num [C,C₁]; ring⟩
  · exact ⟨0,weight R/3,fun s => by norm_num [C,C₁]; ring⟩
  · exact ⟨0,0,fun s => by norm_num [C]⟩
  · exact ⟨0,0,fun s => by norm_num [C]⟩
  · exact ⟨0,0,fun s => by norm_num [C]⟩
  · exact ⟨-4*weight R/3,-weight R/3,fun s => by norm_num [C,C₂]; ring⟩
  · exact ⟨-4*weight R/3,-weight R/3,fun s => by norm_num [C,C₂]; ring⟩
  · exact ⟨0,0,fun s => by norm_num [C]⟩

theorem arc_smooth (j : Idx) : ContDiff ℝ ∞ (arc j) := by
  obtain ⟨f,g,h⟩ := correction j
  let L : V 2 →L[ℝ] Cov := innerSL ℝ
  refine L.contDiff.comp (f := fun s => vector s s j) ?_
  unfold vector S T
  simp_rw [diag_u,h]
  fun_prop

theorem M_smooth (j : Idx) : ContDiff ℝ ∞ (M j) :=
  (contDiff_infty_iff_deriv.mp (arc_smooth j)).2

theorem arc_zero (j : Idx) : arc j 0 = innerSL ℝ (v j) := by
  obtain ⟨f,g,h⟩ := correction j
  simp [arc,p,vector,S,T,diag_u,h,scale]

theorem M_zero (j : Idx) : M j 0 = (2*b*c*(1+R)*eps j) • innerSL ℝ (Jv j) := by
  obtain ⟨f,g,h⟩ := correction j
  have hs := hasDerivAt_id' (0:ℝ)
  have hC : HasDerivAt (fun s => C R s s j) 0 0 := by
    simp_rw [h]
    simpa using! ((hs.fun_pow 3).const_mul f).add ((hs.fun_pow 4).const_mul g)
  have hS : HasDerivAt (fun s => S R s s j) 0 0 := by
    unfold S
    simp_rw [diag_u]
    simpa using! ((hs.fun_pow 2).const_mul (-2*R*K R j)).add (hC.const_mul (2*R))
  have hT : HasDerivAt (fun s => T R s s j) (2*(1+R)*eps j) 0 := by
    unfold T
    simp_rw [diag_u]
    simpa using! ((hs.const_mul (2*(1+R)*eps j)).add
      ((hs.fun_pow 2).const_mul (2*tau R j))).add (hC.const_mul (2*signC j))
  have hV : HasDerivAt (fun s => vector s s j) ((2*b*c*(1+R)*eps j) • Jv j) 0 := by
    have hh := ((((hS.const_add (1+R)).const_mul (c^2)).smul_const (v j))).add
      ((hT.const_mul (b*c)).smul_const (Jv j))
    simpa [vector, show b*c*(2*(1+R)*eps j) = 2*b*c*(1+R)*eps j by ring] using! hh
  let L : V 2 →L[ℝ] Cov := innerSL ℝ
  have ha : HasDerivAt (arc j) (L ((2*b*c*(1+R)*eps j) • Jv j)) 0 :=
    L.hasFDerivAt.comp_hasDerivAt 0 hV
  exact ha.deriv.trans (map_smul L _ _)

theorem eps_sq (j : Idx) : eps j ^ 2 = 1 := by fin_cases j <;> norm_num [eps]

theorem rate_ne (j : Idx) : 2*b*c*(1+R)*eps j ≠ 0 := by
  have hr : 0 ≤ R := sq_nonneg _
  have he : eps j ≠ 0 := by intro h; simpa [h] using eps_sq j
  have hb := b_pos
  have hc := c_pos
  exact mul_ne_zero (by positivity) he

theorem radial (j : Idx) (s : ℝ) : arc j s (v j) = 1+c^2*S R s s j := by
  rw [arc,p,innerSL_apply_apply,vector,inner_add_left,real_inner_smul_left,real_inner_smul_left,
    vv,Jvv]
  linarith [scale]

theorem curvature (j : Idx) :
    deriv (fun s => M j s (v j)) 0 = -4*b^2*K R j := by
  obtain ⟨f,g,h⟩ := correction j
  let k := -2*R*K R j
  let l := 2*R
  have he (s : ℝ) : M j s (v j) = c^2*(k*(2*s)+l*(f*(3*s^2)+g*(4*s^3))) := by
    have hd := ((arc_smooth j).differentiable (by simp) s).hasDerivAt.clm_apply
      (hasDerivAt_const s (v j))
    have hs := hasDerivAt_id' s
    have h₁ := ((((hs.fun_pow 2).const_mul k).add
      ((((hs.fun_pow 3).const_mul f).add ((hs.fun_pow 4).const_mul g)).const_mul l)).const_mul
        (c^2)).const_add 1
    have eq : (fun x => arc j x (v j)) =
        fun x => 1+c^2*(k*x^2+l*(f*x^3+g*x^4)) := by
      ext x
      rw [radial,S,diag_u,h]
    rw [eq] at hd
    simpa [M] using hd.unique h₁
  simp_rw [he]
  have hs := hasDerivAt_id' (0:ℝ)
  have hd := (((hs.const_mul 2).const_mul k).add
    (((((hs.fun_pow 2).const_mul 3).const_mul f).add
      (((hs.fun_pow 3).const_mul 4).const_mul g)).const_mul l)).const_mul (c^2)
  refine Eq.trans hd.deriv ?_
  unfold k l
  norm_num
  linear_combination 4*K R j*ratio

theorem curvature_neg (j : Idx) : deriv (fun s => M j s (v j)) 0 < 0 := by
  rw [curvature]
  exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by norm_num) (pow_pos b_pos _)) (K_pos j)

def dShift (j : Idx) (σ U : ℝ) :=
  (2*c*σ*(weight R*U)) • e j + (2*b*((U-1)*(weight R*U))) • w j

theorem shift_deriv (j : Idx) (σ U : ℝ) : HasDerivAt (shift j σ) (dShift j σ U) U := by
  have hu := hasDerivAt_id' U
  have hs : HasDerivAt (slope (weight R)) (weight R * U) U := by
    have hd := (((hu.fun_pow 2).sub_const 1).const_mul (weight R/2))
    convert hd using 1
    · rfl
    norm_num
    ring
  have hg : HasDerivAt (gain (weight R)) (slope (weight R) U) U := by
    have hd := ((((hu.fun_pow 3).sub (hu.const_mul 3)).add_const 2).const_mul (weight R/6))
    convert hd using 1
    · rfl
    norm_num [slope]
    ring
  have h₂ := (((hu.sub_const 1).mul hs).sub hg)
  simpa [shift,dShift] using! ((hs.const_mul (2*c*σ)).smul_const (e j)).add
    ((h₂.const_mul (2*b)).smul_const (w j))

theorem tangent (j : Idx) (σ U : ℝ) (hσ : σ^2 = 1) :
    inner ℝ (D j σ U) (dShift j σ U) = 0 := by
  rw [D,dShift,frame]
  linear_combination 4*σ^2*(U-1)*weight R*U*ratio + 4*b^2*(U-1)*weight R*U*hσ

end Nine
end MinkowskiBilliard
