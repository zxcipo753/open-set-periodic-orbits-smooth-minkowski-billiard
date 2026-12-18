module

public import MinkowskiBilliardLean.V4.Odd4n3.OddPolynomials
public import Mathlib.Analysis.InnerProductSpace.LinearMap

/-! Local momentum covectors and action of the moving polygon. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff
namespace MinkowskiBilliard

namespace V4.Many4n3
open Real Size
variable [sz : Size]

abbrev Cov := V 2 →L[ℝ] ℝ

def vector (t z : ℝ) (j : Idx) : V 2 :=
  (c^2*(1+R+S R t z j)) • v j + (b*c*T R t z j) • Jv j

def p (t z : ℝ) (j : Idx) : Cov := innerSL ℝ (vector t z j)

def parabola (j : Idx) (U : ℝ) :=
  (c*(1+2*R*U*(1-U))) • e j + (b*(1-2*U)) • w j

theorem out_frame (t z : ℝ) (j : Idx) :
    vector t z j = (c^3*outE R t z j) • e j + (b*c^2*outW R t z j) • w j := by
  have h : c^3*outE R t z j = c^2*(1+R+S R t z j)*c + b*c*T R t z j*(-b) := by
    unfold outE
    linear_combination -c*T R t z j*ratio
  rw [h]
  unfold vector v Jv outW
  module

theorem in_frame (t z : ℝ) (j : Idx) :
    vector t z j = (c^3*inE R t z j) • e (step j) + (b*c^2*inW R t z j) • w (step j) := by
  have h : c^3*inE R t z j = c^2*(1+R+S R t z j)*c + b*c*T R t z j*b := by
    unfold inE
    linear_combination c*T R t z j*ratio
  rw [h, vector, v_in, Jv_in]
  unfold inW
  module

theorem flat (t z : ℝ) (j : Idx) (h₀ : j ≠ 0) (hₘ : j ≠ mid) :
    p t z (step.symm j) (e j) = p t z j (e j) := by
  unfold p
  rw [in_frame, out_frame t z j, Equiv.apply_symm_apply, raw_flat R t z j h₀ hₘ]
  simp only [innerSL_apply_apply, inner_add_left, real_inner_smul_left, we, mul_zero, add_zero]

theorem parabola_eq (j : Idx) (U : ℝ) :
    (c^3*pe R U) • e j + (b*c^2*pw R U) • w j = parabola j U := by
  have h : c^3*pe R U = c*(1+2*R*U*(1-U)) := by
    unfold pe
    linear_combination c*(1+2*R*U*(1-U))*scale
  have h' : b*c^2*pw R U = b*(1-2*U) := by
    unfold pw
    linear_combination b*(1-2*U)*scale
  rw [h, h']
  rfl

theorem endpoints (t z : ℝ) :
    vector t z 0 = parabola 0 t ∧ vector t z lastA = parabola mid (1+t) ∧
    vector t z mid = parabola mid (-z) ∧ vector t z lastB = parabola 0 (1+z) := by
  obtain ⟨⟨h₁,h₂⟩,⟨h₃,h₄⟩,⟨hₘ,h₆⟩,h₇,h₈⟩ := raw_endpoints R t z
  refine ⟨?_,?_,?_,?_⟩
  · rw [out_frame,h₁,h₂,parabola_eq]
  · rw [in_frame,h₃,h₄,parabola_eq,step_A]
  · rw [out_frame,hₘ,h₆,parabola_eq]
  · rw [in_frame,h₇,h₈,parabola_eq,step_B]

def D (j : Idx) (σ U : ℝ) : V 2 :=
  (2*c*R*σ*(U-1)) • e j + (-2*b) • w j

theorem jumps (t z : ℝ) :
    vector t z lastB - vector t z 0 = (1+z-t) • D 0 (-1) (1+z+t) ∧
    vector t z lastA - vector t z mid = (1+z+t) • D mid 1 (1+z-t) := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := endpoints t z
  rw [h₁,h₂,h₃,h₄]
  unfold parabola D
  constructor <;> module

def shift (j : Idx) (σ U : ℝ) : V 2 :=
  (2*c*σ*slope (weight R) U) • e j +
  (2*b*((U-1)*slope (weight R) U - gain (weight R) U)) • w j

theorem support (j : Idx) (σ U : ℝ) (hσ : σ^2 = 1) :
    inner ℝ (D j σ U) (shift j σ U) = 4*b^2*gain (weight R) U := by
  rw [D,shift,frame]
  linear_combination
    4*σ^2*(U-1)*slope (weight R) U*ratio + 4*b^2*(U-1)*slope (weight R) U*hσ

def move (t z : ℝ) (ξ : Idx → ℝ) (j : Idx) : V 2 :=
  if j = 0 then shift 0 (-1) (1+z+t) else
  if j = mid then shift mid 1 (1+z-t) else ξ j • e j

def X (t z : ℝ) (ξ : Idx → ℝ) (j : Idx) := q j + move t z ξ j

theorem reference (t z : ℝ) :
    action step (p t z) q = (count : ℝ) - 4*b^2*((1+z-t)*gain (weight R) (1+z+t) +
      (1+z+t)*gain (weight R) (1+z-t)) := by
  have he (i : Idx) : p t z i (q (step i) - q i) = 1 + c^2*S R t z i := by
    rw [chord, p, innerSL_apply_apply, vector, inner_add_left, real_inner_smul_left,
      real_inner_smul_left, vv, Jvv]
    linarith [scale]
  unfold action
  simp_rw [he]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, S_sum]
  have h : ∑ _i : Idx, (1:ℝ) = (count : ℝ) := by simp [Idx]
  rw [h]
  linear_combination
    -4*((1+z-t)*gain (weight R) (1+z+t) + (1+z+t)*gain (weight R) (1+z-t))*ratio

theorem polygon_action (t z : ℝ) (ξ : Idx → ℝ) : action step (p t z) (X t z ξ) = (count : ℝ) := by
  let δ := fun i => (p t z (step.symm i) - p t z i) (X t z ξ i - q i)
  have hmove (i : Idx) : X t z ξ i - q i = move t z ξ i := by simp [X]
  have h₀ : δ 0 = (1+z-t)*(4*b^2*gain (weight R) (1+z+t)) := by
    unfold δ
    rw [hmove,move,ite_eq_left rfl,prev_zero, p,p,sub_apply,
      innerSL_apply_apply,innerSL_apply_apply, ← inner_sub_left, (jumps t z).1,
      real_inner_smul_left,support _ _ _ (by norm_num)]
  have hₘ : δ mid = (1+z+t)*(4*b^2*gain (weight R) (1+z-t)) := by
    unfold δ
    rw [hmove, move, ite_eq_right mid_ne, ite_eq_left rfl,prev_mid,
      p,p,sub_apply,innerSL_apply_apply,innerSL_apply_apply, ← inner_sub_left, (jumps t z).2,
      real_inner_smul_left,support _ _ _ (by norm_num)]
  have he : ∑ i, δ i = δ 0 + δ mid := by
    have h : ∑ i, δ i = ∑ i ∈ ({0,mid} : Finset Idx), δ i := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro i _ hi
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
      unfold δ
      rw [hmove, move, ite_eq_right hi.1, ite_eq_right hi.2, sub_apply, map_smul, map_smul,
        flat t z i hi.1 hi.2, sub_self]
    rw [h, Finset.sum_pair (Ne.symm mid_ne)]
  rw [action_shift step _ q, reference, he, h₀, hₘ]
  ring

end V4.Many4n3
end MinkowskiBilliard
