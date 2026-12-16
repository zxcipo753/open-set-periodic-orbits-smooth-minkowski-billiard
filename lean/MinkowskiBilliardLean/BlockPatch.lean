module

public import MinkowskiBilliardLean.QuarticJet

/-! Strict curvature and the two-jet of the polynomial patches in every dimension. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff
namespace MinkowskiBilliard

namespace Blocks

open Rank
variable [rk : Rank]


abbrev Tuple := K → ℝ
abbrev Param := J → ℝ

def norm2 (u : Tuple) := ∑ i, (u i)^2
def cubic (b : Node) (u : Tuple) := ∑ i, (if active b i then (-4/3:ℝ) else 0)*(u i)^3
def fourth (b : Node) (u : Tuple) := ∑ i, (sign (active b i)/3)*(u i)^4
def weight (b : Node) (u : Tuple) := cubic b u + fourth b u

def vector (a : Edge) (u : Tuple) : E :=
  velocity a + (2:ℝ) • transverse a u + (norm2 u/2) • acc a + weight a.1 u • corr a

def patch (a : Edge) (u : Tuple) : E →L[ℝ] ℝ := innerSL ℝ (vector a u)

theorem patch_smooth (a : Edge) : ContDiff ℝ ∞ (patch a) := by
  have ht : ContDiff ℝ ∞ (transverse a) := (transverse a).contDiff
  have hs : ContDiff ℝ ∞ norm2 := by unfold norm2; fun_prop
  have hg : ContDiff ℝ ∞ (weight a.1) := by unfold weight cubic fourth; fun_prop
  have hv : ContDiff ℝ ∞ (vector a) := by unfold vector; fun_prop
  exact (innerSL ℝ (E := E)).contDiff.comp hv

theorem norm2_pos {u : Tuple} (hu : u ≠ 0) : 0 < norm2 u := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hu
  exact Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨i,Finset.mem_univ _,sq_pos_of_ne_zero hi⟩

theorem norm2_scale (t : ℝ) (u : Tuple) : norm2 (t • u) = t^2 * norm2 u := by
  simp only [norm2,Finset.mul_sum,Pi.smul_apply,smul_eq_mul,mul_pow]

theorem weight_scale (b : Node) (t : ℝ) (u : Tuple) :
    weight b (t • u) = t^3*cubic b u + t^4*fourth b u := by
  simp only [weight,cubic,fourth,Finset.mul_sum,Pi.smul_apply,smul_eq_mul,mul_pow]
  congr 1 <;> apply Finset.sum_congr rfl <;> intros <;> ring

theorem patch_line (a : Edge) (u : Tuple) (y : E) (t : ℝ) :
    patch a (t • u) y = quartic (inner ℝ (velocity a) y) (2 * inner ℝ (transverse a u) y)
      ((norm2 u/2) * inner ℝ (acc a) y) (cubic a.1 u * inner ℝ (corr a) y)
      (fourth a.1 u * inner ℝ (corr a) y) t := by
  simp only [patch,innerSL_apply_apply,vector,map_smul,norm2_scale,weight_scale,inner_add_left,
    real_inner_smul_left,quartic]
  ring

theorem patch_first (a : Edge) (u : Tuple) (y : E) :
    fderiv ℝ (patch a) 0 u y = 2 * inner ℝ (transverse a u) y :=
  (covector_jet (patch_smooth a) (patch_line a u y)).1

theorem patch_second (a : Edge) (u : Tuple) :
    fderiv ℝ (fderiv ℝ (patch a)) 0 u u (velocity a) =
      norm2 u * inner ℝ (acc a) (velocity a) := by
  rw [(covector_jet (patch_smooth a) (patch_line a u (velocity a))).2]
  ring

theorem patch_dual (a : Edge) : Caps.Dual (velocity a) (patch a) := by
  refine ⟨by simp [Tuple,K],v_unit a,Eventually.of_forall fun _ => (patch_smooth a).contDiffAt,
    ?_,?_,?_,?_⟩
  · simp [patch,vector,norm2,weight,cubic,fourth,Shear.height]
  · intro u
    rw [patch_first,real_inner_comm,v_transverse,mul_zero]
  · intro y hy ht
    apply full_frame a y hy
    intro u
    have hh := ht u
    rw [patch_first] at hh
    exact (mul_eq_zero.mp hh).resolve_left two_ne_zero
  · intro u hu
    rw [patch_second]
    exact mul_neg_of_pos_of_neg (norm2_pos hu) (radial a)

end Blocks
end MinkowskiBilliard
