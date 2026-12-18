module

public import MinkowskiBilliardLean.V4.Odd4n3.OddCorrections

/-! Endpoint jets and the cancellation of all variable terms in the reference action. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff
namespace MinkowskiBilliard

namespace V4.Many4n3
open Real Size
variable [sz : Size]

theorem raw_endpoints (r2 t z : ℝ) :
    (outE r2 t z 0 = pe r2 t ∧ outW r2 t z 0 = pw r2 t) ∧
    (inE r2 t z lastA = pe r2 (1+t) ∧ inW r2 t z lastA = pw r2 (1+t)) ∧
    (outE r2 t z mid = pe r2 (-z) ∧ outW r2 t z mid = pw r2 (-z)) ∧
    (inE r2 t z lastB = pe r2 (1+z) ∧ inW r2 t z lastB = pw r2 (1+z)) := by
  have ha := n_large
  have hc := cut_large
  have hb := end_large
  have hA : 2*n + 1 = cut := rfl
  have h₀ : C r2 t z 0 = 0 := by
    simp only [C,bump,Fin.val_zero,(show 0 ≠ 2 by omega),(show 0 ≠ cut+2 by omega),
      (show 0+1 ≠ 2 by omega),(show 0+1 ≠ cut+2 by omega),ite_false,add_zero]
  have h₁ : C r2 t z lastA = 0 := by
    simp only [C,bump,val_A,(show 2*n ≠ 2 by omega),(show 2*n ≠ cut+2 by omega),
      (show 2*n+1 ≠ 2 by omega),(show 2*n+1 ≠ cut+2 by omega),ite_false,add_zero]
  have h₂ : C r2 t z mid = 0 := by
    simp only [C,bump,val_mid,(show cut ≠ 2 by omega),(show cut ≠ cut+2 by omega),
      (show cut+1 ≠ 2 by omega),(show cut+1 ≠ cut+2 by omega),ite_false,add_zero]
  have h₃ : C r2 t z lastB = 0 := by
    simp only [C,bump,val_B,(show 4*n+2 ≠ 2 by omega),(show 4*n+2 ≠ cut+2 by omega),
      (show 4*n+2+1 ≠ 2 by omega),(show 4*n+2+1 ≠ cut+2 by omega),ite_false,add_zero]
  have ht : tau r2 lastA = -r2 := by
    rw [tau,val_A,ite_eq_left (by omega : 2*n < cut),pow_A]
    push_cast
    have := n_pos.ne'
    field_simp
    ring
  simp only [inE,outE,inW,outW,S,T,h₀,h₁,h₂,h₃,ht,pe,pw]
  simp only [u,K,eps,tau,coeff,extra,firstK,val_A,val_B,val_mid,Fin.val_zero,pow_A,pow_B,
    pow_cut,(show 0 < cut by omega),(show 2*n < cut by omega),
    (show ¬4*n+2 < cut by omega),lt_self_iff_false,ite_false,or_true,true_or,ite_true,
    pow_zero,Nat.cast_zero]
  all_goals repeat' first | apply And.intro | ring

theorem weighted_sum (r2 t z : ℝ) :
    ∑ i, K r2 i * (u t z i)^2 = 2*weight r2*(t^2+z^2) := by
  let f := fun i : ℕ => coeff r2 i * (if i < cut then t else z)^2
  have h : ∑ i, K r2 i * (u t z i)^2 = ∑ i ∈ Finset.range count, f i :=
    Fin.sum_univ_eq_sum_range f count
  have h₁ : ∑ i ∈ Finset.range cut, f i = 2*weight r2*t^2 := by
    rw [← first_sum,Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hi => ?_
    simp [f,coeff,Finset.mem_range.mp hi]
  have h₂ : ∑ i ∈ Finset.range (2*n+2), f (cut+i) = 2*weight r2*z^2 := by
    rw [← second_sum,Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [f,coeff]
  rw [h,show count = cut + (2*n+2) by unfold count cut; omega,Finset.sum_range_add,h₁,h₂,mul_add]

def gain (a x : ℝ) := a/6*(x^3-3*x+2)
def slope (a x : ℝ) := a/2*(x^2-1)

omit sz in
theorem cubic_cancel (a t z : ℝ) :
    (1+z-t)*gain a (1+z+t) + (1+z+t)*gain a (1+z-t) =
      a*(t^2+z^2) + a/3*(4*z^3+z^4-t^4) := by
  unfold gain
  ring

theorem S_sum (r2 t z : ℝ) :
    ∑ i, S r2 t z i = -4*r2*((1+z-t)*gain (weight r2) (1+z+t) +
      (1+z+t)*gain (weight r2) (1+z-t)) := by
  rw [cubic_cancel]
  unfold S
  simp only [Finset.sum_add_distrib, mul_assoc (-2*r2),← Finset.mul_sum,
    weighted_sum,C_sum]
  unfold C₁ C₂
  ring

end V4.Many4n3
end MinkowskiBilliard
