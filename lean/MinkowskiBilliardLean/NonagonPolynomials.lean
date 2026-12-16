module

public import MinkowskiBilliardLean.NonagonGeometry

/-! Exact nonagon coefficients. The variable r2 denotes tan(π/9)².
S and T are the coefficients after clearing the common factor 1+r2. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff
namespace MinkowskiBilliard

namespace Nine
open Real

def weight (r2 : ℝ) := (5-r2)/2

def K (r2 : ℝ) : Idx → ℝ :=
  ![1, 1-r2/2, 1, 1-r2/2, 1, 1, (3-r2)/2, (3-r2)/2, 1]

def tau (r2 : ℝ) : Idx → ℝ :=
  ![r2, -r2/2, 0, r2/2, -r2, r2, -(1+r2)/2, (1+r2)/2, -r2]

def eps : Idx → ℝ := ![-1,1,-1,1,-1,1,-1,1,-1]
def u (t z : ℝ) : Idx → ℝ := ![t,t,t,t,t,z,z,z,z]
def C₁ (r2 t : ℝ) : ℝ := weight r2 * t^4 / 3
def C₂ (r2 z : ℝ) : ℝ := -weight r2 * (4*z^3 + z^4) / 3

def C (r2 t z : ℝ) : Idx → ℝ :=
  ![0,C₁ r2 t,C₁ r2 t,0,0,0,C₂ r2 z,C₂ r2 z,0]

def signC : Idx → ℝ := ![0,1,-1,0,0,0,1,-1,0]

def S (r2 t z : ℝ) (i : Idx) : ℝ := -2*r2*K r2 i*(u t z i)^2 + 2*r2*C r2 t z i
def T (r2 t z : ℝ) (i : Idx) : ℝ :=
  2*(1+r2)*eps i*u t z i + 2*tau r2 i*(u t z i)^2 + 2*signC i*C r2 t z i

def outE (r2 t z : ℝ) (i : Idx) := 1+r2+S r2 t z i-r2*T r2 t z i
def outW (r2 t z : ℝ) (i : Idx) := 1+r2+S r2 t z i+T r2 t z i
def inE (r2 t z : ℝ) (i : Idx) := 1+r2+S r2 t z i+r2*T r2 t z i
def inW (r2 t z : ℝ) (i : Idx) := -(1+r2)-S r2 t z i+T r2 t z i

def pe (r2 U : ℝ) := (1+r2)*(1+2*r2*U*(1-U))
def pw (r2 U : ℝ) := (1+r2)*(1-2*U)

theorem K_pos (j : Idx) : 0 < K R j := by
  have h := ratio_small
  fin_cases j <;> norm_num [K] <;> linarith

theorem predecessor (j : Idx) :
    step.symm j = (![8,0,1,2,3,4,5,6,7] : Idx → Idx) j := by
  fin_cases j <;> rfl

theorem tau_recurrence (r2 : ℝ) (j : Idx) (h₀ : j ≠ 0) (h₅ : j ≠ 5) :
    tau r2 j = K r2 (step.symm j) - K r2 j - tau r2 (step.symm j) := by
  fin_cases j <;> norm_num [predecessor,tau,K] at * <;> ring

theorem raw_flat (r2 t z : ℝ) (j : Idx) (h₀ : j ≠ 0) (h₅ : j ≠ 5) :
    inE r2 t z (step.symm j) = outE r2 t z j := by
  fin_cases j <;> norm_num [predecessor,inE,outE,S,T,C,u,K,tau,eps,signC] at * <;> ring

theorem raw_endpoints (r2 t z : ℝ) :
    (outE r2 t z 0 = pe r2 t ∧ outW r2 t z 0 = pw r2 t) ∧
    (inE r2 t z 4 = pe r2 (1+t) ∧ inW r2 t z 4 = pw r2 (1+t)) ∧
    (outE r2 t z 5 = pe r2 (-z) ∧ outW r2 t z 5 = pw r2 (-z)) ∧
    (inE r2 t z 8 = pe r2 (1+z) ∧ inW r2 t z 8 = pw r2 (1+z)) := by
  norm_num [inE,outE,inW,outW,S,T,C,u,K,tau,eps,signC,pe,pw]
  all_goals repeat' first | apply And.intro | ring

theorem raw_blocks (r2 t z : ℝ) :
    (S r2 t z 0 + S r2 t z 1 + S r2 t z 2 + S r2 t z 3 + S r2 t z 4 =
      4*r2*(-weight r2*t^2 + C₁ r2 t)) ∧
    (S r2 t z 5 + S r2 t z 6 + S r2 t z 7 + S r2 t z 8 =
      4*r2*(-weight r2*z^2 + C₂ r2 z)) := by
  constructor <;> norm_num [S,u,C,K,weight] <;> ring

def gain (a x : ℝ) := a/6*(x^3-3*x+2)
def slope (a x : ℝ) := a/2*(x^2-1)

theorem cubic_cancel (a t z : ℝ) :
    (1+z-t)*gain a (1+z+t) + (1+z+t)*gain a (1+z-t) =
      a*(t^2+z^2) + a/3*(4*z^3+z^4-t^4) := by
  unfold gain
  ring

theorem S_sum (r2 t z : ℝ) :
    ∑ i, S r2 t z i = -4*r2*((1+z-t)*gain (weight r2) (1+z+t) +
      (1+z+t)*gain (weight r2) (1+z-t)) := by
  rw [cubic_cancel]
  let s := S r2 t z
  have h : ∑ i, s i =
      (s 0 + s 1 + s 2 + s 3 + s 4) + (s 5 + s 6 + s 7 + s 8) := by
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
    change s 0 + (s 1 + (s 2 + (s 3 + (s 4 + (s 5 + (s 6 + (s 7 + s 8))))))) = _
    ring
  unfold s at h
  rw [h, (raw_blocks r2 t z).1, (raw_blocks r2 t z).2]
  unfold C₁ C₂
  ring

end Nine
end MinkowskiBilliard
