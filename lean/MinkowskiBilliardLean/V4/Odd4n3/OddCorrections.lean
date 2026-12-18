module

public import MinkowskiBilliardLean.V4.Odd4n3.OddWeights

/-! Two pairs of local cubic and quartic corrections preserve all flat reflection equations. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff
namespace MinkowskiBilliard

namespace V4.Many4n3
open Real Size
variable [sz : Size]

def C₁ (r2 t : ℝ) : ℝ := weight r2 * t^4 / 3
def C₂ (r2 z : ℝ) : ℝ := -weight r2 * (4*z^3 + z^4) / 3

def bump (r2 t z : ℝ) (i : ℕ) :=
  (if i = 2 then C₁ r2 t else 0) + (if i = cut+2 then C₂ r2 z else 0)

def C (r2 t z : ℝ) (i : Idx) := bump r2 t z i.val + bump r2 t z (i.val+1)
def signC (i : Idx) : ℝ := if i.val = 2 ∨ i.val = cut+2 then -1 else 1

def S (r2 t z : ℝ) (i : Idx) : ℝ := -2*r2*K r2 i*(u t z i)^2 + 2*r2*C r2 t z i
def T (r2 t z : ℝ) (i : Idx) : ℝ :=
  2*(1+r2)*eps i*u t z i + 2*tau r2 i*(u t z i)^2 + 2*signC i*C r2 t z i

def outE (r2 t z : ℝ) (i : Idx) := 1+r2+S r2 t z i-r2*T r2 t z i
def outW (r2 t z : ℝ) (i : Idx) := 1+r2+S r2 t z i+T r2 t z i
def inE (r2 t z : ℝ) (i : Idx) := 1+r2+S r2 t z i+r2*T r2 t z i
def inW (r2 t z : ℝ) (i : Idx) := -(1+r2)-S r2 t z i+T r2 t z i

def pe (r2 U : ℝ) := (1+r2)*(1+2*r2*U*(1-U))
def pw (r2 U : ℝ) := (1+r2)*(1-2*U)

theorem corr_sign (r2 t z : ℝ) (i : Idx) :
    signC i * C r2 t z i = bump r2 t z (i.val+1) - bump r2 t z i.val := by
  have hc := cut_large
  unfold signC C
  split
  · have hz : bump r2 t z (i.val+1) = 0 := by unfold bump; split_ifs <;> first | omega | ring
    rw [hz]
    ring
  · have hz : bump r2 t z i.val = 0 := by unfold bump; split_ifs <;> first | omega | ring
    rw [hz]
    ring

theorem corr_diag (r2 t z : ℝ) (i : Idx) :
    C r2 t z i = C r2 (u t z i) (u t z i) i := by
  have hc := cut_large
  by_cases hi : i.val < cut
  · have h₁ : i.val ≠ cut+2 := by omega
    have h₂ : i.val ≠ cut+1 := by omega
    simp [C,bump,u,hi,h₁,h₂]
  · have h₁ : i.val ≠ 2 := by omega
    have h₂ : i.val+1 ≠ 2 := by omega
    simp [C,bump,u,hi,h₁,h₂]

theorem correction (j : Idx) :
    ∃ f g : ℝ, ∀ s : ℝ, C R s s j = f*s^3 + g*s^4 := by
  have hb (i : ℕ) : ∃ a b : ℝ, ∀ s, bump R s s i = a*s^3 + b*s^4 := by
    by_cases hi : i = 2
    · exact ⟨0, weight R/3, fun s => by simp [bump,hi,C₁,show cut ≠ 0 by have := cut_large; omega]; ring⟩
    by_cases hj : i = cut+2
    · exact ⟨-4*weight R/3,-weight R/3,fun s => by simp [bump,hi,ite_eq_left hj,C₂]; ring⟩
    exact ⟨0,0,fun s => by simp [bump,hi,hj]⟩
  obtain ⟨a,b,h₁⟩ := hb j.val
  obtain ⟨d,e,h₂⟩ := hb (j.val+1)
  exact ⟨a+d,b+e, fun s => by rw [C,h₁,h₂]; ring⟩

theorem raw_flat (r2 t z : ℝ) (j : Idx) (h₀ : j ≠ 0) (hm : j ≠ mid) :
    inE r2 t z (step.symm j) = outE r2 t z j := by
  have hu : u t z (step.symm j) = u t z j := by simp only [u,prev_block j h₀ hm]
  have he : eps j = -eps (step.symm j) := by rw [eps,eps,prev_pow _ h₀]
  have hi (i : Idx) : 2 * signC i * C r2 t z i =
      2*(bump r2 t z (i.val+1) - bump r2 t z i.val) := by rw [mul_assoc,corr_sign]
  unfold inE outE S T
  rw [hu,hi,hi,he,tau_recurrence r2 j h₀ hm,C,C,prev_val j h₀]
  ring

theorem C_sum (r2 t z : ℝ) : ∑ i, C r2 t z i = 2*C₁ r2 t + 2*C₂ r2 z := by
  have hh := cut_large
  have hg := end_large
  have hc : cut+2 < count := by unfold count; omega
  have h₂ : 2 < count := by omega
  unfold C Idx
  rw [Fin.sum_univ_eq_sum_range (fun i => bump r2 t z i + bump r2 t z (i+1)) count]
  simp only [bump,Nat.succ.injEq,show 2 = 1+1 by rfl,Finset.sum_add_distrib]
  have h₃ : cut+1 < count := by omega
  have h₄ : 1 < count := by omega
  simp [Finset.sum_ite_eq',Finset.mem_range,hc,h₂,h₃,h₄]
  ring

end V4.Many4n3
end MinkowskiBilliard
