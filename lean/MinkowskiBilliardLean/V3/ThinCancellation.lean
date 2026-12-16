module

public import MinkowskiBilliardLean.V3.ThinLengths

/-! Rank-one second variation and cancellation of the full cubic on its kernel. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff RealInnerProductSpace
namespace MinkowskiBilliard.V3.Triangle.Isosceles



variable {s : ℝ}

def factor (s : ℝ) := Hs s / (4*s)
def linear (s a b c : ℝ) := a - c + 2*ratio s*b

theorem square (hs : Small s) (a b c A B C : ℝ) :
    Q s a b A B + Q s c (-b) C (-B) + U2 s a c A C = factor s * linear s a b c ^ 2 := by
  have hp := hs.1
  have ht : 4 * factor s * ratio s = k s := by
    unfold factor
    field_simp
    rw [hs.link,mul_comm]
  change _ + ((1-s)*(A+C-(a^2+c^2)/2) + factor s * (a-c)^2) = _
  unfold Q p linear
  linear_combination -(a-c+ratio s*b)*b * ht

theorem short_sub (hs : Small s) (a b A C D G : ℝ) :
    let c := a+2*ratio s*b
    U3 s a c A C D G = (1-s)*(D+G-a*A-c*C) - k s*b*(A-C) -
      (1-s)*(a+c)*k s*ratio s/(2*s)*b^2 := by
  dsimp only [U3,T]
  have hp := hs.1
  have ht := hs.link
  field_simp
  linear_combination 8*(-2*s*b*(A-C) - (1-s)*(a+(a+2*ratio s*b))*ratio s*b^2) * ht

set_option maxHeartbeats 1200000 in
theorem cube (hs : Small s) (a b c A B C D E G : ℝ) (h : linear s a b c = 0) :
    R s a b A B D E + R s c (-b) C (-B) G (-E) + U3 s a c A C D G = 0 := by
  have hc : c = a + 2*ratio s*b := by unfold linear at h;linarith
  rw [hc,short_sub hs]
  have hp := hs.1
  have ht := hs.tune
  unfold R Q L p k
  field_simp
  linear_combination -2*b^2*(a+b*ratio s)*(1-s^2) * ht

end MinkowskiBilliard.V3.Triangle.Isosceles
