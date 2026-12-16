module

public import MinkowskiBilliardLean.SwitchLevel

/-! The switch angle is the signed sum of two half angles. At each switch the momentum jump factors into an amplitude and the prescribed conormal. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff
namespace MinkowskiBilliard

namespace Circular

open Real

variable {m : ℕ}


def theta (i : K m) (b : Bool) (x : Param m) := angle i (tuple (i,b) x)
def rate (j : J m) (x : Param m) :=
  theta j.1 true x + sgn j.2 * theta j.1 false x
def amplitude (j : J m) (x : Param m) :=
  rho j.1 (common x) * C (theta j.1 true x - sgn j.2 * theta j.1 false x)

@[simp] theorem rate_zero (j : J m) : rate j 0 = 0 := by simp [rate,theta]

theorem angle_data (i : K m) (b : Bool) :
    ∀ᶠ x in 𝓝 (0:Param m), ContDiffAt ℝ ∞ (theta i b) x ∧
      rho i (common x) * sin (2*theta i b x) = tuple (i,b) x i ∧
      rho i (common x) * cos (2*theta i b x) = radial (tuple (i,b) x) := by
  filter_upwards [(tuple_limit (i,b)).eventually (angle_near i)] with x hx
  rw [tuple_rho] at hx
  exact ⟨hx.1.comp _ (tuple_smooth _).contDiffAt,hx.2⟩

theorem rate_smooth (j : J m) :
    ∀ᶠ x in 𝓝 (0:Param m), ContDiffAt ℝ ∞ (rate j) x := by
  filter_upwards [angle_data j.1 true,angle_data j.1 false] with x hx hy
  exact hx.1.add (contDiffAt_const.mul hy.1)

theorem rate_limit (j : J m) : Tendsto (rate j) (𝓝 0) (𝓝 0) := by
  simpa only [rate_zero] using (rate_smooth j).self_of_nhds.continuousAt.tendsto

theorem jump_a (i : K m) (R t z : ℝ) (u : E m) :
    (R*cos (2*z)) • e i + ((R*sin (2*z)) • (-axis) + u) -
      ((R*cos (2*t)) • axis + ((R*sin (2*t)) • e i + u)) =
        (R*C (z-t)) • con (i,false) (z+t) := by
  obtain ⟨h₁,h₂,-⟩ := jumps t z
  rw [show cos (2*t) = C (z+t)*C (z-t) - sin (2*z) by linarith,
    show cos (2*z) = S (z+t)*C (z-t) + sin (2*t) by linarith]
  simp only [con,Bool.false_eq_true,↓reduceIte]
  module

theorem jump_b (i : K m) (R t z : ℝ) (u : E m) :
    (R*cos (2*t)) • e i + ((R*sin (2*t)) • (-axis) + u) -
      ((R*cos (2*z)) • axis + ((-(R*sin (2*z))) • e i + u)) =
        (R*C (z+t)) • con (i,true) (z-t) := by
  obtain ⟨h₁,-,h₂⟩ := jumps t z
  rw [show cos (2*t) = C (z+t)*C (z-t) - sin (2*z) by linarith,
    show cos (2*z) = S (z-t)*C (z+t) - sin (2*t) by linarith]
  simp only [con,↓reduceIte]
  module

theorem jump_chart (j : J m) :
    ∀ᶠ x in 𝓝 (0:Param m),
    chart j.1 false north (tuple (next.symm j) x) - chart j.1 j.2 east (tuple j x) =
      amplitude j x • con j (rate j x) := by
  obtain ⟨i,b⟩ := j
  filter_upwards [angle_data i false,angle_data i true] with x ht hz
  have hu : tuple (next.symm (i,b)) x = tuple (i,!b) x := by cases b <;> simp
  rw [hu,chart,chart,transverse_apply,transverse_apply,show rot north = west by rfl,
    show rot east = north by simp [rot,east,north],plane_west,plane_north,plane_east]
  cases b <;> simp only [Bool.not_false,Bool.not_true,← ht.2.1,← ht.2.2,← hz.2.1,← hz.2.2,
    tuple_off,amplitude,rate,sgn,Bool.false_eq_true,↓reduceIte,one_mul,neg_one_mul,sub_neg_eq_add]
  · exact jump_a _ _ _ _ _
  rw [← sub_eq_add_neg]
  exact jump_b _ _ _ _ _

theorem Paths.jump_start (D : Paths m) (H : Repair m) (j : J m) :
    ∀ᶠ x in 𝓝 (0:Param m), D.jump H (D.start j) x = amplitude j x • con j (rate j x) := by
  filter_upwards [jump_chart j] with x hx
  rw [Paths.jump,Paths.prev_start,Paths.mom,Paths.mom,Paths.patch,Paths.patch,
    Paths.last_shot,Paths.first_shot,Equiv.apply_symm_apply]
  exact hx

end Circular
end MinkowskiBilliard
