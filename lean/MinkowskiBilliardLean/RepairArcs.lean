module

public import MinkowskiBilliardLean.ProjectionWord

/-! Two consecutive central arcs absorb a scalar loss while preserving the three adjacent reflection laws. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff
namespace MinkowskiBilliard

namespace Circular

open Real

variable {m : ℕ}


def mirror (a : Pair) : Pair := (-a.1,a.2)
def centerPair (a : Pair) (t : Bool) := if t then mirror a else a
def arm (i : K m) (a : Pair) (t : Bool) := plane i (centerPair a t) - sgn t • axis
def sideBit (b t : Bool) := if t then b else !b

def repaired (i : K m) (b : Bool) (a : Pair) (t : Bool) (H : U m → ℝ) (u : U m) :=
  chart i (sideBit b t) (centerPair a t) u + H u • arm i a t

variable {a : Pair} {H : U m → ℝ}

theorem UnitPair.center (ha : UnitPair a) (t : Bool) : UnitPair (centerPair a t) := by
  cases t <;> simpa [UnitPair,centerPair,mirror] using ha

theorem repaired_zero (i : K m) (b : Bool) (a : Pair) (t : Bool) (hz : H 0 = 0) :
    repaired i b a t H 0 = plane i (centerPair a t) := by simp [repaired,hz]

theorem arm_proj (i : K m) (ha : UnitPair a) (t : Bool) :
    inner ℝ (plane i (centerPair a t)) (arm i a t) = 1 - a.1 := by
  rw [arm,inner_sub_right,inner_smul_right,plane_plane,(ha.center t).self,
    real_inner_comm axis,axis_plane]
  cases t <;> simp [centerPair,mirror,sgn]

theorem repaired_inner (i : K m) (b : Bool) (ha : UnitPair a) (t : Bool) (u : U m) :
    inner ℝ (plane i (centerPair a t)) (repaired i b a t H u) =
      radial u + H u * (1 - a.1) := by
  rw [repaired,inner_add_right,inner_smul_right,chart_inner _ _ (ha.center t),arm_proj i ha]

theorem arm_diff (i : K m) (h : a.1 ≠ 0) :
    arm i a false - arm i a true =
      ((a.1-1)/a.1) • (plane i a - plane i (mirror a)) := by
  have he : plane i a - plane i (mirror a) = (2*a.1) • axis := by
    simp only [plane,mirror]; module
  rw [he,smul_smul,show (a.1-1)/a.1*(2*a.1) = 2*(a.1-1) by field_simp]
  simp only [arm,centerPair,sgn,mirror,plane,Bool.false_eq_true,↓reduceIte]
  module

theorem repair_laws (i : K m) (b : Bool) (ha : UnitPair a) (hx : a.1 ≠ 0)
    (hy : a.2 ≠ 0) (hz : H 0 = 0) :
    Flat (chart i b east) (repaired i b a false H) ∧
    Flat (repaired i b a false H) (repaired i b a true H) ∧
    Flat (repaired i b a true H) (chart i (!b) west) := by
  have h₁ := circular_flat i b east_unit ha (fun e => hy (by rw [← e]; rfl))
  have hm : UnitPair (mirror a) := ha.center true
  have h₂ := circular_flat i (!b) ha hm (by
    intro he; have hh : a.1 = -a.1 := congrArg Prod.fst he; exact hx (by linarith))
  rw [Bool.not_not] at h₂
  have h₃ := circular_flat i b hm west_unit (fun e => hy (show (mirror a).2 = 0 by rw [e]; rfl))
  refine ⟨?_,?_,?_⟩
  · filter_upwards [h₁] with u hu
    obtain ⟨r,hr⟩ := hu
    rw [chart_zero,chart_zero,plane_east] at hr
    refine ⟨r + H u,?_⟩
    rw [repaired_zero _ _ _ _ hz,chart_zero,plane_east,repaired,eq_add_of_sub_eq hr]
    simp only [arm,sideBit,centerPair,sgn,Bool.false_eq_true,↓reduceIte]; module
  · filter_upwards [h₂] with u hu
    obtain ⟨r,hr⟩ := hu
    rw [chart_zero,chart_zero] at hr
    refine ⟨r + H u*((a.1-1)/a.1),?_⟩
    rw [repaired_zero _ _ _ _ hz,repaired_zero _ _ _ _ hz,repaired,repaired]
    simp only [sideBit,centerPair,Bool.false_eq_true,↓reduceIte]
    rw [eq_add_of_sub_eq hr,eq_add_of_sub_eq (arm_diff i hx)]; module
  filter_upwards [h₃] with u hu
  obtain ⟨r,hr⟩ := hu
  rw [chart_zero,chart_zero,plane_west] at hr
  refine ⟨r + H u,?_⟩
  rw [repaired_zero _ _ _ _ hz,chart_zero,plane_west,repaired]
  simp only [arm,sideBit,centerPair,sgn,↓reduceIte]
  rw [eq_add_of_sub_eq hr]; module

end Circular
end MinkowskiBilliard
