module

public import MinkowskiBilliardLean.V3.NineBounds

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff
namespace MinkowskiBilliard.Nine.Wide

/-- Cumulative radial coefficients since the most recent switch. -/
def ksum : Idx → ℝ := ![0,1,2-R/2,3-R/2,4-R,0,1,1+(3-R)/2,4-R]

def hsum (a : Param) : Idx → ℝ :=
  ![0,0,H₁ a.1,2*H₁ a.1,2*H₁ a.1,0,0,H₂ a.2,2*H₂ a.2]

def start (a : Param) (i : Idx) : ℝ :=
  if i.val < 5 then
    -(2*(1-2*a.1))*slope (weight R) (x a) -
      2*((x a-1)*slope (weight R) (x a) - gain (weight R) (x a))
  else
    -(2*(1+2*a.2))*slope (weight R) (y a) +
      2*((y a-1)*slope (weight R) (y a) - gain (weight R) (y a))

def num (a : Param) (i : Idx) :=
  start a i + 2*ksum i*slot i a - hsum a i

def den (a : Param) (i : Idx) :=
  c*(L i (slot i a) - B i (slot i a))

def travel (a : Param) : Free := fun j => num a j.val / den a j.val

theorem ksum_box {i : Idx} (hi : i ≠ 0 ∧ i ≠ 5) : |ksum i-weight R| ≤ 1.5 := by
  obtain ⟨h,g⟩ := hi
  fin_cases i <;> norm_num [ksum,weight,abs_le] at * <;>
    constructor <;> linarith [R_box.1,R_box.2]

theorem hsum_box {a : Param} (ha : a ∈ ConvexDraft.square) (i : Idx) :
    |hsum a i| ≤ 0.0088 := by
  obtain ⟨h,g⟩ := sq_param ha
  have h₁ := (H_box (show |a.1| ≤ 0.021 by linarith)).1
  have h₂ := (H_box (show |a.2| ≤ 0.021 by linarith)).2.1
  fin_cases i <;> norm_num [hsum, abs_mul] <;> linarith

theorem switch_error {r t k : ℝ} (hr : |r-1| ≤ 0.04) (ht : |t| ≤ 0.02)
    (hk : |k| ≤ 1) :
    |-(2*(1+2*t))*slope (weight R) r +
      k*2*((r-1)*slope (weight R) r - gain (weight R) r) + 2*weight R*(r-1)| ≤ 0.017 := by
  have h : |1+2*t| ≤ 1.04 :=
    (aa (ca zero_le_one) (ma (ca (by norm_num : (0:ℝ) ≤ 2)) ht)).trans (by norm_num)
  have h₁ := ma (ma (ma (ca (by norm_num : (0:ℝ) ≤ 4)) ht) Wa) hr
  have h₂ := ma (ma h Wa) (pa hr 2)
  have h₃ := ma (ma hk Wa) (aa (pa hr 2) (ma (ca (by norm_num : (0:ℝ) ≤ 2/3)) (pa hr 3)))
  rw [show -(2*(1+2*t))*slope (weight R) r +
      k*2*((r-1)*slope (weight R) r - gain (weight R) r) + 2*weight R*(r-1) =
      k*weight R*((r-1)^2 + 2/3*(r-1)^3) -
        (4*t*weight R*(r-1) + (1+2*t)*weight R*(r-1)^2) by unfold slope gain; ring]
  exact (sa h₃ (aa h₁ h₂)).trans (by norm_num)

theorem numerator_box {a : Param} (ha : a ∈ ConvexDraft.square) {i : Idx}
    (hi : i ≠ 0 ∧ i ≠ 5) : |num a i| ≤ 0.185 := by
  have ht := (sq_param ha).1.le
  have hz := (sq_param ha).2.le
  have he := ma (ma (ca (by norm_num : (0:ℝ) ≤ 2)) (ksum_box hi)) (sq_slot ha i).le
  have hh := hsum_box ha i
  have hw := ma (ca (by norm_num : (0:ℝ) ≤ 2)) Wa
  by_cases hl : i.val < 5
  · have hd := switch_error (sq_x ha) (show |-a.1| ≤ 0.02 by rwa [abs_neg])
      (show |(-1:ℝ)| ≤ 1 by norm_num)
    have hi' : |start a i + 2*weight R*(x a-1)| ≤ 0.017 := by
      simpa [start,hl,sub_eq_add_neg] using hd
    rw [show num a i = (start a i + 2*weight R*(x a-1)) +
        2*(ksum i-weight R)*slot i a - 2*weight R*a.2 - hsum a i by
      rw [num,x,show slot i a = a.1 by simp [slot,hl]]
      ring]
    exact (sa (sa (aa hi' he) (ma hw hz)) hh).trans (by norm_num)
  · have hd := switch_error (sq_y ha) hz (ca zero_le_one)
    have hi' : |start a i + 2*weight R*(y a-1)| ≤ 0.017 := by simpa [start,hl] using hd
    rw [show num a i = (start a i + 2*weight R*(y a-1)) +
        2*(ksum i-weight R)*slot i a + 2*weight R*a.1 - hsum a i by
      rw [num,y,show slot i a = a.2 by simp [slot,hl]]
      ring]
    exact (sa (aa (aa hi' he) (ma hw ht)) hh).trans (by norm_num)

theorem denominator_box {a : Param} (ha : a ∈ ConvexDraft.square) (i : Idx) :
    0.97 < |den a i| :=
  div_box i ((sq_slot ha i).le.trans (by norm_num))

theorem den_ne {a : Param} (ha : a ∈ ConvexDraft.square) (i : Idx) : den a i ≠ 0 :=
  abs_pos.mp ((by norm_num : (0:ℝ) < 0.97).trans (denominator_box ha i))

theorem travel_box {a : Param} (ha : a ∈ ConvexDraft.square) (j : FreeIdx) :
    |travel a j| < 0.2 := by
  rw [travel,abs_div,div_lt_iff₀ (abs_pos.mpr (den_ne ha j.val))]
  linarith [numerator_box ha j.property,denominator_box ha j.val]

theorem num_rec {i : Idx} (hi : i ≠ 0 ∧ i ≠ 5) (a : Param) :
    num a i = num a (step.symm i) - L (step.symm i) (slot (step.symm i) a) := by
  obtain ⟨h,g⟩ := hi
  fin_cases i <;> norm_num [num,predecessor,ksum,hsum,L,H,K,start,slot] at * <;> ring

theorem num_smooth (i : Idx) : ContDiff ℝ ∞ (fun a => num a i) := by
  have hc : ContDiff ℝ ∞ (fun a => hsum a i) := by
    fin_cases i <;> norm_num [hsum,H₁,H₂] <;> fun_prop
  unfold num start slope gain x y
  split_ifs <;> fun_prop

theorem travel_smooth {a : Param} (ha : a ∈ ConvexDraft.square) :
    ContDiffAt ℝ ∞ travel a := by
  refine contDiffAt_pi.mpr fun j => (num_smooth j.val).contDiffAt.div ?_ (den_ne ha j.val)
  have hh : ContDiff ℝ ∞ (H j.val) := by
    obtain ⟨i,h⟩ := j
    change ContDiff ℝ ∞ (H i)
    fin_cases i <;> unfold H <;> simp [H₁,H₂] <;> fun_prop
  unfold den L B
  fun_prop

end MinkowskiBilliard.Nine.Wide
