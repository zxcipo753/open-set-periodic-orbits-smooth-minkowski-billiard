module

public import MinkowskiBilliardLean.RepairNormals

/-! A finite palette of rational centers, independent of the number of repetitions. The unaltered centers are reserved for round patches. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff
namespace MinkowskiBilliard

namespace Circular

open Real

variable {m : ℕ}


abbrev Tag := Move ⊕ Bool
abbrev Index (m : ℕ) := J m × Tag

def order (w : Move) : ℕ :=
  match w with
  | .grow => 0
  | .bend => 1
  | .shrink => 2
  | .idle => 3

def number (b : Bool) : Tag → ℕ
  | .inl w => 5 + order w + (if b then 4 else 0)
  | .inr _ => if b then 4 else 3

def flank : Tag → Bool
  | .inl _ => false
  | .inr t => t

theorem numbered (b : Bool) (w : Tag) : 3 ≤ number b w := by
  cases w <;> cases b <;> simp [number]; omega

theorem decode : ∀ b w b' w', number b w = number b' w' → flank w = flank w' →
    b = b' ∧ w = w' := by decide +kernel

def circlePoint (n : ℕ) : Pair :=
  (((n:ℝ)^2-1)/((n:ℝ)^2+1),2*n/((n:ℝ)^2+1))
def location (b : Bool) (w : Tag) := centerPair (circlePoint (number b w)) (flank w)
def peak (b : Bool) := circlePoint (if b then 4 else 3)
def mark (b : Bool) (w : Move) := location b (.inl w)
def special (j : Index m) := plane j.1.1 (location j.1.2 j.2)

theorem peak_location (b t : Bool) : location b (.inr t) = centerPair (peak b) t := rfl

theorem circle_unit (n : ℕ) : UnitPair (circlePoint n) := by
  unfold UnitPair circlePoint
  dsimp only
  field_simp
  ring

theorem circle_positive {n : ℕ} (hn : 2 ≤ n) :
    0 < (circlePoint n).1 ∧ (circlePoint n).1 < 1 ∧ 0 < (circlePoint n).2 := by
  have hh : 2 ≤ (n:ℝ) := by exact_mod_cast hn
  simp only [circlePoint]
  exact ⟨div_pos (by nlinarith) (by positivity),(div_lt_one (by positivity)).mpr (by linarith),by positivity⟩

theorem circle_code {n : ℕ} (hn : 2 ≤ n) (t : Bool) :
    0 < (centerPair (circlePoint n) t).2 ∧
    ((centerPair (circlePoint n) t).1 < 0 ↔ t = true) ∧
    (1+|(centerPair (circlePoint n) t).1|) / (centerPair (circlePoint n) t).2 = (n:ℝ) := by
  obtain ⟨hp,-,hs⟩ := circle_positive hn
  have he : (1+(circlePoint n).1) / (circlePoint n).2 = (n:ℝ) := by
    rw [div_eq_iff hs.ne']
    simp only [circlePoint]
    field_simp; ring
  cases t
  · exact ⟨hs,by simpa only [Bool.false_eq_true,iff_false] using! not_lt_of_ge hp.le,
      by simpa only [centerPair,Bool.false_eq_true,↓reduceIte,abs_of_pos hp] using he⟩
  exact ⟨hs,⟨fun _ => rfl,fun _ => neg_neg_of_pos hp⟩,by
    simpa only [centerPair,↓reduceIte,mirror,abs_neg,abs_of_pos hp] using he⟩

theorem loc_unit (b : Bool) (w : Tag) : UnitPair (location b w) := (circle_unit _).center _
theorem loc_pos (b : Bool) (w : Tag) : 0 < (location b w).2 :=
  (circle_code (le_trans (by decide : 2 ≤ 3) (numbered b w)) _).1

theorem loc_fst (b : Bool) (w : Tag) : (location b w).1 ≠ 0 := by
  have h := (circle_positive (le_trans (by decide : 2 ≤ 3) (numbered b w))).1
  unfold location
  cases flank w <;> simp [centerPair,mirror,h.ne']

theorem peak_unit (b : Bool) : UnitPair (peak b) := circle_unit _
theorem peak_pos (b : Bool) : 0 < (peak b).1 ∧ (peak b).1 < 1 ∧ 0 < (peak b).2 :=
  circle_positive (by cases b <;> decide)

theorem location_inj {b c : Bool} {w t : Tag} (he : location b w = location c t) :
    b = c ∧ w = t := by
  have h (r : Bool) (s : Tag) :
      ((location r s).1 < 0 ↔ flank s = true) ∧
      (1+|(location r s).1|) / (location r s).2 = (number r s:ℝ) :=
    (circle_code (le_trans (by decide : 2 ≤ 3) (numbered r s)) _).2
  apply decode
  · have h₁ := (h b w).2
    rw [he,(h c t).2] at h₁
    exact_mod_cast h₁.symm
  exact Bool.eq_iff_iff.mpr (by rw [← (h b w).1,← (h c t).1,he])

theorem loc_not_via (b : Bool) (w : Tag) : location b w ≠ via := by
  have hv : (1+|via.1|)/via.2 = (2:ℝ) := by norm_num [via]
  have hh : (1+|(location b w).1|)/(location b w).2 = (number b w:ℝ) :=
    (circle_code (le_trans (by decide : 2 ≤ 3) (numbered b w)) _).2.2
  intro he
  rw [he,hv] at hh
  have h : 2 = number b w := by exact_mod_cast hh
  have := numbered b w
  omega

def Plain (a : Pair) : Prop := a = east ∨ a = west ∨ a = north ∨ a = south ∨ a = via

theorem Plain.unit {a : Pair} (h : Plain a) : UnitPair a := by
  rcases h with rfl|rfl|rfl|rfl|rfl <;> simp

def guard (m : ℕ) : Set (E m) := ⋃ i : K m, (plane i) '' {east,west,north,south,via}

theorem guard_finite (m : ℕ) : (guard m).Finite :=
  Set.finite_iUnion fun i => (show ({east,west,north,south,via} : Set Pair).Finite by simp).image (plane i)

theorem guard_mem (i : K m) {a : Pair} (h : Plain a) : plane i a ∈ guard m :=
  Set.mem_iUnion.mpr ⟨i,a,by simpa [Plain] using h,rfl⟩

end Circular
end MinkowskiBilliard
