module

public import MinkowskiBilliardLean.V3.NormalOrientation

/-! The sides and jumps of a triangle each give three distinct normal lines. -/

@[expose] public section
noncomputable section
open Filter Topology Function Real Set
open scoped ContDiff
namespace MinkowskiBilliard.V3.Planar

def Surround (N : Fin 3 → P) :=
  (∀ i, N i + N (i+1) + N (i+2) = 0) ∧
    ∀ i, ∃ v, 0 < inner ℝ (N i) v ∧ inner ℝ (N (i+1)) v < 0

theorem Surround.separate {N : Fin 3 → P} (h : Surround N) {θ : Fin 3 → ℝ}
    (hn : ∀ i, ∃ r : ℝ, 0 < r ∧ N i = r • direction (θ i)) : Separate θ := by
  choose r hr he using hn
  have hh (i : Fin 3) : ∃ v, 0 < inner ℝ (direction (θ i)) v ∧
      inner ℝ (direction (θ (i+1))) v < 0 := by
    obtain ⟨v,h1,h2⟩ := h.2 i
    rw [he,real_inner_smul_left] at h1 h2
    exact ⟨v,pos_of_mul_pos_right h1 (hr _).le,neg_of_mul_neg_right h2 (hr _).le⟩
  have aux (i : Fin 3) :
      direction (θ i) ≠ direction (θ (i+1)) ∧ direction (θ i) ≠ -direction (θ (i+1)) := by
    obtain ⟨v,h1,h2⟩ := hh i
    refine ⟨fun e => h2.not_ge (by rw [← e]; exact h1.le),?_⟩
    intro e
    obtain ⟨u,hu,hu'⟩ := hh (i+1)
    obtain ⟨w,hw,hw'⟩ := hh (i+2)
    rw [show i+1+1 = i+2 from (show ∀ j : Fin 3, j+1+1 = j+2 by decide) i] at hu'
    rw [show i+2+1 = i by exact (show ∀ j : Fin 3, j+2+1 = j by decide) i,e,inner_neg_left,neg_lt_zero] at hw'
    have eq (x : P) := congrArg (fun p => inner ℝ p x) (h.1 i)
    have eq' (x : P) : (r (i+1) - r i) * inner ℝ (direction (θ (i+1))) x =
        -(r (i+2) * inner ℝ (direction (θ (i+2))) x) := by
      have h' := eq x
      simp only [inner_add_left,he,real_inner_smul_left,e,inner_neg_left,inner_zero_left] at h'
      linarith
    have hp : 0 < r (i+1) - r i := pos_of_mul_pos_left
      ((eq' u).trans_gt (neg_pos.mpr (mul_neg_of_pos_of_neg (hr _) hu'))) hu.le
    exact (mul_pos hp hw').not_ge ((eq' w).trans_lt (neg_neg_of_pos (mul_pos (hr _) hw))).le
  intro i j hij
  have hall : ∀ i j : Fin 3, i ≠ j → i+1 = j ∨ j+1 = i := by decide
  rcases hall i j hij with e|e
  · subst j; exact aux i
  subst i
  exact ⟨(aux j).1.symm,fun h => (aux j).2 (neg_eq_iff_eq_neg.mp h.symm)⟩

variable {F : Gauge 2} {Ω : Set P} {s : State 2}

def sides (F : Gauge 2) (Ω : Set P) (s : State 2) (i : Fin 3) :=
  (cycle F Ω s (i+1)).1 - (cycle F Ω s i).1

def jumps (F : Gauge 2) (Ω : Set P) (s : State 2) (i : Fin 3) :=
  momVector F (cycle F Ω s (i-1)).2 - momVector F (cycle F Ω s i).2

theorem sides_eq (hs : s ∈ triangles F Ω) (i : Fin 3) :
    ∃ r : ℝ, 0 < r ∧ sides F Ω s i = r • (cycle F Ω s i).2 := by
  obtain ⟨r,hr,he,-⟩ := (cycle_step hs i).2.1.2
  exact ⟨r,hr,by rw [sides,he,add_sub_cancel_left]⟩

theorem jumps_sign (hF : SmoothNorm F) (hs : s ∈ triangles F Ω) (i : Fin 3) :
    0 < inner ℝ (jumps F Ω s (i+1)) (sides F Ω s i) ∧
      inner ℝ (jumps F Ω s (i+1)) (sides F Ω s (i+1)) < 0 := by
  have h : 0 < inner ℝ (jumps F Ω s (i+1)) (cycle F Ω s i).2 ∧
      inner ℝ (jumps F Ω s (i+1)) (cycle F Ω s (i+1)).2 < 0 := by
    unfold jumps
    rw [add_sub_cancel_right]
    exact Polar.jump_signs (ContinuousLinearEquiv.refl ℝ _) hF (cycle_step hs i)
  obtain ⟨r,hr,he⟩ := sides_eq hs i
  obtain ⟨t,ht,hf⟩ := sides_eq hs (i+1)
  rw [he,hf,inner_smul_right,inner_smul_right]
  exact ⟨mul_pos hr h.1,mul_neg_of_pos_of_neg ht h.2⟩

theorem sides_surround (hF : SmoothNorm F) (hs : s ∈ triangles F Ω) :
    Surround (sides F Ω s) := by
  constructor
  · intro i
    unfold sides
    rw [show i+2+1 = i by exact (show ∀ j : Fin 3, j+2+1 = j by decide) i,show i+1+1 = i+2 from (show ∀ j : Fin 3, j+1+1 = j+2 by decide) i]
    abel
  intro i
  have h := jumps_sign hF hs i
  exact ⟨jumps F Ω s (i+1),by rw [real_inner_comm]; exact h.1,
    by rw [real_inner_comm]; exact h.2⟩

theorem jumps_surround (hF : SmoothNorm F) (hs : s ∈ triangles F Ω) :
    Surround (jumps F Ω s) := by
  constructor
  · intro i
    unfold jumps
    rw [show i-1 = i+2 by exact (show ∀ j : Fin 3, j-1 = j+2 by decide) i,add_sub_cancel_right,show i+2-1 = i+1 from (show ∀ j : Fin 3, j+2-1 = j+1 by decide) i]
    abel
  intro i
  have h := (jumps_sign hF hs (i-1)).2
  rw [sub_add_cancel] at h
  exact ⟨-sides F Ω s i,by rw [inner_neg_right]; exact neg_pos.mpr h,
    by rw [inner_neg_right]; exact neg_neg_of_pos (jumps_sign hF hs i).1⟩

end MinkowskiBilliard.V3.Planar
