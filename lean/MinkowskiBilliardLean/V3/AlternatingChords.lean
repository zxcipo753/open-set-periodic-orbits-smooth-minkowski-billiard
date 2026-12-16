module

public import MinkowskiBilliardLean.V3.QuadricInverse

/-! Flight and reflection as alternating normal chords. The inverse of a
quadratic flight recovers the old position. Swapping the two coordinates
gives the same recovery statement for momentum. -/

@[expose] public section
noncomputable section
open Set Function
open scoped RealInnerProductSpace
namespace MinkowskiBilliard.V3.Chord

variable {d q : ℕ} {U : Set (State d)} {S : State d → State d}
  {X Y W : State d → V d} {Q P : Quadric d} {Ω D : Set (V d)} {F H : Gauge d}

def pair (X W : State d → V d) (s : State d) : State d := (X s,W s)

def On (Q : Quadric d) (Ω : Set (V d)) (U : Set (State d)) (X : State d → V d) :=
  ∀ s ∈ U, Q.Patch Ω (X s)

structure Hit (Ω D : Set (V d)) (U : Set (State d)) (X W Y : State d → V d) : Prop where
  source : ∀ s ∈ U, X s ∈ frontier Ω
  parameter : ∀ s ∈ U, W s ∈ frontier D
  target : ∀ s ∈ U, Y s ∈ frontier Ω
  distinct : ∀ s ∈ U, X s ≠ Y s
  direction : ∀ s ∈ U, Directed D (W s) (X s - Y s)

theorem Hit.inverse (h : Hit Ω D U X W Y) (hd : 2 ≤ d) (hΩ : Domain Ω) (hp : Positive Ω)
    (hD : Domain D) (hx : On Q Ω U X) (hy : On Q Ω U Y) (hw : On P D U W) :
    Pair U (pair W Y) (pair X W) := by
  have hr : Vector U (pair W Y) W := Vector.first
  refine pair_iff.mpr ⟨recover (Q := Q) hd hΩ hp (X := Y) (Y := X)
    Vector.last (hr.normal P) ?_,hr⟩
  intro s hs
  obtain ⟨g,hg,t,ht,he⟩ := h.direction s hs
  obtain ⟨u,hu,hu'⟩ := (hw s hs).conormal hd hD hg
  refine ⟨hy s hs,hx s hs,h.distinct s hs,t/u,div_ne_zero ht hu,Quadric.inner_injective ?_⟩
  rw [map_smul,hu',smul_smul,div_mul_cancel₀ _ hu,he]

def pos (F : Gauge d) (Ω : Set (V d)) (i : ℕ) (s : State d) :=
  ((billiard F Ω)^[i] s).1

def mom (F : Gauge d) (Ω : Set (V d)) (i : ℕ) (s : State d) :=
  momVector F ((billiard F Ω)^[i] s).2

def Dual (F H : Gauge d) := ∀ v, F v = 1 →
  H (momVector F v) = 1 ∧ momentum H (momVector F v) = innerSL ℝ v

theorem flight (hH : SmoothNorm H) (he : Dual F H) (hu : Family F Ω q U) {i : ℕ}
    (hi : i < q) : Hit Ω (Polar.ball H) U (pos F Ω i) (mom F Ω i) (pos F Ω (i+1)) := by
  have h (s) (hs : s ∈ U) := regular_step (hu.2.2 s hs) hi
  refine ⟨fun s hs => (h s hs).1.1,fun s hs => (Polar.ball_frontier hH).mpr
    (he _ (h s hs).1.2.1).1,fun s hs => (h s hs).2.1.1,fun s hs e =>
    Triangle.chord_ne (h s hs) (sub_eq_zero.mpr e.symm),fun s hs => ?_⟩
  obtain ⟨hv,hv'⟩ := he _ (h s hs).1.2.1
  obtain ⟨t,ht,et,-⟩ := (h s hs).2.1.2
  refine ⟨_,Polar.level_defining hH hv,-t,neg_ne_zero.mpr ht.ne',?_⟩
  unfold pos mom
  rw [et,show ∀ (x y : V d), x - (x+y) = -y from fun x y => by abel,
    map_neg,map_smul,Polar.level_deriv hH (unit_ne_zero hv),hv',neg_smul]

theorem reflection (hF : SmoothNorm F) (hH : SmoothNorm H) (he : Dual F H)
    (hu : Family F Ω q U) {i : ℕ} (hi : i < q) :
    Hit (Polar.ball H) Ω U (mom F Ω i) (pos F Ω (i+1)) (mom F Ω (i+1)) := by
  let I := ContinuousLinearEquiv.refl ℝ (V d)
  have h (s) (hs : s ∈ U) := regular_step (hu.2.2 s hs) hi
  have eq (s) : innerSL ℝ (mom F Ω i s - mom F Ω (i+1) s) =
      Polar.pull I (Polar.jump I F ((billiard F Ω)^[i] s) ((billiard F Ω)^[i+1] s)) := by
    apply ContinuousLinearMap.ext
    intro w
    rw [innerSL_apply_apply,inner_sub_left,mom,mom,momVector,momVector,
      InnerProductSpace.toDual_symm_apply,InnerProductSpace.toDual_symm_apply,Polar.jump,
      map_sub,sub_apply,Polar.loc,Polar.loc,ContinuousLinearEquiv.apply_symm_apply,
      ContinuousLinearEquiv.apply_symm_apply]
  refine ⟨fun s hs => (Polar.ball_frontier hH).mpr (he _ (h s hs).1.2.1).1,
    fun s hs => (h s hs).2.1.1,fun s hs => (Polar.ball_frontier hH).mpr
      (he _ (h s hs).2.2.1).1,?_,?_⟩
  · intro s hs e
    have hz := (Polar.jump_signs I hF (h s hs)).1
    rw [← eq,e,sub_self,map_zero,zero_apply] at hz
    exact lt_irrefl _ hz
  intro s hs
  obtain ⟨g,hg,t,ht,et⟩ := Polar.jump_normal I hF (h s hs)
  exact ⟨g,hg,t,ht.ne',(eq s).trans et⟩

theorem propagated (hp : Propagates F Ω q U) (hu : Family F Ω q U) {i : ℕ} (hi : i ≤ q) :
    Pair U (phase F) (pair (pos F Ω i) (mom F Ω i)) := by
  rcases hi.eq_or_lt with rfl|hl
  · intro j
    refine (Scalar.coordinate j).congr ?_
    intro s hs
    simp only [pair,pos,mom,show (billiard F Ω)^[i] s = s from (hu.2.2 s hs).2.1]
    rfl
  exact hp i hl

end MinkowskiBilliard.V3.Chord
