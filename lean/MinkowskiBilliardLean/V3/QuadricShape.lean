module

public import MinkowskiBilliardLean.V3.Ellipsoid
public import MinkowskiBilliardLean.V3.CenteredSupport

/-! An affine quadric carrying supporting normals that surround the origin
has positive definite quadratic part. No diagonalization is needed. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
namespace MinkowskiBilliard.V3

structure Quadric (d : ℕ) where
  A : V d →L[ℝ] V d
  w : V d
  level : ℝ
  symm : ∀ x y, inner ℝ (A x) y = inner ℝ (A y) x

namespace Quadric
variable {d : ℕ} (Q : Quadric d)

def normal (x : V d) := Q.A x + Q.w
def value (x : V d) := inner ℝ (Q.A x) x + 2 * inner ℝ Q.w x

theorem expansion (x v : V d) :
    Q.value (x+v) = Q.value x + 2 * inner ℝ (Q.normal x) v + inner ℝ (Q.A v) v := by
  simp only [value,normal,map_add,inner_add_left,inner_add_right,Q.symm v x]
  ring

theorem secant {x y : V d} (he : Q.value y = Q.value x) :
    inner ℝ (Q.A (y-x)) (y-x) = -2 * inner ℝ (Q.normal x) (y-x) := by
  have h := Q.expansion x (y-x)
  rw [add_sub_cancel,he] at h
  linarith

theorem normal_sub (x y : V d) : Q.normal y - Q.normal x = Q.A (y-x) := by
  simp only [normal,map_sub]
  abel

/-- If a vector changes the sign of its normal component, adding a multiple
of the secant makes it tangent while strictly decreasing its quadratic value. -/
theorem positive_between {x y v : V d} (he : Q.value y = Q.value x)
    (hs : inner ℝ (Q.normal x) (y-x) ≤ 0)
    (hc : ∀ u, u ≠ 0 → inner ℝ (Q.normal x) u = 0 → 0 < inner ℝ (Q.A u) u)
    (hx : inner ℝ (Q.normal x) v < 0) (hy : 0 < inner ℝ (Q.normal y) v) :
    0 < inner ℝ (Q.A v) v := by
  let u := y-x
  let b := inner ℝ (Q.normal x) u
  let t := inner ℝ (Q.normal x) v
  have hu : u ≠ 0 := by
    intro hz
    have h : y = x := sub_eq_zero.mp hz
    rw [h] at hy
    exact hx.not_ge hy.le
  have hb : b < 0 := by
    refine lt_of_le_of_ne hs ?_
    intro hz
    have hp := hc u hu hz
    have eq : inner ℝ (Q.A u) u = -2 * b := Q.secant he
    rw [eq,hz,mul_zero] at hp
    exact lt_irrefl _ hp
  have ht : t < 0 := hx
  have hn : 0 ≤ inner ℝ (Q.A (b • v - t • u)) (b • v - t • u) := by
    by_cases hz : b • v - t • u = 0
    · simp [hz]
    apply (hc _ hz ?_).le
    rw [inner_sub_right,real_inner_smul_right,real_inner_smul_right]
    change b*t - t*b = 0
    ring
  have eq : inner ℝ (Q.A u) u = -2 * b := Q.secant he
  have hd : inner ℝ (Q.A u) v = inner ℝ (Q.normal y) v - t := by
    rw [show Q.A u = _ from (Q.normal_sub x y).symm,inner_sub_left]
  simp only [map_sub,map_smul,inner_sub_left,inner_sub_right,real_inner_smul_left,
    real_inner_smul_right,Q.symm v u,hd,eq] at hn
  have hpos : 0 < b^2 * inner ℝ (Q.A v) v := by
    nlinarith only [hn,mul_pos (mul_pos_of_neg_of_neg hb ht) hy]
  exact pos_of_mul_pos_right hpos (sq_nonneg _)

structure On (S : Set (V d)) : Prop where
  eq : ∀ x ∈ S, Q.value x = Q.level
  regular : ∀ x ∈ S, Q.normal x ≠ 0
  support : ∀ x ∈ S, ∀ y ∈ S, inner ℝ (Q.normal x) (y-x) ≤ 0
  curved : ∀ x ∈ S, ∀ u, u ≠ 0 → inner ℝ (Q.normal x) u = 0 → 0 < inner ℝ (Q.A u) u

variable {Q} {S : Set (V d)}

theorem On.positive (h : Q.On S)
    (hb : ∀ v, ¬ ∀ x ∈ S, 0 < inner ℝ (Q.normal x) v) (v : V d) (hv : v ≠ 0) :
    0 < inner ℝ (Q.A v) v := by
  obtain ⟨x,hx,hx'⟩ := not_forall₂.mp (hb v)
  obtain ⟨y,hy,hy'⟩ := not_forall₂.mp (hb (-v))
  rw [inner_neg_right,not_lt,neg_nonpos] at hy'
  rcases (le_of_not_gt hx').eq_or_lt with hz|hn
  · exact h.curved x hx v hv hz
  rcases hy'.eq_or_lt with hz|hp
  · exact h.curved y hy v hv hz.symm
  exact Q.positive_between ((h.eq y hy).trans (h.eq x hx).symm) (h.support x hx y hy)
    (h.curved x hx) hn hp

theorem center (hp : ∀ v, v ≠ 0 → 0 < inner ℝ (Q.A v) v) :
    ∃ o : V d, ∀ x, Q.normal x = Q.A (x-o) := by
  have hi := Caps.invertible Q.A rfl (by
    intro v hv
    by_contra hn
    have hh := hp v hn
    rw [hv,inner_zero_left] at hh
    exact lt_irrefl _ hh)
  obtain ⟨o,ho⟩ := hi.surjective (-Q.w)
  exact ⟨o,fun x => by rw [map_sub,ho,sub_neg_eq_add]; rfl⟩

theorem On.ellipsoid (h : Q.On S) (hb : ∀ v, ¬ ∀ x ∈ S, 0 < inner ℝ (Q.normal x) v) :
    ∃ (o : V d) (R : ℝ), 0 < R ∧
      (∀ v, v ≠ 0 → 0 < inner ℝ (Q.A v) v) ∧
      (∀ x, Q.normal x = Q.A (x-o)) ∧ ∀ x ∈ S, inner ℝ (Q.A (x-o)) (x-o) = R := by
  have hp := h.positive hb
  obtain ⟨o,ho⟩ := center hp
  have he (x : V d) (hx : x ∈ S) : inner ℝ (Q.A (x-o)) (x-o) = Q.level - Q.value o := by
    have eq := Q.expansion o (x-o)
    rw [add_sub_cancel,h.eq x hx,ho,sub_self,map_zero,inner_zero_left] at eq
    linarith
  refine ⟨o,_,?_,hp,ho,he⟩
  obtain ⟨x,hx,-⟩ := not_forall₂.mp (hb 0)
  rw [← he x hx]
  apply hp
  intro hz
  exact h.regular x hx (by rw [ho,hz,map_zero])

end Quadric
end MinkowskiBilliard.V3
