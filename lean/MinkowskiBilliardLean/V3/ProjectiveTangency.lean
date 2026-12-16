module

public import MinkowskiBilliardLean.V3.PlanarObstruction

/-! A finite obstruction to the projective tangency identity.
Normalize the source graph to t² + b t⁴ + c t⁵ + d t⁶. The first
five nonconstant coefficients impose two quadrics on the other contact. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff
namespace MinkowskiBilliard.V3.Planar.Projective

def Constraints (b c d x y : ℝ) :=
  ∃ z B r u : ℝ, z ≠ 0 ∧ r*y - 2*z = 0 ∧ -B - 2*r*x + u*y = 0 ∧
    -4*b*z + r - 2*u*x = 0 ∧ -3*B*b - 4*b*r*x + b*u*y - 5*c*z + u = 0 ∧
    -4*B*c + 3*b*r - 6*b*u*x - 5*c*r*x + c*u*y - 6*d*z = 0

def first (b c x y : ℝ) := (1-2*b*y)^2 + 4*b*x^2 - 5*c*x*y
def second (b c d x y : ℝ) := 4*b^2*x*y + 2*b*c*y^2 + 2*c*x^2 - c*y - 2*d*x*y

theorem quadrics {b c d x y : ℝ} (h : Constraints b c d x y) :
    first b c x y = 0 ∧ second b c d x y = 0 := by
  obtain ⟨z,B,r,u,hz,h₁,h₂,h₃,h₄,h₅⟩ := h
  have hr : r ≠ 0 := fun e => hz (by rw [e] at h₁; linarith)
  constructor
  · apply (mul_eq_zero.mp (show r * first b c x y = 0 from ?_)).resolve_left hr
    unfold first
    linear_combination 2*x*h₄ - 6*b*x*h₂ - (2*b*y-1)*h₃ - (-4*b^2*y+2*b+5*c*x)*h₁
  apply (mul_eq_zero.mp (show (3*r) * second b c d x y = 0 from ?_)).resolve_left
    (mul_ne_zero (by norm_num) hr)
  unfold second
  linear_combination 2*x*h₅ - 8*c*x*h₂ - (6*b*x+3*c*y)*h₃ - (-12*b^2*x-6*b*c*y+6*d*x)*h₁

open Polynomial

def eliminant (b c d k : ℝ) : Polynomial ℝ :=
  C (4*b^2-2*d) * (C c * (1-C (2*b)*X)) * (C k*X) * X +
    C (2*c) * (C c * (1-C (2*b)*X))^2 + (C (2*b*c)*X^2-C c*X) * (C k*X)^2

theorem eliminant_zero {b c d x y : ℝ} (h : Constraints b c d x y) :
    (eliminant b c d (8*b^3-4*b*d+5*c^2)).IsRoot y := by
  let k := 8*b^3-4*b*d+5*c^2
  obtain ⟨h₁,h₂⟩ := quadrics h
  have he : c * (1-2*b*y) = k*y*x := by
    unfold first at h₁
    unfold second at h₂
    unfold k
    linear_combination c*h₁ - 2*b*h₂
  change eval y (eliminant b c d k) = 0
  simp only [eliminant,eval_add,eval_sub,eval_mul,eval_C,eval_X,eval_one,eval_pow,he]
  unfold second at h₂
  linear_combination (k*y)^2*h₂

theorem avoid {α : Type} {l : Filter α} {x y : α → ℝ}
    (hl : ∀ a b c : ℝ, b ≠ 0 ∨ c ≠ 0 → ∀ᶠ t in l, a + b*x t + c*y t ≠ 0)
    (b c d : ℝ) : ∀ᶠ t in l, ¬ Constraints b c d (x t) (y t) := by
  by_cases hc : c = 0
  · subst c
    have hh (t) (ht : Constraints b 0 d (x t) (y t)) : (1 - 2*b*y t)^2 = -4*b*(x t)^2 := by
      have hh := (quadrics ht).1
      unfold first at hh
      linarith
    by_cases hb : b = 0
    · subst b
      exact Eventually.of_forall fun t ht => by simpa using hh t ht
    let r := Real.sqrt (-4*b)
    have hn : -2*b ≠ 0 := by exact mul_ne_zero (by norm_num) hb
    filter_upwards [hl 1 r (-2*b) (Or.inr hn),hl 1 (-r) (-2*b) (Or.inr hn)] with t h1 h2 ht
    have he : (1-2*b*y t)^2 = (r*x t)^2 := by
      rw [mul_pow,hh t ht]
      rcases le_total 0 (-4*b) with h'|h'
      · rw [Real.sq_sqrt h']
      have hz := le_antisymm (mul_nonpos_of_nonpos_of_nonneg h' (sq_nonneg (x t)))
        ((hh t ht).symm.trans_ge (sq_nonneg _))
      rw [hz,show r = 0 from Real.sqrt_eq_zero_of_nonpos h',zero_pow (by decide : 2 ≠ 0),zero_mul]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with he|he
    · exact h2 (by linarith)
    exact h1 (by linarith)
  let q := eliminant b c d (8*b^3-4*b*d+5*c^2)
  have hq : q ≠ 0 := by
    intro he
    have hv := congrArg (Polynomial.eval (0:ℝ)) he
    simp [q,eliminant,hc] at hv
  have hv : ∀ᶠ t in l, ∀ a ∈ {x | q.IsRoot x}, -a + 0*x t + 1*y t ≠ 0 :=
    (finite_setOfPred_isRoot hq).eventually_all.mpr fun a _ => hl (-a) 0 1 (Or.inr one_ne_zero)
  filter_upwards [hv] with t ht h
  exact ht _ (eliminant_zero h) (by ring)

theorem finite_targets {α : Type} {S : Set α} {x y : α → ℝ}
    (hl : ∀ a b c : ℝ, b ≠ 0 ∨ c ≠ 0 → {t ∈ S | a + b*x t + c*y t = 0}.Finite)
    {b c d : ℝ} (h : ∀ t ∈ S, Constraints b c d (x t) (y t)) : S.Finite := by
  have hh : ∀ᶠ t in cofinite ⊓ 𝓟 S, ¬ Constraints b c d (x t) (y t) := by
    apply avoid
    intro a b c h
    filter_upwards [mem_inf_of_left (show {t ∈ S | a+b*x t+c*y t = 0}ᶜ ∈ cofinite from
      (hl a b c h).compl_mem_cofinite),mem_inf_of_right (mem_principal_self S)] with t ht ht'
    exact fun he => ht ⟨ht',he⟩
  rw [eventually_inf_principal] at hh
  exact (show Sᶜ ∈ cofinite from hh.mono fun t ht hs => ht hs (h t hs)) |>
    fun he => by simpa using (mem_cofinite.mp he)

end MinkowskiBilliard.V3.Planar.Projective
