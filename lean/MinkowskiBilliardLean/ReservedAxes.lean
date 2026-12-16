module

public import MinkowskiBilliardLean.CirclePalette

/-! Pairwise separation of all altered axes and avoidance of every protected circular direction. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff
namespace MinkowskiBilliard

namespace Circular

open Real

variable {m : ℕ}


open Caps

def Apart (x y : E m) := x ≠ y ∧ x ≠ -y

variable {x y : E m} {a c : Pair}

theorem Apart.symm (h : Apart x y) : Apart y x :=
  ⟨h.1.symm,fun he => h.2 (by rw [he,neg_neg])⟩

theorem Apart.nospan (h : Apart x y) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    x ∉ Submodule.span ℝ {y} := by
  intro he
  obtain ⟨r,hr⟩ := Submodule.mem_span_singleton.mp he
  have hn : |r| = 1 := by simpa only [norm_smul,Real.norm_eq_abs,hx,hy,mul_one] using congrArg norm hr
  rcases eq_or_eq_neg_of_abs_eq hn with rfl|rfl
  · rw [one_smul] at hr; exact h.1 hr.symm
  rw [neg_one_smul] at hr; exact h.2 hr.symm

theorem plane_apart (i : K m) (h : det a c ≠ 0) : Apart (plane i a) (plane i c) := by
  constructor
  · intro he; have := plane_inj i he; subst c; apply h; unfold det; ring
  intro he
  have h₁ : a.1 = -c.1 := by rw [← axis_plane i a,he,inner_neg_right,axis_plane]
  have h₂ : a.2 = -c.2 := by rw [← e_plane i a,he,inner_neg_right,e_plane]
  apply h; unfold det; rw [h₁,h₂]; ring

theorem distinct_planes {i j : K m} (hij : i ≠ j) (ha : a.2 ≠ 0) (c : Pair) :
    Apart (plane i a) (plane j c) := by
  constructor
  · intro he; apply ha; rw [← e_plane i a,he,e_disjoint hij]
  intro he
  apply ha
  rw [← e_plane i a,he,inner_neg_right,e_disjoint hij,neg_zero]

theorem upper_apart (i : K m) (ha : 0 < a.2) (hc : 0 < c.2) (h : a ≠ c) :
    Apart (plane i a) (plane i c) := by
  refine ⟨fun he => h (plane_inj i he),?_⟩
  intro he
  have hh : a.2 = -c.2 := by rw [← e_plane i a,he,inner_neg_right,e_plane]
  linarith

theorem special_unit (j : Index m) : ‖special j‖ = 1 := (loc_unit _ _).norm _

theorem special_apart {j l : Index m} (hne : j ≠ l) : Apart (special j) (special l) := by
  rcases j with ⟨⟨i,b⟩,w⟩
  rcases l with ⟨⟨k,c⟩,t⟩
  by_cases h : i = k
  · subst k
    apply upper_apart _ (loc_pos b w) (loc_pos c t)
    intro he
    obtain ⟨rfl,rfl⟩ := location_inj he
    contradiction
  exact distinct_planes h (loc_pos _ _).ne' _

theorem special_axes : Axes (special (m := m)) :=
  ⟨special_unit,fun i j h => (special_apart h.symm).nospan (special_unit j) (special_unit i)⟩

theorem plain_avoid (i : K m) (ha : Plain a) (j : Index m) :
    Apart (plane i a) (special j) := by
  rcases j with ⟨⟨k,b⟩,t⟩
  by_cases h : i = k
  · subst k
    change Apart (plane i a) (plane i (location b t))
    have hx := loc_fst b t
    have hy := (loc_pos b t).ne'
    rcases ha with rfl|rfl|rfl|rfl|rfl
    · exact plane_apart i (by simpa [east,det] using hy)
    · exact plane_apart i (by simpa [west,det] using hy)
    · exact plane_apart i (by simpa [north,det] using hx)
    · exact plane_apart i (by simpa [south,det] using hx)
    exact (upper_apart _ (loc_pos b t) (by norm_num [via]) (loc_not_via b t)).symm
  exact (distinct_planes (Ne.symm h) (loc_pos _ _).ne' a).symm

structure Radius (m : ℕ) (r : ℝ) : Prop where
  pos : 0 < r
  separate : Separated r (special (m := m))
  outside : ∀ i : K m, ∀ a, Plain a → Outside r special (plane i a)

theorem radius (m : ℕ) : ∃ r, Radius m r := by
  have hh (x : E m) (hx : x ∈ guard m) (j : Index m) : x ∉ Submodule.span ℝ {special j} := by
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hx
    obtain ⟨a,ha,rfl⟩ := hi
    have he : Plain a := by simpa [Plain] using ha
    exact (plain_avoid i he j).nospan (he.unit.norm i) (special_unit j)
  obtain ⟨r,hr,hs,ho⟩ := reserve special_axes (guard_finite m) hh
  exact ⟨r,hr,hs,fun i _ ha => ho _ (guard_mem i ha)⟩

end Circular
end MinkowskiBilliard
