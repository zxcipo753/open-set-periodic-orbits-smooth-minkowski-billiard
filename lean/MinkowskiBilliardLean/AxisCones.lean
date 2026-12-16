module

public import MinkowskiBilliardLean.ChartNorm

/-! Pairwise disjoint neighborhoods of finitely many unoriented axes in any dimension. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff
namespace MinkowskiBilliard

namespace Caps
open Real Smoothing

variable {d : ℕ} {x v : V d} {f g : V d → ℝ}

open Shear

variable {I : Type} [Fintype I] {u : I → V d} {r c : ℝ} {i j : I}


def Axes (u : I → V d) : Prop :=
  (∀ i, ‖u i‖ = 1) ∧ ∀ i j, i ≠ j → u j ∉ Submodule.span ℝ {u i}

def side (v y : V d) := coord (height v) (base v) y

def Cone (r : ℝ) (v x : V d) := ‖base v x‖ ≤ r * |height v x|

def Separated (r : ℝ) (u : I → V d) : Prop :=
  ∀ j x, x ≠ 0 → Cone r (u j) x → ∀ i, i ≠ j → r * |height (u i) x| < ‖base (u i) x‖

theorem separate (v x : V d) (hl : height v x = 0) (ht : base v x = 0) : x = 0 := by
  simpa [hl,ht] using (Shear.split v x).symm

theorem cone_ne (hx : x ≠ 0) (h : Cone r v x) : height v x ≠ 0 := by
  intro he
  apply hx (separate v x he _)
  simpa [Cone,he] using h

theorem side_norm (v x : V d) : ‖side v x‖ = ‖base v x‖ / |height v x| := by
  rw [side,coord,norm_smul,Real.norm_eq_abs,abs_inv,div_eq_inv_mul]

theorem norm_from_side (hv : ‖v‖ = 1) (hh : height v x ≠ 0) :
    ‖x‖ = |height v x| * bowl 1 (side v x) := by
  have e := pythagoras hv x 0
  rw [zero_smul,sub_zero,sub_zero] at e
  rw [← sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (abs_nonneg _) (bowl_pos one_pos _).le),e,
    mul_pow,bowl_sq,side_norm v x,div_pow,sq_abs]
  field_simp
  ring

omit [Fintype I] in
theorem Axes.cross (h : Axes u) (hne : i ≠ j) : base (u i) (u j) ≠ 0 := by
  intro he
  apply h.2 i j hne
  exact Submodule.mem_span_singleton.mpr ⟨_,by simpa [he] using Shear.split (u i) (u j)⟩

theorem Axes.separated (h : Axes u) : ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ Separated r u := by
  let y := fun (j : I) (p : ℝ × V d) => u j + p.2
  have hc : ∀ᶠ p in 𝓝 ((0,0) : ℝ × V d), ∀ i j, i ≠ j →
      p.1 * |height (u i) (y j p)| < ‖base (u i) (y j p)‖ := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases e : i = j
    · exact Eventually.of_forall fun p hne => False.elim (hne e)
    have hy : Continuous (y j) := by unfold y; fun_prop
    have hp := (continuous_fst.mul ((height (u i)).continuous.comp hy).abs).continuousAt
      (x := ((0,0) : ℝ × V d))
    have hq := ((base (u i)).continuous.comp hy).norm.continuousAt (x := ((0,0) : ℝ × V d))
    have he := hp.eventually_lt hq (by simpa [y] using norm_pos_iff.mpr (h.cross e))
    exact he.mono fun p ht _ => ht
  obtain ⟨ε,hε,hs⟩ := Metric.mem_nhds_iff.mp hc
  let r := min (ε/2) 1
  have hr : 0 < r := by unfold r; positivity
  have hr' : r < ε := (min_le_left _ _).trans_lt (by linarith)
  refine ⟨r,hr,min_le_right _ _,?_⟩
  intro j x hx hj i hij
  let z := side (u j) x
  have hn := cone_ne hx hj
  have hz : ‖z‖ ≤ r := (side_norm (u j) x).trans_le ((div_le_iff₀ (abs_pos.mpr hn)).mpr hj)
  have hb : (r,z) ∈ Metric.ball ((0,0) : ℝ × V d) ε := by
    simp only [Metric.mem_ball,Prod.dist_eq,Real.norm_eq_abs,max_lt_iff,abs_of_pos hr,
      dist_zero_right]
    exact ⟨hr',hz.trans_lt hr'⟩
  have hh : r*|height (u i) (y j (r,z))| < ‖base (u i) (y j (r,z))‖ := hs hb i j hij
  have hx' : x = height (u j) x • y j (r,z) := by
    simp only [y,z,side,coord,smul_add,smul_inv_smul₀ hn,add_comm _ (base (u j) x),Shear.split]
  rw [hx',map_smul,map_smul,smul_eq_mul,norm_smul,Real.norm_eq_abs,abs_mul,mul_left_comm]
  exact mul_lt_mul_of_pos_left hh (abs_pos.mpr hn)

end Caps
end MinkowskiBilliard
