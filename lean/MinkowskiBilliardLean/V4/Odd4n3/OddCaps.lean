module

public import MinkowskiBilliardLean.V4.Odd4n3.OddProfiles
public import MinkowskiBilliardLean.Perspective

/-! Disjoint projective neighborhoods of the unoriented normal lines. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff
namespace MinkowskiBilliard

namespace V4.Many4n3
open Real Size
variable [sz : Size]

open Smoothing

def along (j : Idx) : V 2 →L[ℝ] ℝ := innerSL ℝ (v j)
def across (j : Idx) : V 2 →L[ℝ] ℝ := innerSL ℝ (Jv j)

theorem coordinates (j : Idx) (x : V 2) :
    along j x • v j + across j x • Jv j = x := basis_v j x

theorem coordinates_sep (j : Idx) (x : V 2) (hx : along j x = 0) (ht : across j x = 0) :
    x = 0 := by simpa [hx,ht] using (coordinates j x).symm

theorem coordinates_sq (j : Idx) (x : V 2) :
    ‖x‖ ^ 2 = along j x ^ 2 + across j x ^ 2 := by
  have he := congrArg (fun z => inner ℝ z x) (coordinates j x)
  simp only [inner_add_left,real_inner_smul_left,real_inner_self_eq_norm_sq] at he
  simpa only [sq,along,across,innerSL_apply_apply] using he.symm

theorem across_ne {i j : Idx} (h : i ≠ j) : across i (v j) ≠ 0 := by
  intro he
  have hy := coordinates i (v j)
  rw [he,zero_smul,add_zero] at hy
  exact v_separated (Ne.symm h) _ hy.symm

theorem along_ray (j : Idx) (s : ℝ) : along j (ray j s) = 1 := projective_normal j s

theorem across_ray (j : Idx) (s : ℝ) : across j (ray j s) = tilt j s := by
  rw [ray_tilt,map_add,map_smul,across,innerSL_apply_apply,innerSL_apply_apply,Jvv,JvJv]
  simp

def Cap (r : ℝ) (j : Idx) (x : V 2) := |across j x| ≤ r * |along j x|

def Separated (r : ℝ) : Prop :=
  ∀ j x, x ≠ 0 → Cap r j x → ∀ i, i ≠ j → r * |along i x| < |across i x|

theorem cap_ne {r : ℝ} {j : Idx} {x : V 2} (hx : x ≠ 0) (h : Cap r j x) :
    along j x ≠ 0 := by
  intro he
  apply hx (coordinates_sep j x he _)
  simpa [Cap,he] using h

theorem cap_ratio {r : ℝ} {j : Idx} {x : V 2} (hx : x ≠ 0) (h : Cap r j x) :
    |Smoothing.ratio (along j) (across j) x| ≤ r := by
  rw [Smoothing.ratio, abs_div, div_le_iff₀ (abs_pos.mpr (cap_ne hx h))]
  exact h

theorem caps_exist : ∃ r : ℝ, 0 < r ∧ Separated r := by
  let y := fun (j : Idx) (p : ℝ × ℝ) => v j + p.2 • Jv j
  have hc : ∀ᶠ p in 𝓝 ((0,0) : ℝ × ℝ), ∀ i j, i ≠ j →
      p.1 * |along i (y j p)| < |across i (y j p)| := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases h : i = j
    · exact Eventually.of_forall fun p hne => False.elim (hne h)
    have hy : Continuous (y j) := by unfold y; fun_prop
    have hp := (continuous_fst.mul ((along i).continuous.comp hy).abs).continuousAt
      (x := ((0,0) : ℝ × ℝ))
    have hq := ((across i).continuous.comp hy).abs.continuousAt (x := ((0,0) : ℝ × ℝ))
    have he := hp.eventually_lt hq (by simpa [y] using abs_pos.mpr (across_ne h))
    exact he.mono fun p ht _ => ht
  obtain ⟨ε,hε,hs⟩ := Metric.mem_nhds_iff.mp hc
  let r := ε/2
  have hr : 0 < r := by unfold r; positivity
  refine ⟨r,hr,?_⟩
  intro j x hx h i hij
  let t := Smoothing.ratio (along j) (across j) x
  have ht : |t| ≤ r := cap_ratio hx h
  have hb : (r,t) ∈ Metric.ball ((0,0) : ℝ × ℝ) ε := by
    simp only [Metric.mem_ball,Prod.dist_eq,Real.dist_eq,sub_zero,max_lt_iff,abs_of_pos hr]
    exact ⟨by unfold r; linarith,ht.trans_lt (by unfold r; linarith)⟩
  have hlt : r * |along i (y j (r,t))| < |across i (y j (r,t))| := hs hb i j hij
  have hne := cap_ne hx h
  have hx' : x = along j x • y j (r,t) := by
    simp only [y,smul_add,smul_smul,t,Smoothing.ratio,mul_div_cancel₀ _ hne,coordinates]
  rw [hx',map_smul,map_smul,smul_eq_mul,smul_eq_mul,abs_mul,abs_mul,mul_left_comm]
  exact mul_lt_mul_of_pos_left hlt (abs_pos.mpr hne)

end V4.Many4n3
end MinkowskiBilliard
