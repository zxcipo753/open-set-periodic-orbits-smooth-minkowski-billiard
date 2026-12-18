module

public import MinkowskiBilliardLean.V4.Odd4n3.OddCaps
public import MinkowskiBilliardLean.ProfileNorm

/-! Gluing the even planar norm by summing the localized differences from a common circle. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff
namespace MinkowskiBilliard

namespace V4.Many4n3
open Real Size
variable [sz : Size]

open Smoothing

def adjustment (c : ℝ) (H : Idx → ℝ → ℝ) (x : V 2) (i : Idx) :=
  |along i x| * (H i (Smoothing.ratio (along i) (across i) x) -
    c * circ (Smoothing.ratio (along i) (across i) x))

def gaugeFn (c : ℝ) (H : Idx → ℝ → ℝ) (x : V 2) := c * ‖x‖ + ∑ i, adjustment c H x i

variable {r c : ℝ} {H : Idx → ℝ → ℝ} {x : V 2}

theorem gaugeFn_hom (a : ℝ) (x : V 2) : gaugeFn c H (a • x) = ‖a‖ * gaugeFn c H x := by
  by_cases ha : a = 0
  · simp [ha,gaugeFn,adjustment]
  rw [gaugeFn,gaugeFn,mul_add,Finset.mul_sum,norm_smul,mul_left_comm]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [adjustment,Smoothing.ratio,map_smul,smul_eq_mul,mul_div_mul_left _ _ ha,
    abs_mul,Real.norm_eq_abs,mul_assoc]

omit sz in
theorem norm_from_coord {L T : V 2 →L[ℝ] ℝ} (hsq : ‖x‖^2 = L x^2 + T x^2)
    (hx : L x ≠ 0) : ‖x‖ = |L x| * circ (Smoothing.ratio L T x) := by
  have he : ‖x‖ ^ 2 = (|L x| * circ (Smoothing.ratio L T x))^2 := by
    rw [hsq,mul_pow,sq_abs,circ_sq,Smoothing.ratio]
    field_simp
  exact (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (abs_nonneg _) (circ_pos _).le)).mp he

def Exterior (c r : ℝ) (H : Idx → ℝ → ℝ) : Prop :=
  ∀ i t, r ≤ |t| → H i t = c * circ t

theorem adjustment_zero (hout : Exterior c r H) {i : Idx} (hx : r * |along i x| < |across i x|) :
    adjustment c H x i = 0 := by
  by_cases h : along i x = 0
  · simp [adjustment,h]
  have ht : r ≤ |Smoothing.ratio (along i) (across i) x| := by
    rw [Smoothing.ratio,abs_div,le_div_iff₀ (abs_pos.mpr h)]
    exact hx.le
  rw [adjustment,hout _ _ ht,sub_self,mul_zero]

theorem adjustment_near (hout : Exterior c r H) {i : Idx}
    (hx : r * |along i x| < |across i x|) :
    ∀ᶠ y in 𝓝 x, adjustment c H y i = 0 := by
  have hc : Continuous (fun y => r * |along i y|) := continuous_const.mul (along i).continuous.abs
  exact (hc.continuousAt.eventually_lt (across i).continuous.abs.continuousAt hx).mono
    fun _ hy => adjustment_zero hout hy

theorem gaugeFn_cap (hout : Exterior c r H) (hs : Separated r) (hx : x ≠ 0)
    {j : Idx} (hj : Cap r j x) :
    gaugeFn c H =ᶠ[𝓝 x] (fun y =>
      |along j y| * H j (Smoothing.ratio (along j) (across j) y)) := by
  have he : ∀ᶠ y in 𝓝 x, ∀ i, i ≠ j → adjustment c H y i = 0 := by
    refine eventually_all.mpr fun i => ?_
    by_cases h : i = j
    · exact Eventually.of_forall fun _ hne => False.elim (hne h)
    exact (adjustment_near hout (hs j x hx hj i h)).mono fun _ hy _ => hy
  filter_upwards [he,(along j).continuous.continuousAt.eventually
    (isOpen_ne.mem_nhds (cap_ne hx hj))] with y hy hne
  rw [gaugeFn,Finset.sum_eq_single j (fun i _ hij => hy i hij) (by simp),
    norm_from_coord (coordinates_sq j y) hne,adjustment]
  ring

theorem circle_profile (hc : 0 < c) (hx : x ≠ 0) {f : V 2 → ℝ}
    (he : f =ᶠ[𝓝 x] (fun y => c * ‖y‖)) : LocalProfile f x := by
  have haux (L T : V 2 →L[ℝ] ℝ) (hne : L x ≠ 0)
      (sep : ∀ y, L y = 0 → T y = 0 → y = 0) (hsq : ∀ y, ‖y‖^2 = L y^2 + T y^2) :
      LocalProfile f x := by
    refine ⟨L,T,_,scaled_circ c hc,hne,sep,?_⟩
    filter_upwards [he,L.continuous.continuousAt.eventually
      (isOpen_ne.mem_nhds hne)] with y hy hn
    rw [hy,norm_from_coord (hsq y) hn,mul_left_comm]
  by_cases hn : along 0 x = 0
  · exact haux (across 0) (along 0) (fun hz => hx (coordinates_sep 0 x hn hz))
      (fun y h₁ h₂ => coordinates_sep 0 y h₂ h₁) (fun y => (coordinates_sq 0 y).trans (add_comm _ _))
  · exact haux (along 0) (across 0) hn (coordinates_sep 0) (coordinates_sq 0)

theorem gaugeFn_norm (hc : 0 < c) (hs : Separated r) (hh : ∀ i, StrongProfile (H i))
    (hout : Exterior c r H) :
    ∃ F : Gauge 2, SmoothNorm F ∧ (F : V 2 → ℝ) = gaugeFn c H := by
  apply profile_norm gaugeFn_hom
  intro y hy
  by_cases ha : ∃ j, Cap r j y
  · obtain ⟨j,hj⟩ := ha
    exact ⟨along j,across j,H j,hh j,cap_ne hy hj,coordinates_sep j,gaugeFn_cap hout hs hy hj⟩
  · have he : ∀ᶠ z in 𝓝 y, ∀ j, adjustment c H z j = 0 :=
      eventually_all.mpr fun j => adjustment_near hout (lt_of_not_ge fun h => ha ⟨j,h⟩)
    apply circle_profile hc hy
    filter_upwards [he] with z hz
    simp [gaugeFn,hz]

end V4.Many4n3
end MinkowskiBilliard
