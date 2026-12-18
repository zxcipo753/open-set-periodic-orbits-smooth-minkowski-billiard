module

public import MinkowskiBilliardLean.ProfileJets
public import MinkowskiBilliardLean.V4.Odd4n3.OddRadii

/-! The norm agrees locally with a single profile or with the circle, even at the cap boundaries. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff
namespace MinkowskiBilliard

namespace V4.Many4n3
open Real Size
variable [sz : Size]

open Smoothing

variable {r η : ℝ} {H : Idx → ℝ → ℝ} {x : V 2}

omit sz in
theorem cap_jets {f : V 2 → ℝ} {L T : V 2 →L[ℝ] ℝ} {h : ℝ → ℝ}
    (hh : StrongProfile h) (hc : WithinTwo η h) (hη : 0 < η)
    (he : f =ᶠ[𝓝 x] (fun y => |L y| * h (Smoothing.ratio L T y)))
    (hsq : ∀ y, ‖y‖^2 = L y^2 + T y^2) (hx : ‖x‖ = 1) (hn : L x ≠ 0)
    (ht : |Smoothing.ratio L T x| ≤ 1) :
    JetsNear (8*η) f (fun y => ‖y‖) x := by
  have aux (A B : V 2 →L[ℝ] ℝ) (hA : 0 < A x)
      (hu : ∀ y, ‖y‖^2 = A y^2 + B y^2) (hb : |Smoothing.ratio A B x| ≤ 1)
      (ha : f =ᶠ[𝓝 x] (fun y => |A y| * h (Smoothing.ratio A B y))) :
      JetsNear (8*η) f (fun y => ‖y‖) x := by
    refine (jet_bound hh hc hη hu hx hA hb).congr ?_ ?_
    · filter_upwards [ha,A.continuous.continuousAt.eventually (lt_mem_nhds hA)] with y hy hp
      rw [hy,abs_of_pos hp]; rfl
    · filter_upwards [A.continuous.continuousAt.eventually (lt_mem_nhds hA)] with y hp
      rw [norm_from_coord (hu y) (ne_of_gt hp),abs_of_pos hp]; rfl
  rcases hn.lt_or_gt with hn|hn
  · refine aux (-L) (-T) (neg_pos.mpr hn) (fun y => by simpa using hsq y) ?_ ?_
    · simpa [Smoothing.ratio] using ht
    · simpa [Smoothing.ratio] using he
  · exact aux L T hn hsq ht he

theorem gauge_jets (hr₁ : r ≤ 1) (hs : Separated r) (hη : 0 < η)
    (hout : Exterior 1 r H) (hh : ∀ i, StrongProfile (H i)) (hc : ∀ i, WithinTwo η (H i))
    (hx : ‖x‖ = 1) :
    JetsNear (8*η) (gaugeFn 1 H) (fun y => ‖y‖) x := by
  have hn : x ≠ 0 := by intro h; simp [h] at hx
  by_cases ha : ∃ j, Cap r j x
  · obtain ⟨j,hj⟩ := ha
    exact cap_jets (hh j) (hc j) hη (gaugeFn_cap hout hs hn hj) (coordinates_sq j)
      hx (cap_ne hn hj) ((cap_ratio hn hj).trans hr₁)
  have he : ∀ᶠ z in 𝓝 x, ∀ j, adjustment 1 H z j = 0 :=
    eventually_all.mpr fun j => adjustment_near hout (lt_of_not_ge fun h => ha ⟨j,h⟩)
  have hz : gaugeFn 1 H =ᶠ[𝓝 x] fun y => ‖y‖ := by
    filter_upwards [he] with z hz
    simp [gaugeFn,hz]
  intro k _
  rw [(hz.iteratedFDeriv (𝕜 := ℝ) k).eq_of_nhds,dist_self]
  positivity

theorem small_caps : ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ Separated r := by
  obtain ⟨r,hr,hs⟩ := caps_exist
  refine ⟨min r 1,lt_min hr zero_lt_one,min_le_right _ _,?_⟩
  intro j x hx hj i hij
  have hb (k : Idx) := mul_le_mul_of_nonneg_right (min_le_left r (1:ℝ)) (abs_nonneg (along k x))
  exact (hb i).trans_lt (hs j x hx (le_trans hj (hb j)) i hij)

theorem approximant {B : ℝ} (hB : CutoffBound B) (hsmall : 4*B*allowance < 1/8) :
    ∃ F : Gauge 2, SmoothNorm F ∧ (∃ Ω, Table Ω ∧ Convex ℝ Ω ∧ OpenFamily F Ω count) ∧
      ∀ x, ‖x‖ = 1 → JetsNear (8*(4*B*allowance)) F (fun y => ‖y‖) x := by
  obtain ⟨r,hr,hr₁,hs⟩ := small_caps
  choose h hh hm using local_profile
  choose H hH he hout hb using fun j => close_extension hB hr hr₁ allowance_pos
    hsmall (hh j) (radius_error j (hh j) (hm j))
  have hh' (j : Idx) : StrongProfile (H j) ∧ Matches j (H j) ∧
      ∀ t, r ≤ |t| → H j t = 1 * circ t := by
    refine ⟨hH j,?_,fun t ht => by rw [hout j t ht,one_mul]⟩
    filter_upwards [hm j,(tilt_limit j).eventually (eventually_eventually_nhds.mpr (he j))]
      with s h₁ h₂
    have heq : H j =ᶠ[𝓝 (tilt j s)] h j := h₂
    exact ⟨heq.eq_of_nhds.trans h₁.1,heq.deriv_eq.trans h₁.2⟩
  obtain ⟨F,hF,hf,hd⟩ := gauge_dual hr hs zero_lt_one hh'
  refine ⟨F,hF,convex_family_of_dual hF hd,fun x hx => ?_⟩
  rw [hf]
  have hpos := zero_lt_one.trans_le hB.1
  exact gauge_jets hr₁ hs (by have := allowance_pos; positivity)
    (fun i => (hh' i).2.2) hH hb hx

end V4.Many4n3
end MinkowskiBilliard
