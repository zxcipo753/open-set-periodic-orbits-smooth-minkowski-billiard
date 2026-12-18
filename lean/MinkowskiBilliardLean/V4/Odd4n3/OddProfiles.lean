module

public import MinkowskiBilliardLean.V4.Odd4n3.OddCoordinate
public import MinkowskiBilliardLean.ProfileExtension

/-! The prescribed momenta determine compatible support profiles. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff
namespace MinkowskiBilliard

namespace V4.Many4n3
open Real Size
variable [sz : Size]

open Smoothing

def Matches (j : Idx) (h : ℝ → ℝ) : Prop :=
  ∀ᶠ s in 𝓝 (0:ℝ), h (tilt j s) = arc j s (ray j s) ∧
    deriv h (tilt j s) = arc j s (Jv j)

theorem local_profile (j : Idx) : ∃ h, Germ h ∧ Matches j h := by
  obtain ⟨g,he,hg⟩ := inverse_germ (tilt_smooth j) (tilt_zero j) (tilt_regular j)
  let h := fun t : ℝ => arc j (g t) (v j + t • Jv j)
  have hc : ∀ᶠ t in 𝓝 (0:ℝ), ContDiffAt ℝ ∞ h t := by
    filter_upwards [hg] with t ht
    exact ((arc_smooth j).contDiffAt.comp t ht).clm_apply
      (contDiffAt_const.add (contDiffAt_id.smul contDiffAt_const))
  have hm : Matches j h := by
    filter_upwards [he,(tilt_limit j).eventually hg,M_near j] with s hs hd hn
    refine ⟨by simp only [h,hs,ray_tilt],?_⟩
    have d₁ : HasDerivAt (arc j) (M j (g (tilt j s))) (g (tilt j s)) :=
      ((arc_smooth j).differentiable (by simp) _).hasDerivAt
    have d₂ := d₁.scomp (tilt j s) (hd.differentiableAt (by simp)).hasDerivAt
    have dr := (((hasDerivAt_id' (tilt j s)).smul_const (Jv j)).const_add (v j))
    have de : M j s (ray j s) = 0 := (kernel_line j s hn _).mpr ⟨1,(one_smul _ _).symm⟩
    refine (d₂.clm_apply dr).deriv.trans ?_
    simp only [smul_apply,smul_eq_mul,comp_apply,hs,← ray_tilt,de,mul_zero,one_smul,zero_add]
  have hm₀ := hm.self_of_nhds
  simp only [tilt_zero,ray_zero,arc_zero,innerSL_apply_apply,vv,real_inner_comm (Jv j),Jvv] at hm₀
  refine ⟨h,⟨hc,hm₀.1,hm₀.2,?_⟩,hm⟩
  have hd := ((smooth_deriv hc.self_of_nhds).differentiableAt (by simp)).hasDerivAt
  have hd' : HasDerivAt (deriv h) (deriv (deriv h) 0) (tilt j 0) := by simpa using hd
  have d₁ := hd'.comp 0 ((tilt_smooth j).self_of_nhds.differentiableAt (by simp)).hasDerivAt
  have d₂ : HasDerivAt (arc j) (M j 0) 0 :=
    ((arc_smooth j).differentiable (by simp) _).hasDerivAt
  have heq := d₁.unique ((d₂.clm_apply (hasDerivAt_const 0 (Jv j))).congr_of_eventuallyEq
    (hm.mono fun _ hx => hx.2))
  rw [map_zero,add_zero] at heq
  have hp := tilt_pos j
  rw [← heq] at hp
  exact pos_of_mul_pos_left (show 0 < deriv (deriv h) 0 * (deriv (tilt j) 0)^2 by
    linarith) (sq_nonneg _)

theorem profiles {r : ℝ} (hr : 0 < r) :
    ∃ c : ℝ, 0 < c ∧ ∃ H : Idx → ℝ → ℝ, ∀ j, StrongProfile (H j) ∧
      Matches j (H j) ∧ ∀ t, r ≤ |t| → H j t = c * circ t := by
  choose h hh hm using local_profile
  obtain ⟨c,hc,H,hH⟩ := extend_profiles h hh hr
  refine ⟨c,hc,H,fun i => ⟨(hH i).1,?_,(hH i).2.2⟩⟩
  filter_upwards [hm i,(tilt_limit i).eventually (eventually_eventually_nhds.mpr
    (hH i).2.1)] with s hs he
  have heq : H i =ᶠ[𝓝 (tilt i s)] h i := he
  exact ⟨heq.eq_of_nhds.trans hs.1,heq.deriv_eq.trans hs.2⟩

end V4.Many4n3
end MinkowskiBilliard
