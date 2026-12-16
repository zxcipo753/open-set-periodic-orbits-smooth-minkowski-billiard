module

public import MinkowskiBilliardLean.V3.SpatialCurvature

/-! Every entry of the scaled ambient form has the same infinitesimal multiplier. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff
namespace MinkowskiBilliard.V3.Triangle


variable {d r : ℕ} {Ω : Set (V d)} {F : Gauge d} {a b c : State d}
  {A : Wall Ω a.1} {B : Wall Ω b.1} {C : Wall Ω c.1} {Z : Two d → U d}

theorem common_rate {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {N : E → ℝ} {γ : ℝ → E} {ρ : ℝ → ℝ} (hn : ContDiffAt ℝ ∞ N 0) (hn₀ : N 0 ≠ 0)
    (hγ : ContDiffAt ℝ ∞ γ 0) (hg : γ 0 = 0) (hρ : DifferentiableAt ℝ ρ 0) (hp : ρ 0 ≠ 0) :
    ∃ k : ℝ, ∀ R : E → ℝ, ContDiffAt ℝ ∞ (fun y => R y / N y) 0 →
      VanishThrough (fun y => R y / N y - R 0 / N 0) 0 1 →
      deriv (fun t => ρ t * R (γ t)) 0 = k * (ρ 0 * R (γ 0)) := by
  let S := fun t => ρ t * N (γ t)
  have hn' : ContDiffAt ℝ ∞ N (γ 0) := by rwa [hg]
  have hs : DifferentiableAt ℝ S 0 := hρ.mul ((hn'.comp 0 hγ).differentiableAt (by simp))
  have h0 : S 0 ≠ 0 := mul_ne_zero hp (by rwa [hg])
  refine ⟨deriv S 0 / S 0,?_⟩
  intro R hr hv
  let K := fun y => R y / N y
  have hk : ContDiffAt ℝ ∞ K (γ 0) := by rwa [hg]
  have hd : HasDerivAt (K ∘ γ) 0 0 := by
    have hv' : VanishThrough (fun y => K y - K (γ 0)) (γ 0) 1 := by rw [hg]; exact hv
    have h := hv'.comp (hk.sub contDiffAt_const) hγ
    have hd := ((hk.comp 0 hγ).differentiableAt (by simp)).hasDerivAt
    have he : deriv (K ∘ γ) 0 = 0 :=
      ((hd.sub_const (K (γ 0))).deriv).symm.trans (DFunLike.congr_fun h.to_fderiv.zero_apply 1)
    rwa [he] at hd
  have he : (fun t => ρ t * R (γ t)) =ᶠ[𝓝 0] fun t => S t * (K ∘ γ) t := by
    filter_upwards [(hn'.comp 0 hγ).continuousAt.eventually_ne (show (N ∘ γ) 0 ≠ 0 by
      rw [comp_apply,hg]; exact hn₀)] with t ht
    change N (γ t) ≠ 0 at ht
    simp only [S,K,comp_apply]
    field_simp
  rw [he.deriv_eq,(hs.hasDerivAt.fun_mul hd).deriv,he.eq_of_nhds]
  field_simp
  ring

def tiltEntry (F : Gauge d) {i j k : V d} (A : Wall Ω i) (B : Wall Ω j) (C : Wall Ω k)
    (Z : Two d → U d) (γ : ℝ → U d) (ρ : ℝ → ℝ) (u w : U d) (t : ℝ) :=
  ρ t * ambientForm F A B C Z u w (γ t)

theorem tilt_rate (hd : 2 ≤ d) (hΩ : Domain Ω) (hF : SmoothNorm F)
    (ha : Step F Ω a b) (hb : Step F Ω b c) (hc : Step F Ω c a)
    (h : Stationary F A B C (graph Z) 0 2)
    {γ : ℝ → U d} {ρ : ℝ → ℝ} (hγ : ContDiffAt ℝ ∞ γ 0) (hg : γ 0 = 0)
    (hρ : DifferentiableAt ℝ ρ 0) (hp : ρ 0 ≠ 0) :
    ∃ k : ℝ, ∀ u w, deriv (tiltEntry F A B C Z γ ρ u w) 0 =
      k * tiltEntry F A B C Z γ ρ u w 0 := by
  let N := fun y => impulse F A B C (graph Z) (0,y) c.2
  have hτ : ContDiffAt ℝ ∞ (fun y : U d => ((0 : U d),y)) 0 := contDiffAt_const.prodMk contDiffAt_id
  have hN : ContDiffAt ℝ ∞ N 0 :=
    ((h.impulse_smooth hF ha hc).comp (f := fun y => (0,y)) 0 hτ).clm_apply contDiffAt_const
  obtain ⟨k,hk⟩ := common_rate hN (incoming_positive hF ha hc h).ne' hγ hg hρ hp
  refine ⟨k,fun u w => ?_⟩
  obtain ⟨hs,hv⟩ := ambient_jet hd hΩ hF ha hb hc h u w
  exact hk (ambientForm F A B C Z u w) hs hv

end MinkowskiBilliard.V3.Triangle
