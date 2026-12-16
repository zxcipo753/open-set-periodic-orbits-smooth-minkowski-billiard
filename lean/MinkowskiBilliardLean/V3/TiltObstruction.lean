module

public import MinkowskiBilliardLean.V3.SpatialTilt

/-! Quantitative tilt obstruction with a uniform absolute margin down to zero turn. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff
namespace MinkowskiBilliard.V3.Triangle


variable {d r : ℕ} {Ω : Set (V d)} {F : Gauge d} {a b c : State d}
  {A : Wall Ω a.1} {B : Wall Ω b.1} {C : Wall Ω c.1} {Z : Two d → U d}

def TiltTest (K : U d → U d → ℝ → ℝ) : Prop :=
  ∃ (u w : U d) (s R S : ℝ), s^2 ≤ 1 ∧ 1 ≤ R+S ∧
    |K u u 0 - (R+S+1)| ≤ 1/2 ∧ |K u w 0| ≤ 1/2 ∧
    |deriv (K u u) 0| ≤ 1/2 ∧
    |deriv (K u w) 0 - (s^2*(R+S-1)-(R+S+1))| ≤ 1/2

theorem TiltTest.impossible {K : U d → U d → ℝ → ℝ} (h : TiltTest K)
    (hs : ∃ k : ℝ, ∀ u w, deriv (K u w) 0 = k * K u w 0) : False := by
  obtain ⟨u,w,s,R,S,he,hl,h₁,h₂,h₃,h₄⟩ := h
  obtain ⟨k,hk⟩ := hs
  have hx : 3/2 ≤ K u u 0 := by linarith [(abs_le.mp h₁).1]
  have hy : deriv (K u w) 0 ≤ -(3/2) := by
    linarith [(abs_le.mp h₄).2,mul_le_mul_of_nonneg_right he (sub_nonneg.mpr hl)]
  rw [hk,abs_mul,abs_of_pos (show 0 < K u u 0 by linarith)] at h₃
  have h' : |deriv (K u w) 0| ≤ 1/2 := by
    rw [hk,abs_mul]
    exact (mul_le_mul_of_nonneg_left (show |K u w 0| ≤ K u u 0 by linarith) (abs_nonneg k)).trans h₃
  linarith [(abs_le.mp h').1]

def TiltWitness (F : Gauge d) {i j k : V d} (A : Wall Ω i) (B : Wall Ω j) (C : Wall Ω k)
    (Z : Two d → U d) : Prop :=
  ∃ (γ : ℝ → U d) (ρ : ℝ → ℝ), ContDiffAt ℝ ∞ γ 0 ∧ γ 0 = 0 ∧
    DifferentiableAt ℝ ρ 0 ∧ ρ 0 ≠ 0 ∧ TiltTest (tiltEntry F A B C Z γ ρ)

theorem exclude_tilt (hd : 2 ≤ d) (hΩ : Domain Ω) (hF : SmoothNorm F)
    (ha : Step F Ω a b) (hb : Step F Ω b c) (hc : Step F Ω c a)
    (h : Stationary F A B C (graph Z) 0 2) :
    ¬ TiltWitness F A B C Z := by
  rintro ⟨γ,ρ,hγ,hg,hρ,hp,ht⟩
  exact ht.impossible (tilt_rate hd hΩ hF ha hb hc h hγ hg hρ hp)

end MinkowskiBilliard.V3.Triangle
