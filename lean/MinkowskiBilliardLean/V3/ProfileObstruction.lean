module

public import MinkowskiBilliardLean.V3.PlanarPath

/-! The normalized planar estimates contradict stationarity at a single triangular state. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff
namespace MinkowskiBilliard.V3.Triangle


variable {r : ℕ} {Ω : Set (V 2)} {F : Gauge 2} {a b c : State 2}
  {A : Wall Ω a.1} {B : Wall Ω b.1} {C : Wall Ω c.1} {Z : Two 2 → U 2}

/-- Scalar data to be obtained from the normalized angular coordinates.
The estimates on the remainder concern only the selected ray. -/
def PlanarExpansion (M δ : ℝ) (K : U 2 → ℝ) : Prop :=
  ∃ (γ : ℝ → U 2) (a u R : ℝ → ℝ) (x t v ε η m : ℝ),
    ContDiffAt ℝ ∞ γ x ∧ γ x = 0 ∧
    (fun y => m * K (γ y)) =ᶠ[𝓝 x] PlanarGap.profile η a + R ∧
    0 < a x ∧ a x ≤ 11/10 ∧ 0 < t ∧ t ≤ 11/20 ∧ x = a x * t ∧
    (∀ᶠ y in 𝓝 x, HasDerivAt a (u y) y) ∧ HasDerivAt u v x ∧
    0 ≤ ε ∧ ε < δ ∧ |η| < δ ∧
    |t * u x - t| ≤ M * (a x + ε) ∧ |a x * t^2 * v| ≤ M * (a x + ε) ∧
    (∀ᶠ y in 𝓝 x, DifferentiableAt ℝ R y) ∧ DifferentiableAt ℝ (deriv R) x ∧
    |deriv R x| < δ * a x ∧ |deriv (deriv R) x| < δ

theorem exclude_planar (M : ℝ) : ∃ δ : ℝ, 0 < δ ∧
    ∀ {Ω : Set (V 2)} {F : Gauge 2} {a b c : State 2}
      {A : Wall Ω a.1} {B : Wall Ω b.1} {C : Wall Ω c.1} {Z : Two 2 → U 2},
    SmoothNorm F → Domain Ω → Step F Ω a b → Step F Ω b c → Step F Ω c a →
    Stationary F A B C (graph Z) 0 3 →
    ¬ PlanarExpansion M δ (scaledRatio F A B C Z c.2) := by
  obtain ⟨δ,hδ,h⟩ := PlanarGap.nonflat_profile M
  refine ⟨δ,hδ,?_⟩
  intro Ω F a b c A B C Z hF hΩ ha hb hc hs hp
  obtain ⟨γ,f,u,R,x,t,v,ε,η,m,hγ,hx,he,hf,hf',ht,ht',heq,hu,hv,hε,hε',hη,hh,hj,hr,hr',hd,hd'⟩ := hp
  obtain ⟨h₁,h₂⟩ := flat_path hF hΩ ha hb hc hs hγ hx m
  rw [he.deriv_eq] at h₁
  rw [he.deriv.deriv_eq] at h₂
  exact (h hf hf' ht ht' heq hu hv hε hε' hη hh hj hr hr' hd hd').elim
    (fun hn => hn h₁) (fun hn => hn h₂)

end MinkowskiBilliard.V3.Triangle
