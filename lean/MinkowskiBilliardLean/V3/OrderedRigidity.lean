module

public import MinkowskiBilliardLean.V3.OrderedGraph

/-! Explicit geometric estimates sufficient for the two remaining uniform bounds. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff
namespace MinkowskiBilliard.V3.Triangle


variable {d r : ℕ} {Ω : Set (V d)} {F : Gauge d} {a b c : State d}
  {A : Wall Ω a.1} {B : Wall Ω b.1} {C : Wall Ω c.1} {Z : Two d → U d}

def PlanarEstimates : Prop :=
  ∃ M : ℝ, ∀ δ : ℝ, 0 < δ → ∃ ε : ℝ, 0 < ε ∧
    ∀ {F : Gauge 2} {Ω : Set (V 2)} {a b c : State 2},
      SmoothNorm F → Circular.Close 4 ε F → Domain Ω →
      Step F Ω a b → Step F Ω b c → Step F Ω c a →
      ‖c.1-b.1‖ ≤ ‖a.1-c.1‖ → ‖a.1-c.1‖ ≤ ‖b.1-a.1‖ →
      ∀ (A : Wall Ω a.1) (B : Wall Ω b.1) (C : Wall Ω c.1) (Z : Two 2 → U 2),
        Stationary F A B C (graph Z) 0 3 → PlanarExpansion M δ (scaledRatio F A B C Z c.2)

def SpatialEstimates (d : ℕ) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ {F : Gauge d} {Ω : Set (V d)} {a b c : State d},
    SmoothNorm F → Circular.Close 3 ε F → Domain Ω →
    Step F Ω a b → Step F Ω b c → Step F Ω c a →
    ‖a.1-c.1‖ ≤ ‖b.1-a.1‖ → ‖b.1-a.1‖ ≤ ‖c.1-b.1‖ →
    ∀ (A : Wall Ω a.1) (B : Wall Ω b.1) (C : Wall Ω c.1) (Z : Two d → U d),
      Stationary F A B C (graph Z) 0 2 → TiltWitness F A B C Z

theorem planar_uniform (hp : PlanarEstimates) : ∃ ε : ℝ, 0 < ε ∧ Uniform 2 ε := by
  obtain ⟨M,hM⟩ := hp
  obtain ⟨δ,hδ,ht⟩ := exclude_planar M
  obtain ⟨ε,hε,he⟩ := hM δ hδ
  refine ⟨ε,hε,?_⟩
  intro F hF hcl Ω hΩ
  apply obstruction_of_orderLE (by decide) hF hΩ
  intro a hs
  by_contra hn
  obtain ⟨l,m,s,h₁,h₂,h⟩ := ordered_of_return (r := 2) (by decide) hΩ hF hs hn
  obtain ⟨a',b,c,ha,hb,hc,rfl,rfl,rfl,A,B,C,Z,hZ⟩ := h
  exact ht hF hΩ ha hb hc hZ (he hF hcl hΩ ha hb hc h₁ h₂ A B C Z hZ)

theorem spatial_uniform (hd : 3 ≤ d) (hp : SpatialEstimates d) :
    ∃ ε : ℝ, 0 < ε ∧ Uniform d ε := by
  obtain ⟨ε,hε,he⟩ := hp
  refine ⟨ε,hε,?_⟩
  intro F hF hcl Ω hΩ
  have hd' : 2 ≤ d := by omega
  apply obstruction_of_orderLE hd' hF hΩ
  intro a hs
  by_contra hn
  rw [controlOrder,ite_eq_right (by omega : d ≠ 2)] at hcl
  rw [returnOrder,ite_eq_right (by omega : d ≠ 2)] at hn
  obtain ⟨l,m,s,h₁,h₂,h⟩ := ordered_of_return (r := 1) hd' hΩ hF hs hn
  obtain ⟨a',b,c,ha,hb,hc,rfl,rfl,rfl,A,B,C,Z,hZ⟩ := (h.next hd' hΩ hF).next hd' hΩ hF
  exact exclude_tilt hd' hΩ hF ha hb hc hZ (he hF hcl hΩ ha hb hc h₁ h₂ A B C Z hZ)

theorem corollary_of_estimates (hp : PlanarEstimates) (hs : ∀ d, 3 ≤ d → SpatialEstimates d) :
    Corollary1 := by
  intro d hd
  have h : ∃ ε : ℝ, 0 < ε ∧ Uniform d ε := by
    rcases hd.eq_or_lt with e|e
    · subst d; exact planar_uniform hp
    exact spatial_uniform e (hs d e)
  obtain ⟨ε,he,hu⟩ := h
  exact ⟨ε,he,hu,dualUniform_of_uniform hd hu⟩

end MinkowskiBilliard.V3.Triangle
