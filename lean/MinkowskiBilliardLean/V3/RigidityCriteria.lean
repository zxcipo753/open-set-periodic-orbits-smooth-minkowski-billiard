module

public import MinkowskiBilliardLean.V3.SpatialSharp

/-! Equivalent local tests for the two rigidity statements. All comparisons
use the specified orders of closeness and the original collision space. -/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace MinkowskiBilliard.V3
namespace Triangle

/-- In dimensions at least three a single nonzero cubic evaluation on
the maximal Hessian kernel suffices. In the plane test order three. -/
def LocalTest (d : ℕ) (ε : ℝ) : Prop :=
  ∀ F : Gauge d, SmoothNorm F → Circular.Close (controlOrder d) ε F →
    ∀ Ω, Domain Ω → ∀ a ∈ triangles F Ω, ∀ b c,
      Step F Ω a b → Step F Ω b c → Step F Ω c a →
      ∀ (A : Wall Ω a.1) (B : Wall Ω b.1) (C : Wall Ω c.1),
        if d = 2 then ¬ ∃ Z, Stationary F A B C (graph Z) 0 3
        else MaxKernel (length F A B C) → ¬ CubicZero (length F A B C)

theorem local_iff_uniform {d : ℕ} (hd : 2 ≤ d) (ε : ℝ) :
    LocalTest d ε ↔ Uniform d ε := by
  constructor
  · intro ht F hF he Ω hΩ
    apply obstruction_of_orderLE hd hF hΩ
    intro a ha
    obtain ⟨h₁,h₂,h₃⟩ := Polar.three_steps ha
    obtain ⟨A⟩ := wall_exists hd hΩ h₁.1.1
    obtain ⟨B⟩ := wall_exists hd hΩ h₂.1.1
    obtain ⟨C⟩ := wall_exists hd hΩ h₃.1.1
    have hn := ht F hF he Ω hΩ a ha _ _ h₁ h₂ h₃ A B C
    by_contra ho
    unfold returnOrder at ho
    split at hn
    · rw [ite_eq_left (by assumption)] at ho
      exact hn ((stationary_iff hd hF hΩ ha h₁ h₂ h₃ A B C).mp ho)
    rw [ite_eq_right (by assumption)] at ho
    obtain ⟨hk,hc⟩ := (second_agreement hd hF hΩ h₁ h₂ h₃ A B C ha).mp ho
    exact hn hk hc
  intro hu F hF he Ω hΩ a ha b c h₁ h₂ h₃ A B C
  have ho := (hu F hF he Ω hΩ).2.1 _ ha
  unfold returnOrder at ho
  split
  · rw [ite_eq_left (by assumption)] at ho
    exact fun hz => (stationary_iff hd hF hΩ ha h₁ h₂ h₃ A B C).mpr hz ho
  rw [ite_eq_right (by assumption)] at ho
  exact fun hk hc => (second_agreement hd hF hΩ h₁ h₂ h₃ A B C ha).mpr ⟨hk,hc⟩ ho

def PlanarExamples : Prop :=
  ∀ k : ℕ, ∀ ε : ℝ, 0 < ε → ∃ G : Gauge 2, SmoothNorm G ∧ Circular.Close k ε G ∧
    ∃ T, Domain T ∧ Positive T ∧ ∃ a ∈ triangles G T, ∃ b c,
      Step G T a b ∧ Step G T b c ∧ Step G T c a ∧
      ∃ (A : Wall T a.1) (B : Wall T b.1) (C : Wall T c.1),
        MaxKernel (length G A B C) ∧ CubicZero (length G A B C)

theorem examples_of_sharp (h : Sharp 2) : PlanarExamples := by
  intro k ε hε
  obtain ⟨F,hF,hl,h⟩ := h
  have hall : ∀ᶠ n in atTop, Circular.Close k ε (F n) := by
    have hj : ∀ᶠ n in atTop, ∀ i : Fin (k+1),
        ∀ x ∈ Metric.sphere (0:V 2) 1, dist (iteratedFDeriv ℝ i.val (F n) x)
          (iteratedFDeriv ℝ i.val (fun y : V 2 => ‖y‖) x) < ε := by
      apply eventually_all.mpr
      intro i
      filter_upwards [Metric.tendstoUniformlyOn_iff.mp (hl i.val) ε hε] with n hn x hx
      rw [dist_comm]
      exact hn x hx
    exact hj.mono fun _ hn x hx i hi => hn ⟨i,Nat.lt_succ_of_le hi⟩ _ hx
  obtain ⟨n,hn⟩ := hall.exists
  obtain ⟨T,hT,hp,a,ha,⟨D,φ,hφ,x,hx,e⟩,_,hv⟩ := h n
  obtain ⟨h₁,h₂,h₃⟩ := Polar.three_steps ha
  obtain ⟨A⟩ := wall_exists (by decide) hT h₁.1.1
  obtain ⟨B⟩ := wall_exists (by decide) hT h₂.1.1
  obtain ⟨C⟩ := wall_exists (by decide) hT h₃.1.1
  refine ⟨F n,hF n,hn,T,hT,hp,a,ha,_,_,h₁,h₂,h₃,A,B,C,?_⟩
  apply (second_agreement (by decide) (hF n) hT h₁ h₂ h₃ A B C ha).mp
  intro ho
  obtain ⟨j,_,hj,hj'⟩ := (ho D φ hφ x hx e).2
  exact hj' (hv D φ hφ x hx e j (show j < 3 from Nat.lt_succ_of_le hj))

end Triangle
open Triangle

theorem corollary_iff_local : Corollary1 ↔
    ∀ d : ℕ, 2 ≤ d → ∃ ε : ℝ, 0 < ε ∧ LocalTest d ε := by
  constructor
  · intro h d hd
    obtain ⟨ε,he,hu,-⟩ := h d hd
    exact ⟨ε,he,(local_iff_uniform hd ε).mpr hu⟩
  intro h d hd
  obtain ⟨ε,he,ht⟩ := h d hd
  have hu := (local_iff_uniform hd ε).mp ht
  exact ⟨ε,he,hu,dualUniform_of_uniform hd hu⟩

theorem rigidity_iff : Theorem3 ↔ Corollary1 ∧ PlanarExamples := by
  constructor
  · intro h
    exact ⟨corollary_1_of_theorem_3 h,examples_of_sharp (h 2 (by decide)).2⟩
  rintro ⟨hc,hp⟩ d hd
  obtain ⟨ε,he,hu,-⟩ := hc d hd
  refine ⟨⟨ε,he,hu⟩,?_⟩
  rcases hd.eq_or_lt with e|h
  · subst d
    apply sharp_of_perimeter hd he hu
    intro k δ hδ
    obtain ⟨G,hG,hg,T,hT,hc',a,ha,b,c,h₁,h₂,h₃,A,B,C,hk,hz⟩ := hp k δ hδ
    exact ⟨G,hG,hg,T,hT,hc',a,ha,b,c,h₁,h₂,h₃,A,B,C,hk,fun _ => hz⟩
  exact spatial_sharp h

end MinkowskiBilliard.V3
