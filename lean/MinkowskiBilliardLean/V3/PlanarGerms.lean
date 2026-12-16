module

public import MinkowskiBilliardLean.V3.PlanarSpec
public import MinkowskiBilliardLean.V3.ReturnJets
public import Mathlib.Analysis.Analytic.Order

/-! Analytic uniqueness and the passage from almost-everywhere rigidity to the two ovals. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
namespace MinkowskiBilliard.V3.Planar

theorem analytic_germs_of_jets {f g : Arcs} (h : ∀ k, SameJet f g k)
    (hf : ∀ i, AnalyticAt ℝ (f i) 0) (hg : ∀ i, AnalyticAt ℝ (g i) 0) :
    ∀ i, f i =ᶠ[𝓝 0] g i := by
  intro i
  have ht : analyticOrderAt (fun x => f i x - g i x) 0 = ⊤ := by
    apply ENat.eq_top_iff_forall_ge.mpr
    intro n
    rw [natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero ((hf i).fun_sub (hg i))]
    intro j hj
    rw [iteratedDeriv_fun_sub (hf i).contDiffAt (hg i).contDiffAt, h n i j hj.le, sub_self]
  exact (analyticOrderAt_eq_top.mp ht).mono fun _ he => sub_eq_zero.mp he

/-- The induction on jets can be proved separately from the analytic conclusion. -/
theorem determines_of_succ {Good : (Idx → P) → Axis → Arcs → Prop}
    (step : ∀ X b f g, Good X b f → Good X b g → ∀ k ≥ 4,
      SameJet f g k → ∀ i, iteratedDeriv (k+1) (f i) 0 = iteratedDeriv (k+1) (g i) 0) :
    Determines Good := by
  intro X b f g hf hg h4
  have hall (k : ℕ) : SameJet f g k := by
    induction k with
    | zero => exact fun i j hj => h4 i j (by omega)
    | succ k ih =>
      intro i j hj
      rcases lt_or_eq_of_le hj with h | rfl
      · exact ih i j (Nat.le_of_lt_succ h)
      by_cases hk : 4 ≤ k
      · exact step X b f g hf hg k hk ih i
      exact h4 i _ (by omega)
  exact ⟨hall, analytic_germs_of_jets hall⟩

variable {F : Gauge 2} {Ω : Set P} {s : State 2}

theorem AnalyticPoint.arcs (h : AnalyticPoint F Ω s) :
    AnalyticArc (frontier Ω) ∧ AnalyticArc (frontier (dualBody F)) := by
  obtain ⟨b, f, hg, ha⟩ := h
  have each (a : Bool) : AnalyticArc (oval F Ω a) :=
    ⟨_, _, _, hg (0, a), ha (0, a)⟩
  exact ⟨each false, each true⟩

theorem GermRigidity.noArc (hr : GermRigidity) : NoArc := by
  obtain ⟨Good, _, h⟩ := hr
  rintro F hF Ω hΩ hp hn ⟨U, hu⟩
  obtain ⟨W, _, hnull, hw⟩ := (h F hF Ω hΩ hp).2 U hu
  apply family_not_null le_rfl hF hΩ.1 hu
  refine hnull.mono (fun s hs => ⟨hs, fun hW => ?_⟩)
  have ha := (hw s ⟨hs, hW⟩).2.arcs
  exact hn.elim (fun h₁ => h₁ ha.1) (fun h₂ => h₂ ha.2)

/-- It suffices to prove the pointwise graph condition on flat triangles. -/
theorem germRigidity_of_flat {Good : (Idx → P) → Axis → Arcs → Prop}
    (hd : Determines Good)
    (h : ∀ F : Gauge 2, SmoothNorm F → ∀ Ω, Domain Ω → Positive Ω →
      (∀ s ∈ triangles F Ω, FlatReturn F Ω s → GoodPoint Good F Ω s) ∧
      ∀ U, Family F Ω 3 U → ∃ W, IsOpen W ∧ CollisionNull F Ω (U \ W) ∧
        ∀ s ∈ U ∩ W, AnalyticPoint F Ω s) : GermRigidity := by
  refine ⟨Good, hd, ?_⟩
  intro F hF Ω hΩ hp
  obtain ⟨hg, ha⟩ := h F hF Ω hΩ hp
  constructor
  · exact (nonflat_null le_rfl hF hΩ).mono fun s hs => ⟨hs.1, mt (hg s hs.1) hs.2⟩
  intro U hu
  obtain ⟨W, hw, hn, hpt⟩ := ha U hu
  exact ⟨W, hw, hn, fun s hs =>
    ⟨hg s (hu.2.2 s hs.1) (family_flat_return hu hs.1), hpt s hs⟩⟩

end MinkowskiBilliard.V3.Planar
