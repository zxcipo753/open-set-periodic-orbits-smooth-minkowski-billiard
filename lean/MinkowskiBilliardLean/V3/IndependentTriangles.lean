module

public import MinkowskiBilliardLean.V3.OppositeRates
public import MinkowskiBilliardLean.V3.PlanarObstruction

/-! Pairwise independence off a collision-null set and simultaneous genericity. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function MeasureTheory
open scoped ContDiff
namespace MinkowskiBilliard.V3.Planar
open Projective

variable {Ω : Set P} {F : Gauge 2} {D : Set Coord} {φ : Coord → State 2} {x : Coord}
    {S : P → State 2} {b : Axis} {f : Arcs} {s : State 2}

theorem FlatChart.reverse_pair (h : FlatChart F Ω s b S) (hp : Positive Ω)
    (hg : LocalGraphs F Ω s b f) (i : Idx)
    (hv : ∃ v, rate (parameters F Ω s b S) (opposite i) v = 0 ∧
      rate (parameters F Ω s b S) i v ≠ 0) :
    ∃ v, rate (parameters F Ω s b S) i v = 0 ∧
      rate (parameters F Ω s b S) (opposite i) v ≠ 0 := by
  let u := parameters F Ω s b S
  obtain ⟨v,hv,hv'⟩ := hv
  have hh : ∀ j : Idx, j ≠ forward j ∧ opposite j ≠ forward j := by decide
  obtain ⟨w,-,hw⟩ := h.nonopposite hp hg (hh (opposite i)).1 (hh (opposite i)).2
  refine ⟨w - (rate u i w / rate u i v) • v,?_,?_⟩
  · rw [map_sub,map_smul,smul_eq_mul,div_mul_cancel₀ _ hv',sub_self]
  rw [map_sub,map_smul,hv,smul_zero,sub_zero]
  exact hw

theorem Projective.Lift.independent (hl : Lift F Ω D φ x) (hp : Positive Ω)
    (hsep : ∀ j : Fin 3, Separated (wall F Ω φ (j.val+2)) (pulse F Ω φ j.val) x) :
    Independent F Ω (φ x) := by
  apply independent_of_opposite hl.norm hl.domain hp hl.tri hl.flat
  intro b f hg S h
  obtain ⟨L,hL⟩ := hl.transfer hg h
  let u := parameters F Ω (φ x) b S
  have hh (j : Fin 3) : ∃ v, rate u (opposite (j,true)) v = 0 ∧ rate u (j,true) v ≠ 0 := by
    obtain ⟨v,hv,hv'⟩ := hsep j
    rw [hl.wrapped j] at hv
    exact ⟨L v,(hL _ _).mpr hv,mt (hL _ _).mp hv'⟩
  rintro ⟨j,k⟩
  cases k
  · have he : ∀ j : Fin 3, opposite (j+1,true) = (j,false) ∧ opposite (j,false) = (j+1,true) :=
      by decide
    have hr := h.reverse_pair hp hg _ (hh (j+1))
    rw [(he j).1] at hr
    rw [(he j).2]
    exact hr
  exact hh j

theorem dependent_null (hF : SmoothNorm F) (hΩ : Domain Ω) (hp : Positive Ω) :
    CollisionNull F Ω {s ∈ triangles F Ω | ¬ Independent F Ω s} := by
  intro D φ hC
  refine measure_mono_null ?_ (measure_union_null (nonflat_null le_rfl hF hΩ D φ hC)
    (measure_iUnion_null fun j : Fin 3 =>
      exceptional_null (D := D) (φ := φ) hF hΩ hp j))
  rintro x ⟨hx,hs,hi⟩
  by_cases hf : FlatReturn F Ω (φ x)
  · have hl : Lift F Ω D φ x := ⟨hF,hΩ,hC,hx,hs,hf⟩
    have hn := mt (hl.independent hp) hi
    obtain ⟨j,hj⟩ := not_forall.mp hn
    exact Or.inr (mem_iUnion.mpr ⟨j,hl,hj⟩)
  exact Or.inl ⟨hx,hs,hf⟩

theorem independent_exists : IndependentExists := by
  intro F hF Ω hΩ hp hn
  by_contra! hh
  exact hn ((dependent_null hF hΩ hp).mono fun s hs => ⟨hs,hh s hs⟩)

theorem bad_point_null (hF : SmoothNorm F) (hΩ : Domain Ω) (hp : Positive Ω) :
    CollisionNull F Ω {s ∈ triangles F Ω | ¬ GoodPoint stationaryGraphs F Ω s} :=
  (dependent_null hF hΩ hp).mono fun _ h => ⟨h.1,mt (good_of_independent hF hΩ h.1) h.2⟩

theorem finite_obstruction : FiniteObstruction := (lists_of_independent independent_exists).1

theorem generic_norms : GenericNorms := genericNorms_of_finiteObstruction finite_obstruction

theorem generic_tables : GenericTables :=
  genericTables_of_lists (lists_of_independent independent_exists).2

end MinkowskiBilliard.V3.Planar
