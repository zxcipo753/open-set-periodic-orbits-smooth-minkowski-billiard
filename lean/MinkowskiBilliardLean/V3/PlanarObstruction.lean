module

public import MinkowskiBilliardLean.V3.TriangleNormals

/-! From independent triangles to both simultaneous genericity conclusions. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff
namespace MinkowskiBilliard.V3.Planar

variable {F : Gauge 2} {Ω : Set P} {s : State 2} {b : Axis} {f : Arcs}

theorem record_support (k : Bool) (hΩ : Domain Ω) (hp : Positive Ω)
    (t : Sheet b) (N : Fin 3 → P) (hn : Surround N)
    (hg : ∀ j, GraphAt (frontier Ω) (t.X (j,k)) (b (j,k)) (t.f (j,k)))
    (ho : ∀ j, IsOuter Ω (t.X (j,k)) (N j)) : Recorded k (support Ω) := by
  choose σ hs hh using fun j => orient_arc hΩ (hg j) (ho j)
  have ha : ContDiff ℝ ∞ (support Ω ∘ direction) :=
    contDiff_iff_contDiffAt.mpr fun y =>
      ((stable_tables Ω ⟨hΩ,hp⟩).1 _ (direction_ne y)).comp y direction_smooth.contDiffAt
  exact ⟨b,σ,⟨t,support Ω,ha,fun j => graph_curved hp (hg j),hn.separate hs,hh⟩,rfl⟩

theorem record_table (hF : SmoothNorm F) (hΩ : Domain Ω) (hp : Positive Ω)
    (hs : s ∈ triangles F Ω) (hg : LocalGraphs F Ω s b f)
    (ha : stationaryGraphs (atContact F Ω s) b f) : Recorded false (support Ω) := by
  obtain ⟨u,hu⟩ := ha
  let t : Sheet b := ⟨atContact F Ω s,f,u,fun i => (hg i).2.1,hu⟩
  apply record_support false hΩ hp t _ (jumps_surround hF hs) (fun j => hg (j,false))
  intro j
  have hh := cycle_step hs (j-1)
  rw [sub_add_cancel] at hh
  exact Polar.jump_normal (ContinuousLinearEquiv.refl ℝ _) hF hh

theorem polar_support (hF : SmoothNorm F) :
    ∃ H : Gauge 2, SmoothNorm H ∧ support (Polar.ball H) = F ∧
      frontier (dualBody F) = frontier (Polar.ball H) ∧
      ∀ v, F v = 1 → H (momVector F v) = 1 ∧ momentum H (momVector F v) = innerSL ℝ v := by
  obtain ⟨H,hH,he,hm⟩ := Polar.dual_body le_rfl hF
  have hd := Polar.ball_domain le_rfl hH
  have hi : (interior (Polar.ball H)).Nonempty := by
    rw [hd.1.2.2.1.interior_eq]; exact hd.1.2.1.nonempty
  refine ⟨H,hH,?_,?_,hm⟩
  · funext v
    by_cases hv : v = 0
    · rw [hv,map_zero]
      obtain ⟨x,hx⟩ := hd.1.2.1.nonempty
      exact IsGreatest.csSup_eq ⟨⟨x,subset_closure hx,inner_zero_left _⟩,by
        rintro _ ⟨y,_,rfl⟩; simp⟩
    apply IsGreatest.csSup_eq
    constructor
    · refine ⟨momVector F (normalized F v), ((Polar.ball_frontier hH).mpr
        (hm _ (hF.unit hv)).1).1,?_⟩
      dsimp only
      rw [real_inner_comm,mom_apply,hF.momentum_unit hv,hF.euler hv]
    rintro _ ⟨p,hp,rfl⟩
    rw [← he] at hp
    dsimp only
    rw [real_inner_comm]
    exact hp v
  rw [he,frontier,closure_closure,hd.2.interior_closure_eq_interior_of_nonempty_interior hi]
  rfl

theorem record_norm (hF : SmoothNorm F) (hs : s ∈ triangles F Ω)
    (hg : LocalGraphs F Ω s b f) (ha : stationaryGraphs (atContact F Ω s) b f) :
    Recorded true F := by
  obtain ⟨u,hu⟩ := ha
  let t : Sheet b := ⟨atContact F Ω s,f,u,fun i => (hg i).2.1,hu⟩
  obtain ⟨H,hH,he,hb,hm⟩ := polar_support hF
  rw [← he]
  apply record_support true (Polar.ball_domain le_rfl hH) (Polar.ball_positive hH) t _
    (sides_surround hF hs)
  · intro j
    rw [← hb]
    exact hg (j,true)
  intro j
  obtain ⟨r,hr,heq⟩ := sides_eq hs j
  have h := hm _ (cycle_step hs j).1.2.1
  refine ⟨_,Polar.level_defining hH h.1,r,hr,?_⟩
  rw [show t.X (j,true) = momVector F (cycle F Ω s j).2 from rfl,heq,map_smul,
    Polar.level_deriv hH (unit_ne_zero h.1),h.2]

def IndependentExists : Prop :=
  ∀ F : Gauge 2, SmoothNorm F → ∀ Ω, Domain Ω → Positive Ω →
    ¬ CollisionNull F Ω (triangles F Ω) → ∃ s ∈ triangles F Ω, Independent F Ω s

theorem lists_of_independent (hi : IndependentExists) : FiniteObstruction ∧ TableLists := by
  have hh (F : Gauge 2) (hF : SmoothNorm F) (Ω) (hΩ : Domain Ω) (hp : Positive Ω)
      (hn : ¬ CollisionNull F Ω (triangles F Ω)) :
      Recorded true F ∧ Recorded false (support Ω) := by
    obtain ⟨s,hs,h⟩ := hi F hF Ω hΩ hp hn
    obtain ⟨⟨b,f,hg⟩,ht⟩ := good_of_independent hF hΩ hs h
    exact ⟨record_norm hF hs hg (ht b f hg),record_table hF hΩ hp hs hg (ht b f hg)⟩
  refine ⟨obstruction_of_recorded fun F hF Ω hΩ hp hn => (hh F hF Ω hΩ hp hn).1,?_⟩
  apply lists_of_recorded false
  rintro Ω ⟨hΩ,hp⟩ hn
  push Not at hn
  obtain ⟨F,hF,hn⟩ := hn
  exact (hh F hF Ω hΩ hp hn).2

theorem generic_of_independent (hi : IndependentExists) :
    GenericNorms ∧ FiniteObstruction ∧ GenericTables := by
  obtain ⟨hn,ht⟩ := lists_of_independent hi
  exact ⟨genericNorms_of_finiteObstruction hn,hn,genericTables_of_lists ht⟩

end MinkowskiBilliard.V3.Planar
