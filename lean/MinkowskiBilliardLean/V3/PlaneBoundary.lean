module

public import MinkowskiBilliardLean.V3.AngularControl
public import MinkowskiBilliardLean.V3.PlanarSharp

/-! Exact remaining criterion in a neighborhood of the two degenerate faces of planar shape space. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff RealInnerProductSpace
namespace MinkowskiBilliard.V3.Triangle.Regular



open Tilt

def Third (p : Track 2) := Stationary p.F p.A p.B p.C (graph p.Z) 0 3

def Narrow (p : Track 2) (δ : ℝ) :=
  p.y.len 0 / p.x.len 0 < δ ∨ 1 - ⟪p.z.dir 0,p.y.dir 0⟫ < δ

def Arranged (p : Track 2) := p.y.len 0 ≤ p.z.len 0 ∧ p.z.len 0 ≤ p.x.len 0

theorem narrow_only {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ p : Track 2, Circular.Close 3 ε p.F → Arranged p → Narrow p δ := by
  obtain ⟨ε,he,h⟩ := exclude hδ
  refine ⟨ε,he,?_⟩
  intro p hc ho
  obtain ⟨Z,hZ⟩ := p.stat.relabel p.hd p.dom p.norm p.ab p.bc p.ca
  obtain ⟨W,hW⟩ := hZ.relabel p.hd p.dom p.norm p.bc p.ca p.ab
  obtain ⟨q,hf,-,hx,hy,hz,ht,-⟩ := track_of_graph p.dom p.norm p.ca p.ab p.bc hW
  have hq : Ordered q := by
    simp only [Ordered,Side.len,hx,hy,hz]
    simpa only [Arranged,Side.len,p.baseY,p.baseX,p.baseZ] using ho
  have he' := h q (hf.symm ▸ hc) hq ht
  simpa only [Narrow,D,gap,Side.dir,Side.len,hx,hy,hz,p.baseX,p.baseY,p.baseZ] using he'

theorem triangle (p : Track 2) : p.a ∈ triangles p.F p.Ω := by
  let S : ℕ → State 2 := fun i => if i = 1 then p.b else if i = 2 then p.c else p.a
  have hp : Polygon p.F p.Ω 3 S := by
    refine ⟨by decide,rfl,?_,?_⟩
    · intro i hi hj
      interval_cases i
      · exact fun e => chord_ne p.ab (sub_eq_zero.mpr e)
      exact fun e => chord_ne p.ca (sub_eq_zero.mpr (Eq.symm e))
    intro i hi
    interval_cases i
    · exact p.ab
    · exact p.bc
    exact p.ca
  exact hp.regular p.norm p.dom.1.2.2.1

theorem third_track {F : Gauge 2} {Ω : Set Plane} {a : State 2}
    (hF : SmoothNorm F) (hΩ : Domain Ω) (hs : a ∈ triangles F Ω)
    (hn : ¬ OrderLE F Ω a 3) :
    ∃ p : Track 2, p.F = F ∧ Third p ∧ Arranged p ∧ p.x.spin = R (p.x.dir 0) := by
  obtain ⟨l,m,s,h₁,h₂,h⟩ := ordered_of_return (r := 2) (by decide) hΩ hF hs hn
  obtain ⟨a',b,c,ha,hb,hc,rfl,rfl,rfl,A,B,C,Z,hZ⟩ := h
  have ht : Stationary F A B C (graph Z) 0 2 := ⟨hZ.base,hZ.smooth,hZ.grad.mono (by decide)⟩
  obtain ⟨p,hf,-,hx,hy,hz,hu,hv⟩ := track_of_graph hΩ hF ha hb hc ht
  exact ⟨p,hf,hv 3 hZ,by simp only [Arranged,Side.len,hx,hy,hz];exact ⟨h₁,h₂⟩,hu⟩

def BoundaryTest : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ (ε : ℝ), 0 < ε → ε ≤ 1/32 → ε ≤ δ →
    ∀ p : Track 2, Circular.Close 4 ε p.F → Arranged p → Narrow p δ →
      p.x.spin = R (p.x.dir 0) → angular p.z < 0 → |angular p.z + 1| ≤ factor ε - 1 →
      |angular p.y| ≤ (factor ε)^2 → ¬ Third p

theorem remaining : Theorem3 ↔ BoundaryTest := by
  rw [Isosceles.final_iff]
  constructor
  · rintro ⟨δ,hd,hu⟩
    refine ⟨δ,hd,?_⟩
    intro ε _ _ he p hc _ _ _ _ _ _ ht
    have hcl : Circular.Close (controlOrder 2) δ p.F :=
      fun x hx j hj => (hc x hx j hj).trans_le he
    have ho := (hu p.F p.norm hcl p.Ω p.dom).2.1 _ (triangle p)
    exact (stationary_iff p.hd p.norm p.dom (triangle p) p.ab p.bc p.ca p.A p.B p.C).mpr
      ⟨p.Z,ht⟩ ho
  rintro ⟨δ,hd,h⟩
  obtain ⟨η,hη,hg⟩ := narrow_only hd
  let ε := min (1/32) (min η δ)
  have he : 0 < ε := by unfold ε;positivity
  have he' : ε ≤ 1/32 := min_le_left _ _
  have ha : ε ≤ η := (min_le_right _ _).trans (min_le_left _ _)
  have hb : ε ≤ δ := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨ε,he,?_⟩
  intro F hF hc Ω hΩ
  apply obstruction_of_orderLE (by decide) hF hΩ
  intro a hs
  by_contra hn
  obtain ⟨p,hf,ht,ho,hx⟩ := third_track hF hΩ hs hn
  have hcl : Circular.Close 4 ε p.F := by rw [hf];exact hc
  have hh := hg p (fun x h' j hj => (hcl x h' j (by omega)).trans_le ha) ho
  obtain ⟨hn',hz,hy⟩ := angular_bounds p hx (by decide : 2 ≤ 4) hcl he.le he'
  exact h ε he he' hb p hcl ho hh hx hn' hz hy ht

theorem remaining_dual : Corollary1 ↔ BoundaryTest := Isosceles.equivalent.symm.trans remaining

end MinkowskiBilliard.V3.Triangle.Regular
