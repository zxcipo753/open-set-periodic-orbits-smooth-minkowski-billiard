module

public import MinkowskiBilliardLean.V3.PlaneCompact

/-! Order two at the circle, and the two degeneracies required for any sequence approaching it. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff RealInnerProductSpace
namespace MinkowskiBilliard.V3.Triangle.Regular



open Tilt
variable {Ω : Set Plane} {F : Gauge 2} {a : State 2}

theorem ordered_track (hF : SmoothNorm F) (hΩ : Domain Ω) (hs : a ∈ triangles F Ω)
    (hn : ¬ OrderLE F Ω a 2) :
    ∃ p : Track 2, p.F = F ∧ p.Ω = Ω ∧ Ordered p ∧ p.x.spin = R (p.x.dir 0) := by
  obtain ⟨l,m,s,h₁,h₂,h⟩ := ordered_of_return (r := 1) (by decide) hΩ hF hs hn
  obtain ⟨a',b,c,ha,hb,hc,rfl,rfl,rfl,A,B,C,Z,hZ⟩ :=
    (h.next (by decide) hΩ hF).next (by decide) hΩ hF
  obtain ⟨p,hf,hw,hx,hy,hz,ht,-⟩ := track_of_graph hΩ hF ha hb hc hZ
  exact ⟨p,hf,hw,by simp only [Ordered,Side.len,hx,hy,hz];exact ⟨h₁,h₂⟩,ht⟩

theorem round_order (hF : SmoothNorm F) (hf : (F : Plane → ℝ) = norm) (hΩ : Domain Ω)
    (hs : a ∈ triangles F Ω) : OrderLE F Ω a 2 := by
  by_contra hn
  obtain ⟨p,hp,-,ho,ht⟩ := ordered_track hF hΩ hs hn
  obtain ⟨ε,he,h⟩ := exclude (lt_min (bounds p ho).1 (positive p))
  have hc : Circular.Close 3 ε p.F := by
    intro x _ j _
    rw [hp,hf,dist_self]
    exact he
  exact (h p hc ho ht).elim (not_lt.mpr (min_le_left _ _)) (not_lt.mpr (min_le_right _ _))

theorem round_obstruction (hF : SmoothNorm F) (hf : (F : Plane → ℝ) = norm)
    (hΩ : Domain Ω) : Obstruction F Ω := by
  apply obstruction_of_orderLE (by decide) hF hΩ
  intro a hs D φ hφ x hx h
  obtain ⟨hd,j,hj,hj',hv⟩ := round_order hF hf hΩ hs D φ hφ x hx h
  exact ⟨hd,j,hj,hj'.trans (by decide),hv⟩


end MinkowskiBilliard.V3.Triangle.Regular
