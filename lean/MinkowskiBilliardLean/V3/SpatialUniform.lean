module

public import MinkowskiBilliardLean.V3.TiltContradiction
public import MinkowskiBilliardLean.V3.TrackMotion

/-! Uniform order two in every dimension at least three, including degenerating triangles. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff RealInnerProductSpace
namespace MinkowskiBilliard.V3.Triangle.Tilt

variable {d : ℕ}

theorem no_motion (d : ℕ) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1/32 ∧ ∀ m : Motion d, ¬ m.Valid ε := by
  by_contra! h
  let ε : ℕ → ℝ := fun n => min (1/32) (1 / ((n : ℝ)+1))
  have he : Tendsto ε along (𝓝 0) := by
    have hh := (tendsto_const_nhds (x := (1:ℝ)/32)).min tendsto_one_div_add_atTop_nhds_zero_nat
    rw [min_eq_right (by norm_num : (0:ℝ) ≤ 1/32)] at hh
    exact hh.mono_left (Ultrafilter.of_le _)
  choose m hm using fun n => h (ε n) (by unfold ε; positivity) (min_le_left _ _)
  obtain ⟨f⟩ := take_limit m he hm
  exact f.impossible

theorem estimates (hd : 3 ≤ d) : SpatialEstimates d := by
  obtain ⟨ε,hε,he,h⟩ := no_motion d
  refine ⟨ε,hε,?_⟩
  intro F Ω a b c hF hcl hΩ ha hb hc ho ho' A B C Z hs
  obtain ⟨m,hm⟩ := from_graph hd hΩ hF ha hb hc ho ho' hs hcl hε.le he
  exact (h m hm).elim

theorem spatial (hd : 3 ≤ d) : ∃ ε : ℝ, 0 < ε ∧ Uniform d ε ∧ DualUniform d ε := by
  obtain ⟨ε,hε,h⟩ := spatial_uniform hd (estimates hd)
  exact ⟨ε,hε,h,dualUniform_of_uniform (by omega) h⟩

theorem spatial_full (hd : 3 ≤ d) : (∃ ε : ℝ, 0 < ε ∧ Uniform d ε) ∧ Sharp d := by
  obtain ⟨ε,hε,h,-⟩ := spatial hd
  exact ⟨⟨ε,hε,h⟩,spatial_sharp hd⟩

end MinkowskiBilliard.V3.Triangle.Tilt
