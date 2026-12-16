module

public import MinkowskiBilliardLean.V3.EdgeFinish
public import MinkowskiBilliardLean.V3.EdgeExtract

@[expose] public section
noncomputable section
open Set Filter Topology Function Real
open scoped ContDiff RealInnerProductSpace
namespace MinkowskiBilliard.V3.Triangle.Regular.Edge

open Tilt

open Tilt

theorem boundary : BoundaryTest := by
  unfold BoundaryTest
  by_contra! h
  let δ : ℕ → ℝ := fun i => 1/((i : ℝ)+1)
  have hd : Tendsto δ along (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.mono_left (Ultrafilter.of_le _)
  choose ε he he' heδ p hc ho hn hx _hw hw hv ht using fun i => h (δ i) (by unfold δ;positivity)
  have leps : Tendsto ε along (𝓝 0) := tendsto_of_tendsto_of_tendsto_of_le_of_le
    tendsto_const_nhds hd (fun i => (he i).le) heδ
  choose o hp using fun i => orbit (p i) (safe _ (hc i) (he i).le (he' i)) (ho i) (ht i) (hx i)
  obtain ⟨ls,a,lt,ha,ha'⟩ := angles o hd (fun i => by rw [hp];exact hn i)
  obtain ⟨r,lr,hr⟩ := fraction o ls lt
  obtain ⟨lw,b,lv⟩ := velocities o leps he he' (fun i => by rw [Orbit.w,hp];exact hw i)
    (fun i => by rw [Orbit.v,hp];exact hv i)
  obtain ⟨G,hG,hg⟩ := Equilateral.round_exists 2
  obtain ⟨e,hu,le⟩ := unit_limit (fun i => (o i).p.z.dir 0) (fun i => (o i).p.z.unit)
  exact Batch.impossible ⟨o,ε,leps,fun i => by rw [hp];exact hc i,G,hG,hg,e,hu,le,
    a,b,r,ls,lt,ha,ha',lw,lv,lr,hr⟩

end MinkowskiBilliard.V3.Triangle.Regular.Edge

namespace MinkowskiBilliard.V3
theorem theorem_3 : Theorem3 := Triangle.Regular.remaining.mpr Triangle.Regular.Edge.boundary

theorem corollary_1 : Corollary1 :=
  Triangle.Regular.remaining_dual.mpr Triangle.Regular.Edge.boundary
end MinkowskiBilliard.V3
