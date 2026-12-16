module

public import MinkowskiBilliardLean.V3.FlatFlights

/-! A flat triangular return gives the full stationary jet of the signed action. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff
namespace MinkowskiBilliard.V3.Planar

variable {F : Gauge 2} {Ω : Set P} {s : State 2} {b : Axis} {f : Arcs} {S : P → State 2}

def parameters (F : Gauge 2) (Ω : Set P) (s : State 2) (b : Axis)
    (S : P → State 2) : Surface := fun i y =>
  if i.1 = 0 then along i.2 y
  else param (atContact F Ω s i) (b i) (atContact F Ω (S y) i)

theorem parameters_free (F : Gauge 2) (Ω : Set P) (s : State 2) (b : Axis)
    (S : P → State 2) (k : Bool) : parameters F Ω s b S (0,k) = fun v => along k v := rfl

namespace FlatChart

variable (h : FlatChart F Ω s b S)
include h

theorem param_near (i : Idx) : parameters F Ω s b S i =ᶠ[𝓝 0] fun y =>
    param (atContact F Ω s i) (b i) (atContact F Ω (S y) i) := by
  rcases i with ⟨j,k⟩
  by_cases hj : j = 0
  · subst j
    filter_upwards [h.read] with y hy
    cases k
    · exact congrArg (fun v : P => v 0) hy.2.symm
    exact congrArg (fun v : P => v 1) hy.2.symm
  exact Eventually.of_forall fun _ => ite_eq_right hj

theorem regular (hg : LocalGraphs F Ω s b f) : RegularSurface f (parameters F Ω s b S) := by
  refine ⟨fun i => ?_,fun i => ?_,fun i => (hg i).2.2.1.self_of_nhds⟩
  · rw [(h.param_near i).eq_of_nhds]
    simp [h.base,param]
  exact ((param_smooth _ _).contDiffAt.comp 0 (h.smooth_contact i)).congr_of_eventuallyEq
    (h.param_near i)

theorem point_near (hg : LocalGraphs F Ω s b f) (i : Idx) :
    ∀ᶠ y in 𝓝 0, point (atContact F Ω s) b (contact f (parameters F Ω s b S) y) i =
      atContact F Ω (S y) i := by
  filter_upwards [h.param_near i,h.local_arc hg i] with y hy hl
  change arc (atContact F Ω s i) (b i) (f i) (parameters F Ω s b S i y) = _
  rw [hy]
  exact hl.atPoint

theorem flat_rows (hg : LocalGraphs F Ω s b f) (n : ℕ) :
    iteratedFDeriv ℝ n (rows (atContact F Ω s) b ∘ contact f (parameters F Ω s b S)) 0 = 0 := by
  let X := atContact F Ω s
  let u := parameters F Ω s b S
  let R := rows X b ∘ contact f u
  have hs : ContDiffAt ℝ ∞ R 0 := (rows_smooth X b).contDiffAt.comp _ (h.regular hg).regular
  apply ContinuousMultilinearMap.ext
  intro v
  funext i
  let L := (ContinuousLinearMap.proj i : Six →L[ℝ] ℝ)
  have hv : VanishThrough (L ∘ R) 0 n := by
    apply (h.flat_law hg i n).congr
    filter_upwards [h.point_near hg (forward i),h.point_near hg (back i),h.param_near i]
      with y hy hy' ht
    change law F X b f i _ _ = rows (atContact F Ω s) b (contact f (parameters F Ω s b S) y) i
    rw [law,start_cycle,force_cycle,rows,hy,hy']
    rw [show contact f (parameters F Ω s b S) y (i,2) = deriv (f i) (parameters F Ω s b S i y)
      from rfl,ht]
  have he := hv n le_rfl
  rw [L.iteratedFDeriv_comp_left hs (by simp)] at he
  exact DFunLike.congr_fun he v

theorem sheet (hg : LocalGraphs F Ω s b f)
    (sep : Pairwise fun i j => ∃ v, rate (parameters F Ω s b S) j v = 0 ∧
      rate (parameters F Ω s b S) i v ≠ 0) :
    StationarySheet (rows (atContact F Ω s) b) f (parameters F Ω s b S) := by
  obtain ⟨hn,he⟩ := nonzero_blocks h.norm h.tri hg
  exact sheet_of_flat_rows (h.regular hg) (fun i => (hg i).2.1) (parameters_free F Ω s b S)
    (h.flat_rows hg) hn he sep

end FlatChart

def Independent (F : Gauge 2) (Ω : Set P) (s : State 2) :=
  ∀ b f, LocalGraphs F Ω s b f → ∃ S, FlatChart F Ω s b S ∧
    Pairwise fun i j => ∃ v, rate (parameters F Ω s b S) j v = 0 ∧
      rate (parameters F Ω s b S) i v ≠ 0

def stationaryGraphs (X : Idx → P) (b : Axis) (f : Arcs) :=
  ∃ u, StationarySheet (rows X b) f u

theorem determines_stationaryGraphs : Determines stationaryGraphs :=
  stationary_determines rows

theorem good_of_independent (hF : SmoothNorm F) (hΩ : Domain Ω) (hs : s ∈ triangles F Ω)
    (hi : Independent F Ω s) : GoodPoint stationaryGraphs F Ω s := by
  refine ⟨localGraphs_of_triangle hF hΩ hs,fun b f hg => ?_⟩
  obtain ⟨S,h,hsep⟩ := hi b f hg
  exact ⟨_,h.sheet hg hsep⟩

end MinkowskiBilliard.V3.Planar
