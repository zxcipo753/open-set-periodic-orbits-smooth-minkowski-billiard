module

public import MinkowskiBilliardLean.Impacts

/-! From a closed polygon with physical impacts to the native return map. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff
namespace MinkowskiBilliard

variable {d q : ℕ} {F : Gauge d} {Ω : Set (V d)} {a b : State d}

theorem Step.out (h : Step F Ω a b) : b ∈ outgoing F Ω := by
  obtain ⟨g, hg, -, hv, -⟩ := h.2.2.2
  exact ⟨h.2.1.1, h.2.2.1, g, hg, hv⟩

theorem Step.map_eq (hF : SmoothNorm F) (ho : IsOpen Ω)
    (h : Step F Ω a b) : billiard F Ω a = b := by
  have he : ∃ u, Step F Ω a u := ⟨b,h⟩
  rw [billiard, dite_eq_left he]
  exact he.choose_spec.unique hF ho h

theorem Step.cost (hF : SmoothNorm F) (h : Step F Ω a b) :
    F (b.1 - a.1) = momentum F a.2 (b.1 - a.1) := by
  obtain ⟨t, ht, he, -⟩ := h.2.1.2
  rw [he, add_sub_cancel_left, map_smul_eq_mul, Real.norm_eq_abs, abs_of_pos ht,
    map_smul, hF.euler (unit_ne_zero h.1.2.1), smul_eq_mul]

/-- Only contact zero has to be distinguished from later contacts.
The other contacts need not be on different walls. -/
structure Polygon (F : Gauge d) (Ω : Set (V d)) (q : ℕ) (S : ℕ → State d) : Prop where
  pos : 0 < q
  back : S q = S 0
  fresh : ∀ i, 0 < i → i < q → (S i).1 ≠ (S 0).1
  steps : ∀ i < q, Step F Ω (S i) (S (i+1))

variable {S : ℕ → State d}

theorem Polygon.iterate (hp : Polygon F Ω q S) (hF : SmoothNorm F) (ho : IsOpen Ω)
    (i : ℕ) (hi : i ≤ q) : (billiard F Ω)^[i] (S 0) = S i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [iterate_succ_apply', ih (by omega)]
    exact (hp.steps i hi).map_eq hF ho

theorem Polygon.regular (hp : Polygon F Ω q S) (hF : SmoothNorm F) (ho : IsOpen Ω) :
    RegularOrbit F Ω q (S 0) := by
  have hq : IsPeriodicPt (billiard F Ω) q (S 0) :=
    (hp.iterate hF ho q le_rfl).trans hp.back
  refine ⟨hp.pos, hq, ?_, ?_⟩
  · refine (hq.minimalPeriod_le hp.pos).eq_of_not_lt ?_
    intro h
    apply hp.fresh _ (hq.minimalPeriod_pos hp.pos) h
    rw [← hp.iterate hF ho _ h.le, iterate_minimalPeriod]
  · intro i hi
    rw [hp.iterate hF ho i hi.le]
    exact ⟨S (i+1), hp.steps i hi, fun _ hu => hu.unique hF ho (hp.steps i hi)⟩

theorem Polygon.action (hp : Polygon F Ω q S) (hF : SmoothNorm F) (ho : IsOpen Ω) :
    perimeter F Ω q (S 0) =
      ∑ i ∈ Finset.range q, momentum F (S i).2 ((S (i+1)).1 - (S i).1) := by
  apply Finset.sum_congr rfl
  intro i hi
  have h := Finset.mem_range.mp hi
  rw [hp.iterate hF ho i h.le, hp.iterate hF ho (i+1) h]
  exact (hp.steps i h).cost hF

/-- A form convenient for the constructions, where the point, unit velocity,
and chart conormal are supplied separately at each vertex. -/
theorem polygon_of_convex (ho : IsOpen Ω) (hc : Convex ℝ Ω)
    (X W : ℕ → V d) (g : ℕ → V d → ℝ) (hq : 0 < q)
    (hx : X q = X 0) (hw : W q = W 0)
    (fresh : ∀ i, 0 < i → i < q → X i ≠ X 0)
    (boundary : ∀ i ≤ q, X i ∈ frontier Ω)
    (charts : ∀ i ≤ q, Defining Ω (X i) (g i))
    (unit : ∀ i ≤ q, F (W i) = 1)
    (departure : ∀ i ≤ q, fderiv ℝ (g i) (X i) (W i) < 0)
    (chords : ∀ i < q, ∃ t : ℝ, 0 < t ∧ X (i+1) = X i + t • W i)
    (incoming : ∀ i < q, 0 < fderiv ℝ (g (i+1)) (X (i+1)) (W i))
    (reflect : ∀ i < q, ∀ T, fderiv ℝ (g (i+1)) (X (i+1)) T = 0 →
      momentum F (W i) T = momentum F (W (i+1)) T) :
    Polygon F Ω q (fun i => (X i, W i)) := by
  refine ⟨hq, Prod.ext hx hw, fresh, fun i hi => ?_⟩
  refine ⟨⟨boundary i hi.le, unit i hi.le, g i, charts i hi.le, departure i hi.le⟩, ?_,
    unit _ hi, g (i+1), charts _ hi, incoming i hi, departure _ hi, reflect i hi⟩
  obtain ⟨t, ht, he⟩ := chords i hi
  change FirstFlight Ω (X i) (W i) (X (i+1))
  rw [he]
  exact convex_firstFlight ho hc (charts i hi.le) (departure i hi.le) ht (he ▸ boundary _ hi)

end MinkowskiBilliard
