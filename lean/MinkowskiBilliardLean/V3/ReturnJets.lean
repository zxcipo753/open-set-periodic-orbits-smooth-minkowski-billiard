module

public import MinkowskiBilliardLean.V3.SectionCharts
public import MinkowskiBilliardLean.SmoothSelection

/-! Intrinsic return jets, flat triangles, and the sequential criteria for uniformity and sharpness. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function MeasureTheory
namespace MinkowskiBilliard.V3

variable {d : ℕ} {F : Gauge d} {Ω : Set (V d)} {s : State d} {U : Set (State d)}

theorem CollisionNull.mono {T : Set (State d)} (h : CollisionNull F Ω U) (hT : T ⊆ U) :
    CollisionNull F Ω T :=
  fun D φ hC => measure_mono_null (inter_subset_inter_right _ (preimage_mono hT)) (h D φ hC)

theorem CollisionNull.union {T : Set (State d)} (h : CollisionNull F Ω U)
    (ht : CollisionNull F Ω T) : CollisionNull F Ω (U ∪ T) := by
  intro D φ hC
  rw [preimage_union, inter_union_distrib_left]
  exact measure_union_null (h D φ hC) (ht D φ hC)

theorem family_not_null (hd : 2 ≤ d) (hF : SmoothNorm F) (hΩ : Table Ω)
    {q : ℕ} (hU : Family F Ω q U) : ¬ CollisionNull F Ω U := by
  rintro hn
  obtain ⟨hne, ⟨W, ho, rfl⟩, _⟩ := hU
  exact hne.ne_empty (noInterior_of_collisionNull (hasCharts_of_table hd hF hΩ) hn W ho
    (Subset.refl _))

theorem Obstruction.no_triangles_open (ho : Obstruction F Ω) : ¬ OpenFamily F Ω 3 := by
  rintro ⟨_, hne, ⟨W, hw, rfl⟩, h⟩
  exact hne.ne_empty (ho.2.2.2.2 W hw (fun s hs => h s hs))

/-- Jets are required to vanish at every lift of the given state. -/
def FlatReturn (F : Gauge d) (Ω : Set (V d)) (s : State d) : Prop :=
  ∀ D φ, Chart F Ω D φ → ∀ x ∈ D, φ x = s → ∀ j, iteratedFDeriv ℝ j (defect F Ω φ) x = 0

theorem flatReturn_iff (hd : 2 ≤ d) (hF : SmoothNorm F) (hΩ : Domain Ω)
    (hs : s ∈ triangles F Ω) : FlatReturn F Ω s ↔ ¬ ∃ r, OrderLE F Ω s r := by
  constructor
  · rintro h ⟨r, hr⟩
    obtain ⟨D, φ, hC, x, hx, he⟩ := hasCharts_of_table hd hF hΩ.1 s (RegularOrbit.mem_outgoing hs)
    obtain ⟨j, _, _, hj⟩ := (hr D φ hC x hx he).2
    exact hj (h D φ hC x hx he j)
  intro hn D φ hC x hx he j
  by_contra hne
  exact hn ⟨j, orderLE_of_one_chart hd hF hΩ hs hC hx he (fun h => hne (h j le_rfl))⟩

/-- Outside a collision-null set a periodic triangle is flat to all orders. -/
theorem nonflat_null (hd : 2 ≤ d) (hF : SmoothNorm F) (hΩ : Domain Ω) :
    CollisionNull F Ω {s ∈ triangles F Ω | ¬ FlatReturn F Ω s} := by
  apply collisionNull_of_hypersurfaces hd hF hΩ.1
  refine hypersurfaces_of_finite_order hd hF hΩ (fun _ h => h.1) ?_
  exact fun _ h => not_not.mp (mt (flatReturn_iff hd hF hΩ h.1).mpr h.2)

theorem exists_flat_return (hd : 2 ≤ d) (hF : SmoothNorm F) (hΩ : Domain Ω)
    (hU : U ⊆ triangles F Ω) (hn : ¬ CollisionNull F Ω U) :
    ∃ s ∈ U, FlatReturn F Ω s := by
  by_contra! h
  exact hn ((nonflat_null hd hF hΩ).mono (fun s hs => ⟨hU hs, h s hs⟩))

/-- An open family has identically zero defect near every lift of every member. -/
theorem family_flat_return (hu : Family F Ω 3 U) (hs : s ∈ U) : FlatReturn F Ω s := by
  obtain ⟨_, ⟨W, hw, rfl⟩, h⟩ := hu
  intro D φ hC x hx he j
  have hmem : ∀ᶠ y in 𝓝 x, φ y ∈ W :=
    (hC.2.2 x hx).1.continuousAt (hw.mem_nhds (he.symm ▸ hs.1))
  have hzero : defect F Ω φ =ᶠ[𝓝 x] fun _ => (0 : State d) := by
    filter_upwards [hC.1.mem_nhds hx, hmem] with y hy hyW
    exact sub_eq_zero.mpr (h _ ⟨hyW, hC.2.1 hy⟩).2.1
  rw [iteratedFDeriv_eq_of_eventuallyEq hzero]
  simp

/-- A failure of uniformity would give a sequence of increasingly round norms with
    a triangle whose return jets vanish up to the critical order in every chart. -/
theorem uniform_iff_no_sequence (hd : 2 ≤ d) :
    (∃ ε, 0 < ε ∧ Uniform d ε) ↔
    ¬ ∃ G : ℕ → Gauge d,
      (∀ n, SmoothNorm (G n) ∧ Circular.Close (controlOrder d) (1 / ((n : ℝ) + 1)) (G n)) ∧
      ∀ n, ∃ T, Domain T ∧ ∃ t ∈ triangles (G n) T,
        ∀ D φ, Chart (G n) T D φ → ∀ x ∈ D, φ x = t →
          VanishThrough (defect (G n) T φ) x (returnOrder d) := by
  constructor
  · rintro ⟨ε, hε, hu⟩ ⟨G, hg, ht⟩
    obtain ⟨n, hn⟩ := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually
      (gt_mem_nhds hε) |>.exists
    obtain ⟨T, hT, t, htri, hvan⟩ := ht n
    have ho := hu (G n) (hg n).1 (fun x hx j hj => lt_trans ((hg n).2 x hx j hj) hn) T hT
    obtain ⟨D, φ, hC, x, hx, he⟩ := ho.1 t (RegularOrbit.mem_outgoing htri)
    obtain ⟨j, _, hj, hne⟩ := (ho.2.1 t htri D φ hC x hx he).2
    exact hne (hvan D φ hC x hx he j hj)
  intro hn
  by_contra! h
  have fail (n : ℕ) := h (1 / ((n : ℝ) + 1)) (by positivity)
  unfold Uniform at fail
  push Not at fail
  choose G hg hc T ht ho using fail
  apply hn
  refine ⟨G, fun n => ⟨hg n, hc n⟩, fun n => ⟨T n, ht n, ?_⟩⟩
  by_contra! hnone
  apply ho n
  apply obstruction_of_orderLE hd (hg n) (ht n)
  intro t htri
  obtain ⟨D, φ, hC, x, hx, he, hne⟩ := hnone t htri
  exact orderLE_of_one_chart hd (hg n) (ht n) htri hC hx he hne

/-- To realize sharpness it suffices to produce one finite-jet example for each
    tolerance and each finite smoothness requirement. -/
theorem sharp_of_one_chart (hd : 2 ≤ d)
    (h : ∀ k : ℕ, ∀ ε : ℝ, 0 < ε → ∃ G : Gauge d, SmoothNorm G ∧ Circular.Close k ε G ∧
      ∃ T, Domain T ∧ Positive T ∧ ∃ t ∈ triangles G T, ∃ D φ x, Chart G T D φ ∧
        x ∈ D ∧ φ x = t ∧ VanishThrough (defect G T φ) x (returnOrder d - 1) ∧
        iteratedFDeriv ℝ (returnOrder d) (defect G T φ) x ≠ 0) : Sharp d := by
  apply Circular.all_indices (R := fun G : Gauge d => ∃ T, Domain T ∧ Positive T ∧
    ∃ t ∈ triangles G T, ExactOrder G T t (returnOrder d))
  intro k ε hε
  apply Eventually.of_forall
  intro _
  obtain ⟨G, hg, hc, T, ht, hp, t, hs, D, φ, x, hC, hx, he, hv, hn⟩ := h k ε hε
  refine ⟨G, hg, hc, T, ht, hp, t, hs, ?_⟩
  have hr : returnOrder d - 1 + 1 = returnOrder d := by unfold returnOrder; split <;> decide
  have ho := exactOrder_of_one_chart hd hg ht hs hC hx he hv (by rwa [hr])
  rwa [hr] at ho

end MinkowskiBilliard.V3
