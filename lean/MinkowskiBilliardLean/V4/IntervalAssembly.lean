module

public import MinkowskiBilliardLean.V3.ConvexMotion
public import MinkowskiBilliardLean.ActivePatches
public import MinkowskiBilliardLean.V3.ExistenceSpec

/-! Interval-wise position closure and convex realization (Section 4.1, "Switching a
coordinate more than twice"). Generalizes `Assembly.Data` from `2m` parameter-level
row sums to `2ν` uninterrupted-interval row sums, enabling both `ν = m` and `ν = m + 1`
in Theorem 2(iii) and dual-parity closure in Theorem 1. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff
namespace MinkowskiBilliard.V4

open Assembly Caps

section IntervalClose

variable {I K L E P Z : Type} [Fintype I] [Fintype K] [Fintype L] [DecidableEq L]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]

/-- General interval-dependency position solver: given `L` surjective interval constraints
`rowSums iv (A u z + b u) = 0` with `finrank Z + |L| = |I| * |K|`, solves smoothly for
the free coordinates `f : P → Z` making every displacement a positive multiple of `v i u`. -/
theorem position_equations_intervals
    (σ : Equiv.Perm I) (cyc : σ.IsCycleOn (↑(Finset.univ : Finset I)))
    (iv : I × K → L) (used : Surjective iv)
    (dim : Module.finrank ℝ Z + Fintype.card L = Fintype.card I * Fintype.card K)
    (M : I → K → P → E →L[ℝ] ℝ)
    (Q v : I → P → E) (ζ : I → Z →L[ℝ] E) (n : I → E →L[ℝ] ℝ)
    (coords : ∀ z, (∀ i, ζ i z = 0) → z = 0)
    (matchCols : ∀ z i k, M (σ.symm i) k 0 (ζ i z) = M i k 0 (ζ i z))
    (switch : ∀ k, ∃ i, ∀ z, M i k 0 (ζ i z) = 0)
    (tangent : ∀ i z, n i (ζ i z) = 0) (cross : ∀ i, n i (v i 0) < 0)
    (center : ∀ i, ∃ t : ℝ, 0 < t ∧ Q (σ i) 0 - Q i 0 = t • v i 0)
    (vel : ∀ i, ContinuousAt (v i) 0)
    (normal : ∀ᶠ u in 𝓝 (0 : P), ∀ i y, (∀ k, M i k u y = 0) ↔ ∃ t : ℝ, y = t • v i u)
    (smooth : ∀ᶠ u in 𝓝 (0 : P), ∀ i, ContDiffAt ℝ ∞ (Q i) u ∧ ∀ k, ContDiffAt ℝ ∞ (M i k) u)
    (dep : ∀ᶠ u in 𝓝 (0 : P), ∀ z : Z,
      rowSums iv (fun r => M r.1 r.2 u ((Q (σ r.1) u + ζ (σ r.1) z) - (Q r.1 u + ζ r.1 z))) = 0) :
    ∃ f : P → Z, f 0 = 0 ∧ ∀ᶠ u in 𝓝 (0 : P), ContDiffAt ℝ ∞ f u ∧
      ∀ z, (∀ i, ∃ t : ℝ, 0 < t ∧
        (Q (σ i) u + ζ (σ i) z) - (Q i u + ζ i z) = t • v i u) ↔ z = f u := by
  let A : P → Z →L[ℝ] (I × K → ℝ) := fun u => ContinuousLinearMap.pi (fun r =>
    (M r.1 r.2 u).comp (ζ (σ r.1) - ζ r.1))
  let b := fun u (r : I × K) => M r.1 r.2 u (Q (σ r.1) u - Q r.1 u)
  have eval (u : P) (z : Z) (i : I) (k : K) :
      (A u z + b u) (i, k) = M i k u ((Q (σ i) u + ζ (σ i) z) - (Q i u + ζ i z)) := by
    change M i k u (ζ (σ i) z - ζ i z) + M i k u (Q (σ i) u - Q i u) = _
    rw [← map_add]; congr 1; abel
  have inj : Injective (A 0) := by
    apply (LinearMap.ker_eq_bot (f := (A 0).toLinearMap)).mp
    apply LinearMap.ker_eq_bot'.mpr
    intro z hz
    exact transport_kernel σ cyc (fun i k => M i k 0) ζ (fun i => v i 0) n coords matchCols switch
      (fun i y => (normal.self_of_nhds i y).mp) tangent (fun i => (cross i).ne)
      (fun i k => congrFun hz (i, k))
  have bz : b 0 = 0 := by
    ext ⟨i, k⟩
    obtain ⟨t, -, ht⟩ := center i
    exact (normal.self_of_nhds i _).mpr ⟨t, ht⟩ k
  have eqdim : Module.finrank ℝ Z + Module.finrank ℝ (L → ℝ) =
      Module.finrank ℝ (I × K → ℝ) := by simpa [Module.finrank_pi] using dim
  have data : ∀ᶠ u in 𝓝 (0 : P), ContDiffAt ℝ ∞ A u ∧ ContDiffAt ℝ ∞ b u ∧
      ∀ z, rowSums iv (A u z + b u) = 0 := by
    filter_upwards [smooth, dep] with u hs hd
    refine ⟨?_, ?_, ?_⟩
    · rw [← contDiffWithinAt_univ, contDiffWithinAt_clm_apply]
      intro z
      rw [contDiffWithinAt_univ, contDiffAt_pi]
      rintro ⟨i, k⟩
      exact ((hs i).2 k).clm_apply contDiffAt_const
    · apply contDiffAt_pi.mpr
      rintro ⟨i, k⟩
      exact ((hs i).2 k).clm_apply ((hs (σ i)).1.sub (hs i).1)
    · intro z
      have e : A u z + b u = fun r : I × K =>
          M r.1 r.2 u ((Q (σ r.1) u + ζ (σ r.1) z) - (Q r.1 u + ζ r.1 z)) :=
        funext fun ⟨i, k⟩ => eval u z i k
      rw [e]
      exact hd z
  obtain ⟨f, hf, hsol⟩ := solve_dependent A b (rowSums iv) eqdim
    (rowSums_surjective used) inj bz data
  have sign : ∀ᶠ u in 𝓝 (0 : P), ∀ i, n i (v i u) < 0 ∧
      n i ((Q (σ i) u + ζ (σ i) (f u)) - (Q i u + ζ i (f u))) < 0 := by
    apply eventually_all.mpr
    intro i
    have cX (j : I) : ContinuousAt (fun u => Q j u + ζ j (f u)) 0 :=
      (smooth.self_of_nhds j).1.continuousAt.add
        ((ζ j).continuous.continuousAt.comp hsol.self_of_nhds.1.continuousAt)
    refine (((n i).continuous.continuousAt.comp (vel i)).eventually (gt_mem_nhds (cross i))).and ?_
    refine ((n i).continuous.continuousAt.comp ((cX (σ i)).sub (cX i))).eventually (gt_mem_nhds ?_)
    obtain ⟨t, hpos, ht⟩ := center i
    simpa [Function.comp_def, hf, ht] using mul_neg_of_pos_of_neg hpos (cross i)
  refine ⟨f, hf, ?_⟩
  filter_upwards [hsol, normal, sign] with u hu hn hs
  refine ⟨hu.1, fun z => ?_⟩
  constructor
  · intro h
    apply (hu.2 z).mp
    ext ⟨i, k⟩
    obtain ⟨t, -, ht⟩ := h i
    rw [eval]
    exact (hn i _).mpr ⟨t, ht⟩ k
  · rintro rfl i
    have hz := (hu.2 (f u)).mpr rfl
    obtain ⟨t, ht⟩ := (hn i _).mp (fun k => (eval u (f u) i k).symm.trans (congrFun hz (i, k)))
    refine ⟨t, ?_, ht⟩
    have h := (hs i).2
    rw [ht, map_smul, smul_eq_mul] at h
    exact pos_of_mul_neg_left h (hs i).1.le

end IntervalClose

section IntervalData

variable {d : ℕ} {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L] [DecidableEq L]
  {σ : Equiv.Perm I} {label : I × K → J} {iv : I × K → L}
  {p : I → (J → ℝ) → V d →L[ℝ] ℝ} {M : I → K → (J → ℝ) → V d →L[ℝ] ℝ}
  {v Q : I → (J → ℝ) → V d} {B : I → Submodule ℝ (V d)} {g : I → V d → ℝ}

theorem close_intervals (h : OnWalls σ p Q B g) (hp : PatchSystem label p M v)
    (hl : Labels σ label) (cyc : σ.IsCycleOn (↑(Finset.univ : Finset I)))
    (used_iv : Surjective iv)
    (dim : (∑ i, Module.finrank ℝ (B i)) + Fintype.card L = Fintype.card I * Fintype.card K)
    (center : ∀ i, ∃ t : ℝ, 0 < t ∧ Q (σ i) 0 - Q i 0 = t • v i 0)
    (dep : ∀ᶠ a in 𝓝 (0 : J → ℝ), ∀ z : (i : I) → B i,
      rowSums iv (fun r => M r.1 r.2 a
        ((Q (σ r.1) a + (z (σ r.1)).val) - (Q r.1 a + (z r.1).val))) = 0) :
    ∃ f : (J → ℝ) → (i : I) → B i, f 0 = 0 ∧ ∀ᶠ a in 𝓝 (0 : J → ℝ), ContDiffAt ℝ ∞ f a ∧
      ∀ i, ∃ t : ℝ, 0 < t ∧
        (Q (σ i) a + (f a (σ i)).val) - (Q i a + (f a i).val) = t • v i a := by
  let n := fun i => fderiv ℝ (g i) (Q i 0)
  have cross (i : I) : n i (v i 0) < 0 := by
    obtain ⟨t, ht, he⟩ := center i
    have hc := h.contact.out i
    rw [he, map_smul, smul_eq_mul] at hc
    exact neg_of_mul_neg_right hc ht.le
  have hm (z : (i : I) → B i) (i : I) (k : K) :
      M (σ.symm i) k 0 (offset B i z) = M i k 0 (offset B i z) :=
    (h.switches hp hl i k (z i)).1
  have hs (k : K) : ∃ i, ∀ z : (i : I) → B i, M i k 0 (offset B i z) = 0 := by
    obtain ⟨i, hi⟩ := hl.change k
    exact ⟨i, fun z => (h.switches hp hl i k (z i)).2 hi⟩
  have hd : Module.finrank ℝ ((i : I) → B i) + Fintype.card L =
      Fintype.card I * Fintype.card K := by rw [Module.finrank_pi_fintype]; exact dim
  obtain ⟨f, h₀, hf⟩ := position_equations_intervals (Z := (i : I) → B i) (P := J → ℝ) (E := V d)
    σ cyc iv used_iv hd M Q v (offset B) n (offset_faithful (B := B)) hm hs
    (fun i z => h.tangent i (z i)) cross center (fun i => (hp.regular i).continuousAt) hp.normal
    ((hp.smooth.and h.along).mono fun _ ha i => ⟨(ha.2 i).1, (ha.1 i).2⟩)
    (dep.mono fun a ha z => by simpa only [offset, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, Submodule.subtypeL_apply] using ha z)
  exact ⟨f, h₀, hf.mono fun a ha => ⟨ha.1, (ha.2 (f a)).mpr rfl⟩⟩

structure IntervalConstruction (σ : Equiv.Perm I) (label : I × K → J) (iv : I × K → L)
    (p : I → (J → ℝ) → V d →L[ℝ] ℝ) (M : I → K → (J → ℝ) → V d →L[ℝ] ℝ)
    (v Q : I → (J → ℝ) → V d) (B : I → Submodule ℝ (V d)) (g : I → V d → ℝ) : Prop where
  labels : Labels σ label
  used_iv : Surjective iv
  cycle : σ.IsCycleOn (↑(Finset.univ : Finset I))
  patch : PatchSystem label p M v
  walls : OnWalls σ p Q B g
  count : Fintype.card J = 2 * (d - 1)
  dim : (∑ i, Module.finrank ℝ (B i)) + Fintype.card L = Fintype.card I * Fintype.card K
  center : ∀ i, ∃ t : ℝ, 0 < t ∧ Q (σ i) 0 - Q i 0 = t • v i 0
  dep : ∀ᶠ a in 𝓝 (0 : J → ℝ), ∀ z : (i : I) → B i,
    rowSums iv (fun r => M r.1 r.2 a
      ((Q (σ r.1) a + (z (σ r.1)).val) - (Q r.1 a + (z r.1).val))) = 0

theorem IntervalConstruction.nonzero (h : IntervalConstruction σ label iv p M v Q B g) (i : I) :
    v i 0 ≠ 0 := by
  obtain ⟨t, -, ht⟩ := h.center i
  intro he
  have hh := h.walls.contact.out i
  rw [ht, he, smul_zero, map_zero] at hh
  exact lt_irrefl _ hh

theorem IntervalConstruction.markedMotion (h : IntervalConstruction σ label iv p M v Q B g)
    {F : Gauge d} (hf : SmoothNorm F) (he : Retains F v p) :
    ∃ X W : I → (J → ℝ) → V d, Motion F σ X W g ∧ Detects F W ∧ ∀ i, X i 0 = Q i 0 := by
  obtain ⟨f, h₀, hf'⟩ := close_intervals h.walls h.patch h.labels h.cycle h.used_iv h.dim h.center h.dep
  let X := fun i a => Q i a + offset B i (f a)
  let W := fun i => normalized F ∘ v i
  have hx0 (i : I) : X i 0 = Q i 0 := by simp [X, h₀]
  have hx : (fun i => X i 0) = fun i => Q i 0 := funext hx0
  have hv (i : I) := (h.patch.regular i).continuousAt.eventually_ne (h.nonzero i)
  have hm (i : I) : momentum F ∘ W i =ᶠ[𝓝 0] p i := by
    filter_upwards [hv i, he i] with a ha ha'
    exact (hf.momentum_unit ha).trans ha'
  refine ⟨X, W, ?_, detects_of_columns h.labels.used hm h.patch.columns.self_of_nhds h.patch.rank, hx0⟩
  constructor
  · rw [hx]; exact h.walls.contact
  · intro i
    exact ((h.walls.along.self_of_nhds i).1.add
      ((offset B i).contDiff.contDiffAt.comp 0 hf'.self_of_nhds.1)).of_le (by simp : (1:ℕ∞ω) ≤ ∞)
  · intro i
    exact ((hf.unit_smooth (h.nonzero i)).of_le (by simp : (1:ℕ∞ω) ≤ ∞)).comp 0 (h.patch.regular i)
  · exact fun i => (hv i).mono fun _ hne => hf.unit hne
  · intro i
    filter_upwards [hf', hv i] with a ha hn
    obtain ⟨t, ht, hch⟩ := ha.2 i
    obtain ⟨s, hs, hs'⟩ := hf.flight_time hn ht hch
    exact ⟨s, hs, by rw [show X (σ i) a = X i a + s • W i a from hs', add_sub_cancel_left]⟩
  · exact fun i => h.walls.along.mono fun a ha => ((ha i).2 (f a i)).1
  · intro i
    filter_upwards [h.walls.along, hm i, hm (σ i)] with a ha hi hj
    obtain ⟨c, hc⟩ := ((ha (σ i)).2 (f a (σ i))).2
    rw [Equiv.symm_apply_apply] at hc
    simp only [comp_apply] at hi hj
    exact ⟨c, by rw [hi, hj]; exact hc⟩

/-- Interval-aware assembly data allowing `|L| = 2ν ≥ 2m` uninterrupted intervals of use. -/
structure IntervalData (σ : Equiv.Perm I) (label : I × K → J) (iv : I × K → L)
    (u : I → V d) (q : I → (K → ℝ) → V d →L[ℝ] ℝ)
    (Q : I → (J → ℝ) → V d) (B : I → Submodule ℝ (V d)) (g : I → V d → ℝ) : Prop where
  labels : Labels σ label
  used_iv : Surjective iv
  cycle : σ.IsCycleOn (↑(Finset.univ : Finset I))
  dual : ∀ i, Dual (u i) (q i)
  walls : OnWalls σ (pull label q) Q B g
  count : Fintype.card J = 2 * (d - 1)
  dim : (∑ i, Module.finrank ℝ (B i)) + Fintype.card L = Fintype.card I * Fintype.card K
  center : ∀ i, ∃ t : ℝ, 0 < t ∧ Q (σ i) 0 - Q i 0 = t • u i
  dep : ∀ᶠ a in 𝓝 (0 : J → ℝ), ∀ z : (i : I) → B i,
    rowSums iv (fun r => columns label q r.1 r.2 a
      ((Q (σ r.1) a + (z (σ r.1)).val) - (Q r.1 a + (z r.1).val))) = 0

/-- Given a smooth norm `F` realizing the dual patches and a smooth convex table `Ω`
realizing the walls `g`, `IntervalData` immediately produces an open periodic family of
exact least period `Fintype.card I`. -/
theorem IntervalData.convex_family [Nonempty I]
    {u : I → V d} {q : I → (K → ℝ) → V d →L[ℝ] ℝ}
    (h : IntervalData σ label iv u q Q B g) (hd : 2 ≤ d)
    {F : Gauge d} (hF : SmoothNorm F) {N : I → (K → ℝ) → V d}
    (hn : ∀ i, Normal (u i) (q i) (N i))
    (hret : ∀ i, momentum F ∘ N i =ᶠ[𝓝 0] q i)
    {Ω : Set (V d)} (hΩ : V3.Domain Ω)
    (hdef : ∀ i, Defining Ω (Q i 0) (g i)) :
    OpenFamily F Ω (Fintype.card I) := by
  have hc : IntervalConstruction σ label iv (pull label q) (columns label q)
      (directions label N) Q B g := by
    refine ⟨h.labels, h.used_iv, h.cycle, active_system label h.dual hn, h.walls, h.count, h.dim,
      ?_, h.dep⟩
    intro i
    simpa only [directions, comp_apply, map_zero, (hn i).zero] using h.center i
  obtain ⟨X, W, hmot, hdet, hx0⟩ := hc.markedMotion hF (active_retains label hret)
  have hdefX (i : I) : Defining Ω (X i 0) (g i) := by rw [hx0]; exact hdef i
  have hstab := hmot.contact.convex_stable hΩ.1.2.2.1 hΩ.2 hdefX
  exact hmot.family hF (by omega) ((Module.finrank_pi ℝ).trans h.count) h.cycle hdet
    hΩ.1.2.2.1 hdefX hstab

end IntervalData

end MinkowskiBilliard.V4
