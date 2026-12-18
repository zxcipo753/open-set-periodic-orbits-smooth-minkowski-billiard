module

public import MinkowskiBilliardLean.V4.Order4Cover
public import MinkowskiBilliardLean.V3.PlanarObstruction
public import MinkowskiBilliardLean.V3.ImpactCoordinates

/-! From an order-`> 4` triangular orbit (allowing flat contacts for norms, and positively
curved contacts for tables) to `Order4Config`, completing `FiniteObstruction5`,
`GenericNormsOrder4`, and `GenericTablesOrder4`. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function Real
open scoped ContDiff
namespace MinkowskiBilliard.V4

open V3 V3.Planar V3.Triangle

theorem contDiffAt_deriv {g : ℝ → ℝ} {t : ℝ} (hg : ContDiffAt ℝ ∞ g t) :
    ContDiffAt ℝ ∞ (deriv g) t := by
  have h : deriv g = fun s => fderiv ℝ g s 1 := by funext s; rfl
  rw [h]
  exact (hg.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const

private theorem rows_contact_contDiffAt {X : Idx → P} {b : Axis} {f : Arcs} {u : P → Six}
    (hf : ∀ i, ContDiffAt ℝ ∞ (f i) 0) (hu0 : u 0 = 0) (hu : ContDiffAt ℝ ∞ u 0) :
    ContDiffAt ℝ ∞ (rows X b ∘ contact f (fun j t => u t j)) 0 := by
  refine (rows_smooth X b).contDiffAt.comp 0 ?_
  apply contDiffAt_pi.mpr; rintro ⟨j, l⟩
  have huj : ContDiffAt ℝ ∞ (fun t => u t j) 0 :=
    (ContinuousLinearMap.proj j : Six →L[ℝ] ℝ).contDiff.contDiffAt.comp 0 hu
  have h0j : u 0 j = 0 := congrFun hu0 j
  rcases fin3_cases' l with rfl | rfl | rfl
  · change ContDiffAt ℝ ∞ (fun t => u t j) 0; exact huj
  · change ContDiffAt ℝ ∞ (fun t => f j (u t j)) 0
    exact (show ContDiffAt ℝ ∞ (f j) (u 0 j) by rw [h0j]; exact hf j).comp 0 huj
  · change ContDiffAt ℝ ∞ (fun t => deriv (f j) (u t j)) 0
    exact (show ContDiffAt ℝ ∞ (deriv (f j)) (u 0 j) by rw [h0j]; exact contDiffAt_deriv (hf j)).comp 0 huj

theorem atContact_false_eq {F : Gauge 2} {Ω : Set P} {s : State 2} (j : Fin 3) :
    atContact F Ω s (j, false) = (cycle F Ω s j).1 := rfl

theorem atContact_true_eq {F : Gauge 2} {Ω : Set P} {s : State 2} (j : Fin 3) :
    atContact F Ω s (j, true) = momVector F (cycle F Ω s j).2 := rfl

/-! ### Part 1: Local wall from `GraphAt`, convexity curvature signs, and order-4 surface -/

/-- Turn a smooth graph `GraphAt (frontier Ω) x k g` into a `Wall Ω x`. -/
def wallOfGraphAt {Ω : Set P} {x : P} {k : Bool} {g : ℝ → ℝ}
    (hg : GraphAt (frontier Ω) x k g) : Wall Ω x where
  pt := fun y => arc x k g (y 0)
  coord := fun p _ => param x k p
  base := by simp [arc, hg.2.1]
  smooth := by
    have hnear := (hg.localArc.self_of_nhds hg.1).inside
    rw [param, sub_self, map_zero] at hnear
    have hproj : ContinuousAt (fun y : U 2 => y 0) 0 := (continuous_apply 0).continuousAt
    have ht : Tendsto (fun y : U 2 => y 0) (𝓝 0) (𝓝 (0 : ℝ)) := by simpa using hproj.tendsto
    filter_upwards [ht.eventually hg.2.2.1, ht.eventually hnear] with y hgy hmem
    refine ⟨?_, hmem⟩
    have hproj_sm : ContDiffAt ℝ ∞ (fun z : U 2 => z 0) y :=
      (ContinuousLinearMap.proj (0 : Fin 1) : U 2 →L[ℝ] ℝ).contDiff.contDiffAt
    exact contDiffAt_const.add ((hproj_sm.smul contDiffAt_const).add
      ((hgy.comp y hproj_sm).smul contDiffAt_const))
  proj := contDiff_pi.mpr fun _ => param_smooth x k
  left := fun y => by funext i; fin_cases i; exact (arc_axes x k g (y 0)).1
  right := hg.localArc.mono fun p hp hfp => (hp hfp).atPoint

/-- Curvature sign from convexity: if `N` is an outer normal of a convex domain `Ω` at `x`
and `g` graphs `frontier Ω` at `x`, then `⟨N, basisVec (!k)⟩ * g''(0) ≤ 0`. -/
theorem outer_secondDeriv_nonpos {Ω : Set P} {x N : P} {k : Bool} {g : ℝ → ℝ}
    (hΩ : Domain Ω) (hg : GraphAt (frontier Ω) x k g) (ho : IsOuter Ω x N) :
    inner ℝ N (basisVec (!k)) * iteratedDeriv 2 g 0 ≤ 0 := by
  let φ : ℝ → ℝ := fun t => inner ℝ N (arc x k g t - x)
  have hφ_eq : φ = fun t => t * inner ℝ N (basisVec k) + g t * inner ℝ N (basisVec (!k)) := by
    funext t
    simp only [φ, arc, add_sub_cancel_left, inner_add_right, real_inner_smul_right]
  have hg_sm : ContDiffAt ℝ ∞ g 0 := hg.2.2.1.self_of_nhds
  have hφ_sm : ContDiffAt ℝ ∞ φ 0 := by
    rw [hφ_eq]; exact (contDiffAt_id.mul contDiffAt_const).add (hg_sm.mul contDiffAt_const)
  have hφ0 : φ 0 = 0 := by simp [φ, arc, hg.2.1]
  have hφ_le : ∀ᶠ t in 𝓝 (0 : ℝ), φ t ≤ 0 := by
    obtain ⟨G, hG, r, hr, hN⟩ := ho
    have hnear := (hg.localArc.self_of_nhds hg.1).inside
    rw [param, sub_self, map_zero] at hnear
    filter_upwards [hnear] with t ht
    have hmax := Polar.normal_max hΩ hg.1 hG hr hN (arc x k g t) ht.1
    simp only [innerSL_apply_apply] at hmax
    change inner ℝ N (arc x k g t - x) ≤ 0
    rw [inner_sub_right]; linarith
  have hφ_max : IsLocalMax φ 0 := hφ_le.mono fun t ht => by simpa [hφ0] using ht
  have hd1 : deriv φ 0 = 0 := hφ_max.deriv_eq_zero
  have hd2_eq : iteratedDeriv 2 φ 0 = inner ℝ N (basisVec (!k)) * iteratedDeriv 2 g 0 := by
    have hlin : ContDiffAt ℝ ∞ (fun t : ℝ => t * inner ℝ N (basisVec k)) 0 :=
      contDiffAt_id.mul contDiffAt_const
    have hgm : ContDiffAt ℝ ∞ (fun t : ℝ => g t * inner ℝ N (basisVec (!k))) 0 :=
      hg_sm.mul contDiffAt_const
    rw [hφ_eq, iteratedDeriv_fun_add (hlin.of_le (by simp)) (hgm.of_le (by simp))]
    have hlin2 : iteratedDeriv 2 (fun t : ℝ => t * inner ℝ N (basisVec k)) 0 = 0 := by
      have hd1' : deriv (fun t : ℝ => t * inner ℝ N (basisVec k)) = fun _ => inner ℝ N (basisVec k) := by
        funext t
        have := ((hasDerivAt_id' t).mul_const (inner ℝ N (basisVec k))).deriv
        simp [this]
      rw [iteratedDeriv_succ, iteratedDeriv_one, hd1']; simp
    have hgm2 : iteratedDeriv 2 (fun t : ℝ => g t * inner ℝ N (basisVec (!k))) 0 =
        inner ℝ N (basisVec (!k)) * iteratedDeriv 2 g 0 := by
      have heq : (fun t : ℝ => g t * inner ℝ N (basisVec (!k))) = fun t => inner ℝ N (basisVec (!k)) * g t := by
        funext t; ring
      rw [heq, iteratedDeriv_const_mul _ (hg_sm.of_le (by simp))]
    rw [hlin2, hgm2, zero_add]
  rw [← hd2_eq]
  by_contra hpos
  push Not at hpos
  rw [iteratedDeriv_succ, iteratedDeriv_one] at hpos
  have hd_sm : ContDiffAt ℝ ∞ (deriv φ) 0 := contDiffAt_deriv hφ_sm
  have hslope : Tendsto (fun t : ℝ => (deriv φ t - deriv φ 0) / t) (𝓝[≠] 0) (𝓝 (deriv (deriv φ) 0)) := by
    have := (hd_sm.differentiableAt (by simp)).hasDerivAt.tendsto_slope_zero
    simpa [smul_eq_mul, div_eq_inv_mul] using this
  have hgt_deriv : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < deriv φ t := by
    have hle : (𝓝[>] (0 : ℝ)) ≤ 𝓝[≠] (0 : ℝ) := nhdsWithin_mono 0 fun _ ht => ne_of_gt ht
    have h1 : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < (deriv φ t - deriv φ 0) / t :=
      (hslope.mono_left hle).eventually (lt_mem_nhds hpos)
    filter_upwards [h1, self_mem_nhdsWithin] with t ht ht0
    rw [hd1, sub_zero] at ht
    exact (div_pos_iff_of_pos_right ht0).mp ht
  have hφ_ev_sm : ∀ᶠ t in 𝓝 (0 : ℝ), ContDiffAt ℝ ∞ φ t := by
    rw [hφ_eq]
    filter_upwards [hg.2.2.1] with t ht
    exact (contDiffAt_id.mul contDiffAt_const).add (ht.mul contDiffAt_const)
  obtain ⟨r1, hr1, h1⟩ := Metric.eventually_nhds_iff.mp (hφ_ev_sm.and hφ_le)
  have hgt_nhds : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < t → 0 < deriv φ t :=
    eventually_nhdsWithin_iff.mp hgt_deriv
  obtain ⟨r2, hr2, h2⟩ := Metric.eventually_nhds_iff.mp hgt_nhds
  let δ : ℝ := min r1 r2 / 2
  have hδ0 : 0 < δ := half_pos (lt_min hr1 hr2)
  have hδ1 : ∀ t ∈ Icc (0 : ℝ) δ, ContDiffAt ℝ ∞ φ t ∧ φ t ≤ 0 := by
    intro t ht
    have hdist : dist t 0 < r1 := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
      have : δ < r1 := by dsimp only [δ]; linarith [min_le_left r1 r2, lt_min hr1 hr2]
      linarith [ht.2]
    exact h1 hdist
  have hδ2 : ∀ t ∈ Ioo (0 : ℝ) δ, 0 < deriv φ t := by
    intro t ht
    have hdist : dist t 0 < r2 := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg ht.1.le]
      have : δ < r2 := by dsimp only [δ]; linarith [min_le_right r1 r2, lt_min hr1 hr2]
      linarith [ht.2]
    exact h2 hdist ht.1
  have hmono : StrictMonoOn φ (Icc 0 δ) :=
    strictMonoOn_of_deriv_pos (convex_Icc 0 δ)
      (fun t ht => (hδ1 t ht).1.continuousAt.continuousWithinAt)
      (fun t ht => by rw [interior_Icc] at ht; exact hδ2 t ht)
  have hlt : φ 0 < φ δ := hmono ⟨le_rfl, hδ0.le⟩ ⟨hδ0.le, le_rfl⟩ hδ0
  linarith [(hδ1 δ ⟨hδ0.le, le_rfl⟩).2, hφ0]

/-- Three vectors satisfying `Surround N` are pairwise non-collinear (`det2 (N 0) (N 1) ≠ 0`). -/
theorem det2_ne_of_surround {N : Fin 3 → P} (h : Surround N) : det2 (N 0) (N 1) ≠ 0 := by
  intro hdet
  obtain ⟨v, hv0, hv1⟩ := h.2 0
  rw [show (0 : Fin 3) + 1 = 1 by decide] at hv1
  have hN1_ne : N 1 ≠ 0 := fun h0 => by rw [h0, inner_zero_left] at hv1; exact lt_irrefl 0 hv1
  have horth : inner ℝ (N 0) (rotJ (N 1)) = 0 := by
    rw [inner_rotJ_eq_det2]; unfold det2 at hdet ⊢; linarith
  have hrot_ne : rotJ (N 1) ≠ 0 := fun h0 => hN1_ne (by
    ext k; rcases fin2_cases' k with rfl | rfl
    · have := congrArg (fun w : P => w 1) h0; simpa [rotJ] using this
    · have := congrArg (fun w : P => w 0) h0
      simp only [rotJ, PiLp.zero_apply, Matrix.cons_val_zero, neg_eq_zero] at this
      exact this)
  obtain ⟨c, hc⟩ := eq_smul_rotJ_of_inner_zero horth hrot_ne
  have hN0_eq : N 0 = (-c) • N 1 := by
    rw [hc]; ext k; rcases fin2_cases' k with rfl | rfl <;> simp [rotJ]
  have hc_pos : 0 < c := by
    have h0' : 0 < (-c) * inner ℝ (N 1) v := by
      simpa [hN0_eq, real_inner_smul_left] using hv0
    nlinarith
  obtain ⟨u, hu1, hu2⟩ := h.2 1
  obtain ⟨w, hw2, hw0⟩ := h.2 2
  have hsum := h.1 0
  simp only [show (0 : Fin 3) + 1 = 1 by decide, show (0 : Fin 3) + 2 = 2 by decide] at hsum
  have hN2_eq : N 2 = (c - 1) • N 1 := by
    have h2 : N 2 = -(N 0 + N 1) := eq_neg_of_add_eq_zero_left (by rw [add_comm]; exact hsum)
    rw [h2, hN0_eq]; module
  have hu2' : (c - 1) * inner ℝ (N 1) u < 0 := by
    simpa [show (1 : Fin 3) + 1 = 2 by decide, hN2_eq, real_inner_smul_left] using hu2
  have hw2' : 0 < (c - 1) * inner ℝ (N 1) w := by
    simpa [hN2_eq, real_inner_smul_left] using hw2
  have hw0' : (-c) * inner ℝ (N 1) w < 0 := by
    simpa [show (2 : Fin 3) + 1 = 0 by decide, hN0_eq, real_inner_smul_left] using hw0
  have hcm1_neg : c - 1 < 0 := by nlinarith
  have h1 : inner ℝ (N 1) w < 0 := by nlinarith
  have h2 : 0 < inner ℝ (N 1) w := by nlinarith
  linarith

/-- From `¬ OrderLE F Ω s 4`, construct the 2D contact parameterization `u : P → Six` with
free coordinates `(0, false), (1, false)` and 4th-order vanishing of the six stationary rows. -/
theorem order4_surface {F : Gauge 2} {Ω : Set P} {s : State 2} {b : Axis} {f : Arcs}
    (hF : SmoothNorm F) (hΩ : Domain Ω) (hs : s ∈ triangles F Ω)
    (hn : ¬ OrderLE F Ω s 4) (hg : LocalGraphs F Ω s b f) :
    ∃ u : P → Six, u 0 = 0 ∧ ContDiffAt ℝ ∞ u 0 ∧
      (∀ t : P, u t (0, false) = t 0 ∧ u t (1, false) = t 1) ∧
      VanishThrough (rows (atContact F Ω s) b ∘ contact f (fun i t => u t i)) 0 4 := by
  let X := atContact F Ω s
  let A : Wall Ω (cycle F Ω s 0).1 := wallOfGraphAt (hg (0, false))
  let B : Wall Ω (cycle F Ω s 1).1 := wallOfGraphAt (hg (1, false))
  obtain ⟨fl⟩ := flights_exist le_rfl hF hΩ hs hn (cycle_step hs 0) (cycle_step hs 1) (cycle_step hs 2) A B
  let toTwo : P →L[ℝ] Two 2 :=
    (ContinuousLinearMap.pi fun _ : Fin 1 => (EuclideanSpace.proj (0 : Fin 2) : P →L[ℝ] ℝ)).prod
    (ContinuousLinearMap.pi fun _ : Fin 1 => (EuclideanSpace.proj (1 : Fin 2) : P →L[ℝ] ℝ))
  have htoTwo (y : P) : toTwo y = (fun _ => y 0, fun _ => y 1) := by
    ext i <;> fin_cases i <;> rfl
  let S : P → State 2 := fun y => shot F A B (toTwo y)
  have hS0 : S 0 = s := by
    change shot F A B (toTwo 0) = s
    rw [map_zero]; exact shot_at (cycle_step hs 0) A B
  have hS_sm : ContDiffAt ℝ ∞ S 0 := by
    have hsn := (shot_near hF hΩ (cycle_step hs 0) A B).1
    exact (show ContDiffAt ℝ ∞ (shot F A B) (toTwo 0) by rw [map_zero]; exact hsn).comp 0
      toTwo.contDiff.contDiffAt
  let cyc : Fin 3 → P → State 2 := fun j y =>
    if j = 0 then S y else if j = 1 then fl.second (toTwo y) else fl.third (toTwo y)
  let nxt : Fin 3 → P → State 2 := fun j y =>
    if j = 0 then fl.second (toTwo y) else if j = 1 then fl.third (toTwo y) else fl.last (toTwo y)
  have h10 : ((1 : Fin 3) = 0) = False := by decide
  have h20 : ((2 : Fin 3) = 0) = False := by decide
  have h21 : ((2 : Fin 3) = 1) = False := by decide
  have hcyc0 (j : Fin 3) : cyc j 0 = cycle F Ω s j := by
    rcases fin3_cases' j with rfl | rfl | rfl
    · exact hS0
    · simp only [cyc, h10, ↓reduceIte, map_zero, fl.second_zero]; rfl
    · simp only [cyc, h20, h21, ↓reduceIte, map_zero, fl.third_zero]; rfl
  have hcyc_sm (j : Fin 3) : ContDiffAt ℝ ∞ (cyc j) 0 := by
    rcases fin3_cases' j with rfl | rfl | rfl
    · exact hS_sm
    · simp only [cyc, h10, ↓reduceIte]
      exact (show ContDiffAt ℝ ∞ fl.second (toTwo 0) by rw [map_zero]; exact fl.smooth₂).comp 0
        toTwo.contDiff.contDiffAt
    · simp only [cyc, h20, h21, ↓reduceIte]
      exact (show ContDiffAt ℝ ∞ fl.third (toTwo 0) by rw [map_zero]; exact fl.smooth₃).comp 0
        toTwo.contDiff.contDiffAt
  have hnxt_sm (j : Fin 3) : ContDiffAt ℝ ∞ (nxt j) 0 := by
    rcases fin3_cases' j with rfl | rfl | rfl
    · simp only [nxt, ↓reduceIte]
      exact (show ContDiffAt ℝ ∞ fl.second (toTwo 0) by rw [map_zero]; exact fl.smooth₂).comp 0
        toTwo.contDiff.contDiffAt
    · simp only [nxt, h10, ↓reduceIte]
      exact (show ContDiffAt ℝ ∞ fl.third (toTwo 0) by rw [map_zero]; exact fl.smooth₃).comp 0
        toTwo.contDiff.contDiffAt
    · simp only [nxt, h20, h21, ↓reduceIte]
      exact (show ContDiffAt ℝ ∞ fl.last (toTwo 0) by rw [map_zero]; exact fl.smooth₄).comp 0
        toTwo.contDiff.contDiffAt
  have htoTwo_tend : Tendsto toTwo (𝓝 (0 : P)) (𝓝 (0 : Two 2)) := by
    have h := (toTwo.continuous.continuousAt (x := (0 : P))).tendsto
    rwa [map_zero] at h
  have hsteps : ∀ᶠ y in 𝓝 (0 : P),
      (∀ j : Fin 3, Step F Ω (cyc j y) (nxt j y)) ∧
      (cyc 1 y).1 = B.pt (fun _ => y 1) := by
    filter_upwards [htoTwo_tend.eventually fl.near] with y hy
    refine ⟨fun j => ?_, ?_⟩
    · rcases fin3_cases' j with rfl | rfl | rfl
      · exact hy.1
      · exact hy.2.2.1
      · exact hy.2.2.2
    · change (fl.second (toTwo y)).1 = B.pt (fun _ => y 1)
      simpa [htoTwo y] using hy.2.1
  have hwraps (j : Fin 3) : VanishThrough (fun y => nxt j y - cyc (j + 1) y) 0 4 := by
    rcases fin3_cases' j with rfl | rfl | rfl
    · change VanishThrough (fun y => fl.second (toTwo y) - fl.second (toTwo y)) 0 4
      simp [VanishThrough]
    · change VanishThrough (fun y => fl.third (toTwo y) - fl.third (toTwo y)) 0 4
      simp [VanishThrough]
    · have hcom : (fun y : P => nxt 2 y - cyc (2 + 1) y) = (fun z => fl.last z - shot F A B z) ∘ toTwo := by
        funext y; simp [nxt, cyc, S, h20, h21]
      rw [hcom]
      exact VanishThrough.comp (f := fun z => fl.last z - shot F A B z) (τ := toTwo)
        (by rw [map_zero]; exact fl.smooth₄.sub (shot_near hF hΩ (cycle_step hs 0) A B).1)
        toTwo.contDiff.contDiffAt (by rw [map_zero]; exact fl.vanish)
  let ptOf : Idx → P → P := fun i y => phasePoint F (cyc i.1 y) i.2
  have hpt_sm (i : Idx) : ContDiffAt ℝ ∞ (ptOf i) 0 := by
    have ho : cyc i.1 0 ∈ outgoing F Ω := (hsteps.self_of_nhds.1 i.1).1
    exact (phasePoint_smooth hF ho i.2).comp 0 (hcyc_sm i.1)
  have hpt0 (i : Idx) : ptOf i 0 = X i := by
    rcases i with ⟨j, m⟩
    cases m
    · simp only [ptOf, hcyc0, X, atContact_false_eq, phasePoint, Bool.false_eq_true, ↓reduceIte]
    · simp only [ptOf, hcyc0, X, atContact_true_eq, phasePoint, ↓reduceIte]
  let u : P → Six := fun y i =>
    if i = (0, false) then y 0
    else if i = (1, false) then y 1
    else param (X i) (b i) (ptOf i y)
  have hu_near (i : Idx) : (fun y => u y i) =ᶠ[𝓝 0] fun y => param (X i) (b i) (ptOf i y) := by
    by_cases h0 : i = (0, false)
    · subst h0
      refine Eventually.of_forall fun y => ?_
      simp only [u, ↓reduceIte, ptOf, cyc, phasePoint, S, shot, htoTwo]
      exact (arc_axes (X (0, false)) (b (0, false)) (f (0, false)) (y 0)).1.symm
    · by_cases h1 : i = (1, false)
      · subst h1
        filter_upwards [hsteps] with y hy
        simp only [u, h0, ↓reduceIte, ptOf, phasePoint]
        rw [hy.2]
        exact (arc_axes (X (1, false)) (b (1, false)) (f (1, false)) (y 1)).1.symm
      · exact Eventually.of_forall fun y => by simp [u, h0, h1]
  have hu0 : u 0 = 0 := by
    funext i
    rw [(hu_near i).eq_of_nhds, hpt0 i]
    simp [param]
  have hu_sm : ContDiffAt ℝ ∞ u 0 := by
    apply contDiffAt_pi.mpr; intro i
    exact (((param_smooth (X i) (b i)).contDiffAt.comp 0 (hpt_sm i)).congr_of_eventuallyEq (hu_near i))
  have hfree : ∀ t : P, u t (0, false) = t 0 ∧ u t (1, false) = t 1 := fun t => by simp [u]
  have hlocal_arc (i : Idx) : ∀ᶠ y in 𝓝 (0 : P), LocalArc (oval F Ω i.2) (X i) (b i) (f i) (ptOf i y) := by
    have ht : Tendsto (ptOf i) (𝓝 0) (𝓝 (X i)) :=
      (hpt_sm i).continuousAt.tendsto.mono_right (by rw [hpt0 i])
    filter_upwards [ht.eventually (hg i).localArc, hsteps] with y hy hst
    exact hy (phasePoint_mem hF (hst.1 i.1).1 i.2)
  have hpoint_near (i : Idx) :
      ∀ᶠ y in 𝓝 (0 : P), point X b (contact f (fun j t => u t j) y) i = ptOf i y := by
    filter_upwards [hu_near i, hlocal_arc i] with y hy hl
    change arc (X i) (b i) (f i) (u y i) = ptOf i y
    rw [hy]; exact hl.atPoint
  have hrow_van (i : Idx) :
      VanishThrough (fun y => (rows X b ∘ contact f (fun j t => u t j)) y i) 0 4 := by
    let j := stepIndex i
    let A1 := cyc j
    let B1 := cyc (j + 1)
    let T1 := nxt j
    have ha : ContDiffAt ℝ ∞ A1 0 := hcyc_sm j
    have hb : ContDiffAt ℝ ∞ B1 0 := hcyc_sm (j + 1)
    have ht : ContDiffAt ℝ ∞ T1 0 := hnxt_sm j
    have hv : VanishThrough (fun y => (A1 y, T1 y) - (A1 y, B1 y)) 0 4 := by
      apply ((hwraps j).clm_comp (ContinuousLinearMap.inr ℝ (State 2) (State 2)) (ht.sub hb)).congr
      exact Eventually.of_forall fun y => Prod.ext (sub_self _).symm rfl
    have hbase : start F (A1 0) (B1 0) i.2 = X i := by
      dsimp only [A1, B1]; rw [hcyc0 j, hcyc0 (j + 1)]; exact start_cycle F Ω s i
    have hs_law := law_smooth (b := b) hF (hsteps.self_of_nhds.1 j).1
      (hsteps.self_of_nhds.1 (j + 1)).1 i hbase (f := f) (hg i).2.2.1.self_of_nhds
    have hz := VanishThrough.postcomp (ha.prodMk ht) (ha.prodMk hb) hs_law hv
    have h0_st : start F (A1 0) (T1 0) i.2 = X i := by
      have he : T1 0 = B1 0 := sub_eq_zero.mp (hwraps j).zero_apply
      rwa [he]
    have hc_st : ContDiffAt ℝ ∞ (fun y => start F (A1 y) (T1 y) i.2) 0 := by
      unfold start; split
      · exact (phasePoint_smooth hF (hsteps.self_of_nhds.1 j).1 _).comp 0 ha
      · exact (phasePoint_smooth hF (hsteps.self_of_nhds.1 j).out _).comp 0 ht
    have h_law_zero : ∀ᶠ y in 𝓝 (0 : P), law F X b f i (A1 y) (T1 y) = 0 := by
      have ht_st : Tendsto (fun y => start F (A1 y) (T1 y) i.2) (𝓝 0) (𝓝 (X i)) :=
        hc_st.continuousAt.tendsto.mono_right (by rw [h0_st])
      filter_upwards [hsteps, ht_st.eventually (hg i).localArc] with y hst hl
      have hst' := hst.1 j
      have hm : start F (A1 y) (T1 y) i.2 ∈ oval F Ω i.2 := by
        unfold start; split
        · exact phasePoint_mem hF hst'.1 _
        · exact phasePoint_mem hF hst'.out _
      exact law_zero hF hst' i (hl hm)
    have hlaw_van : VanishThrough (fun y => law F X b f i (A1 y) (B1 y)) 0 4 := by
      have hsub_sm : ContDiffAt ℝ ∞ (fun y => law F X b f i (A1 y) (T1 y) - law F X b f i (A1 y) (B1 y)) 0 :=
        ((show ContDiffAt ℝ ∞ (uncurry (law F X b f i)) (A1 0, T1 0) by
          have he : T1 0 = B1 0 := sub_eq_zero.mp (hwraps j).zero_apply; rw [he]; exact hs_law).comp 0
          (ha.prodMk ht)).sub (hs_law.comp 0 (ha.prodMk hb))
      apply (hz.clm_comp (-ContinuousLinearMap.id ℝ ℝ) hsub_sm).congr
      filter_upwards [h_law_zero] with y hy
      simp [hy]
    apply hlaw_van.congr
    filter_upwards [hpoint_near (forward i), hpoint_near (back i), hu_near i] with y hyf hyb hyu
    have hstart_eq : start F (A1 y) (B1 y) i.2 = ptOf i y := by
      rcases i with ⟨r, m⟩; cases m <;> simp [start, A1, B1, j, stepIndex, ptOf]
    have hforce_eq : forceVec F (A1 y) (B1 y) i.2 = ptOf (forward i) y - ptOf (back i) y := by
      rcases i with ⟨r, m⟩; cases m <;> simp [forceVec, A1, B1, j, stepIndex, forward, back, ptOf]
    change law F X b f i (A1 y) (B1 y) = rows X b (contact f (fun k t => u t k) y) i
    rw [law, hstart_eq, hforce_eq, rows, hyf, hyb]
    change sign i * inner ℝ (velocity (b i) (deriv (f i) (param (X i) (b i) (ptOf i y)))) _ =
      sign i * inner ℝ (velocity (b i) (deriv (f i) (u y i))) _
    rw [hyu]
  refine ⟨u, hu0, hu_sm, hfree, ?_⟩
  have hsm_all := rows_contact_contDiffAt (X := X) (b := b) (fun j => (hg j).2.2.1.self_of_nhds) hu0 hu_sm
  intro n hn4
  apply ContinuousMultilinearMap.ext; intro v; funext i
  let L := (ContinuousLinearMap.proj i : Six →L[ℝ] ℝ)
  have he := hrow_van i n hn4
  have hcomp_eq : L ∘ (rows X b ∘ contact f (fun j t => u t j)) =
      fun y => (rows X b ∘ contact f (fun j t => u t j)) y i := rfl
  rw [← hcomp_eq, L.iteratedFDeriv_comp_left hsm_all (by simp)] at he
  exact DFunLike.congr_fun he v

/-- Helper: `deriv` of rescaled `t ↦ c * g (t / c)`. -/
private theorem deriv_rescale {c : ℝ} (hc : c ≠ 0) {g : ℝ → ℝ} {t : ℝ}
    (hg : DifferentiableAt ℝ g (t / c)) :
    deriv (fun s => c * g (s / c)) t = deriv g (t / c) := by
  have hd : HasDerivAt (fun s => c * g (s / c)) (c * (deriv g (t / c) * c⁻¹)) t := by
    have h1 : HasDerivAt (fun s : ℝ => s / c) c⁻¹ t := by
      simpa [div_eq_mul_inv] using (hasDerivAt_id' t).mul_const c⁻¹
    exact (hg.hasDerivAt.comp t h1).const_mul c
  rw [hd.deriv]; field_simp [hc]

private theorem iteratedDeriv2_rescale {c : ℝ} (hc : c ≠ 0) {g : ℝ → ℝ}
    (hg : ContDiffAt ℝ ∞ g 0) :
    iteratedDeriv 2 (fun s => c * g (s / c)) 0 = c⁻¹ * iteratedDeriv 2 g 0 := by
  have h1 : deriv (fun s => c * g (s / c)) =ᶠ[𝓝 0] fun s => deriv g (s / c) := by
    have ht : Tendsto (fun s : ℝ => s / c) (𝓝 (0 : ℝ)) (𝓝 0) := by
      have h := ((continuous_id.div_const c).continuousAt (x := (0 : ℝ))).tendsto
      simpa [zero_div] using h
    have hg1 : ∀ᶠ s in 𝓝 (0 : ℝ), ContDiffAt ℝ 1 g s :=
      (hg.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).eventually (by simp)
    filter_upwards [ht.eventually hg1] with s hs
    exact deriv_rescale hc (hs.differentiableAt (by simp))
  rw [iteratedDeriv_succ, iteratedDeriv_one, iteratedDeriv_succ, iteratedDeriv_one, h1.deriv_eq]
  have hd_sm : ContDiffAt ℝ ∞ (deriv g) 0 := contDiffAt_deriv hg
  have hdiv : HasDerivAt (fun s : ℝ => s / c) c⁻¹ 0 := by
    simpa [div_eq_mul_inv] using (hasDerivAt_id' (0 : ℝ)).mul_const c⁻¹
  have hcomp : HasDerivAt (deriv g ∘ fun s => s / c) (deriv (deriv g) (0 / c) * c⁻¹) 0 :=
    HasDerivAt.comp 0 (show HasDerivAt (deriv g) (deriv (deriv g) (0 / c)) (0 / c) by
      rw [zero_div]; exact (hd_sm.differentiableAt (by simp)).hasDerivAt) hdiv
  change deriv (deriv g ∘ fun s => s / c) 0 = _
  rw [hcomp.deriv, zero_div, mul_comm]

private theorem deriv_neg_mirror {g : ℝ → ℝ} {t : ℝ} (hg : DifferentiableAt ℝ g (-t)) :
    deriv (fun s => -g (-s)) t = deriv g (-t) := by
  have hd : HasDerivAt (fun s => -g (-s)) (-(deriv g (-t) * (-1))) t :=
    (hg.hasDerivAt.comp t (hasDerivAt_neg t)).neg
  rw [hd.deriv]; ring

private theorem iteratedDeriv2_neg_mirror {g : ℝ → ℝ} (hg : ContDiffAt ℝ ∞ g 0) :
    iteratedDeriv 2 (fun s => -g (-s)) 0 = -iteratedDeriv 2 g 0 := by
  have h1 : deriv (fun s => -g (-s)) =ᶠ[𝓝 0] fun s => deriv g (-s) := by
    have ht : Tendsto (fun s : ℝ => -s) (𝓝 (0 : ℝ)) (𝓝 0) := by
      have h := (continuous_neg.continuousAt (x := (0 : ℝ))).tendsto
      simpa [neg_zero] using h
    have hg1 : ∀ᶠ s in 𝓝 (0 : ℝ), ContDiffAt ℝ 1 g s :=
      (hg.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).eventually (by simp)
    filter_upwards [ht.eventually hg1] with s hs
    exact deriv_neg_mirror (hs.differentiableAt (by simp))
  rw [iteratedDeriv_succ, iteratedDeriv_one, iteratedDeriv_succ, iteratedDeriv_one, h1.deriv_eq]
  have hd_sm : ContDiffAt ℝ ∞ (deriv g) 0 := contDiffAt_deriv hg
  have hcomp : HasDerivAt (deriv g ∘ fun s : ℝ => -s) (deriv (deriv g) (-0) * (-1)) 0 :=
    HasDerivAt.comp 0 (show HasDerivAt (deriv g) (deriv (deriv g) (-0)) (-0) by
      rw [neg_zero]; exact (hd_sm.differentiableAt (by simp)).hasDerivAt) (hasDerivAt_neg (0 : ℝ))
  change deriv (deriv g ∘ fun s : ℝ => -s) 0 = _
  rw [hcomp.deriv, neg_zero]; ring

/-- Curvature sign helper for the dual body `Polar.ball H` of a `SmoothNorm F`. -/
theorem triangle_curv_signs {F : Gauge 2} {Ω : Set P} {s : State 2} {b : Axis} {f : Arcs}
    (hF : SmoothNorm F) (hΩ : Domain Ω) (hs : s ∈ triangles F Ω) (hg : LocalGraphs F Ω s b f) :
    let X := atContact F Ω s
    let d : Jet5 := fun i k => iteratedDeriv (k.val + 1) (f i) 0
    (∀ i, normalCoeff X b i ≠ 0) ∧
    (∀ i, eEdge b d i ≠ 0) ∧
    (∀ j : Fin 3, dDiag X b d (j, true) < 0) ∧
    (∀ j : Fin 3, dDiag X b d (j, false) ≤ 0) := by
  intro X d
  obtain ⟨hn_blk, he_blk⟩ := nonzero_blocks hF hs hg
  have hed_ne (i : Idx) : eEdge b d i ≠ 0 := by
    have h := he_blk i
    unfold eEdge Tvec
    simp only [d, Fin.val_zero, zero_add, iteratedDeriv_one]
    exact h
  have hcurv_f (j : Fin 3) : dDiag X b d (j, false) ≤ 0 := by
    have hh := cycle_step hs (j - 1)
    rw [sub_add_cancel] at hh
    have ho : IsOuter Ω (X (j, false)) (jumps F Ω s j) :=
      Polar.jump_normal (ContinuousLinearEquiv.refl ℝ _) hF hh
    have hle := outer_secondDeriv_nonpos hΩ (hg (j, false)) ho
    have hnc_eq : normalCoeff X b (j, false) = inner ℝ (jumps F Ω s j) (basisVec (!(b (j, false)))) := by
      rw [real_inner_comm]
      unfold normalCoeff sign forward back jumps X
      simp only [Bool.false_eq_true, ↓reduceIte, atContact_true_eq, neg_one_mul, ← inner_neg_right, neg_sub]
    unfold dDiag
    rw [hnc_eq]; exact hle
  have hcurv_t (j : Fin 3) : dDiag X b d (j, true) < 0 := by
    obtain ⟨H, hH, _, hb, hm⟩ := polar_support hF
    have hΩH := Polar.ball_domain le_rfl hH
    have hpH := Polar.ball_positive hH
    have hgH : GraphAt (frontier (Polar.ball H)) (X (j, true)) (b (j, true)) (f (j, true)) := by
      rw [← hb]; exact hg (j, true)
    have ho : IsOuter (Polar.ball H) (X (j, true)) (sides F Ω s j) := by
      obtain ⟨r, hr, heq⟩ := sides_eq hs j
      have h := hm _ (cycle_step hs j).1.2.1
      refine ⟨_, Polar.level_defining hH h.1, r, hr, ?_⟩
      rw [show X (j, true) = momVector F (cycle F Ω s j).2 from rfl, heq, map_smul,
        Polar.level_deriv hH (unit_ne_zero h.1), h.2]
    have hle := outer_secondDeriv_nonpos hΩH hgH ho
    have hne2 : iteratedDeriv 2 (f (j, true)) 0 ≠ 0 := graph_curved hpH hgH
    have hnc_eq : normalCoeff X b (j, true) = inner ℝ (sides F Ω s j) (basisVec (!(b (j, true)))) := by
      rw [real_inner_comm]
      unfold normalCoeff sign forward back sides X
      simp only [↓reduceIte, atContact_false_eq, one_mul]
    have hd_le : dDiag X b d (j, true) ≤ 0 := by unfold dDiag; rw [hnc_eq]; exact hle
    have hd_ne : dDiag X b d (j, true) ≠ 0 := mul_ne_zero (hn_blk (j, true)) hne2
    exact lt_of_le_of_ne hd_le hd_ne
  exact ⟨hn_blk, hed_ne, hcurv_t, hcurv_f⟩

/-! ### Part 2: Reduction of norms to `Order4Config` → `FiniteObstruction5` & `GenericNormsOrder4` -/

theorem norm_to_order4Config {F : Gauge 2} {Ω : Set P} {s : State 2}
    (hF : SmoothNorm F) (hΩ : Domain Ω) (hs : s ∈ triangles F Ω) (hn : ¬ OrderLE F Ω s 4) :
    ∃ (b : Axis) (σ : Fin 3 → Bool) (C : Order4Config b σ),
      ∀ j : Fin 3, ∀ m : Fin 6,
        iteratedDeriv m.val ((F : P → ℝ) ∘ direction)
          (graphToAngle (b (j, true)) (σ j) (C.d (j, true))) =
          graphToSupportJet5 (b (j, true)) (σ j) (C.X (j, true)) (C.d (j, true)) m := by
  obtain ⟨b, f, hg⟩ := localGraphs_of_triangle hF hΩ hs
  obtain ⟨u, hu0, hu_sm, hfree, hstat⟩ := order4_surface hF hΩ hs hn hg
  obtain ⟨hnc_ne, hed_ne, hcurv_t, hcurv_f⟩ := triangle_curv_signs hF hΩ hs hg
  let X := atContact F Ω s
  have h01_ne : X (1, false) - X (0, false) ≠ 0 := chord_ne (cycle_step hs 0)
  let c : ℝ := ‖X (1, false) - X (0, false)‖⁻¹
  have hc_pos : 0 < c := inv_pos.mpr (norm_pos_iff.mpr h01_ne)
  have hc_ne : c ≠ 0 := hc_pos.ne'
  let X' : Idx → P := fun i => match i with
    | (j, false) => c • (X (j, false) - X (0, false))
    | (j, true) => X (j, true)
  let f' : Arcs := fun i t => match i with
    | (j, false) => c * f (j, false) (t / c)
    | (j, true) => f (j, true) t
  let u' : P → Six := fun t i => match i with
    | (j, false) => c * u (c⁻¹ • t) (j, false)
    | (j, true) => u (c⁻¹ • t) (j, true)
  have hf'0 (i : Idx) : f' i 0 = 0 := by
    rcases i with ⟨j, m⟩; cases m <;> simp [f', (hg _).2.1]
  have hf'_sm (i : Idx) : ContDiffAt ℝ ∞ (f' i) 0 := by
    rcases i with ⟨j, m⟩; cases m with
    | false =>
      have hdiv : ContDiffAt ℝ ∞ (fun t : ℝ => t / c) 0 := contDiffAt_id.div_const c
      exact contDiffAt_const.mul ((show ContDiffAt ℝ ∞ (f (j, false)) (0 / c) by
        rw [zero_div]; exact (hg (j, false)).2.2.1.self_of_nhds).comp 0 hdiv)
    | true => exact (hg (j, true)).2.2.1.self_of_nhds
  have hu'0 : u' 0 = 0 := by
    funext ⟨j, m⟩; cases m <;> simp [u', hu0]
  have hsc : ContDiffAt ℝ ∞ (fun t : P => c⁻¹ • t) 0 :=
    (contDiffAt_const (c := c⁻¹)).smul contDiffAt_id
  have hu_comp : ContDiffAt ℝ ∞ (fun t : P => u (c⁻¹ • t)) 0 :=
    (show ContDiffAt ℝ ∞ u (c⁻¹ • (0 : P)) by rw [smul_zero]; exact hu_sm).comp 0 hsc
  have hu'_sm : ContDiffAt ℝ ∞ u' 0 := by
    apply contDiffAt_pi.mpr; rintro ⟨j, m⟩
    have hc_j := (ContinuousLinearMap.proj (j, m) : Six →L[ℝ] ℝ).contDiff.contDiffAt.comp 0 hu_comp
    cases m
    · exact contDiffAt_const.mul hc_j
    · exact hc_j
  have hfree' : ∀ t : P, u' t (0, false) = t 0 ∧ u' t (1, false) = t 1 := by
    intro t
    have h1 := (hfree (c⁻¹ • t)).1; have h2 := (hfree (c⁻¹ • t)).2
    constructor
    · change c * u (c⁻¹ • t) (0, false) = t 0; rw [h1]; simp only [PiLp.smul_apply, smul_eq_mul]; field_simp [hc_ne]
    · change c * u (c⁻¹ • t) (1, false) = t 1; rw [h2]; simp only [PiLp.smul_apply, smul_eq_mul]; field_simp [hc_ne]
  have hstat' : VanishThrough (rows X' b ∘ contact f' (fun i t => u' t i)) 0 4 := by
    let L : Six →L[ℝ] Six := ContinuousLinearMap.pi fun i =>
      (if i.2 then c else 1) • (ContinuousLinearMap.proj i : Six →L[ℝ] ℝ)
    have hsm_orig := rows_contact_contDiffAt (X := X) (b := b) (fun j => (hg j).2.2.1.self_of_nhds) hu0 hu_sm
    have hcomp1 : VanishThrough ((rows X b ∘ contact f (fun i t => u t i)) ∘ fun t : P => c⁻¹ • t) 0 4 :=
      VanishThrough.comp (f := rows X b ∘ contact f (fun i t => u t i)) (τ := fun t : P => c⁻¹ • t)
        (by rw [smul_zero]; exact hsm_orig) hsc (by rw [smul_zero]; exact hstat)
    have hcomp := hcomp1.clm_comp L
      ((show ContDiffAt ℝ ∞ (rows X b ∘ contact f (fun i t => u t i)) (c⁻¹ • (0 : P)) by
        rw [smul_zero]; exact hsm_orig).comp 0 hsc)
    apply hcomp.congr
    have hu_tend (j : Fin 3) : Tendsto (fun t : P => u (c⁻¹ • t) (j, false)) (𝓝 0) (𝓝 0) := by
      have h1 : ContDiffAt ℝ ∞ (fun t : P => u (c⁻¹ • t) (j, false)) 0 :=
        (ContinuousLinearMap.proj (j, false) : Six →L[ℝ] ℝ).contDiff.contDiffAt.comp 0 hu_comp
      simpa [smul_zero, hu0] using h1.continuousAt.tendsto
    have hdiff_ev (j : Fin 3) : ∀ᶠ t in 𝓝 (0 : P), DifferentiableAt ℝ (f (j, false)) (u (c⁻¹ • t) (j, false)) :=
      (hu_tend j).eventually ((hg (j, false)).2.2.1.mono fun _ h =>
        h.differentiableAt (by simp))
    filter_upwards [eventually_all.mpr hdiff_ev] with t ht
    funext ⟨j, m⟩
    have hd_f (r : Fin 3) : deriv (f' (r, false)) (u' t (r, false)) = deriv (f (r, false)) (u (c⁻¹ • t) (r, false)) := by
      have hdiv : u' t (r, false) / c = u (c⁻¹ • t) (r, false) := by
        change (c * u (c⁻¹ • t) (r, false)) / c = _; exact mul_div_cancel_left₀ _ hc_ne
      change deriv (fun s => c * f (r, false) (s / c)) (u' t (r, false)) = _
      rw [deriv_rescale hc_ne (by rw [hdiv]; exact ht r), hdiv]
    have hpt_f (r : Fin 3) : point X' b (contact f' (fun k s => u' s k) t) (r, false) =
        c • (point X b (contact f (fun k s => u s k) (c⁻¹ • t)) (r, false) - X (0, false)) := by
      simp only [point, contact, X', f', u', Matrix.cons_val_zero, Matrix.cons_val_one,
        mul_div_cancel_left₀ _ hc_ne]
      module
    have hpt_t (r : Fin 3) : point X' b (contact f' (fun k s => u' s k) t) (r, true) =
        point X b (contact f (fun k s => u s k) (c⁻¹ • t)) (r, true) := rfl
    cases m with
    | false =>
      simp only [comp_apply, L, ContinuousLinearMap.pi_apply,
        ContinuousLinearMap.proj_apply, Bool.false_eq_true, ↓reduceIte, one_smul,
        rows, forward, back, hpt_t, contact, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, hd_f]
    | true =>
      simp only [comp_apply, L, ContinuousLinearMap.pi_apply, smul_apply,
        ContinuousLinearMap.proj_apply, ↓reduceIte, smul_eq_mul,
        rows, forward, back, hpt_f, contact, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      have hsub : c • (point X b (contact f (fun k s => u s k) (c⁻¹ • t)) (j + 1, false) - X (0, false)) -
          c • (point X b (contact f (fun k s => u s k) (c⁻¹ • t)) (j, false) - X (0, false)) =
          c • (point X b (contact f (fun k s => u s k) (c⁻¹ • t)) (j + 1, false) -
               point X b (contact f (fun k s => u s k) (c⁻¹ • t)) (j, false)) := by module
      rw [hsub, real_inner_smul_right]; ring
  let d' : Jet5 := fun i k => iteratedDeriv (k.val + 1) (f' i) 0
  have hd'_f0 (j : Fin 3) : d' (j, false) 0 = iteratedDeriv 1 (f (j, false)) 0 := by
    simp only [d', Fin.val_zero, zero_add, iteratedDeriv_one]
    have hdiff0 : DifferentiableAt ℝ (f (j, false)) (0 / c) := by
      rw [zero_div]; exact (hg (j, false)).2.2.1.self_of_nhds.differentiableAt (by simp)
    simpa [f', zero_div] using deriv_rescale hc_ne hdiff0
  have hd'_f1 (j : Fin 3) : d' (j, false) 1 = c⁻¹ * iteratedDeriv 2 (f (j, false)) 0 :=
    iteratedDeriv2_rescale hc_ne (hg (j, false)).2.2.1.self_of_nhds
  have hd'_t (j : Fin 3) (k : Fin 5) : d' (j, true) k = iteratedDeriv (k.val + 1) (f (j, true)) 0 := rfl
  have hnc'_f (j : Fin 3) : normalCoeff X' b (j, false) = normalCoeff X b (j, false) := rfl
  have hnc'_t (j : Fin 3) : normalCoeff X' b (j, true) = c * normalCoeff X b (j, true) := by
    unfold normalCoeff forward back X'
    simp only [↓reduceIte]
    have hsub : c • (X (j + 1, false) - X (0, false)) - c • (X (j, false) - X (0, false)) =
        c • (X (j + 1, false) - X (j, false)) := by module
    rw [hsub, real_inner_smul_right]; ring
  have hnc'_ne (i : Idx) : normalCoeff X' b i ≠ 0 := by
    rcases i with ⟨j, m⟩; cases m
    · rw [hnc'_f]; exact hnc_ne _
    · rw [hnc'_t]; exact mul_ne_zero hc_ne (hnc_ne _)
  have hed'_eq (i : Idx) : eEdge b d' i = eEdge b (fun r k => iteratedDeriv (k.val + 1) (f r) 0) i := by
    have hT (r : Idx) : Tvec b d' r = Tvec b (fun s k => iteratedDeriv (k.val + 1) (f s) 0) r := by
      rcases r with ⟨j, m⟩; cases m
      · unfold Tvec; rw [hd'_f0]; rfl
      · rfl
    unfold eEdge; rw [hT i, hT (forward i)]
  have hed'_ne (i : Idx) : eEdge b d' i ≠ 0 := by rw [hed'_eq]; exact hed_ne i
  have hcurv'_t (j : Fin 3) : dDiag X' b d' (j, true) < 0 := by
    unfold dDiag; rw [hnc'_t, hd'_t, mul_assoc]; exact mul_neg_of_pos_of_neg hc_pos (hcurv_t j)
  have hcurv'_f (j : Fin 3) : dDiag X' b d' (j, false) ≤ 0 := by
    unfold dDiag; rw [hnc'_f, hd'_f1, ← mul_assoc, mul_comm (normalCoeff X b (j, false)) c⁻¹, mul_assoc]
    exact mul_nonpos_of_nonneg_of_nonpos (inv_pos.mpr hc_pos).le (hcurv_f j)
  have hrav := ray_action_vanish hf'0 hf'_sm hu'0 hu'_sm hfree' hstat'
    (fun j => (hcurv'_t j).ne) hed'_ne
  obtain ⟨H, hH, hsupF, hbH, hmH⟩ := polar_support hF
  have hΩH := Polar.ball_domain le_rfl hH
  have hpH := Polar.ball_positive hH
  have ho_t (j : Fin 3) : IsOuter (Polar.ball H) (X (j, true)) (sides F Ω s j) := by
    obtain ⟨r, hr, heq⟩ := sides_eq hs j
    have h := hmH _ (cycle_step hs j).1.2.1
    refine ⟨_, Polar.level_defining hH h.1, r, hr, ?_⟩
    rw [show X (j, true) = momVector F (cycle F Ω s j).2 from rfl, heq, map_smul,
      Polar.level_deriv hH (unit_ne_zero h.1), h.2]
  choose σ hσ_dir hσ_sup using fun j => orient_arc hΩH (by rw [← hbH]; exact hg (j, true)) (ho_t j)
  have hsep0 : Separate fun j => normalAngle (b (j, true)) (σ j) (f (j, true)) 0 :=
    (sides_surround hF hs).separate hσ_dir
  have hH_sm : ContDiff ℝ ∞ ((F : P → ℝ) ∘ direction) :=
    contDiff_iff_contDiffAt.mpr fun t =>
      ((norm_variation hF).smooth _ (direction_ne t)).comp t direction_smooth.contDiffAt
  have hjet_eq (j : Fin 3) :
      graphToAngle (b (j, true)) (σ j) (d' (j, true)) = normalAngle (b (j, true)) (σ j) (f (j, true)) 0 ∧
      ∀ m : Fin 6, iteratedDeriv m.val ((F : P → ℝ) ∘ direction)
          (normalAngle (b (j, true)) (σ j) (f (j, true)) 0) =
        graphToSupportJet5 (b (j, true)) (σ j) (X' (j, true)) (d' (j, true)) m := by
    have hsup' : ∀ᶠ t in 𝓝 (0 : ℝ), (F : P → ℝ) (direction (normalAngle (b (j, true)) (σ j) (f (j, true)) t)) =
        inner ℝ (direction (normalAngle (b (j, true)) (σ j) (f (j, true)) t))
          (arc (X' (j, true)) (b (j, true)) (f (j, true)) t) := by
      rw [← hsupF]; exact hσ_sup j
    exact graphToSupportJet5_eq hH_sm (hg (j, true)).2.1 (hg (j, true)).2.2.1.self_of_nhds
      (graph_curved hpH (by rw [← hbH]; exact hg (j, true))) hsup'
  let hC : Order4Config b σ := {
    X := X'
    d := d'
    pos0 := by simp [X']
    pos1 := by
      change ‖c • (X (1, false) - X (0, false))‖ = 1
      rw [norm_smul, Real.norm_of_nonneg hc_pos.le, inv_mul_cancel₀ (norm_ne_zero_iff.mpr h01_ne)]
    side_nondeg := by
      have h1 : X' (1, false) - X' (0, false) = c • sides F Ω s 0 := by
        simp only [X', sides, X, atContact_false_eq, show (0 : Fin 3) + 1 = 1 by decide]; module
      have h2 : X' (2, false) - X' (1, false) = c • sides F Ω s 1 := by
        simp only [X', sides, X, atContact_false_eq, show (1 : Fin 3) + 1 = 2 by decide]; module
      rw [h1, h2, det2_smul_left, det2_smul_right]
      exact mul_ne_zero hc_ne (mul_ne_zero hc_ne (det2_ne_of_surround (sides_surround hF hs)))
    mom_nondeg := by
      have h1 : X' (2, true) - X' (0, true) = jumps F Ω s 0 := by
        simp only [X', jumps, X, atContact_true_eq, show (0 : Fin 3) - 1 = 2 by decide]
      have h2 : X' (0, true) - X' (1, true) = jumps F Ω s 1 := by
        simp only [X', jumps, X, atContact_true_eq, show (1 : Fin 3) - 1 = 0 by decide]
      rw [h1, h2]; exact det2_ne_of_surround (jumps_surround hF hs)
    signs := fun j => by
      have hsj : X' (j + 1, false) - X' (j, false) = c • sides F Ω s j := by
        simp only [X', sides, X, atContact_false_eq]; module
      have hjj : X' (j - 1, true) - X' (j, true) = jumps F Ω s j := by
        simp only [X', jumps, X, atContact_true_eq]
      have hjj1 : X' (j, true) - X' (j + 1, true) = jumps F Ω s (j + 1) := by
        simp only [X', jumps, X, atContact_true_eq, add_sub_cancel_right]
      rw [hsj, hjj, hjj1, real_inner_smul_left, real_inner_smul_left,
        real_inner_comm (jumps F Ω s j) (sides F Ω s j),
        real_inner_comm (jumps F Ω s (j + 1)) (sides F Ω s j)]
      have h1 := (jumps_sign hF hs (j - 1)).2
      rw [sub_add_cancel] at h1
      exact ⟨mul_neg_of_pos_of_neg hc_pos h1, mul_pos hc_pos (jumps_sign hF hs j).1⟩
    normal_ne := hnc'_ne
    edge_ne := hed'_ne
    curv_true := hcurv'_t
    curv_false := hcurv'_f
    row0_eq := hrav.1
    rank1 := hrav.2.1
    vanish := hrav.2.2
    sep := fun j₁ j₂ hne => by
      dsimp only
      rw [(hjet_eq j₁).1, (hjet_eq j₂).1]; exact hsep0 hne
  }
  refine ⟨b, σ, hC, fun j m => ?_⟩
  change iteratedDeriv m.val ((F : P → ℝ) ∘ direction) (graphToAngle (b (j, true)) (σ j) (d' (j, true))) = _
  rw [(hjet_eq j).1]; exact (hjet_eq j).2 m

/-- **Fifth-order finite obstruction for planar norms (allowing flat table contacts)**. -/
theorem finite_obstruction_5 : FiniteObstruction5 := by
  obtain ⟨D, θ, J, hreg, hcov⟩ := order4_countable_cover
  refine ⟨D, θ, J, hreg, ?_⟩
  intro F hF Ω hΩ s hs hn4
  obtain ⟨b, σ, C, hjet⟩ := norm_to_order4Config hF hΩ hs hn4
  obtain ⟨n, x, hx, hθ, hJ⟩ := hcov C
  refine ⟨n, x, hx, fun j m => ?_⟩
  rw [hθ j, hJ j]
  exact hjet j m

/-- **Generic planar norms have uniform order `≤ 4` simultaneously on ALL smooth convex tables**. -/
theorem generic_norms_order_4 : GenericNormsOrder4 :=
  genericNormsOrder4_of_finiteObstruction5 finite_obstruction_5

/-! ### Part 3: Dual swap for positively curved tables → `TableLists5` & `GenericTablesOrder4` -/

private theorem direction_add_pi (t : ℝ) : direction (t + π) = -direction t := by
  ext k; rcases fin2_cases' k with rfl | rfl <;> simp [direction, Real.cos_add_pi, Real.sin_add_pi]

private theorem angle_neg_direction (b neg : Bool) (s : ℝ) :
    direction (angle b (!neg) s) = -direction (angle b neg s) := by
  rw [angle_direction, angle_direction]
  cases neg <;> simp

theorem table_to_order4Config {Ω : Set P} {F : Gauge 2} {s : State 2}
    (hΩ : Domain Ω) (hp : Positive Ω) (hF : SmoothNorm F) (hs : s ∈ triangles F Ω)
    (hn : ¬ OrderLE F Ω s 4) :
    ∃ (b' : Axis) (σ' : Fin 3 → Bool) (C : Order4Config b' σ'),
      ∀ j : Fin 3, ∀ m : Fin 6,
        iteratedDeriv m.val (support Ω ∘ direction)
          (graphToAngle (b' (j, true)) (σ' j) (C.d (j, true)) + π) =
          graphToSupportJet5 (b' (j, true)) (σ' j) (C.X (j, true)) (C.d (j, true)) m := by
  obtain ⟨b, f, hg⟩ := localGraphs_of_triangle hF hΩ hs
  obtain ⟨u, hu0, hu_sm, hfree, hstat⟩ := order4_surface hF hΩ hs hn hg
  obtain ⟨hnc_ne, hed_ne, hcurv_t, hcurv_f⟩ := triangle_curv_signs hF hΩ hs hg
  let X := atContact F Ω s
  let d : Jet5 := fun i k => iteratedDeriv (k.val + 1) (f i) 0
  have hcurv_f_strict (j : Fin 3) : dDiag X b d (j, false) < 0 := by
    have hne : iteratedDeriv 2 (f (j, false)) 0 ≠ 0 := graph_curved hp (hg (j, false))
    exact lt_of_le_of_ne (hcurv_f j) (mul_ne_zero (hnc_ne (j, false)) hne)
  have hp01_ne : X (1, true) - X (0, true) ≠ 0 := by
    have hne := Polar.jump_ne (ContinuousLinearEquiv.refl ℝ _) hF (cycle_step hs 0)
    intro h0
    apply hne
    change momVector F (cycle F Ω s 0).2 - momVector F (cycle F Ω s 1).2 = 0
    have : X (0, true) - X (1, true) = 0 := by rw [← neg_sub, h0, neg_zero]
    exact this
  let c : ℝ := ‖X (1, true) - X (0, true)‖⁻¹
  have hc_pos : 0 < c := inv_pos.mpr (norm_pos_iff.mpr hp01_ne)
  have hc_ne : c ≠ 0 := hc_pos.ne'
  -- Step 1: Invert `(t ↦ (c * u t (0, true), c * u t (1, true)))` at `0` using `Caps.inverse_germ`
  let φ : P → P := fun t => !₂[c * u t (0, true), c * u t (1, true)]
  have hφ0 : φ 0 = 0 := by ext k; rcases fin2_cases' k with rfl | rfl <;> simp [φ, hu0]
  have hφ_sm : ContDiffAt ℝ ∞ φ 0 := by
    apply contDiffAt_euclidean.mpr; intro k; rcases fin2_cases' k with rfl | rfl
    · exact contDiffAt_const.mul ((ContinuousLinearMap.proj (0, true) : Six →L[ℝ] ℝ).contDiff.contDiffAt.comp 0 hu_sm)
    · exact contDiffAt_const.mul ((ContinuousLinearMap.proj (1, true) : Six →L[ℝ] ℝ).contDiff.contDiffAt.comp 0 hu_sm)
  have hrav0 := ray_action_vanish (fun i => (hg i).2.1) (fun i => (hg i).2.2.1.self_of_nhds)
    hu0 hu_sm hfree hstat (fun j => (hcurv_t j).ne) hed_ne
  have hφ_inj : ∀ v : P, fderiv ℝ φ 0 v = 0 → v = 0 := by
    intro v hv
    let q : Idx → ℝ → ℝ := fun i t => u (t • v) i
    have hline : ContDiffAt ℝ ∞ (fun t : ℝ => t • v) 0 :=
      (contDiffAt_id : ContDiffAt ℝ ∞ (fun t : ℝ => t) 0).smul (contDiffAt_const (c := v))
    have hq_sm (i : Idx) : ContDiffAt ℝ ∞ (q i) 0 := by
      have hu_i : ContDiffAt ℝ ∞ (fun t : P => u t i) ((0 : ℝ) • v) := by
        rw [zero_smul]; exact (ContinuousLinearMap.proj i : Six →L[ℝ] ℝ).contDiff.contDiffAt.comp 0 hu_sm
      exact hu_i.comp 0 hline
    have hq0 (i : Idx) : q i 0 = 0 := by simp [q, hu0]
    have hder (i : Idx) : iteratedDeriv 1 (q i) 0 = fderiv ℝ (fun t => u t i) 0 v := by
      rw [iteratedDeriv_one]
      have hd1 := ((ContinuousLinearMap.proj i : Six →L[ℝ] ℝ).contDiff.contDiffAt.comp 0 hu_sm).differentiableAt (by simp)
      have hl : HasDerivAt (fun t : ℝ => t • v) v 0 := by simpa using (hasDerivAt_id' (0 : ℝ)).smul_const v
      exact ((show HasFDerivAt (fun t => u t i) _ ((0 : ℝ) • v) by rw [zero_smul]; exact hd1.hasFDerivAt).comp_hasDerivAt 0 hl).deriv
    have hφ_comp (j : Fin 2) : fderiv ℝ (fun t => φ t j) 0 v = 0 := by
      have hpr := (EuclideanSpace.proj j : P →L[ℝ] ℝ).hasFDerivAt.comp 0 (hφ_sm.differentiableAt (by simp)).hasFDerivAt
      have hfd : fderiv ℝ (fun t => φ t j) 0 = (EuclideanSpace.proj j : P →L[ℝ] ℝ).comp (fderiv ℝ φ 0) := hpr.fderiv
      rw [hfd, ContinuousLinearMap.comp_apply, hv, map_zero]
    have hx_t0 : iteratedDeriv 1 (q (0, true)) 0 = 0 := by
      have h0 := hφ_comp 0
      have heq : (fun t => φ t 0) = fun t => c * u t (0, true) := by funext t; rfl
      rw [heq] at h0
      have hd1 := ((ContinuousLinearMap.proj (0, true) : Six →L[ℝ] ℝ).contDiff.contDiffAt.comp 0 hu_sm).differentiableAt (by simp)
      have hmul : fderiv ℝ (fun t => c * u t (0, true)) 0 = c • fderiv ℝ (fun t => u t (0, true)) 0 :=
        (hd1.hasFDerivAt.const_mul c).fderiv
      rw [hmul, smul_apply, smul_eq_mul] at h0
      rw [hder (0, true)]; exact (mul_eq_zero.mp h0).resolve_left hc_ne
    have hx_t1 : iteratedDeriv 1 (q (1, true)) 0 = 0 := by
      have h1 := hφ_comp 1
      have heq : (fun t => φ t 1) = fun t => c * u t (1, true) := by funext t; rfl
      rw [heq] at h1
      have hd1 := ((ContinuousLinearMap.proj (1, true) : Six →L[ℝ] ℝ).contDiff.contDiffAt.comp 0 hu_sm).differentiableAt (by simp)
      have hmul : fderiv ℝ (fun t => c * u t (1, true)) 0 = c • fderiv ℝ (fun t => u t (1, true)) 0 :=
        (hd1.hasFDerivAt.const_mul c).fderiv
      rw [hmul, smul_apply, smul_eq_mul] at h1
      rw [hder (1, true)]; exact (mul_eq_zero.mp h1).resolve_left hc_ne
    have hrow_van1 (i : Idx) : iteratedDeriv 1 (row1d X b f q i) 0 = 0 := by
      have hsm_c := rows_contact_contDiffAt (X := X) (b := b) (fun j => (hg j).2.2.1.self_of_nhds) hu0 hu_sm
      have hv1_pre : VanishThrough ((rows X b ∘ contact f (fun j t => u t j)) ∘ fun t : ℝ => t • v) 0 4 :=
        VanishThrough.comp (f := rows X b ∘ contact f (fun j t => u t j)) (τ := fun t : ℝ => t • v)
          (by rw [zero_smul]; exact hsm_c) hline (by rw [zero_smul]; exact hstat)
      have hv1 := hv1_pre.clm_comp (ContinuousLinearMap.proj i : Six →L[ℝ] ℝ)
        ((show ContDiffAt ℝ ∞ (rows X b ∘ contact f (fun j t => u t j)) ((0 : ℝ) • v) by
          rw [zero_smul]; exact hsm_c).comp 0 hline)
      have heq : row1d X b f q i = (ContinuousLinearMap.proj i : Six →L[ℝ] ℝ) ∘
          ((rows X b ∘ contact f (fun j t => u t j)) ∘ fun t : ℝ => t • v) := by funext t; rfl
      rw [heq, iteratedDeriv_eq_iteratedFDeriv]
      exact congrArg (fun L => L (fun _ => 1)) (hv1 1 (by decide))
    have h1f := (row1d_derivs (fun i => (hg i).2.1) (fun i => (hg i).2.2.1.self_of_nhds) hq_sm hq0 hrav0.1 (1, false)).1
    rw [hrow_van1 (1, false)] at h1f
    unfold cyclic at h1f; dsimp only at h1f
    rw [show forward (1, false) = (1, true) by decide, show back (1, false) = (0, true) by decide,
      hx_t0, hx_t1] at h1f
    simp only [mul_zero, add_zero] at h1f
    have hx_f1 : iteratedDeriv 1 (q (1, false)) 0 = 0 :=
      (mul_eq_zero.mp h1f.symm).resolve_left (hcurv_f_strict 1).ne
    have h0t := (row1d_derivs (fun i => (hg i).2.1) (fun i => (hg i).2.2.1.self_of_nhds) hq_sm hq0 hrav0.1 (0, true)).1
    rw [hrow_van1 (0, true)] at h0t
    unfold cyclic at h0t; dsimp only at h0t
    rw [show forward (0, true) = (1, false) by decide, show back (0, true) = (0, false) by decide,
      hx_t0, hx_f1] at h0t
    simp only [mul_zero, zero_add, add_zero] at h0t
    have hx_f0 : iteratedDeriv 1 (q (0, false)) 0 = 0 :=
      (mul_eq_zero.mp h0t.symm).resolve_left (hed_ne (0, false))
    have hq_f0 : q (0, false) = fun t => t * v 0 := by funext t; simp [q, (hfree (t • v)).1]
    have hq_f1 : q (1, false) = fun t => t * v 1 := by funext t; simp [q, (hfree (t • v)).2]
    have hd_f0 : deriv (fun t : ℝ => t * v 0) 0 = v 0 := by
      have := ((hasDerivAt_id' (0 : ℝ)).mul_const (v 0)).deriv; simp [this]
    have hd_f1 : deriv (fun t : ℝ => t * v 1) 0 = v 1 := by
      have := ((hasDerivAt_id' (0 : ℝ)).mul_const (v 1)).deriv; simp [this]
    rw [hq_f0, iteratedDeriv_one, hd_f0] at hx_f0
    rw [hq_f1, iteratedDeriv_one, hd_f1] at hx_f1
    ext k; rcases fin2_cases' k with rfl | rfl <;> assumption
  obtain ⟨eφ, heφ⟩ := Caps.invertible (fderiv ℝ φ 0) rfl hφ_inj
  have hφ_strict : HasStrictFDerivAt φ (eφ : P →L[ℝ] P) 0 := by
    rw [heφ]; exact hφ_sm.hasStrictFDerivAt (by simp)
  let ψ : P → P := hφ_sm.localInverse hφ_strict.hasFDerivAt (by simp)
  have hψ0 : ψ 0 = 0 := by simpa [hφ0, ψ, ContDiffAt.localInverse] using hφ_strict.localInverse_apply_image
  have hψ_sm : ContDiffAt ℝ ∞ ψ 0 := by
    simpa [hφ0, ψ] using hφ_sm.to_localInverse (f' := eφ) hφ_strict.hasFDerivAt
  have hψ_near : ∀ᶠ w in 𝓝 (0 : P), φ (ψ w) = w := by
    simpa [hφ0, ψ, ContDiffAt.localInverse] using hφ_strict.eventually_right_inverse
  -- Step 2: Dualized config `(X', b', f', u')`
  let X' : Idx → P := fun i => match i with
    | (j, false) => c • (X (j, true) - X (0, true))
    | (j, true) => -X (j + 1, false)
  let b' : Axis := fun i => match i with
    | (j, false) => b (j, true)
    | (j, true) => b (j + 1, false)
  let f' : Arcs := fun i t => match i with
    | (j, false) => c * f (j, true) (t / c)
    | (j, true) => -f (j + 1, false) (-t)
  let u' : P → Six := fun w i => match i with
    | (j, false) => if j = 0 then w 0 else if j = 1 then w 1 else c * u (ψ w) (j, true)
    | (j, true) => -u (ψ w) (j + 1, false)
  have h10 : ((1 : Fin 3) = 0) = False := by decide
  have h20 : ((2 : Fin 3) = 0) = False := by decide
  have h21 : ((2 : Fin 3) = 1) = False := by decide
  have hu'_near_f (j : Fin 3) : (fun w => u' w (j, false)) =ᶠ[𝓝 0] fun w => c * u (ψ w) (j, true) := by
    rcases fin3_cases' j with rfl | rfl | rfl
    · filter_upwards [hψ_near] with w hw
      have := congrArg (fun p : P => p 0) hw
      simpa [u', φ] using this.symm
    · filter_upwards [hψ_near] with w hw
      have := congrArg (fun p : P => p 1) hw
      simpa [u', φ, h10] using this.symm
    · exact Eventually.of_forall fun w => by simp [u', h20, h21]
  have hf'0 (i : Idx) : f' i 0 = 0 := by
    rcases i with ⟨j, m⟩; cases m <;> simp [f', (hg _).2.1]
  have hf'_sm (i : Idx) : ContDiffAt ℝ ∞ (f' i) 0 := by
    rcases i with ⟨j, m⟩; cases m with
    | false =>
      exact contDiffAt_const.mul ((show ContDiffAt ℝ ∞ (f (j, true)) (0 / c) by
        rw [zero_div]; exact (hg (j, true)).2.2.1.self_of_nhds).comp 0 (contDiffAt_id.div_const c))
    | true =>
      exact ((show ContDiffAt ℝ ∞ (f (j + 1, false)) (-0) by
        rw [neg_zero]; exact (hg (j + 1, false)).2.2.1.self_of_nhds).comp 0 contDiffAt_id.neg).neg
  have hu'0 : u' 0 = 0 := by
    funext ⟨j, m⟩; cases m with
    | false =>
      rcases fin3_cases' j with rfl | rfl | rfl <;> simp [u', hψ0, hu0, h10, h20, h21]
    | true => simp [u', hψ0, hu0]
  have hu_comp : ContDiffAt ℝ ∞ (fun w : P => u (ψ w)) 0 :=
    (show ContDiffAt ℝ ∞ u (ψ 0) by rw [hψ0]; exact hu_sm).comp 0 hψ_sm
  have hu'_sm : ContDiffAt ℝ ∞ u' 0 := by
    apply contDiffAt_pi.mpr; rintro ⟨j, m⟩
    cases m with
    | false =>
      have hc_j : ContDiffAt ℝ ∞ (fun w : P => c * u (ψ w) (j, true)) 0 :=
        (contDiffAt_const (c := c)).mul
          ((ContinuousLinearMap.proj (j, true) : Six →L[ℝ] ℝ).contDiff.contDiffAt.comp 0 hu_comp)
      exact hc_j.congr_of_eventuallyEq (hu'_near_f j)
    | true =>
      exact ((ContinuousLinearMap.proj (j + 1, false) : Six →L[ℝ] ℝ).contDiff.contDiffAt.comp 0 hu_comp).neg
  have hfree' : ∀ w : P, u' w (0, false) = w 0 ∧ u' w (1, false) = w 1 := fun w => by simp [u', h10]
  have hstat' : VanishThrough (rows X' b' ∘ contact f' (fun i w => u' w i)) 0 4 := by
    let L : Six →L[ℝ] Six := ContinuousLinearMap.pi fun i => match i with
      | (j, false) => (ContinuousLinearMap.proj (j, true) : Six →L[ℝ] ℝ)
      | (j, true) => (-c) • (ContinuousLinearMap.proj (j + 1, false) : Six →L[ℝ] ℝ)
    have hsm_orig := rows_contact_contDiffAt (X := X) (b := b) (fun j => (hg j).2.2.1.self_of_nhds) hu0 hu_sm
    have hcomp1 : VanishThrough ((rows X b ∘ contact f (fun i t => u t i)) ∘ ψ) 0 4 :=
      VanishThrough.comp (f := rows X b ∘ contact f (fun i t => u t i)) (τ := ψ)
        (by rw [hψ0]; exact hsm_orig) hψ_sm (by rw [hψ0]; exact hstat)
    have hcomp := hcomp1.clm_comp L
      ((show ContDiffAt ℝ ∞ (rows X b ∘ contact f (fun i t => u t i)) (ψ 0) by
        rw [hψ0]; exact hsm_orig).comp 0 hψ_sm)
    apply hcomp.congr
    have hu_tend (i : Idx) : Tendsto (fun w : P => u (ψ w) i) (𝓝 0) (𝓝 0) := by
      have h1 : ContDiffAt ℝ ∞ (fun w : P => u (ψ w) i) 0 :=
        (ContinuousLinearMap.proj i : Six →L[ℝ] ℝ).contDiff.contDiffAt.comp 0 hu_comp
      simpa [hψ0, hu0] using h1.continuousAt.tendsto
    have hdiff_ev (i : Idx) : ∀ᶠ w in 𝓝 (0 : P), DifferentiableAt ℝ (f i) (u (ψ w) i) :=
      (hu_tend i).eventually ((hg i).2.2.1.mono fun _ h =>
        h.differentiableAt (by simp))
    filter_upwards [eventually_all.mpr hu'_near_f, eventually_all.mpr hdiff_ev] with w huf hdiff
    funext ⟨j, m⟩
    have hd_f (r : Fin 3) : deriv (f' (r, false)) (u' w (r, false)) = deriv (f (r, true)) (u (ψ w) (r, true)) := by
      rw [huf r]
      have hdiv : (c * u (ψ w) (r, true)) / c = u (ψ w) (r, true) := mul_div_cancel_left₀ _ hc_ne
      change deriv (fun s => c * f (r, true) (s / c)) (c * u (ψ w) (r, true)) = _
      rw [deriv_rescale hc_ne (by rw [hdiv]; exact hdiff (r, true)), hdiv]
    have hd_t (r : Fin 3) : deriv (f' (r, true)) (u' w (r, true)) = deriv (f (r + 1, false)) (u (ψ w) (r + 1, false)) := by
      change deriv (fun s => -f (r + 1, false) (-s)) (-u (ψ w) (r + 1, false)) = _
      rw [deriv_neg_mirror (by rw [neg_neg]; exact hdiff (r + 1, false)), neg_neg]
    have hpt_f (r : Fin 3) : point X' b' (contact f' (fun k s => u' s k) w) (r, false) =
        c • (point X b (contact f (fun k s => u s k) (ψ w)) (r, true) - X (0, true)) := by
      simp only [point, contact, X', b', f', huf r, Matrix.cons_val_zero, Matrix.cons_val_one,
        mul_div_cancel_left₀ _ hc_ne]
      module
    have hpt_t (r : Fin 3) : point X' b' (contact f' (fun k s => u' s k) w) (r, true) =
        -point X b (contact f (fun k s => u s k) (ψ w)) (r + 1, false) := by
      simp only [point, contact, X', b', f', u', Matrix.cons_val_zero, Matrix.cons_val_one, neg_neg]
      module
    cases m with
    | false =>
      simp only [comp_apply, L, ContinuousLinearMap.pi_apply, ContinuousLinearMap.proj_apply,
        rows, sign, forward, back, Bool.false_eq_true, ↓reduceIte, b', hpt_t, contact,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, hd_f, sub_add_cancel]
      have hsub : -point X b (contact f (fun k s => u s k) (ψ w)) (j + 1, false) -
          -point X b (contact f (fun k s => u s k) (ψ w)) (j, false) =
          -(point X b (contact f (fun k s => u s k) (ψ w)) (j + 1, false) -
            point X b (contact f (fun k s => u s k) (ψ w)) (j, false)) := by abel
      rw [hsub, inner_neg_right]; ring
    | true =>
      simp only [comp_apply, L, ContinuousLinearMap.pi_apply, smul_apply,
        ContinuousLinearMap.proj_apply, smul_eq_mul,
        rows, sign, forward, back, Bool.false_eq_true, ↓reduceIte, b', hpt_f, contact,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, hd_t, add_sub_cancel_right]
      have hsub : c • (point X b (contact f (fun k s => u s k) (ψ w)) (j + 1, true) - X (0, true)) -
          c • (point X b (contact f (fun k s => u s k) (ψ w)) (j, true) - X (0, true)) =
          c • (point X b (contact f (fun k s => u s k) (ψ w)) (j + 1, true) -
               point X b (contact f (fun k s => u s k) (ψ w)) (j, true)) := by module
      rw [hsub, real_inner_smul_right]; ring
  let d' : Jet5 := fun i k => iteratedDeriv (k.val + 1) (f' i) 0
  have hd'_f0 (j : Fin 3) : d' (j, false) 0 = d (j, true) 0 := by
    simp only [d', d, Fin.val_zero, zero_add, iteratedDeriv_one]
    have hdiff0 : DifferentiableAt ℝ (f (j, true)) (0 / c) := by
      rw [zero_div]; exact (hg (j, true)).2.2.1.self_of_nhds.differentiableAt (by simp)
    simpa [f', zero_div] using deriv_rescale hc_ne hdiff0
  have hd'_t0 (j : Fin 3) : d' (j, true) 0 = d (j + 1, false) 0 := by
    simp only [d', d, Fin.val_zero, zero_add, iteratedDeriv_one]
    have := deriv_neg_mirror (t := 0) (by rw [neg_zero]; exact (hg (j + 1, false)).2.2.1.self_of_nhds.differentiableAt (by simp))
    simpa [f', neg_zero] using this
  have hd'_f1 (j : Fin 3) : d' (j, false) 1 = c⁻¹ * d (j, true) 1 :=
    iteratedDeriv2_rescale hc_ne (hg (j, true)).2.2.1.self_of_nhds
  have hd'_t1 (j : Fin 3) : d' (j, true) 1 = -d (j + 1, false) 1 :=
    iteratedDeriv2_neg_mirror (hg (j + 1, false)).2.2.1.self_of_nhds
  have hnc'_f (j : Fin 3) : normalCoeff X' b' (j, false) = normalCoeff X b (j, true) := by
    unfold normalCoeff sign forward back X' b'
    simp only [Bool.false_eq_true, ↓reduceIte, sub_add_cancel]
    rw [show -X (j + 1, false) - -X (j, false) = -(X (j + 1, false) - X (j, false)) by abel,
      inner_neg_right]; ring
  have hnc'_t (j : Fin 3) : normalCoeff X' b' (j, true) = -c * normalCoeff X b (j + 1, false) := by
    unfold normalCoeff sign forward back X' b'
    simp only [Bool.false_eq_true, ↓reduceIte, add_sub_cancel_right]
    have hsub : c • (X (j + 1, true) - X (0, true)) - c • (X (j, true) - X (0, true)) =
        c • (X (j + 1, true) - X (j, true)) := by module
    rw [hsub, real_inner_smul_right]; ring
  have hnc'_ne (i : Idx) : normalCoeff X' b' i ≠ 0 := by
    rcases i with ⟨j, m⟩; cases m
    · rw [hnc'_f]; exact hnc_ne _
    · rw [hnc'_t]; exact mul_ne_zero (neg_ne_zero.mpr hc_ne) (hnc_ne _)
  have hed'_f (j : Fin 3) : eEdge b' d' (j, false) = -eEdge b d (j, true) := by
    unfold eEdge sign forward Tvec b'
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [hd'_f0, hd'_t0]; ring
  have hed'_t (j : Fin 3) : eEdge b' d' (j, true) = -eEdge b d (j + 1, false) := by
    unfold eEdge sign forward Tvec b'
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [hd'_t0, hd'_f0]; ring
  have hed'_ne (i : Idx) : eEdge b' d' i ≠ 0 := by
    rcases i with ⟨j, m⟩; cases m
    · rw [hed'_f]; exact neg_ne_zero.mpr (hed_ne _)
    · rw [hed'_t]; exact neg_ne_zero.mpr (hed_ne _)
  have hcurv'_t (j : Fin 3) : dDiag X' b' d' (j, true) < 0 := by
    unfold dDiag; rw [hnc'_t, hd'_t1]
    have heq : -c * normalCoeff X b (j + 1, false) * -d (j + 1, false) 1 = c * dDiag X b d (j + 1, false) := by
      unfold dDiag; ring
    rw [heq]; exact mul_neg_of_pos_of_neg hc_pos (hcurv_f_strict (j + 1))
  have hcurv'_f (j : Fin 3) : dDiag X' b' d' (j, false) ≤ 0 := by
    unfold dDiag; rw [hnc'_f, hd'_f1]
    have heq : normalCoeff X b (j, true) * (c⁻¹ * d (j, true) 1) = c⁻¹ * dDiag X b d (j, true) := by
      unfold dDiag; ring
    rw [heq]; exact (mul_neg_of_pos_of_neg (inv_pos.mpr hc_pos) (hcurv_t j)).le
  have hrav := ray_action_vanish hf'0 hf'_sm hu'0 hu'_sm hfree' hstat'
    (fun j => (hcurv'_t j).ne) hed'_ne
  -- Step 3: Orient table graphs and connect to `support Ω ∘ direction` shifted by `+ π`
  have ho_f (j : Fin 3) : IsOuter Ω (X (j, false)) (jumps F Ω s j) := by
    have hh := cycle_step hs (j - 1)
    rw [sub_add_cancel] at hh
    exact Polar.jump_normal (ContinuousLinearEquiv.refl ℝ _) hF hh
  choose σ₀ hσ₀_dir hσ₀_sup using fun j => orient_arc hΩ (hg (j, false)) (ho_f j)
  let σ' : Fin 3 → Bool := fun j => !(σ₀ (j + 1))
  have hsep0 : Separate fun j => normalAngle (b (j, false)) (σ₀ j) (f (j, false)) 0 :=
    (jumps_surround hF hs).separate hσ₀_dir
  let Hneg : P → ℝ := fun v => support Ω (-v)
  have hHneg_eq : Hneg ∘ direction = fun t => (support Ω ∘ direction) (t + π) := by
    funext t; simp [Hneg, direction_add_pi]
  have hΩ_sm : ContDiff ℝ ∞ (support Ω ∘ direction) :=
    contDiff_iff_contDiffAt.mpr fun t =>
      ((stable_tables Ω ⟨hΩ, hp⟩).1 _ (direction_ne t)).comp t direction_smooth.contDiffAt
  have hHneg_sm : ContDiff ℝ ∞ (Hneg ∘ direction) := by
    rw [hHneg_eq]; exact hΩ_sm.comp (contDiff_id.add contDiff_const)
  have hjet_eq (j : Fin 3) :
      graphToAngle (b' (j, true)) (σ' j) (d' (j, true)) = normalAngle (b' (j, true)) (σ' j) (f' (j, true)) 0 ∧
      ∀ m : Fin 6, iteratedDeriv m.val (Hneg ∘ direction)
          (normalAngle (b' (j, true)) (σ' j) (f' (j, true)) 0) =
        graphToSupportJet5 (b' (j, true)) (σ' j) (X' (j, true)) (d' (j, true)) m := by
    have hsup' : ∀ᶠ t in 𝓝 (0 : ℝ), Hneg (direction (normalAngle (b' (j, true)) (σ' j) (f' (j, true)) t)) =
        inner ℝ (direction (normalAngle (b' (j, true)) (σ' j) (f' (j, true)) t))
          (arc (X' (j, true)) (b' (j, true)) (f' (j, true)) t) := by
      have ht : Tendsto (fun t : ℝ => -t) (𝓝 (0 : ℝ)) (𝓝 0) := by
        have h := (continuous_neg.continuousAt (x := (0 : ℝ))).tendsto
        simpa [neg_zero] using h
      have hdiff_ev : ∀ᶠ t in 𝓝 (0 : ℝ), DifferentiableAt ℝ (f (j + 1, false)) (-t) :=
        ht.eventually ((hg (j + 1, false)).2.2.1.mono fun _ h =>
          h.differentiableAt (by simp))
      filter_upwards [ht.eventually (hσ₀_sup (j + 1)), hdiff_ev] with t hst hd
      have hder : deriv (f' (j, true)) t = deriv (f (j + 1, false)) (-t) := deriv_neg_mirror hd
      have hdir : direction (normalAngle (b' (j, true)) (σ' j) (f' (j, true)) t) =
          -direction (normalAngle (b (j + 1, false)) (σ₀ (j + 1)) (f (j + 1, false)) (-t)) := by
        simp only [normalAngle, comp_apply, hder, b', σ']
        exact angle_neg_direction _ _ _
      have harc : arc (X' (j, true)) (b' (j, true)) (f' (j, true)) t =
          -arc (X (j + 1, false)) (b (j + 1, false)) (f (j + 1, false)) (-t) := by
        simp only [arc, X', b', f']; module
      rw [hdir, harc, inner_neg_left, inner_neg_right, neg_neg]
      simpa [Hneg] using hst
    have hf'2_ne : iteratedDeriv 2 (f' (j, true)) 0 ≠ 0 := by
      change d' (j, true) 1 ≠ 0; rw [hd'_t1]
      exact neg_ne_zero.mpr (graph_curved hp (hg (j + 1, false)))
    exact graphToSupportJet5_eq hHneg_sm (hf'0 (j, true)) (hf'_sm (j, true)) hf'2_ne hsup'
  let hC : Order4Config b' σ' := {
    X := X'
    d := d'
    pos0 := by simp [X']
    pos1 := by
      change ‖c • (X (1, true) - X (0, true))‖ = 1
      rw [norm_smul, Real.norm_of_nonneg hc_pos.le, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hp01_ne)]
    side_nondeg := by
      have h1 : X' (1, false) - X' (0, false) = (-c) • jumps F Ω s 1 := by
        simp only [X', jumps, X, atContact_true_eq, show (1 : Fin 3) - 1 = 0 by decide]; module
      have h2 : X' (2, false) - X' (1, false) = (-c) • jumps F Ω s 2 := by
        simp only [X', jumps, X, atContact_true_eq, show (2 : Fin 3) - 1 = 1 by decide]; module
      rw [h1, h2, det2_smul_left, det2_smul_right]
      have hdet12 : det2 (jumps F Ω s 1) (jumps F Ω s 2) ≠ 0 := by
        have hsum := (jumps_surround hF hs).1 0
        simp only [show (0 : Fin 3) + 1 = 1 by decide, show (0 : Fin 3) + 2 = 2 by decide] at hsum
        have hj2 : jumps F Ω s 2 = -(jumps F Ω s 0 + jumps F Ω s 1) :=
          eq_neg_of_add_eq_zero_left (by rw [add_comm]; exact hsum)
        rw [hj2, ← neg_one_smul ℝ (jumps F Ω s 0 + jumps F Ω s 1), det2_smul_right,
          det2_add_right, det2_self, add_zero]
        have h01 := det2_ne_of_surround (jumps_surround hF hs)
        have hswap : det2 (jumps F Ω s 1) (jumps F Ω s 0) = -det2 (jumps F Ω s 0) (jumps F Ω s 1) := by
          unfold det2; ring
        rw [hswap]; intro h0; apply h01; linarith
      exact mul_ne_zero (neg_ne_zero.mpr hc_ne) (mul_ne_zero (neg_ne_zero.mpr hc_ne) hdet12)
    mom_nondeg := by
      have h1 : X' (2, true) - X' (0, true) = sides F Ω s 0 := by
        simp only [X', sides, X, atContact_false_eq, show (2 : Fin 3) + 1 = 0 by decide,
          show (0 : Fin 3) + 1 = 1 by decide]; abel
      have h2 : X' (0, true) - X' (1, true) = sides F Ω s 1 := by
        simp only [X', sides, X, atContact_false_eq, show (0 : Fin 3) + 1 = 1 by decide,
          show (1 : Fin 3) + 1 = 2 by decide]; abel
      rw [h1, h2]; exact det2_ne_of_surround (sides_surround hF hs)
    signs := fun j => by
      have hxj : X' (j + 1, false) - X' (j, false) = (-c) • jumps F Ω s (j + 1) := by
        simp only [X', jumps, X, atContact_true_eq, add_sub_cancel_right]; module
      have htj : X' (j - 1, true) - X' (j, true) = sides F Ω s j := by
        simp only [X', sides, X, atContact_false_eq, sub_add_cancel]; abel
      have htj1 : X' (j, true) - X' (j + 1, true) = sides F Ω s (j + 1) := by
        simp only [X', sides, X, atContact_false_eq]; abel
      rw [hxj, htj, htj1, real_inner_smul_left, real_inner_smul_left]
      exact ⟨mul_neg_of_neg_of_pos (neg_lt_zero.mpr hc_pos) (jumps_sign hF hs j).1,
        mul_pos_of_neg_of_neg (neg_lt_zero.mpr hc_pos) (jumps_sign hF hs j).2⟩
    normal_ne := hnc'_ne
    edge_ne := hed'_ne
    curv_true := hcurv'_t
    curv_false := hcurv'_f
    row0_eq := hrav.1
    rank1 := hrav.2.1
    vanish := hrav.2.2
    sep := fun j₁ j₂ hne => by
      dsimp only
      rw [(hjet_eq j₁).1, (hjet_eq j₂).1]
      have hder (j : Fin 3) : deriv (f' (j, true)) 0 = deriv (f (j + 1, false)) 0 := by
        have := deriv_neg_mirror (t := 0) (by rw [neg_zero]; exact (hg (j + 1, false)).2.2.1.self_of_nhds.differentiableAt (by simp))
        simpa [f', neg_zero] using this
      have hdir (j : Fin 3) : direction (normalAngle (b' (j, true)) (σ' j) (f' (j, true)) 0) =
          -direction (normalAngle (b (j + 1, false)) (σ₀ (j + 1)) (f (j + 1, false)) 0) := by
        simp only [normalAngle, comp_apply, hder, b', σ']
        exact angle_neg_direction _ _ _
      rw [hdir j₁, hdir j₂]
      have hsp := hsep0 (show j₁ + 1 ≠ j₂ + 1 from fun h => hne (add_right_cancel h))
      exact ⟨fun h => hsp.1 (neg_injective h), fun h => hsp.2 (by rw [neg_neg] at h; exact neg_eq_iff_eq_neg.mp h)⟩
  }
  refine ⟨b', σ', hC, fun j m => ?_⟩
  change iteratedDeriv m.val (support Ω ∘ direction) (graphToAngle (b' (j, true)) (σ' j) (d' (j, true)) + π) = _
  have hshift : iteratedDeriv m.val (Hneg ∘ direction) (graphToAngle (b' (j, true)) (σ' j) (d' (j, true))) =
      iteratedDeriv m.val (support Ω ∘ direction) (graphToAngle (b' (j, true)) (σ' j) (d' (j, true)) + π) := by
    rw [hHneg_eq]
    exact congrFun (iteratedDeriv_comp_add_const m.val (support Ω ∘ direction) π) _
  rw [← hshift, (hjet_eq j).1]
  exact (hjet_eq j).2 m

/-- **Generic positively curved planar tables have uniform order `≤ 4` simultaneously for ALL
smooth reversible strongly convex norms**. -/
theorem generic_tables_order_4 : GenericTablesOrder4 := by
  apply genericTablesOrder4_of_lists5
  obtain ⟨D, θ, J, hreg, hcov⟩ := order4_countable_cover
  refine ⟨D, fun n x j => θ n x j + π, J, fun n => ?_, ?_⟩
  · refine ⟨(hreg n).1, ?_, (hreg n).2.2.1, fun x hx j₁ j₂ hne => ?_⟩
    · exact contDiffOn_pi.mpr fun j =>
        ((contDiffOn_pi.mp (hreg n).2.1) j).add contDiffOn_const
    · simp only [direction_add_pi]
      have hsp := (hreg n).2.2.2 x hx hne
      exact ⟨fun h => hsp.1 (neg_injective h), fun h => hsp.2 (by rw [neg_neg] at h; exact neg_eq_iff_eq_neg.mp h)⟩
  · intro Ω ⟨hΩ, hp⟩ hn
    push Not at hn
    obtain ⟨F, hF, hno⟩ := hn
    have hnot_ord : ¬ (∀ s ∈ triangles F Ω, OrderLE F Ω s 4) := fun hord =>
      hno (obstruction_of_orderLE le_rfl hF hΩ hord)
    push Not at hnot_ord
    obtain ⟨s, hs, hn4⟩ := hnot_ord
    obtain ⟨b', σ', C, hjet⟩ := table_to_order4Config hΩ hp hF hs hn4
    obtain ⟨n, x, hx, hθ, hJ⟩ := hcov C
    refine ⟨n, x, hx, funext fun j => funext fun m => ?_⟩
    change iteratedDeriv m.val (support Ω ∘ direction) (θ n x j + π) = J n x j m
    rw [hθ j, hJ j]
    exact hjet j m

end MinkowskiBilliard.V4
