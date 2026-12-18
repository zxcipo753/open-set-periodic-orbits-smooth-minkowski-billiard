module

public import MinkowskiBilliardLean.V4.FractionalFlow
public import MinkowskiBilliardLean.V4.HolomorphicCapRate
public import MinkowskiBilliardLean.V4.Theorem1Rate
public import MinkowskiBilliardLean.V4.Theorem1Subdiv
public import MinkowskiBilliardLean.V3.ConvexPatch

/-! Shared helpers for `V4.Theorem1` (Copy 0 & Copy 1):
    1. Uniform flow ball via compactness of `[-1, 1]`.
    2. Uniformly bounded holomorphic extensions for `radial ∘ flow` and `inner w (sphModFwd ...)`.
    3. Dimension-sum extraction `B v = ker (innerSL ℝ (n v))` for non-switch walls.
    4. Tilted tangent-to-chord support lemma for cleared gap subdivision.
    5. Idle round-cap helpers (`bowl 1`, `singleCap`, `Realized`). -/

@[expose] public section
noncomputable section
open Set Filter Topology Function Metric
open scoped ContDiff
namespace MinkowskiBilliard.V4

open Real Circular Caps Assembly Shear

section FlowHolomorphic

variable {m : ℕ} [NeZero m]

omit [NeZero m] in
theorem ofRealCLM_norm_eq (u : U m) : ‖ofRealCLM m u‖ = ‖u‖ := by
  simp [ofRealCLM, Pi.norm_def]

omit [NeZero m] in
/-- Compactness of `[-1, 1]` gives fixed balls `ball 0 δ₀ ⊆ ball 0 δ₁ ⊆ ball 0 fl.δ`
    such that `fl.flow (-1)` maps `ball 0 δ₀` into `ball 0 δ₁` and every `fl.flow s`
    (`s ∈ [-1, 1]`) maps `ball 0 δ₁` into `ball 0 fl.δ`. -/
theorem ScaleFlowData.exists_uniform_ball {i : Fin m} {scR : U m → ℝ} {r_tgt : ℝ}
    (fl : ScaleFlowData (m := m) i scR r_tgt) :
    ∃ (δ₀ δ₁ : ℝ), 0 < δ₀ ∧ δ₀ ≤ δ₁ ∧ δ₁ ≤ fl.δ ∧
      (∀ u ∈ ball (0 : U m) δ₀, fl.flow (-1) u ∈ ball (0 : U m) δ₁) ∧
      (∀ s ∈ Icc (-1 : ℝ) 1, ∀ u ∈ ball (0 : U m) δ₁, fl.flow s u ∈ ball (0 : U m) fl.δ) := by
  have hcov : ∀ s ∈ Icc (-1 : ℝ) 1, ∃ ρ > 0,
      ∀ s' : ℝ, ∀ u : U m, |s' - s| < ρ → ‖u‖ < ρ → fl.flow s' u ∈ ball (0 : U m) fl.δ := by
    intro s hs
    have hcont : ContinuousAt (fun p : ℝ × U m => fl.flow p.1 p.2) (s, 0) :=
      (fl.hflow_cd s hs 0 (mem_ball_self fl.hδ_pos)).continuousAt
    rw [Metric.continuousAt_iff] at hcont
    obtain ⟨ρ, hρ, hball⟩ := hcont fl.δ fl.hδ_pos
    refine ⟨ρ, hρ, fun s' u hs' hu => ?_⟩
    have hdist : dist (s', u) (s, (0 : U m)) < ρ := by
      rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, dist_zero_right]
      exact ⟨hs', hu⟩
    have hfl := hball hdist
    dsimp only at hfl
    rw [fl.hflow_zero_pt s hs] at hfl
    exact mem_ball.mpr hfl
  choose ρ hρ_pos hρ_map using fun s : Icc (-1 : ℝ) 1 => hcov s.1 s.2
  have hopen : ∀ s : Icc (-1 : ℝ) 1, IsOpen (Metric.ball s.1 (ρ s)) := fun _ => isOpen_ball
  have hsub : Icc (-1 : ℝ) 1 ⊆ ⋃ s : Icc (-1 : ℝ) 1, Metric.ball s.1 (ρ s) :=
    fun s hs => mem_iUnion.mpr ⟨⟨s, hs⟩, mem_ball_self (hρ_pos ⟨s, hs⟩)⟩
  obtain ⟨t, ht⟩ := isCompact_Icc.elim_finite_subcover (fun s : Icc (-1 : ℝ) 1 => Metric.ball s.1 (ρ s)) hopen hsub
  have hρ_inf : ∀ S : Finset (Icc (-1 : ℝ) 1), ∃ δ₁ > 0, δ₁ ≤ fl.δ ∧ ∀ s ∈ S, δ₁ ≤ ρ s := by
    intro S
    induction S using Finset.induction_on with
    | empty => exact ⟨fl.δ, fl.hδ_pos, le_rfl, fun _ h => (Finset.notMem_empty _ h).elim⟩
    | insert a s _ ih =>
      obtain ⟨δ', hδ', hδ'le, hs'⟩ := ih
      refine ⟨min δ' (ρ a), lt_min hδ' (hρ_pos a), (min_le_left _ _).trans hδ'le, fun x hx => ?_⟩
      rcases Finset.mem_insert.mp hx with rfl | hxs
      · exact min_le_right _ _
      · exact (min_le_left _ _).trans (hs' x hxs)
  obtain ⟨δ₁, hδ₁_pos, hδ₁_le, hδ₁_ρ⟩ := hρ_inf t
  have hmap1 : ∀ s ∈ Icc (-1 : ℝ) 1, ∀ u ∈ ball (0 : U m) δ₁, fl.flow s u ∈ ball (0 : U m) fl.δ := by
    intro s hs u hu
    have hmem := ht hs
    simp only [mem_iUnion, exists_prop] at hmem
    obtain ⟨a, ha, hsa⟩ := hmem
    rw [mem_ball, Real.dist_eq] at hsa
    rw [mem_ball, dist_zero_right] at hu
    exact hρ_map a s u hsa (hu.trans_le (hδ₁_ρ a ha))
  have hcont_m1 : ContinuousAt (fl.flow (-1)) 0 := by
    have hc := (fl.hflow_cd (-1) ⟨le_rfl, by norm_num⟩ 0 (mem_ball_self fl.hδ_pos)).continuousAt
    exact hc.comp (continuousAt_const.prodMk continuousAt_id)
  rw [Metric.continuousAt_iff] at hcont_m1
  obtain ⟨δ', hδ'_pos, hδ'_map⟩ := hcont_m1 δ₁ hδ₁_pos
  let δ₀ : ℝ := min δ' δ₁
  refine ⟨δ₀, δ₁, lt_min hδ'_pos hδ₁_pos, min_le_right _ _, hδ₁_le, ?_, hmap1⟩
  intro u hu
  rw [mem_ball, dist_zero_right] at hu
  have h1 := hδ'_map (show dist u 0 < δ' by rw [dist_zero_right]; exact hu.trans_le (min_le_left _ _))
  rw [fl.hflow_zero_pt (-1) ⟨le_rfl, by norm_num⟩] at h1
  exact mem_ball.mpr h1

omit [NeZero m] in
/-- Holomorphic extension of `u ↦ radial (fl.flow t (fl.flow (-1) u)) - 1` on `ball 0 δ₀`,
    with universal complex sup bound `≤ 3` independent of `t ∈ [0, 1]`. -/
theorem radial_flow_holo {i : Fin m} {scR : U m → ℝ} {r_tgt : ℝ}
    (fl : ScaleFlowData (m := m) i scR r_tgt)
    (hr_tgt : r_tgt ≤ 1 / (2 * ((m : ℝ) + 1)))
    {δ₀ δ₁ : ℝ} (hδ₀_le : δ₀ ≤ δ₁) (hδ₁_le : δ₁ ≤ fl.δ)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    let fC : UC m → ℂ := fun z => radialC (fl.flowC (t - 1) z) - 1
    ContDiffOn ℂ ∞ fC (ball 0 δ₀) ∧
    (∀ u ∈ ball (0 : U m) δ₀, fC (ofRealCLM m u) = ((radial (fl.flow t (fl.flow (-1) u)) - 1 : ℝ) : ℂ)) ∧
    (∀ z ∈ ball (0 : UC m) δ₀, ‖fC z‖ ≤ 3) := by
  intro fC
  have htm1 : t - 1 ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hrad := radialC_contDiffOn (m := m) hr_tgt
  have hsub : ball (0 : UC m) δ₀ ⊆ ball (0 : UC m) fl.δ :=
    ball_subset_ball (hδ₀_le.trans hδ₁_le)
  have hmaps : MapsTo (fl.flowC (t - 1)) (ball (0 : UC m) δ₀) (ball (0 : UC m) r_tgt) := by
    intro z hz
    rw [mem_ball, dist_zero_right]
    exact fl.hflowC_bd (t - 1) htm1 z (hsub hz)
  refine ⟨?_, ?_, ?_⟩
  · exact (hrad.1.comp ((fl.hflowC_cd (t - 1) htm1).mono hsub) hmaps).sub contDiffOn_const
  · intro u hu
    have hu_fl : u ∈ ball (0 : U m) fl.δ := ball_subset_ball (hδ₀_le.trans hδ₁_le) hu
    have hadd : fl.flow t (fl.flow (-1) u) = fl.flow (t - 1) u := by
      have := fl.hflow_add t ⟨by linarith [ht.1], ht.2⟩ (-1) ⟨le_rfl, by norm_num⟩
        ⟨by linarith [ht.1], by linarith [ht.2]⟩ u hu_fl
      simpa only [show t + (-1 : ℝ) = t - 1 by ring] using this
    have hfl_r : fl.flowC (t - 1) (ofRealCLM m u) = ofRealCLM m (fl.flow (t - 1) u) :=
      fl.hflow_real (t - 1) htm1 u hu_fl
    have hbd_u : fl.flow (t - 1) u ∈ ball (0 : U m) r_tgt := by
      have h1 := fl.hflowC_bd (t - 1) htm1 (ofRealCLM m u) (by
        rw [mem_ball, dist_zero_right] at hu_fl ⊢
        rwa [ofRealCLM_norm_eq])
      rw [hfl_r, ofRealCLM_norm_eq] at h1
      rwa [mem_ball, dist_zero_right]
    dsimp only [fC]
    rw [hfl_r, radialC_ofReal hr_tgt hbd_u, hadd]
    push_cast; rfl
  · intro z hz
    have h1 := (hrad.2 (fl.flowC (t - 1) z) (hmaps hz)).2.2
    calc ‖radialC (fl.flowC (t - 1) z) - 1‖
        ≤ ‖radialC (fl.flowC (t - 1) z)‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ ≤ 2 + 1 := by rw [norm_one]; linarith
      _ = 3 := by norm_num

private theorem abs_planarDet_le (x y : E m) : |V3.planarDet x y| ≤ 2 * ‖x‖ * ‖y‖ := by
  unfold V3.planarDet
  have he0 : ‖(V3.e0 (m := m))‖ = 1 := by
    have h1 : ‖(V3.e0 (m := m))‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, V3.e0_e0]
    nlinarith [norm_nonneg (V3.e0 (m := m))]
  have he1 : ‖(V3.e1 (m := m))‖ = 1 := by
    have h1 : ‖(V3.e1 (m := m))‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, V3.e1_e1]
    nlinarith [norm_nonneg (V3.e1 (m := m))]
  have h1 : |inner ℝ (V3.e0 (m := m)) x| ≤ ‖x‖ := by
    simpa [he0] using abs_real_inner_le_norm (V3.e0 (m := m)) x
  have h2 : |inner ℝ (V3.e1 (m := m)) y| ≤ ‖y‖ := by
    simpa [he1] using abs_real_inner_le_norm (V3.e1 (m := m)) y
  have h3 : |inner ℝ (V3.e1 (m := m)) x| ≤ ‖x‖ := by
    simpa [he1] using abs_real_inner_le_norm (V3.e1 (m := m)) x
  have h4 : |inner ℝ (V3.e0 (m := m)) y| ≤ ‖y‖ := by
    simpa [he0] using abs_real_inner_le_norm (V3.e0 (m := m)) y
  calc |inner ℝ (V3.e0 (m := m)) x * inner ℝ (V3.e1 (m := m)) y -
        inner ℝ (V3.e1 (m := m)) x * inner ℝ (V3.e0 (m := m)) y|
      ≤ |inner ℝ (V3.e0 (m := m)) x * inner ℝ (V3.e1 (m := m)) y| +
        |inner ℝ (V3.e1 (m := m)) x * inner ℝ (V3.e0 (m := m)) y| := abs_sub _ _
    _ = |inner ℝ (V3.e0 (m := m)) x| * |inner ℝ (V3.e1 (m := m)) y| +
        |inner ℝ (V3.e1 (m := m)) x| * |inner ℝ (V3.e0 (m := m)) y| := by rw [abs_mul, abs_mul]
    _ ≤ ‖x‖ * ‖y‖ + ‖x‖ * ‖y‖ := add_le_add
        (mul_le_mul h1 h2 (abs_nonneg _) (norm_nonneg _))
        (mul_le_mul h3 h4 (abs_nonneg _) (norm_nonneg _))
    _ = 2 * ‖x‖ * ‖y‖ := by ring

/-- Explicit uniform complex bound for `sphModFwd_flow_holo` (independent of `w`, `t`, `τ`, `N`). -/
def sphModBound (m : ℕ) [NeZero m] (v0 v1 v2 : E m) : ℝ :=
  6 + 2 * (m : ℝ) +
    (2 * ‖v1 - v0‖ / |V3.planarDet (v1 - v0) (v1 - v2)|) * (2 * ‖v1 - v2‖ * (4 + 2 * (m : ℝ)))

/-- Holomorphic extension of `u ↦ inner w (sphModFwd v0 v1 v2 W1 W2 (fun τ' => adjust i (fl.mult τ')) τ (fl.flow t (fl.flow (-1) u))) - inner w (sphModFwd ... τ 0)`
    on `ball 0 δ₀`, with complex sup bound `≤ sphModBound m v0 v1 v2` independent of `w` (`‖w‖ ≤ 2`),
    `t ∈ [0, 1]`, and `τ ∈ [-1, 1]` with `t + τ ∈ [0, 1]`. -/
theorem sphModFwd_flow_holo {i : Fin m} {scR : U m → ℝ} {r_tgt : ℝ}
    (fl : ScaleFlowData (m := m) i scR r_tgt)
    (hr_tgt : r_tgt ≤ 1 / (2 * ((m : ℝ) + 1)))
    {δ₀ δ₁ : ℝ} (hδ₀_le : δ₀ ≤ δ₁) (hδ₁_le : δ₁ ≤ fl.δ)
    (hmap0 : ∀ u ∈ ball (0 : U m) δ₀, fl.flow (-1) u ∈ ball (0 : U m) δ₁)
    (hmap1 : ∀ s ∈ Icc (-1 : ℝ) 1, ∀ u ∈ ball (0 : U m) δ₁, fl.flow s u ∈ ball (0 : U m) fl.δ)
    {v0 v1 v2 w : E m} {W1 W2 : Fin m → E m}
    (hw : ‖w‖ ≤ 2) (hv1 : ‖v1‖ = 1) (hv2 : ‖v2‖ = 1)
    (hW1 : ∀ k, ‖W1 k‖ = 1) (hW2 : ∀ k, ‖W2 k‖ = 1)
    {t τ : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (hτ : τ ∈ Icc (-1 : ℝ) 1) (htτ : t + τ ∈ Icc (0 : ℝ) 1) :
    ∃ fC : UC m → ℂ,
      ContDiffOn ℂ ∞ fC (ball 0 δ₀) ∧
      (∀ u ∈ ball (0 : U m) δ₀,
        let q := V3.sphModFwd v0 v1 v2 W1 W2 (fun τ' => adjust i (fl.mult τ')) τ
        fC (ofRealCLM m u) = ((inner ℝ w (q (fl.flow t (fl.flow (-1) u))) - inner ℝ w (q 0) : ℝ) : ℂ)) ∧
      (∀ z ∈ ball (0 : UC m) δ₀, ‖fC z‖ ≤ sphModBound m v0 v1 v2) := by
  have htm1 : t - 1 ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have httm1 : t + τ - 1 ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [htτ.1], by linarith [htτ.2]⟩
  have hrad := radialC_contDiffOn (m := m) hr_tgt
  have hsub : ball (0 : UC m) δ₀ ⊆ ball (0 : UC m) fl.δ := ball_subset_ball (hδ₀_le.trans hδ₁_le)
  have hmaps1 : MapsTo (fl.flowC (t - 1)) (ball (0 : UC m) δ₀) (ball (0 : UC m) r_tgt) := fun z hz => by
    rw [mem_ball, dist_zero_right]; exact fl.hflowC_bd (t - 1) htm1 z (hsub hz)
  have hmaps2 : MapsTo (fl.flowC (t + τ - 1)) (ball (0 : UC m) δ₀) (ball (0 : UC m) r_tgt) := fun z hz => by
    rw [mem_ball, dist_zero_right]; exact fl.hflowC_bd (t + τ - 1) httm1 z (hsub hz)
  let c1 : ℂ := ((inner ℝ w v1 : ℝ) : ℂ)
  let cW1 (k : Fin m) : ℂ := ((inner ℝ w (W1 k) : ℝ) : ℂ)
  let coeff : ℂ := ((-(inner ℝ w (v1 - v0) / V3.planarDet (v1 - v0) (v1 - v2)) : ℝ) : ℂ)
  let d2 : ℂ := ((V3.planarDet v2 (v1 - v2) : ℝ) : ℂ)
  let dW2 (k : Fin m) : ℂ := ((V3.planarDet (W2 k) (v1 - v2) : ℝ) : ℂ)
  let fC : UC m → ℂ := fun z =>
    let z1 := fl.flowC (t - 1) z
    let z2 := fl.flowC (t + τ - 1) z
    c1 * (radialC z1 - 1) + (∑ k : Fin m, cW1 k * z1 k) +
      coeff * (d2 * (radialC z1 - radialC z2) + ∑ k : Fin m, dW2 k * (z1 k - z2 k))
  refine ⟨fC, ?_, ?_, ?_⟩
  · have hcd1 : ContDiffOn ℂ ∞ (fl.flowC (t - 1)) (ball 0 δ₀) :=
      (fl.hflowC_cd (t - 1) htm1).mono hsub
    have hcd2 : ContDiffOn ℂ ∞ (fl.flowC (t + τ - 1)) (ball 0 δ₀) :=
      (fl.hflowC_cd (t + τ - 1) httm1).mono hsub
    have hr1 : ContDiffOn ℂ ∞ (fun z => radialC (fl.flowC (t - 1) z)) (ball 0 δ₀) :=
      hrad.1.comp hcd1 hmaps1
    have hr2 : ContDiffOn ℂ ∞ (fun z => radialC (fl.flowC (t + τ - 1) z)) (ball 0 δ₀) :=
      hrad.1.comp hcd2 hmaps2
    have hcoord1 (k : Fin m) : ContDiffOn ℂ ∞ (fun z => fl.flowC (t - 1) z k) (ball 0 δ₀) :=
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin m => ℂ) k).contDiff.contDiffOn.comp hcd1 (mapsTo_univ _ _)
    have hcoord2 (k : Fin m) : ContDiffOn ℂ ∞ (fun z => fl.flowC (t + τ - 1) z k) (ball 0 δ₀) :=
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin m => ℂ) k).contDiff.contDiffOn.comp hcd2 (mapsTo_univ _ _)
    exact ((contDiffOn_const.mul (hr1.sub contDiffOn_const)).add
      (ContDiffOn.sum fun k _ => contDiffOn_const.mul (hcoord1 k))).add
      (contDiffOn_const.mul ((contDiffOn_const.mul (hr1.sub hr2)).add
        (ContDiffOn.sum fun k _ => contDiffOn_const.mul ((hcoord1 k).sub (hcoord2 k)))))
  · intro u hu
    dsimp only
    have hu_fl : u ∈ ball (0 : U m) fl.δ := ball_subset_ball (hδ₀_le.trans hδ₁_le) hu
    have hy1 : fl.flow (-1) u ∈ ball (0 : U m) δ₁ := hmap0 u hu
    have hyt_fl : fl.flow t (fl.flow (-1) u) ∈ ball (0 : U m) fl.δ :=
      hmap1 t ⟨by linarith [ht.1], ht.2⟩ _ hy1
    have hu1_eq : fl.flow t (fl.flow (-1) u) = fl.flow (t - 1) u := by
      have := fl.hflow_add t ⟨by linarith [ht.1], ht.2⟩ (-1) ⟨le_rfl, by norm_num⟩
        htm1 u hu_fl
      simpa only [show t + (-1 : ℝ) = t - 1 by ring] using this
    have hu2_eq : adjust i (fl.mult τ) (fl.flow t (fl.flow (-1) u)) = fl.flow (t + τ - 1) u := by
      rw [← fl.hflow_adjust τ hτ _ hyt_fl, hu1_eq]
      have := fl.hflow_add τ hτ (t - 1) htm1 (by simpa only [show τ + (t - 1) = t + τ - 1 by ring] using httm1) u hu_fl
      simpa only [show τ + (t - 1) = t + τ - 1 by ring] using this
    have hfl1 : fl.flowC (t - 1) (ofRealCLM m u) = ofRealCLM m (fl.flow (t - 1) u) :=
      fl.hflow_real (t - 1) htm1 u hu_fl
    have hfl2 : fl.flowC (t + τ - 1) (ofRealCLM m u) = ofRealCLM m (fl.flow (t + τ - 1) u) :=
      fl.hflow_real (t + τ - 1) httm1 u hu_fl
    have hbd1 : fl.flow (t - 1) u ∈ ball (0 : U m) r_tgt := by
      have h := fl.hflowC_bd (t - 1) htm1 (ofRealCLM m u) (by
        rw [mem_ball, dist_zero_right] at hu_fl ⊢; rwa [ofRealCLM_norm_eq])
      rw [hfl1, ofRealCLM_norm_eq] at h; rwa [mem_ball, dist_zero_right]
    have hbd2 : fl.flow (t + τ - 1) u ∈ ball (0 : U m) r_tgt := by
      have h := fl.hflowC_bd (t + τ - 1) httm1 (ofRealCLM m u) (by
        rw [mem_ball, dist_zero_right] at hu_fl ⊢; rwa [ofRealCLM_norm_eq])
      rw [hfl2, ofRealCLM_norm_eq] at h; rwa [mem_ball, dist_zero_right]
    have hq0 : V3.sphModFwd v0 v1 v2 W1 W2 (fun τ' => adjust i (fl.mult τ')) τ 0 = v1 := by
      unfold V3.sphModFwd; dsimp only
      rw [adjust_zero, sub_self, show V3.planarDet (0 : E m) (v1 - v2) = 0 by simp [V3.planarDet]]
      simp [V3.sphChart, radial_zero]
    have hdet_lin (x y : U m) :
        V3.planarDet (V3.sphChart v2 W2 x - V3.sphChart v2 W2 y) (v1 - v2) =
          V3.planarDet v2 (v1 - v2) * (radial x - radial y) +
            ∑ k : Fin m, V3.planarDet (W2 k) (v1 - v2) * (x k - y k) := by
      have hsub_ch : V3.sphChart v2 W2 x - V3.sphChart v2 W2 y =
          (radial x - radial y) • v2 + ∑ k : Fin m, (x k - y k) • W2 k := by
        unfold V3.sphChart
        rw [add_sub_add_comm, ← sub_smul, ← Finset.sum_sub_distrib]
        congr 1; apply Finset.sum_congr rfl; intro k _; rw [← sub_smul]
      rw [hsub_ch]
      unfold V3.planarDet
      rw [inner_add_right, inner_add_right, inner_smul_right, inner_smul_right,
          inner_sum, inner_sum]
      simp_rw [inner_smul_right]
      rw [add_mul, add_mul, Finset.sum_mul, Finset.sum_mul]
      have hsub_s : (∑ k : Fin m, (x k - y k) * inner ℝ (V3.e0 (m := m)) (W2 k) * inner ℝ (V3.e1 (m := m)) (v1 - v2)) -
          (∑ k : Fin m, (x k - y k) * inner ℝ (V3.e1 (m := m)) (W2 k) * inner ℝ (V3.e0 (m := m)) (v1 - v2)) =
          ∑ k : Fin m, (inner ℝ (V3.e0 (m := m)) (W2 k) * inner ℝ (V3.e1 (m := m)) (v1 - v2) -
            inner ℝ (V3.e1 (m := m)) (W2 k) * inner ℝ (V3.e0 (m := m)) (v1 - v2)) * (x k - y k) := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun k _ => by ring
      linarith
    have hreal :
        inner ℝ w (V3.sphModFwd v0 v1 v2 W1 W2 (fun τ' => adjust i (fl.mult τ')) τ (fl.flow t (fl.flow (-1) u))) -
          inner ℝ w (V3.sphModFwd v0 v1 v2 W1 W2 (fun τ' => adjust i (fl.mult τ')) τ 0) =
        inner ℝ w v1 * (radial (fl.flow (t - 1) u) - 1) +
          (∑ k : Fin m, inner ℝ w (W1 k) * fl.flow (t - 1) u k) +
          (-(inner ℝ w (v1 - v0) / V3.planarDet (v1 - v0) (v1 - v2))) *
            (V3.planarDet v2 (v1 - v2) * (radial (fl.flow (t - 1) u) - radial (fl.flow (t + τ - 1) u)) +
              ∑ k : Fin m, V3.planarDet (W2 k) (v1 - v2) * (fl.flow (t - 1) u k - fl.flow (t + τ - 1) u k)) := by
      rw [hq0]; unfold V3.sphModFwd; dsimp only; rw [hu2_eq, hu1_eq, hdet_lin]
      rw [inner_add_right, inner_smul_right]
      have hch1 : inner ℝ w (V3.sphChart v1 W1 (fl.flow (t - 1) u)) =
          inner ℝ w v1 * radial (fl.flow (t - 1) u) + ∑ k : Fin m, inner ℝ w (W1 k) * fl.flow (t - 1) u k := by
        unfold V3.sphChart; rw [inner_add_right, inner_smul_right, inner_sum, mul_comm (radial _)]
        congr 1; apply Finset.sum_congr rfl; intro k _; rw [inner_smul_right]; ring
      rw [hch1]; ring
    rw [hreal]
    dsimp only [fC, c1, cW1, coeff, d2, dW2]
    rw [hfl1, hfl2, radialC_ofReal hr_tgt hbd1, radialC_ofReal hr_tgt hbd2]
    simp only [ofRealCLM_apply]
    push_cast; rfl
  · intro z hz
    have hr1 : ‖radialC (fl.flowC (t - 1) z)‖ ≤ 2 := (hrad.2 _ (hmaps1 hz)).2.2
    have hr2 : ‖radialC (fl.flowC (t + τ - 1) z)‖ ≤ 2 := (hrad.2 _ (hmaps2 hz)).2.2
    have hrt_le1 : r_tgt ≤ 1 := hr_tgt.trans (by
      have hm1 : (1 : ℝ) ≤ (m : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) m]
      rw [div_le_one (by positivity)]; linarith)
    have hz1 (k : Fin m) : ‖fl.flowC (t - 1) z k‖ ≤ 1 :=
      ((norm_le_pi_norm _ k).trans (fl.hflowC_bd (t - 1) htm1 z (hsub hz)).le).trans hrt_le1
    have hz2 (k : Fin m) : ‖fl.flowC (t + τ - 1) z k‖ ≤ 1 :=
      ((norm_le_pi_norm _ k).trans (fl.hflowC_bd (t + τ - 1) httm1 z (hsub hz)).le).trans hrt_le1
    have hc1 : ‖c1‖ ≤ 2 := by
      dsimp only [c1]; rw [Complex.norm_real, Real.norm_eq_abs]
      have := abs_real_inner_le_norm w v1; rw [hv1, mul_one] at this; exact this.trans hw
    have hcW1 (k : Fin m) : ‖cW1 k‖ ≤ 2 := by
      dsimp only [cW1]; rw [Complex.norm_real, Real.norm_eq_abs]
      have := abs_real_inner_le_norm w (W1 k); rw [hW1 k, mul_one] at this; exact this.trans hw
    have hcoeff : ‖coeff‖ ≤ 2 * ‖v1 - v0‖ / |V3.planarDet (v1 - v0) (v1 - v2)| := by
      dsimp only [coeff]
      rw [Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_div]
      apply div_le_div_of_nonneg_right _ (abs_nonneg _)
      exact (abs_real_inner_le_norm w (v1 - v0)).trans (mul_le_mul_of_nonneg_right hw (norm_nonneg _))
    have hd2 : ‖d2‖ ≤ 2 * ‖v1 - v2‖ := by
      dsimp only [d2]; rw [Complex.norm_real, Real.norm_eq_abs]
      simpa [hv2] using abs_planarDet_le v2 (v1 - v2)
    have hdW2 (k : Fin m) : ‖dW2 k‖ ≤ 2 * ‖v1 - v2‖ := by
      dsimp only [dW2]; rw [Complex.norm_real, Real.norm_eq_abs]
      simpa [hW2 k] using abs_planarDet_le (W2 k) (v1 - v2)
    have ht1 : ‖c1 * (radialC (fl.flowC (t - 1) z) - 1)‖ ≤ 6 := by
      rw [norm_mul]
      have hsub1 : ‖radialC (fl.flowC (t - 1) z) - 1‖ ≤ 3 := by
        calc ‖radialC (fl.flowC (t - 1) z) - 1‖ ≤ ‖radialC (fl.flowC (t - 1) z)‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
          _ ≤ 2 + 1 := by rw [norm_one]; linarith
          _ = 3 := by norm_num
      nlinarith [norm_nonneg c1, norm_nonneg (radialC (fl.flowC (t - 1) z) - 1)]
    have ht2 : ‖∑ k : Fin m, cW1 k * fl.flowC (t - 1) z k‖ ≤ 2 * (m : ℝ) := by
      calc ‖∑ k : Fin m, cW1 k * fl.flowC (t - 1) z k‖
          ≤ ∑ k : Fin m, ‖cW1 k * fl.flowC (t - 1) z k‖ := norm_sum_le _ _
        _ ≤ ∑ _k : Fin m, (2 : ℝ) := Finset.sum_le_sum fun k _ => by
            rw [norm_mul]; nlinarith [hcW1 k, hz1 k, norm_nonneg (cW1 k), norm_nonneg (fl.flowC (t - 1) z k)]
        _ = 2 * (m : ℝ) := by simp [mul_comm]
    have ht3_in : ‖d2 * (radialC (fl.flowC (t - 1) z) - radialC (fl.flowC (t + τ - 1) z)) +
        ∑ k : Fin m, dW2 k * (fl.flowC (t - 1) z k - fl.flowC (t + τ - 1) z k)‖ ≤
        2 * ‖v1 - v2‖ * (4 + 2 * (m : ℝ)) := by
      have ha : ‖d2 * (radialC (fl.flowC (t - 1) z) - radialC (fl.flowC (t + τ - 1) z))‖ ≤
          2 * ‖v1 - v2‖ * 4 := by
        rw [norm_mul]
        have hdiff : ‖radialC (fl.flowC (t - 1) z) - radialC (fl.flowC (t + τ - 1) z)‖ ≤ 4 := by
          calc _ ≤ ‖radialC (fl.flowC (t - 1) z)‖ + ‖radialC (fl.flowC (t + τ - 1) z)‖ := norm_sub_le _ _
            _ ≤ 2 + 2 := by linarith
            _ = 4 := by norm_num
        exact mul_le_mul hd2 hdiff (norm_nonneg _) (by positivity)
      have hb : ‖∑ k : Fin m, dW2 k * (fl.flowC (t - 1) z k - fl.flowC (t + τ - 1) z k)‖ ≤
          2 * ‖v1 - v2‖ * (2 * (m : ℝ)) := by
        calc ‖∑ k : Fin m, dW2 k * (fl.flowC (t - 1) z k - fl.flowC (t + τ - 1) z k)‖
            ≤ ∑ k : Fin m, ‖dW2 k * (fl.flowC (t - 1) z k - fl.flowC (t + τ - 1) z k)‖ := norm_sum_le _ _
          _ ≤ ∑ _k : Fin m, (2 * ‖v1 - v2‖ * 2) := Finset.sum_le_sum fun k _ => by
              rw [norm_mul]
              have hd : ‖fl.flowC (t - 1) z k - fl.flowC (t + τ - 1) z k‖ ≤ 2 := by
                calc _ ≤ ‖fl.flowC (t - 1) z k‖ + ‖fl.flowC (t + τ - 1) z k‖ := norm_sub_le _ _
                  _ ≤ 1 + 1 := by linarith [hz1 k, hz2 k]
                  _ = 2 := by norm_num
              exact mul_le_mul (hdW2 k) hd (norm_nonneg _) (by positivity)
          _ = 2 * ‖v1 - v2‖ * (2 * (m : ℝ)) := by simp; ring
      calc _ ≤ _ + _ := norm_add_le _ _
        _ ≤ 2 * ‖v1 - v2‖ * 4 + 2 * ‖v1 - v2‖ * (2 * (m : ℝ)) := add_le_add ha hb
        _ = 2 * ‖v1 - v2‖ * (4 + 2 * (m : ℝ)) := by ring
    have ht3 : ‖coeff * (d2 * (radialC (fl.flowC (t - 1) z) - radialC (fl.flowC (t + τ - 1) z)) +
        ∑ k : Fin m, dW2 k * (fl.flowC (t - 1) z k - fl.flowC (t + τ - 1) z k))‖ ≤
        (2 * ‖v1 - v0‖ / |V3.planarDet (v1 - v0) (v1 - v2)|) * (2 * ‖v1 - v2‖ * (4 + 2 * (m : ℝ))) := by
      rw [norm_mul]
      exact mul_le_mul hcoeff ht3_in (norm_nonneg _) (by positivity)
    dsimp only [fC, sphModBound]
    calc ‖(c1 * (radialC (fl.flowC (t - 1) z) - 1) + ∑ k : Fin m, cW1 k * fl.flowC (t - 1) z k) +
            coeff * (d2 * (radialC (fl.flowC (t - 1) z) - radialC (fl.flowC (t + τ - 1) z)) +
              ∑ k : Fin m, dW2 k * (fl.flowC (t - 1) z k - fl.flowC (t + τ - 1) z k))‖
        ≤ ‖c1 * (radialC (fl.flowC (t - 1) z) - 1) + ∑ k : Fin m, cW1 k * fl.flowC (t - 1) z k‖ +
            ‖coeff * (d2 * (radialC (fl.flowC (t - 1) z) - radialC (fl.flowC (t + τ - 1) z)) +
              ∑ k : Fin m, dW2 k * (fl.flowC (t - 1) z k - fl.flowC (t + τ - 1) z k))‖ := norm_add_le _ _
      _ ≤ (‖c1 * (radialC (fl.flowC (t - 1) z) - 1)‖ + ‖∑ k : Fin m, cW1 k * fl.flowC (t - 1) z k‖) + _ :=
            add_le_add (norm_add_le _ _) le_rfl
      _ ≤ (6 + 2 * (m : ℝ)) + _ := add_le_add (add_le_add ht1 ht2) ht3

end FlowHolomorphic

section GeometryHelpers

variable {m : ℕ} [NeZero m]

/-- Dimension-sum rigidity: if `∑ finrank (B v) + swSet.card = card I * m`,
    `B v ≤ ker (innerSL ℝ (n v))` (`n v ≠ 0`) for `v ∉ swSet`, and `finrank (B v) ≤ m - 1`
    for `v ∈ swSet`, then `B v = ker (innerSL ℝ (n v))` for every `v ∉ swSet`. -/
theorem B_eq_ker_of_dim_sum {I : Type*} [Fintype I] [DecidableEq I]
    {B : I → Submodule ℝ (E m)} {n : I → E m} {swSet : Finset I}
    (hsum : (∑ v : I, Module.finrank ℝ (B v)) + swSet.card = Fintype.card I * m)
    (hle_non : ∀ v, v ∉ swSet → n v ≠ 0 ∧ B v ≤ LinearMap.ker (innerSL ℝ (n v)).toLinearMap)
    (hle_sw : ∀ v, v ∈ swSet → Module.finrank ℝ (B v) ≤ m - 1) :
    ∀ v, v ∉ swSet → B v = LinearMap.ker (innerSL ℝ (n v)).toLinearMap := by
  have hker_rank {w : E m} (hw : w ≠ 0) :
      Module.finrank ℝ (LinearMap.ker (innerSL ℝ w).toLinearMap) = m := by
    have hsurj : Function.Surjective (innerSL ℝ w).toLinearMap := fun r =>
      ⟨(r / ‖w‖ ^ 2) • w, by
        simp only [ContinuousLinearMap.coe_coe, innerSL_apply_apply, inner_smul_right,
          real_inner_self_eq_norm_sq]
        exact div_mul_cancel₀ r (pow_ne_zero 2 (norm_ne_zero_iff.mpr hw))⟩
    have hrg : LinearMap.range (innerSL ℝ w).toLinearMap = ⊤ := LinearMap.range_eq_top.mpr hsurj
    have hnull := LinearMap.finrank_range_add_finrank_ker (innerSL ℝ w).toLinearMap
    rw [hrg, finrank_top, Module.finrank_self, finrank_euclideanSpace_fin] at hnull
    omega
  have hle_cap (v : I) : Module.finrank ℝ (B v) ≤ if v ∈ swSet then m - 1 else m := by
    split_ifs with hv
    · exact hle_sw v hv
    · obtain ⟨hn, hsub⟩ := hle_non v hv
      exact (Submodule.finrank_mono hsub).trans_eq (hker_rank hn)
  have hcap_sum : ∑ v : I, (if v ∈ swSet then m - 1 else m) = Fintype.card I * m - swSet.card := by
    have hm1 : 1 ≤ m := NeZero.pos m
    have h1 : (∑ v : I, if v ∈ swSet then m - 1 else m) + swSet.card = Fintype.card I * m := by
      have hsw : swSet.card = ∑ v : I, if v ∈ swSet then 1 else 0 := by
        rw [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]; simp
      rw [hsw, ← Finset.sum_add_distrib]
      calc ∑ v : I, ((if v ∈ swSet then m - 1 else m) + if v ∈ swSet then 1 else 0)
          = ∑ _v : I, m := Finset.sum_congr rfl fun v _ => by split_ifs <;> omega
        _ = Fintype.card I * m := by simp
    omega
  have heq_all : ∀ v : I, Module.finrank ℝ (B v) = if v ∈ swSet then m - 1 else m := by
    have hsum_eq : ∑ v : I, Module.finrank ℝ (B v) = ∑ v : I, if v ∈ swSet then m - 1 else m := by omega
    intro v
    by_contra hne
    have hlt : Module.finrank ℝ (B v) < if v ∈ swSet then m - 1 else m := lt_of_le_of_ne (hle_cap v) hne
    have := Finset.sum_lt_sum (fun u _ => hle_cap u) ⟨v, Finset.mem_univ v, hlt⟩
    omega
  intro v hv
  obtain ⟨hn, hsub⟩ := hle_non v hv
  have hfr : Module.finrank ℝ (B v) = Module.finrank ℝ (LinearMap.ker (innerSL ℝ (n v)).toLinearMap) := by
    rw [heq_all v, ite_eq_right hv, hker_rank hn]
  exact Submodule.eq_of_le_of_finrank_eq hsub hfr

omit [NeZero m] in
/-- If `G(Q0 + t • z) = 0` for all `t`, then `z ∈ ker (fderiv G Q0)`. -/
theorem mem_ker_fderiv_of_const_zero {G : E m → ℝ} {Q0 z : E m}
    (hG : ContDiff ℝ ∞ G) (hconst : ∀ t : ℝ, G (Q0 + t • z) = 0) :
    fderiv ℝ G Q0 z = 0 := by
  have hd : HasDerivAt (fun t : ℝ => G (Q0 + t • z)) (fderiv ℝ G Q0 z) 0 := by
    have h1 : HasDerivAt (fun t : ℝ => Q0 + t • z) z 0 := by
      have h0 : HasDerivAt (fun t : ℝ => t • z) ((1 : ℝ) • z) 0 := (hasDerivAt_id' (0 : ℝ)).smul_const z
      rw [one_smul] at h0
      exact h0.const_add Q0
    have h2 : HasFDerivAt G (fderiv ℝ G Q0) (Q0 + (0 : ℝ) • z) := by
      rw [zero_smul, add_zero]; exact (hG.differentiable (by simp) Q0).hasFDerivAt
    exact h2.comp_hasDerivAt 0 h1
  have h0 : HasDerivAt (fun _ : ℝ => (0 : ℝ)) 0 0 := hasDerivAt_const 0 0
  have heq : (fun t : ℝ => G (Q0 + t • z)) = fun _ => 0 := funext hconst
  rw [heq] at hd
  exact hd.unique h0

/-- Tilted-tangent to chord support (left side): if `θ₁ ∈ (0, π/2)`, `inner (dir2 (α - θ₁)) d < 0`,
    and `inner (left2 α) d ≤ 0`, then `inner (dir2 α) d < 0`. -/
theorem chord_support_left {α θ₁ : ℝ} (hθ0 : 0 < θ₁) (hθ1 : θ₁ < π / 2) {d : E m}
    (htan : inner ℝ (V3.dir2 (m := m) (α - θ₁)) d < 0)
    (hside : inner ℝ (V3.left2 (m := m) α) d ≤ 0) :
    inner ℝ (V3.dir2 (m := m) α) d < 0 := by
  have hdec : V3.dir2 (m := m) (α - θ₁) = cos θ₁ • V3.dir2 α - sin θ₁ • V3.left2 α := by
    unfold V3.dir2 V3.left2
    rw [cos_sub, sin_sub]
    module
  rw [hdec, inner_sub_left, real_inner_smul_left, real_inner_smul_left] at htan
  have hc : 0 < cos θ₁ := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], hθ1⟩
  have hs : 0 < sin θ₁ := sin_pos_of_pos_of_lt_pi hθ0 (by linarith [pi_pos])
  nlinarith

/-- Tilted-tangent to chord support (right side): if `θ₂ ∈ (0, π/2)`, `inner (dir2 (α + θ₂)) d < 0`,
    and `0 ≤ inner (left2 α) d`, then `inner (dir2 α) d < 0`. -/
theorem chord_support_right {α θ₂ : ℝ} (hθ0 : 0 < θ₂) (hθ1 : θ₂ < π / 2) {d : E m}
    (htan : inner ℝ (V3.dir2 (m := m) (α + θ₂)) d < 0)
    (hside : 0 ≤ inner ℝ (V3.left2 (m := m) α) d) :
    inner ℝ (V3.dir2 (m := m) α) d < 0 := by
  have hdec : V3.dir2 (m := m) (α + θ₂) = cos θ₂ • V3.dir2 α + sin θ₂ • V3.left2 α := by
    unfold V3.dir2 V3.left2
    rw [cos_add, sin_add]
    module
  rw [hdec, inner_add_left, real_inner_smul_left, real_inner_smul_left] at htan
  have hc : 0 < cos θ₂ := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], hθ1⟩
  have hs : 0 < sin θ₂ := sin_pos_of_pos_of_lt_pi hθ0 (by linarith [pi_pos])
  nlinarith

omit [NeZero m] in
theorem bowl1_strong : Strong (bowl (d := m + 1) 1) :=
  fun x => ⟨bowl_pos one_pos x, bowl_strong one_pos x⟩

omit [NeZero m] in
theorem singleCap_bowl1 (v : E m) : singleCap v (bowl 1) = fun x => ‖x‖ := by
  funext x; simp [singleCap]

omit [NeZero m] in
/-- If `F` agrees with `‖·‖` near `v` and `OrthoFrame v W` and `Regular g`,
    then `sphChart v W ∘ g` is `Circular.Realized F` at `v`. -/
theorem realized_sphChart_of_round {F : Gauge (m + 1)} {v : E m} {W : Fin m → E m}
    {g : U m → U m} (hortho : V3.OrthoFrame v W) (hg : Regular g)
    (hround : (F : E m → ℝ) =ᶠ[𝓝 v] fun y => ‖y‖) :
    Circular.Realized F (V3.sphChart v W ∘ g) v :=
  (V3.sphChart_round_realized hortho hround).comp hg


omit [NeZero m] in
/-- Smoothness of `singleCap v g` away from `0` for any `Strong g` matching `bowl 1` outside `r`. -/
theorem singleCap_contDiffAt_of_strong {v x : E m} {g : E m → ℝ} {r : ℝ}
    (hx : x ≠ 0) (hstr : Strong g) (hround : ∀ y, r ≤ ‖y‖ → g y = bowl 1 y) :
    ContDiffAt ℝ ∞ (singleCap v g) x := by
  have hn : ContDiffAt ℝ ∞ (fun y : E m => ‖y‖) x := contDiffAt_id.norm ℝ hx
  by_cases hh : height v x = 0
  · have ht : r * |height v x| < ‖base v x‖ := by
      rw [hh, abs_zero, mul_zero]
      exact norm_pos_iff.mpr fun h => hx (separate v x hh h)
    have he := ((continuous_const.mul (height v).continuous.abs).continuousAt.eventually_lt
      (base v).continuous.norm.continuousAt ht)
    exact hn.congr_of_eventuallyEq (he.mono fun y hy => cap_vanish g hround hy)
  · have hl : ContDiffAt ℝ ∞ (fun y : E m => |height v y|) x :=
      (height v).contDiff.contDiffAt.norm ℝ hh
    have hs : ContDiffAt ℝ ∞ (side v) x := coord_smooth _ hh
    have hg : ContDiffAt ℝ ∞ (fun y : E m => g (side v y)) x :=
      (hstr (side v x)).2.1.comp x hs
    exact hn.add (hl.mul (hg.sub ((bowl_smooth one_pos).contDiffAt.comp x hs)))

omit [NeZero m] in
/-- Convert `Deform v q` into a single `N₀` (independent of `k`) and a `k`-indexed constant
    `C_jet k` giving `O_k(1 / N)` jet bounds for ALL `N ≥ N₀` and ALL `k : ℕ`,
    plus `‖normal v (q (sgn / N)) 0 - v‖ < ε_w`! -/
theorem uniform_cap_rate_of_deform {v : E m} {q : ℝ → U m → E m}
    (h : Deform v q) {r ε_w : ℝ} (hr : 0 < r) (hε_w : 0 < ε_w)
    (sgn : ℝ) (hsgn : |sgn| = 1) :
    ∃ (G : ℝ → E m → ℝ) (N₀ : ℕ) (C_jet : ℕ → ℝ),
      1 ≤ N₀ ∧ (∀ k, 0 ≤ C_jet k) ∧
      (∀ τ y, r ≤ ‖y‖ → G τ y = bowl 1 y) ∧
      (∀ N ≥ N₀,
        let τ : ℝ := sgn / (N : ℝ)
        ‖normal v (q τ) 0 - v‖ < ε_w ∧
        Immersed (q τ) (normal v (q τ)) ∧
        Cone r v (normal v (q τ) 0) ∧
        0 < height v (normal v (q τ) 0) ∧
        Strong (G τ) ∧
        (∀ F : Gauge (m + 1), (F : E m → ℝ) =ᶠ[𝓝 (normal v (q τ) 0)] lift v (G τ) →
          momentum F ∘ normal v (q τ) =ᶠ[𝓝 0] form (q τ)) ∧
        (∀ k, ∀ x ∈ Metric.sphere (0 : E m) 1,
          dist (iteratedFDeriv ℝ k (singleCap v (G τ)) x)
            (iteratedFDeriv ℝ k (fun y : E m => ‖y‖) x) ≤ C_jet k / (N : ℝ))) := by
  obtain ⟨G, _, _, hG_out, hG_near, hG_lip⟩ := MinkowskiBilliard.V4.T1.Deform.uniform_cap h hr
  have hcl : ∀ᶠ τ in 𝓝 (0 : ℝ), ‖normal v (q τ) 0 - v‖ < ε_w := by
    have ht := h.center_limit.eventually (Metric.ball_mem_nhds v hε_w)
    exact ht.mono fun τ hτ => by simpa [Metric.mem_ball, dist_eq_norm] using hτ
  obtain ⟨ρ₀, hρ₀_pos, hρ₀⟩ := Metric.eventually_nhds_iff.mp (hcl.and hG_near)
  let N₀ : ℕ := max 1 (Nat.ceil (1 / ρ₀) + 1)
  have hN₀_ge1 : 1 ≤ N₀ := le_max_left _ _
  have hτ_small : ∀ N ≥ N₀, |sgn / (N : ℝ)| < ρ₀ := by
    intro N hN
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    have hN_gt : 1 / ρ₀ < (N : ℝ) := by
      have h1 : Nat.ceil (1 / ρ₀) < N := by omega
      exact (Nat.le_ceil _).trans_lt (by exact_mod_cast h1)
    rw [abs_div, hsgn, abs_of_pos hN_pos, div_lt_iff₀ hN_pos]
    rwa [div_lt_iff₀ hρ₀_pos, mul_comm] at hN_gt
  have hgood (N : ℕ) (hN : N₀ ≤ N) :=
    hρ₀ (show dist (sgn / (N : ℝ)) 0 < ρ₀ by rw [dist_zero_right, Real.norm_eq_abs]; exact hτ_small N hN)
  -- For each `k : ℕ`, combine Lipschitz bound for `1 / N < δ_k` with finite sup for `N₀ ≤ N ≤ ⌈1 / δ_k⌉`
  have hjet_k : ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ N ≥ N₀, ∀ x ∈ Metric.sphere (0 : E m) 1,
      dist (iteratedFDeriv ℝ k (singleCap v (G (sgn / (N : ℝ)))) x)
        (iteratedFDeriv ℝ k (fun y : E m => ‖y‖) x) ≤ C / (N : ℝ) := by
    intro k
    obtain ⟨C₀, δ, hC₀, hδ_pos, hlip⟩ := hG_lip k
    let K_fin : ℕ := Nat.ceil (1 / δ) + 1
    have hfin_bd : ∀ N : ℕ, N₀ ≤ N → ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ Metric.sphere (0 : E m) 1,
        dist (iteratedFDeriv ℝ k (singleCap v (G (sgn / (N : ℝ)))) x)
          (iteratedFDeriv ℝ k (fun y : E m => ‖y‖) x) ≤ M := by
      intro N hN
      have hstrN := (hgood N hN).2.2.2.2.1
      have hcont : ContinuousOn (fun x : E m =>
          dist (iteratedFDeriv ℝ k (singleCap v (G (sgn / (N : ℝ)))) x)
            (iteratedFDeriv ℝ k (fun y : E m => ‖y‖) x)) (Metric.sphere (0 : E m) 1) := by
        intro x hx
        have hx0 : x ≠ 0 := fun h0 => by simp [h0] at hx
        have hc1 : ContinuousAt (iteratedFDeriv ℝ k (singleCap v (G (sgn / (N : ℝ))))) x :=
          (singleCap_contDiffAt_of_strong hx0 hstrN (hG_out _)).continuousAt_iteratedFDeriv (WithTop.coe_le_coe.mpr le_top)
        have hc2 : ContinuousAt (iteratedFDeriv ℝ k (fun y : E m => ‖y‖)) x :=
          (contDiffAt_id.norm ℝ (show id x ≠ 0 from hx0)).continuousAt_iteratedFDeriv (WithTop.coe_le_coe.mpr le_top)
        exact ContinuousAt.continuousWithinAt (hc1.dist hc2)
      obtain ⟨M, hM⟩ := (isCompact_sphere (0 : E m) 1).exists_bound_of_continuousOn hcont
      refine ⟨max 0 M, le_max_left _ _, fun x hx => ?_⟩
      have h1 := hM x hx
      rw [Real.norm_eq_abs, abs_of_nonneg dist_nonneg] at h1
      exact h1.trans (le_max_right _ _)
    let M_of (N : ℕ) : ℝ := if hN : N₀ ≤ N then (hfin_bd N hN).choose * (N : ℝ) else 0
    let C : ℝ := max C₀ (∑ N ∈ Finset.range (K_fin + 1), M_of N)
    have hM_nn (N : ℕ) : 0 ≤ M_of N := by
      dsimp only [M_of]
      split_ifs with hN
      · exact mul_nonneg (hfin_bd N hN).choose_spec.1 (Nat.cast_nonneg _)
      · exact le_rfl
    refine ⟨C, le_trans hC₀ (le_max_left _ _), fun N hN x hx => ?_⟩
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    by_cases hlt : K_fin ≤ N
    · have hτ_lt : ‖sgn / (N : ℝ)‖ < δ := by
        rw [Real.norm_eq_abs, abs_div, hsgn, abs_of_pos hN_pos, div_lt_iff₀ hN_pos]
        have h1 : 1 / δ < (N : ℝ) := by
          have : Nat.ceil (1 / δ) < N := by dsimp only [K_fin] at hlt; omega
          exact (Nat.le_ceil _).trans_lt (by exact_mod_cast this)
        rwa [div_lt_iff₀ hδ_pos, mul_comm] at h1
      have h1 := hlip (sgn / (N : ℝ)) hτ_lt x hx
      rw [Real.norm_eq_abs, abs_div, hsgn, abs_of_pos hN_pos, mul_one_div] at h1
      exact h1.trans (div_le_div_of_nonneg_right (le_max_left _ _) hN_pos.le)
    · have hmem : N ∈ Finset.range (K_fin + 1) := Finset.mem_range.mpr (by omega)
      have hM_le : M_of N ≤ C :=
        (Finset.single_le_sum (fun j _ => hM_nn j) hmem).trans (le_max_right _ _)
      have hbd := (hfin_bd N hN).choose_spec.2 x hx
      have hMeq : M_of N = (hfin_bd N hN).choose * (N : ℝ) := dite_eq_left hN
      rw [le_div_iff₀ hN_pos]
      exact (mul_le_mul_of_nonneg_right hbd hN_pos.le).trans (by rwa [← hMeq])
  choose C_jet hC_nn hC_bd using hjet_k
  refine ⟨G, N₀, C_jet, hN₀_ge1, hC_nn, hG_out, fun N hN => ?_⟩
  obtain ⟨hclN, himm, hcone, hht, hstr, hret⟩ := hgood N hN
  exact ⟨hclN, himm, hcone, hht, hstr, hret, fun k x hx => hC_bd k N hN x hx⟩

end GeometryHelpers


end MinkowskiBilliard.V4
