module

public import MinkowskiBilliardLean.V3.Theorem5
public import MinkowskiBilliardLean.V4.SpecGate
public import MinkowskiBilliardLean.V4.AnalyticODEExist

/-! Proof of `V4.GermRigidityV4` (`v4.0.0` Theorem 5, Part 1):
outside a collision-null set of periodic triangles, every regular periodic triangle
both belongs to the 4-jet-determined stationary class AND has convergent Taylor series
at all six contact graph germs (via density-point jet transport + analytic ODE existence
+ infinite-order jet uniqueness). -/

@[expose] public section
noncomputable section
open Set Filter Topology Function Metric MeasureTheory
open scoped ContDiff
namespace MinkowskiBilliard.V4

open V3 V3.Planar

section Helpers

/-- Removing a null set preserves Lebesgue density points. -/
theorem IsDensityPoint.diff_null {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
    {μ : Measure E} [μ.IsAddHaarMeasure] {S N : Set E} {x₀ : E}
    (hdens : IsDensityPoint μ S x₀) (hN : μ N = 0) :
    IsDensityPoint μ (S \ N) x₀ := by
  change Tendsto (fun r : ℝ => μ ((S \ N) ∩ Metric.closedBall x₀ r) / μ (Metric.closedBall x₀ r))
    (𝓝[>] 0) (𝓝 1)
  refine hdens.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r _
  congr 1
  have h1 : (S \ N) ∩ Metric.closedBall x₀ r ⊆ S ∩ Metric.closedBall x₀ r :=
    inter_subset_inter_left _ Set.sdiff_subset
  have h2 : S ∩ Metric.closedBall x₀ r ⊆ ((S \ N) ∩ Metric.closedBall x₀ r) ∪ N := by
    rintro x ⟨hxS, hxB⟩
    by_cases hxN : x ∈ N
    · exact Or.inr hxN
    · exact Or.inl ⟨⟨hxS, hxN⟩, hxB⟩
  apply le_antisymm _ (measure_mono h1)
  calc μ (S ∩ Metric.closedBall x₀ r)
      ≤ μ (((S \ N) ∩ Metric.closedBall x₀ r) ∪ N) := measure_mono h2
    _ ≤ μ ((S \ N) ∩ Metric.closedBall x₀ r) + μ N := measure_union_le _ _
    _ = μ ((S \ N) ∩ Metric.closedBall x₀ r) := by rw [hN, add_zero]

/-- Monotonicity of Lebesgue density points with respect to local supersets. -/
theorem IsDensityPoint.mono_eventually {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
    {μ : Measure E} [μ.IsAddHaarMeasure] {S T : Set E} {x₀ : E}
    (hdens : IsDensityPoint μ S x₀) (hsub : ∀ᶠ x in 𝓝 x₀, x ∈ S → x ∈ T) :
    IsDensityPoint μ T x₀ := by
  obtain ⟨r₀, hr₀, hball⟩ := Metric.mem_nhds_iff.mp hsub
  change Tendsto (fun r : ℝ => μ (T ∩ Metric.closedBall x₀ r) / μ (Metric.closedBall x₀ r))
    (𝓝[>] 0) (𝓝 1)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hdens tendsto_const_nhds ?_ ?_
  · filter_upwards [Ioo_mem_nhdsGT hr₀] with r ⟨_, hr_lt⟩
    refine ENNReal.div_le_div_right (measure_mono ?_) _
    rintro x ⟨hxS, hxB⟩
    exact ⟨hball (Metric.closedBall_subset_ball hr_lt hxB) hxS, hxB⟩
  · filter_upwards [self_mem_nhdsWithin] with r hr
    have hpos : μ (Metric.closedBall x₀ r) ≠ 0 :=
      ((measure_ball_pos μ x₀ hr).trans_le (measure_mono Metric.ball_subset_closedBall)).ne'
    have hfin : μ (Metric.closedBall x₀ r) ≠ ⊤ := measure_closedBall_lt_top.ne
    calc μ (T ∩ Metric.closedBall x₀ r) / μ (Metric.closedBall x₀ r)
        ≤ μ (Metric.closedBall x₀ r) / μ (Metric.closedBall x₀ r) :=
          ENNReal.div_le_div_right (measure_mono inter_subset_right) _
      _ = 1 := ENNReal.div_self hpos hfin

/-- Translation invariance of Lebesgue density points. -/
theorem IsDensityPoint.translate {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
    {μ : Measure E} [μ.IsAddHaarMeasure] {S : Set E} {x₀ : E}
    (hdens : IsDensityPoint μ S x₀) :
    IsDensityPoint μ {y : E | x₀ + y ∈ S} 0 :=
  hdens.comp_local_diffeo (τ := fun y => x₀ + y) (x₀ := 0) (y₀ := x₀)
    (e := ContinuousLinearEquiv.refl ℝ E)
    (by simp) (Eventually.of_forall fun _ => contDiffAt_const.add contDiffAt_id)
    (by simpa using (hasFDerivAt_id (0 : E)).const_add x₀)

/-- Given finitely many nonzero linear functionals on `P = ℝ²`, there exists a vector `v : P`
on which all of them are nonzero. -/
theorem exists_vec_ne_zero {ι : Type} [Fintype ι] (L : ι → P →L[ℝ] ℝ)
    (hL : ∀ i, L i ≠ 0) : ∃ v : P, ∀ i, L i v ≠ 0 := by
  let N := Fintype.card ι + 1
  let vec : Fin N → P := fun n => !₂[1, (n.val : ℝ)]
  by_contra h
  push Not at h
  have h' : ∀ n : Fin N, ∃ i : ι, L i (vec n) = 0 := fun n => h (vec n)
  choose f hf using h'
  have hcard : Fintype.card ι < Fintype.card (Fin N) := by simp [N]
  obtain ⟨n₁, n₂, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
  let i := f n₁
  have h1 : L i (vec n₁) = 0 := hf n₁
  have h2 : L i (vec n₂) = 0 := by rw [show i = f n₂ from heq]; exact hf n₂
  have hdiff : vec n₁ - vec n₂ = ((n₁.val : ℝ) - (n₂.val : ℝ)) • (!₂[(0 : ℝ), 1] : P) := by
    ext k; fin_cases k <;> simp [vec]
  have hneR : (n₁.val : ℝ) - (n₂.val : ℝ) ≠ 0 := by
    intro h0
    have hval : (n₁.val : ℝ) = (n₂.val : ℝ) := sub_eq_zero.mp h0
    exact hne (Fin.ext (Nat.cast_injective hval))
  have he2 : L i !₂[(0 : ℝ), 1] = 0 := by
    have hsub : L i (vec n₁ - vec n₂) = 0 := by rw [map_sub, h1, h2, sub_zero]
    rw [hdiff, map_smul, smul_eq_mul] at hsub
    exact (mul_eq_zero.mp hsub).resolve_left hneR
  have he1 : L i !₂[(1 : ℝ), 0] = 0 := by
    have hdecomp : vec n₁ = !₂[(1 : ℝ), 0] + (n₁.val : ℝ) • !₂[(0 : ℝ), 1] := by
      ext k; fin_cases k <;> simp [vec]
    rw [hdecomp, map_add, map_smul, he2, smul_zero, add_zero] at h1
    exact h1
  apply hL i
  ext w
  have hw : w = w 0 • !₂[(1 : ℝ), 0] + w 1 • !₂[(0 : ℝ), 1] := by
    ext k; fin_cases k <;> simp
  rw [hw, map_add, map_smul, map_smul, he1, he2, smul_zero, smul_zero, add_zero, zero_apply]

/-- Subtracting a constant does not change positive-order iterated derivatives. -/
theorem iteratedDeriv_sub_const_succ (f : ℝ → ℝ) (c : ℝ) (n : ℕ) (x : ℝ) :
    iteratedDeriv (n + 1) (fun t => f t - c) x = iteratedDeriv (n + 1) f x := by
  rw [iteratedDeriv_succ', iteratedDeriv_succ']
  congr 1
  funext t
  exact deriv_sub_const c

/-- Continuous linear map post-composition commutes with `iteratedDeriv`. -/
theorem clm_iteratedDeriv_comp {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E →L[ℝ] F) {f : ℝ → E} {x : ℝ} {n : ℕ}
    (hf : ContDiffAt ℝ ∞ f x) :
    iteratedDeriv n (L ∘ f) x = L (iteratedDeriv n f x) := by
  simp only [iteratedDeriv_eq_iteratedFDeriv]
  rw [L.iteratedFDeriv_comp_left hf (by simp : (n : ℕ∞ω) ≤ ∞)]
  rfl

/-- If `g, f : ℝ → ℝ` and `r : ℝ → ℝ` are smooth at `0` with `r 0 = 0`, `deriv r 0 ≠ 0`,
and `∀ m, iteratedDeriv m (g ∘ r) 0 = iteratedDeriv m (f ∘ r) 0`, then
`∀ m, iteratedDeriv m g 0 = iteratedDeriv m f 0`. -/
theorem iteratedDeriv_eq_of_comp_eq {g f r : ℝ → ℝ}
    (hg : ContDiffAt ℝ ∞ g 0) (hf : ContDiffAt ℝ ∞ f 0) (hr : ContDiffAt ℝ ∞ r 0)
    (hr0 : r 0 = 0) (hdr : deriv r 0 ≠ 0)
    (hcomp : ∀ m : ℕ, iteratedDeriv m (g ∘ r) 0 = iteratedDeriv m (f ∘ r) 0) :
    ∀ m : ℕ, iteratedDeriv m g 0 = iteratedDeriv m f 0 := by
  let e : ℝ ≃L[ℝ] ℝ := ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 (deriv r 0) hdr)
  have hr_fd : HasFDerivAt r (e : ℝ →L[ℝ] ℝ) 0 := by
    have h1 := (hr.differentiableAt (by simp)).hasDerivAt.hasFDerivAt
    convert h1 using 1
    refine ContinuousLinearMap.ext fun x => ?_
    simp [e, smul_eq_mul]
  have hstrict : HasStrictFDerivAt r (e : ℝ →L[ℝ] ℝ) 0 :=
    hr.hasStrictFDerivAt' hr_fd (by simp)
  let σ := hr.localInverse hr_fd (by simp)
  have hσ_sm : ContDiffAt ℝ ∞ σ 0 := by
    rw [← hr0]
    exact hr.to_localInverse hr_fd (by simp)
  have hσ0 : σ 0 = 0 := by
    conv_lhs => rw [← hr0]
    exact hstrict.localInverse_apply_image
  have hR_inv : ∀ᶠ t in 𝓝 (0 : ℝ), r (σ t) = t := by
    rw [← hr0]; exact hstrict.eventually_right_inverse
  have hvan : ∀ n, V3.VanishThrough (fun t => (g ∘ r) t - (f ∘ r) t) 0 n := by
    intro n j _
    have hgr : ContDiffAt ℝ ∞ (g ∘ r) 0 := (hr0.symm ▸ hg).comp 0 hr
    have hfr : ContDiffAt ℝ ∞ (f ∘ r) 0 := (hr0.symm ▸ hf).comp 0 hr
    have hsub := iteratedFDeriv_sub_at j (hgr.of_le (by simp : (j : ℕ∞ω) ≤ ∞))
      (hfr.of_le (by simp : (j : ℕ∞ω) ≤ ∞))
    change iteratedFDeriv ℝ j (g ∘ r - f ∘ r) 0 = 0
    rw [hsub, sub_eq_zero]
    refine ContinuousMultilinearMap.ext fun v => ?_
    rw [iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod,
      iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod, hcomp j]
  intro m
  have hcomp_σ : V3.VanishThrough ((fun t => (g ∘ r) t - (f ∘ r) t) ∘ σ) 0 m := by
    have hgr : ContDiffAt ℝ ∞ (g ∘ r) 0 := (hr0.symm ▸ hg).comp 0 hr
    have hfr : ContDiffAt ℝ ∞ (f ∘ r) 0 := (hr0.symm ▸ hf).comp 0 hr
    have hdiff_sm : ContDiffAt ℝ ∞ (fun t => (g ∘ r) t - (f ∘ r) t) (σ 0) := by
      rw [hσ0]; exact hgr.sub hfr
    exact (hσ0 ▸ hvan m).comp hdiff_sm hσ_sm
  have hev : ((fun t => (g ∘ r) t - (f ∘ r) t) ∘ σ) =ᶠ[𝓝 0] (g - f) :=
    hR_inv.mono fun t ht => by simp [ht]
  have hzero : iteratedFDeriv ℝ m (g - f) 0 = 0 := by
    rw [← iteratedFDeriv_eq_of_eventuallyEq hev]
    exact hcomp_σ m le_rfl
  have hsub_gf := iteratedFDeriv_sub_at m (hg.of_le (by simp : (m : ℕ∞ω) ≤ ∞))
    (hf.of_le (by simp : (m : ℕ∞ω) ≤ ∞))
  have hfeq : iteratedFDeriv ℝ m g 0 = iteratedFDeriv ℝ m f 0 :=
    sub_eq_zero.mp (hsub_gf.symm.trans hzero)
  simp only [iteratedDeriv_eq_iteratedFDeriv, hfeq]

/-- Given a 1D real-analytic curve `y : ℝ → Inputs` matching `Sheet.track X b f r` to all orders
at `0`, where `r i 0 = 0` and `deriv (r i) 0 ≠ 0`, extract real-analytic arc germs `g : Arcs`
matching `f` to all orders at `0`. -/
theorem extract_analytic_arcs {X : Idx → P} {b : Axis} {f : Arcs} {r : Idx → ℝ → ℝ}
    {y : ℝ → Inputs}
    (hf : ∀ i, ContDiffAt ℝ ∞ (f i) 0)
    (hr : ∀ i, ContDiffAt ℝ ∞ (r i) 0)
    (hr0 : ∀ i, r i 0 = 0)
    (hdr : ∀ i, deriv (r i) 0 ≠ 0)
    (hy_an : AnalyticAt ℝ y 0)
    (hy_jet : ∀ m : ℕ, iteratedDeriv m y 0 = iteratedDeriv m (Sheet.track X b f r) 0) :
    ∃ g : Arcs, (∀ i, AnalyticAt ℝ (g i) 0) ∧ ∀ j, SameJet f g j := by
  let pos_an (i : Idx) (t : ℝ) : P :=
    !₂[y t (Sheet.slot (i, Sum.inl 0)), y t (Sheet.slot (i, Sum.inl 1))]
  let r_an (i : Idx) (t : ℝ) : ℝ := param (X i) (b i) (pos_an i t)
  let val_an (i : Idx) (t : ℝ) : ℝ := param (X i) (!(b i)) (pos_an i t)
  have hlin_param : ∀ (i : Idx) (k : Bool),
      ∃ L : Inputs →L[ℝ] ℝ, ∀ (z : Inputs),
        param (X i) k !₂[z (Sheet.slot (i, Sum.inl 0)), z (Sheet.slot (i, Sum.inl 1))] =
          L z - param 0 k (X i) := by
    intro i k
    cases k with
    | false =>
      refine ⟨ContinuousLinearMap.proj (Sheet.slot (i, Sum.inl 0)), fun z => ?_⟩
      simp [param, axisMap]
    | true =>
      refine ⟨ContinuousLinearMap.proj (Sheet.slot (i, Sum.inl 1)), fun z => ?_⟩
      simp [param, axisMap]
  have htrack_sm : ContDiffAt ℝ ∞ (Sheet.track X b f r) 0 := by
    refine contDiffAt_pi.mpr fun j => ?_
    obtain ⟨⟨i', c⟩, rfl⟩ := Sheet.slot.surjective j
    cases c with
    | inl coord =>
      have harc : ContDiffAt ℝ ∞ (arc (X i') (b i') (f i')) (r i' 0) := by
        rw [hr0 i']
        exact contDiffAt_const.add ((contDiffAt_id.smul contDiffAt_const).add
          ((hf i').smul contDiffAt_const))
      have hcomp : ContDiffAt ℝ ∞ (fun t => arc (X i') (b i') (f i') (r i' t)) 0 :=
        harc.comp 0 (hr i')
      exact ((EuclideanSpace.proj coord : P →L[ℝ] ℝ).contDiff.contDiffAt.comp 0 hcomp).congr_of_eventuallyEq
        (Eventually.of_forall fun t => by simp [Sheet.track])
    | inr deg =>
      have hjet : ContDiffAt ℝ ∞ (iteratedDeriv (deg.val + 1) (f i')) (r i' 0) := by
        rw [hr0 i']
        exact jet_smooth (hf i') (deg.val + 1)
      exact (hjet.comp 0 (hr i')).congr_of_eventuallyEq
        (Eventually.of_forall fun t => by simp [Sheet.track])
  have hcomp_an : ∀ (i : Idx) (k : Bool),
      AnalyticAt ℝ (fun t => param (X i) k (pos_an i t)) 0 ∧
      ∀ m : ℕ, iteratedDeriv m (fun t => param (X i) k (pos_an i t)) 0 =
        iteratedDeriv m (fun t => param (X i) k (arc (X i) (b i) (f i) (r i t))) 0 := by
    intro i k
    obtain ⟨L, hL⟩ := hlin_param i k
    have hfun1 : (fun t => param (X i) k (pos_an i t)) = fun t => L (y t) - param 0 k (X i) :=
      funext fun t => hL (y t)
    have hfun2 : (fun t => param (X i) k (arc (X i) (b i) (f i) (r i t))) =
        fun t => L (Sheet.track X b f r t) - param 0 k (X i) := by
      funext t
      have hpos : !₂[Sheet.track X b f r t (Sheet.slot (i, Sum.inl 0)),
          Sheet.track X b f r t (Sheet.slot (i, Sum.inl 1))] = arc (X i) (b i) (f i) (r i t) := by
        ext c; fin_cases c <;> simp [Sheet.track]
      rw [← hpos, hL]
    refine ⟨?_, ?_⟩
    · rw [hfun1]; exact ((L.analyticAt _).comp hy_an).sub analyticAt_const
    · intro m
      rw [hfun1, hfun2]
      cases m with
      | zero =>
        simp only [iteratedDeriv_zero]
        have h0 := hy_jet 0
        simp only [iteratedDeriv_zero] at h0
        rw [h0]
      | succ n =>
        rw [iteratedDeriv_sub_const_succ, iteratedDeriv_sub_const_succ]
        change iteratedDeriv (n + 1) (L ∘ y) 0 = iteratedDeriv (n + 1) (L ∘ Sheet.track X b f r) 0
        rw [clm_iteratedDeriv_comp L hy_an.contDiffAt, clm_iteratedDeriv_comp L htrack_sm, hy_jet (n + 1)]
  have hex : ∀ i : Idx, ∃ gi : ℝ → ℝ, AnalyticAt ℝ gi 0 ∧
      ∀ m : ℕ, iteratedDeriv m (f i) 0 = iteratedDeriv m gi 0 := by
    intro i
    have ⟨hr_an, hr_jet⟩ := hcomp_an i (b i)
    have ⟨hv_an, hv_jet⟩ := hcomp_an i (!(b i))
    have hr_an' : AnalyticAt ℝ (r_an i) 0 := hr_an
    have hv_an' : AnalyticAt ℝ (val_an i) 0 := hv_an
    have hr_sm' : ContDiffAt ℝ ∞ (r_an i) 0 := hr_an'.contDiffAt
    have hr_eq : (fun t => param (X i) (b i) (arc (X i) (b i) (f i) (r i t))) = r i :=
      funext fun t => (arc_axes (X i) (b i) (f i) (r i t)).1
    have hv_eq : (fun t => param (X i) (!(b i)) (arc (X i) (b i) (f i) (r i t))) = f i ∘ r i :=
      funext fun t => (arc_axes (X i) (b i) (f i) (r i t)).2
    rw [hr_eq] at hr_jet
    rw [hv_eq] at hv_jet
    have hr_jet' : ∀ m, iteratedDeriv m (r_an i) 0 = iteratedDeriv m (r i) 0 := hr_jet
    have hv_jet' : ∀ m, iteratedDeriv m (val_an i) 0 = iteratedDeriv m (f i ∘ r i) 0 := hv_jet
    have hr_an0 : r_an i 0 = 0 := by
      have h0 := hr_jet' 0; simp only [iteratedDeriv_zero] at h0; rw [h0, hr0 i]
    have hdr_an : deriv (r_an i) 0 ≠ 0 := by
      have h1 := hr_jet' 1; simp only [iteratedDeriv_one] at h1; rw [h1]; exact hdr i
    let e : ℝ ≃L[ℝ] ℝ := ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 (deriv (r_an i) 0) hdr_an)
    have hfd : HasFDerivAt (r_an i) (e : ℝ →L[ℝ] ℝ) 0 := by
      have h1 := hr_an'.differentiableAt.hasDerivAt.hasFDerivAt
      convert h1 using 1
      refine ContinuousLinearMap.ext fun x => ?_
      simp [e, smul_eq_mul]
    have hst : HasStrictFDerivAt (r_an i) (e : ℝ →L[ℝ] ℝ) 0 := hfd.fderiv ▸ hr_an'.hasStrictFDerivAt
    let R := hst.toOpenPartialHomeomorph (r_an i)
    have h0_src : (0 : ℝ) ∈ R.source := hst.mem_toOpenPartialHomeomorph_source
    obtain ⟨p, hp⟩ := hr_an'
    have hinv_an : AnalyticAt ℝ R.symm 0 := by
      have hR0 : R 0 = 0 := hr_an0
      rw [← hR0]
      apply (R.hasFPowerSeriesAt_symm h0_src hp (i := e) _).analyticAt
      exact (continuousMultilinearCurryFin1 ℝ ℝ ℝ).eq_symm_apply.mpr (hp.hasFDerivAt.unique hfd)
    have hinv0 : R.symm 0 = 0 := by
      have hR0 : R 0 = 0 := hr_an0
      conv_lhs => rw [← hR0]
      exact R.left_inv h0_src
    let gi : ℝ → ℝ := val_an i ∘ R.symm
    have hgi_an : AnalyticAt ℝ gi 0 := (hinv0.symm ▸ hv_an').comp hinv_an
    refine ⟨gi, hgi_an, ?_⟩
    have hgi_comp : gi ∘ r_an i =ᶠ[𝓝 0] val_an i := by
      filter_upwards [R.open_source.eventually_mem h0_src] with t ht
      change val_an i (R.symm (R t)) = val_an i t
      rw [R.left_inv ht]
    have hfi_comp_eq : ∀ m : ℕ, iteratedDeriv m (f i ∘ r_an i) 0 = iteratedDeriv m (f i ∘ r i) 0 := by
      intro m
      have hvan_r : V3.VanishThrough (fun t => r_an i t - r i t) 0 m := by
        intro j _
        have hsub := iteratedFDeriv_sub_at j (hr_sm'.of_le (by simp : (j : ℕ∞ω) ≤ ∞))
          ((hr i).of_le (by simp : (j : ℕ∞ω) ≤ ∞))
        change iteratedFDeriv ℝ j (r_an i - r i) 0 = 0
        rw [hsub, sub_eq_zero]
        refine ContinuousMultilinearMap.ext fun v => ?_
        rw [iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod,
          iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod, hr_jet' j]
      have hpost := hvan_r.postcomp hr_sm' (hr i) ((hr0 i).symm ▸ hf i)
      have h0f : iteratedFDeriv ℝ m (f i ∘ r_an i - f i ∘ r i) 0 = 0 := hpost m le_rfl
      have hsub := iteratedFDeriv_sub_at m
        (((hr_an0.symm ▸ hf i).comp 0 hr_sm').of_le (by simp : (m : ℕ∞ω) ≤ ∞))
        ((((hr0 i).symm ▸ hf i).comp 0 (hr i)).of_le (by simp : (m : ℕ∞ω) ≤ ∞))
      have hfeq := sub_eq_zero.mp (hsub.symm.trans h0f)
      simp only [iteratedDeriv_eq_iteratedFDeriv, hfeq]
    have hcomp_all : ∀ m : ℕ, iteratedDeriv m (gi ∘ r_an i) 0 = iteratedDeriv m (f i ∘ r_an i) 0 := by
      intro m
      rw [(hgi_comp.iteratedDeriv m).eq_of_nhds, hv_jet' m, hfi_comp_eq m]
    intro m
    exact (iteratedDeriv_eq_of_comp_eq hgi_an.contDiffAt (hf i) hr_sm' hr_an0 hdr_an hcomp_all m).symm
  choose g hg_an hg_jet using hex
  exact ⟨g, hg_an, fun j i k _ => hg_jet i k⟩

end Helpers

section Main

/-- Continuous linear equivalence between `Parameters 2` (`Fin 2 → ℝ`) and `P` (`EuclideanSpace ℝ (Fin 2)`). -/
def paramToPlane : Parameters 2 ≃L[ℝ] P :=
  (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm.toContinuousLinearEquiv

/-- At every density point of periodic triangles that is independent, the 6 local contact graph
Taylor series converge to real-analytic germs. -/
theorem nonconvergent_null {F : Gauge 2} {Ω : Set P}
    (hF : SmoothNorm F) (hΩ : Domain Ω) (_hp : Positive Ω) :
    CollisionNull F Ω {s ∈ triangles F Ω | Independent F Ω s ∧ ¬ ConvergentTaylorPoint F Ω s} := by
  let Bad : Set (State 2) :=
    {s ∈ triangles F Ω | Independent F Ω s ∧ ¬ ConvergentTaylorPoint F Ω s}
  by_contra hnot_null
  -- Step 1: obtain a chart `(D, φ)` (domain `Parameters 2 = Fin 2 → ℝ`) and a density point `x₀ ∈ D ∩ φ ⁻¹' Bad`.
  obtain ⟨D, φ, hC, x₀, ⟨hx₀D, hx₀Bad⟩, hdens_chart⟩ :=
    exists_chart_density_point (d := 2) (by decide) hnot_null
  let s : State 2 := φ x₀
  have hs_tri : s ∈ triangles F Ω := hx₀Bad.1
  have hs_ind : Independent F Ω s := hx₀Bad.2.1
  have hs_nc : ¬ ConvergentTaylorPoint F Ω s := hx₀Bad.2.2
  obtain ⟨b, f, hg⟩ := localGraphs_of_triangle hF hΩ hs_tri
  obtain ⟨S, hfc, hsep⟩ := hs_ind b f hg
  -- Step 2: transport Lebesgue density point from `x₀ ∈ D` to `0` in `Parameters 2` via `paramToPlane`!
  let E_S : Set (Parameters 2) := {x : Parameters 2 | S (paramToPlane x) ∈ triangles F Ω}
  have hdens_0 : IsDensityPoint (volume : Measure (Parameters 2)) E_S 0 := by
    let T := readPair (atContact F Ω s) b F
    let τ : Parameters 2 → Parameters 2 := fun z => paramToPlane.symm (T (φ (x₀ + z)))
    have hτ0 : τ 0 = 0 := by
      simp [τ, T, s, readPair, atContact, param]
    have hφ_ev : ∀ᶠ z in 𝓝 (0 : Parameters 2), x₀ + z ∈ D ∧
        ContDiffAt ℝ ∞ (fun w : Parameters 2 => φ (x₀ + w)) z := by
      have ht : Tendsto (fun z : Parameters 2 => x₀ + z) (𝓝 0) (𝓝 x₀) := by
        simpa using ((continuous_const_add x₀).continuousAt (x := (0 : Parameters 2))).tendsto
      filter_upwards [ht.eventually (hC.1.mem_nhds hx₀D)] with z hz
      exact ⟨hz, (hC.2.2 _ hz).1.comp z (contDiffAt_const.add contDiffAt_id)⟩
    have hτ_sm : ∀ᶠ z in 𝓝 (0 : Parameters 2), ContDiffAt ℝ ∞ τ z :=
      hφ_ev.mono fun z ⟨hzD, hz_sm⟩ =>
        (paramToPlane.symm.contDiff.contDiffAt (x := T (φ (x₀ + z)))).comp (g := paramToPlane.symm) z ((read_smooth (atContact F Ω s) b hF (hC.2.1 hzD)).comp (g := T) z hz_sm)
    have hSτ : ∀ᶠ z in 𝓝 (0 : Parameters 2), S (paramToPlane (τ z)) = φ (x₀ + z) := by
      have hφ_cont : Tendsto (fun z : Parameters 2 => φ (x₀ + z)) (𝓝 0) (𝓝 s) := by
        simpa [s] using hφ_ev.self_of_nhds.2.continuousAt.tendsto
      filter_upwards [hφ_ev, hφ_cont.eventually (hfc.inverse hg)] with z ⟨hzD, _⟩ hinv
      simpa [τ] using hinv (hC.2.1 hzD)
    have hτ_inj : Injective (fderiv ℝ τ 0) := by
      intro v₁ v₂ hv
      have hSp_sm : ContDiffAt ℝ ∞ (S ∘ paramToPlane) (τ 0) := by
        rw [hτ0]; exact (show ContDiffAt ℝ ∞ S (paramToPlane 0) by simpa using hfc.smooth).comp 0
          paramToPlane.contDiff.contDiffAt
      have h1 : fderiv ℝ ((S ∘ paramToPlane) ∘ τ) 0 v₁ = fderiv ℝ ((S ∘ paramToPlane) ∘ τ) 0 v₂ := by
        have hcomp := fderiv_comp (0 : Parameters 2) (hSp_sm.differentiableAt (by simp))
          (hτ_sm.self_of_nhds.differentiableAt (by simp))
        simp only [hcomp, ContinuousLinearMap.comp_apply, hv]
      have h2 : fderiv ℝ (fun z : Parameters 2 => φ (x₀ + z)) 0 v₁ =
          fderiv ℝ (fun z : Parameters 2 => φ (x₀ + z)) 0 v₂ := by
        rw [← Filter.EventuallyEq.fderiv_eq hSτ]; exact h1
      have hchain : HasFDerivAt (fun z : Parameters 2 => φ (x₀ + z)) (fderiv ℝ φ x₀) 0 := by
        have hφ0 : HasFDerivAt φ (fderiv ℝ φ x₀) (x₀ + (0 : Parameters 2)) := by
          simpa using ((hC.2.2 x₀ hx₀D).1.differentiableAt (by simp)).hasFDerivAt
        have haff : HasFDerivAt (fun z : Parameters 2 => x₀ + z) (ContinuousLinearMap.id ℝ (Parameters 2)) 0 :=
          (hasFDerivAt_id (0 : Parameters 2)).const_add x₀
        have hc := hφ0.comp 0 haff
        simpa [Function.comp_def] using hc
      rw [hchain.fderiv] at h2
      exact (hC.2.2 x₀ hx₀D).2 h2
    let eτ : Parameters 2 ≃L[ℝ] Parameters 2 :=
      (LinearEquiv.ofInjectiveEndo (fderiv ℝ τ 0).toLinearMap hτ_inj).toContinuousLinearEquiv
    have hτ_fd : HasFDerivAt τ (eτ : Parameters 2 →L[ℝ] Parameters 2) 0 :=
      (hτ_sm.self_of_nhds.differentiableAt (by simp)).hasFDerivAt
    have hstrict := hτ_sm.self_of_nhds.hasStrictFDerivAt' hτ_fd (by simp)
    let σ := hτ_sm.self_of_nhds.localInverse hτ_fd (by simp)
    have hσ0 : σ 0 = 0 := by
      conv_lhs => rw [← hτ0]
      exact hstrict.localInverse_apply_image
    have hσ_sm : ∀ᶠ x in 𝓝 (0 : Parameters 2), ContDiffAt ℝ (1 : ℕ∞ω) σ x := by
      have h_inf : ContDiffAt ℝ ∞ σ 0 := by
        rw [← hτ0]; exact hτ_sm.self_of_nhds.to_localInverse hτ_fd (by simp)
      exact (h_inf.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).eventually (by simp)
    have hσ_fd : HasFDerivAt σ (eτ.symm : Parameters 2 →L[ℝ] Parameters 2) 0 := by
      rw [← hτ0]; exact hstrict.to_localInverse.hasFDerivAt
    have hdens_A : IsDensityPoint (volume : Measure (Parameters 2))
        {z : Parameters 2 | x₀ + z ∈ D ∩ φ ⁻¹' Bad} 0 := hdens_chart.translate
    have hdens_σ : IsDensityPoint (volume : Measure (Parameters 2))
        (σ ⁻¹' {z : Parameters 2 | x₀ + z ∈ D ∩ φ ⁻¹' Bad}) 0 :=
      hdens_A.comp_local_diffeo hσ0 hσ_sm hσ_fd
    refine hdens_σ.mono_eventually ?_
    have hR_inv : ∀ᶠ x in 𝓝 (0 : Parameters 2), τ (σ x) = x := by
      rw [← hτ0]; exact hstrict.eventually_right_inverse
    have hσ_cont : Tendsto σ (𝓝 0) (𝓝 0) := by
      simpa [hσ0] using hσ_fd.continuousAt.tendsto
    filter_upwards [hR_inv, hσ_cont.eventually hSτ] with x hx_inv hx_Sτ hx_mem
    change S (paramToPlane x) ∈ triangles F Ω
    rw [← hx_inv, hx_Sτ]
    exact hx_mem.2.1
  -- Step 3: restrict to `E_dense := {x ∈ E_S | IsDensityPoint volume E_S x}` (still has density 1 at `0`!).
  let E_dense : Set (Parameters 2) := {x ∈ E_S | IsDensityPoint (volume : Measure (Parameters 2)) E_S x}
  have hdens_Ed : IsDensityPoint (volume : Measure (Parameters 2)) E_dense 0 := by
    have hnull : volume (E_S \ E_dense) = 0 := by
      have heq : E_S \ E_dense = E_S \ {x | IsDensityPoint (volume : Measure (Parameters 2)) E_S x} := by
        ext x; simp [E_dense]
      rw [heq]; exact measure_diff_density_eq_zero volume E_S
    have hsub : E_S \ (E_S \ E_dense) = E_dense := by
      ext x; simp [E_dense]
    rw [← hsub]
    exact hdens_0.diff_null hnull
  -- Step 4: pick `v : P` with `∀ i : Idx, rate u i v ≠ 0`.
  let u : Surface := parameters F Ω s b S
  have hu_reg : RegularSurface f u := hfc.regular hg
  have hrate_ne : ∀ i : Idx, rate u i ≠ 0 := by
    intro i h0
    have hne : i ≠ (i.1, !i.2) := by intro e; simpa using congrArg Prod.snd e
    obtain ⟨w, -, hw⟩ := hsep hne
    exact hw (by change rate u i w = 0; rw [h0]; rfl)
  obtain ⟨v, hv⟩ := exists_vec_ne_zero (fun i => rate u i) hrate_ne
  let v₀ : Parameters 2 := paramToPlane.symm v
  have hv₀_eq : paramToPlane v₀ = v := paramToPlane.apply_symm_apply v
  -- Step 5: define `Z : P → Inputs`, `Z₀ : Parameters 2 → Inputs := Z ∘ paramToPlane`.
  let X := atContact F Ω s
  let Z : P → Inputs := fun x j =>
    let p := Sheet.slot.symm j
    Sum.elim (fun k => arc (X p.1) (b p.1) (f p.1) (u p.1 x) k)
      (fun k => iteratedDeriv (k.val + 1) (f p.1) (u p.1 x)) p.2
  have hZ_sm0 : ContDiffAt ℝ ∞ Z 0 := by
    refine contDiffAt_pi.mpr fun j => ?_
    obtain ⟨⟨i, c⟩, rfl⟩ := Sheet.slot.surjective j
    have hux : ContDiffAt ℝ ∞ (u i) 0 := hu_reg.smooth i
    have hfx : ContDiffAt ℝ ∞ (f i) (u i 0) := by
      rw [hu_reg.base i]; exact (hg i).2.2.1.self_of_nhds
    cases c with
    | inl coord =>
      have harc : ContDiffAt ℝ ∞ (arc (X i) (b i) (f i)) (u i 0) :=
        contDiffAt_const.add ((contDiffAt_id.smul contDiffAt_const).add (hfx.smul contDiffAt_const))
      have hcomp : ContDiffAt ℝ ∞ (fun y => arc (X i) (b i) (f i) (u i y)) 0 := harc.comp 0 hux
      exact ((EuclideanSpace.proj coord : P →L[ℝ] ℝ).contDiff.contDiffAt.comp 0 hcomp).congr_of_eventuallyEq
        (Eventually.of_forall fun y => by simp [Z])
    | inr deg =>
      have hjet : ContDiffAt ℝ ∞ (iteratedDeriv (deg.val + 1) (f i)) (u i 0) :=
        jet_smooth hfx (deg.val + 1)
      exact (hjet.comp 0 hux).congr_of_eventuallyEq (Eventually.of_forall fun y => by simp [Z])
  have hZ_c1 : ∀ᶠ x in 𝓝 (0 : P), DifferentiableAt ℝ Z x :=
    ((hZ_sm0.of_le (show (1 : ℕ∞ω) ≤ ∞ by simp)).eventually (by simp)).mono
      fun _ h => h.differentiableAt (by simp)
  let a₀ : Sheet b := ⟨X, f, u, fun i => (hg i).2.1, hfc.sheet hg hsep⟩
  have ha₀_data : a₀.data = Z 0 := by
    funext j
    obtain ⟨⟨i, c⟩, rfl⟩ := Sheet.slot.surjective j
    cases c with
    | inl coord => simp [a₀, Z, Sheet.data, hu_reg.base i, arc, (hg i).2.1]
    | inr deg => simp [a₀, Z, Sheet.data, hu_reg.base i]
  obtain ⟨K, hK_om, hK_eq⟩ := a₀.field v
  rw [ha₀_data] at hK_om hK_eq
  have hK_an : AnalyticAt ℝ K (Z 0) := hK_om.analyticAt
  have hK_sm : ContDiffAt ℝ ∞ K (Z 0) := hK_om.of_le (by simp)
  -- Show `∀ᶠ q in 𝓝 (0 : Parameters 2), q ∈ E_dense → fderiv ℝ (Z ∘ paramToPlane) q v₀ = K (Z (paramToPlane q))`!
  let Z₀ : Parameters 2 → Inputs := Z ∘ paramToPlane
  have hZ₀_sm0 : ContDiffAt ℝ ∞ Z₀ 0 :=
    (show ContDiffAt ℝ ∞ Z (paramToPlane 0) by simpa using hZ_sm0).comp 0 paramToPlane.contDiff.contDiffAt
  have hZ₀_diff : ∀ᶠ q in 𝓝 (0 : Parameters 2), DifferentiableAt ℝ Z₀ q :=
    ((hZ₀_sm0.of_le (show (1 : ℕ∞ω) ≤ ∞ by simp)).eventually (by simp)).mono
      fun _ h => h.differentiableAt (by simp)
  have hnear_ode : ∀ᶠ q in 𝓝 (0 : Parameters 2), q ∈ E_dense → fderiv ℝ Z₀ q v₀ = K (Z₀ q) := by
    have hZ_cont : Tendsto Z (𝓝 0) (𝓝 (Z 0)) := hZ_sm0.continuousAt.tendsto
    have hu_diff : ∀ᶠ x in 𝓝 (0 : P), ∀ i, DifferentiableAt ℝ (u i) x :=
      eventually_all.mpr fun i =>
        (((hu_reg.smooth i).of_le (show (1 : ℕ∞ω) ≤ ∞ by simp)).eventually (by simp)).mono
          fun _ hh => hh.differentiableAt (by simp)
    have hS_cont : ∀ᶠ x in 𝓝 (0 : P), ContinuousAt S x :=
      ((hfc.smooth.of_le (show (0 : ℕ∞ω) ≤ ∞ by simp)).eventually (by simp)).mono
        fun _ hh => hh.continuousAt
    have hrec_all : ∀ᶠ x in 𝓝 (0 : P), ∀ i,
        (atContact F Ω (S x) i ∈ oval F Ω i.2 →
          GraphAt (oval F Ω i.2) (atContact F Ω (S x) i) (b i) (recenter (f i) (u i x))) ∧
        arc (X i) (b i) (f i) (u i x) = atContact F Ω (S x) i ∧
        ContDiffAt ℝ ∞ (f i) (u i x) := by
      apply eventually_all.mpr; intro i
      have ht : Tendsto (fun y => atContact F Ω (S y) i) (𝓝 0) (𝓝 (X i)) :=
        (hfc.smooth_contact i).continuousAt.tendsto.mono_right (by rw [hfc.base])
      filter_upwards [ht.eventually (hg i).recenter_near, hfc.param_near i, hfc.local_arc hg i] with x hx hpar hloc
      refine ⟨fun hmem => ?_, ?_, ?_⟩
      · change GraphAt _ _ _ (recenter (f i) (parameters F Ω s b S i x))
        rw [hpar]; exact hx hmem
      · change arc (X i) (b i) (f i) (parameters F Ω s b S i x) = _
        rw [hpar]; exact hloc.atPoint
      · change ContDiffAt ℝ ∞ (f i) (parameters F Ω s b S i x)
        rw [hpar]; exact hloc.smooth
    have ht_p : Tendsto (paramToPlane : Parameters 2 → P) (𝓝 0) (𝓝 0) := by
      simpa using (paramToPlane.continuous.continuousAt (x := (0 : Parameters 2))).tendsto
    have hsep_ev : ∀ᶠ x in 𝓝 (0 : P), SeparateRates u x :=
      SeparateRates.near (show SeparateRates u 0 from hsep) hu_reg.smooth
    filter_upwards [ht_p.eventually (hZ_c1.and (hZ_cont.eventually hK_eq) |>.and
      (hu_diff.and hS_cont |>.and (hrec_all.and ((eventually_eventually_nhds.mpr hfc.read).and
        hsep_ev)))), hZ₀_diff] with
      q ⟨⟨_, hxK⟩, ⟨hxu_diff, hxS_cont⟩, ⟨hxrec, hxread, hxsep⟩⟩ hqZ₀_diff hqEd
    let x : P := paramToPlane q
    have hx_tri : S x ∈ triangles F Ω := hqEd.1
    have hq_dens : IsDensityPoint (volume : Measure (Parameters 2)) E_S q := hqEd.2
    have hgx : LocalGraphs F Ω (S x) b (fun i => recenter (f i) (u i x)) := fun i =>
      (hxrec i).1 (phasePoint_mem hF (regular_step hx_tri i.1.isLt).1 _)
    have hread_x := OpenSheet.read_shift hxread
    have hSm_x : ContDiffAt ℝ ∞ (translated S x) 0 := by
      have hm : Tendsto (fun y => x + y) (𝓝 0) (𝓝 x) := by
        simpa using ((continuous_const_add x).continuousAt (x := (0 : P))).tendsto
      have ha : Tendsto (translated S x) (𝓝 0) (𝓝 (S x)) := hxS_cont.tendsto.comp hm
      obtain ⟨W, hw, he⟩ := read_inverse hF hxread.self_of_nhds.1 hgx
      apply hw.congr_of_eventuallyEq
      filter_upwards [hread_x, ha.eventually he] with y hy hy'
      have hh := hy' hy.1
      rwa [hy.2, eq_comm] at hh
    have hflat_x : ∀ n, V3.VanishThrough (fun y => (billiard F Ω)^[3] (translated S x y) -
        translated S x y) 0 n := by
      obtain ⟨B, hB_sm, -, hB_eq⟩ := iterate_billiard_smooth_near hF hΩ hx_tri 3 le_rfl
      have htr_cont : Tendsto (translated S x) (𝓝 0) (𝓝 (S x)) := by
        simpa [translated] using hSm_x.continuousAt.tendsto
      have hB_comp : ContDiffAt ℝ ∞ (fun y => (billiard F Ω)^[3] (translated S x y) - translated S x y) 0 := by
        have h1 : ContDiffAt ℝ ∞ (fun y => B (translated S x y) - translated S x y) 0 :=
          ((show ContDiffAt ℝ ∞ B (translated S x 0) by simpa [translated] using hB_sm.self_of_nhds).comp 0 hSm_x).sub hSm_x
        refine h1.congr_of_eventuallyEq ?_
        filter_upwards [hread_x, htr_cont.eventually hB_eq] with y hy hyB
        rw [(hyB hy.1).1]
      have hB_param : ContDiffAt ℝ ∞ (fun w : Parameters 2 =>
          (billiard F Ω)^[3] (translated S x (paramToPlane w)) - translated S x (paramToPlane w)) 0 :=
        (show ContDiffAt ℝ ∞ (fun y => (billiard F Ω)^[3] (translated S x y) - translated S x y) (paramToPlane 0) by
          simpa using hB_comp).comp 0 paramToPlane.contDiff.contDiffAt
      have hdens_tr : IsDensityPoint (volume : Measure (Parameters 2))
          {w : Parameters 2 | translated S x (paramToPlane w) ∈ triangles F Ω} 0 := by
        have h := hq_dens.translate
        have heq : {w : Parameters 2 | q + w ∈ E_S} =
            {w : Parameters 2 | translated S x (paramToPlane w) ∈ triangles F Ω} := by
          ext w; simp [E_S, translated, x, map_add]
        rwa [← heq]
      intro n j _
      have hvan_p : V3.VanishThrough (fun w : Parameters 2 =>
          (billiard F Ω)^[3] (translated S x (paramToPlane w)) - translated S x (paramToPlane w)) (paramToPlane.symm 0) j := by
        intro k _
        simpa using hdens_tr.iteratedFDeriv_eq_zero hB_param
          (Eventually.of_forall fun w hw => sub_eq_zero.mpr hw.2.1) k
      have hB_param' : ContDiffAt ℝ ∞ (fun w : Parameters 2 =>
          (billiard F Ω)^[3] (translated S x (paramToPlane w)) - translated S x (paramToPlane w)) (paramToPlane.symm 0) := by
        simpa using hB_param
      have hcomp := hvan_p.comp hB_param' paramToPlane.symm.contDiff.contDiffAt
      have hev : ((fun w : Parameters 2 => (billiard F Ω)^[3] (translated S x (paramToPlane w)) -
          translated S x (paramToPlane w)) ∘ paramToPlane.symm) =ᶠ[𝓝 0]
          (fun y : P => (billiard F Ω)^[3] (translated S x y) - translated S x y) :=
        Eventually.of_forall fun y => by simp
      rw [← iteratedFDeriv_eq_of_eventuallyEq hev]
      exact hcomp j le_rfl
    have hfc_x : FlatChart F Ω (S x) b (translated S x) :=
      ⟨hF, hΩ, hx_tri, by simp [translated], hSm_x, hread_x, hflat_x⟩
    have hsep_x : Pairwise fun i j => ∃ w,
        rate (parameters F Ω (S x) b (translated S x)) j w = 0 ∧
        rate (parameters F Ω (S x) b (translated S x)) i w ≠ 0 := by
      intro i j hij
      rw [shifted_rate _ _ s _ _ _ j (hxu_diff j), shifted_rate _ _ s _ _ _ i (hxu_diff i)]
      exact hxsep hij
    let a_x : Sheet b := ⟨atContact F Ω (S x), fun i => recenter (f i) (u i x),
      parameters F Ω (S x) b (translated S x), fun i => (hgx i).2.1, hfc_x.sheet hgx hsep_x⟩
    let r_x : Idx → ℝ → ℝ := fun i t => u i (x + t • v)
    have hmov : Sheet.Moving X f r_x v 0 a_x := by
      refine ⟨fun i => ?_, fun i => ?_, fun i => ?_, fun i => ?_⟩
      · simpa [a_x, r_x] using (hxrec i).2.1.symm
      · simp [a_x, r_x]
      · simpa [r_x] using (hxrec i).2.2
      · change HasDerivAt (fun t : ℝ => u i (x + t • v))
          (rate (parameters F Ω (S x) b (translated S x)) i v) 0
        rw [shifted_rate _ _ s _ _ _ i (hxu_diff i)]
        have hlin : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
          simpa using (hasDerivAt_const (0 : ℝ) x).fun_add ((hasDerivAt_id' (0 : ℝ)).smul_const v)
        have hfd : HasFDerivAt (u i) (fderiv ℝ (u i) x) (x + (0 : ℝ) • v) := by
          simpa using (hxu_diff i).hasFDerivAt
        exact hfd.comp_hasDerivAt 0 hlin
    have ha_val : a_x.data = Z x := by
      refine hmov.value.trans ?_
      funext j
      simp [Z, Sheet.track, r_x]
    have hZ_der1 : HasDerivAt (fun t : ℝ => Z (x + t • v)) (Sheet.motion v a_x) 0 := by
      have h1 := hmov.derivative
      convert h1 using 1
      funext t j; rfl
    have hZ_der2 : HasDerivAt (fun t : ℝ => Z (x + t • v)) (fderiv ℝ Z₀ q v₀) 0 := by
      have hlin : HasDerivAt (fun t : ℝ => q + t • v₀) v₀ 0 := by
        simpa using (hasDerivAt_const (0 : ℝ) q).fun_add ((hasDerivAt_id' (0 : ℝ)).smul_const v₀)
      have hfd : HasFDerivAt Z₀ (fderiv ℝ Z₀ q) (q + (0 : ℝ) • v₀) := by
        simpa using hqZ₀_diff.hasFDerivAt
      have hcomp := hfd.comp_hasDerivAt 0 hlin
      convert hcomp using 1
      funext t
      simp [Z₀, x, map_add, map_smul, hv₀_eq]
    rw [hZ_der2.unique hZ_der1, ← hxK a_x ha_val]; rfl
  -- Step 6: match ALL derivatives of `q ↦ fderiv Z₀ q v₀` and `K ∘ Z₀` at `0` via `IsDensityPoint.iteratedFDeriv_eq`!
  have hdZ_sm : ContDiffAt ℝ ∞ (fun q : Parameters 2 => fderiv ℝ Z₀ q v₀) 0 :=
    ((ContinuousLinearMap.apply ℝ Inputs v₀).contDiff.contDiffAt.comp 0
      (hZ₀_sm0.fderiv_right (m := ∞) (by simp)))
  have hKZ_sm : ContDiffAt ℝ ∞ (K ∘ Z₀) 0 :=
    (show ContDiffAt ℝ ∞ K (Z₀ 0) by simpa [Z₀] using hK_sm).comp 0 hZ₀_sm0
  have hjet_eq_P : ∀ m : ℕ, iteratedFDeriv ℝ m (fun q : Parameters 2 => fderiv ℝ Z₀ q v₀) 0 =
      iteratedFDeriv ℝ m (K ∘ Z₀) 0 := fun m =>
    (hdens_Ed.iteratedFDeriv_eq hdZ_sm hKZ_sm hnear_ode) m
  -- Step 7: restrict to the line `z(t) := Z₀ (t • v₀) = Z (t • v)` and apply `exists_analytic_ode` + `ode_jet_unique`!
  let line : ℝ → Parameters 2 := fun t => t • v₀
  have hline_sm : ContDiffAt ℝ ∞ line 0 :=
    (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) v₀).contDiff.contDiffAt
  let z : ℝ → Inputs := fun t => Z₀ (line t)
  have hz_sm : ContDiffAt ℝ ∞ z 0 :=
    (show ContDiffAt ℝ ∞ Z₀ (line 0) by simpa [line] using hZ₀_sm0).comp 0 hline_sm
  have hdz_eq : deriv z =ᶠ[𝓝 (0 : ℝ)] fun t => fderiv ℝ Z₀ (line t) v₀ := by
    have ht : Tendsto line (𝓝 0) (𝓝 0) := by
      simpa [line] using hline_sm.continuousAt.tendsto
    filter_upwards [ht.eventually hZ₀_diff] with t htZ
    have hlin : HasDerivAt line v₀ t := by
      simpa [line] using (hasDerivAt_id' t).smul_const v₀
    exact (htZ.hasFDerivAt.comp_hasDerivAt t hlin).deriv
  have hz_ode : ∀ m : ℕ, iteratedDeriv m (deriv z) 0 = iteratedDeriv m (K ∘ z) 0 := by
    intro m
    rw [(hdz_eq.iteratedDeriv m).eq_of_nhds]
    have hvan : V3.VanishThrough (fun q : Parameters 2 => fderiv ℝ Z₀ q v₀ - K (Z₀ q)) 0 m := by
      intro j _
      have hsub := iteratedFDeriv_sub_at j (hdZ_sm.of_le (by simp : (j : ℕ∞ω) ≤ ∞))
        (hKZ_sm.of_le (by simp : (j : ℕ∞ω) ≤ ∞))
      change iteratedFDeriv ℝ j ((fun q => fderiv ℝ Z₀ q v₀) - (K ∘ Z₀)) 0 = 0
      rw [hsub, hjet_eq_P j, sub_self]
    have hcomp := (show V3.VanishThrough (fun q => fderiv ℝ Z₀ q v₀ - K (Z₀ q)) (line 0) m by
      simpa [line] using hvan).comp (by simpa [line] using hdZ_sm.sub hKZ_sm) hline_sm
    have h0f : iteratedFDeriv ℝ m ((fun t => fderiv ℝ Z₀ (line t) v₀) - (K ∘ z)) 0 = 0 := hcomp m le_rfl
    have h1_sm : ContDiffAt ℝ ∞ (fun t => fderiv ℝ Z₀ (line t) v₀) 0 :=
      (show ContDiffAt ℝ ∞ (fun q => fderiv ℝ Z₀ q v₀) (line 0) by simpa [line] using hdZ_sm).comp 0 hline_sm
    have h2_sm : ContDiffAt ℝ ∞ (K ∘ z) 0 :=
      (show ContDiffAt ℝ ∞ K (z 0) by simpa [z, line, Z₀] using hK_sm).comp 0 hz_sm
    have hsub := iteratedFDeriv_sub_at m (h1_sm.of_le (by simp : (m : ℕ∞ω) ≤ ∞))
      (h2_sm.of_le (by simp : (m : ℕ∞ω) ≤ ∞))
    have hfeq := sub_eq_zero.mp (hsub.symm.trans h0f)
    simp only [iteratedDeriv_eq_iteratedFDeriv, hfeq]
  obtain ⟨y, hy0, hy_an, hy_ode⟩ := exists_analytic_ode hK_an
  have hy_jet : ∀ m : ℕ, iteratedDeriv m y 0 = iteratedDeriv m z 0 :=
    ode_jet_unique (hy0.symm ▸ hK_sm) hy_an.contDiffAt hz_sm
      (by simpa [z, line, Z₀] using hy0) hy_ode hz_ode
  -- Step 8: extract real-analytic arc germs `g : Arcs` matching `f` to all orders → contradiction!
  let r : Idx → ℝ → ℝ := fun i t => u i (t • v)
  have hz_eq_track : z = Sheet.track X b f r := by
    funext t j
    simp only [z, Z₀, line, Z, Sheet.track, r, comp_apply, map_smul, hv₀_eq]
  rw [hz_eq_track] at hy_jet
  have hr_sm : ∀ i, ContDiffAt ℝ ∞ (r i) 0 := fun i =>
    (show ContDiffAt ℝ ∞ (u i) ((0 : ℝ) • v) by simpa using hu_reg.smooth i).comp 0
      (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) v).contDiff.contDiffAt
  have hr0 : ∀ i, r i 0 = 0 := fun i => by simp [r, hu_reg.base i]
  have hdr : ∀ i, deriv (r i) 0 ≠ 0 := fun i => by
    have hlin : HasDerivAt (fun t : ℝ => t • v) v 0 := by
      simpa using (hasDerivAt_id' (0 : ℝ)).smul_const v
    have hfd : HasFDerivAt (u i) (rate u i) ((0 : ℝ) • v) := by
      simpa [rate] using ((hu_reg.smooth i).differentiableAt (by simp)).hasFDerivAt
    change deriv (u i ∘ fun t : ℝ => t • v) 0 ≠ 0
    rw [(hfd.comp_hasDerivAt 0 hlin).deriv]
    exact hv i
  obtain ⟨g, hg_an, hg_jet⟩ := extract_analytic_arcs (fun i => (hg i).2.2.1.self_of_nhds)
    hr_sm hr0 hdr hy_an hy_jet
  exact hs_nc ⟨b, f, hg, g, hg_an, hg_jet⟩

/-- **Theorem 5, Part 1 (`v4.0.0`)**: Germ rigidity with density-point convergent Taylor series. -/
theorem germ_rigidity : GermRigidityV4 := by
  refine ⟨stationaryGraphs, determines_stationaryGraphs, fun F hF Ω hΩ hp => ⟨?_, fun U hu => ?_⟩⟩
  · have hsub : {s ∈ triangles F Ω | ¬ (GoodPoint stationaryGraphs F Ω s ∧ ConvergentTaylorPoint F Ω s)} ⊆
        {s ∈ triangles F Ω | ¬ Independent F Ω s} ∪
          {s ∈ triangles F Ω | Independent F Ω s ∧ ¬ ConvergentTaylorPoint F Ω s} := by
      rintro s ⟨hs, hnot⟩
      by_cases hi : Independent F Ω s
      · exact Or.inr ⟨hs, hi, fun hconv => hnot ⟨good_of_independent hF hΩ hs hi, hconv⟩⟩
      · exact Or.inl ⟨hs, hi⟩
    exact ((dependent_null hF hΩ hp).union (nonconvergent_null hF hΩ hp)).mono hsub
  · refine ⟨interior {t | t ∈ U → Independent F Ω t}, isOpen_interior, ?_, ?_⟩
    · apply (dependent_null hF hΩ hp).mono
      rintro s ⟨hs, hn⟩
      refine ⟨hu.2.2 s hs, fun hi => ?_⟩
      obtain ⟨b, f, S, h⟩ := open_sheet hF hΩ hu hs hi
      exact hn (h.interior_independent hu)
    · rintro s ⟨hs, hh⟩
      have hi := (show s ∈ U → Independent F Ω s from interior_subset hh) hs
      obtain ⟨b, f, S, h⟩ := open_sheet hF hΩ hu hs hi
      exact ⟨good_of_independent hF hΩ (hu.2.2 s hs) hi, h.analytic⟩

end Main

end MinkowskiBilliard.V4
