module

public import MinkowskiBilliardLean.V4.SpecGate
public import MinkowskiBilliardLean.V3.NormStability

/-! Universal `C^{m,α}(S^{d-1})` Hölder closeness transfer and rescaled tangent-hyperplane
even cap bumps (`capBumpEven`) for all dimensions `d ≥ 2`. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff RealInnerProductSpace

namespace MinkowskiBilliard.V4

open V3

variable {d : ℕ}

/-- Any orbit of order at least `r` cannot have order at most `r' < r`. -/
theorem not_orderLE_of_orderGE {F : Gauge d} {Ω : Set (V d)} {s : State d} {r r' : ℕ}
    (hrr : r' < r) (hGE : OrderGE F Ω s r) : ¬ OrderLE F Ω s r' := by
  intro hLE
  obtain ⟨⟨D, φ, hC, x, hx, hφx⟩, hge⟩ := hGE
  obtain ⟨_, j, _, hjle, hne⟩ := hLE D φ hC x hx hφx
  exact hne ((hge D φ hC x hx hφx).2 j (by omega))

/-- Local `iteratedFDeriv` chain rule for precomposition with a continuous linear map `L`. -/
theorem iteratedFDeriv_comp_clm_at {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (L : E →L[ℝ] F) :
    ∀ (k : ℕ) {g : F → G} {x : E}, ContDiffAt ℝ (k : ℕ∞ω) g (L x) →
      iteratedFDeriv ℝ k (g ∘ L) x =
        (iteratedFDeriv ℝ k g (L x)).compContinuousLinearMap (fun _ => L)
  | 0, _, _, _ => by
    ext v
    simp [iteratedFDeriv_zero_apply]
  | k + 1, g, x, hg => by
    have hsm_g : ∀ᶠ y in 𝓝 (L x), ContDiffAt ℝ ((k + 1 : ℕ) : ℕ∞ω) g y := hg.eventually (by simp)
    have hsm_ev : ∀ᶠ z in 𝓝 x, iteratedFDeriv ℝ k (g ∘ L) z =
        (iteratedFDeriv ℝ k g (L z)).compContinuousLinearMap (fun _ => L) := by
      filter_upwards [L.continuous.continuousAt.eventually hsm_g] with z hz
      exact iteratedFDeriv_comp_clm_at L k (hz.of_le (by norm_cast; omega))
    let compCLM : ContinuousMultilinearMap ℝ (fun _ : Fin k => F) G →L[ℝ]
        ContinuousMultilinearMap ℝ (fun _ : Fin k => E) G :=
      ContinuousMultilinearMap.compContinuousLinearMapL (fun _ : Fin k => L)
    have hdiff_g : DifferentiableAt ℝ (iteratedFDeriv ℝ k g) (L x) :=
      (hg.iteratedFDeriv_right (m := (1 : ℕ∞ω)) (by norm_cast; omega)).differentiableAt (by simp)
    have hfd_comp : fderiv ℝ (iteratedFDeriv ℝ k (g ∘ L)) x =
        (compCLM.comp (fderiv ℝ (iteratedFDeriv ℝ k g) (L x))).comp L := by
      have hfd1 : HasFDerivAt (fun z => compCLM (iteratedFDeriv ℝ k g (L z)))
          ((compCLM.comp (fderiv ℝ (iteratedFDeriv ℝ k g) (L x))).comp L) x :=
        (compCLM.hasFDerivAt.comp (L x) hdiff_g.hasFDerivAt).comp x L.hasFDerivAt
      exact (hfd1.congr_of_eventuallyEq hsm_ev).fderiv
    ext v
    rw [iteratedFDeriv_succ_apply_left, hfd_comp]
    simp [compCLM, iteratedFDeriv_succ_apply_left]; rfl

/-- Positive 1-homogeneity scaling of `iteratedFDeriv ℝ k g` at `c • x` (`c > 0`). -/
theorem norm_iteratedFDeriv_posHom_smul {g : V d → ℝ}
    (hh : PosHom g) (hsm : ∀ z, z ≠ 0 → ContDiffAt ℝ ∞ g z)
    {x : V d} (hx : x ≠ 0) {c : ℝ} (hc : 0 < c) (k : ℕ) :
    ‖iteratedFDeriv ℝ k g (c • x)‖ ≤ c * (c⁻¹) ^ k * ‖iteratedFDeriv ℝ k g x‖ := by
  let L : V d →L[ℝ] V d := c⁻¹ • ContinuousLinearMap.id ℝ (V d)
  have heq : g =ᶠ[𝓝 (c • x)] fun z => c * g (L z) := by
    refine Eventually.of_forall fun z => ?_
    change g z = c * g (c⁻¹ • z)
    rw [← hh c hc.le (c⁻¹ • z), smul_inv_smul₀ hc.ne']
  have hLx : L (c • x) = x := by
    change c⁻¹ • (c • x) = x
    rw [inv_smul_smul₀ hc.ne']
  have hsm_L : ContDiffAt ℝ ∞ (fun z => g (L z)) (c • x) :=
    (show ContDiffAt ℝ ∞ g (L (c • x)) by rw [hLx]; exact hsm x hx).comp (c • x) L.contDiff.contDiffAt
  rw [(heq.iteratedFDeriv ℝ k).eq_of_nhds]
  have hsmul : iteratedFDeriv ℝ k (fun z => c • g (L z)) (c • x) =
      c • iteratedFDeriv ℝ k (fun z => g (L z)) (c • x) :=
    iteratedFDeriv_const_smul_apply (f := fun z => g (L z)) (a := c)
      (hsm_L.of_le (by simp))
  change ‖iteratedFDeriv ℝ k (fun z => c • g (L z)) (c • x)‖ ≤ _
  rw [hsmul, norm_smul, Real.norm_of_nonneg hc.le]
  have hcomp : iteratedFDeriv ℝ k (g ∘ L) (c • x) =
      (iteratedFDeriv ℝ k g (L (c • x))).compContinuousLinearMap (fun _ => L) :=
    iteratedFDeriv_comp_clm_at L k (show ContDiffAt ℝ (k : ℕ∞ω) g (L (c • x)) by
      rw [hLx]; exact (hsm x hx).of_le (by simp))
  change c * ‖iteratedFDeriv ℝ k (g ∘ L) (c • x)‖ ≤ _
  rw [hcomp, hLx]
  have hbd := (iteratedFDeriv ℝ k g x).norm_compContinuousLinearMap_le (fun _ : Fin k => L)
  have hLnorm : ‖L‖ ≤ c⁻¹ := by
    calc ‖L‖ = ‖c⁻¹‖ * ‖ContinuousLinearMap.id ℝ (V d)‖ := norm_smul c⁻¹ _
      _ ≤ c⁻¹ * 1 := by
        rw [Real.norm_of_nonneg (inv_nonneg.mpr hc.le)]
        exact mul_le_mul_of_nonneg_left ContinuousLinearMap.norm_id_le (inv_nonneg.mpr hc.le)
      _ = c⁻¹ := mul_one _
  have hprod : ∏ _i : Fin k, ‖L‖ ≤ (c⁻¹) ^ k := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact pow_le_pow_left₀ (norm_nonneg _) hLnorm k
  calc c * ‖(iteratedFDeriv ℝ k g x).compContinuousLinearMap (fun _ => L)‖
      ≤ c * (‖iteratedFDeriv ℝ k g x‖ * ∏ _i : Fin k, ‖L‖) := mul_le_mul_of_nonneg_left hbd hc.le
    _ ≤ c * (‖iteratedFDeriv ℝ k g x‖ * (c⁻¹) ^ k) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hprod (norm_nonneg _)) hc.le
    _ = c * (c⁻¹) ^ k * ‖iteratedFDeriv ℝ k g x‖ := by ring

/-- Universal `α`-Hölder seminorm bound on `S^{d-1}` for any positively 1-homogeneous smooth function `g`
on `{0}ᶜ` in terms of `C^m` and `C^{m+1}` sup bounds on `S^{d-1}` and any cutoff scale `δ ∈ (0, 1]`. -/
theorem holder_seminorm_of_posHom_bounds {g : V d → ℝ}
    (hh : PosHom g) (hsm : ∀ z, z ≠ 0 → ContDiffAt ℝ ∞ g z)
    {m : ℕ} {α δ M₀ M₁ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hM₀ : 0 ≤ M₀) (hM₁ : 0 ≤ M₁)
    (hB₀ : ∀ u ∈ Metric.sphere (0 : V d) 1, ‖iteratedFDeriv ℝ m g u‖ ≤ M₀)
    (hB₁ : ∀ u ∈ Metric.sphere (0 : V d) 1, ‖iteratedFDeriv ℝ (m + 1) g u‖ ≤ M₁) :
    ∀ x ∈ Metric.sphere (0 : V d) 1, ∀ y ∈ Metric.sphere (0 : V d) 1, x ≠ y →
      ‖iteratedFDeriv ℝ m g x - iteratedFDeriv ℝ m g y‖ / dist x y ^ α ≤
        max (2 ^ (m + 1) * M₁ * δ ^ (1 - α)) (2 * M₀ * δ ^ (-α)) := by
  intro x hx y hy hxy
  have hdist_pos : 0 < dist x y := dist_pos.mpr hxy
  rw [div_le_iff₀ (Real.rpow_pos_of_pos hdist_pos α)]
  by_cases hle : dist x y ≤ δ
  · let γ : ℝ → V d := fun t => (1 - t) • x + t • y
    have hγ_norm (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : 1 / 2 ≤ ‖γ t‖ ∧ ‖γ t‖ ≤ 1 := by
      have hx1 : ‖x‖ = 1 := by simpa [Metric.mem_sphere] using hx
      have hy1 : ‖y‖ = 1 := by simpa [Metric.mem_sphere] using hy
      have hxy1 : ‖x - y‖ ≤ 1 := by rw [← dist_eq_norm]; exact hle.trans hδ1
      have hub : ‖γ t‖ ≤ 1 := by
        calc ‖(1 - t) • x + t • y‖ ≤ ‖(1 - t) • x‖ + ‖t • y‖ := norm_add_le _ _
          _ = (1 - t) * 1 + t * 1 := by
              rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith [ht.2]),
                Real.norm_of_nonneg ht.1, hx1, hy1]
          _ = 1 := by ring
      have hlb : 1 / 2 ≤ ‖γ t‖ := by
        by_cases ht2 : t ≤ 1 / 2
        · have heq : γ t = x - t • (x - y) := by dsimp only [γ]; module
          rw [heq]
          have h1 := norm_sub_norm_le x (t • (x - y))
          rw [hx1, norm_smul, Real.norm_of_nonneg ht.1] at h1
          nlinarith [norm_nonneg (x - y)]
        · have heq : γ t = y - (1 - t) • (y - x) := by dsimp only [γ]; module
          rw [heq]
          have h1 := norm_sub_norm_le y ((1 - t) • (y - x))
          rw [hy1, norm_smul, Real.norm_of_nonneg (by linarith [ht.2]), norm_sub_rev] at h1
          nlinarith [norm_nonneg (x - y)]
      exact ⟨hlb, hub⟩
    let φ : ℝ → ContinuousMultilinearMap ℝ (fun _ : Fin m => V d) ℝ :=
      fun t => iteratedFDeriv ℝ m g (γ t)
    have hγ_deriv (t : ℝ) : HasDerivAt γ (y - x) t := by
      have h1 : HasDerivAt (fun s : ℝ => (1 - s) • x) ((-1 : ℝ) • x) t :=
        ((hasDerivAt_id t).const_sub 1).smul_const x
      have h2 : HasDerivAt (fun s : ℝ => s • y) ((1 : ℝ) • y) t :=
        (hasDerivAt_id t).smul_const y
      have h3 := h1.add h2
      have hfun : ((fun s : ℝ => (1 - s) • x) + fun s : ℝ => s • y) = γ := rfl
      have hval : (-1 : ℝ) • x + (1 : ℝ) • y = y - x := by module
      rw [hfun, hval] at h3
      exact h3
    have hφ_deriv (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
        HasDerivAt φ (fderiv ℝ (iteratedFDeriv ℝ m g) (γ t) (y - x)) t := by
      have hne : γ t ≠ 0 := norm_ne_zero_iff.mp (by linarith [(hγ_norm t ht).1])
      have hd : DifferentiableAt ℝ (iteratedFDeriv ℝ m g) (γ t) :=
        ((hsm (γ t) hne).iteratedFDeriv_right (m := (1 : ℕ∞ω)) (by simp)).differentiableAt (by simp)
      exact hd.hasFDerivAt.comp_hasDerivAt t (hγ_deriv t)
    have hφ_bd (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
        ‖deriv φ t‖ ≤ (2 ^ (m + 1) * M₁) * dist x y := by
      rw [(hφ_deriv t ht).deriv]
      let r : ℝ := ‖γ t‖
      have hr_lo : 1 / 2 ≤ r := (hγ_norm t ht).1
      have hr_hi : r ≤ 1 := (hγ_norm t ht).2
      have hr_pos : 0 < r := by linarith
      let u : V d := r⁻¹ • γ t
      have hu_sphere : u ∈ Metric.sphere (0 : V d) 1 := by
        simp [u, norm_smul, r, inv_mul_cancel₀ hr_pos.ne']
      have hu_ne : u ≠ 0 := fun h0 => by simp [h0] at hu_sphere
      have hru : r • u = γ t := smul_inv_smul₀ hr_pos.ne' (γ t)
      have hnorm_fd : ‖fderiv ℝ (iteratedFDeriv ℝ m g) (γ t)‖ = ‖iteratedFDeriv ℝ (m + 1) g (γ t)‖ := by
        rw [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply, LinearIsometryEquiv.norm_map]
      have hscale : ‖iteratedFDeriv ℝ (m + 1) g (γ t)‖ ≤ 2 ^ (m + 1) * M₁ := by
        rw [← hru]
        have h1 := norm_iteratedFDeriv_posHom_smul hh hsm hu_ne hr_pos (m + 1)
        have hinv : r⁻¹ ≤ 2 := (inv_le_comm₀ hr_pos (by norm_num)).mpr (by linarith)
        have hpow : (r⁻¹) ^ (m + 1) ≤ 2 ^ (m + 1) := pow_le_pow_left₀ (by positivity) hinv _
        have h2 : r * (r⁻¹) ^ (m + 1) ≤ 2 ^ (m + 1) := by
          calc r * (r⁻¹) ^ (m + 1) ≤ 1 * 2 ^ (m + 1) :=
                mul_le_mul hr_hi hpow (by positivity) (by norm_num)
            _ = 2 ^ (m + 1) := one_mul _
        calc ‖iteratedFDeriv ℝ (m + 1) g (r • u)‖
            ≤ r * (r⁻¹) ^ (m + 1) * ‖iteratedFDeriv ℝ (m + 1) g u‖ := h1
          _ ≤ 2 ^ (m + 1) * M₁ := mul_le_mul h2 (hB₁ u hu_sphere) (norm_nonneg _) (by positivity)
      calc ‖fderiv ℝ (iteratedFDeriv ℝ m g) (γ t) (y - x)‖
          ≤ ‖fderiv ℝ (iteratedFDeriv ℝ m g) (γ t)‖ * ‖y - x‖ := ContinuousLinearMap.le_opNorm _ _
        _ = ‖iteratedFDeriv ℝ (m + 1) g (γ t)‖ * dist x y := by rw [hnorm_fd, dist_eq_norm, norm_sub_rev]
        _ ≤ (2 ^ (m + 1) * M₁) * dist x y := mul_le_mul_of_nonneg_right hscale dist_nonneg
    have hmvt : ‖φ 1 - φ 0‖ ≤ ((2 ^ (m + 1) * M₁) * dist x y) * ‖(1 : ℝ) - 0‖ :=
      Convex.norm_image_sub_le_of_norm_deriv_le (fun t ht => (hφ_deriv t ht).differentiableAt)
        hφ_bd (convex_Icc 0 1) (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
    have hφ0 : φ 0 = iteratedFDeriv ℝ m g x := by simp [φ, γ]
    have hφ1 : φ 1 = iteratedFDeriv ℝ m g y := by simp [φ, γ]
    rw [hφ0, hφ1, sub_zero, norm_one, mul_one, norm_sub_rev] at hmvt
    have hpow : dist x y ≤ δ ^ (1 - α) * dist x y ^ α := by
      have h1 : (dist x y / δ) ≤ (dist x y / δ) ^ α := by
        have hr_pos : 0 < dist x y / δ := div_pos hdist_pos hδ0
        have hr_le : dist x y / δ ≤ 1 := (div_le_one hδ0).mpr hle
        calc dist x y / δ = (dist x y / δ) ^ (1 : ℝ) := (Real.rpow_one _).symm
          _ ≤ (dist x y / δ) ^ α := Real.rpow_le_rpow_of_exponent_ge hr_pos hr_le hα1.le
      rw [Real.div_rpow hdist_pos.le hδ0.le] at h1
      have h2 := (div_le_iff₀ hδ0).mp h1
      have h3 : δ = δ ^ (1 - α) * δ ^ α := by
        rw [← Real.rpow_add hδ0, sub_add_cancel, Real.rpow_one]
      calc dist x y ≤ dist x y ^ α / δ ^ α * δ := h2
        _ = dist x y ^ α / δ ^ α * (δ ^ (1 - α) * δ ^ α) := by rw [← h3]
        _ = δ ^ (1 - α) * dist x y ^ α := by field_simp [(Real.rpow_pos_of_pos hδ0 α).ne']
    calc ‖iteratedFDeriv ℝ m g x - iteratedFDeriv ℝ m g y‖
        ≤ (2 ^ (m + 1) * M₁) * dist x y := hmvt
      _ ≤ (2 ^ (m + 1) * M₁) * (δ ^ (1 - α) * dist x y ^ α) :=
          mul_le_mul_of_nonneg_left hpow (by positivity)
      _ = (2 ^ (m + 1) * M₁ * δ ^ (1 - α)) * dist x y ^ α := by ring
      _ ≤ max (2 ^ (m + 1) * M₁ * δ ^ (1 - α)) (2 * M₀ * δ ^ (-α)) * dist x y ^ α :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  · push Not at hle
    have htri : ‖iteratedFDeriv ℝ m g x - iteratedFDeriv ℝ m g y‖ ≤ 2 * M₀ := by
      calc ‖iteratedFDeriv ℝ m g x - iteratedFDeriv ℝ m g y‖
          ≤ ‖iteratedFDeriv ℝ m g x‖ + ‖iteratedFDeriv ℝ m g y‖ := norm_sub_le _ _
        _ ≤ M₀ + M₀ := add_le_add (hB₀ x hx) (hB₀ y hy)
        _ = 2 * M₀ := by ring
    have hda : δ ^ α ≤ dist x y ^ α := Real.rpow_le_rpow hδ0.le hle.le hα0.le
    have h1 : 2 * M₀ = (2 * M₀ * δ ^ (-α)) * δ ^ α := by
      rw [mul_assoc, ← Real.rpow_add hδ0, neg_add_cancel, Real.rpow_zero, mul_one]
    calc ‖iteratedFDeriv ℝ m g x - iteratedFDeriv ℝ m g y‖
        ≤ (2 * M₀ * δ ^ (-α)) * δ ^ α := h1 ▸ htri
      _ ≤ (2 * M₀ * δ ^ (-α)) * dist x y ^ α :=
          mul_le_mul_of_nonneg_left hda (by positivity)
      _ ≤ max (2 ^ (m + 1) * M₁ * δ ^ (1 - α)) (2 * M₀ * δ ^ (-α)) * dist x y ^ α :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

/-- `C^{m+1}`-closeness with small enough radius automatically implies `C^{m,α}` Hölder closeness. -/
theorem holderClose_of_close_succ {F : Gauge d} (hF : SmoothNorm F)
    {m : ℕ} {α η ε : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hη : 0 ≤ η)
    (hcl : Circular.Close (m + 1) η F) (hε : (2 ^ (m + 1) : ℝ) * η < ε) :
    HolderClose m α ε F := by
  have hlt_eps : η < ε := by
    have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ (m + 1) := one_le_pow₀ (by norm_num)
    nlinarith
  refine ⟨fun x hx j hj => (hcl x hx j (by omega)).trans hlt_eps, fun x hx y hy hxy => ?_⟩
  let g : V d → ℝ := fun z => F z - ‖z‖
  have hghom : PosHom g := fun c hc z => by
    simp only [g, map_smul_eq_mul, norm_smul, Real.norm_of_nonneg hc]; ring
  have hgsm (z : V d) (hz : z ≠ 0) : ContDiffAt ℝ ∞ g z :=
    (hF.2.2 z hz).1.sub (contDiffAt_norm ℝ hz)
  have hsub (k : ℕ) (z : V d) (hz : z ≠ 0) :
      iteratedFDeriv ℝ k g z = iteratedFDeriv ℝ k (F : V d → ℝ) z - iteratedFDeriv ℝ k (fun w : V d => ‖w‖) z := by
    exact iteratedFDeriv_sub_apply ((hF.2.2 z hz).1.of_le (by simp))
      ((contDiffAt_norm ℝ hz).of_le (WithTop.coe_le_coe.mpr le_top))
  have hne (u : V d) (hu : u ∈ Metric.sphere (0 : V d) 1) : u ≠ 0 := by
    intro h0; simp [h0] at hu
  have hB₀ (u : V d) (hu : u ∈ Metric.sphere (0 : V d) 1) : ‖iteratedFDeriv ℝ m g u‖ ≤ η := by
    rw [hsub m u (hne u hu), ← dist_eq_norm]
    exact (hcl u hu m (Nat.le_succ m)).le
  have hB₁ (u : V d) (hu : u ∈ Metric.sphere (0 : V d) 1) : ‖iteratedFDeriv ℝ (m + 1) g u‖ ≤ η := by
    rw [hsub (m + 1) u (hne u hu), ← dist_eq_norm]
    exact (hcl u hu (m + 1) le_rfl).le
  have hbd := holder_seminorm_of_posHom_bounds hghom hgsm hα0 hα1 one_pos le_rfl hη hη hB₀ hB₁ x hx y hy hxy
  rw [hsub m x (hne x hx), hsub m y (hne y hy), Real.one_rpow, Real.one_rpow, mul_one, mul_one] at hbd
  have h2le : (2 : ℝ) * η ≤ 2 ^ (m + 1) * η := by
    have hpow : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ (m + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    nlinarith
  exact hbd.trans_lt ((max_le_iff.mpr ⟨le_rfl, h2le⟩).trans_lt hε)

/-- Additive stability of `HolderClose` under adding a positively 1-homogeneous smooth perturbation `g`
satisfying explicit `C^m` and `C^{m+1}` bounds on `S^{d-1}`. -/
theorem holderClose_add_of_bounds {F₁ F : Gauge d} {g : V d → ℝ}
    (hF₁ : SmoothNorm F₁) (heq : ∀ z, F z = F₁ z + g z)
    (hh : PosHom g) (hsm : ∀ z, z ≠ 0 → ContDiffAt ℝ ∞ g z)
    {m : ℕ} {α ε₁ ε₂ δ M₀ M₁ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hM₀ : 0 ≤ M₀) (hM₁ : 0 ≤ M₁)
    (hH₁ : HolderClose m α ε₁ F₁)
    (hB₀ : ∀ u ∈ Metric.sphere (0 : V d) 1, ∀ j ≤ m, ‖iteratedFDeriv ℝ j g u‖ ≤ M₀)
    (hB₁ : ∀ u ∈ Metric.sphere (0 : V d) 1, ‖iteratedFDeriv ℝ (m + 1) g u‖ ≤ M₁)
    (hM₀_lt : M₀ < ε₂)
    (hH_lt : max (2 ^ (m + 1) * M₁ * δ ^ (1 - α)) (2 * M₀ * δ ^ (-α)) < ε₂) :
    HolderClose m α (ε₁ + ε₂) F := by
  have hne (u : V d) (hu : u ∈ Metric.sphere (0 : V d) 1) : u ≠ 0 := by
    intro h0; simp [h0] at hu
  have hadd (k : ℕ) (z : V d) (hz : z ≠ 0) :
      iteratedFDeriv ℝ k (F : V d → ℝ) z = iteratedFDeriv ℝ k (F₁ : V d → ℝ) z + iteratedFDeriv ℝ k g z := by
    have hfun : (F : V d → ℝ) = fun w => F₁ w + g w := funext heq
    rw [hfun]
    exact iteratedFDeriv_add_apply ((hF₁.2.2 z hz).1.of_le (by simp)) ((hsm z hz).of_le (by simp))
  constructor
  · intro x hx j hj
    rw [hadd j x (hne x hx), dist_eq_norm]
    have h1 : iteratedFDeriv ℝ j (F₁ : V d → ℝ) x + iteratedFDeriv ℝ j g x -
        iteratedFDeriv ℝ j (fun y : V d => ‖y‖) x =
        (iteratedFDeriv ℝ j (F₁ : V d → ℝ) x - iteratedFDeriv ℝ j (fun y : V d => ‖y‖) x) +
        iteratedFDeriv ℝ j g x := by abel
    rw [h1]
    calc ‖(iteratedFDeriv ℝ j (F₁ : V d → ℝ) x - iteratedFDeriv ℝ j (fun y : V d => ‖y‖) x) +
            iteratedFDeriv ℝ j g x‖
        ≤ ‖iteratedFDeriv ℝ j (F₁ : V d → ℝ) x - iteratedFDeriv ℝ j (fun y : V d => ‖y‖) x‖ +
            ‖iteratedFDeriv ℝ j g x‖ := norm_add_le _ _
      _ < ε₁ + ε₂ := add_lt_add (by simpa [dist_eq_norm] using hH₁.1 x hx j hj)
          ((hB₀ x hx j hj).trans_lt hM₀_lt)
  · intro x hx y hy hxy
    rw [hadd m x (hne x hx), hadd m y (hne y hy)]
    have hrearr :
        (iteratedFDeriv ℝ m (F₁ : V d → ℝ) x + iteratedFDeriv ℝ m g x -
          iteratedFDeriv ℝ m (fun z : V d => ‖z‖) x) -
        (iteratedFDeriv ℝ m (F₁ : V d → ℝ) y + iteratedFDeriv ℝ m g y -
          iteratedFDeriv ℝ m (fun z : V d => ‖z‖) y) =
        ((iteratedFDeriv ℝ m (F₁ : V d → ℝ) x - iteratedFDeriv ℝ m (fun z : V d => ‖z‖) x) -
          (iteratedFDeriv ℝ m (F₁ : V d → ℝ) y - iteratedFDeriv ℝ m (fun z : V d => ‖z‖) y)) +
        (iteratedFDeriv ℝ m g x - iteratedFDeriv ℝ m g y) := by abel
    rw [hrearr]
    have hpos : 0 < dist x y ^ α := Real.rpow_pos_of_pos (dist_pos.mpr hxy) α
    have htri := norm_add_le
      ((iteratedFDeriv ℝ m (F₁ : V d → ℝ) x - iteratedFDeriv ℝ m (fun z : V d => ‖z‖) x) -
        (iteratedFDeriv ℝ m (F₁ : V d → ℝ) y - iteratedFDeriv ℝ m (fun z : V d => ‖z‖) y))
      (iteratedFDeriv ℝ m g x - iteratedFDeriv ℝ m g y)
    have hdiv : ‖((iteratedFDeriv ℝ m (F₁ : V d → ℝ) x - iteratedFDeriv ℝ m (fun z : V d => ‖z‖) x) -
        (iteratedFDeriv ℝ m (F₁ : V d → ℝ) y - iteratedFDeriv ℝ m (fun z : V d => ‖z‖) y)) +
        (iteratedFDeriv ℝ m g x - iteratedFDeriv ℝ m g y)‖ / dist x y ^ α ≤
        ‖(iteratedFDeriv ℝ m (F₁ : V d → ℝ) x - iteratedFDeriv ℝ m (fun z : V d => ‖z‖) x) -
          (iteratedFDeriv ℝ m (F₁ : V d → ℝ) y - iteratedFDeriv ℝ m (fun z : V d => ‖z‖) y)‖ / dist x y ^ α +
        ‖iteratedFDeriv ℝ m g x - iteratedFDeriv ℝ m g y‖ / dist x y ^ α := by
      rw [← add_div]; exact div_le_div_of_nonneg_right htri hpos.le
    have hbd2 := holder_seminorm_of_posHom_bounds hh hsm hα0 hα1 hδ0 hδ1 hM₀ hM₁
      (fun u hu => hB₀ u hu m le_rfl) hB₁ x hx y hy hxy
    exact hdiv.trans_lt (add_lt_add (hH₁.2 x hx y hy hxy) (hbd2.trans_lt hH_lt))

/-! ### Smoothness stability of `StrongGauge` under small `C^2` perturbation on `S^{d-1}` -/

private theorem norm_fderiv2_eq_iteratedFDeriv2 {f : V d → ℝ} {x : V d} (hf : ContDiffAt ℝ ∞ f x) :
    ‖fderiv ℝ (fderiv ℝ f) x‖ = ‖iteratedFDeriv ℝ 2 f x‖ := by
  have h1 : ‖iteratedFDeriv ℝ 2 f x‖ = ‖fderiv ℝ (iteratedFDeriv ℝ 1 f) x‖ := by
    rw [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply, LinearIsometryEquiv.norm_map]
  let e := (continuousMultilinearCurryFin1 ℝ (V d) ℝ).symm
  have h2 : iteratedFDeriv ℝ 1 f = fun z => e (fderiv ℝ f z) := by
    funext z; ext v; simp [e, iteratedFDeriv_one_apply]
  have hd : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := (1 : ℕ∞ω)) (by simp)).differentiableAt (by simp)
  have hfd : fderiv ℝ (iteratedFDeriv ℝ 1 f) x = e.toContinuousLinearMap.comp (fderiv ℝ (fderiv ℝ f) x) := by
    rw [h2]; exact (e.toContinuousLinearMap.hasFDerivAt.comp x hd.hasFDerivAt).fderiv
  rw [h1, hfd]
  apply le_antisymm
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg (e.toContinuousLinearMap.comp (fderiv ℝ (fderiv ℝ f) x))) fun w => ?_
    calc ‖fderiv ℝ (fderiv ℝ f) x w‖
        = ‖e (fderiv ℝ (fderiv ℝ f) x w)‖ := (e.norm_map _).symm
      _ = ‖(e.toContinuousLinearMap.comp (fderiv ℝ (fderiv ℝ f) x)) w‖ := rfl
      _ ≤ ‖e.toContinuousLinearMap.comp (fderiv ℝ (fderiv ℝ f) x)‖ * ‖w‖ := ContinuousLinearMap.le_opNorm _ _
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg (fderiv ℝ (fderiv ℝ f) x)) fun w => ?_
    calc ‖(e.toContinuousLinearMap.comp (fderiv ℝ (fderiv ℝ f) x)) w‖
        = ‖fderiv ℝ (fderiv ℝ f) x w‖ := e.norm_map _
      _ ≤ ‖fderiv ℝ (fderiv ℝ f) x‖ * ‖w‖ := ContinuousLinearMap.le_opNorm _ _

private theorem hessianDiag_energy_eq {f : V d → ℝ} {x : V d} (hf : ContDiffAt ℝ ∞ f x) (v : V d) :
    hessianDiag (energy f) x v =
      (fderiv ℝ f x v) ^ 2 + f x * fderiv ℝ (fderiv ℝ f) x v v := by
  have h1 : ∀ᶠ y in 𝓝 x, fderiv ℝ (energy f) y = f y • fderiv ℝ f y := by
    have hsm2 : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ (2 : ℕ∞ω) f y :=
      (hf.of_le (by simp)).eventually (by simp)
    filter_upwards [hsm2] with y hy
    have hd := (hy.differentiableAt (by decide)).hasFDerivAt
    have hsq : HasFDerivAt (fun z => (1 / 2 : ℝ) * f z ^ 2) ((1 / 2 : ℝ) • ((2 : ℕ) • f y ^ (2 - 1)) • fderiv ℝ f y) y :=
      (hd.pow 2).const_smul (1 / 2 : ℝ)
    have hfun : (fun z => (1 / 2 : ℝ) * f z ^ 2) = energy f := by
      funext z; simp [energy]; ring
    have hcoef : (1 / 2 : ℝ) • ((2 : ℕ) • f y ^ (2 - 1)) • fderiv ℝ f y = f y • fderiv ℝ f y := by
      ext w; simp; ring
    rw [hfun, hcoef] at hsq
    exact hsq.fderiv
  have hd1 := (hf.differentiableAt (by simp)).hasFDerivAt
  have hd2 := ((hf.fderiv_right (m := (1 : ℕ∞ω)) (by simp)).differentiableAt (by simp)).hasFDerivAt
  have h2 : HasFDerivAt (f • fderiv ℝ f)
      ((fderiv ℝ f x).smulRight (fderiv ℝ f x) + f x • fderiv ℝ (fderiv ℝ f) x) x := by
    simpa [add_comm] using hd1.smul hd2
  have h3 := (h2.congr_of_eventuallyEq h1).fderiv
  unfold hessianDiag
  rw [h3]
  simp [ContinuousLinearMap.smulRight_apply, sq]

private theorem hessianDiag_add_pos_scalar {a0 a1 a2 b0 b1 b2 M0 M1 M2 mE η : ℝ}
    (hmE : 0 < mE) (hη0 : 0 < η) (hη1 : η ≤ 1)
    (hE_lb : mE ≤ a1 ^ 2 + a0 * a2)
    (ha0 : |a0| ≤ M0) (ha1 : |a1| ≤ M1) (ha2 : |a2| ≤ M2)
    (hb0 : |b0| ≤ η) (hb1 : |b1| ≤ η) (hb2 : |b2| ≤ η)
    (hCη : (2 * M1 + M0 + M2 + 2) * η ≤ mE / 2) :
    0 < (a1 + b1) ^ 2 + (a0 + b0) * (a2 + b2) := by
  have hM0 : 0 ≤ M0 := (abs_nonneg _).trans ha0
  have hM1 : 0 ≤ M1 := (abs_nonneg _).trans ha1
  have hM2 : 0 ≤ M2 := (abs_nonneg _).trans ha2
  have ht1 : |2 * a1 * b1| ≤ 2 * M1 * η := by
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    nlinarith only [ha1, hb1, abs_nonneg a1, abs_nonneg b1]
  have ht2 : |a0 * b2| ≤ M0 * η := by
    rw [abs_mul]; exact mul_le_mul ha0 hb2 (abs_nonneg _) hM0
  have ht3 : |b0 * a2| ≤ M2 * η := by
    rw [abs_mul, mul_comm]; exact mul_le_mul ha2 hb0 (abs_nonneg _) hM2
  have ht4 : |b0 * b2| ≤ η := by
    rw [abs_mul]
    calc |b0| * |b2| ≤ η * η := mul_le_mul hb0 hb2 (abs_nonneg _) hη0.le
      _ ≤ 1 * η := mul_le_mul_of_nonneg_right hη1 hη0.le
      _ = η := one_mul _
  have hdiff : (a1 + b1) ^ 2 + (a0 + b0) * (a2 + b2) - (a1 ^ 2 + a0 * a2) =
      2 * a1 * b1 + b1 ^ 2 + a0 * b2 + b0 * a2 + b0 * b2 := by ring
  linarith only [hmE, hE_lb, hCη, hdiff, hη0, sq_nonneg b1,
    (abs_le.mp ht1).1, (abs_le.mp ht2).1, (abs_le.mp ht3).1, (abs_le.mp ht4).1]

theorem strongGauge_add_of_c2_small {h₀ : V d → ℝ} (hh₀ : StrongGauge h₀) :
    ∃ η : ℝ, 0 < η ∧ ∀ g' : V d → ℝ, PosHom g' → (∀ z, z ≠ 0 → ContDiffAt ℝ ∞ g' z) →
      (∀ u ∈ Metric.sphere (0 : V d) 1, ∀ j ≤ 2, ‖iteratedFDeriv ℝ j g' u‖ < η) →
      StrongGauge (fun z => h₀ z + g' z) := by
  let K : Set (V d) := Metric.sphere (0 : V d) 1
  have hK : IsCompact K := isCompact_sphere (0 : V d) 1
  have hne : ∀ u ∈ K, u ≠ 0 := fun u hu h0 => by simp [K, h0] at hu
  have hcont0 : ContinuousOn h₀ K := fun u hu => (hh₀.smooth u (hne u hu)).continuousAt.continuousWithinAt
  have hcont1 : ContinuousOn (fun u => ‖fderiv ℝ h₀ u‖) K := fun u hu =>
    ((hh₀.smooth u (hne u hu)).fderiv_right (m := (1 : ℕ∞ω)) (by simp)).continuousAt.norm.continuousWithinAt
  have hcont2 : ContinuousOn (fun u => ‖iteratedFDeriv ℝ 2 h₀ u‖) K := fun u hu =>
    ((hh₀.smooth u (hne u hu)).iteratedFDeriv_right (m := (1 : ℕ∞ω)) (by simp)).continuousAt.norm.continuousWithinAt
  rcases K.eq_empty_or_nonempty.symm with hneK | hempK
  · obtain ⟨u₀, hu₀, hmin0⟩ := hK.exists_isMinOn hneK hcont0
    obtain ⟨u₁, hu₁, hmax0⟩ := hK.exists_isMaxOn hneK hcont0
    obtain ⟨u₂, hu₂, hmax1⟩ := hK.exists_isMaxOn hneK hcont1
    obtain ⟨u₃, hu₃, hmax2⟩ := hK.exists_isMaxOn hneK hcont2
    have hcontE : ContinuousOn (fun p : V d × V d => hessianDiag (energy h₀) p.1 p.2) (K ×ˢ K) := by
      intro p hp
      have hE : ContDiffAt ℝ ∞ (energy h₀) p.1 := ((hh₀.smooth p.1 (hne p.1 hp.1)).pow 2).div_const 2
      have hD : ContinuousAt (fderiv ℝ (fderiv ℝ (energy h₀))) p.1 :=
        ((hE.fderiv_right (m := (2 : ℕ∞ω)) (by decide)).fderiv_right (m := (1 : ℕ∞ω)) (by decide)).continuousAt
      exact (((hD.comp continuousAt_fst).clm_apply continuousAt_snd).clm_apply continuousAt_snd).continuousWithinAt
    obtain ⟨p₀, hp₀, hminE⟩ := (hK.prod hK).exists_isMinOn (hneK.prod hneK) hcontE
    let m₀ := h₀ u₀
    let M₀ := max 1 (h₀ u₁)
    let M₁ := max 1 ‖fderiv ℝ h₀ u₂‖
    let M₂ := max 1 ‖iteratedFDeriv ℝ 2 h₀ u₃‖
    let mE := hessianDiag (energy h₀) p₀.1 p₀.2
    have hm₀ : 0 < m₀ := hh₀.pos u₀ (hne u₀ hu₀)
    have hmE : 0 < mE := hh₀.curved p₀.1 (hne p₀.1 hp₀.1) p₀.2 (hne p₀.2 hp₀.2)
    let C : ℝ := 2 * M₁ + M₀ + M₂ + 2
    have hC : 0 < C := by positivity
    let η : ℝ := min (min (m₀ / 2) 1) (mE / (2 * C))
    have hη : 0 < η := lt_min (lt_min (by positivity) one_pos) (by positivity)
    refine ⟨η, hη, fun g' hg'h hg's hbd => ?_⟩
    apply strong_of_sphere (fun a ha z => by simp only [hh₀.hom a ha z, hg'h a ha z]; ring)
      (fun z hz => (hh₀.smooth z hz).add (hg's z hz))
    intro x hx
    have hx_ne : x ≠ 0 := hne x hx
    have hη1 : η ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
    have hη0 : η ≤ m₀ / 2 := (min_le_left _ _).trans (min_le_left _ _)
    have hηE : η ≤ mE / (2 * C) := min_le_right _ _
    have hg0 : |g' x| < η := by
      have h := hbd x hx 0 (by omega)
      rwa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h
    have hg1 : ‖fderiv ℝ g' x‖ < η := by
      have h := hbd x hx 1 (by omega)
      rwa [norm_iteratedFDeriv_one] at h
    have hg2 : ‖fderiv ℝ (fderiv ℝ g') x‖ < η := by
      rw [norm_fderiv2_eq_iteratedFDeriv2 (hg's x hx_ne)]; exact hbd x hx 2 le_rfl
    have hmin0_x : m₀ ≤ h₀ x := hmin0 hx
    refine ⟨by linarith only [hm₀, hη0, hmin0_x, (abs_lt.mp hg0).1], fun v hv => ?_⟩
    have hv1 : ‖v‖ = 1 := by simpa [K, Metric.mem_sphere] using hv
    have hsum_sm : ContDiffAt ℝ ∞ (fun z => h₀ z + g' z) x := (hh₀.smooth x hx_ne).add (hg's x hx_ne)
    rw [hessianDiag_energy_eq hsum_sm v]
    have hfd_add : fderiv ℝ (fun z => h₀ z + g' z) x = fderiv ℝ h₀ x + fderiv ℝ g' x :=
      ((hh₀.smooth x hx_ne).differentiableAt (by simp)).hasFDerivAt.add
        ((hg's x hx_ne).differentiableAt (by simp)).hasFDerivAt |>.fderiv
    have hfd2_add : fderiv ℝ (fderiv ℝ (fun z => h₀ z + g' z)) x =
        fderiv ℝ (fderiv ℝ h₀) x + fderiv ℝ (fderiv ℝ g') x := by
      have hev : fderiv ℝ (fun z => h₀ z + g' z) =ᶠ[𝓝 x] fun z => fderiv ℝ h₀ z + fderiv ℝ g' z := by
        have hsm2 := (((hh₀.smooth x hx_ne).of_le (by decide : (2 : ℕ∞ω) ≤ ∞)).eventually (by simp)).and
          (((hg's x hx_ne).of_le (by decide : (2 : ℕ∞ω) ≤ ∞)).eventually (by simp))
        filter_upwards [hsm2] with z hz
        exact ((hz.1.differentiableAt (by decide)).hasFDerivAt.add
          (hz.2.differentiableAt (by decide)).hasFDerivAt).fderiv
      have hd1 := ((hh₀.smooth x hx_ne).fderiv_right (m := (1 : ℕ∞ω)) (by simp)).differentiableAt (by simp) |>.hasFDerivAt
      have hd2 := ((hg's x hx_ne).fderiv_right (m := (1 : ℕ∞ω)) (by simp)).differentiableAt (by simp) |>.hasFDerivAt
      exact ((hd1.add hd2).congr_of_eventuallyEq hev).fderiv
    rw [hfd_add, hfd2_add]
    simp only [add_apply]
    have hE_lb : mE ≤ (fderiv ℝ h₀ x v) ^ 2 + h₀ x * fderiv ℝ (fderiv ℝ h₀) x v v := by
      have hmin_xv : hessianDiag (energy h₀) p₀.1 p₀.2 ≤ hessianDiag (energy h₀) x v :=
        hminE (show (x, v) ∈ K ×ˢ K from ⟨hx, hv⟩)
      rw [hessianDiag_energy_eq (hh₀.smooth x hx_ne) v] at hmin_xv
      exact hmin_xv
    have ha0 : |h₀ x| ≤ M₀ := by
      rw [abs_of_pos (hh₀.pos x hx_ne)]; exact (hmax0 hx).trans (le_max_right _ _)
    have ha1 : |fderiv ℝ h₀ x v| ≤ M₁ := by
      calc |fderiv ℝ h₀ x v| = ‖fderiv ℝ h₀ x v‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖fderiv ℝ h₀ x‖ * ‖v‖ := ContinuousLinearMap.le_opNorm _ _
        _ = ‖fderiv ℝ h₀ x‖ := by rw [hv1, mul_one]
        _ ≤ M₁ := (hmax1 hx).trans (le_max_right _ _)
    have ha2 : |fderiv ℝ (fderiv ℝ h₀) x v v| ≤ M₂ := by
      calc |fderiv ℝ (fderiv ℝ h₀) x v v| = ‖fderiv ℝ (fderiv ℝ h₀) x v v‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖fderiv ℝ (fderiv ℝ h₀) x v‖ * ‖v‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ ‖fderiv ℝ (fderiv ℝ h₀) x‖ * ‖v‖ * ‖v‖ :=
            mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
        _ = ‖iteratedFDeriv ℝ 2 h₀ x‖ := by
            rw [norm_fderiv2_eq_iteratedFDeriv2 (hh₀.smooth x hx_ne), hv1, mul_one, mul_one]
        _ ≤ M₂ := (hmax2 hx).trans (le_max_right _ _)
    have hb1 : |fderiv ℝ g' x v| ≤ η := by
      calc |fderiv ℝ g' x v| = ‖fderiv ℝ g' x v‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖fderiv ℝ g' x‖ * ‖v‖ := ContinuousLinearMap.le_opNorm _ _
        _ = ‖fderiv ℝ g' x‖ := by rw [hv1, mul_one]
        _ ≤ η := hg1.le
    have hb2 : |fderiv ℝ (fderiv ℝ g') x v v| ≤ η := by
      calc |fderiv ℝ (fderiv ℝ g') x v v| = ‖fderiv ℝ (fderiv ℝ g') x v v‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖fderiv ℝ (fderiv ℝ g') x v‖ * ‖v‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ ‖fderiv ℝ (fderiv ℝ g') x‖ * ‖v‖ * ‖v‖ :=
            mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
        _ = ‖fderiv ℝ (fderiv ℝ g') x‖ := by rw [hv1, mul_one, mul_one]
        _ ≤ η := hg2.le
    have hCη : (2 * M₁ + M₀ + M₂ + 2) * η ≤ mE / 2 := by
      have h1 := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * C)).mp hηE
      change C * η ≤ mE / 2
      linarith only [h1]
    exact hessianDiag_add_pos_scalar hmE hη hη1 hE_lb ha0 ha1 ha2 hg0.le hb1 hb2 hCη
  · refine ⟨1, one_pos, fun g' hg'h hg's _ => strong_of_sphere
      (fun a ha z => by simp only [hh₀.hom a ha z, hg'h a ha z]; ring)
      (fun z hz => (hh₀.smooth z hz).add (hg's z hz)) (fun x hx => by simp [K, hempK] at hx)⟩

/-! ### Tangent-hyperplane rescaled even cap bumps (`capBumpEven`) for all `d ≥ 2` -/

/-- Prototype tangent-hyperplane homogeneous bump supported on the hemisphere cone around `v`:
`⟪v, y⟫ * χ(‖t(y)‖^2) * P(t(y))` where `t(y) = ⟪v, y⟫⁻¹ • (y - ⟪v, y⟫ • v)`. -/
def capProto (v : V d) (P : V d → ℝ) (y : V d) : ℝ :=
  if 0 < ⟪v, y⟫ then
    let t := (⟪v, y⟫)⁻¹ • (y - ⟪v, y⟫ • v)
    ⟪v, y⟫ * Real.smoothTransition (2 - 2 * ‖t‖ ^ 2) * P t
  else 0

/-- Linear rescaling isomorphism `L_δ(x) = ⟪v, x⟫ • v + δ⁻¹ • (x - ⟪v, x⟫ • v)`. -/
def capScale (v : V d) (δ : ℝ) : V d →L[ℝ] V d :=
  (innerSL ℝ v).smulRight v + δ⁻¹ • (ContinuousLinearMap.id ℝ (V d) - (innerSL ℝ v).smulRight v)

theorem capScale_apply (v : V d) (δ : ℝ) (x : V d) :
    capScale v δ x = ⟪v, x⟫ • v + δ⁻¹ • (x - ⟪v, x⟫ • v) := rfl

theorem inner_capScale {v : V d} (hv : ‖v‖ = 1) (δ : ℝ) (x : V d) :
    ⟪v, capScale v δ x⟫ = ⟪v, x⟫ := by
  have hvv : ⟪v, v⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hv, one_pow]
  rw [capScale_apply, inner_add_right, real_inner_smul_right, hvv, mul_one,
    real_inner_smul_right, inner_sub_right, real_inner_smul_right, hvv, mul_one, sub_self,
    mul_zero, add_zero]

theorem perp_capScale {v : V d} (hv : ‖v‖ = 1) (δ : ℝ) (x : V d) :
    capScale v δ x - ⟪v, capScale v δ x⟫ • v = δ⁻¹ • (x - ⟪v, x⟫ • v) := by
  rw [inner_capScale hv, capScale_apply, add_sub_cancel_left]

theorem capScale_ne_zero {v : V d} (hv : ‖v‖ = 1) {δ : ℝ} (hδ : δ ≠ 0) {x : V d} (hx : x ≠ 0) :
    capScale v δ x ≠ 0 := by
  intro h0
  have hi : ⟪v, x⟫ = 0 := by
    have := inner_capScale hv δ x
    rw [h0, inner_zero_right] at this
    exact this.symm
  have hp := perp_capScale hv δ x
  rw [h0, inner_zero_right, zero_smul, sub_zero, hi, zero_smul, sub_zero] at hp
  have hx0 : x = 0 := (smul_eq_zero.mp hp.symm).resolve_left (inv_ne_zero hδ)
  exact hx hx0

theorem norm_capScale_le {v : V d} (hv : ‖v‖ = 1) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    ‖capScale v δ‖ ≤ 3 / δ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro x
  rw [capScale_apply]
  have h1 : ‖⟪v, x⟫ • v‖ ≤ ‖x‖ := by
    rw [norm_smul, hv, mul_one, Real.norm_eq_abs]
    calc |⟪v, x⟫| ≤ ‖v‖ * ‖x‖ := abs_real_inner_le_norm v x
      _ = ‖x‖ := by rw [hv, one_mul]
  have h2 : ‖x - ⟪v, x⟫ • v‖ ≤ 2 * ‖x‖ := by
    calc ‖x - ⟪v, x⟫ • v‖ ≤ ‖x‖ + ‖⟪v, x⟫ • v‖ := norm_sub_le _ _
      _ ≤ ‖x‖ + ‖x‖ := add_le_add le_rfl h1
      _ = 2 * ‖x‖ := by ring
  have h3 : ‖δ⁻¹ • (x - ⟪v, x⟫ • v)‖ = δ⁻¹ * ‖x - ⟪v, x⟫ • v‖ := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hδ0.le)]
  calc ‖⟪v, x⟫ • v + δ⁻¹ • (x - ⟪v, x⟫ • v)‖
      ≤ ‖⟪v, x⟫ • v‖ + ‖δ⁻¹ • (x - ⟪v, x⟫ • v)‖ := norm_add_le _ _
    _ = ‖⟪v, x⟫ • v‖ + δ⁻¹ * ‖x - ⟪v, x⟫ • v‖ := by rw [h3]
    _ ≤ ‖x‖ + δ⁻¹ * (2 * ‖x‖) := add_le_add h1 (mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr hδ0.le))
    _ ≤ δ⁻¹ * ‖x‖ + δ⁻¹ * (2 * ‖x‖) := by
        have h1le : 1 ≤ δ⁻¹ := (one_le_inv₀ hδ0).mpr hδ1
        nlinarith [norm_nonneg x]
    _ = 3 / δ * ‖x‖ := by rw [div_eq_mul_inv]; ring

theorem capProto_posHom (v : V d) (P : V d → ℝ) : PosHom (capProto v P) := by
  intro c hc y
  rcases hc.eq_or_lt with rfl | hcpos
  · simp [capProto]
  · simp only [capProto, real_inner_smul_right]
    have hiff : 0 < c * ⟪v, y⟫ ↔ 0 < ⟪v, y⟫ :=
      ⟨fun h => pos_of_mul_pos_right h hcpos.le, fun h => mul_pos hcpos h⟩
    by_cases hy : 0 < ⟪v, y⟫
    · have hcy : 0 < c * ⟪v, y⟫ := hiff.mpr hy
      simp only [hcy, hy, ↓reduceIte]
      have ht : (c * ⟪v, y⟫)⁻¹ • (c • y - (c * ⟪v, y⟫) • v) = (⟪v, y⟫)⁻¹ • (y - ⟪v, y⟫ • v) := by
        rw [show c • y - (c * ⟪v, y⟫) • v = c • (y - ⟪v, y⟫ • v) by module, smul_smul,
          show (c * ⟪v, y⟫)⁻¹ * c = ⟪v, y⟫⁻¹ by field_simp [hcpos.ne', hy.ne']]
      rw [ht]; ring
    · have hcy : ¬ (0 < c * ⟪v, y⟫) := mt hiff.mp hy
      simp only [hcy, hy, ↓reduceIte, mul_zero]

theorem capProto_smooth {v : V d} (_hv : ‖v‖ = 1) {P : V d → ℝ} (hP : ContDiff ℝ ∞ P)
    {y : V d} (hy : y ≠ 0) : ContDiffAt ℝ ∞ (capProto v P) y := by
  by_cases hpos : 0 < ⟪v, y⟫
  · have hev : capProto v P =ᶠ[𝓝 y] fun z =>
        let t := (⟪v, z⟫)⁻¹ • (z - ⟪v, z⟫ • v)
        ⟪v, z⟫ * Real.smoothTransition (2 - 2 * ‖t‖ ^ 2) * P t := by
      filter_upwards [(innerSL ℝ v).continuous.continuousAt.eventually (lt_mem_nhds hpos)] with z hz
      change (if 0 < ⟪v, z⟫ then _ else _) = _
      split_ifs with hzp
      · rfl
      · exact absurd hz hzp
    refine ContDiffAt.congr_of_eventuallyEq ?_ hev
    have hinner : ContDiffAt ℝ ∞ (fun z : V d => ⟪v, z⟫) y := (innerSL ℝ v).contDiff.contDiffAt
    have ht : ContDiffAt ℝ ∞ (fun z : V d => (⟪v, z⟫)⁻¹ • (z - ⟪v, z⟫ • v)) y :=
      (hinner.inv hpos.ne').smul (contDiffAt_id.sub (hinner.smul contDiffAt_const))
    have hsq : ContDiffAt ℝ ∞ (fun z : V d => 2 - 2 * ‖(⟪v, z⟫)⁻¹ • (z - ⟪v, z⟫ • v)‖ ^ 2) y :=
      contDiffAt_const.sub (contDiffAt_const.mul (ht.norm_sq ℝ))
    exact (hinner.mul (Real.smoothTransition.contDiff.contDiffAt.comp y hsq)).mul
      (hP.contDiffAt.comp y ht)
  · push Not at hpos
    by_cases hneg : ⟪v, y⟫ < 0
    · have hev : capProto v P =ᶠ[𝓝 y] fun _ => (0 : ℝ) := by
        filter_upwards [(innerSL ℝ v).continuous.continuousAt.eventually (gt_mem_nhds hneg)] with z hz
        change (if 0 < ⟪v, z⟫ then _ else _) = 0
        change ⟪v, z⟫ < 0 at hz
        split_ifs with hzp
        · linarith
        · rfl
      exact contDiffAt_const.congr_of_eventuallyEq hev
    · have h0 : ⟪v, y⟫ = 0 := le_antisymm hpos (not_lt.mp hneg)
      have hperp_pos : 0 < ‖y - ⟪v, y⟫ • v‖ := by
        rw [h0, zero_smul, sub_zero]; exact norm_pos_iff.mpr hy
      have hopen : 2 * ⟪v, y⟫ < ‖y - ⟪v, y⟫ • v‖ := by linarith
      have hcont : Continuous (fun z : V d => ‖z - ⟪v, z⟫ • v‖ - 2 * ⟪v, z⟫) :=
        (continuous_id.sub ((innerSL ℝ v).continuous.smul continuous_const)).norm.sub
          (continuous_const.mul (innerSL ℝ v).continuous)
      have hev : capProto v P =ᶠ[𝓝 y] fun _ => (0 : ℝ) := by
        filter_upwards [hcont.continuousAt.eventually (lt_mem_nhds (sub_pos.mpr hopen))] with z hz
        dsimp only [capProto]
        split_ifs with hzp
        · have hlt : 2 * ⟪v, z⟫ < ‖z - ⟪v, z⟫ • v‖ := sub_pos.mp hz
          have hnorm : 2 < ‖(⟪v, z⟫)⁻¹ • (z - ⟪v, z⟫ • v)‖ := by
            rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hzp.le), inv_mul_eq_div]
            exact (lt_div_iff₀ hzp).mpr hlt
          have hle : 2 - 2 * ‖(⟪v, z⟫)⁻¹ • (z - ⟪v, z⟫ • v)‖ ^ 2 ≤ 0 := by nlinarith
          rw [Real.smoothTransition.zero_of_nonpos hle, mul_zero, zero_mul]
        · rfl
      exact contDiffAt_const.congr_of_eventuallyEq hev

/-- Rescaled one-sided tangent-hyperplane bump of degree `j` and scale `δ > 0`. -/
def capBump (v : V d) (P : V d → ℝ) (j : ℕ) (δ : ℝ) (x : V d) : ℝ :=
  δ ^ j * capProto v P (capScale v δ x)

/-- Rescaled even tangent-hyperplane bump of degree `j` and scale `δ > 0`. -/
def capBumpEven (v : V d) (P : V d → ℝ) (j : ℕ) (δ : ℝ) (x : V d) : ℝ :=
  capBump v P j δ x + capBump v P j δ (-x)

theorem capBump_posHom (v : V d) (P : V d → ℝ) (j : ℕ) (δ : ℝ) : PosHom (capBump v P j δ) := by
  intro c hc x
  simp only [capBump, map_smul, capProto_posHom v P c hc]; ring

theorem capBumpEven_hom (v : V d) (P : V d → ℝ) (j : ℕ) (δ : ℝ) : Homogeneous (capBumpEven v P j δ) := by
  intro c x
  by_cases hc : 0 ≤ c
  · rw [Real.norm_of_nonneg hc]
    simp only [capBumpEven, show -(c • x) = c • (-x) by module,
      capBump_posHom v P j δ c hc]; ring
  · push Not at hc
    have hnc : 0 ≤ -c := by linarith
    rw [Real.norm_of_nonpos hc.le]
    have h1 : c • x = (-c) • (-x) := by module
    have h2 : -(c • x) = (-c) • x := by module
    dsimp only [capBumpEven]
    rw [h2, h1, capBump_posHom v P j δ (-c) hnc, capBump_posHom v P j δ (-c) hnc]
    ring

theorem capBump_smooth {v : V d} (hv : ‖v‖ = 1) {P : V d → ℝ} (hP : ContDiff ℝ ∞ P)
    (j : ℕ) {δ : ℝ} (hδ : δ ≠ 0) {x : V d} (hx : x ≠ 0) :
    ContDiffAt ℝ ∞ (capBump v P j δ) x :=
  contDiffAt_const.mul ((capProto_smooth hv hP (capScale_ne_zero hv hδ hx)).comp x (capScale v δ).contDiff.contDiffAt)

theorem capBumpEven_smooth {v : V d} (hv : ‖v‖ = 1) {P : V d → ℝ} (hP : ContDiff ℝ ∞ P)
    (j : ℕ) {δ : ℝ} (hδ : δ ≠ 0) {x : V d} (hx : x ≠ 0) :
    ContDiffAt ℝ ∞ (capBumpEven v P j δ) x :=
  (capBump_smooth hv hP j hδ hx).add ((capBump_smooth hv hP j hδ (neg_ne_zero.mpr hx)).comp x contDiffAt_id.neg)

/-- Near `v`, `capBumpEven v P j δ x = ⟪v, x⟫ * P (⟪v, x⟫⁻¹ • (x - ⟪v, x⟫ • v))` identically,
whenever `P` is homogeneous of degree `j`! -/
theorem capBumpEven_eq_near {v : V d} (hv : ‖v‖ = 1) {P : V d → ℝ} {j : ℕ}
    (hPhom : ∀ c : ℝ, ∀ w : V d, P (c • w) = c ^ j * P w) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ x in 𝓝 v, capBumpEven v P j δ x = ⟪v, x⟫ * P ((⟪v, x⟫)⁻¹ • (x - ⟪v, x⟫ • v)) := by
  have hvv : ⟪v, v⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hv, one_pow]
  have h1 : ∀ᶠ x in 𝓝 v, (0 : ℝ) < ⟪v, x⟫ :=
    (innerSL ℝ v).continuous.continuousAt.eventually (lt_mem_nhds (show (0 : ℝ) < ⟪v, v⟫ by rw [hvv]; norm_num))
  have h2 : ∀ᶠ x in 𝓝 v, ‖(⟪v, x⟫)⁻¹ • (x - ⟪v, x⟫ • v)‖ < δ / 2 := by
    have hcont : ContinuousAt (fun x : V d => ‖(⟪v, x⟫)⁻¹ • (x - ⟪v, x⟫ • v)‖) v :=
      (((innerSL ℝ v).continuous.continuousAt.inv₀ (show ⟪v, v⟫ ≠ 0 by rw [hvv]; norm_num)).smul
        (continuousAt_id.sub ((innerSL ℝ v).continuous.continuousAt.smul continuousAt_const))).norm
    have hval : ‖(⟪v, v⟫)⁻¹ • (v - ⟪v, v⟫ • v)‖ = 0 := by rw [hvv, inv_one, one_smul, one_smul, sub_self, norm_zero]
    exact hcont.eventually (gt_mem_nhds (show ‖(⟪v, v⟫)⁻¹ • (v - ⟪v, v⟫ • v)‖ < δ / 2 by rw [hval]; positivity))
  filter_upwards [h1, h2] with x hx1 hx2
  have hneg : ¬ (0 < ⟪v, capScale v δ (-x)⟫) := by
    rw [inner_capScale hv, inner_neg_right]; linarith
  have h2zero : capBump v P j δ (-x) = 0 := by
    dsimp only [capBump, capProto]
    split_ifs with hp
    · exact absurd hp hneg
    · rw [mul_zero]
  have hpos : 0 < ⟪v, capScale v δ x⟫ := by rw [inner_capScale hv]; exact hx1
  have ht_eq : (⟪v, capScale v δ x⟫)⁻¹ • (capScale v δ x - ⟪v, capScale v δ x⟫ • v) =
      δ⁻¹ • ((⟪v, x⟫)⁻¹ • (x - ⟪v, x⟫ • v)) := by
    rw [perp_capScale hv, inner_capScale hv, smul_comm]
  have htnorm : ‖δ⁻¹ • ((⟪v, x⟫)⁻¹ • (x - ⟪v, x⟫ • v))‖ ≤ 1 / 2 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hδ.le), inv_mul_eq_div]
    exact ((div_lt_iff₀ hδ).mpr (by linarith)).le
  have htr : Real.smoothTransition (2 - 2 * ‖δ⁻¹ • ((⟪v, x⟫)⁻¹ • (x - ⟪v, x⟫ • v))‖ ^ 2) = 1 :=
    Real.smoothTransition.one_of_one_le (by nlinarith [norm_nonneg (δ⁻¹ • ((⟪v, x⟫)⁻¹ • (x - ⟪v, x⟫ • v)))])
  dsimp only [capBumpEven]
  rw [h2zero, add_zero]
  dsimp only [capBump, capProto]
  split_ifs with hp
  · rw [ht_eq, inner_capScale hv, htr, mul_one, hPhom δ⁻¹]
    rw [inv_pow]; field_simp [pow_ne_zero j hδ.ne']
  · exact absurd hpos hp

/-- Away from `±v` on `S^{d-1}`, `capBumpEven v P j δ` vanishes identically on a neighborhood
once `δ` is small enough. -/
theorem capBumpEven_zero_near {v w : V d} (hv : ‖v‖ = 1) (hw : ‖w‖ = 1)
    (hne1 : w ≠ v) (hne2 : w ≠ -v) (P : V d → ℝ) (j : ℕ) :
    ∃ δ₀ > 0, ∀ δ, 0 < δ → δ < δ₀ → ∀ᶠ x in 𝓝 w, capBumpEven v P j δ x = 0 := by
  have hperp_ne : w - ⟪v, w⟫ • v ≠ 0 := by
    intro h0
    have hweq : w = ⟪v, w⟫ • v := sub_eq_zero.mp h0
    have hnorm : |⟪v, w⟫| = 1 := by
      have := congrArg norm hweq; rw [hw, norm_smul, hv, mul_one, Real.norm_eq_abs] at this
      exact this.symm
    rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp hnorm with h1 | hm1
    · exact hne1 (by rw [hweq, h1, one_smul])
    · exact hne2 (by rw [hweq, hm1, neg_one_smul])
  have hp_pos : 0 < ‖w - ⟪v, w⟫ • v‖ := norm_pos_iff.mpr hperp_ne
  refine ⟨‖w - ⟪v, w⟫ • v‖ / 2, by positivity, fun δ hδ0 hδ1 => ?_⟩
  have hlt : δ * |⟪v, w⟫| < ‖w - ⟪v, w⟫ • v‖ := by
    have habs : |⟪v, w⟫| ≤ 1 := by
      calc |⟪v, w⟫| ≤ ‖v‖ * ‖w‖ := abs_real_inner_le_norm v w
        _ = 1 := by rw [hv, hw, mul_one]
    nlinarith
  have hcont : Continuous (fun x : V d => ‖x - ⟪v, x⟫ • v‖ - δ * |⟪v, x⟫|) :=
    (continuous_id.sub ((innerSL ℝ v).continuous.smul continuous_const)).norm.sub
      (continuous_const.mul (innerSL ℝ v).continuous.abs)
  filter_upwards [hcont.continuousAt.eventually (lt_mem_nhds (sub_pos.mpr hlt))] with x hx
  have hstrict : δ * |⟪v, x⟫| < ‖x - ⟪v, x⟫ • v‖ := sub_pos.mp hx
  have hzero_side : ∀ y : V d, δ * |⟪v, y⟫| < ‖y - ⟪v, y⟫ • v‖ → capBump v P j δ y = 0 := by
    intro y hy
    dsimp only [capBump, capProto]
    split_ifs with hyp
    · rw [inner_capScale hv] at hyp
      rw [perp_capScale hv, inner_capScale hv, smul_comm]
      have hgt1 : 1 < ‖δ⁻¹ • ((⟪v, y⟫)⁻¹ • (y - ⟪v, y⟫ • v))‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hδ0.le),
          Real.norm_of_nonneg (inv_nonneg.mpr hyp.le), ← mul_assoc, ← mul_inv, inv_mul_eq_div,
          lt_div_iff₀ (mul_pos hδ0 hyp), one_mul]
        rw [abs_of_pos hyp] at hy; linarith
      have htr : Real.smoothTransition (2 - 2 * ‖δ⁻¹ • ((⟪v, y⟫)⁻¹ • (y - ⟪v, y⟫ • v))‖ ^ 2) = 0 :=
        Real.smoothTransition.zero_of_nonpos (by nlinarith)
      rw [htr, mul_zero, zero_mul, mul_zero]
    · simp
  have hneg_strict : δ * |⟪v, -x⟫| < ‖-x - ⟪v, -x⟫ • v‖ := by
    rw [inner_neg_right, abs_neg, show -x - (-⟪v, x⟫) • v = -(x - ⟪v, x⟫ • v) by module, norm_neg]
    exact hstrict
  simp only [capBumpEven, hzero_side x hstrict, hzero_side (-x) hneg_strict, add_zero]

/-- **Universal `O(δ^{j - r})` ambient `iteratedFDeriv` bound** on `S^{d-1}` for `capBumpEven`! -/
theorem capBumpEven_deriv_bound {v : V d} (hv : ‖v‖ = 1) {P : V d → ℝ} (hP : ContDiff ℝ ∞ P)
    (j r : ℕ) (hrj : r ≤ j) :
    ∃ C : ℝ, 0 < C ∧ ∀ δ, 0 < δ → δ ≤ 1 / 4 → ∀ x ∈ Metric.sphere (0 : V d) 1,
      ‖iteratedFDeriv ℝ r (capBumpEven v P j δ) x‖ ≤ C * δ ^ (j - r) := by
  let K : Set (V d) := Metric.closedBall (0 : V d) 3 \ Metric.ball (0 : V d) (1 / 2)
  have hK : IsCompact K := (isCompact_closedBall (0 : V d) 3).diff Metric.isOpen_ball
  have hneK : ∀ y ∈ K, y ≠ 0 := by
    intro y hy h0; subst h0; simp [K] at hy
  have hcont : ContinuousOn (fun y => ‖iteratedFDeriv ℝ r (capProto v P) y‖) K := fun y hy =>
    ((capProto_smooth hv hP (hneK y hy)).iteratedFDeriv_right (m := (1 : ℕ∞ω)) (by simp)).continuousAt.norm.continuousWithinAt
  obtain ⟨M, hM0, hMb⟩ : ∃ M : ℝ, 0 < M ∧ ∀ y ∈ K, ‖iteratedFDeriv ℝ r (capProto v P) y‖ ≤ M := by
    rcases K.eq_empty_or_nonempty with hemp | hne
    · exact ⟨1, one_pos, fun y hy => by simp [hemp] at hy⟩
    · obtain ⟨y₀, _, hy₀⟩ := hK.exists_isMaxOn hne hcont
      exact ⟨max 1 ‖iteratedFDeriv ℝ r (capProto v P) y₀‖, by positivity,
        fun y hy => (hy₀ hy).trans (le_max_right _ _)⟩
  refine ⟨2 * 3 ^ r * M, by positivity, fun δ hδ0 hδ1 x hx => ?_⟩
  have hside (u : V d) (hu : u ∈ Metric.sphere (0 : V d) 1) :
      ‖iteratedFDeriv ℝ r (capBump v P j δ) u‖ ≤ 3 ^ r * M * δ ^ (j - r) := by
    have hu1 : ‖u‖ = 1 := by simpa [Metric.mem_sphere] using hu
    have hu_ne : u ≠ 0 := by intro h0; rw [h0, norm_zero] at hu1; norm_num at hu1
    by_cases hcone : 0 < ⟪v, u⟫ ∧ ‖u - ⟪v, u⟫ • v‖ < 2 * δ * ⟪v, u⟫
    · have hpyth : ‖u - ⟪v, u⟫ • v‖ ^ 2 + ⟪v, u⟫ ^ 2 = 1 := by
        have hvv : ⟪v, v⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hv, one_pow]
        rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
          real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
          real_inner_comm u v, real_inner_self_eq_norm_sq, hu1, hvv]
        ring
      have hi_lo : 1 / 2 ≤ ⟪v, u⟫ := by
        have hsq : ‖u - ⟪v, u⟫ • v‖ ^ 2 ≤ (1 / 2 * ⟪v, u⟫) ^ 2 := by
          have h1 : ‖u - ⟪v, u⟫ • v‖ ≤ 1 / 2 * ⟪v, u⟫ := by nlinarith [hcone.1, hcone.2, hδ1]
          nlinarith [norm_nonneg (u - ⟪v, u⟫ • v), hcone.1]
        nlinarith [hcone.1]
      have hscale_in : capScale v δ u ∈ K := by
        have hpyth2 : ‖capScale v δ u‖ ^ 2 = ⟪v, u⟫ ^ 2 + ‖δ⁻¹ • (u - ⟪v, u⟫ • v)‖ ^ 2 := by
          have hvv : ⟪v, v⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hv, one_pow]
          have horth : ⟪v, u - ⟪v, u⟫ • v⟫ = 0 := by
            rw [inner_sub_right, real_inner_smul_right, hvv, mul_one, sub_self]
          have horth' : ⟪u - ⟪v, u⟫ • v, v⟫ = 0 := (real_inner_comm _ _).trans horth
          rw [capScale_apply, ← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right,
            inner_add_right, real_inner_smul_left, real_inner_smul_right, hvv,
            real_inner_smul_left, real_inner_smul_right, horth,
            real_inner_smul_left, real_inner_smul_right, horth', real_inner_self_eq_norm_sq]
          ring
        have hi_hi : ⟪v, u⟫ ≤ 1 := by
          have := abs_real_inner_le_norm v u; rw [hv, hu1, mul_one] at this; exact (abs_le.mp this).2
        have hperp2 : ‖δ⁻¹ • (u - ⟪v, u⟫ • v)‖ ≤ 2 := by
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hδ0.le), inv_mul_eq_div]
          exact ((div_lt_iff₀ hδ0).mpr (by nlinarith [hcone.2, hi_hi])).le
        refine ⟨?_, ?_⟩
        · rw [Metric.mem_closedBall, dist_zero_right]
          nlinarith [norm_nonneg (capScale v δ u), norm_nonneg (δ⁻¹ • (u - ⟪v, u⟫ • v))]
        · rw [Metric.mem_ball, dist_zero_right, not_lt]
          nlinarith [norm_nonneg (capScale v δ u), sq_nonneg ‖δ⁻¹ • (u - ⟪v, u⟫ • v)‖]
      have hcomp : iteratedFDeriv ℝ r (capBump v P j δ) u =
          δ ^ j • ((iteratedFDeriv ℝ r (capProto v P) (capScale v δ u)).compContinuousLinearMap
            (fun _ => capScale v δ)) := by
        have hfun : capBump v P j δ = fun z => δ ^ j • (capProto v P ∘ capScale v δ) z := rfl
        have h1 := iteratedFDeriv_const_smul_apply (f := capProto v P ∘ capScale v δ) (i := r) (a := δ ^ j)
          (((capProto_smooth hv hP (capScale_ne_zero hv hδ0.ne' hu_ne)).comp u (capScale v δ).contDiff.contDiffAt).of_le (by simp))
        have h2 := iteratedFDeriv_comp_clm_at (capScale v δ) r
          ((capProto_smooth hv hP (capScale_ne_zero hv hδ0.ne' hu_ne)).of_le (by simp))
        rw [hfun]
        exact h1.trans (congrArg (δ ^ j • ·) h2)
      rw [hcomp, norm_smul, Real.norm_of_nonneg (by positivity)]
      have hbd := (iteratedFDeriv ℝ r (capProto v P) (capScale v δ u)).norm_compContinuousLinearMap_le
        (fun _ : Fin r => capScale v δ)
      have hprod : ∏ _i : Fin r, ‖capScale v δ‖ ≤ (3 / δ) ^ r := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        exact pow_le_pow_left₀ (norm_nonneg _) (norm_capScale_le hv hδ0 (by linarith)) r
      have hpow : δ ^ j * (3 / δ) ^ r = 3 ^ r * δ ^ (j - r) := by
        rw [div_pow, ← mul_div_assoc, mul_comm (δ ^ j), mul_div_assoc, div_eq_mul_inv,
          ← pow_sub₀ _ hδ0.ne' hrj]
      calc δ ^ j * ‖(iteratedFDeriv ℝ r (capProto v P) (capScale v δ u)).compContinuousLinearMap (fun _ => capScale v δ)‖
          ≤ δ ^ j * (‖iteratedFDeriv ℝ r (capProto v P) (capScale v δ u)‖ * ∏ _i : Fin r, ‖capScale v δ‖) :=
            mul_le_mul_of_nonneg_left hbd (by positivity)
        _ ≤ δ ^ j * (M * (3 / δ) ^ r) :=
            mul_le_mul_of_nonneg_left (mul_le_mul (hMb _ hscale_in) hprod (by positivity) hM0.le) (by positivity)
        _ = (δ ^ j * (3 / δ) ^ r) * M := by ring
        _ = 3 ^ r * M * δ ^ (j - r) := by rw [hpow]; ring
    · have hev0 : capBump v P j δ =ᶠ[𝓝 u] fun _ => (0 : ℝ) := by
        by_cases hle0 : ⟪v, u⟫ < 0
        · filter_upwards [(innerSL ℝ v).continuous.continuousAt.eventually (gt_mem_nhds hle0)] with z hz
          dsimp only [capBump, capProto]
          rw [inner_capScale hv]
          change ⟪v, z⟫ < 0 at hz
          split_ifs with hzp
          · linarith
          · rw [mul_zero]
        · push Not at hle0
          have hbig : δ * ⟪v, u⟫ < ‖u - ⟪v, u⟫ • v‖ := by
            rcases hle0.eq_or_lt with heq | hpos
            · rw [← heq, mul_zero, zero_smul, sub_zero]; exact norm_pos_iff.mpr hu_ne
            · have hge : 2 * δ * ⟪v, u⟫ ≤ ‖u - ⟪v, u⟫ • v‖ := not_lt.mp (fun h => hcone ⟨hpos, h⟩)
              nlinarith
          have hcont_c : Continuous (fun z : V d => ‖z - ⟪v, z⟫ • v‖ - δ * ⟪v, z⟫) :=
            (continuous_id.sub ((innerSL ℝ v).continuous.smul continuous_const)).norm.sub
              (continuous_const.mul (innerSL ℝ v).continuous)
          filter_upwards [hcont_c.continuousAt.eventually (lt_mem_nhds (sub_pos.mpr hbig))] with z hz
          dsimp only [capBump, capProto]
          split_ifs with hzp
          · rw [inner_capScale hv] at hzp
            rw [perp_capScale hv, inner_capScale hv, smul_comm]
            have hlt : δ * ⟪v, z⟫ < ‖z - ⟪v, z⟫ • v‖ := sub_pos.mp hz
            have hgt1 : 1 < ‖δ⁻¹ • ((⟪v, z⟫)⁻¹ • (z - ⟪v, z⟫ • v))‖ := by
              rw [norm_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hδ0.le),
                Real.norm_of_nonneg (inv_nonneg.mpr hzp.le), ← mul_assoc, ← mul_inv,
                inv_mul_eq_div, lt_div_iff₀ (mul_pos hδ0 hzp), one_mul]
              linarith
            rw [Real.smoothTransition.zero_of_nonpos (by nlinarith), mul_zero, zero_mul, mul_zero]
          · simp
      have hzero : iteratedFDeriv ℝ r (fun _ : V d => (0 : ℝ)) u = 0 := by
        cases r with
        | zero => ext v; simp
        | succ m => exact congrFun (iteratedFDeriv_const_of_ne (Nat.succ_ne_zero m) (0 : ℝ)) u
      rw [(hev0.iteratedFDeriv ℝ r).eq_of_nhds, hzero, norm_zero]
      positivity
  have hneg_x : -x ∈ Metric.sphere (0 : V d) 1 := by simpa [Metric.mem_sphere] using hx
  have hx_ne : x ≠ 0 := by intro h0; simp [h0] at hx
  have hadd : iteratedFDeriv ℝ r (capBumpEven v P j δ) x =
      iteratedFDeriv ℝ r (capBump v P j δ) x + iteratedFDeriv ℝ r (fun z => capBump v P j δ (-z)) x :=
    iteratedFDeriv_add_apply ((capBump_smooth hv hP j hδ0.ne' hx_ne).of_le (by simp))
      (((capBump_smooth hv hP j hδ0.ne' (neg_ne_zero.mpr hx_ne)).comp x contDiffAt_id.neg).of_le (by simp))
  have hneg_norm : ‖iteratedFDeriv ℝ r (fun z => capBump v P j δ (-z)) x‖ ≤
      ‖iteratedFDeriv ℝ r (capBump v P j δ) (-x)‖ := by
    let N : V d →L[ℝ] V d := -ContinuousLinearMap.id ℝ (V d)
    have hcomp := iteratedFDeriv_comp_clm_at N r
      ((capBump_smooth hv hP j hδ0.ne' (neg_ne_zero.mpr hx_ne)).of_le (by simp))
    change ‖iteratedFDeriv ℝ r (capBump v P j δ ∘ N) x‖ ≤ _
    rw [hcomp]
    have hN : ‖N‖ ≤ 1 := by
      rw [show N = -ContinuousLinearMap.id ℝ (V d) from rfl, norm_neg]
      exact ContinuousLinearMap.norm_id_le
    have hprod : ∏ _i : Fin r, ‖N‖ ≤ 1 := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      exact pow_le_one₀ (norm_nonneg _) hN
    calc ‖(iteratedFDeriv ℝ r (capBump v P j δ) (N x)).compContinuousLinearMap (fun _ => N)‖
        ≤ ‖iteratedFDeriv ℝ r (capBump v P j δ) (-x)‖ * ∏ _i : Fin r, ‖N‖ :=
          (iteratedFDeriv ℝ r (capBump v P j δ) (-x)).norm_compContinuousLinearMap_le (fun _ => N)
      _ ≤ ‖iteratedFDeriv ℝ r (capBump v P j δ) (-x)‖ * 1 :=
          mul_le_mul_of_nonneg_left hprod (norm_nonneg _)
      _ = ‖iteratedFDeriv ℝ r (capBump v P j δ) (-x)‖ := mul_one _
  rw [hadd]
  calc ‖iteratedFDeriv ℝ r (capBump v P j δ) x + iteratedFDeriv ℝ r (fun z => capBump v P j δ (-z)) x‖
      ≤ ‖iteratedFDeriv ℝ r (capBump v P j δ) x‖ + ‖iteratedFDeriv ℝ r (fun z => capBump v P j δ (-z)) x‖ :=
        norm_add_le _ _
    _ ≤ 3 ^ r * M * δ ^ (j - r) + 3 ^ r * M * δ ^ (j - r) :=
        add_le_add (hside x hx) (hneg_norm.trans (hside (-x) hneg_x))
    _ = 2 * 3 ^ r * M * δ ^ (j - r) := by ring

/-- For any degree `j ≥ m + 1` and `0 < α < 1`, shrinking `δ → 0⁺` makes `capBumpEven v P j δ`
arbitrarily small in `C^{m,α}(S^{d-1})` (both `C^m` norm and `α`-Hölder seminorm), while keeping
the fixed polynomial `P` untouched! -/
theorem capBumpEven_holder_small {v : V d} (hv : ‖v‖ = 1) {P : V d → ℝ} (hP : ContDiff ℝ ∞ P)
    {m j : ℕ} (hmj : m + 1 ≤ j) {α ε : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hε : 0 < ε) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ δ₀ ≤ 1 / 4 ∧ ∀ δ, 0 < δ → δ < δ₀ →
      (∀ x ∈ Metric.sphere (0 : V d) 1, ∀ r ≤ m, ‖iteratedFDeriv ℝ r (capBumpEven v P j δ) x‖ < ε) ∧
      (∀ x ∈ Metric.sphere (0 : V d) 1, ∀ y ∈ Metric.sphere (0 : V d) 1, x ≠ y →
        ‖iteratedFDeriv ℝ m (capBumpEven v P j δ) x - iteratedFDeriv ℝ m (capBumpEven v P j δ) y‖ /
          dist x y ^ α < ε) := by
  have hC : ∀ r : Fin (m + 2), ∃ C : ℝ, 0 < C ∧ ∀ δ, 0 < δ → δ ≤ 1 / 4 →
      ∀ x ∈ Metric.sphere (0 : V d) 1, ‖iteratedFDeriv ℝ r.val (capBumpEven v P j δ) x‖ ≤ C * δ ^ (j - r.val) :=
    fun r => capBumpEven_deriv_bound hv hP j r.val (by omega)
  choose C hC_pos hC_bd using hC
  let Cmax : ℝ := Finset.univ.sup' Finset.univ_nonempty C
  have hCmax_pos : 0 < Cmax := (hC_pos ⟨0, by omega⟩).trans_le (Finset.le_sup' C (Finset.mem_univ _))
  have hC_le (r : Fin (m + 2)) : C r ≤ Cmax := Finset.le_sup' C (Finset.mem_univ r)
  let Kmax : ℝ := max (2 ^ (m + 1) * Cmax) (2 * Cmax)
  have hKmax_pos : 0 < Kmax := lt_max_of_lt_right (by positivity)
  have h1a : 0 < 1 - α := sub_pos.mpr hα1
  let ρ : ℝ := (ε / (2 * Kmax)) ^ ((1 - α)⁻¹)
  have hρ_pos : 0 < ρ := Real.rpow_pos_of_pos (by positivity) _
  let δ₀ : ℝ := min (min (1 / 4) ρ) (ε / (2 * Cmax))
  have hδ₀_pos : 0 < δ₀ := lt_min (lt_min (by norm_num) hρ_pos) (by positivity)
  refine ⟨δ₀, hδ₀_pos, (min_le_left _ _).trans (min_le_left _ _), fun δ hδ0 hδlt => ?_⟩
  have hδ14 : δ ≤ 1 / 4 := (hδlt.le).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hδ_lt_ρ : δ < ρ := hδlt.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hδ_lt_eps : Cmax * δ < ε := by
    have h1 : δ < ε / (2 * Cmax) := hδlt.trans_le (min_le_right _ _)
    have h2 := (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * Cmax)).mp h1
    nlinarith
  have hB_le (r : ℕ) (hr : r ≤ m) (x : V d) (hx : x ∈ Metric.sphere (0 : V d) 1) :
      ‖iteratedFDeriv ℝ r (capBumpEven v P j δ) x‖ ≤ Cmax * δ := by
    have h1 := hC_bd ⟨r, by omega⟩ δ hδ0 hδ14 x hx
    have hpow : δ ^ (j - r) ≤ δ ^ 1 := pow_le_pow_of_le_one hδ0.le (by linarith) (by omega)
    calc ‖iteratedFDeriv ℝ r (capBumpEven v P j δ) x‖
        ≤ C ⟨r, by omega⟩ * δ ^ (j - r) := h1
      _ ≤ Cmax * δ ^ 1 := mul_le_mul (hC_le ⟨r, by omega⟩) hpow (by positivity) hCmax_pos.le
      _ = Cmax * δ := by rw [pow_one]
  have hB1 (x : V d) (hx : x ∈ Metric.sphere (0 : V d) 1) :
      ‖iteratedFDeriv ℝ (m + 1) (capBumpEven v P j δ) x‖ ≤ Cmax := by
    have h1 := hC_bd ⟨m + 1, by omega⟩ δ hδ0 hδ14 x hx
    have hpow : δ ^ (j - (m + 1)) ≤ 1 := pow_le_one₀ hδ0.le (by linarith)
    calc ‖iteratedFDeriv ℝ (m + 1) (capBumpEven v P j δ) x‖
        ≤ C ⟨m + 1, by omega⟩ * δ ^ (j - (m + 1)) := h1
      _ ≤ Cmax * 1 := mul_le_mul (hC_le ⟨m + 1, by omega⟩) hpow (by positivity) hCmax_pos.le
      _ = Cmax := mul_one _
  refine ⟨fun x hx r hr => (hB_le r hr x hx).trans_lt hδ_lt_eps, fun x hx y hy hxy => ?_⟩
  have hsem := holder_seminorm_of_posHom_bounds (capBumpEven_hom v P j δ).posHom
    (fun z hz => capBumpEven_smooth hv hP j hδ0.ne' hz) hα0 hα1 hδ0 (by linarith)
    (by positivity) hCmax_pos.le (fun u hu => hB_le m le_rfl u hu) hB1 x hx y hy hxy
  have hpow_eq : (Cmax * δ) * δ ^ (-α) = Cmax * δ ^ (1 - α) := by
    calc (Cmax * δ) * δ ^ (-α) = Cmax * (δ ^ (1 : ℝ) * δ ^ (-α)) := by rw [Real.rpow_one]; ring
      _ = Cmax * δ ^ (1 + -α) := by rw [← Real.rpow_add hδ0]
      _ = Cmax * δ ^ (1 - α) := by rw [show (1 : ℝ) + -α = 1 - α by ring]
  have hmax_eq : max (2 ^ (m + 1) * Cmax * δ ^ (1 - α)) (2 * (Cmax * δ) * δ ^ (-α)) =
      Kmax * δ ^ (1 - α) := by
    rw [show 2 * (Cmax * δ) * δ ^ (-α) = 2 * Cmax * δ ^ (1 - α) by rw [mul_assoc, hpow_eq]; ring]
    exact (max_mul_of_nonneg _ _ (Real.rpow_nonneg hδ0.le _)).symm
  rw [hmax_eq] at hsem
  have hsmall : Kmax * δ ^ (1 - α) < ε := by
    have hlt1 : δ ^ (1 - α) < ρ ^ (1 - α) := Real.rpow_lt_rpow hδ0.le hδ_lt_ρ h1a
    have hρ_pow : ρ ^ (1 - α) = ε / (2 * Kmax) := by
      dsimp only [ρ]; rw [← Real.rpow_mul (by positivity), inv_mul_cancel₀ h1a.ne', Real.rpow_one]
    rw [hρ_pow] at hlt1
    have h2 : Kmax * δ ^ (1 - α) < Kmax * (ε / (2 * Kmax)) := mul_lt_mul_of_pos_left hlt1 hKmax_pos
    have h3 : Kmax * (ε / (2 * Kmax)) = ε / 2 := by field_simp [hKmax_pos.ne']
    linarith
  exact hsem.trans_lt hsmall

end MinkowskiBilliard.V4
