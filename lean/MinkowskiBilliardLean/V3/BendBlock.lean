module

public import MinkowskiBilliardLean.V3.ConvexPatch

/-! Concrete geometric realization, strict support, and frame transport of
    `PlanarFlip` (2 edges, 1 internal vertex) and `QuarterBend` (7 edges, 6 internal vertices)
    in any cleared gap `[A, B]` of `PerturbedGrid` (Section 5 & Section 7.2). -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
namespace MinkowskiBilliard.V3

open Real

section BendBlocks

variable {m : ℕ} [NeZero m]

/-! ### 1. PlanarFlip: 2 planar edges replacing chord `[A, B]` -/

def pFlipDir (α θ : ℝ) (j : Fin 2) : E m :=
  if j.val = 0 then dir2 (α - θ) else dir2 (α + θ)

def pFlipLen (L θ : ℝ) : ℝ := L / (2 * cos θ)

def pFlipMid (A : E m) (α L θ : ℝ) : E m :=
  A + pFlipLen L θ • dir2 (α - θ)

theorem pFlip_sum (A : E m) (α L θ : ℝ) (hc : cos θ ≠ 0) :
    pFlipMid A α L θ + pFlipLen L θ • dir2 (α + θ) = A + L • dir2 α := by
  unfold pFlipMid pFlipLen
  have hsum : dir2 (m := m) (α - θ) + dir2 (α + θ) = (2 * cos θ) • dir2 α := by
    rw [dir2_sub, dir2_add]; module
  rw [add_assoc, ← smul_add, hsum, smul_smul, div_mul_cancel₀ L (mul_ne_zero two_ne_zero hc)]

theorem pFlip_normal (α θ : ℝ) :
    pFlipDir (m := m) α θ 0 - pFlipDir α θ 1 = (2 * sin θ) • (-left2 α) := by
  simp only [pFlipDir, Fin.val_zero, ↓reduceIte, Fin.val_one, one_ne_zero]
  rw [dir2_sub, dir2_add]; module

theorem pFlip_transport (α θ : ℝ) (hsin : sin θ ≠ 0) :
    refl (pFlipDir (m := m) α θ 0) (pFlipDir α θ 1) (left2 (α - θ)) = -left2 (α + θ) ∧
    ∀ w : E m, inner ℝ (e0 (m := m)) w = 0 → inner ℝ (e1 (m := m)) w = 0 →
      refl (pFlipDir (m := m) α θ 0) (pFlipDir α θ 1) w = w := by
  have hne : dir2 (m := m) (α - θ) ≠ dir2 (α + θ) := by
    intro h
    have hd : dir2 (m := m) (α - θ) - dir2 (α + θ) = 0 := sub_eq_zero.mpr h
    have hnorm := pFlip_normal (m := m) α θ
    simp only [pFlipDir, Fin.val_zero, ↓reduceIte, Fin.val_one, one_ne_zero] at hnorm
    rw [hd] at hnorm
    have h1 := congrArg (inner ℝ (left2 (m := m) α)) hnorm.symm
    rw [inner_smul_right, inner_neg_right, left2_norm_sq, inner_zero_right] at h1
    exact hsin (by linarith)
  simp only [pFlipDir, Fin.val_zero, ↓reduceIte, Fin.val_one, one_ne_zero]
  refine ⟨refl_planar hne, fun w hw0 hw1 => ?_⟩
  have h0 : inner ℝ (dir2 (m := m) (α - θ)) w = 0 :=
    inner_dir2_of_orth (by rw [real_inner_comm]; exact hw0) (by rw [real_inner_comm]; exact hw1) (α - θ)
  have h1 : inner ℝ (dir2 (m := m) (α + θ)) w = 0 :=
    inner_dir2_of_orth (by rw [real_inner_comm]; exact hw0) (by rw [real_inner_comm]; exact hw1) (α + θ)
  unfold refl
  rw [inner_sub_left, h1, h0, sub_self, mul_zero, zero_div, zero_smul, sub_zero]

theorem pFlip_mid_tendsto (A : E m) (α L : ℝ) :
    Tendsto (fun θ => pFlipMid A α L θ) (𝓝[>] 0) (𝓝 (A + (L / 2) • dir2 α)) := by
  have hc : Tendsto (fun θ : ℝ => L / (2 * cos θ)) (𝓝[>] 0) (𝓝 (L / 2)) := by
    have h1 : ContinuousAt (fun θ : ℝ => L / (2 * cos θ)) 0 :=
      continuousAt_const.div (continuousAt_const.mul continuous_cos.continuousAt) (by simp)
    simpa using h1.tendsto.mono_left nhdsWithin_le_nhds
  have hd : Tendsto (fun θ : ℝ => dir2 (m := m) (α - θ)) (𝓝[>] 0) (𝓝 (dir2 α)) := by
    have h1 : Continuous (fun θ : ℝ => dir2 (m := m) (α - θ)) := by
      unfold dir2; fun_prop
    simpa using (h1.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  exact tendsto_const_nhds.add (hc.smul hd)

/-! ### 2. QuarterBend: 7 edges, 6 internal vertices replacing chord `[A, B]` -/

def qA (j : Fin 7) : ℝ :=
  match j.val with
  | 0 => -3
  | 1 => -2
  | 2 => -1
  | 3 => 0
  | 4 => 1
  | 5 => 2
  | _ => 3

def qB (j : Fin 7) : ℝ :=
  match j.val with
  | 0 => 0
  | 1 => 1
  | 2 => 0
  | 3 => -1
  | 4 => 0
  | 5 => 1
  | _ => 0

def qLimPt (α s : ℝ) (w : E m) (j : Fin 7) : E m :=
  qA j • left2 α + (qB j * s * (1 - √2)) • w

theorem qDir_unit {α θ s : ℝ} {w : E m} (hs : s ^ 2 = 1)
    (hw : inner ℝ w w = 1) (hwe0 : inner ℝ w e0 = 0) (hwe1 : inner ℝ w e1 = 0) (j : Fin 7) :
    inner ℝ (qDir α θ s w j) (qDir α θ s w j) = 1 := by
  fin_cases j
  · exact dir2_norm_sq _
  · exact dblC_norm_sq hs hw hwe0 hwe1
  · exact dir2_norm_sq _
  · exact dblC_norm_sq (by nlinarith) hw hwe0 hwe1
  · exact dir2_norm_sq _
  · exact dblC_norm_sq hs hw hwe0 hwe1
  · exact dir2_norm_sq _

private theorem tendsto_dblK : Tendsto dblK (𝓝[>] (0 : ℝ)) (𝓝 (1 - √2)) := by
  have hnum : Continuous (fun θ : ℝ => cos θ - √2) := continuous_cos.sub continuous_const
  have hden : Continuous (fun θ : ℝ => 1 + sin θ ^ 2) := continuous_const.add (continuous_sin.pow 2)
  have hc : ContinuousAt dblK 0 := by
    unfold dblK
    exact hnum.continuousAt.div hden.continuousAt (by norm_num)
  have hval : dblK 0 = 1 - √2 := by
    unfold dblK
    norm_num
  rw [← hval]
  exact hc.tendsto.mono_left nhdsWithin_le_nhds

theorem qDir_tendsto_dir2 (α s : ℝ) (w : E m) (j : Fin 7) :
    Tendsto (fun θ => qDir α θ s w j) (𝓝[>] 0) (𝓝 (dir2 α)) := by
  have hd (c : ℝ) : Tendsto (fun θ : ℝ => dir2 (m := m) (α + c * θ)) (𝓝[>] 0) (𝓝 (dir2 α)) := by
    have hc : Continuous (fun θ : ℝ => dir2 (m := m) (α + c * θ)) := by unfold dir2; fun_prop
    simpa using (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  have hK : Tendsto dblK (𝓝[>] (0 : ℝ)) (𝓝 (1 - √2)) := tendsto_dblK
  have hS : Tendsto sin (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa using (continuous_sin.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  have hC : Tendsto cos (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    simpa using (continuous_cos.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  have hZ : Tendsto dblZ (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    unfold dblZ
    simpa using hS.mul hK
  have hX : Tendsto dblX (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    unfold dblX
    simpa using hC.sub (hS.mul hZ)
  have hdbc (c t : ℝ) : Tendsto (fun θ => dblC (α + c * θ) θ t w) (𝓝[>] 0) (𝓝 (dir2 α)) := by
    unfold dblC
    simpa using (hX.smul (hd c)).add ((hZ.const_mul t).smul tendsto_const_nhds)
  fin_cases j
  · simpa [qDir, sub_eq_add_neg, neg_mul] using hd (-3)
  · simpa [qDir, sub_eq_add_neg, neg_mul] using hdbc (-2) s
  · simpa [qDir, sub_eq_add_neg, neg_mul] using hd (-1)
  · simpa [qDir] using hdbc 0 (-s)
  · simpa [qDir] using hd 1
  · simpa [qDir] using hdbc 2 s
  · simpa [qDir] using hd 3

/-- Rescaled chord deviations `(sin θ)⁻¹ • (qDir j - dir2 α) → qLimPt j` as `θ → 0+`. -/
theorem qDir_dev_tendsto (α s : ℝ) (w : E m) (j : Fin 7) :
    Tendsto (fun θ => (sin θ)⁻¹ • (qDir α θ s w j - dir2 α)) (𝓝[>] 0) (𝓝 (qLimPt α s w j)) := by
  have hsin_ne : ∀ᶠ θ in 𝓝[>] (0 : ℝ), sin θ ≠ 0 := by
    filter_upwards [Ioo_mem_nhdsGT pi_pos] with θ hθ
    exact (sin_pos_of_pos_of_lt_pi hθ.1 hθ.2).ne'
  have hS : Tendsto sin (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa using (continuous_sin.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  have hC : Tendsto cos (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    simpa using (continuous_cos.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  have hK : Tendsto dblK (𝓝[>] (0 : ℝ)) (𝓝 (1 - √2)) := tendsto_dblK
  have hle_ne : 𝓝[>] (0 : ℝ) ≤ 𝓝[≠] (0 : ℝ) :=
    nhdsWithin_mono 0 fun _ hx => ne_of_gt hx
  have hsin_slope : Tendsto (fun θ : ℝ => sin θ / θ) (𝓝[>] 0) (𝓝 1) := by
    have h2 : HasDerivAt sin 1 0 := by simpa using hasDerivAt_sin 0
    have hq := (hasDerivAt_iff_tendsto_slope_zero.mp h2).mono_left hle_ne
    exact hq.congr fun x => by simp [smul_eq_mul, div_eq_inv_mul]
  have hratio_sin (c : ℝ) : Tendsto (fun θ => sin (c * θ) / sin θ) (𝓝[>] 0) (𝓝 c) := by
    have h1 : HasDerivAt (fun θ : ℝ => sin (c * θ)) c 0 := by
      have hc : HasDerivAt (fun θ : ℝ => c * θ) c 0 := by
        have h := (hasDerivAt_id' (0 : ℝ)).const_mul c
        rwa [mul_one] at h
      have hs : HasDerivAt (fun θ : ℝ => sin (c * θ)) (cos (c * 0) * c) 0 :=
        HasDerivAt.comp (0 : ℝ) (hasDerivAt_sin (c * 0)) hc
      rwa [mul_zero, cos_zero, one_mul] at hs
    have hq1 : Tendsto (fun θ : ℝ => sin (c * θ) / θ) (𝓝[>] 0) (𝓝 c) :=
      ((hasDerivAt_iff_tendsto_slope_zero.mp h1).mono_left hle_ne).congr fun x => by
        simp [smul_eq_mul, div_eq_inv_mul]
    have hdiv := hq1.div hsin_slope one_ne_zero
    simp only [div_one] at hdiv
    refine hdiv.congr' ?_
    filter_upwards [self_mem_nhdsWithin, hsin_ne] with θ hθ hne
    have hθne : θ ≠ 0 := hθ.ne'
    dsimp only [Pi.div_apply]
    field_simp [hθne, hne]
  have hratio_cos (c : ℝ) : Tendsto (fun θ => (cos (c * θ) - 1) / sin θ) (𝓝[>] 0) (𝓝 0) := by
    have h1 : HasDerivAt (fun θ : ℝ => cos (c * θ)) 0 0 := by
      have hc : HasDerivAt (fun θ : ℝ => c * θ) c 0 := by
        have h := (hasDerivAt_id' (0 : ℝ)).const_mul c
        rwa [mul_one] at h
      have hs : HasDerivAt (fun θ : ℝ => cos (c * θ)) (-sin (c * 0) * c) 0 :=
        HasDerivAt.comp (0 : ℝ) (hasDerivAt_cos (c * 0)) hc
      rwa [mul_zero, sin_zero, neg_zero, zero_mul] at hs
    have hq1 : Tendsto (fun θ : ℝ => (cos (c * θ) - 1) / θ) (𝓝[>] 0) (𝓝 0) :=
      ((hasDerivAt_iff_tendsto_slope_zero.mp h1).mono_left hle_ne).congr fun x => by
        simp [smul_eq_mul, div_eq_inv_mul]
    have hdiv := hq1.div hsin_slope one_ne_zero
    simp only [zero_div] at hdiv
    refine hdiv.congr' ?_
    filter_upwards [self_mem_nhdsWithin, hsin_ne] with θ hθ hne
    have hθne : θ ≠ 0 := hθ.ne'
    dsimp only [Pi.div_apply]
    field_simp [hθne, hne]
  have hdir_dev (c : ℝ) :
      Tendsto (fun θ => (sin θ)⁻¹ • (dir2 (m := m) (α + c * θ) - dir2 α)) (𝓝[>] 0) (𝓝 (c • left2 α)) := by
    have heq : ∀ θ, (sin θ)⁻¹ • (dir2 (m := m) (α + c * θ) - dir2 α) =
        ((cos (c * θ) - 1) / sin θ) • dir2 α + (sin (c * θ) / sin θ) • left2 α := by
      intro θ
      rw [dir2_add, show cos (c * θ) • dir2 (m := m) α + sin (c * θ) • left2 α - dir2 α =
        (cos (c * θ) - 1) • dir2 α + sin (c * θ) • left2 α by module, smul_add, smul_smul, smul_smul,
        inv_mul_eq_div, inv_mul_eq_div]
    simp_rw [heq]
    have h1 := (hratio_cos c).smul (tendsto_const_nhds (x := dir2 (m := m) α))
    have h2 := (hratio_sin c).smul (tendsto_const_nhds (x := left2 (m := m) α))
    simpa using h1.add h2
  have hdbc_dev (c t : ℝ) :
      Tendsto (fun θ => (sin θ)⁻¹ • (dblC (α + c * θ) θ t w - dir2 α)) (𝓝[>] 0)
        (𝓝 (c • left2 α + (t * (1 - √2)) • w)) := by
    have heq : ∀ᶠ θ in 𝓝[>] (0 : ℝ),
        (sin θ)⁻¹ • (dblC (α + c * θ) θ t w - dir2 α) =
        ((cos θ * cos (c * θ) - 1) / sin θ - sin θ * dblK θ * cos (c * θ)) • dir2 α +
        (dblX θ * (sin (c * θ) / sin θ)) • left2 α + (t * dblK θ) • w := by
      filter_upwards [hsin_ne] with θ hne
      unfold dblC dblX dblZ
      have hsq : sin θ * (sin θ * dblK θ) = sin θ ^ 2 * dblK θ := by ring
      rw [hsq, dir2_add]
      have h2 : (sin θ)⁻¹ * ((cos θ - sin θ ^ 2 * dblK θ) * cos (c * θ) - 1) =
          (cos θ * cos (c * θ) - 1) / sin θ - sin θ * dblK θ * cos (c * θ) := by
        field_simp [hne]; ring
      have h3 : (sin θ)⁻¹ * ((cos θ - sin θ ^ 2 * dblK θ) * sin (c * θ)) =
          (cos θ - sin θ ^ 2 * dblK θ) * (sin (c * θ) / sin θ) := by
        field_simp [hne]
      have h4 : (sin θ)⁻¹ * (t * (sin θ * dblK θ)) = t * dblK θ := by
        field_simp [hne]
      calc (sin θ)⁻¹ • ((cos θ - sin θ ^ 2 * dblK θ) • (cos (c * θ) • dir2 (m := m) α +
            sin (c * θ) • left2 α) + (t * (sin θ * dblK θ)) • w - dir2 α)
          = ((sin θ)⁻¹ * ((cos θ - sin θ ^ 2 * dblK θ) * cos (c * θ) - 1)) • dir2 α +
            ((sin θ)⁻¹ * ((cos θ - sin θ ^ 2 * dblK θ) * sin (c * θ))) • left2 α +
            ((sin θ)⁻¹ * (t * (sin θ * dblK θ))) • w := by module
        _ = _ := by rw [h2, h3, h4]
    refine Tendsto.congr' (heq.mono fun _ h => h.symm) ?_
    have hcos_prod : Tendsto (fun θ => (cos θ * cos (c * θ) - 1) / sin θ) (𝓝[>] 0) (𝓝 0) := by
      have hdec : ∀ θ, (cos θ * cos (c * θ) - 1) / sin θ =
          cos θ * ((cos (c * θ) - 1) / sin θ) + (cos θ - 1) / sin θ := by
        intro θ; ring
      simp_rw [hdec]
      have h1 := hratio_cos 1
      simp only [one_mul] at h1
      simpa using (hC.mul (hratio_cos c)).add h1
    have hCc : Tendsto (fun θ => cos (c * θ)) (𝓝[>] 0) (𝓝 1) := by
      have hc : Continuous (fun θ : ℝ => cos (c * θ)) := by fun_prop
      simpa using (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
    have hZ : Tendsto dblZ (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      unfold dblZ; simpa using hS.mul hK
    have hX : Tendsto dblX (𝓝[>] 0) (𝓝 1) := by
      unfold dblX; simpa using hC.sub (hS.mul hZ)
    have ht1 : Tendsto (fun θ => ((cos θ * cos (c * θ) - 1) / sin θ - sin θ * dblK θ * cos (c * θ)) • dir2 (m := m) α)
        (𝓝[>] 0) (𝓝 0) := by
      simpa using (hcos_prod.sub ((hS.mul hK).mul hCc)).smul (tendsto_const_nhds (x := dir2 (m := m) α))
    have ht2 : Tendsto (fun θ => (dblX θ * (sin (c * θ) / sin θ)) • left2 (m := m) α)
        (𝓝[>] 0) (𝓝 (c • left2 α)) := by
      simpa using (hX.mul (hratio_sin c)).smul (tendsto_const_nhds (x := left2 (m := m) α))
    have ht3 : Tendsto (fun θ => (t * dblK θ) • w) (𝓝[>] 0) (𝓝 ((t * (1 - √2)) • w)) :=
      (hK.const_mul t).smul tendsto_const_nhds
    simpa using (ht1.add ht2).add ht3
  fin_cases j
  · simpa [qDir, qLimPt, qA, qB, sub_eq_add_neg, neg_mul] using hdir_dev (-3)
  · simpa [qDir, qLimPt, qA, qB, sub_eq_add_neg, neg_mul] using hdbc_dev (-2) s
  · simpa [qDir, qLimPt, qA, qB, sub_eq_add_neg, neg_mul] using hdir_dev (-1)
  · simpa [qDir, qLimPt, qA, qB] using hdbc_dev 0 (-s)
  · simpa [qDir, qLimPt, qA, qB] using hdir_dev 1
  · simpa [qDir, qLimPt, qA, qB] using hdbc_dev 2 s
  · simpa [qDir, qLimPt, qA, qB] using hdir_dev 3

/-- Exact strict internal convexity signs of the 7-edge `QuarterBend` for small `θ > 0`! -/
theorem qBend_internal_signs {α s : ℝ} {w : E m} (hs : s ^ 2 = 1)
    (hw : inner ℝ w w = 1) (hwe0 : inner ℝ w e0 = 0) (hwe1 : inner ℝ w e1 = 0) :
    ∀ᶠ θ in 𝓝[>] (0 : ℝ), ∀ (k : Fin 6) (j : Fin 7),
      (j.val ≤ k.val → 0 < inner ℝ (qDir α θ s w k.castSucc - qDir α θ s w k.succ) (qDir α θ s w j)) ∧
      (k.val < j.val → inner ℝ (qDir α θ s w k.castSucc - qDir α θ s w k.succ) (qDir α θ s w j) < 0) := by
  have hlw : inner ℝ (left2 (m := m) α) w = 0 := inner_left2_of_orth hwe0 hwe1 α
  have hwl : inner ℝ w (left2 (m := m) α) = 0 := by rw [real_inner_comm, hlw]
  have hsqrt : (√2 : ℝ) ^ 2 = 2 := sq_sqrt (by norm_num)
  have hgt : (1.4 : ℝ) < √2 := by nlinarith [sqrt_nonneg 2]
  have hlt : √2 < (1.5 : ℝ) := by nlinarith [sqrt_nonneg 2]
  have hsin_pos : ∀ᶠ θ in 𝓝[>] (0 : ℝ), 0 < sin θ := by
    filter_upwards [Ioo_mem_nhdsGT pi_pos] with θ hθ
    exact sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
  have hnorm_lim (a b : Fin 7) :
      ‖qLimPt α s w a - qLimPt α s w b‖ ^ 2 =
        (qA a - qA b) ^ 2 + (qB a - qB b) ^ 2 * (3 - 2 * √2) := by
    have hsub : qLimPt α s w a - qLimPt α s w b =
        (qA a - qA b) • left2 α + ((qB a - qB b) * s * (1 - √2)) • w := by
      unfold qLimPt; module
    rw [hsub, ← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
        real_inner_smul_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left,
        inner_smul_right, inner_smul_right, inner_smul_right, inner_smul_right,
        left2_norm_sq, hw, hlw, hwl]
    have hfac : ((qB a - qB b) * s * (1 - √2)) * ((qB a - qB b) * s * (1 - √2)) =
        (qB a - qB b) ^ 2 * (3 - 2 * √2) := by
      have h1 : (1 - √2) ^ 2 = 3 - 2 * √2 := by nlinarith only [hsqrt]
      calc ((qB a - qB b) * s * (1 - √2)) * ((qB a - qB b) * s * (1 - √2))
          = (qB a - qB b) ^ 2 * s ^ 2 * (1 - √2) ^ 2 := by ring
        _ = (qB a - qB b) ^ 2 * (3 - 2 * √2) := by rw [hs, h1]; ring
    linarith only [hfac]
  rw [eventually_all]
  intro k
  rw [eventually_all]
  intro j
  let dev (r : Fin 7) (θ : ℝ) : E m := (sin θ)⁻¹ • (qDir α θ s w r - dir2 α)
  have hlim : Tendsto (fun θ => ‖dev k.succ θ - dev j θ‖ ^ 2 - ‖dev k.castSucc θ - dev j θ‖ ^ 2)
      (𝓝[>] 0) (𝓝 (‖qLimPt α s w k.succ - qLimPt α s w j‖ ^ 2 -
        ‖qLimPt α s w k.castSucc - qLimPt α s w j‖ ^ 2)) :=
    ((((qDir_dev_tendsto α s w k.succ).sub (qDir_dev_tendsto α s w j)).norm).pow 2).sub
      ((((qDir_dev_tendsto α s w k.castSucc).sub (qDir_dev_tendsto α s w j)).norm).pow 2)
  have hid (θ : ℝ) :
      ‖dev k.succ θ - dev j θ‖ ^ 2 - ‖dev k.castSucc θ - dev j θ‖ ^ 2 =
        2 * (sin θ)⁻¹ ^ 2 * inner ℝ (qDir α θ s w k.castSucc - qDir α θ s w k.succ) (qDir α θ s w j) := by
    have hnorm (a b : Fin 7) : ‖dev a θ - dev b θ‖ ^ 2 =
        (sin θ)⁻¹ ^ 2 * (2 - 2 * inner ℝ (qDir α θ s w a) (qDir α θ s w b)) := by
      have hsub : dev a θ - dev b θ = (sin θ)⁻¹ • (qDir α θ s w a - qDir α θ s w b) := by
        dsimp only [dev]; rw [← smul_sub]; congr 1; abel
      rw [hsub, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, ← real_inner_self_eq_norm_sq,
          inner_sub_left, inner_sub_right, inner_sub_right,
          qDir_unit hs hw hwe0 hwe1 a, qDir_unit hs hw hwe0 hwe1 b,
          real_inner_comm (qDir α θ s w b) (qDir α θ s w a)]
      ring
    rw [hnorm k.succ j, hnorm k.castSucc j, inner_sub_left]
    ring
  by_cases hle : j.val ≤ k.val
  · have hpos : 0 < ‖qLimPt α s w k.succ - qLimPt α s w j‖ ^ 2 -
        ‖qLimPt α s w k.castSucc - qLimPt α s w j‖ ^ 2 := by
      rw [hnorm_lim, hnorm_lim]
      fin_cases k <;> fin_cases j <;> simp only [Fin.castSucc_mk, Fin.succ_mk, qA, qB] at hle ⊢ <;>
        (try omega) <;> nlinarith only [hgt, hlt]
    filter_upwards [hsin_pos, hlim.eventually (lt_mem_nhds hpos)] with θ hsp hval
    rw [hid θ] at hval
    have hfac : 0 < 2 * (sin θ)⁻¹ ^ 2 := by positivity
    refine ⟨fun _ => pos_of_mul_pos_right hval hfac.le, fun h => by omega⟩
  · have hneg : ‖qLimPt α s w k.succ - qLimPt α s w j‖ ^ 2 -
        ‖qLimPt α s w k.castSucc - qLimPt α s w j‖ ^ 2 < 0 := by
      rw [hnorm_lim, hnorm_lim]
      fin_cases k <;> fin_cases j <;> simp only [Fin.castSucc_mk, Fin.succ_mk, qA, qB] at hle ⊢ <;>
        (try omega) <;> nlinarith only [hgt, hlt]
    filter_upwards [hsin_pos, hlim.eventually (gt_mem_nhds hneg)] with θ hsp hval
    rw [hid θ] at hval
    have hfac : 0 < 2 * (sin θ)⁻¹ ^ 2 := by positivity
    refine ⟨fun h => by omega, fun _ => neg_of_mul_neg_right hval hfac.le⟩

/-- Exact frame transport across the 6 internal reflections of `QuarterBend`. -/
def qBendRefl (α θ s : ℝ) (w : E m) (y : E m) : E m :=
  let d := qDir α θ s w
  refl (d 5) (d 6) (refl (d 4) (d 5) (refl (d 3) (d 4)
    (refl (d 2) (d 3) (refl (d 1) (d 2) (refl (d 0) (d 1) y)))))

theorem qBend_transport {α θ s : ℝ} {w : E m} (hsin : sin θ ≠ 0) (hs : s ^ 2 = 1)
    (hw : inner ℝ w w = 1) (hwe0 : inner ℝ w e0 = 0) (hwe1 : inner ℝ w e1 = 0) :
    (∀ k : Fin 6, qDir α θ s w k.castSucc ≠ qDir α θ s w k.succ) ∧
    qBendRefl α θ s w (qDir α θ s w 0) = qDir α θ s w 6 ∧
    qBendRefl α θ s w (left2 (α - 3 * θ)) = s • w ∧
    qBendRefl α θ s w w = (-s) • left2 (α + 3 * θ) ∧
    ∀ w' : E m, inner ℝ e0 w' = 0 → inner ℝ e1 w' = 0 → inner ℝ w w' = 0 →
      qBendRefl α θ s w w' = w' := by
  have h1 := dbl_turn_action (α := α - 2 * θ) (θ := θ) (s := s) hsin hs hw hwe0 hwe1
  have h2 := dbl_turn_action (α := α) (θ := θ) (s := -s) hsin (by nlinarith) hw hwe0 hwe1
  have h3 := dbl_turn_action (α := α + 2 * θ) (θ := θ) (s := s) hsin hs hw hwe0 hwe1
  have ha1 : α - 2 * θ - θ = α - 3 * θ := by ring
  have ha2 : α - 2 * θ + θ = α - θ := by ring
  have ha3 : α + 2 * θ - θ = α + θ := by ring
  have ha4 : α + 2 * θ + θ = α + 3 * θ := by ring
  rw [ha1, ha2] at h1
  rw [ha3, ha4] at h3
  have hlin (a b : E m) (c : ℝ) (x : E m) : refl a b (c • x) = c • refl a b x := by
    unfold refl
    rw [inner_smul_right,
      show 2 * (c * inner ℝ (b - a) x) / ‖b - a‖ ^ 2 = c * (2 * inner ℝ (b - a) x / ‖b - a‖ ^ 2) by ring]
    module
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro k
    fin_cases k
    · exact h1.1
    · exact h1.2.1
    · exact h2.1
    · exact h2.2.1
    · exact h3.1
    · exact h3.2.1
  · unfold qBendRefl
    simp only [qDir]
    rw [h1.2.2.1, h2.2.2.1, h3.2.2.1]
  · unfold qBendRefl
    simp only [qDir]
    rw [h1.2.2.2.1]
    simp_rw [hlin]
    rw [h2.2.2.2.2, neg_neg]
    simp_rw [hlin]
    rw [h3.2.2.2.1, smul_smul, show s * s = s ^ 2 by ring, hs, one_smul]
  · unfold qBendRefl
    simp only [qDir]
    rw [h1.2.2.2.2]
    simp_rw [hlin]
    rw [h2.2.2.2.1]
    simp_rw [hlin]
    rw [h3.2.2.2.2, smul_smul, smul_smul]
    have hmul : -s * -s * -s = -s := by rw [show -s * -s = s ^ 2 by ring, hs]; ring
    rw [hmul]
  · intro w' h0 h1' hww'
    unfold qBendRefl
    simp only [qDir]
    have h0' : inner ℝ w' e0 = 0 := by rw [real_inner_comm]; exact h0
    have h1'' : inner ℝ w' e1 = 0 := by rw [real_inner_comm]; exact h1'
    have hww'' : inner ℝ w' w = 0 := by rw [real_inner_comm]; exact hww'
    have hf1 := dbl_turn_fix_orth (α := α - 2 * θ) (θ := θ) (s := s) (w := w) h0' h1'' hww''
    have hf2 := dbl_turn_fix_orth (α := α) (θ := θ) (s := -s) (w := w) h0' h1'' hww''
    have hf3 := dbl_turn_fix_orth (α := α + 2 * θ) (θ := θ) (s := s) (w := w) h0' h1'' hww''
    rw [ha1, ha2] at hf1; rw [ha3, ha4] at hf3
    rw [hf1, hf2, hf3]

end BendBlocks

end MinkowskiBilliard.V3
