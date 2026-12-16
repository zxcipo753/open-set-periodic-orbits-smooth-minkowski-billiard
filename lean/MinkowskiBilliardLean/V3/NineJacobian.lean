module

public import MinkowskiBilliardLean.V3.NineSection

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff
namespace MinkowskiBilliard.Nine.Wide

open ConvexDraft (square)

theorem clm_det_prod (L : Param →L[ℝ] Param) :
    L.det = (L (1, 0)).1 * (L (0, 1)).2 - (L (1, 0)).2 * (L (0, 1)).1 := by
  let B := Module.Basis.finTwoProd ℝ
  have h0 : B 0 = (1, 0) := by
    ext <;> simp [B, Module.Basis.finTwoProd]
  have h1 : B 1 = (0, 1) := by
    ext <;> simp [B, Module.Basis.finTwoProd]
  have hr0 (p : Param) : B.repr p 0 = p.1 := by simp [B, Module.Basis.finTwoProd]
  have hr1 (p : Param) : B.repr p 1 = p.2 := by simp [B, Module.Basis.finTwoProd]
  change LinearMap.det L.toLinearMap = _
  rw [← LinearMap.det_toMatrix B L.toLinearMap, Matrix.det_fin_two]
  simp only [LinearMap.toMatrix_apply, ContinuousLinearMap.coe_coe, h0, h1, hr0, hr1]
  ring

def detPair (i j : Idx) (a : Param) : ℝ :=
  fderiv ℝ (mom j) a (0, 1) (fderiv ℝ (pos i) a (1, 0)) -
    fderiv ℝ (mom j) a (1, 0) (fderiv ℝ (pos i) a (0, 1))

theorem fderiv_pair_apply {a : Param} (ha : a ∈ square) (i j : Idx) (u : Param) :
    fderiv ℝ (chartPair i j) a u =
      (fderiv ℝ (chartS i) a u,
        fderiv ℝ (mom j) a u (deriv γ (chartS i a)) +
          mom j a (fderiv ℝ (chartS i) a u • deriv (deriv γ) (chartS i a))) := by
  have hs := ((chartS_smooth ha i).differentiableAt (by simp)).hasFDerivAt
  have hm := ((mom_smooth j).differentiable (by simp) a).hasFDerivAt
  have ht := ((tangent_smooth.differentiable (by simp) (chartS i a)).hasDerivAt.hasFDerivAt).comp a hs
  have hp : HasFDerivAt (chartPair i j) _ a := hs.prodMk (hm.clm_apply ht)
  rw [hp.fderiv]
  refine Prod.ext rfl ?_
  simp only [ContinuousLinearMap.prod_apply, add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.toSpanSingleton_apply, ContinuousLinearMap.flip_apply]
  ring

theorem det_pair_eq {a : Param} (ha : a ∈ square) (i j : Idx) :
    (fderiv ℝ (chartPair i j) a).det = detPair i j a := by
  rw [clm_det_prod, fderiv_pair_apply ha i j (1, 0), fderiv_pair_apply ha i j (0, 1)]
  dsimp only [detPair]
  rw [dpos_chart ha i (1, 0), dpos_chart ha i (0, 1), map_smul, map_smul,
    smul_eq_mul, smul_eq_mul, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  ring

theorem det_step_reflect {a : Param} (ha : a ∈ square) (i : Idx) :
    detPair (step i) (step i) a = detPair (step i) i a := by
  rw [← det_pair_eq ha (step i) (step i), ← det_pair_eq ha (step i) i]
  have he : chartPair (step i) i =ᶠ[𝓝 a] chartPair (step i) (step i) :=
    (sq_open.eventually_mem ha).mono fun b hb => chart_reflect hb i
  rw [he.fderiv_eq]

theorem det_step_flight {a : Param} (ha : a ∈ square) (i : Idx) :
    detPair (step i) i a = detPair i i a := by
  have hdiff : DifferentiableAt ℝ (fun b => pos (step i) b - pos i b) a :=
    ((pos_smooth ha (step i)).differentiableAt (by simp)).fun_sub
      ((pos_smooth ha i).differentiableAt (by simp))
  have hfderiv (v : Param) :
      fderiv ℝ (pos (step i)) a v - fderiv ℝ (pos i) a v =
        fderiv ℝ (fun b => pos (step i) b - pos i b) a v := by
    rw [(((pos_smooth ha (step i)).differentiableAt (by simp)).hasFDerivAt.fun_sub
      ((pos_smooth ha i).differentiableAt (by simp)).hasFDerivAt).fderiv]
    rfl
  have line_deriv (v : Param) (hslot : slot i v = 0) :
      M i (slot i a) (fderiv ℝ (fun b => pos (step i) b - pos i b) a v) = 0 := by
    let γline : ℝ → Param := fun t => a + t • v
    have hγ0 : γline 0 = a := by simp [γline]
    have hγ : HasDerivAt γline v 0 := by
      simpa [γline] using (hasDerivAt_id' (0 : ℝ)).smul_const v |>.const_add a
    have hev : (fun t => M i (slot i a) (pos (step i) (γline t) - pos i (γline t))) =ᶠ[𝓝 0]
        fun _ => 0 := by
      filter_upwards [hγ.continuousAt.eventually (sq_open.mem_nhds (hγ0.symm ▸ ha))] with t ht
      have hs : slot i (γline t) = slot i a := by
        simp [γline, map_add, map_smul, hslot]
      rw [← hs]
      exact station ht i
    have hd1 : HasFDerivAt (fun b => M i (slot i a) (pos (step i) b - pos i b))
        ((M i (slot i a)).comp (fderiv ℝ (fun b => pos (step i) b - pos i b) a)) (γline 0) := by
      rw [hγ0]
      exact (M i (slot i a)).hasFDerivAt.comp a hdiff.hasFDerivAt
    have hd := hd1.comp_hasDerivAt 0 hγ
    exact hd.unique ((hasDerivAt_const 0 (0 : ℝ)).congr_of_eventuallyEq hev)
  by_cases hi : i.val < 5
  · have hslot1 : slot i (1, 0) = 1 := by simp [slot, hi]
    have hslot2 : slot i (0, 1) = 0 := by simp [slot, hi]
    dsimp only [detPair]
    rw [dmom, dmom, hslot1, hslot2, zero_smul, one_smul]
    simp only [zero_apply, zero_sub, neg_inj]
    rw [← sub_eq_zero, ← map_sub, hfderiv, line_deriv (0, 1) hslot2]
  · have hslot1 : slot i (1, 0) = 0 := by simp [slot, hi]
    have hslot2 : slot i (0, 1) = 1 := by simp [slot, hi]
    dsimp only [detPair]
    rw [dmom, dmom, hslot1, hslot2, zero_smul, one_smul]
    simp only [zero_apply, sub_zero]
    rw [← sub_eq_zero, ← map_sub, hfderiv, line_deriv (1, 0) hslot1]

theorem det_eq_zero_idx {a : Param} (ha : a ∈ square) (i : Idx) :
    detPair i i a = detPair 0 0 a := by
  have h : ∀ k : ℕ, detPair (ix k) (ix k) a = detPair 0 0 a := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [ix_succ, det_step_reflect ha, det_step_flight ha, ih]
  simpa [ix_val] using h i.val

theorem det_at_zero (a : Param) : detPair 0 0 a = ConvexDraft.a * x a * y a := by
  have hp0 : pos 0 = base 0 := by funext t; simp [pos, point]
  have hslot1 : slot 0 (1, 0) = 1 := by simp [slot]
  have hslot2 : slot 0 (0, 1) = 0 := by simp [slot]
  have hslot0 : slot 0 a = a.1 := by simp [slot]
  dsimp only [detPair]
  rw [dmom, dmom, hslot1, hslot2, hslot0, zero_smul, one_smul]
  simp only [zero_apply, zero_sub]
  rw [hp0, dbase₀]
  simp only [dShift, map_add, map_smul, smul_eq_mul]
  have hL : L 0 a.1 = -2 * a.1 := by norm_num [L, K, H]
  have hB : B 0 a.1 = -(1 + R) + 2 * R * a.1 := by norm_num [B, eps, tau, H]
  have hcR : c ^ 2 * (1 + R) = 1 := by linear_combination ratio + unit
  have hMe : M 0 a.1 (e 0) * c = 2 * b ^ 2 * (1 - 2 * a.1) := by
    rw [Me, hL, hB]
    linear_combination 2 * b ^ 2 * (1 - 2 * a.1) * hcR
  have hMw : M 0 a.1 (w 0) = -2 * b := by
    rw [Mw, hL, hB]
    linear_combination -2 * b * hcR + 4 * b * a.1 * ratio
  rw [const_eq]
  unfold x y
  linear_combination 2 * weight R * (1 + a.2 + a.1) * hMe -
    2 * b * ((1 + a.2 + a.1 - 1) * (weight R * (1 + a.2 + a.1))) * hMw

theorem det_formula {a : Param} (ha : a ∈ square) (i : Idx) :
    (fderiv ℝ (chartPair i i) a).det = ConvexDraft.a * x a * y a := by
  rw [det_pair_eq ha i i, det_eq_zero_idx ha i, det_at_zero]

theorem det_pos {a : Param} (ha : a ∈ square) (i : Idx) :
    0 < (fderiv ℝ (chartPair i i) a).det := by
  rw [det_formula ha i]
  have ha0 : 0 < ConvexDraft.a := by
    rw [const_eq]
    exact mul_pos (mul_pos (by norm_num) (sq_pos_of_pos b_pos)) weight_pos
  exact mul_pos (mul_pos ha0 (x_pos ha)) (y_pos ha)

theorem clm_ker_bot_of_det_ne_zero {L : Param →L[ℝ] Param} (hdet : L.det ≠ 0) :
    LinearMap.ker L.toLinearMap = ⊥ := by
  rw [LinearMap.ker_eq_bot']
  intro v hv
  have hlin : L v = v.1 • L (1, 0) + v.2 • L (0, 1) := by
    have hv' : v = v.1 • (1, 0) + v.2 • (0, 1) := by ext <;> simp
    conv_lhs => rw [hv']
    rw [map_add, map_smul, map_smul]
  change L v = 0 at hv
  rw [hlin] at hv
  have h1 : v.1 * (L (1, 0)).1 + v.2 * (L (0, 1)).1 = 0 := congrArg Prod.fst hv
  have h2 : v.1 * (L (1, 0)).2 + v.2 * (L (0, 1)).2 = 0 := congrArg Prod.snd hv
  rw [clm_det_prod] at hdet
  have hv1 : v.1 * ((L (1, 0)).1 * (L (0, 1)).2 - (L (1, 0)).2 * (L (0, 1)).1) = 0 := by
    linear_combination (L (0, 1)).2 * h1 - (L (0, 1)).1 * h2
  have hv2 : v.2 * ((L (1, 0)).1 * (L (0, 1)).2 - (L (1, 0)).2 * (L (0, 1)).1) = 0 := by
    linear_combination (L (1, 0)).1 * h2 - (L (1, 0)).2 * h1
  exact Prod.ext ((mul_eq_zero.mp hv1).resolve_right hdet) ((mul_eq_zero.mp hv2).resolve_right hdet)

theorem image_open (i : Idx) : IsOpen (chartPair i i '' square) := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨a, ha, rfl⟩
  have hsm := pair_smooth ha i i
  have hker : LinearMap.ker (fderiv ℝ (chartPair i i) a).toLinearMap = ⊥ :=
    clm_ker_bot_of_det_ne_zero (det_pos ha i).ne'
  have hrange : LinearMap.range (fderiv ℝ (chartPair i i) a).toLinearMap = ⊤ :=
    LinearMap.range_eq_top.mpr (LinearMap.injective_iff_surjective.mp (LinearMap.ker_eq_bot.mp hker))
  let e := ContinuousLinearEquiv.ofBijective (fderiv ℝ (chartPair i i) a) hker hrange
  have hstr : HasStrictFDerivAt (chartPair i i) (e : Param →L[ℝ] Param) a :=
    hsm.hasStrictFDerivAt (by simp)
  exact hstr.map_nhds_eq_of_equiv.symm ▸ image_mem_map (sq_open.mem_nhds ha)

end MinkowskiBilliard.Nine.Wide
