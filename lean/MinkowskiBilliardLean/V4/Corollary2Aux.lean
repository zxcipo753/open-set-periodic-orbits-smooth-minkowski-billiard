module

public import MinkowskiBilliardLean.V4.GermRigidity
public import MinkowskiBilliardLean.V4.AnalyticGluing
public import MinkowskiBilliardLean.V4.AnalyticGerms
public import MinkowskiBilliardLean.V4.Theorem4Aux
public import MinkowskiBilliardLean.V3.LeadingJets

/-! Helper lemmas for `V4.Corollary2` and `V4.Proposition2`:
1. `near_of_sphere_deriv_close`: uniform `C^k` sphere closeness implies `Planar.Near`.
2. `body_dual_centered_eq`: `body (dual (centered Ω o)) o = Ω`.
3. `analytic_support_germ_of_graph`: extracts a real-analytic 1-homogeneous support germ
   from an analytic planar arc matching a positively curved oval's boundary graph to all orders.
4. `graphAt_of_support_eq` & `analytic_dual_of_graphAt`: recover `GraphAt`, real-analyticity of
   `dual h'`, and infinite-order jet match with `dual (centered Ω o)` from local support equality.
5. `analytic_implicit_scalar`: 1D-scalar real-analytic implicit function theorem with
   infinite-order jet uniqueness against any smooth solution of a jet-matching equation. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function Metric
open scoped ContDiff
namespace MinkowskiBilliard.V4

open V3 V3.Planar

section RotAndNear

/-- `90°` counterclockwise rotation in `P = ℝ²`. -/
def rot90 : P →L[ℝ] P :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => !₂[-v 1, v 0]
      map_add' := fun x y => by ext i; fin_cases i <;> simp [add_comm]
      map_smul' := fun c x => by ext i; fin_cases i <;> simp }

theorem inner_rot90_self (v : P) : inner ℝ (rot90 v) v = 0 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp [rot90]
  ring

theorem norm_rot90 (v : P) : ‖rot90 v‖ = ‖v‖ := by
  have hsq : ‖rot90 v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
      PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_two, Fin.sum_univ_two]
    simp [rot90]
    ring
  nlinarith [norm_nonneg (rot90 v), norm_nonneg v]

theorem rot90_ne_zero {v : P} (hv : v ≠ 0) : rot90 v ≠ 0 := by
  intro h0
  have : ‖v‖ = 0 := by rw [← norm_rot90, h0, norm_zero]
  exact hv (norm_eq_zero.mp this)

theorem direction_mem_sphere (t : ℝ) : direction t ∈ Metric.sphere (0 : P) 1 := by
  rw [Metric.mem_sphere, dist_zero_right]
  have hsq : ‖direction t‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_two]
    simp only [direction, Matrix.cons_val_zero, Matrix.cons_val_one, RCLike.inner_apply,
      conj_trivial, WithLp.ofLp_toLp]
    have hcs := Real.cos_sq_add_sin_sq t
    linarith [sq (Real.cos t), sq (Real.sin t)]
  nlinarith [norm_nonneg (direction t)]

theorem direction_contDiff : ContDiff ℝ ∞ direction := by
  rw [contDiff_euclidean]
  intro i; fin_cases i
  · exact Real.contDiff_cos.of_le le_top
  · exact Real.contDiff_sin.of_le le_top

/-- Uniform `C^k` bound on `direction` derivatives over all `t : ℝ` (by `2π`-periodicity). -/
theorem direction_deriv_bounded (k : ℕ) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ t : ℝ, ∀ j ≤ k, ‖iteratedFDeriv ℝ j direction t‖ ≤ M := by
  have hbd : ∀ j : ℕ, ∃ M : ℝ, 0 < M ∧ ∀ t : ℝ, ‖iteratedFDeriv ℝ j direction t‖ ≤ M := by
    intro j
    have hcont : Continuous (fun t : ℝ => ‖iteratedFDeriv ℝ j direction t‖) :=
      (direction_contDiff.continuous_iteratedFDeriv (m := j) (by simp)).norm
    obtain ⟨M₀, hM₀⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 2 * Real.pi)).exists_bound_of_continuousOn
      hcont.continuousOn
    refine ⟨max M₀ 1, by positivity, fun t => ?_⟩
    have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
    let m : ℤ := ⌊t / (2 * Real.pi)⌋
    let s : ℝ := t - (m : ℝ) * (2 * Real.pi)
    have hs_mem : s ∈ Set.Icc (0 : ℝ) (2 * Real.pi) := by
      have h1 : (m : ℝ) ≤ t / (2 * Real.pi) := Int.floor_le _
      have h2 : t / (2 * Real.pi) < (m : ℝ) + 1 := Int.lt_floor_add_one _
      have h1' : (m : ℝ) * (2 * Real.pi) ≤ t := (le_div_iff₀ h2pi).mp h1
      have h2' : t < ((m : ℝ) + 1) * (2 * Real.pi) := (div_lt_iff₀ h2pi).mp h2
      exact ⟨by linarith, by linarith⟩
    have hshift_eq : iteratedFDeriv ℝ j direction t = iteratedFDeriv ℝ j direction s := by
      have hfun : (fun u => direction (u + (m : ℝ) * (2 * Real.pi))) = direction := by
        funext u; ext i; fin_cases i
        · simp [direction, Real.cos_add_int_mul_two_pi]
        · simp [direction, Real.sin_add_int_mul_two_pi]
      have h1 := iteratedFDeriv_comp_add_right (𝕜 := ℝ) j (f := direction) ((m : ℝ) * (2 * Real.pi)) s
      have hs_add : s + (m : ℝ) * (2 * Real.pi) = t := sub_add_cancel t _
      rw [hfun, hs_add] at h1
      exact h1.symm
    rw [hshift_eq]
    have hle := hM₀ s hs_mem
    rw [Real.norm_of_nonneg (norm_nonneg _)] at hle
    exact hle.trans (le_max_left _ _)
  choose M hMpos hMle using hbd
  let Mmax : ℝ := 1 + ∑ j ∈ Finset.range (k + 1), M j
  refine ⟨Mmax, ?_, fun t j hj => (hMle j t).trans ?_⟩
  · have hsum_nn : 0 ≤ ∑ j ∈ Finset.range (k + 1), M j :=
      Finset.sum_nonneg fun i _ => (hMpos i).le
    linarith
  · have hmem : j ∈ Finset.range (k + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hj)
    have hle_sum : M j ≤ ∑ i ∈ Finset.range (k + 1), M i :=
      Finset.single_le_sum (fun i _ => (hMpos i).le) hmem
    linarith

/-- Uniform closeness of all derivatives up to order `k` on the unit circle `S¹` implies
`Planar.Near g h k ε`. -/
theorem near_of_sphere_deriv_close (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ {g h : P → ℝ},
        (∀ x ∈ Metric.sphere (0 : P) 1, ContDiffAt ℝ ∞ g x) →
        (∀ x ∈ Metric.sphere (0 : P) 1, ContDiffAt ℝ ∞ h x) →
        (∀ x ∈ Metric.sphere (0 : P) 1, ∀ j ≤ k,
          dist (iteratedFDeriv ℝ j g x) (iteratedFDeriv ℝ j h x) < δ) →
        Near g h k ε := by
  obtain ⟨M, hM1, hMle⟩ := direction_deriv_bounded k
  have hM0 : 0 ≤ M := by linarith
  let C : ℝ := 1 + ∑ j ∈ Finset.range (k + 1), (Fintype.card (OrderedFinpartition j) : ℝ) * M ^ j
  have hCpos : 0 < C := by
    have : 0 ≤ ∑ j ∈ Finset.range (k + 1), (Fintype.card (OrderedFinpartition j) : ℝ) * M ^ j :=
      Finset.sum_nonneg fun j _ => mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hM0 _)
    linarith
  refine ⟨ε / C, div_pos hε hCpos, fun {g h} hg hh hclose t j hj => ?_⟩
  have hg_c : ContDiffAt ℝ ∞ (g ∘ direction) t :=
    (hg (direction t) (direction_mem_sphere t)).comp t direction_contDiff.contDiffAt
  have hh_c : ContDiffAt ℝ ∞ (h ∘ direction) t :=
    (hh (direction t) (direction_mem_sphere t)).comp t direction_contDiff.contDiffAt
  have hsub_eq : iteratedDeriv j (g ∘ direction) t - iteratedDeriv j (h ∘ direction) t =
      iteratedDeriv j ((g - h) ∘ direction) t := by
    have h1 := iteratedFDeriv_sub_at j (hg_c.of_le (by simp : (j : ℕ∞ω) ≤ ∞))
      (hh_c.of_le (by simp : (j : ℕ∞ω) ≤ ∞))
    simp only [iteratedDeriv_eq_iteratedFDeriv]
    have heq : (g - h) ∘ direction = g ∘ direction - h ∘ direction := rfl
    rw [heq, h1]; rfl
  rw [hsub_eq, ← Real.norm_eq_abs, iteratedDeriv_eq_iteratedFDeriv]
  have hgh_sm : ContDiffAt ℝ ∞ (g - h) (direction t) :=
    (hg _ (direction_mem_sphere t)).sub (hh _ (direction_mem_sphere t))
  rw [iteratedFDeriv_comp hgh_sm direction_contDiff.contDiffAt (by simp),
    FormalMultilinearSeries.taylorComp, sum_apply]
  have hterm : ∀ c : OrderedFinpartition j,
      ‖iteratedFDeriv ℝ c.length (g - h) (direction t)
          (fun i => iteratedFDeriv ℝ (c.partSize i) direction t (fun _ => (1 : ℝ)))‖ ≤
        (ε / C) * M ^ j := by
    intro c
    have hclen : c.length ≤ j := c.length_le
    have hdiff_le : ‖iteratedFDeriv ℝ c.length (g - h) (direction t)‖ ≤ ε / C := by
      have hsub_i := iteratedFDeriv_sub_at c.length
        ((hg _ (direction_mem_sphere t)).of_le (by simp : (c.length : ℕ∞ω) ≤ ∞))
        ((hh _ (direction_mem_sphere t)).of_le (by simp : (c.length : ℕ∞ω) ≤ ∞))
      rw [hsub_i, ← dist_eq_norm]
      exact (hclose (direction t) (direction_mem_sphere t) c.length (hclen.trans hj)).le
    have hprod_le : ∏ i : Fin c.length,
        ‖iteratedFDeriv ℝ (c.partSize i) direction t (fun _ => (1 : ℝ))‖ ≤ M ^ j := by
      have h1 : ∀ i : Fin c.length,
          ‖iteratedFDeriv ℝ (c.partSize i) direction t (fun _ => (1 : ℝ))‖ ≤ M := by
        intro i
        have hps : c.partSize i ≤ j := c.partSize_le i
        calc ‖iteratedFDeriv ℝ (c.partSize i) direction t (fun _ => (1 : ℝ))‖
            ≤ ‖iteratedFDeriv ℝ (c.partSize i) direction t‖ * ∏ _ : Fin (c.partSize i), ‖(1 : ℝ)‖ :=
              ContinuousMultilinearMap.le_opNorm _ _
          _ = ‖iteratedFDeriv ℝ (c.partSize i) direction t‖ := by simp
          _ ≤ M := hMle t (c.partSize i) (hps.trans hj)
      calc ∏ i : Fin c.length, ‖iteratedFDeriv ℝ (c.partSize i) direction t (fun _ => (1 : ℝ))‖
          ≤ ∏ _ : Fin c.length, M := by gcongr with i _; exact h1 i
        _ = M ^ c.length := by simp
        _ ≤ M ^ j := pow_le_pow_right₀ hM1 hclen
    calc ‖iteratedFDeriv ℝ c.length (g - h) (direction t)
            (fun i => iteratedFDeriv ℝ (c.partSize i) direction t (fun _ => (1 : ℝ)))‖
        ≤ ‖iteratedFDeriv ℝ c.length (g - h) (direction t)‖ *
          ∏ i : Fin c.length, ‖iteratedFDeriv ℝ (c.partSize i) direction t (fun _ => (1 : ℝ))‖ :=
          ContinuousMultilinearMap.le_opNorm _ _
      _ ≤ (ε / C) * M ^ j :=
          mul_le_mul hdiff_le hprod_le (Finset.prod_nonneg fun _ _ => norm_nonneg _) (by positivity)
  have hsum_le : ‖∑ c : OrderedFinpartition j,
      ((ftaylorSeries ℝ (g - h) (direction t)).compAlongOrderedFinpartition
        (ftaylorSeries ℝ direction t) c) (fun _ => (1 : ℝ))‖ ≤
      (Fintype.card (OrderedFinpartition j) : ℝ) * ((ε / C) * M ^ j) := by
    calc ‖∑ c : OrderedFinpartition j, _‖
        ≤ ∑ c : OrderedFinpartition j, ‖iteratedFDeriv ℝ c.length (g - h) (direction t)
            (fun i => iteratedFDeriv ℝ (c.partSize i) direction t (fun _ => (1 : ℝ)))‖ :=
          norm_sum_le _ _
      _ ≤ ∑ _c : OrderedFinpartition j, (ε / C) * M ^ j :=
          Finset.sum_le_sum fun c _ => hterm c
      _ = (Fintype.card (OrderedFinpartition j) : ℝ) * ((ε / C) * M ^ j) := by simp
  have hCj_lt : (Fintype.card (OrderedFinpartition j) : ℝ) * M ^ j < C := by
    have hmem : j ∈ Finset.range (k + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hj)
    have hle : (Fintype.card (OrderedFinpartition j) : ℝ) * M ^ j ≤
        ∑ i ∈ Finset.range (k + 1), (Fintype.card (OrderedFinpartition i) : ℝ) * M ^ i :=
      Finset.single_le_sum (f := fun i => (Fintype.card (OrderedFinpartition i) : ℝ) * M ^ i)
        (fun i _ => mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hM0 _)) hmem
    dsimp only [C]; linarith
  calc ‖∑ c : OrderedFinpartition j, _‖
      ≤ (Fintype.card (OrderedFinpartition j) : ℝ) * ((ε / C) * M ^ j) := hsum_le
    _ = (ε / C) * ((Fintype.card (OrderedFinpartition j) : ℝ) * M ^ j) := by ring
    _ < (ε / C) * C := mul_lt_mul_of_pos_left hCj_lt (div_pos hε hCpos)
    _ = ε := div_mul_cancel₀ ε hCpos.ne'

end RotAndNear

section BodyDuality

/-- Bipolar recovery for a positively curved convex domain: `body (dual (centered Ω o)) o = Ω`. -/
theorem body_dual_centered_eq {d : ℕ} (hd : 2 ≤ d) {Ω : Set (V d)} (hΩ : Domain Ω)
    (hp : Positive Ω) {o : V d} (ho : o ∈ Ω) :
    StrongGauge.body (StrongGauge.dual (centered Ω o)) o = Ω := by
  have hh : StrongGauge (centered Ω o) := Polar.strong_centered hΩ hp ho
  ext y
  constructor
  · intro hy
    change StrongGauge.dual (centered Ω o) (y - o) < 1 at hy
    by_contra hy_not
    obtain ⟨L, hL⟩ := geometric_hahn_banach_open_point hΩ.2 hΩ.1.2.2.1 hy_not
    let v : V d := (InnerProductSpace.toDual ℝ (V d)).symm L
    have hv_eq : ∀ z : V d, L z = inner ℝ v z := fun z =>
      (DFunLike.congr_fun ((InnerProductSpace.toDual ℝ (V d)).apply_symm_apply L) z).symm
    have hv_ne : v ≠ 0 := by
      intro h0
      have h1 := hL o ho
      rw [hv_eq, hv_eq, h0, inner_zero_left, inner_zero_left] at h1
      exact lt_irrefl 0 h1
    have hsup_le : centered Ω o v ≤ inner ℝ v (y - o) := by
      let A := ContinuousLinearEquiv.refl ℝ (V d)
      obtain ⟨z, hz, hm⟩ := Polar.max_exists hΩ (Polar.pull A v)
      rw [centered, Polar.height_eq hΩ hz hm]
      have hcl : closure Ω ⊆ {w | L w ≤ L y} :=
        closure_minimal (fun w hw => (hL w hw).le) (isClosed_le L.continuous continuous_const)
      have hz_le : inner ℝ v z ≤ inner ℝ v y := by simpa [hv_eq] using hcl hz
      simp only [A, Polar.pull_apply, ContinuousLinearEquiv.refl_apply, inner_sub_right]
      exact sub_le_sub_right hz_le (inner ℝ v o)
    have hv_pos : 0 < centered Ω o v := hh.pos v hv_ne
    let w : V d := (centered Ω o v)⁻¹ • v
    have hw_val : centered Ω o w = 1 := by
      rw [hh.hom _ (inv_pos.mpr hv_pos).le, inv_mul_cancel₀ hv_pos.ne']
    have hw_pair : inner ℝ (y - o) w ≤ StrongGauge.dual (centered Ω o) (y - o) :=
      hh.dual_ge hd (x := w) hw_val.le
    have hlt1 : inner ℝ (y - o) w < 1 := hw_pair.trans_lt hy
    rw [inner_smul_right, inv_mul_lt_iff₀ hv_pos, mul_one, real_inner_comm] at hlt1
    linarith
  · intro hy
    change StrongGauge.dual (centered Ω o) (y - o) < 1
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hΩ.1.2.2.1 y hy
    have hdom_h : Domain (StrongGauge.body (centered Ω o) 0) := hh.body_domain hd 0
    obtain ⟨w, hw, hm⟩ := Polar.max_exists hdom_h
      (Polar.pull (ContinuousLinearEquiv.refl ℝ (V d)) (y - o))
    change Polar.height (StrongGauge.body (centered Ω o) 0) 0 (ContinuousLinearEquiv.refl ℝ (V d)) (y - o) < 1
    rw [Polar.height_eq hdom_h hw hm]
    simp only [sub_zero, Polar.pull_apply, ContinuousLinearEquiv.refl_apply]
    have hw_le : centered Ω o w ≤ 1 := by simpa using hh.closure_le hw
    by_cases hw0 : w = 0
    · simp [hw0]
    have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
    have hmem : y + (r / (2 * ‖w‖)) • w ∈ Ω := by
      apply hball
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg (by positivity), div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith
    have hge := Polar.height_ge (A := ContinuousLinearEquiv.refl ℝ (V d)) (o := o) (v := w) hΩ
      (subset_closure hmem)
    change inner ℝ w (y + (r / (2 * ‖w‖)) • w - o) ≤ centered Ω o w at hge
    have hrew : y + (r / (2 * ‖w‖)) • w - o = (y - o) + (r / (2 * ‖w‖)) • w := by abel
    rw [hrew, inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq, real_inner_comm] at hge
    have hpos_term : 0 < r / (2 * ‖w‖) * ‖w‖ ^ 2 := by positivity
    linarith

/-- Frontier membership characterization for `body μ o`. -/
theorem frontier_body_iff {d : ℕ} {μ : V d → ℝ} (hμ : StrongGauge μ) (o x : V d) :
    x ∈ frontier (StrongGauge.body μ o) ↔ μ (x - o) = 1 := by
  constructor
  · intro hx
    have hle : μ (x - o) ≤ 1 := hμ.closure_le hx.1
    have hnot : ¬ μ (x - o) < 1 := by
      intro hlt
      exact hx.2 ((hμ.body_open o).interior_eq.symm ▸ hlt)
    exact le_antisymm hle (not_lt.mp hnot)
  · intro heq
    exact hμ.frontier_of_val heq

end BodyDuality

section SupportGerm

/-- In `P = ℝ²`, if `v ≠ 0`, `inner ℝ g v = 0`, and `inner ℝ g x = 1`, then
`g = (inner ℝ (rot90 v) x)⁻¹ • rot90 v`. -/
theorem eq_rot90_inv_smul {g v x : P} (hv : v ≠ 0)
    (horth : inner ℝ g v = 0) (h1 : inner ℝ g x = 1) :
    inner ℝ (rot90 v) x ≠ 0 ∧ g = (inner ℝ (rot90 v) x)⁻¹ • rot90 v := by
  have hv_sq : ‖v‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hv)
  let c : ℝ := inner ℝ g (rot90 v) / ‖v‖ ^ 2
  have hg_eq : g = c • rot90 v := by
    have hdot : g 0 * v 0 + g 1 * v 1 = 0 := by
      rw [PiLp.inner_apply, Fin.sum_univ_two] at horth
      simpa [mul_comm] using horth
    have hnorm : ‖v‖ ^ 2 = (v 0) ^ 2 + (v 1) ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_two]; simp [sq]
    have hrot : inner ℝ g (rot90 v) = -(g 0) * v 1 + g 1 * v 0 := by
      rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [rot90]; ring
    have hsq : (v 0) ^ 2 + (v 1) ^ 2 ≠ 0 := by rwa [← hnorm]
    ext i
    fin_cases i
    · change g 0 = c * (-v 1)
      dsimp only [c]; rw [hrot, hnorm, div_mul_eq_mul_div, eq_div_iff hsq]
      linear_combination v 0 * hdot
    · change g 1 = c * v 0
      dsimp only [c]; rw [hrot, hnorm, div_mul_eq_mul_div, eq_div_iff hsq]
      linear_combination v 1 * hdot
  have hcx : c * inner ℝ (rot90 v) x = 1 := by
    rw [hg_eq, real_inner_smul_left] at h1; exact h1
  have hden_ne : inner ℝ (rot90 v) x ≠ 0 := fun h0 => by rw [h0, mul_zero] at hcx; norm_num at hcx
  have hc_eq : c = (inner ℝ (rot90 v) x)⁻¹ := eq_inv_of_mul_eq_one_left hcx
  exact ⟨hden_ne, by rw [hg_eq, hc_eq]⟩

/-- Two linear functionals on `P = ℝ²` agreeing on two vectors `e₁, e₂` with `L₁ e₁ = 1`, `L₁ e₂ = 0`,
and `e₂ ≠ 0` are equal. -/
theorem clm_eq_of_eq_pair {L₁ L₂ : P →L[ℝ] ℝ} {e₁ e₂ : P}
    (h1a : L₁ e₁ = 1) (h1b : L₁ e₂ = 0) (he₂ : e₂ ≠ 0)
    (heq1 : L₁ e₁ = L₂ e₁) (heq2 : L₁ e₂ = L₂ e₂) : L₁ = L₂ := by
  have hind : LinearIndependent ℝ ![e₁, e₂] := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have hsum : c 0 • e₁ + c 1 • e₂ = 0 := by simpa [Fin.sum_univ_two] using hc
    have hc0 : c 0 = 0 := by
      have := congrArg L₁ hsum
      simp [h1a, h1b] at this
      exact this
    have hc1 : c 1 = 0 := by
      rw [hc0, zero_smul, zero_add] at hsum
      exact (smul_eq_zero.mp hsum).resolve_right he₂
    fin_cases i <;> assumption
  have hker : Submodule.span ℝ (Set.range ![e₁, e₂]) ≤ LinearMap.ker (L₁ - L₂).toLinearMap := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    fin_cases i <;> simp [heq1, heq2]
  have htop : Submodule.span ℝ (Set.range ![e₁, e₂]) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [finrank_span_eq_card hind]
    simp [P, V]
  rw [htop, top_le_iff] at hker
  ext w
  have hw : (L₁ - L₂) w = 0 := LinearMap.mem_ker.mp (hker ▸ Submodule.mem_top)
  exact sub_eq_zero.mp hw

/-- Helper: in `P = ℝ²`, if `μ` is a `StrongGauge` with `μ (Z 0) = 1`, `μ (Z t) = 1` near `0`,
and `deriv Z 0 ≠ 0`, then `ker (fderiv ℝ μ (Z 0)) ≤ range (fderiv ℝ Z 0)`. -/
theorem ker_le_range_of_curve_on_level {μ : P → ℝ} (hμ : StrongGauge μ) {Z : ℝ → P}
    (hZ_sm : ContDiffAt ℝ ∞ Z 0) (hZ_on : ∀ᶠ t in 𝓝 (0 : ℝ), μ (Z t) = 1)
    (hdZ : deriv Z 0 ≠ 0) :
    LinearMap.ker (fderiv ℝ μ (Z 0)).toLinearMap ≤ LinearMap.range (fderiv ℝ Z 0).toLinearMap := by
  have hZ0 : μ (Z 0) = 1 := hZ_on.self_of_nhds
  have hZ0_ne : Z 0 ≠ 0 := fun h0 => by rw [h0, hμ.zero] at hZ0; norm_num at hZ0
  have hdZ_ker : fderiv ℝ μ (Z 0) (deriv Z 0) = 0 := by
    have h1 := ((hμ.smooth _ hZ0_ne).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt 0
      (hZ_sm.differentiableAt (by simp)).hasDerivAt
    have h2 : HasDerivAt (fun s => μ (Z s)) 0 0 :=
      (hasDerivAt_const (0 : ℝ) (1 : ℝ)).congr_of_eventuallyEq hZ_on
    exact h1.unique h2
  have hfd_ne : fderiv ℝ μ (Z 0) ≠ 0 := by
    intro h0
    have heul := hμ.hom.euler hμ.smooth hZ0_ne
    rw [h0, zero_apply, hZ0] at heul; norm_num at heul
  have hker_dim : Module.finrank ℝ (LinearMap.ker (fderiv ℝ μ (Z 0)).toLinearMap) = 1 := by
    have hrank := LinearMap.finrank_range_add_finrank_ker (fderiv ℝ μ (Z 0)).toLinearMap
    have hfinP : Module.finrank ℝ P = 2 := by simp [P, V]
    have hrange_pos : 0 < Module.finrank ℝ (LinearMap.range (fderiv ℝ μ (Z 0)).toLinearMap) := by
      by_contra h0
      have hr0 : Module.finrank ℝ (LinearMap.range (fderiv ℝ μ (Z 0)).toLinearMap) = 0 := by omega
      have hbot := Submodule.finrank_eq_zero.mp hr0
      apply hfd_ne; ext w
      have hw : fderiv ℝ μ (Z 0) w ∈ (⊥ : Submodule ℝ ℝ) := hbot ▸ ⟨w, rfl⟩
      exact (Submodule.mem_bot ℝ).mp hw
    have hrange_le : Module.finrank ℝ (LinearMap.range (fderiv ℝ μ (Z 0)).toLinearMap) ≤ 1 := by
      simpa using Submodule.finrank_le (LinearMap.range (fderiv ℝ μ (Z 0)).toLinearMap)
    omega
  have hspan_le : Submodule.span ℝ {deriv Z 0} ≤ LinearMap.ker (fderiv ℝ μ (Z 0)).toLinearMap := by
    rw [Submodule.span_singleton_le_iff_mem]; exact hdZ_ker
  have hspan_eq : Submodule.span ℝ {deriv Z 0} = LinearMap.ker (fderiv ℝ μ (Z 0)).toLinearMap := by
    apply Submodule.eq_of_le_of_finrank_eq hspan_le
    rw [finrank_span_singleton hdZ, hker_dim]
  rw [← hspan_eq, Submodule.span_singleton_le_iff_mem]
  refine ⟨1, ?_⟩
  have hfd := ((hZ_sm.differentiableAt (by simp)).hasDerivAt.hasFDerivAt).fderiv
  change fderiv ℝ Z 0 1 = deriv Z 0
  rw [hfd]; simp

/-- Extract `fderiv` equality from `iteratedFDeriv 1` equality without unfolding definitions. -/
private theorem fderiv_eq_of_iteratedFDeriv_one {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f g : E → F} {x : E}
    (h : iteratedFDeriv ℝ 1 f x = iteratedFDeriv ℝ 1 g x) :
    fderiv ℝ f x = fderiv ℝ g x := by
  refine ContinuousLinearMap.ext fun v => ?_
  have h1 := congrArg (fun M => M (fun _ => v)) h
  simpa [iteratedFDeriv_one_apply] using h1

/-- Second derivative along a line equals the diagonal Hessian. -/
private theorem dd_line_eq {f : P → ℝ} {x v : P} (hf : ContDiffAt ℝ ∞ f x) :
    deriv (deriv (fun t : ℝ => f (x + t • v))) 0 = fderiv ℝ (fderiv ℝ f) x v v := by
  have hf_c1 : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y :=
    ((hf.of_le (show (1 : ℕ∞ω) ≤ ∞ by simp)).eventually (by simp)).mono fun _ h => h.differentiableAt (by simp)
  have hline : Tendsto (fun t : ℝ => x + t • v) (𝓝 (0 : ℝ)) (𝓝 x) := by
    have hc : Continuous (fun t : ℝ => x + t • v) :=
      continuous_const.add (continuous_id.smul continuous_const)
    simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto
  have hd1 : deriv (fun t : ℝ => f (x + t • v)) =ᶠ[𝓝 (0 : ℝ)] fun t => fderiv ℝ f (x + t • v) v := by
    filter_upwards [hline.eventually hf_c1] with t ht
    have hl : HasDerivAt (fun s : ℝ => x + s • v) v t := by
      simpa using (hasDerivAt_const t x).fun_add ((hasDerivAt_id' t).smul_const v)
    exact (ht.hasFDerivAt.comp_hasDerivAt t hl).deriv
  rw [(hd1.deriv).eq_of_nhds]
  have hl0 : HasDerivAt (fun s : ℝ => x + s • v) v 0 := by
    simpa using (hasDerivAt_const (0 : ℝ) x).fun_add ((hasDerivAt_id' (0 : ℝ)).smul_const v)
  have hfd_at : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) x) (x + (0 : ℝ) • v) := by
    simpa using ((hf.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)).hasFDerivAt
  have hchain : HasDerivAt (fun t : ℝ => fderiv ℝ f (x + t • v) v)
      (fderiv ℝ (fderiv ℝ f) x v v) 0 := by
    have h1 := hfd_at.comp_hasDerivAt 0 hl0
    exact (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp_hasDerivAt 0 h1
  exact hchain.deriv

/-- At a unit level point `μ x = 1` with `fderiv μ x v = 0`, `hessianDiag (energy μ) x v = fderiv (fderiv μ) x v v`. -/
private theorem hessianDiag_energy_eq_of_ker {μ : P → ℝ} {x v : P}
    (hμ_sm : ContDiffAt ℝ ∞ μ x) (hμ1 : μ x = 1) (hker : fderiv ℝ μ x v = 0) :
    hessianDiag (energy μ) x v = fderiv ℝ (fderiv ℝ μ) x v v := by
  have hE_sm : ContDiffAt ℝ ∞ (energy μ) x := (hμ_sm.pow 2).div_const 2
  have h1 := dd_line_eq (v := v) hE_sm
  have h2 := dd_line_eq (v := v) hμ_sm
  let g : ℝ → ℝ := fun t => μ (x + t • v)
  have hlin_sm : ContDiffAt ℝ ∞ (fun t : ℝ => x + t • v) 0 :=
    contDiffAt_const.add ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) v).contDiff.contDiffAt)
  have hg_sm : ContDiffAt ℝ ∞ g 0 :=
    (show ContDiffAt ℝ ∞ μ (x + (0 : ℝ) • v) by simpa using hμ_sm).comp 0 hlin_sm
  have hg0 : g 0 = 1 := by simpa [g] using hμ1
  have hdg0 : deriv g 0 = 0 := by
    have hl : HasDerivAt (fun s : ℝ => x + s • v) v 0 := by
      simpa using (hasDerivAt_const (0 : ℝ) x).fun_add ((hasDerivAt_id' (0 : ℝ)).smul_const v)
    have hfd_at : HasFDerivAt μ (fderiv ℝ μ x) (x + (0 : ℝ) • v) := by
      simpa using (hμ_sm.differentiableAt (by simp)).hasFDerivAt
    have hfd := (hfd_at.comp_hasDerivAt 0 hl).deriv
    exact hfd.trans hker
  have hEg : (fun t => energy μ (x + t • v)) = fun t => (g t) ^ 2 / 2 := by
    funext t; simp [energy, g]
  have hdE : deriv (fun t => energy μ (x + t • v)) =ᶠ[𝓝 (0 : ℝ)] fun t => g t * deriv g t := by
    have hg_c1 : ∀ᶠ t in 𝓝 (0 : ℝ), DifferentiableAt ℝ g t :=
      ((hg_sm.of_le (show (1 : ℕ∞ω) ≤ ∞ by simp)).eventually (by simp)).mono fun _ h => h.differentiableAt (by simp)
    filter_upwards [hg_c1] with t ht
    rw [hEg]
    have hd1 : HasDerivAt (fun s => (g s) ^ 2 / 2) (g t * deriv g t) t := by
      have hsq := (ht.hasDerivAt.pow 2).div_const 2
      convert hsq using 1; ring
    exact hd1.deriv
  have hddE : deriv (deriv (fun t : ℝ => energy μ (x + t • v))) 0 = deriv (deriv g) 0 := by
    have heq_d : deriv (deriv (fun t : ℝ => energy μ (x + t • v))) 0 = deriv (fun t : ℝ => g t * deriv g t) 0 :=
      (hdE.deriv).eq_of_nhds
    rw [heq_d]
    have hd1 := (hg_sm.differentiableAt (by simp)).hasDerivAt
    have hdg_sm : ContDiffAt ℝ ∞ (deriv g) 0 := by
      simpa [iteratedDeriv_one] using jet_smooth hg_sm 1
    have hd2 := (hdg_sm.differentiableAt (by simp)).hasDerivAt
    have hmul := hd1.fun_mul hd2
    rw [hmul.deriv, hdg0, hg0, zero_mul, one_mul, zero_add]
  have hgoal : hessianDiag (energy μ) x v = fderiv ℝ (fderiv ℝ (energy μ)) x v v := rfl
  rw [hgoal, ← h1, hddE, h2]

/-- Jet equality of shifted graph curves `arc x₀ b₀ g t - o` and `arc x₀ b₀ f t - o`. -/
theorem arc_sub_jet_eq {o x₀ : P} {b₀ : Bool} {f g : ℝ → ℝ}
    (hf : ContDiffAt ℝ ∞ f 0) (hg : AnalyticAt ℝ g 0)
    (hjet : ∀ m : ℕ, iteratedDeriv m f 0 = iteratedDeriv m g 0) (k : ℕ) :
    iteratedFDeriv ℝ k (fun t => arc x₀ b₀ g t - o) 0 =
      iteratedFDeriv ℝ k (fun t => arc x₀ b₀ f t - o) 0 := by
  let γ_an : ℝ → P := fun t => arc x₀ b₀ g t - o
  let γ_orig : ℝ → P := fun t => arc x₀ b₀ f t - o
  have hγ_an_sm : ContDiffAt ℝ ∞ γ_an 0 :=
    (contDiffAt_const.add ((contDiffAt_id.smul contDiffAt_const).add
      ((hg.contDiffAt.of_le (by simp : (∞ : ℕ∞ω) ≤ ω)).smul contDiffAt_const))).sub contDiffAt_const
  have hγ_orig_sm : ContDiffAt ℝ ∞ γ_orig 0 :=
    (contDiffAt_const.add ((contDiffAt_id.smul contDiffAt_const).add
      (hf.smul contDiffAt_const))).sub contDiffAt_const
  have hvan : V3.VanishThrough (fun t => g t - f t) 0 k := by
    intro j _
    have hsub := iteratedFDeriv_sub_at j (hg.contDiffAt (n := j))
      (hf.of_le (by simp : (j : ℕ∞ω) ≤ ∞))
    change iteratedFDeriv ℝ j (g - f) 0 = 0
    rw [hsub, sub_eq_zero]
    refine ContinuousMultilinearMap.ext fun v => ?_
    rw [iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod,
      iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod, hjet j]
  have hdiff : γ_an - γ_orig = fun t => (g t - f t) • basisVec (!b₀) := by
    funext t; simp [γ_an, γ_orig, arc, sub_smul]
  have h0f : iteratedFDeriv ℝ k (γ_an - γ_orig) 0 = 0 := by
    rw [hdiff]
    let L : ℝ →L[ℝ] P := ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (basisVec (!b₀))
    have heq : (fun t => (g t - f t) • basisVec (!b₀)) = L ∘ (fun t => g t - f t) := rfl
    rw [heq, L.iteratedFDeriv_comp_left ((hg.contDiffAt (n := ∞)).sub hf) (by simp),
      hvan k le_rfl]
    exact ContinuousMultilinearMap.ext fun v => by simp
  have hsub := iteratedFDeriv_sub_at k (hγ_an_sm.of_le (by simp : (k : ℕ∞ω) ≤ ∞))
    (hγ_orig_sm.of_le (by simp : (k : ℕ∞ω) ≤ ∞))
  exact sub_eq_zero.mp (hsub.symm.trans h0f)

/-- Extract a real-analytic 1-homogeneous support germ `h_germ` around the unit outward normal `u₀`
of a positively curved planar domain `Ω` at `x₀` from an analytic arc `g` matching the boundary
graph `f` to all orders at `0`. -/
theorem analytic_support_germ_of_graph {Ω : Set P} (hΩ : Domain Ω) (hp : Positive Ω)
    {o x₀ : P} (ho : o ∈ Ω) {b₀ : Bool} {f g : ℝ → ℝ}
    (hgraph : GraphAt (frontier Ω) x₀ b₀ f)
    (hg_an : AnalyticAt ℝ g 0)
    (hjet : ∀ m : ℕ, iteratedDeriv m f 0 = iteratedDeriv m g 0) :
    let γ_an : ℝ → P := fun t => arc x₀ b₀ g t - o
    let N_an : ℝ → P := fun t =>
      (inner ℝ (rot90 (deriv γ_an t)) (γ_an t))⁻¹ • rot90 (deriv γ_an t)
    let u₀ : P := ‖N_an 0‖⁻¹ • N_an 0
    ‖u₀‖ = 1 ∧
    N_an 0 ≠ 0 ∧
    (∀ y ∈ closure Ω, inner ℝ u₀ (y - o) ≤ inner ℝ u₀ (x₀ - o)) ∧
    inner ℝ (rot90 (deriv γ_an 0)) (γ_an 0) ≠ 0 ∧
    inner ℝ (N_an 0) (x₀ - o) = 1 ∧
    ContDiffAt ℝ ω N_an 0 ∧
    deriv N_an 0 ≠ 0 ∧
    ∃ (h_germ : P → ℝ) (ρ : ℝ), 0 < ρ ∧
      ContDiffAt ℝ ω h_germ u₀ ∧
      (∀ y ∈ ball u₀ ρ, ContDiffAt ℝ ∞ h_germ y) ∧
      (∀ᶠ y in 𝓝 u₀, ∀ a : ℝ, 0 < a → h_germ (a • y) = a * h_germ y) ∧
      (∀ k : ℕ, iteratedFDeriv ℝ k h_germ u₀ = iteratedFDeriv ℝ k (centered Ω o) u₀) ∧
      (∀ᶠ t in 𝓝 (0 : ℝ), h_germ (N_an t) = 1) := by
  intro γ_an N_an u₀
  let h_orig : P → ℝ := centered Ω o
  have hh_sg : StrongGauge h_orig := Polar.strong_centered hΩ hp ho
  let μ : P → ℝ := StrongGauge.dual h_orig
  have hμ_sg : StrongGauge μ := hh_sg.strong_dual le_rfl
  have hbody_eq : StrongGauge.body μ o = Ω := body_dual_centered_eq le_rfl hΩ hp ho
  let γ_orig : ℝ → P := fun t => arc x₀ b₀ f t - o
  let N_orig : ℝ → P := fun t =>
    (inner ℝ (rot90 (deriv γ_orig t)) (γ_orig t))⁻¹ • rot90 (deriv γ_orig t)
  have hγ_orig_sm : ∀ᶠ t in 𝓝 (0 : ℝ), ContDiffAt ℝ ∞ γ_orig t :=
    hgraph.2.2.1.mono fun t ht =>
      (contDiffAt_const.add ((contDiffAt_id.smul contDiffAt_const).add (ht.smul contDiffAt_const))).sub
        contDiffAt_const
  have hγ_an_om : ContDiffAt ℝ ω γ_an 0 :=
    (contDiffAt_const.add ((contDiffAt_id.smul contDiffAt_const).add
      (hg_an.contDiffAt.smul contDiffAt_const))).sub contDiffAt_const
  have hderiv_γ_orig : ∀ᶠ t in 𝓝 (0 : ℝ), deriv γ_orig t = velocity b₀ (deriv f t) :=
    hgraph.2.2.1.mono fun t ht => ((arc_deriv x₀ b₀ ht).sub_const o).deriv
  have hγ_jet : ∀ m : ℕ, iteratedDeriv m γ_an 0 = iteratedDeriv m γ_orig 0 := fun m => by
    simp only [iteratedDeriv_eq_iteratedFDeriv]
    rw [arc_sub_jet_eq hgraph.2.2.1.self_of_nhds hg_an hjet m]
  have hdγ0_eq : deriv γ_an 0 = deriv γ_orig 0 := by simpa [iteratedDeriv_one] using hγ_jet 1
  have hγ0_eq : γ_an 0 = γ_orig 0 := by simpa [iteratedDeriv_zero] using hγ_jet 0
  have hγ_orig0 : γ_orig 0 = x₀ - o := by simp [γ_orig, arc, hgraph.2.1]
  have hμ_on : ∀ᶠ t in 𝓝 (0 : ℝ), μ (γ_orig t) = 1 := by
    have hcont : Tendsto (arc x₀ b₀ f) (𝓝 0) (𝓝 x₀) := by
      simpa [arc, hgraph.2.1] using (arc_smooth hgraph).continuousAt.tendsto
    filter_upwards [hcont.eventually hgraph.2.2.2] with t ht
    have hmem : arc x₀ b₀ f t ∈ frontier (StrongGauge.body μ o) := by
      rw [hbody_eq, ht]; cases b₀ <;> simp [arc, along, basisVec]
    exact (frontier_body_iff hμ_sg o _).mp hmem
  let G : ℝ → P := fun t => (InnerProductSpace.toDual ℝ P).symm (fderiv ℝ μ (γ_orig t))
  have hN_eq_G : ∀ᶠ t in 𝓝 (0 : ℝ), inner ℝ (rot90 (deriv γ_orig t)) (γ_orig t) ≠ 0 ∧ N_orig t = G t := by
    filter_upwards [eventually_eventually_nhds.mpr hμ_on, hγ_orig_sm, hderiv_γ_orig] with t htμ htγ htd
    have hγ_ne : γ_orig t ≠ 0 := by
      intro h0; have := htμ.self_of_nhds; rw [h0, hμ_sg.zero] at this; norm_num at this
    have hd_ne : deriv γ_orig t ≠ 0 := by
      rw [htd]; intro h0
      have hproj := congrArg (axisMap b₀) h0
      cases b₀ <;> simp [velocity, basisVec, axisMap] at hproj
    have hder_μ : HasDerivAt (fun s => μ (γ_orig s)) (fderiv ℝ μ (γ_orig t) (deriv γ_orig t)) t :=
      ((hμ_sg.smooth _ hγ_ne).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t
        (htγ.differentiableAt (by simp)).hasDerivAt
    have hder_0 : HasDerivAt (fun s => μ (γ_orig s)) 0 t :=
      (hasDerivAt_const t (1 : ℝ)).congr_of_eventuallyEq htμ
    have horth : inner ℝ (G t) (deriv γ_orig t) = 0 := by
      have := hder_μ.unique hder_0; simpa [G] using this
    have heuler : inner ℝ (G t) (γ_orig t) = 1 := by
      have := hμ_sg.hom.euler hμ_sg.smooth hγ_ne
      rw [htμ.self_of_nhds] at this; simpa [G] using this
    obtain ⟨hden, heq⟩ := eq_rot90_inv_smul hd_ne horth heuler
    exact ⟨hden, heq.symm⟩
  have hden0_ne : inner ℝ (rot90 (deriv γ_orig 0)) (γ_orig 0) ≠ 0 := hN_eq_G.self_of_nhds.1
  have hden_an0_ne : inner ℝ (rot90 (deriv γ_an 0)) (γ_an 0) ≠ 0 := by rwa [hdγ0_eq, hγ0_eq]
  have hN_an0_eq : N_an 0 = N_orig 0 := by simp [N_an, N_orig, hdγ0_eq, hγ0_eq]
  have hN0_inner : inner ℝ (N_an 0) (x₀ - o) = 1 := by
    rw [hN_an0_eq, ← hγ_orig0]
    dsimp only [N_orig]; rw [real_inner_smul_left, inv_mul_cancel₀ hden0_ne]
  have hN0_ne : N_an 0 ≠ 0 := fun h0 => by rw [h0, inner_zero_left] at hN0_inner; norm_num at hN0_inner
  have hu₀_norm : ‖u₀‖ = 1 := by
    simp [u₀, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hN0_ne)]
  have hu₀_supp : ∀ y ∈ closure Ω, inner ℝ u₀ (y - o) ≤ inner ℝ u₀ (x₀ - o) := by
    intro y hy
    have hy_le : μ (y - o) ≤ 1 := hμ_sg.closure_le (hbody_eq.symm ▸ hy)
    have hγ0_ne : γ_orig 0 ≠ 0 := fun h0 => by
      have := hμ_on.self_of_nhds; rw [h0, hμ_sg.zero] at this; norm_num at this
    have hG_le : inner ℝ (G 0) (y - o) ≤ 1 := by
      have := (hμ_sg.derivative_le hγ0_ne (y - o)).trans hy_le
      simpa [G] using this
    rw [← hN_eq_G.self_of_nhds.2, ← hN_an0_eq] at hG_le
    have hN_le : inner ℝ (N_an 0) (y - o) ≤ inner ℝ (N_an 0) (x₀ - o) := by linarith
    have hpos : 0 < ‖N_an 0‖⁻¹ := inv_pos.mpr (norm_pos_iff.mpr hN0_ne)
    have h1 : inner ℝ (‖N_an 0‖⁻¹ • N_an 0) (y - o) = ‖N_an 0‖⁻¹ * inner ℝ (N_an 0) (y - o) :=
      real_inner_smul_left _ _ _
    have h2 : inner ℝ (‖N_an 0‖⁻¹ • N_an 0) (x₀ - o) = ‖N_an 0‖⁻¹ * inner ℝ (N_an 0) (x₀ - o) :=
      real_inner_smul_left _ _ _
    dsimp only [u₀]; rw [h1, h2]
    exact mul_le_mul_of_nonneg_left hN_le hpos.le
  have h_orig_on : ∀ᶠ t in 𝓝 (0 : ℝ), h_orig (N_orig t) = 1 := by
    filter_upwards [hμ_on, hN_eq_G] with t htμ ⟨_, hNG⟩
    rw [hNG]
    have hγ_ne : γ_orig t ≠ 0 := fun h0 => by rw [h0, hμ_sg.zero] at htμ; norm_num at htμ
    apply le_antisymm
    · let A := ContinuousLinearEquiv.refl ℝ P
      obtain ⟨y, hy, hm⟩ := Polar.max_exists hΩ (Polar.pull A (G t))
      dsimp only [h_orig]; rw [centered, Polar.height_eq hΩ hy hm]
      have hy_le : μ (y - o) ≤ 1 := hμ_sg.closure_le (hbody_eq.symm ▸ hy)
      have hle := (hμ_sg.derivative_le hγ_ne (y - o)).trans hy_le
      have hrew : (Polar.pull A (G t)) (y - o) = fderiv ℝ μ (γ_orig t) (y - o) := by
        simp [A, Polar.pull_apply, G]
      rw [hrew]; exact hle
    · have hmem_cl : arc x₀ b₀ f t ∈ closure Ω := by
        rw [← hbody_eq]; exact ((frontier_body_iff hμ_sg o _).mpr htμ).1
      have hge := Polar.height_ge (A := ContinuousLinearEquiv.refl ℝ P) (o := o) (v := G t) hΩ hmem_cl
      have heuler : inner ℝ (G t) (γ_orig t) = 1 := by
        have := hμ_sg.hom.euler hμ_sg.smooth hγ_ne
        rw [htμ] at this; simpa [G] using this
      simpa [h_orig, centered, Polar.pull_apply, real_inner_comm, γ_orig, heuler] using hge
  have hdγ_an_om : ContDiffAt ℝ ω (deriv γ_an) 0 := hγ_an_om.analyticAt.deriv.contDiffAt
  have hdγ_orig_sm : ContDiffAt ℝ ∞ (deriv γ_orig) 0 := by
    have hdf : ContDiffAt ℝ ∞ (deriv f) 0 := by
      simpa [iteratedDeriv_one] using jet_smooth hgraph.2.2.1.self_of_nhds 1
    have h1 : ContDiffAt ℝ ∞ (fun t => velocity b₀ (deriv f t)) 0 :=
      contDiffAt_const.add (hdf.smul contDiffAt_const)
    exact h1.congr_of_eventuallyEq hderiv_γ_orig
  have hN_an_om : ContDiffAt ℝ ω N_an 0 :=
    ((((rot90.contDiff.contDiffAt.comp 0 hdγ_an_om).inner ℝ hγ_an_om).inv hden_an0_ne).smul
      (rot90.contDiff.contDiffAt.comp 0 hdγ_an_om))
  have hN_orig_sm : ContDiffAt ℝ ∞ N_orig 0 :=
    ((((rot90.contDiff.contDiffAt.comp 0 hdγ_orig_sm).inner ℝ hγ_orig_sm.self_of_nhds).inv hden0_ne).smul
      (rot90.contDiff.contDiffAt.comp 0 hdγ_orig_sm))
  have hN_jet : ∀ k : ℕ, iteratedFDeriv ℝ k N_an 0 = iteratedFDeriv ℝ k N_orig 0 := by
    let Φ : P × P → P := fun p => (inner ℝ (rot90 p.1) p.2)⁻¹ • rot90 p.1
    have hΦ_sm : ContDiffAt ℝ ∞ Φ (deriv γ_orig 0, γ_orig 0) :=
      ((((rot90.contDiff.contDiffAt.comp _ contDiffAt_fst).inner ℝ contDiffAt_snd).inv hden0_ne).smul
        (rot90.contDiff.contDiffAt.comp _ contDiffAt_fst))
    have hpair_van : ∀ n, V3.VanishThrough (fun t => (deriv γ_an t, γ_an t) - (deriv γ_orig t, γ_orig t)) 0 n := by
      intro n j _
      have h1 : iteratedDeriv j (deriv γ_an) 0 = iteratedDeriv j (deriv γ_orig) 0 := by
        rw [← iteratedDeriv_succ', ← iteratedDeriv_succ']; exact hγ_jet (j + 1)
      have h2 : iteratedDeriv j γ_an 0 = iteratedDeriv j γ_orig 0 := hγ_jet j
      have hp1 : ContDiffAt ℝ ∞ (fun t => (deriv γ_an t, γ_an t)) 0 :=
        (hdγ_an_om.of_le (by simp)).prodMk (hγ_an_om.of_le (by simp))
      have hp2 : ContDiffAt ℝ ∞ (fun t => (deriv γ_orig t, γ_orig t)) 0 :=
        hdγ_orig_sm.prodMk hγ_orig_sm.self_of_nhds
      have hsub := iteratedFDeriv_sub_at j (hp1.of_le (by simp : (j : ℕ∞ω) ≤ ∞))
        (hp2.of_le (by simp : (j : ℕ∞ω) ≤ ∞))
      change iteratedFDeriv ℝ j ((fun t => (deriv γ_an t, γ_an t)) - (fun t => (deriv γ_orig t, γ_orig t))) 0 = 0
      rw [hsub, sub_eq_zero]
      refine ContinuousMultilinearMap.ext fun v => ?_
      rw [iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod,
        iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod]
      congr 1
      have hfst : (iteratedDeriv j (fun t => (deriv γ_an t, γ_an t)) 0).1 =
          (iteratedDeriv j (fun t => (deriv γ_orig t, γ_orig t)) 0).1 :=
        (clm_iteratedDeriv_comp (ContinuousLinearMap.fst ℝ P P) hp1 (n := j)).symm.trans
          (h1.trans (clm_iteratedDeriv_comp (ContinuousLinearMap.fst ℝ P P) hp2 (n := j)))
      have hsnd : (iteratedDeriv j (fun t => (deriv γ_an t, γ_an t)) 0).2 =
          (iteratedDeriv j (fun t => (deriv γ_orig t, γ_orig t)) 0).2 :=
        (clm_iteratedDeriv_comp (ContinuousLinearMap.snd ℝ P P) hp1 (n := j)).symm.trans
          (h2.trans (clm_iteratedDeriv_comp (ContinuousLinearMap.snd ℝ P P) hp2 (n := j)))
      exact Prod.ext hfst hsnd
    intro k
    have hpost := (hpair_van k).postcomp
      ((hdγ_an_om.of_le (by simp)).prodMk (hγ_an_om.of_le (by simp)))
      (hdγ_orig_sm.prodMk hγ_orig_sm.self_of_nhds) hΦ_sm
    have h0f : iteratedFDeriv ℝ k (N_an - N_orig) 0 = 0 := hpost k le_rfl
    have hsub := iteratedFDeriv_sub_at k (hN_an_om.of_le (by simp : (k : ℕ∞ω) ≤ ω))
      (hN_orig_sm.of_le (by simp : (k : ℕ∞ω) ≤ ∞))
    exact sub_eq_zero.mp (hsub.symm.trans h0f)
  have hdN_eq : deriv N_an 0 = deriv N_orig 0 := by
    rw [← iteratedDeriv_one, ← iteratedDeriv_one, iteratedDeriv_eq_iteratedFDeriv,
      iteratedDeriv_eq_iteratedFDeriv, hN_jet 1]
  have hdN0_ne : deriv N_an 0 ≠ 0 := by
    rw [hdN_eq]
    have hγ0_ne : γ_orig 0 ≠ 0 := fun h0 => by
      have := hμ_on.self_of_nhds; rw [h0, hμ_sg.zero] at this; norm_num at this
    have hdγ0_ne : deriv γ_orig 0 ≠ 0 := by
      rw [hderiv_γ_orig.self_of_nhds]; intro h0
      have hproj := congrArg (axisMap b₀) h0
      cases b₀ <;> simp [velocity, basisVec, axisMap] at hproj
    have hder_G : HasDerivAt G ((InnerProductSpace.toDual ℝ P).symm
        (fderiv ℝ (fderiv ℝ μ) (γ_orig 0) (deriv γ_orig 0))) 0 := by
      have hfd := (((hμ_sg.smooth _ hγ0_ne).fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)).hasFDerivAt
      have hcomp := hfd.comp_hasDerivAt 0 (hγ_orig_sm.self_of_nhds.differentiableAt (by simp)).hasDerivAt
      exact (InnerProductSpace.toDual ℝ P).symm.hasFDerivAt.comp_hasDerivAt 0 hcomp
    have hder_N : HasDerivAt N_orig ((InnerProductSpace.toDual ℝ P).symm
        (fderiv ℝ (fderiv ℝ μ) (γ_orig 0) (deriv γ_orig 0))) 0 :=
      hder_G.congr_of_eventuallyEq (hN_eq_G.mono fun _ h => h.2)
    have hcurv_pos : 0 < inner ℝ (deriv N_orig 0) (deriv γ_orig 0) := by
      rw [hder_N.deriv]
      have h1 : inner ℝ ((InnerProductSpace.toDual ℝ P).symm
          (fderiv ℝ (fderiv ℝ μ) (γ_orig 0) (deriv γ_orig 0))) (deriv γ_orig 0) =
          fderiv ℝ (fderiv ℝ μ) (γ_orig 0) (deriv γ_orig 0) (deriv γ_orig 0) := by simp
      rw [h1]
      have hker : fderiv ℝ μ (γ_orig 0) (deriv γ_orig 0) = 0 := by
        have hder_μ := ((hμ_sg.smooth _ hγ0_ne).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt 0
          (hγ_orig_sm.self_of_nhds.differentiableAt (by simp)).hasDerivAt
        have hder_0 : HasDerivAt (fun s => μ (γ_orig s)) 0 0 :=
          (hasDerivAt_const (0 : ℝ) (1 : ℝ)).congr_of_eventuallyEq hμ_on
        exact hder_μ.unique hder_0
      have hcurv := hμ_sg.curved (γ_orig 0) hγ0_ne (deriv γ_orig 0) hdγ0_ne
      have hE_eq : hessianDiag (energy μ) (γ_orig 0) (deriv γ_orig 0) =
          fderiv ℝ (fderiv ℝ μ) (γ_orig 0) (deriv γ_orig 0) (deriv γ_orig 0) :=
        hessianDiag_energy_eq_of_ker (hμ_sg.smooth _ hγ0_ne) hμ_on.self_of_nhds hker
      rwa [← hE_eq]
    intro h0; rw [h0, inner_zero_left] at hcurv_pos; exact lt_irrefl 0 hcurv_pos
  have hsurj : LinearMap.ker (fderiv ℝ h_orig (N_an 0)).toLinearMap ≤
      LinearMap.range (fderiv ℝ N_an 0).toLinearMap := by
    have h1 := ker_le_range_of_curve_on_level hh_sg hN_orig_sm h_orig_on (hdN_eq ▸ hdN0_ne)
    have hfd_eq : fderiv ℝ N_an 0 = fderiv ℝ N_orig 0 :=
      fderiv_eq_of_iteratedFDeriv_one (hN_jet 1)
    rwa [hN_an0_eq, hfd_eq]
  obtain ⟨h_germ, ρ, hρ, hg_om, hg_sm, hg_hom, hg_jet, hg_on⟩ :=
    extract_radial_gauge le_rfl hh_sg hN_an_om hN_orig_sm
      (by rw [hN_an0_eq]; exact h_orig_on.self_of_nhds) h_orig_on hN_jet hsurj
  exact ⟨hu₀_norm, hN0_ne, hu₀_supp, hden_an0_ne, hN0_inner, hN_an_om, hdN0_ne,
    h_germ, ρ, hρ, hg_om, hg_sm, hg_hom, hg_jet, hg_on⟩

/-- Rolle uniqueness: if `φ a = 0`, `φ b = 0`, and `φ` has nonzero derivative on `[min a b, max a b]`,
then `a = b`. -/
private theorem eq_of_zero_nonzero_deriv {φ d : ℝ → ℝ} {a b : ℝ}
    (ha : φ a = 0) (hb : φ b = 0)
    (hd : ∀ u ∈ Set.Icc (min a b) (max a b), HasDerivAt φ (d u) u ∧ d u ≠ 0) : a = b := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hmin : min a b = a := min_eq_left hlt.le
    have hmax : max a b = b := max_eq_right hlt.le
    obtain ⟨c, hc_mem, hc_der⟩ := exists_deriv_eq_zero hlt
      (fun u hu => (hd u (by rwa [hmin, hmax])).1.continuousAt.continuousWithinAt) (ha.trans hb.symm)
    have hseg := hd c (by rw [hmin, hmax]; exact Set.Ioo_subset_Icc_self hc_mem)
    exact hseg.2 (hseg.1.deriv.symm.trans hc_der)
  · have hmin : min a b = b := min_eq_right hgt.le
    have hmax : max a b = a := max_eq_left hgt.le
    obtain ⟨c, hc_mem, hc_der⟩ := exists_deriv_eq_zero hgt
      (fun u hu => (hd u (by rwa [hmin, hmax])).1.continuousAt.continuousWithinAt) (hb.trans ha.symm)
    have hseg := hd c (by rw [hmin, hmax]; exact Set.Ioo_subset_Icc_self hc_mem)
    exact hseg.2 (hseg.1.deriv.symm.trans hc_der)

/-- Standalone helper: if an opaque `StrongGauge μ'` satisfies `μ' (arc x₀ b₀ g t - o) = 1`
near `0` with `g 0 = 0` and `AnalyticAt ℝ g 0`, then `GraphAt (frontier (body μ' o)) x₀ b₀ g`. -/
private theorem graphAt_of_level_curve {μ' : P → ℝ} (hμ' : StrongGauge μ')
    {o x₀ : P} {b₀ : Bool} {g : ℝ → ℝ} (hg0 : g 0 = 0) (hg_an : AnalyticAt ℝ g 0)
    (hμ'_on : ∀ᶠ t in 𝓝 (0 : ℝ), μ' (arc x₀ b₀ g t - o) = 1) :
    GraphAt (frontier (StrongGauge.body μ' o)) x₀ b₀ g := by
  let γ_an : ℝ → P := fun t => arc x₀ b₀ g t - o
  have hγ_an0 : γ_an 0 = x₀ - o := by simp [γ_an, arc, hg0]
  have hγ_an_om : ContDiffAt ℝ ω γ_an 0 :=
    (contDiffAt_const.add ((contDiffAt_id.smul contDiffAt_const).add
      (hg_an.contDiffAt.smul contDiffAt_const))).sub contDiffAt_const
  have hμ'0 : μ' (x₀ - o) = 1 := hγ_an0 ▸ hμ'_on.self_of_nhds
  have hx₀_ne : x₀ - o ≠ 0 := fun h0 => by rw [h0, hμ'.zero] at hμ'0; norm_num at hμ'0
  have hdγ_an0 : deriv γ_an 0 = basisVec b₀ + deriv g 0 • basisVec (!b₀) := by
    have h1 : HasDerivAt γ_an (velocity b₀ (deriv g 0)) 0 :=
      (arc_deriv x₀ b₀ (hg_an.contDiffAt (n := ∞))).sub_const o
    simpa [velocity] using h1.deriv
  have hker_tan : fderiv ℝ μ' (x₀ - o) (deriv γ_an 0) = 0 := by
    have hfd : HasFDerivAt μ' (fderiv ℝ μ' (γ_an 0)) (γ_an 0) :=
      ((hμ'.smooth _ (hγ_an0.symm ▸ hx₀_ne)).differentiableAt (by simp)).hasFDerivAt
    have h1 := hfd.comp_hasDerivAt 0 (hγ_an_om.differentiableAt (by simp)).hasDerivAt
    have h2 : HasDerivAt (fun t => μ' (γ_an t)) 0 0 :=
      (hasDerivAt_const (0 : ℝ) (1 : ℝ)).congr_of_eventuallyEq hμ'_on
    simpa [hγ_an0] using h1.unique h2
  have htrans_ne : fderiv ℝ μ' (x₀ - o) (basisVec (!b₀)) ≠ 0 := by
    intro h0
    have h0b : fderiv ℝ μ' (x₀ - o) (basisVec b₀) = 0 := by
      rw [hdγ_an0, map_add, map_smul, h0, smul_zero, add_zero] at hker_tan; exact hker_tan
    have hall : fderiv ℝ μ' (x₀ - o) (x₀ - o) = 0 := by
      have hdecomp : x₀ - o = along b₀ (x₀ - o) • basisVec b₀ + along (!b₀) (x₀ - o) • basisVec (!b₀) := by
        cases b₀ <;> ext i <;> fin_cases i <;> simp [along, basisVec]
      conv_lhs => arg 2; rw [hdecomp]
      rw [map_add, map_smul, map_smul, h0b, h0, smul_zero, smul_zero, add_zero]
    have heul := hμ'.hom.euler hμ'.smooth hx₀_ne
    rw [hall, hμ'0] at heul; norm_num at heul
  refine ⟨(frontier_body_iff hμ' o x₀).mpr hμ'0, hg0, ?_, ?_⟩
  · obtain ⟨p, r, hp_an⟩ := hg_an
    filter_upwards [Metric.eball_mem_nhds 0 hp_an.r_pos] with t ht
    exact (hp_an.analyticAt_of_mem ht).contDiffAt
  · let q : ℝ × ℝ → P := fun p => x₀ + p.1 • basisVec b₀ + p.2 • basisVec (!b₀) - o
    let Ψ : ℝ × ℝ → ℝ := fun p => μ' (q p) - 1
    have hΨ_pt0 : q (0, 0) = x₀ - o := by simp [q]
    have hΨ_c1 : ∀ᶠ p : ℝ × ℝ in 𝓝 (0, 0),
        q p ≠ 0 ∧ fderiv ℝ μ' (q p) (basisVec (!b₀)) ≠ 0 := by
      have hq_cont : Tendsto q (𝓝 (0, 0)) (𝓝 (x₀ - o)) := by
        have hc : Continuous q := ((continuous_const.add (continuous_fst.smul continuous_const)).add
          (continuous_snd.smul continuous_const)).sub continuous_const
        simpa [hΨ_pt0] using (hc.continuousAt (x := ((0 : ℝ), (0 : ℝ)))).tendsto
      have hμ'_ne : ∀ᶠ x in 𝓝 (x₀ - o), x ≠ 0 := eventually_ne_nhds hx₀_ne
      have hfd_ne : ∀ᶠ x in 𝓝 (x₀ - o), fderiv ℝ μ' x (basisVec (!b₀)) ≠ 0 :=
        (((hμ'.smooth _ hx₀_ne).continuousAt_fderiv (by simp)).clm_apply continuousAt_const).eventually
          (eventually_ne_nhds htrans_ne)
      exact hq_cont.eventually (hμ'_ne.and hfd_ne)
    obtain ⟨δ, hδ_pos, hball_Ψ⟩ := Metric.mem_nhds_iff.mp hΨ_c1
    obtain ⟨δ₁, hδ₁_pos, hball_g⟩ := Metric.mem_nhds_iff.mp
      (hμ'_on.and (hg_an.continuousAt.eventually (Metric.ball_mem_nhds (g 0) hδ_pos)))
    let ρ := min δ δ₁
    have hρ_pos : 0 < ρ := lt_min hδ_pos hδ₁_pos
    have hcoord_cont : Tendsto (fun y : P => (along b₀ (y - x₀), along (!b₀) (y - x₀)))
        (𝓝 x₀) (𝓝 (0, 0)) := by
      have hc : Continuous (fun y : P => (along b₀ (y - x₀), along (!b₀) (y - x₀))) := by
        refine Continuous.prodMk ?_ ?_ <;>
        · cases b₀ <;> simp only [along, Bool.not_false, Bool.not_true, ↓reduceIte] <;>
          exact (EuclideanSpace.proj _ : P →L[ℝ] ℝ).continuous.comp (continuous_id.sub continuous_const)
      simpa [along] using (hc.continuousAt (x := x₀)).tendsto
    filter_upwards [hcoord_cont.eventually (Metric.ball_mem_nhds (0, 0) hρ_pos)] with y hy
    rw [frontier_body_iff hμ' o y]
    let t := along b₀ (y - x₀)
    let s := along (!b₀) (y - x₀)
    have hy_decomp : y - o = q (t, s) := by
      have h1 : y - x₀ = t • basisVec b₀ + s • basisVec (!b₀) := by
        cases b₀ <;> ext i <;> fin_cases i <;> simp [t, s, along, basisVec]
      dsimp only [q]
      calc y - o = x₀ + (y - x₀) - o := by abel
        _ = x₀ + t • basisVec b₀ + s • basisVec (!b₀) - o := by rw [h1]; abel
    have hdist : dist (t, s) (0, 0) < ρ := hy
    rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, sub_zero, sub_zero] at hdist
    have ht_lt : |t| < δ₁ := hdist.1.trans_le (min_le_right _ _)
    have ht_lt_δ : |t| < δ := hdist.1.trans_le (min_le_left _ _)
    have hs_lt_δ : |s| < δ := hdist.2.trans_le (min_le_left _ _)
    have hgt_pair := hball_g (show t ∈ Metric.ball (0 : ℝ) δ₁ by simpa [mem_ball_zero_iff, Real.norm_eq_abs] using ht_lt)
    have hgt_on : μ' (γ_an t) = 1 := hgt_pair.1
    have hgt_lt_δ : |g t| < δ := by simpa [hg0, mem_ball_zero_iff, Real.norm_eq_abs] using hgt_pair.2
    have hΨ_gt : Ψ (t, g t) = 0 := by
      dsimp only [Ψ, q]
      have heq : x₀ + t • basisVec b₀ + g t • basisVec (!b₀) - o = γ_an t := by
        simp [γ_an, arc]; abel
      rw [heq, hgt_on, sub_self]
    constructor
    · intro hμy
      have hΨ_s : Ψ (t, s) = 0 := by dsimp only [Ψ]; rw [← hy_decomp, hμy, sub_self]
      have hball_seg : ∀ u ∈ Set.Icc (min s (g t)) (max s (g t)), (t, u) ∈ Metric.ball ((0 : ℝ), (0 : ℝ)) δ := by
        intro u hu
        rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, sub_zero, sub_zero]
        refine ⟨ht_lt_δ, abs_lt.mpr ⟨?_, ?_⟩⟩
        · have h1 := (abs_lt.mp hs_lt_δ).1
          have h2 := (abs_lt.mp hgt_lt_δ).1
          have h3 : min s (g t) ≤ u := hu.1
          rcases min_cases s (g t) with ⟨hm, _⟩ | ⟨hm, _⟩ <;> linarith
        · have h1 := (abs_lt.mp hs_lt_δ).2
          have h2 := (abs_lt.mp hgt_lt_δ).2
          have h3 : u ≤ max s (g t) := hu.2
          rcases max_cases s (g t) with ⟨hm, _⟩ | ⟨hm, _⟩ <;> linarith
      exact eq_of_zero_nonzero_deriv (φ := fun r => Ψ (t, r))
        (d := fun u => fderiv ℝ μ' (q (t, u)) (basisVec (!b₀)))
        hΨ_s hΨ_gt fun u hu => by
          have ⟨hq_ne, hfd_ne⟩ := hball_Ψ (hball_seg u hu)
          refine ⟨?_, hfd_ne⟩
          have hlin : HasDerivAt (fun r : ℝ => q (t, r)) (basisVec (!b₀)) u := by
            simpa [q] using (((hasDerivAt_const u (x₀ + t • basisVec b₀)).fun_add
              ((hasDerivAt_id' u).smul_const (basisVec (!b₀)))).sub_const o)
          exact (((hμ'.smooth _ hq_ne).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt u hlin).sub_const 1
    · intro hs_eq
      change s = g t at hs_eq
      rw [hy_decomp, hs_eq]
      have heq : q (t, g t) = γ_an t := by simp [q, γ_an, arc]; abel
      rw [heq]; exact hgt_on

/-- Part 1 of recovery: if `h'` is a `StrongGauge` satisfying `h' (N_an t) = 1` near `0`, then
`dual h' (arc x₀ b₀ g t - o) = 1` near `0` and `GraphAt (frontier (body (dual h') o)) x₀ b₀ g`. -/
theorem graphAt_of_support_eq {o x₀ : P} {b₀ : Bool} {g : ℝ → ℝ}
    (hg0 : g 0 = 0) (hg_an : AnalyticAt ℝ g 0)
    {h' : P → ℝ} (hh' : StrongGauge h')
    (h_eq_germ : ∀ᶠ t in 𝓝 (0 : ℝ), h' ((inner ℝ (rot90 (deriv (fun s => arc x₀ b₀ g s - o) t))
      (arc x₀ b₀ g t - o))⁻¹ • rot90 (deriv (fun s => arc x₀ b₀ g s - o) t)) = 1)
    (hden0 : inner ℝ (rot90 (deriv (fun s => arc x₀ b₀ g s - o) 0)) (arc x₀ b₀ g 0 - o) ≠ 0)
    (hdN0 : deriv (fun t => (inner ℝ (rot90 (deriv (fun s => arc x₀ b₀ g s - o) t))
      (arc x₀ b₀ g t - o))⁻¹ • rot90 (deriv (fun s => arc x₀ b₀ g s - o) t)) 0 ≠ 0) :
    (∀ᶠ t in 𝓝 (0 : ℝ), StrongGauge.dual h' (arc x₀ b₀ g t - o) = 1) ∧
    GraphAt (frontier (StrongGauge.body (StrongGauge.dual h') o)) x₀ b₀ g := by
  let γ_an : ℝ → P := fun t => arc x₀ b₀ g t - o
  let N_an : ℝ → P := fun t => (inner ℝ (rot90 (deriv γ_an t)) (γ_an t))⁻¹ • rot90 (deriv γ_an t)
  let Ω' := StrongGauge.body (StrongGauge.dual h') o
  have hμ' : StrongGauge (StrongGauge.dual h') := hh'.strong_dual le_rfl
  have hγ_an0 : γ_an 0 = x₀ - o := by simp [γ_an, arc, hg0]
  have hγ_an_om : ContDiffAt ℝ ω γ_an 0 :=
    (contDiffAt_const.add ((contDiffAt_id.smul contDiffAt_const).add
      (hg_an.contDiffAt.smul contDiffAt_const))).sub contDiffAt_const
  have hdγ_an_om : ContDiffAt ℝ ω (deriv γ_an) 0 := hγ_an_om.analyticAt.deriv.contDiffAt
  have hN_an_om : ContDiffAt ℝ ω N_an 0 :=
    ((((rot90.contDiff.contDiffAt.comp 0 hdγ_an_om).inner ℝ hγ_an_om).inv hden0).smul
      (rot90.contDiff.contDiffAt.comp 0 hdγ_an_om))
  have hden_ev : ∀ᶠ t in 𝓝 (0 : ℝ), inner ℝ (rot90 (deriv γ_an t)) (γ_an t) ≠ 0 :=
    (((rot90.continuous.continuousAt.comp hdγ_an_om.continuousAt).inner
      hγ_an_om.continuousAt).eventually (eventually_ne_nhds hden0))
  have hμ'_on : ∀ᶠ t in 𝓝 (0 : ℝ), StrongGauge.dual h' (γ_an t) = 1 := by
    have hN_c1 : ∀ᶠ t in 𝓝 (0 : ℝ), ContDiffAt ℝ (1 : ℕ∞ω) N_an t :=
      (hN_an_om.of_le (by simp : (1 : ℕ∞ω) ≤ ω)).eventually (by simp)
    have hγ_c1 : ∀ᶠ t in 𝓝 (0 : ℝ), ContDiffAt ℝ (1 : ℕ∞ω) γ_an t :=
      (hγ_an_om.of_le (by simp : (1 : ℕ∞ω) ≤ ω)).eventually (by simp)
    have hdN_ev : ∀ᶠ t in 𝓝 (0 : ℝ), deriv N_an t ≠ 0 :=
      hN_an_om.analyticAt.deriv.continuousAt.eventually (eventually_ne_nhds hdN0)
    filter_upwards [eventually_eventually_nhds.mpr h_eq_germ, hN_c1, hγ_c1,
      eventually_eventually_nhds.mpr hden_ev, hdN_ev] with t ht_h htN htγ htden htdN
    have hht : h' (N_an t) = 1 := ht_h.self_of_nhds
    have hNt_ne : N_an t ≠ 0 := fun h0 => by rw [h0, hh'.zero] at hht; norm_num at hht
    have hinner1 : inner ℝ (N_an t) (γ_an t) = 1 := by
      dsimp only [N_an]; rw [real_inner_smul_left, inv_mul_cancel₀ htden.self_of_nhds]
    have h1_a : fderiv ℝ h' (N_an t) (N_an t) = 1 := by
      rw [hh'.hom.euler hh'.smooth hNt_ne, hht]
    have h1_b : fderiv ℝ h' (N_an t) (deriv N_an t) = 0 := by
      have hda := ((hh'.smooth _ hNt_ne).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t
        (htN.differentiableAt (by simp)).hasDerivAt
      have hdb : HasDerivAt (fun s => h' (N_an s)) 0 t :=
        (hasDerivAt_const t (1 : ℝ)).congr_of_eventuallyEq ht_h
      exact hda.unique hdb
    have h2_b : inner ℝ (γ_an t) (deriv N_an t) = 0 := by
      have hinner_ev : ∀ᶠ s in 𝓝 t, inner ℝ (N_an s) (γ_an s) = 1 :=
        htden.mono fun s hs => by dsimp only [N_an]; rw [real_inner_smul_left, inv_mul_cancel₀ hs]
      have hda := (htN.differentiableAt (by simp)).hasDerivAt.inner ℝ
        (htγ.differentiableAt (by simp)).hasDerivAt
      have hdb : HasDerivAt (fun s => inner ℝ (N_an s) (γ_an s)) 0 t :=
        (hasDerivAt_const t (1 : ℝ)).congr_of_eventuallyEq hinner_ev
      have hsum := hda.unique hdb
      have horth : inner ℝ (N_an t) (deriv γ_an t) = 0 := by
        dsimp only [N_an]; rw [real_inner_smul_left, inner_rot90_self, mul_zero]
      rw [horth, zero_add, real_inner_comm] at hsum
      exact hsum
    have hfd_eq : fderiv ℝ h' (N_an t) = (InnerProductSpace.toDual ℝ P) (γ_an t) :=
      clm_eq_of_eq_pair h1_a h1_b htdN
        (by rw [h1_a]; simpa [real_inner_comm] using hinner1.symm)
        (by rw [h1_b]; simpa using h2_b.symm)
    have hgrad_eq : (InnerProductSpace.toDual ℝ P).symm (fderiv ℝ h' (N_an t)) = γ_an t := by
      rw [hfd_eq, LinearIsometryEquiv.symm_apply_apply]
    have hle : StrongGauge.dual h' (γ_an t) ≤ 1 := hgrad_eq ▸ hh'.dual_gradient le_rfl hNt_ne
    have hge : 1 ≤ StrongGauge.dual h' (γ_an t) := by
      have := hh'.dual_ge le_rfl (v := γ_an t) (x := N_an t) hht.le
      rwa [real_inner_comm, hinner1] at this
    exact le_antisymm hle hge
  exact ⟨hμ'_on, graphAt_of_level_curve hμ' hg0 hg_an hμ'_on⟩

/-- Part 2 of recovery: from `GraphAt (frontier (body μ' o)) x₀ b₀ g` (where `g` is analytic and
matches `f` to all orders), deduce `ContDiffAt ℝ ω μ' (x₀ - o)` and infinite-order jet equality
with `μ := dual (centered Ω o)` at `x₀ - o`. -/
theorem analytic_dual_of_graphAt {Ω : Set P} (hΩ : Domain Ω) (hp : Positive Ω)
    {o x₀ : P} (ho : o ∈ Ω) {b₀ : Bool} {f g : ℝ → ℝ}
    (hgraph : GraphAt (frontier Ω) x₀ b₀ f)
    (hg_an : AnalyticAt ℝ g 0)
    (hjet : ∀ m : ℕ, iteratedDeriv m f 0 = iteratedDeriv m g 0)
    {μ' : P → ℝ} (hμ' : StrongGauge μ')
    (hgraph' : GraphAt (frontier (StrongGauge.body μ' o)) x₀ b₀ g) :
    ContDiffAt ℝ ω μ' (x₀ - o) ∧
    (∀ k : ℕ, iteratedFDeriv ℝ k μ' (x₀ - o) =
      iteratedFDeriv ℝ k (StrongGauge.dual (centered Ω o)) (x₀ - o)) := by
  let γ_an : ℝ → P := fun t => arc x₀ b₀ g t - o
  let γ_orig : ℝ → P := fun t => arc x₀ b₀ f t - o
  have hh_sg : StrongGauge (centered Ω o) := Polar.strong_centered hΩ hp ho
  have hμ : StrongGauge (StrongGauge.dual (centered Ω o)) := hh_sg.strong_dual le_rfl
  have hbody_eq : StrongGauge.body (StrongGauge.dual (centered Ω o)) o = Ω :=
    body_dual_centered_eq le_rfl hΩ hp ho
  have hγ_an0 : γ_an 0 = x₀ - o := by simp [γ_an, arc, hgraph'.2.1]
  have hγ_orig0 : γ_orig 0 = x₀ - o := by simp [γ_orig, arc, hgraph.2.1]
  have hγ_an_om : ContDiffAt ℝ ω γ_an 0 :=
    (contDiffAt_const.add ((contDiffAt_id.smul contDiffAt_const).add
      (hg_an.contDiffAt.smul contDiffAt_const))).sub contDiffAt_const
  have hγ_orig_sm : ContDiffAt ℝ ∞ γ_orig 0 :=
    (contDiffAt_const.add ((contDiffAt_id.smul contDiffAt_const).add
      (hgraph.2.2.1.self_of_nhds.smul contDiffAt_const))).sub contDiffAt_const
  have hμ'_on : ∀ᶠ t in 𝓝 (0 : ℝ), μ' (γ_an t) = 1 := by
    have hcont : Tendsto (arc x₀ b₀ g) (𝓝 0) (𝓝 x₀) := by
      simpa [arc, hgraph'.2.1] using (arc_smooth hgraph').continuousAt.tendsto
    filter_upwards [hcont.eventually hgraph'.2.2.2] with t ht
    have hmem : arc x₀ b₀ g t ∈ frontier (StrongGauge.body μ' o) := by
      rw [ht]; cases b₀ <;> simp [arc, along, basisVec]
    exact (frontier_body_iff hμ' o _).mp hmem
  have hμ'0 : μ' (x₀ - o) = 1 := hγ_an0 ▸ hμ'_on.self_of_nhds
  have hx₀_ne : x₀ - o ≠ 0 := fun h0 => by rw [h0, hμ'.zero] at hμ'0; norm_num at hμ'0
  have hdγ_an0_ne : deriv γ_an 0 ≠ 0 := by
    have h1 : HasDerivAt γ_an (velocity b₀ (deriv g 0)) 0 :=
      (arc_deriv x₀ b₀ (hg_an.contDiffAt.of_le (by simp : (∞ : ℕ∞ω) ≤ ω))).sub_const o
    rw [h1.deriv]; intro h0
    have hproj := congrArg (axisMap b₀) h0
    cases b₀ <;> simp [velocity, basisVec, axisMap] at hproj
  have heq_of_on_γ : ∀ q : P → ℝ,
      (∀ᶠ y in 𝓝 (‖x₀ - o‖⁻¹ • (x₀ - o)), ∀ a : ℝ, 0 < a → q (a • y) = a * q y) →
      (∀ᶠ t in 𝓝 (0 : ℝ), q (γ_an t) = 1) →
      μ' =ᶠ[𝓝 (x₀ - o)] q := by
    intro q hq_hom hq_on
    have hproj_cont : Tendsto (fun w : P => (μ' w)⁻¹ • w) (𝓝 (x₀ - o)) (𝓝 (x₀ - o)) := by
      have hc : ContinuousAt (fun w : P => (μ' w)⁻¹ • w) (x₀ - o) :=
        ((hμ'.continuous.continuousAt.inv₀ (by rw [hμ'0]; norm_num)).smul continuousAt_id)
      simpa [hμ'0] using hc.tendsto
    have hunit_cont : Tendsto (fun w : P => ‖w‖⁻¹ • w) (𝓝 (x₀ - o)) (𝓝 (‖x₀ - o‖⁻¹ • (x₀ - o))) :=
      ((continuousAt_id.norm.inv₀ (norm_ne_zero_iff.mpr hx₀_ne)).smul continuousAt_id).tendsto
    have hadd_cont : Tendsto (fun w : P => o + (μ' w)⁻¹ • w) (𝓝 (x₀ - o)) (𝓝 x₀) := by
      simpa [add_sub_cancel] using (tendsto_const_nhds (x := o)).add hproj_cont
    let h_along : P → ℝ := fun y => along b₀ (y - x₀)
    have hh_along : Continuous h_along := by
      cases b₀ <;> simp only [h_along, along, ↓reduceIte] <;>
        exact (EuclideanSpace.proj _ : P →L[ℝ] ℝ).continuous.comp (continuous_id.sub continuous_const)
    have ht_cont : Tendsto (fun w : P => h_along (o + (μ' w)⁻¹ • w)) (𝓝 (x₀ - o)) (𝓝 0) := by
      have h0 : h_along x₀ = 0 := by simp [h_along, along]
      exact h0 ▸ (hh_along.continuousAt (x := x₀)).tendsto.comp hadd_cont
    have hpos_ev : ∀ᶠ w in 𝓝 (x₀ - o), 0 < μ' w :=
      hμ'.continuous.continuousAt.eventually (lt_mem_nhds (by rw [hμ'0]; exact zero_lt_one))
    have hne_ev : ∀ᶠ w in 𝓝 (x₀ - o), w ≠ 0 := eventually_ne_nhds hx₀_ne
    filter_upwards [hpos_ev, hne_ev, hunit_cont.eventually hq_hom,
      hadd_cont.eventually hgraph'.2.2.2, ht_cont.eventually hq_on] with w hw_pos hw_ne hw_hom hw_gr hw_q
    let c := μ' w
    have hmem_fr : o + c⁻¹ • w ∈ frontier (StrongGauge.body μ' o) := by
      rw [frontier_body_iff hμ' o, add_sub_cancel_left, hμ'.hom _ (inv_pos.mpr hw_pos).le,
        inv_mul_cancel₀ hw_pos.ne']
    have hgr_eq : along (!b₀) (o + c⁻¹ • w - x₀) = g (along b₀ (o + c⁻¹ • w - x₀)) := hw_gr.mp hmem_fr
    let t := along b₀ (o + c⁻¹ • w - x₀)
    have hvec_eq : c⁻¹ • w = γ_an t := by
      have hdecomp : o + c⁻¹ • w - x₀ = t • basisVec b₀ + g t • basisVec (!b₀) := by
        cases b₀
        · have hgr' : (o + c⁻¹ • w - x₀) 1 = g t := hgr_eq
          have ht' : (o + c⁻¹ • w - x₀) 0 = t := rfl
          ext i; fin_cases i
          · change (o + c⁻¹ • w - x₀) 0 = _; rw [ht']; simp [basisVec]
          · change (o + c⁻¹ • w - x₀) 1 = _; rw [hgr']; simp [basisVec]
        · have hgr' : (o + c⁻¹ • w - x₀) 0 = g t := hgr_eq
          have ht' : (o + c⁻¹ • w - x₀) 1 = t := rfl
          ext i; fin_cases i
          · change (o + c⁻¹ • w - x₀) 0 = _; rw [hgr']; simp [basisVec]
          · change (o + c⁻¹ • w - x₀) 1 = _; rw [ht']; simp [basisVec]
      dsimp only [γ_an, arc]
      calc c⁻¹ • w = (x₀ + (o + c⁻¹ • w - x₀)) - o := by abel
        _ = (x₀ + (t • basisVec b₀ + g t • basisVec (!b₀))) - o := by rw [hdecomp]
    have hq_scale : q w = c * q (c⁻¹ • w) := by
      have h1 := hw_hom ‖w‖ (norm_pos_iff.mpr hw_ne)
      have h2 := hw_hom (c⁻¹ * ‖w‖) (mul_pos (inv_pos.mpr hw_pos) (norm_pos_iff.mpr hw_ne))
      rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hw_ne), one_smul] at h1
      rw [smul_smul, mul_assoc, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hw_ne), mul_one] at h2
      calc q w = ‖w‖ * q (‖w‖⁻¹ • w) := h1
        _ = (c * c⁻¹) * (‖w‖ * q (‖w‖⁻¹ • w)) := by rw [mul_inv_cancel₀ hw_pos.ne', one_mul]
        _ = c * (c⁻¹ * ‖w‖ * q (‖w‖⁻¹ • w)) := by ring
        _ = c * q (c⁻¹ • w) := by rw [h2]
    change c = q w
    rw [hq_scale, hvec_eq, hw_q, mul_one]
  -- Real-analyticity of `μ'` at `x₀ - o`:
  have hsurj_γ' : LinearMap.ker (fderiv ℝ μ' (γ_an 0)).toLinearMap ≤
      LinearMap.range (fderiv ℝ γ_an 0).toLinearMap :=
    ker_le_range_of_curve_on_level hμ' (hγ_an_om.of_le (by simp)) hμ'_on hdγ_an0_ne
  obtain ⟨μ_an, _, _, hμ_an_om, _, hμ_an_hom, _, hμ_an_on⟩ :=
    extract_radial_gauge le_rfl hμ' hγ_an_om (hγ_an_om.of_le (by simp))
      hμ'_on.self_of_nhds hμ'_on (fun _ => rfl) hsurj_γ'
  have heq_an : μ' =ᶠ[𝓝 (x₀ - o)] μ_an :=
    heq_of_on_γ μ_an (hγ_an0 ▸ hμ_an_hom) hμ_an_on
  have hμ'_om : ContDiffAt ℝ ω μ' (x₀ - o) :=
    (contDiffAt_omega_of_hom_unit hx₀_ne (hγ_an0 ▸ hμ_an_om)
      (hγ_an0 ▸ hμ_an_hom)).congr_of_eventuallyEq heq_an
  -- Infinite-order jet match with `μ = dual (centered Ω o)`:
  have hγ_jet : ∀ k : ℕ, iteratedFDeriv ℝ k γ_an 0 = iteratedFDeriv ℝ k γ_orig 0 :=
    arc_sub_jet_eq hgraph.2.2.1.self_of_nhds hg_an hjet
  have hμ_on : ∀ᶠ t in 𝓝 (0 : ℝ), StrongGauge.dual (centered Ω o) (γ_orig t) = 1 := by
    have hcont : Tendsto (arc x₀ b₀ f) (𝓝 0) (𝓝 x₀) := by
      simpa [arc, hgraph.2.1] using (arc_smooth hgraph).continuousAt.tendsto
    filter_upwards [hcont.eventually hgraph.2.2.2] with t ht
    have hmem : arc x₀ b₀ f t ∈ frontier (StrongGauge.body (StrongGauge.dual (centered Ω o)) o) := by
      rw [hbody_eq, ht]; cases b₀ <;> simp [arc, along, basisVec]
    exact (frontier_body_iff hμ o _).mp hmem
  have hsurj_γ : LinearMap.ker (fderiv ℝ (StrongGauge.dual (centered Ω o)) (γ_an 0)).toLinearMap ≤
      LinearMap.range (fderiv ℝ γ_an 0).toLinearMap := by
    have hd_eq : deriv γ_an 0 = deriv γ_orig 0 := by
      rw [← iteratedDeriv_one, ← iteratedDeriv_one, iteratedDeriv_eq_iteratedFDeriv,
        iteratedDeriv_eq_iteratedFDeriv, hγ_jet 1]
    have hfd_eq : fderiv ℝ γ_an 0 = fderiv ℝ γ_orig 0 :=
      fderiv_eq_of_iteratedFDeriv_one (hγ_jet 1)
    rw [hγ_an0, ← hγ_orig0, hfd_eq]
    exact ker_le_range_of_curve_on_level hμ hγ_orig_sm hμ_on (hd_eq ▸ hdγ_an0_ne)
  obtain ⟨μ_an2, _, _, hμ_an2_om, _, hμ_an2_hom, hμ_an2_jet, hμ_an2_on⟩ :=
    extract_radial_gauge le_rfl hμ hγ_an_om hγ_orig_sm
      (by rw [hγ_an0, ← hγ_orig0]; exact hμ_on.self_of_nhds) hμ_on hγ_jet hsurj_γ
  have heq_an2 : μ' =ᶠ[𝓝 (x₀ - o)] μ_an2 :=
    heq_of_on_γ μ_an2 (hγ_an0 ▸ hμ_an2_hom) hμ_an2_on
  have hjet_dual : ∀ k : ℕ, iteratedFDeriv ℝ k μ' (x₀ - o) =
      iteratedFDeriv ℝ k (StrongGauge.dual (centered Ω o)) (x₀ - o) := by
    intro k
    have hu_ne : ‖x₀ - o‖⁻¹ • (x₀ - o) ≠ 0 :=
      smul_ne_zero (inv_ne_zero (norm_ne_zero_iff.mpr hx₀_ne)) hx₀_ne
    rw [(heq_an2.iteratedFDeriv ℝ k).eq_of_nhds]
    exact iteratedFDeriv_eq_of_hom_unit hx₀_ne (hμ.smooth _ hu_ne)
      (hγ_an0 ▸ hμ_an2_om.of_le (by simp : (∞ : ℕ∞ω) ≤ ω))
      (fun t ht x => hμ.hom t ht x)
      (hγ_an0 ▸ hμ_an2_hom)
      (hγ_an0 ▸ hμ_an2_jet) k
  exact ⟨hμ'_om, hjet_dual⟩

end SupportGerm

section AnalyticImplicit

/-- 1D-scalar real-analytic implicit function theorem with infinite-order jet uniqueness:
if `Φ (w, t)` is real-analytic at `(0, t₀)` with `Φ (0, t₀) = 0`, `∂Φ/∂t (0, t₀) ≠ 0`, and
matches smooth `Φ_a` to all orders at `(0, t₀)`, while smooth `t_a` satisfies `t_a 0 = t₀` and
`Φ_a (w, t_a w) = 0` near `0`, then there is a real-analytic `t_r` solving `Φ (w, t_r w) = 0`
near `0` with `t_r 0 = t₀` and `∀ k, iteratedFDeriv ℝ k t_r 0 = iteratedFDeriv ℝ k t_a 0`. -/
theorem analytic_implicit_scalar {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {Φ Φ_a : E × ℝ → ℝ} {t_a : E → ℝ} {t₀ : ℝ}
    (hΦ_om : ContDiffAt ℝ ω Φ (0, t₀))
    (hΦa_sm : ContDiffAt ℝ ∞ Φ_a (0, t₀))
    (hta_sm : ContDiffAt ℝ ∞ t_a 0)
    (hta0 : t_a 0 = t₀)
    (hΦ0 : Φ (0, t₀) = 0)
    (hdt : deriv (fun t : ℝ => Φ (0, t)) t₀ ≠ 0)
    (hΦ_jet : ∀ k : ℕ, iteratedFDeriv ℝ k Φ (0, t₀) = iteratedFDeriv ℝ k Φ_a (0, t₀))
    (hΦa_eq : ∀ᶠ w in 𝓝 (0 : E), Φ_a (w, t_a w) = 0) :
    ∃ t_r : E → ℝ, t_r 0 = t₀ ∧ ContDiffAt ℝ ω t_r 0 ∧
      (∀ᶠ w in 𝓝 (0 : E), Φ (w, t_r w) = 0) ∧
      ∀ k : ℕ, iteratedFDeriv ℝ k t_r 0 = iteratedFDeriv ℝ k t_a 0 := by
  let T : E × ℝ → E × ℝ := fun p => (p.1, Φ p)
  have hT_om : ContDiffAt ℝ ω T (0, t₀) := contDiffAt_fst.prodMk hΦ_om
  have hT_an : AnalyticAt ℝ T (0, t₀) := hT_om.analyticAt
  let D : E × ℝ →L[ℝ] E × ℝ := fderiv ℝ T (0, t₀)
  have hT_fd : HasFDerivAt T D (0, t₀) := (hT_om.differentiableAt (by simp)).hasFDerivAt
  have hD_inj : Injective D := by
    intro u₁ u₂ hu
    have hfst : u₁.1 = u₂.1 := by
      have h1 := congrArg Prod.fst hu
      have hfst_fd : HasFDerivAt (fun p : E × ℝ => (T p).1) (ContinuousLinearMap.fst ℝ E ℝ) (0, t₀) :=
        hasFDerivAt_fst
      have hcomp := (ContinuousLinearMap.fst ℝ E ℝ).hasFDerivAt.comp (0, t₀) hT_fd
      have heq := hcomp.unique hfst_fd
      have h1' : (ContinuousLinearMap.fst ℝ E ℝ).comp D u₁ = (ContinuousLinearMap.fst ℝ E ℝ).comp D u₂ :=
        h1
      rwa [heq] at h1'
    have hdiff_fst : (u₁ - u₂).1 = 0 := sub_eq_zero.mpr hfst
    have hΦ_fd : HasFDerivAt Φ ((ContinuousLinearMap.snd ℝ E ℝ).comp D) (0, t₀) :=
      (ContinuousLinearMap.snd ℝ E ℝ).hasFDerivAt.comp (0, t₀) hT_fd
    have hline : HasDerivAt (fun t : ℝ => Φ (0, t)) (((ContinuousLinearMap.snd ℝ E ℝ).comp D) (0, 1)) t₀ := by
      have h1 : HasDerivAt (fun t : ℝ => ((0 : E), t)) (0, (1 : ℝ)) t₀ :=
        (hasDerivAt_const t₀ (0 : E)).prodMk (hasDerivAt_id' t₀)
      exact hΦ_fd.comp_hasDerivAt t₀ h1
    have h0_snd : ((ContinuousLinearMap.snd ℝ E ℝ).comp D) (u₁ - u₂) = 0 := by
      simp [map_sub, hu]
    have hvec : u₁ - u₂ = (u₁.2 - u₂.2) • ((0 : E), (1 : ℝ)) := by
      ext <;> simp [hdiff_fst]
    rw [hvec, map_smul, smul_eq_mul, ← hline.deriv] at h0_snd
    have hsnd : u₁.2 = u₂.2 := sub_eq_zero.mp ((mul_eq_zero.mp h0_snd).resolve_right hdt)
    exact Prod.ext hfst hsnd
  let e : (E × ℝ) ≃L[ℝ] (E × ℝ) :=
    (LinearEquiv.ofInjectiveEndo D.toLinearMap hD_inj).toContinuousLinearEquiv
  have hT_fd_e : HasFDerivAt T (e : E × ℝ →L[ℝ] E × ℝ) (0, t₀) := hT_fd
  have hT_st : HasStrictFDerivAt T (e : E × ℝ →L[ℝ] E × ℝ) (0, t₀) :=
    hT_fd_e.fderiv ▸ hT_an.hasStrictFDerivAt
  let R := hT_st.toOpenPartialHomeomorph T
  have h0_src : ((0 : E), t₀) ∈ R.source := hT_st.mem_toOpenPartialHomeomorph_source
  obtain ⟨p, hp⟩ := hT_an
  have hR0 : R (0, t₀) = (0, 0) := by change T (0, t₀) = (0, 0); simp [T, hΦ0]
  have hRinv_an : AnalyticAt ℝ R.symm (0, 0) := by
    rw [← hR0]
    apply (R.hasFPowerSeriesAt_symm h0_src hp (i := e) _).analyticAt
    exact (continuousMultilinearCurryFin1 ℝ (E × ℝ) (E × ℝ)).eq_symm_apply.mpr
      (hp.hasFDerivAt.unique hT_fd_e)
  let t_r : E → ℝ := fun w => (R.symm (w, 0)).2
  have htr_om : ContDiffAt ℝ ω t_r 0 :=
    (analyticAt_snd.comp (hRinv_an.comp (f := fun w : E => (w, (0 : ℝ)))
      (analyticAt_id.prod analyticAt_const))).contDiffAt
  have htr0 : t_r 0 = t₀ := by
    have hli : R.symm (0, 0) = (0, t₀) := by rw [← hR0]; exact R.left_inv h0_src
    exact congrArg Prod.snd hli
  have htr_eq : ∀ᶠ w in 𝓝 (0 : E), Φ (w, t_r w) = 0 := by
    have hcont : Tendsto (fun w : E => (w, (0 : ℝ))) (𝓝 0) (𝓝 (R (0, t₀))) := by
      rw [hR0]; exact tendsto_id.prodMk_nhds tendsto_const_nhds
    filter_upwards [hcont.eventually (R.open_target.mem_nhds (R.map_source h0_src))] with w hw
    have hri : T (R.symm (w, 0)) = (w, 0) := R.right_inv hw
    have hfst : (R.symm (w, 0)).1 = w := congrArg Prod.fst hri
    have hsnd : Φ (R.symm (w, 0)) = 0 := congrArg Prod.snd hri
    have hpair : R.symm (w, 0) = (w, t_r w) := Prod.ext hfst rfl
    rwa [hpair] at hsnd
  have hjet_tr : ∀ k : ℕ, iteratedFDeriv ℝ k t_r 0 = iteratedFDeriv ℝ k t_a 0 := by
    have hΦta_van : ∀ n, V3.VanishThrough (fun w => Φ (w, t_a w)) 0 n := by
      intro n
      have hpair_sm : ContDiffAt ℝ ∞ (fun w : E => (w, t_a w)) 0 := contDiffAt_id.prodMk hta_sm
      have hΦ_diff : V3.VanishThrough (fun p : E × ℝ => Φ p - Φ_a p) (0, t₀) n := by
        intro j _
        have hsub := iteratedFDeriv_sub_at j
          (hΦ_om.of_le (by simp : (j : ℕ∞ω) ≤ ω))
          (hΦa_sm.of_le (by simp : (j : ℕ∞ω) ≤ ∞))
        change iteratedFDeriv ℝ j (Φ - Φ_a) (0, t₀) = 0
        rw [hsub, hΦ_jet j, sub_self]
      have hcomp := (show V3.VanishThrough (fun p => Φ p - Φ_a p) ((0 : E), t_a 0) n by
        rw [hta0]; exact hΦ_diff).comp
        (by rw [hta0]; exact (hΦ_om.of_le (by simp)).sub hΦa_sm) hpair_sm
      exact hcomp.congr (hΦa_eq.mono fun w hw => by simp [hw])
    have hRinv_sm : ContDiffAt ℝ ∞ R.symm (0, 0) := hRinv_an.contDiffAt
    have hT0 : T (0, t_a 0) = (0, 0) := by simp [T, hta0, hΦ0]
    have hRinv_smT : ContDiffAt ℝ ∞ R.symm (T (0, t_a 0)) := hT0.symm ▸ hRinv_sm
    have hTta_eq : (fun w : E => (R.symm (T (w, t_a w))).2) =ᶠ[𝓝 0] t_a := by
      have hcont : Tendsto (fun w : E => (w, t_a w)) (𝓝 0) (𝓝 (0, t₀)) := by
        simpa [hta0] using (contDiffAt_id.prodMk hta_sm).continuousAt.tendsto
      filter_upwards [hcont.eventually (R.open_source.mem_nhds h0_src)] with w hw
      exact congrArg Prod.snd (R.left_inv hw)
    intro k
    have hdiff_T : V3.VanishThrough (fun w : E => (w, (0 : ℝ)) - T (w, t_a w)) 0 k := by
      intro j hj
      have hrew : (fun w : E => (w, (0 : ℝ)) - T (w, t_a w)) =
          (ContinuousLinearMap.inr ℝ E ℝ) ∘ (fun w => -Φ (w, t_a w)) := by
        funext w; ext <;> simp [T]
      rw [hrew]
      have hΦ_inf : ContDiffAt ℝ ∞ Φ (0, t_a 0) := by
        rw [hta0]; exact hΦ_om.of_le (by simp)
      have hΦ_pos_sm : ContDiffAt ℝ ∞ (fun w : E => Φ (w, t_a w)) 0 :=
        hΦ_inf.comp 0 (contDiffAt_id.prodMk hta_sm)
      have hΦ_comp_sm : ContDiffAt ℝ ∞ (fun w : E => -Φ (w, t_a w)) 0 := hΦ_pos_sm.neg
      rw [(ContinuousLinearMap.inr ℝ E ℝ).iteratedFDeriv_comp_left hΦ_comp_sm (by simp)]
      have hneg0 : iteratedFDeriv ℝ j (fun w => -Φ (w, t_a w)) 0 = 0 := by
        have h1 := (hΦta_van k).clm_comp (L := -ContinuousLinearMap.id ℝ ℝ) hΦ_pos_sm j hj
        simpa using h1
      rw [hneg0]; exact ContinuousMultilinearMap.ext fun v => by simp
    have hT_inf : ContDiffAt ℝ ∞ T (0, t_a 0) := by
      rw [hta0]; exact hT_om.of_le (by simp)
    have hTta_sm : ContDiffAt ℝ ∞ (fun w : E => T (w, t_a w)) 0 :=
      hT_inf.comp 0 (contDiffAt_id.prodMk hta_sm)
    have hpost := hdiff_T.postcomp (contDiffAt_id.prodMk contDiffAt_const) hTta_sm hRinv_smT
    have hRinv_w : ContDiffAt ℝ ∞ (fun w : E => R.symm (w, (0 : ℝ))) 0 :=
      hRinv_sm.comp (f := fun w : E => (w, (0 : ℝ))) (g := R.symm) 0 (contDiffAt_id.prodMk contDiffAt_const)
    have hRinv_T : ContDiffAt ℝ ∞ (fun w : E => R.symm (T (w, t_a w))) 0 :=
      hRinv_smT.comp (g := R.symm) 0 hTta_sm
    have hsnd := hpost.clm_comp (L := ContinuousLinearMap.snd ℝ E ℝ) (hRinv_w.sub hRinv_T)
    have h0f : iteratedFDeriv ℝ k (t_r - t_a) 0 = 0 := by
      have hev : ((ContinuousLinearMap.snd ℝ E ℝ) ∘
          (fun w => R.symm (w, 0) - R.symm (T (w, t_a w)))) =ᶠ[𝓝 0] (t_r - t_a) :=
        hTta_eq.mono fun w hw => by
          dsimp only at hw
          change (R.symm (w, 0)).2 - (R.symm (T (w, t_a w))).2 = t_r w - t_a w
          rw [hw]
      rw [← iteratedFDeriv_eq_of_eventuallyEq hev]
      exact hsnd k le_rfl
    have hsub := iteratedFDeriv_sub_at k
      (htr_om.of_le (by simp : (k : ℕ∞ω) ≤ ω))
      (hta_sm.of_le (by simp : (k : ℕ∞ω) ≤ ∞))
    exact sub_eq_zero.mp (hsub.symm.trans h0f)
  exact ⟨t_r, htr0, htr_om, htr_eq, hjet_tr⟩

end AnalyticImplicit

end MinkowskiBilliard.V4
