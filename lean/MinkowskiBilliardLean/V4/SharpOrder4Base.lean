module

public import MinkowskiBilliardLean.V4.PlanarRealize
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Topology.MetricSpace.Contracting
public import Mathlib.LinearAlgebra.Matrix.Block

@[expose] public section

namespace MinkowskiBilliard.V4

open scoped Topology NNReal ContDiff
noncomputable section
open Real Set Filter V3 V3.Planar

/-! ## Core infrastructure for `SharpOrder4` (both `SharpGenericNorms` and `SharpGenericTables`) -/

/-- Build a `SmoothNorm` (`Gauge 2`) directly from an even `StrongGauge`. -/
theorem smoothNorm_of_even_strongGauge {h : P → ℝ} (hh : StrongGauge h) (heven : Homogeneous h) :
    ∃ F : Gauge 2, SmoothNorm F ∧ (F : P → ℝ) = h := by
  have hsubadd (x y : P) : h (x + y) ≤ h x + h y := by
    have hcv := hh.convex.2 (mem_univ x) (mem_univ y) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    have hhalf : x + y = (2 : ℝ) • ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y) := by
      rw [smul_add, smul_smul, smul_smul]; norm_num
    rw [hhalf, hh.hom 2 (by norm_num)]
    simp only [smul_eq_mul] at hcv
    linarith
  let F : Gauge 2 :=
    { toFun := h
      map_zero' := hh.zero
      add_le' := hsubadd
      neg' := fun x => by simpa [neg_one_smul] using heven (-1) x
      smul' := fun c x => heven c x }
  refine ⟨F, ⟨fun x => ⟨fun h0 => by
    by_contra hx; exact (hh.pos x hx).ne' h0, fun h0 => h0 ▸ hh.zero⟩,
    fun x => by simp [F],
    fun x hx => ⟨hh.smooth x hx, fun v hv => hh.curved x hx v hv⟩⟩, rfl⟩

/-- If `Ω` is a bounded convex open set (`Domain Ω`) with strictly positive support function in
every unit direction, then `0 ∈ Ω`. -/
theorem zero_mem_of_support_pos {Ω : Set P} (hΩ : Domain Ω)
    (hpos : ∀ t : ℝ, 0 < support Ω (direction t)) : (0 : P) ∈ Ω := by
  by_contra h0
  obtain ⟨L, hL⟩ := geometric_hahn_banach_open_point hΩ.2 hΩ.1.2.2.1 h0
  let v : P := (InnerProductSpace.toDual ℝ P).symm L
  have hv_apply (y : P) : inner ℝ v y = L y := by
    simp [v, InnerProductSpace.toDual_symm_apply]
  have hv_ne : v ≠ 0 := by
    intro hv0
    obtain ⟨y, hy⟩ := hΩ.1.2.1.nonempty
    have h1 := hL y hy
    rw [← hv_apply, ← hv_apply, hv0, inner_zero_left, inner_zero_left] at h1
    exact lt_irrefl 0 h1
  let u : P := ‖v‖⁻¹ • v
  have hu_norm : ‖u‖ = 1 := by
    simp [u, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv_ne)]
  obtain ⟨t, ht⟩ := exists_direction_of_norm_one hu_norm
  have hle : ∀ y ∈ closure Ω, inner ℝ (direction t) y ≤ 0 := by
    intro y hy
    have hcl : ∀ z ∈ Ω, inner ℝ (direction t) z ≤ 0 := by
      intro z hz
      rw [ht]; dsimp only [u]; rw [real_inner_smul_left, hv_apply]
      have h1 : L z < L 0 := hL z hz
      rw [map_zero] at h1
      exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (norm_nonneg v)) h1.le
    have hclosed : IsClosed {z : P | inner ℝ (direction t) z ≤ 0} :=
      isClosed_le (continuous_const.inner continuous_id) continuous_const
    exact hclosed.closure_subset_iff.mpr hcl hy
  have hsup_le : support Ω (direction t) ≤ 0 := by
    obtain ⟨p, hp, hmax⟩ := Polar.max_exists hΩ (Polar.pull (ContinuousLinearEquiv.refl ℝ P) (direction t))
    have heq : support Ω (direction t) = inner ℝ (direction t) p := by
      have h1 := Polar.support_translate hΩ 0 (direction t)
      rw [inner_zero_right, add_zero] at h1
      rw [h1, centered, Polar.height_eq (A := ContinuousLinearEquiv.refl ℝ P) hΩ hp hmax]
      simp [Polar.pull_apply]
    rw [heq]; exact hle p hp
  linarith [hpos t]

private theorem bumpEven_rot (a : ℝ) (m : ℕ) (δ u : ℝ) :
    bumpEven a m δ (direction u) = bumpEven 0 m δ (direction (u - a)) := by
  have hrad (x : ℝ) : radial (direction x) = direction x := by
    simp [radial, direction_norm]
  have hrot_half (b x : ℝ) : bumpHalf b m δ (direction x) = bumpHalf 0 m δ (direction (x - b)) := by
    simp only [bumpHalf, hrad]
    have hinner1 : inner ℝ (direction b) (direction x) = inner ℝ (direction 0) (direction (x - b)) := by
      simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two,
        Pi.star_apply, star_trivial, direction, Matrix.cons_val_zero, Matrix.cons_val_one,
        Real.cos_zero, Real.sin_zero, Real.cos_sub]
      ring
    have hinner2 : sine b (direction x) = sine 0 (direction (x - b)) := by
      simp only [sine, direction, Matrix.cons_val_zero, Matrix.cons_val_one,
        Real.cos_zero, Real.sin_zero, Real.sin_sub]
      ring
    rw [hinner1, hinner2]
  have hneg (x : ℝ) : -direction x = direction (x + π) := by
    ext i; fin_cases i <;> simp [direction, Real.cos_add_pi, Real.sin_add_pi]
  rw [bumpEven, bumpEven, direction_norm, direction_norm, one_mul, one_mul,
    hneg u, hneg (u - a), hrot_half a u, hrot_half a (u + π), hrot_half 0 (u - a), hrot_half 0 (u - a + π)]
  rw [sub_zero, sub_zero, show u + π - a = u - a + π by ring]

/-- Uniform version of `realize_even_jets`: for a fixed even `StrongGauge h₀`, there is ONE
threshold `η > 0` working simultaneously for ALL angle triples `θ : Fin 3 → ℝ` whose pairwise
mod-`π` chord separation is at least `1/2`! -/
theorem realize_even_jets_uniform {h₀ : P → ℝ} (hh₀ : StrongGauge h₀) (heven : Homogeneous h₀) :
    ∃ η : ℝ, 0 < η ∧ ∀ θ : Fin 3 → ℝ,
      (∀ i j : Fin 3, i ≠ j →
        1 / 2 ≤ ‖direction (θ i) - direction (θ j)‖ ∧
        1 / 2 ≤ ‖direction (θ i) + direction (θ j)‖) →
      ∀ Δ : Fin 3 → Fin 6 → ℝ,
        (∀ i : Fin 3, ∀ k : Fin 6, k.val ≤ 2 → |Δ i k| < η) →
        ∃ h : P → ℝ, StrongGauge h ∧ Homogeneous h ∧
          ∀ i : Fin 3, ∀ k : Fin 6,
            iteratedDeriv k.val (h ∘ direction) (θ i) =
              iteratedDeriv k.val (h₀ ∘ direction) (θ i) + Δ i k := by
  have hcont0 : Continuous (h₀ ∘ direction) := hh₀.continuous.comp direction_smooth.continuous
  have hsm0 : ContDiff ℝ ∞ (h₀ ∘ direction) :=
    contDiff_iff_contDiffAt.mpr fun t => (hh₀.smooth _ (direction_ne t)).comp t direction_smooth.contDiffAt
  have hsm_d (m : ℕ) : ContDiff ℝ ∞ (iteratedDeriv m (h₀ ∘ direction)) := by
    induction m with
    | zero => simpa [iteratedDeriv_zero] using hsm0
    | succ k ih =>
      rw [iteratedDeriv_succ]
      exact contDiff_iff_contDiffAt.mpr fun x => contDiffAt_deriv ih.contDiffAt
  have hcontc : Continuous (fun t => (h₀ ∘ direction) t + iteratedDeriv 2 (h₀ ∘ direction) t) :=
    hcont0.add (hsm_d 2).continuous
  obtain ⟨t₀, _, hm₀⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 2 * π)).exists_isMinOn
    (nonempty_Icc.mpr (by linarith [Real.pi_pos])) hcont0.continuousOn
  obtain ⟨t₁, _, hm₁⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 2 * π)).exists_isMinOn
    (nonempty_Icc.mpr (by linarith [Real.pi_pos])) hcontc.continuousOn
  have hper_shift (g : ℝ → ℝ) (hper : ∀ t, g (t + 2 * π) = g t) (t : ℝ) :
      ∃ u ∈ Icc (0 : ℝ) (2 * π), g t = g u := by
    have h2pi : (0 : ℝ) < 2 * π := by linarith [Real.pi_pos]
    let n : ℤ := ⌊t / (2 * π)⌋
    let u : ℝ := t - n * (2 * π)
    have hu0 : 0 ≤ u := by
      dsimp only [u, n]
      have h1 := Int.floor_le (t / (2 * π))
      have h2 := mul_le_mul_of_nonneg_right h1 h2pi.le
      rwa [div_mul_cancel₀ _ h2pi.ne', ← sub_nonneg] at h2
    have hu1 : u ≤ 2 * π := by
      dsimp only [u, n]
      have h1 := (Int.lt_floor_add_one (t / (2 * π))).le
      have h2 := mul_le_mul_of_nonneg_right h1 h2pi.le
      rw [div_mul_cancel₀ _ h2pi.ne'] at h2; linarith
    have hper_z (k : ℤ) (x : ℝ) : g (x + k * (2 * π)) = g x := by
      induction k using Int.induction_on with
      | zero => simp
      | succ m ih =>
        push_cast at ih ⊢
        rw [show x + ((m : ℝ) + 1) * (2 * π) = (x + (m : ℝ) * (2 * π)) + 2 * π by ring, hper, ih]
      | pred m ih =>
        push_cast at ih ⊢
        have h1 := hper (x - ((m : ℝ) + 1) * (2 * π))
        rw [show x - ((m : ℝ) + 1) * (2 * π) + 2 * π = x + (-(m : ℝ)) * (2 * π) by ring] at h1
        rw [show x + (-(m : ℝ) - 1) * (2 * π) = x - ((m : ℝ) + 1) * (2 * π) by ring, ← h1]; exact ih
    refine ⟨u, ⟨hu0, hu1⟩, ?_⟩
    have htu : t = u + n * (2 * π) := by dsimp only [u]; ring
    rw [htu, hper_z]
  have hper0 (t : ℝ) : (h₀ ∘ direction) (t + 2 * π) = (h₀ ∘ direction) t := by
    simp [direction, Real.cos_add_two_pi, Real.sin_add_two_pi]
  have hmin0 : ∃ m₀ > 0, ∀ t : ℝ, m₀ ≤ h₀ (direction t) := by
    refine ⟨h₀ (direction t₀), hh₀.pos _ (direction_ne t₀), fun t => ?_⟩
    obtain ⟨u, hu, heq⟩ := hper_shift (h₀ ∘ direction) hper0 t
    rw [show h₀ (direction t) = (h₀ ∘ direction) t from rfl, heq]; exact hm₀ hu
  have hminc : ∃ mc > 0, ∀ t : ℝ, mc ≤ h₀ (direction t) + iteratedDeriv 2 (h₀ ∘ direction) t := by
    let g_c : ℝ → ℝ := fun t => (h₀ ∘ direction) t + iteratedDeriv 2 (h₀ ∘ direction) t
    have hperc (t : ℝ) : g_c (t + 2 * π) = g_c t := by
      have hsh : (fun u => (h₀ ∘ direction) (u + 2 * π)) = h₀ ∘ direction := funext hper0
      have hd2 := congrFun (iteratedDeriv_comp_add_const 2 (h₀ ∘ direction) (2 * π)) t
      rw [hsh] at hd2; dsimp only [g_c]; rw [hper0, ← hd2]
    refine ⟨g_c t₁, angular_curv_pos hh₀ t₁, fun t => ?_⟩
    obtain ⟨u, hu, heq⟩ := hper_shift g_c hperc t
    change g_c t₁ ≤ g_c t; rw [heq]; exact hm₁ hu
  obtain ⟨m₀, hm₀_pos, hlb0⟩ := hmin0
  obtain ⟨mc, hmc_pos, hlbc⟩ := hminc
  let margin : ℝ := min m₀ mc
  have hmargin : 0 < margin := lt_min hm₀_pos hmc_pos
  -- Uniform bound on `bumpEven a m (1/8)` and its 2nd angular derivative, independent of `a`!
  let δ_lo : ℝ := 1 / 8
  have hδ_lo_pos : 0 < δ_lo := by norm_num [δ_lo]
  have hδ_lo_lt : δ_lo < 1 / 4 := by norm_num [δ_lo]
  have hlo_unif (m : Fin 3) :
      ∃ M > 0, ∀ (a t : ℝ), |bumpEven a m.val δ_lo (direction t)| +
        |iteratedDeriv 2 (bumpEven a m.val δ_lo ∘ direction) t| ≤ M := by
    let g0 : ℝ → ℝ := fun u => |bumpEven 0 m.val δ_lo (direction u)| +
      |iteratedDeriv 2 (bumpEven 0 m.val δ_lo ∘ direction) u|
    have hsm0_b : ContDiff ℝ ∞ (bumpEven 0 m.val δ_lo ∘ direction) :=
      contDiff_iff_contDiffAt.mpr fun t => (bumpEven_smooth hδ_lo_pos hδ_lo_lt (direction_ne t)).comp t direction_smooth.contDiffAt
    have hsm2_b : ContDiff ℝ ∞ (iteratedDeriv 2 (bumpEven 0 m.val δ_lo ∘ direction)) := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
      exact contDiff_iff_contDiffAt.mpr fun x =>
        contDiffAt_deriv (contDiffAt_deriv hsm0_b.contDiffAt)
    have hcont_g0 : Continuous g0 := hsm0_b.continuous.abs.add hsm2_b.continuous.abs
    obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 2 * π)).exists_bound_of_continuousOn hcont_g0.continuousOn
    refine ⟨max C 0 + 1, by positivity, fun a t => ?_⟩
    have hrot (u : ℝ) : bumpEven a m.val δ_lo (direction u) = bumpEven 0 m.val δ_lo (direction (u - a)) :=
      bumpEven_rot a m.val δ_lo u
    have hfun_rot : (bumpEven a m.val δ_lo ∘ direction) = fun u => (bumpEven 0 m.val δ_lo ∘ direction) (u + (-a)) := by
      funext u; simpa [sub_eq_add_neg] using hrot u
    have hd2_rot : iteratedDeriv 2 (bumpEven a m.val δ_lo ∘ direction) t =
        iteratedDeriv 2 (bumpEven 0 m.val δ_lo ∘ direction) (t - a) := by
      rw [hfun_rot, congrFun (iteratedDeriv_comp_add_const 2 (bumpEven 0 m.val δ_lo ∘ direction) (-a)) t, ← sub_eq_add_neg]
    rw [hrot t, hd2_rot]
    have hper_b (u : ℝ) : (bumpEven 0 m.val δ_lo ∘ direction) (u + 2 * π) = (bumpEven 0 m.val δ_lo ∘ direction) u := by
      simp [direction, Real.cos_add_two_pi, Real.sin_add_two_pi]
    have hper_g0 (u : ℝ) : g0 (u + 2 * π) = g0 u := by
      have hsh : (fun x => (bumpEven 0 m.val δ_lo ∘ direction) (x + 2 * π)) = bumpEven 0 m.val δ_lo ∘ direction :=
        funext hper_b
      have hd2 := congrFun (iteratedDeriv_comp_add_const 2 (bumpEven 0 m.val δ_lo ∘ direction) (2 * π)) u
      rw [hsh] at hd2; dsimp only [g0]
      rw [show bumpEven 0 m.val δ_lo (direction (u + 2 * π)) = bumpEven 0 m.val δ_lo (direction u) from hper_b u, ← hd2]
    obtain ⟨u, hu, heq⟩ := hper_shift g0 hper_g0 (t - a)
    change g0 (t - a) ≤ max C 0 + 1; rw [heq]
    have h1 := hC u hu; rw [Real.norm_eq_abs, abs_of_nonneg (by dsimp only [g0]; positivity)] at h1
    linarith [le_max_left C 0]
  choose Mlo hMlo_pos hMlo using hlo_unif
  let S_lo : ℝ := 3 * ∑ m : Fin 3, Mlo m
  have hS_lo_pos : 0 < S_lo := by
    have : 0 < ∑ m : Fin 3, Mlo m := Finset.sum_pos (fun m _ => hMlo_pos m) Finset.univ_nonempty
    positivity
  obtain ⟨C30, hC30, hB30⟩ := bumpEven_iteratedDeriv_bound 3 0 (by omega)
  obtain ⟨C32, hC32, hB32⟩ := bumpEven_iteratedDeriv_bound 3 2 (by omega)
  obtain ⟨C40, hC40, hB40⟩ := bumpEven_iteratedDeriv_bound 4 0 (by omega)
  obtain ⟨C42, hC42, hB42⟩ := bumpEven_iteratedDeriv_bound 4 2 (by omega)
  obtain ⟨C50, hC50, hB50⟩ := bumpEven_iteratedDeriv_bound 5 0 (by omega)
  obtain ⟨C52, hC52, hB52⟩ := bumpEven_iteratedDeriv_bound 5 2 (by omega)
  let C_hi : ℝ := max (C30 + C32) (max (C40 + C42) (C50 + C52))
  have hC_hi_pos : 0 < C_hi := by positivity
  refine ⟨margin / (4 * S_lo), by positivity, fun θ hsep Δ hΔ => ?_⟩
  let A_hi : ℝ := ∑ i : Fin 3, (|Δ i 3| + |Δ i 4| + |Δ i 5|)
  have hA_hi_nn : 0 ≤ A_hi := Finset.sum_nonneg fun _ _ => by positivity
  let δ_hi : ℝ := min δ_lo (margin / (4 * C_hi * (A_hi + 1)))
  have hδ_hi_pos : 0 < δ_hi := lt_min hδ_lo_pos (by positivity)
  have hδ_hi_le : δ_hi ≤ δ_lo := min_le_left _ _
  have hδ_hi_lt : δ_hi < 1 / 4 := lt_of_le_of_lt hδ_hi_le hδ_lo_lt
  have hsep_δ (δ : ℝ) (hδ : δ ≤ δ_lo) (i j : Fin 3) (hij : i ≠ j) :
      ‖direction (θ j) - direction (θ i)‖ > 2 * δ ∧ ‖direction (θ j) + direction (θ i)‖ > 2 * δ := by
    have h1 := hsep j i hij.symm
    have h2 : 2 * δ < 1 / 2 := by dsimp only [δ_lo] at hδ; linarith
    exact ⟨lt_of_lt_of_le h2 h1.1, lt_of_lt_of_le h2 h1.2⟩
  let term (i : Fin 3) (k : Fin 6) (x : P) : ℝ :=
    Δ i k * bumpEven (θ i) k.val (if k.val ≤ 2 then δ_lo else δ_hi) x
  let h : P → ℝ := fun x => h₀ x + ∑ i : Fin 3, ∑ k : Fin 6, term i k x
  have hterm_hom (i : Fin 3) (k : Fin 6) : Homogeneous (term i k) := by
    intro a x; dsimp only [term]; rw [bumpEven_hom]; ring
  have hterm_sm (i : Fin 3) (k : Fin 6) {x : P} (hx : x ≠ 0) : ContDiffAt ℝ ∞ (term i k) x := by
    have hδp : 0 < (if k.val ≤ 2 then δ_lo else δ_hi) := by split_ifs <;> assumption
    have hδl : (if k.val ≤ 2 then δ_lo else δ_hi) < 1 / 4 := by split_ifs <;> assumption
    exact contDiffAt_const.mul (bumpEven_smooth hδp hδl hx)
  have h_hom : Homogeneous h := by
    intro a x; simp only [h, heven a x, Finset.mul_sum, mul_add]; congr 1
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => hterm_hom i k a x
  have h_sm : ∀ x : P, x ≠ 0 → ContDiffAt ℝ ∞ h x := fun x hx =>
    (hh₀.smooth x hx).add (ContDiffAt.sum fun i _ => ContDiffAt.sum fun k _ => hterm_sm i k hx)
  have hterm_ang_sm (i : Fin 3) (k : Fin 6) : ContDiff ℝ ∞ (term i k ∘ direction) :=
    contDiff_iff_contDiffAt.mpr fun t => (hterm_sm i k (direction_ne t)).comp t direction_smooth.contDiffAt
  have hpert_bd (t : ℝ) :
      |∑ i : Fin 3, ∑ k : Fin 6, term i k (direction t)| +
      |iteratedDeriv 2 (fun u => ∑ i : Fin 3, ∑ k : Fin 6, term i k (direction u)) t| ≤ margin / 2 := by
    have hd2_sum : iteratedDeriv 2 (fun u => ∑ i : Fin 3, ∑ k : Fin 6, term i k (direction u)) t =
        ∑ i : Fin 3, ∑ k : Fin 6, Δ i k * iteratedDeriv 2 (bumpEven (θ i) k.val (if k.val ≤ 2 then δ_lo else δ_hi) ∘ direction) t := by
      have h1 : (fun u => ∑ i : Fin 3, ∑ k : Fin 6, term i k (direction u)) =
          ∑ i : Fin 3, fun u => ∑ k : Fin 6, (term i k ∘ direction) u := by
        funext u; simp [Finset.sum_apply]
      rw [h1, iteratedDeriv_sum (fun i _ => (ContDiff.sum fun k _ => hterm_ang_sm i k).contDiffAt.of_le (by simp))]
      refine Finset.sum_congr rfl fun i _ => ?_
      have h2 : (fun u => ∑ k : Fin 6, (term i k ∘ direction) u) = ∑ k : Fin 6, (term i k ∘ direction) := by
        funext u; simp [Finset.sum_apply]
      rw [h2, iteratedDeriv_sum (fun k _ => (hterm_ang_sm i k).contDiffAt.of_le (by simp))]
      refine Finset.sum_congr rfl fun k _ => ?_
      exact iteratedDeriv_const_mul_field (Δ i k) _
    have htri : |∑ i : Fin 3, ∑ k : Fin 6, term i k (direction t)| +
        |iteratedDeriv 2 (fun u => ∑ i : Fin 3, ∑ k : Fin 6, term i k (direction u)) t| ≤
        ∑ i : Fin 3, ∑ k : Fin 6, |Δ i k| *
          (|bumpEven (θ i) k.val (if k.val ≤ 2 then δ_lo else δ_hi) (direction t)| +
           |iteratedDeriv 2 (bumpEven (θ i) k.val (if k.val ≤ 2 then δ_lo else δ_hi) ∘ direction) t|) := by
      rw [hd2_sum]
      calc |∑ i : Fin 3, ∑ k : Fin 6, term i k (direction t)| +
            |∑ i : Fin 3, ∑ k : Fin 6, Δ i k * iteratedDeriv 2 (bumpEven (θ i) k.val (if k.val ≤ 2 then δ_lo else δ_hi) ∘ direction) t|
          ≤ (∑ i : Fin 3, ∑ k : Fin 6, |term i k (direction t)|) +
            (∑ i : Fin 3, ∑ k : Fin 6, |Δ i k * iteratedDeriv 2 (bumpEven (θ i) k.val (if k.val ≤ 2 then δ_lo else δ_hi) ∘ direction) t|) :=
            add_le_add
              ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _))
              ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _))
        _ = _ := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun k _ => ?_
            dsimp only [term]; rw [abs_mul, abs_mul, mul_add]
    have hhi_b (i : Fin 3) (k : Fin 6) (hk : ¬ k.val ≤ 2) :
        |bumpEven (θ i) k.val δ_hi (direction t)| +
        |iteratedDeriv 2 (bumpEven (θ i) k.val δ_hi ∘ direction) t| ≤ C_hi * δ_hi := by
      have hδ1 : δ_hi ≤ 1 := by linarith
      fin_cases k
      · exact absurd (by decide) hk
      · exact absurd (by decide) hk
      · exact absurd (by decide) hk
      · have b0 := hB30 (θ i) δ_hi hδ_hi_pos hδ_hi_lt t
        have b2 := hB32 (θ i) δ_hi hδ_hi_pos hδ_hi_lt t
        rw [iteratedDeriv_zero] at b0; simp only [Function.comp_apply] at b0; norm_num at b0 b2; dsimp only
        have hp3 : δ_hi ^ 3 ≤ δ_hi := by nlinarith [sq_nonneg δ_hi]
        have hC : C30 + C32 ≤ C_hi := le_max_left _ _
        nlinarith [hC30, hC32]
      · have b0 := hB40 (θ i) δ_hi hδ_hi_pos hδ_hi_lt t
        have b2 := hB42 (θ i) δ_hi hδ_hi_pos hδ_hi_lt t
        rw [iteratedDeriv_zero] at b0; simp only [Function.comp_apply] at b0; norm_num at b0 b2; dsimp only
        have hp4 : δ_hi ^ 4 ≤ δ_hi := by simpa using pow_le_pow_of_le_one hδ_hi_pos.le hδ1 (by omega : 1 ≤ 4)
        have hp2 : δ_hi ^ 2 ≤ δ_hi := by nlinarith
        have hC : C40 + C42 ≤ C_hi := (le_max_left _ _).trans (le_max_right _ _)
        nlinarith [hC40, hC42]
      · have b0 := hB50 (θ i) δ_hi hδ_hi_pos hδ_hi_lt t
        have b2 := hB52 (θ i) δ_hi hδ_hi_pos hδ_hi_lt t
        rw [iteratedDeriv_zero] at b0; simp only [Function.comp_apply] at b0; norm_num at b0 b2; dsimp only
        have hp5 : δ_hi ^ 5 ≤ δ_hi := by simpa using pow_le_pow_of_le_one hδ_hi_pos.le hδ1 (by omega : 1 ≤ 5)
        have hp3 : δ_hi ^ 3 ≤ δ_hi := by nlinarith [sq_nonneg δ_hi]
        have hC : C50 + C52 ≤ C_hi := (le_max_right _ _).trans (le_max_right _ _)
        nlinarith [hC50, hC52]
    have hsum_split : ∑ i : Fin 3, ∑ k : Fin 6, |Δ i k| *
        (|bumpEven (θ i) k.val (if k.val ≤ 2 then δ_lo else δ_hi) (direction t)| +
         |iteratedDeriv 2 (bumpEven (θ i) k.val (if k.val ≤ 2 then δ_lo else δ_hi) ∘ direction) t|) ≤
        margin / 4 + margin / 4 := by
      let Bval (i : Fin 3) (k : Fin 6) : ℝ :=
        |bumpEven (θ i) k.val (if k.val ≤ 2 then δ_lo else δ_hi) (direction t)| +
        |iteratedDeriv 2 (bumpEven (θ i) k.val (if k.val ≤ 2 then δ_lo else δ_hi) ∘ direction) t|
      have hinner (i : Fin 3) : ∑ k : Fin 6, |Δ i k| * Bval i k ≤
          (margin / (4 * S_lo)) * (∑ m : Fin 3, Mlo m) + (|Δ i 3| + |Δ i 4| + |Δ i 5|) * (C_hi * δ_hi) := by
        rw [Fin.sum_univ_six, Fin.sum_univ_three]
        have b0 : Bval i 0 ≤ Mlo 0 := hMlo 0 (θ i) t
        have b1 : Bval i 1 ≤ Mlo 1 := hMlo 1 (θ i) t
        have b2 : Bval i 2 ≤ Mlo 2 := hMlo 2 (θ i) t
        have b3 : Bval i 3 ≤ C_hi * δ_hi := by simpa [Bval] using hhi_b i 3 (by decide)
        have b4 : Bval i 4 ≤ C_hi * δ_hi := by simpa [Bval] using hhi_b i 4 (by decide)
        have b5 : Bval i 5 ≤ C_hi * δ_hi := by simpa [Bval] using hhi_b i 5 (by decide)
        have hnn (k : Fin 6) : 0 ≤ Bval i k := by dsimp only [Bval]; positivity
        have l0 := mul_le_mul (hΔ i 0 (by decide)).le b0 (hnn 0) (by positivity)
        have l1 := mul_le_mul (hΔ i 1 (by decide)).le b1 (hnn 1) (by positivity)
        have l2 := mul_le_mul (hΔ i 2 (by decide)).le b2 (hnn 2) (by positivity)
        have u3 := mul_le_mul_of_nonneg_left b3 (abs_nonneg (Δ i 3))
        have u4 := mul_le_mul_of_nonneg_left b4 (abs_nonneg (Δ i 4))
        have u5 := mul_le_mul_of_nonneg_left b5 (abs_nonneg (Δ i 5))
        linarith
      calc ∑ i : Fin 3, ∑ k : Fin 6, |Δ i k| *
            (|bumpEven (θ i) k.val (if k.val ≤ 2 then δ_lo else δ_hi) (direction t)| +
             |iteratedDeriv 2 (bumpEven (θ i) k.val (if k.val ≤ 2 then δ_lo else δ_hi) ∘ direction) t|)
          ≤ ∑ i : Fin 3, ((margin / (4 * S_lo)) * (∑ m : Fin 3, Mlo m) +
              (|Δ i 3| + |Δ i 4| + |Δ i 5|) * (C_hi * δ_hi)) :=
            Finset.sum_le_sum fun i _ => hinner i
        _ = (margin / (4 * S_lo)) * S_lo + A_hi * (C_hi * δ_hi) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
              ← Finset.sum_mul]; dsimp only [S_lo, A_hi]; push_cast; ring
        _ ≤ margin / 4 + margin / 4 := by
            have h1 : (margin / (4 * S_lo)) * S_lo = margin / 4 := by field_simp [hS_lo_pos.ne']
            have h2 : δ_hi ≤ margin / (4 * C_hi * (A_hi + 1)) := min_le_right _ _
            have h3 : A_hi * (C_hi * δ_hi) ≤ (A_hi + 1) * (C_hi * (margin / (4 * C_hi * (A_hi + 1)))) := by
              have ha1 : A_hi ≤ A_hi + 1 := by linarith
              have hch : 0 ≤ C_hi * δ_hi := by positivity
              calc A_hi * (C_hi * δ_hi) ≤ (A_hi + 1) * (C_hi * δ_hi) := mul_le_mul_of_nonneg_right ha1 hch
                _ ≤ (A_hi + 1) * (C_hi * (margin / (4 * C_hi * (A_hi + 1)))) :=
                  mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 hC_hi_pos.le) (by positivity)
            have h4 : (A_hi + 1) * (C_hi * (margin / (4 * C_hi * (A_hi + 1)))) = margin / 4 := by
              have hA1 : A_hi + 1 ≠ 0 := by linarith
              field_simp [hC_hi_pos.ne', hA1]
            linarith
    linarith [htri, hsum_split]
  have hh_sg : StrongGauge h := by
    apply strongGauge_of_angular_pos (fun a ha x => by simpa [Real.norm_of_nonneg ha] using h_hom a x) h_sm
    · intro t
      have h1 := hpert_bd t; have h2 := hlb0 t
      have h3 : margin ≤ m₀ := min_le_left _ _
      have h4 : -(margin / 2) ≤ ∑ i : Fin 3, ∑ k : Fin 6, term i k (direction t) :=
        neg_le_of_abs_le (by linarith [abs_nonneg (iteratedDeriv 2 (fun u => ∑ i : Fin 3, ∑ k : Fin 6, term i k (direction u)) t)])
      dsimp only [h]; linarith
    · intro t
      have h1 := hpert_bd t; have h2 := hlbc t
      have h3 : margin ≤ mc := min_le_right _ _
      have hd2_h : iteratedDeriv 2 (h ∘ direction) t =
          iteratedDeriv 2 (h₀ ∘ direction) t +
          iteratedDeriv 2 (fun u => ∑ i : Fin 3, ∑ k : Fin 6, term i k (direction u)) t := by
        have hsum_sm : ContDiff ℝ ∞ (fun u => ∑ i : Fin 3, ∑ k : Fin 6, term i k (direction u)) :=
          ContDiff.sum fun i _ => ContDiff.sum fun k _ => hterm_ang_sm i k
        exact iteratedDeriv_fun_add (hsm0.contDiffAt.of_le (by simp)) (hsum_sm.contDiffAt.of_le (by simp))
      rw [hd2_h]; dsimp only [h]
      linarith [neg_abs_le (∑ i : Fin 3, ∑ k : Fin 6, term i k (direction t)),
                neg_abs_le (iteratedDeriv 2 (fun u => ∑ i : Fin 3, ∑ k : Fin 6, term i k (direction u)) t)]
  refine ⟨h, hh_sg, h_hom, fun i₀ k₀ => ?_⟩
  have hsum_sm : ContDiff ℝ ∞ (fun u => ∑ i : Fin 3, ∑ k : Fin 6, term i k (direction u)) :=
    ContDiff.sum fun i _ => ContDiff.sum fun k _ => hterm_ang_sm i k
  have hadd : iteratedDeriv k₀.val (h ∘ direction) (θ i₀) =
      iteratedDeriv k₀.val (h₀ ∘ direction) (θ i₀) +
      iteratedDeriv k₀.val (fun u => ∑ i : Fin 3, ∑ k : Fin 6, term i k (direction u)) (θ i₀) :=
    iteratedDeriv_fun_add (hsm0.contDiffAt.of_le (by simp)) (hsum_sm.contDiffAt.of_le (by simp))
  rw [hadd]; congr 1
  have hsum_d : iteratedDeriv k₀.val (fun u => ∑ i : Fin 3, ∑ k : Fin 6, term i k (direction u)) (θ i₀) =
      ∑ i : Fin 3, ∑ k : Fin 6, Δ i k *
        iteratedDeriv k₀.val (bumpEven (θ i) k.val (if k.val ≤ 2 then δ_lo else δ_hi) ∘ direction) (θ i₀) := by
    have h1 : (fun u => ∑ i : Fin 3, ∑ k : Fin 6, term i k (direction u)) =
        ∑ i : Fin 3, fun u => ∑ k : Fin 6, (term i k ∘ direction) u := by
      funext u; simp [Finset.sum_apply]
    rw [h1, iteratedDeriv_sum (fun i _ => (ContDiff.sum fun k _ => hterm_ang_sm i k).contDiffAt.of_le (by simp))]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h2 : (fun u => ∑ k : Fin 6, (term i k ∘ direction) u) = ∑ k : Fin 6, (term i k ∘ direction) := by
      funext u; simp [Finset.sum_apply]
    rw [h2, iteratedDeriv_sum (fun k _ => (hterm_ang_sm i k).contDiffAt.of_le (by simp))]
    refine Finset.sum_congr rfl fun k _ => iteratedDeriv_const_mul_field (Δ i k) _
  rw [hsum_d]
  rw [Finset.sum_eq_single i₀]
  · rw [Finset.sum_eq_single k₀]
    · have hδp : 0 < (if k₀.val ≤ 2 then δ_lo else δ_hi) := by split_ifs <;> assumption
      have hδl : (if k₀.val ≤ 2 then δ_lo else δ_hi) < 1 / 4 := by split_ifs <;> assumption
      rw [bumpEven_iteratedDeriv_self hδp hδl]; simp
    · intro k _ hne
      have hδp : 0 < (if k.val ≤ 2 then δ_lo else δ_hi) := by split_ifs <;> assumption
      have hδl : (if k.val ≤ 2 then δ_lo else δ_hi) < 1 / 4 := by split_ifs <;> assumption
      rw [bumpEven_iteratedDeriv_self hδp hδl]; simp [show k₀.val ≠ k.val from fun heq => hne (Fin.ext heq.symm)]
    · intro h; exact absurd (Finset.mem_univ k₀) h
  · intro i _ hne
    refine Finset.sum_eq_zero fun k _ => ?_
    have hδp : 0 < (if k.val ≤ 2 then δ_lo else δ_hi) := by split_ifs <;> assumption
    have hδl : (if k.val ≤ 2 then δ_lo else δ_hi) < 1 / 4 := by split_ifs <;> assumption
    have hδle : (if k.val ≤ 2 then δ_lo else δ_hi) ≤ δ_lo := by split_ifs <;> [exact le_rfl; exact hδ_hi_le]
    have hfar := hsep_δ _ hδle i i₀ hne
    have hev := bumpEven_near_other (m := k.val) hδp ⟨hfar.1, hfar.2⟩
    have hzero : iteratedDeriv k₀.val (bumpEven (θ i) k.val (if k.val ≤ 2 then δ_lo else δ_hi) ∘ direction) (θ i₀) = 0 := by
      rw [hev.iteratedDeriv_eq k₀.val]; change iteratedDeriv k₀.val (0 : ℝ → ℝ) (θ i₀) = 0
      rw [iteratedDeriv_const_zero]
    rw [hzero, mul_zero]
  · intro h; exact absurd (Finset.mem_univ i₀) h

/-! ### Part 2: Homogeneous binary polynomials on `P` vanish iff they vanish on `rayVal` -/

/-- A function `Q : P → ℝ` is a homogeneous polynomial of degree `n` in `(v 0, v 1)`. -/
def IsHomogPoly (n : ℕ) (Q : P → ℝ) : Prop :=
  ∃ c : Fin (n + 1) → ℝ, ∀ v : P, Q v = ∑ k : Fin (n + 1), c k * v 0 ^ (n - k.val) * v 1 ^ k.val

theorem isHomogPoly_zero (n : ℕ) : IsHomogPoly n (fun _ => 0) :=
  ⟨fun _ => 0, fun _ => by simp⟩

theorem isHomogPoly_const (c : ℝ) : IsHomogPoly 0 (fun _ => c) :=
  ⟨fun _ => c, fun _ => by simp⟩

theorem isHomogPoly_linear (a b : ℝ) : IsHomogPoly 1 (fun v => a * v 0 + b * v 1) :=
  ⟨![a, b], fun v => by rw [Fin.sum_univ_two]; simp⟩

theorem IsHomogPoly.const_mul {n : ℕ} {Q : P → ℝ} (hQ : IsHomogPoly n Q) (a : ℝ) :
    IsHomogPoly n (fun v => a * Q v) := by
  obtain ⟨c, hc⟩ := hQ
  refine ⟨fun k => a * c k, fun v => ?_⟩
  dsimp only; rw [hc v, Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring

theorem IsHomogPoly.div_const {n : ℕ} {Q : P → ℝ} (hQ : IsHomogPoly n Q) (a : ℝ) :
    IsHomogPoly n (fun v => Q v / a) := by
  simpa [div_eq_mul_inv, mul_comm] using hQ.const_mul a⁻¹

theorem IsHomogPoly.neg {n : ℕ} {Q : P → ℝ} (hQ : IsHomogPoly n Q) :
    IsHomogPoly n (fun v => -Q v) := by
  simpa using hQ.const_mul (-1)

theorem IsHomogPoly.add {n : ℕ} {Q₁ Q₂ : P → ℝ} (h1 : IsHomogPoly n Q₁) (h2 : IsHomogPoly n Q₂) :
    IsHomogPoly n (fun v => Q₁ v + Q₂ v) := by
  obtain ⟨c1, hc1⟩ := h1; obtain ⟨c2, hc2⟩ := h2
  refine ⟨fun k => c1 k + c2 k, fun v => ?_⟩
  dsimp only; rw [hc1 v, hc2 v, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => by ring

theorem IsHomogPoly.sub {n : ℕ} {Q₁ Q₂ : P → ℝ} (h1 : IsHomogPoly n Q₁) (h2 : IsHomogPoly n Q₂) :
    IsHomogPoly n (fun v => Q₁ v - Q₂ v) := by
  simpa [sub_eq_add_neg] using h1.add h2.neg

theorem IsHomogPoly.sum {ι : Type*} {s : Finset ι} {n : ℕ} {f : ι → P → ℝ}
    (hf : ∀ i ∈ s, IsHomogPoly n (f i)) : IsHomogPoly n (fun v => ∑ i ∈ s, f i v) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isHomogPoly_zero n
  | insert a t ha ih =>
    have h1 := hf a (Finset.mem_insert_self a t)
    have h2 := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    simpa [Finset.sum_insert ha] using h1.add h2

theorem IsHomogPoly.mul {m n : ℕ} {Q₁ Q₂ : P → ℝ} (h1 : IsHomogPoly m Q₁) (h2 : IsHomogPoly n Q₂) :
    IsHomogPoly (m + n) (fun v => Q₁ v * Q₂ v) := by
  obtain ⟨c1, hc1⟩ := h1; obtain ⟨c2, hc2⟩ := h2
  let c : Fin (m + n + 1) → ℝ := fun r =>
    ∑ j : Fin (m + 1), ∑ k : Fin (n + 1), if j.val + k.val = r.val then c1 j * c2 k else 0
  refine ⟨c, fun v => ?_⟩
  dsimp only; rw [hc1 v, hc2 v, Finset.sum_mul]
  calc ∑ j : Fin (m + 1), (c1 j * v 0 ^ (m - j.val) * v 1 ^ j.val) *
        (∑ k : Fin (n + 1), c2 k * v 0 ^ (n - k.val) * v 1 ^ k.val)
      = ∑ j : Fin (m + 1), ∑ k : Fin (n + 1),
          (c1 j * c2 k) * v 0 ^ (m + n - (j.val + k.val)) * v 1 ^ (j.val + k.val) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => ?_
        have hpow0 : m - j.val + (n - k.val) = m + n - (j.val + k.val) := by omega
        rw [← hpow0, pow_add, pow_add]; ring
    _ = ∑ j : Fin (m + 1), ∑ k : Fin (n + 1), ∑ r : Fin (m + n + 1),
          (if j.val + k.val = r.val then c1 j * c2 k else 0) *
            v 0 ^ (m + n - r.val) * v 1 ^ r.val := by
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
        let r0 : Fin (m + n + 1) := ⟨j.val + k.val, by omega⟩
        rw [Finset.sum_eq_single r0]
        · simp [r0]
        · intro r _ hr
          have hne : j.val + k.val ≠ r.val := fun heq => hr (Fin.ext heq.symm)
          simp [hne]
        · intro h; exact absurd (Finset.mem_univ r0) h
    _ = ∑ r : Fin (m + n + 1), c r * v 0 ^ (m + n - r.val) * v 1 ^ r.val := by
        simp only [c, Finset.sum_mul]
        rw [Finset.sum_comm]; conv_lhs => arg 2; ext j; rw [Finset.sum_comm]
        rw [Finset.sum_comm]; conv_lhs => arg 2; ext y; rw [Finset.sum_comm]

theorem IsHomogPoly.pow {n : ℕ} {Q : P → ℝ} (hQ : IsHomogPoly n Q) :
    ∀ k : ℕ, IsHomogPoly (k * n) (fun v => Q v ^ k)
  | 0 => by simpa using isHomogPoly_const 1
  | k + 1 => by
    have ih := hQ.pow k
    have hmul := ih.mul hQ
    have hdeg : k * n + n = (k + 1) * n := by ring
    rw [hdeg] at hmul
    simpa [pow_succ] using hmul

theorem IsHomogPoly.eq_zero_of_rayVal {n : ℕ} {Q : P → ℝ} (hQ : IsHomogPoly n Q)
    (h0 : ∀ m : Fin (n + 1), Q (rayVal m.val) = 0) : ∀ v : P, Q v = 0 := by
  obtain ⟨c, hc⟩ := hQ
  let p : Polynomial ℝ := ∑ k : Fin (n + 1), Polynomial.C (c k) * Polynomial.X ^ k.val
  have hdeg : p.natDegree ≤ n := by
    refine (Polynomial.natDegree_sum_le _ _).trans ?_
    rw [Finset.fold_max_le]; refine ⟨Nat.zero_le n, fun k _ => ?_⟩
    exact (Polynomial.natDegree_C_mul_X_pow_le (c k) k.val).trans (by omega)
  let roots : Finset ℝ := Finset.univ.image (fun m : Fin (n + 1) => (m.val : ℝ))
  have hcard : roots.card = n + 1 := by
    rw [Finset.card_image_of_injective _ (fun a b h => Fin.ext (Nat.cast_injective h)),
      Finset.card_univ, Fintype.card_fin]
  have hp_zero : p = 0 := by
    by_contra hne
    have hsub : roots ⊆ p.roots.toFinset := by
      intro x hx
      obtain ⟨m, _, rfl⟩ := Finset.mem_image.mp hx
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hne, Polynomial.IsRoot]
      have hev : p.eval (m.val : ℝ) = Q (rayVal m.val) := by
        rw [hc (rayVal m.val), Polynomial.eval_finsetSum]
        refine Finset.sum_congr rfl fun k _ => ?_
        simp [rayVal, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
      rw [hev]; exact h0 m
    have hle1 : n + 1 ≤ p.roots.toFinset.card := hcard ▸ Finset.card_le_card hsub
    have hle2 : p.roots.toFinset.card ≤ p.roots.card := Multiset.toFinset_card_le _
    have hle3 : p.roots.card ≤ p.natDegree := Polynomial.card_roots' p
    omega
  intro v
  rw [hc v]
  refine Finset.sum_eq_zero fun k _ => ?_
  have hck : c k = 0 := by
    have h1 : p.coeff k.val = 0 := by rw [hp_zero, Polynomial.coeff_zero]
    rw [Polynomial.finsetSum_coeff] at h1
    rw [Finset.sum_eq_single k] at h1
    · simpa [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow] using h1
    · intro j _ hj
      simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, show k.val ≠ j.val from fun h => hj (Fin.ext h.symm)]
    · intro h; exact absurd (Finset.mem_univ k) h
  rw [hck, zero_mul, zero_mul]

/-- `R3(X, b, d, linFormVec dv ev v)` is homogeneous degree 3 in `v`; vanishing at `rayVal 0..3`
implies vanishing for ALL `v : P`. -/
theorem R3_eq_zero_of_rayVal (X : Idx → P) (b : Axis) (d : Jet5) :
    let dv := dDiag X b d
    let ev := eEdge b d
    (∀ m : Fin 4, R3 X b d (linFormVec dv ev (rayVal m.val)) = 0) →
    ∀ v : P, R3 X b d (linFormVec dv ev v) = 0 := by
  intro dv ev hgrid
  have hx1 (i : Idx) : IsHomogPoly 1 (fun v => linFormVec dv ev v i) :=
    isHomogPoly_linear (linForm dv ev i).1 (linForm dv ev i).2
  have h1 : IsHomogPoly 3 (fun v => ∑ i : Idx, normalCoeff X b i * d i 2 * linFormVec dv ev v i ^ 3) :=
    IsHomogPoly.sum fun i _ => by simpa [mul_assoc] using ((hx1 i).pow 3).const_mul (normalCoeff X b i * d i 2)
  have h2 : IsHomogPoly 3 (fun v => 3 * ∑ i : Idx, sign i * (d i 1 * linFormVec dv ev v i ^ 2) *
      inner ℝ (basisVec (!(b i))) (γ1 b d (linFormVec dv ev v) (forward i) - γ1 b d (linFormVec dv ev v) (back i))) := by
    refine (IsHomogPoly.sum fun i _ => ?_).const_mul 3
    have hγ1 (k : Idx) : IsHomogPoly 1 (fun v => inner ℝ (basisVec (!(b i))) (γ1 b d (linFormVec dv ev v) k)) := by
      have : (fun v => inner ℝ (basisVec (!(b i))) (γ1 b d (linFormVec dv ev v) k)) =
          fun v => inner ℝ (basisVec (!(b i))) (Tvec b d k) * linFormVec dv ev v k := by
        funext v; simp [γ1, inner_smul_right, mul_comm]
      rw [this]; exact (hx1 k).const_mul _
    have hdiff : IsHomogPoly 1 (fun v => inner ℝ (basisVec (!(b i)))
        (γ1 b d (linFormVec dv ev v) (forward i) - γ1 b d (linFormVec dv ev v) (back i))) := by
      simpa [inner_sub_right] using (hγ1 (forward i)).sub (hγ1 (back i))
    have hsq : IsHomogPoly 2 (fun v => (sign i * d i 1) * linFormVec dv ev v i ^ 2) :=
      ((hx1 i).pow 2).const_mul _
    simpa [mul_assoc] using hsq.mul hdiff
  have hR3 : IsHomogPoly 3 (fun v => R3 X b d (linFormVec dv ev v)) := by
    simpa [R3] using h1.add h2
  exact hR3.eq_zero_of_rayVal hgrid

/-- `R4(X, b, d, x1(v), x2(v))` is homogeneous degree 4 in `v`; vanishing at `rayVal 0..4`
implies vanishing for ALL `v : P`. -/
theorem R4_eq_zero_of_rayVal (X : Idx → P) (b : Axis) (d : Jet5) :
    let dv := dDiag X b d
    let ev := eEdge b d
    (∀ m : Fin 5,
      let x1 := linFormVec dv ev (rayVal m.val)
      let x2 := solveBlock4 dv ev (-rhs2 X b d x1)
      R4 X b d x1 x2 = 0) →
    ∀ v : P,
      let x1 := linFormVec dv ev v
      let x2 := solveBlock4 dv ev (-rhs2 X b d x1)
      R4 X b d x1 x2 = 0 := by
  intro dv ev hgrid
  let X1 : P → Six := fun v => linFormVec dv ev v
  let X2 : P → Six := fun v => solveBlock4 dv ev (-rhs2 X b d (X1 v))
  have hx1 (i : Idx) : IsHomogPoly 1 (fun v => X1 v i) :=
    isHomogPoly_linear (linForm dv ev i).1 (linForm dv ev i).2
  have hrhs2 (i : Idx) : IsHomogPoly 2 (fun v => rhs2 X b d (X1 v) i) := by
    dsimp only [rhs2]
    have h1 : IsHomogPoly 2 (fun v => normalCoeff X b i * d i 2 * X1 v i ^ 2) :=
      ((hx1 i).pow 2).const_mul _
    have hγ1 (k : Idx) : IsHomogPoly 1 (fun v => inner ℝ (basisVec (!(b i))) (γ1 b d (X1 v) k)) := by
      have : (fun v => inner ℝ (basisVec (!(b i))) (γ1 b d (X1 v) k)) =
          fun v => inner ℝ (basisVec (!(b i))) (Tvec b d k) * X1 v k := by
        funext v; simp [γ1, inner_smul_right, mul_comm]
      rw [this]; exact (hx1 k).const_mul _
    have h2 : IsHomogPoly 2 (fun v => 2 * sign i * (d i 1 * X1 v i) *
        inner ℝ (basisVec (!(b i))) (γ1 b d (X1 v) (forward i) - γ1 b d (X1 v) (back i))) := by
      have hl : IsHomogPoly 1 (fun v => (2 * sign i * d i 1) * X1 v i) := (hx1 i).const_mul _
      have hr : IsHomogPoly 1 (fun v => inner ℝ (basisVec (!(b i)))
          (γ1 b d (X1 v) (forward i) - γ1 b d (X1 v) (back i))) := by
        simpa [inner_sub_right] using (hγ1 (forward i)).sub (hγ1 (back i))
      simpa [mul_assoc] using hl.mul hr
    have h3 : IsHomogPoly 2 (fun v => sign i * inner ℝ (Tvec b d i)
        ((d (forward i) 1 * X1 v (forward i) ^ 2) • basisVec (!(b (forward i))) -
         (d (back i) 1 * X1 v (back i) ^ 2) • basisVec (!(b (back i))))) := by
      have hf := ((hx1 (forward i)).pow 2).const_mul (sign i * d (forward i) 1 * inner ℝ (Tvec b d i) (basisVec (!(b (forward i)))))
      have hb := ((hx1 (back i)).pow 2).const_mul (sign i * d (back i) 1 * inner ℝ (Tvec b d i) (basisVec (!(b (back i)))))
      have heq : ∀ v, sign i * inner ℝ (Tvec b d i)
          ((d (forward i) 1 * X1 v (forward i) ^ 2) • basisVec (!(b (forward i))) -
           (d (back i) 1 * X1 v (back i) ^ 2) • basisVec (!(b (back i)))) =
          sign i * d (forward i) 1 * inner ℝ (Tvec b d i) (basisVec (!(b (forward i)))) * X1 v (forward i) ^ 2 -
          sign i * d (back i) 1 * inner ℝ (Tvec b d i) (basisVec (!(b (back i)))) * X1 v (back i) ^ 2 := by
        intro v; simp [inner_sub_right, inner_smul_right]; ring
      simpa only [heq] using hf.sub hb
    exact (h1.add h2).add h3
  have hx2 (i : Idx) : IsHomogPoly 2 (fun v => X2 v i) := by
    have hnr (k : Idx) : IsHomogPoly 2 (fun v => (-rhs2 X b d (X1 v)) k) := (hrhs2 k).neg
    have ha2f : IsHomogPoly 2 (fun v =>
        ((-rhs2 X b d (X1 v)) (2, false) -
          ev (2, false) * ((-rhs2 X b d (X1 v)) (2, true) / dv (2, true)) -
          ev (1, true) * ((-rhs2 X b d (X1 v)) (1, true) / dv (1, true))) /
        schurDiag dv ev 2) :=
      (((hnr (2, false)).sub (((hnr (2, true)).div_const _).const_mul _)).sub
        (((hnr (1, true)).div_const _).const_mul _)).div_const _
    rcases i with ⟨j, m⟩
    fin_cases j <;> cases m
    · simpa [X2, solveBlock4] using isHomogPoly_zero 2
    · simpa [X2, solveBlock4] using (hnr (0, true)).div_const (dv (0, true))
    · simpa [X2, solveBlock4] using isHomogPoly_zero 2
    · simpa [X2, solveBlock4] using ((hnr (1, true)).sub (ha2f.const_mul (ev (1, true)))).div_const (dv (1, true))
    · simpa [X2, solveBlock4] using ha2f
    · simpa [X2, solveBlock4] using ((hnr (2, true)).sub (ha2f.const_mul (ev (2, false)))).div_const (dv (2, true))
  have hinner_hom {m n : ℕ} {A B : P → P}
      (hA : ∀ c : Fin 2, IsHomogPoly m (fun v => A v c))
      (hB : ∀ c : Fin 2, IsHomogPoly n (fun v => B v c)) :
      IsHomogPoly (m + n) (fun v => inner ℝ (A v) (B v)) := by
    have heq : (fun v => inner ℝ (A v) (B v)) = fun v => A v 0 * B v 0 + A v 1 * B v 1 := by
      funext v; simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, mul_comm]
    rw [heq]; exact ((hA 0).mul (hB 0)).add ((hA 1).mul (hB 1))
  have hγ1_c (i : Idx) (c : Fin 2) : IsHomogPoly 1 (fun v => γ1 b d (X1 v) i c) := by
    have : (fun v => γ1 b d (X1 v) i c) = fun v => Tvec b d i c * X1 v i := by
      funext v; simp [γ1, mul_comm]
    rw [this]; exact (hx1 i).const_mul _
  have hγ2_c (i : Idx) (c : Fin 2) : IsHomogPoly 2 (fun v => γ2 b d (X1 v) (X2 v) i c) := by
    have : (fun v => γ2 b d (X1 v) (X2 v) i c) =
        fun v => Tvec b d i c * X2 v i + (d i 1 * basisVec (!(b i)) c) * X1 v i ^ 2 := by
      funext v; simp [γ2]; ring
    rw [this]; exact ((hx2 i).const_mul _).add (((hx1 i).pow 2).const_mul _)
  have hγ3_c (i : Idx) (c : Fin 2) : IsHomogPoly 3 (fun v => γ3 b d (X1 v) (X2 v) 0 i c) := by
    have : (fun v => γ3 b d (X1 v) (X2 v) 0 i c) =
        fun v => (3 * d i 1 * basisVec (!(b i)) c) * (X1 v i * X2 v i) +
          (d i 2 * basisVec (!(b i)) c) * X1 v i ^ 3 := by
      funext v; simp [γ3]; ring
    rw [this]; exact (((hx1 i).mul (hx2 i)).const_mul _).add (((hx1 i).pow 3).const_mul _)
  have hγ4_c (i : Idx) (c : Fin 2) : IsHomogPoly 4 (fun v => γ4Red b d (X1 v) (X2 v) 0 i c) := by
    have : (fun v => γ4Red b d (X1 v) (X2 v) 0 i c) =
        fun v => (3 * d i 1 * basisVec (!(b i)) c) * X2 v i ^ 2 +
          (6 * d i 2 * basisVec (!(b i)) c) * (X1 v i ^ 2 * X2 v i) +
          (d i 3 * basisVec (!(b i)) c) * X1 v i ^ 4 := by
      funext v; simp [γ4Red]; ring
    rw [this]
    exact ((((hx2 i).pow 2).const_mul _).add ((((hx1 i).pow 2).mul (hx2 i)).const_mul _)).add
      (((hx1 i).pow 4).const_mul _)
  have hconst_c (w : P) (c : Fin 2) : IsHomogPoly 0 (fun _ : P => w c) := isHomogPoly_const (w c)
  have ht1 : IsHomogPoly 4 (fun v => ∑ i : Idx,
      sign i * inner ℝ (γ4Red b d (X1 v) (X2 v) 0 i) (X (forward i) - X (back i))) :=
    IsHomogPoly.sum fun i _ => (hinner_hom (hγ4_c i) (hconst_c (X (forward i) - X (back i)))).const_mul (sign i)
  have ht2 : IsHomogPoly 4 (fun v => 4 * ∑ i : Idx,
      sign i * inner ℝ (γ3 b d (X1 v) (X2 v) 0 i) (γ1 b d (X1 v) (forward i) - γ1 b d (X1 v) (back i))) := by
    refine (IsHomogPoly.sum fun i _ => ?_).const_mul 4
    have hdiff_c : ∀ c : Fin 2, IsHomogPoly 1 (fun v => (γ1 b d (X1 v) (forward i) - γ1 b d (X1 v) (back i)) c) :=
      fun c => by simpa [PiLp.sub_apply] using (hγ1_c (forward i) c).sub (hγ1_c (back i) c)
    exact (hinner_hom (m := 3) (n := 1) (hγ3_c i) hdiff_c).const_mul (sign i)
  have ht3 : IsHomogPoly 4 (fun v => 6 * ∑ j : Fin 3,
      inner ℝ (γ2 b d (X1 v) (X2 v) (j, true))
        (γ2 b d (X1 v) (X2 v) (j + 1, false) - γ2 b d (X1 v) (X2 v) (j, false))) := by
    refine (IsHomogPoly.sum fun j _ => ?_).const_mul 6
    have hdiff_c : ∀ c : Fin 2, IsHomogPoly 2 (fun v => (γ2 b d (X1 v) (X2 v) (j + 1, false) - γ2 b d (X1 v) (X2 v) (j, false)) c) :=
      fun c => by simpa [PiLp.sub_apply] using (hγ2_c (j + 1, false) c).sub (hγ2_c (j, false) c)
    exact hinner_hom (m := 2) (n := 2) (hγ2_c (j, true)) hdiff_c
  have hR4 : IsHomogPoly 4 (fun v => R4 X b d (X1 v) (X2 v)) := by
    simpa [R4] using (ht1.add ht2).add ht3
  exact hR4.eq_zero_of_rayVal hgrid

/-! ### Part 3: Uniform finite-dimensional Newton contraction under `Near h₀ h 5 ε` -/

abbrev Jet5Ang := Fin 3 → Fin 5 → ℝ

/-- Evaluate the `0..4` angular jets of `h ∘ direction` at `θ : Fin 3 → ℝ`. -/
def jets5 (h : P → ℝ) (θ : Fin 3 → ℝ) : Jet5Ang :=
  fun j k => iteratedDeriv k.val (h ∘ direction) (θ j)

/-- Explicit derivative of `θ ↦ jets5 h θ` as a continuous linear map `(Fin 3 → ℝ) →L[ℝ] Jet5Ang`. -/
def jets5Deriv (h : P → ℝ) (θ : Fin 3 → ℝ) : (Fin 3 → ℝ) →L[ℝ] Jet5Ang :=
  LinearMap.toContinuousLinearMap
    { toFun := fun Δθ j k => Δθ j * iteratedDeriv (k.val + 1) (h ∘ direction) (θ j)
      map_add' := fun u v => by ext j k; simp [add_mul]
      map_smul' := fun c u => by ext j k; simp [mul_assoc] }

theorem hasFDerivAt_jets5 {h : P → ℝ} (hh : ContDiff ℝ ∞ (h ∘ direction)) (θ : Fin 3 → ℝ) :
    HasFDerivAt (jets5 h) (jets5Deriv h θ) θ := by
  have hsm_k (k : ℕ) : ContDiff ℝ ∞ (iteratedDeriv k (h ∘ direction)) := by
    induction k with
    | zero => simpa [iteratedDeriv_zero] using hh
    | succ m ih =>
      rw [iteratedDeriv_succ]
      exact contDiff_iff_contDiffAt.mpr fun x => contDiffAt_deriv ih.contDiffAt
  have hpi : HasFDerivAt (jets5 h)
      (ContinuousLinearMap.pi fun j : Fin 3 => ContinuousLinearMap.pi fun k : Fin 5 =>
        (iteratedDeriv (k.val + 1) (h ∘ direction) (θ j)) • (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) j)) θ := by
    rw [hasFDerivAt_pi]; intro j
    rw [hasFDerivAt_pi]; intro k
    have hd : HasDerivAt (iteratedDeriv k.val (h ∘ direction))
        (iteratedDeriv (k.val + 1) (h ∘ direction) (θ j)) (θ j) := by
      rw [iteratedDeriv_succ]
      exact ((hsm_k k.val).differentiable (by simp) (θ j)).hasDerivAt
    exact hd.comp_hasFDerivAt θ (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) j).hasFDerivAt
  convert hpi using 1
  ext Δθ j k; simp [jets5Deriv, smul_eq_mul, mul_comm]

/-- Projection of `u : Fin 9 → ℝ` onto its first 3 coordinates `(u 0, u 1, u 2)`. -/
def proj3 : (Fin 9 → ℝ) →L[ℝ] (Fin 3 → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u j => u ⟨j.val, by omega⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

/-- **Uniform Newton contraction on `Fin 9 → ℝ`**: if `F_map : Jet5Ang × (Fin 9 → ℝ) → (Fin 9 → ℝ)`
is `C^∞` near `(jets5 h₀ (proj3 u₀), u₀)`, vanishes at `(jets5 h₀ (proj3 u₀), u₀)`, and
`Φ_{h₀}(u) := F_map (jets5 h₀ (proj3 u), u)` has invertible derivative at `u₀`, then for ANY
radius `δ₀ > 0` there exist `δ ∈ (0, δ₀]` and `ε > 0` such that EVERY `h` with
`ContDiff ℝ ∞ (h ∘ direction)` and `Near h₀ h 5 ε` has a root `u* ∈ closedBall u₀ δ` of `Φ_h`! -/
theorem banach_newton_uniform
    {F_map : Jet5Ang × (Fin 9 → ℝ) → (Fin 9 → ℝ)}
    {h₀ : P → ℝ} (hh₀ : ContDiff ℝ ∞ (h₀ ∘ direction))
    {u₀ : Fin 9 → ℝ}
    (hsm_F : ContDiffAt ℝ ∞ F_map (jets5 h₀ (proj3 u₀), u₀))
    (hzero : F_map (jets5 h₀ (proj3 u₀), u₀) = 0)
    (hinv : ∃ A : (Fin 9 → ℝ) ≃L[ℝ] (Fin 9 → ℝ),
      (A : (Fin 9 → ℝ) →L[ℝ] (Fin 9 → ℝ)).comp
        (fderiv ℝ (fun u => F_map (jets5 h₀ (proj3 u), u)) u₀) =
        ContinuousLinearMap.id ℝ (Fin 9 → ℝ))
    {δ₀ : ℝ} (hδ₀ : 0 < δ₀) :
    ∃ δ ε : ℝ, 0 < δ ∧ δ ≤ δ₀ ∧ 0 < ε ∧
      ∀ h : P → ℝ, ContDiff ℝ ∞ (h ∘ direction) → Near h₀ h 5 ε →
        ∃ u ∈ Metric.closedBall u₀ δ, F_map (jets5 h (proj3 u), u) = 0 := by
  obtain ⟨A, hA_inv⟩ := hinv
  let A_lin : (Fin 9 → ℝ) →L[ℝ] (Fin 9 → ℝ) := A
  let cA : ℝ := ‖A_lin‖ + 1
  have hcA_pos : 0 < cA := by positivity
  let p₀ : Jet5Ang × (Fin 9 → ℝ) := (jets5 h₀ (proj3 u₀), u₀)
  -- `F_map` is `C¹` on a ball `ball p₀ r₁`, with `fderiv ℝ F_map` continuous at `p₀`.
  have hsm_F2 : ContDiffAt ℝ 2 F_map p₀ := hsm_F.of_le (by simp)
  obtain ⟨r₁, hr₁_pos, hF_sm_ball⟩ := Metric.eventually_nhds_iff.mp (hsm_F2.eventually (by simp))
  have hDF_cont : ContinuousAt (fderiv ℝ F_map) p₀ :=
    (hsm_F2.fderiv_right (m := 1) (by norm_num)).continuousAt
  have hF_cont : ContinuousAt F_map p₀ := hsm_F.continuousAt
  -- Bound `‖fderiv ℝ F_map p‖ ≤ M_DF` and continuity of `fderiv ℝ F_map` near `p₀`:
  let L_j0 : (Fin 9 → ℝ) →L[ℝ] Jet5Ang := (jets5Deriv h₀ (proj3 u₀)).comp proj3
  let M_L : ℝ := ‖L_j0‖ + ‖proj3‖ + 2
  have hM_L_pos : 0 < M_L := by positivity
  -- Choose `r₂ ∈ (0, r₁)` so `p ∈ ball p₀ r₂ → ‖fderiv ℝ F_map p - fderiv ℝ F_map p₀‖ < 1 / (8 * cA * M_L)`
  obtain ⟨r₂, hr₂_pos, hDF_close⟩ := Metric.continuousAt_iff.mp hDF_cont (1 / (8 * cA * M_L)) (by positivity)
  let r : ℝ := min r₁ r₂
  have hr_pos : 0 < r := lt_min hr₁_pos hr₂_pos
  -- Continuity of `u ↦ jets5 h₀ (proj3 u)` and `u ↦ jets5Deriv h₀ (proj3 u)` at `u₀`!
  have hj0_cont : ContinuousAt (fun u => jets5 h₀ (proj3 u)) u₀ :=
    ((hasFDerivAt_jets5 hh₀ (proj3 u₀)).comp u₀ proj3.hasFDerivAt).continuousAt
  have hsm_k0 (k : ℕ) : ContDiff ℝ ∞ (iteratedDeriv k (h₀ ∘ direction)) := by
    induction k with
    | zero => simpa [iteratedDeriv_zero] using hh₀
    | succ m ih =>
      rw [iteratedDeriv_succ]
      exact contDiff_iff_contDiffAt.mpr fun x => contDiffAt_deriv ih.contDiffAt
  have hj0_d_cont : ContinuousAt (fun u => (jets5Deriv h₀ (proj3 u)).comp proj3) u₀ := by
    -- Each matrix entry of `(jets5Deriv h₀ (proj3 u)).comp proj3` is continuous in `u`!
    -- Bound operator norm directly via `ContinuousAt` of each entry `iteratedDeriv (k+1) (h₀ ∘ dir) (u j)`!
    rw [Metric.continuousAt_iff]
    intro η hη
    have hcont_jk (j : Fin 3) (k : Fin 5) :
        ContinuousAt (fun u : Fin 9 → ℝ => iteratedDeriv (k.val + 1) (h₀ ∘ direction) (proj3 u j)) u₀ :=
      ((hsm_k0 (k.val + 1)).continuous.continuousAt).comp
        (((ContinuousLinearMap.proj j).comp proj3).continuous.continuousAt)
    have h_ev : ∀ᶠ u in 𝓝 u₀, ∀ j : Fin 3, ∀ k : Fin 5,
        |iteratedDeriv (k.val + 1) (h₀ ∘ direction) (proj3 u j) -
         iteratedDeriv (k.val + 1) (h₀ ∘ direction) (proj3 u₀ j)| < η / 2 := by
      rw [eventually_all]; intro j; rw [eventually_all]; intro k
      exact Metric.tendsto_nhds.mp (hcont_jk j k).tendsto (η / 2) (by positivity)
    obtain ⟨δ', hδ', hball'⟩ := Metric.eventually_nhds_iff.mp h_ev
    refine ⟨δ', hδ', fun u hu => ?_⟩
    rw [dist_eq_norm]
    have hle : ‖(jets5Deriv h₀ (proj3 u)).comp proj3 - (jets5Deriv h₀ (proj3 u₀)).comp proj3‖ ≤ η / 2 := by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w => ?_
      rw [pi_norm_le_iff_of_nonneg (by positivity)]
      intro j
      rw [pi_norm_le_iff_of_nonneg (by positivity)]
      intro k
      have hdiff : ((jets5Deriv h₀ (proj3 u)).comp proj3 - (jets5Deriv h₀ (proj3 u₀)).comp proj3) w j k =
          (iteratedDeriv (k.val + 1) (h₀ ∘ direction) (proj3 u j) -
           iteratedDeriv (k.val + 1) (h₀ ∘ direction) (proj3 u₀ j)) * proj3 w j := by
        simp [jets5Deriv]; ring
      rw [hdiff, Real.norm_eq_abs, abs_mul]
      have hwj : |proj3 w j| ≤ ‖w‖ := by
        simpa [proj3, Real.norm_eq_abs] using norm_le_pi_norm w ⟨j.val, by omega⟩
      have hjk := (hball' hu j k).le
      exact mul_le_mul hjk hwj (abs_nonneg _) (by positivity)
    linarith
  -- Choose `δ ∈ (0, min δ₀ (r / 4)]` so on `closedBall u₀ δ`, `jets5 h₀ (proj3 u)` is within `r / 4` of `p₀.1`
  -- AND `‖(jets5Deriv h₀ (proj3 u)).comp proj3 - L_j0‖ < min 1 (1 / (8 * cA * (‖fderiv ℝ F_map p₀‖ + 1)))`!
  let cDF : ℝ := ‖fderiv ℝ F_map p₀‖ + 1
  have hcDF_pos : 0 < cDF := by positivity
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.continuousAt_iff.mp hj0_cont (r / 4) (by positivity)
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.continuousAt_iff.mp hj0_d_cont
    (min 1 (1 / (8 * cA * cDF))) (lt_min one_pos (by positivity))
  let δ : ℝ := min δ₀ (min (r / 4) (min (δ₁ / 2) (δ₂ / 2)))
  have hδ_pos : 0 < δ := by positivity
  have hδ_le_δ₀ : δ ≤ δ₀ := min_le_left _ _
  -- Choose `ε > 0` small enough for BOTH the residual at `u₀` AND the derivative bound on `closedBall u₀ δ`!
  obtain ⟨r₀, hr₀_pos, hF_close⟩ := Metric.continuousAt_iff.mp hF_cont (δ / (2 * cA)) (by positivity)
  let ε : ℝ := min (r / 4) (min r₀ (min 1 (1 / (8 * cA * cDF))))
  have hε_pos : 0 < ε := by positivity
  refine ⟨δ, ε, hδ_pos, hδ_le_δ₀, hε_pos, fun h hh hnear => ?_⟩
  -- Define `Φ u := F_map (jets5 h (proj3 u), u)` and `T u := u - A (Φ u)`.
  let Φ : (Fin 9 → ℝ) → (Fin 9 → ℝ) := fun u => F_map (jets5 h (proj3 u), u)
  let T : (Fin 9 → ℝ) → (Fin 9 → ℝ) := fun u => u - A_lin (Φ u)
  -- Helper bounds from `Near h₀ h 5 ε`:
  have hJ_near (u : Fin 9 → ℝ) : ‖jets5 h (proj3 u) - jets5 h₀ (proj3 u)‖ ≤ ε := by
    rw [pi_norm_le_iff_of_nonneg hε_pos.le]; intro j
    rw [pi_norm_le_iff_of_nonneg hε_pos.le]; intro k
    simpa [jets5, Real.norm_eq_abs, abs_sub_comm] using (hnear (proj3 u j) k.val (by omega)).le
  have hDJ_near (u : Fin 9 → ℝ) :
      ‖(jets5Deriv h (proj3 u)).comp proj3 - (jets5Deriv h₀ (proj3 u)).comp proj3‖ ≤ ε := by
    refine ContinuousLinearMap.opNorm_le_bound _ hε_pos.le fun w => ?_
    rw [pi_norm_le_iff_of_nonneg (by positivity)]; intro j
    rw [pi_norm_le_iff_of_nonneg (by positivity)]; intro k
    have hdiff : ((jets5Deriv h (proj3 u)).comp proj3 - (jets5Deriv h₀ (proj3 u)).comp proj3) w j k =
        (iteratedDeriv (k.val + 1) (h ∘ direction) (proj3 u j) -
         iteratedDeriv (k.val + 1) (h₀ ∘ direction) (proj3 u j)) * proj3 w j := by
      simp [jets5Deriv]; ring
    rw [hdiff, Real.norm_eq_abs, abs_mul]
    have hwj : |proj3 w j| ≤ ‖w‖ := by
      simpa [proj3, Real.norm_eq_abs] using norm_le_pi_norm w ⟨j.val, by omega⟩
    have hjk : |iteratedDeriv (k.val + 1) (h ∘ direction) (proj3 u j) -
        iteratedDeriv (k.val + 1) (h₀ ∘ direction) (proj3 u j)| ≤ ε := by
      simpa [abs_sub_comm] using (hnear (proj3 u j) (k.val + 1) (by omega)).le
    exact mul_le_mul hjk hwj (abs_nonneg _) hε_pos.le
  -- Compute `fderiv ℝ Φ₀ u₀` via chain rule:
  have hΦ₀_fd : HasFDerivAt (fun u => F_map (jets5 h₀ (proj3 u), u))
      ((fderiv ℝ F_map p₀).comp (L_j0.prod (ContinuousLinearMap.id ℝ (Fin 9 → ℝ)))) u₀ := by
    have h1 : HasFDerivAt (fun u => (jets5 h₀ (proj3 u), u))
        (L_j0.prod (ContinuousLinearMap.id ℝ (Fin 9 → ℝ))) u₀ :=
      ((hasFDerivAt_jets5 hh₀ (proj3 u₀)).comp u₀ proj3.hasFDerivAt).prodMk (hasFDerivAt_id u₀)
    have h2 : HasFDerivAt F_map (fderiv ℝ F_map p₀) (jets5 h₀ (proj3 u₀), u₀) :=
      (hsm_F.differentiableAt (by simp)).hasFDerivAt
    exact HasFDerivAt.comp (f := fun u => (jets5 h₀ (proj3 u), u)) (g := F_map) u₀ h2 h1
  -- For every `u ∈ closedBall u₀ δ`: `(jets5 h (proj3 u), u) ∈ ball p₀ r`, `T` is differentiable at `u`,
  -- and `‖fderiv ℝ T u‖ ≤ 1 / 2`!
  have hball_mem (u : Fin 9 → ℝ) (hu : u ∈ Metric.closedBall u₀ δ) :
      dist (jets5 h (proj3 u), u) p₀ < r := by
    have hdu : dist u u₀ ≤ δ := Metric.mem_closedBall.mp hu
    have hdu1 : dist u u₀ < δ₁ := by
      have : δ ≤ δ₁ / 2 := ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _)
      linarith
    have hj0_d : dist (jets5 h₀ (proj3 u)) (jets5 h₀ (proj3 u₀)) < r / 4 := hδ₁ hdu1
    have hj_d : dist (jets5 h (proj3 u)) (jets5 h₀ (proj3 u₀)) < r / 2 := by
      calc dist (jets5 h (proj3 u)) (jets5 h₀ (proj3 u₀))
          ≤ dist (jets5 h (proj3 u)) (jets5 h₀ (proj3 u)) +
            dist (jets5 h₀ (proj3 u)) (jets5 h₀ (proj3 u₀)) := dist_triangle _ _ _
        _ ≤ ε + dist (jets5 h₀ (proj3 u)) (jets5 h₀ (proj3 u₀)) := by
            rw [dist_eq_norm]; linarith [hJ_near u]
        _ < r / 4 + r / 4 := by
            have hεr : ε ≤ r / 4 := min_le_left _ _
            linarith
        _ = r / 2 := by ring
    have hu_r : dist u u₀ < r := by
      have : δ ≤ r / 4 := (min_le_right _ _).trans (min_le_left _ _)
      linarith
    rw [Prod.dist_eq, max_lt_iff]
    exact ⟨lt_trans hj_d (by linarith), hu_r⟩
  have hT_diff (u : Fin 9 → ℝ) (hu : u ∈ Metric.closedBall u₀ δ) :
      DifferentiableAt ℝ T u ∧ ‖fderiv ℝ T u‖ ≤ 1 / 2 := by
    have hmem := hball_mem u hu
    have hsm_u : ContDiffAt ℝ 2 F_map (jets5 h (proj3 u), u) :=
      hF_sm_ball (lt_of_lt_of_le hmem (min_le_left _ _))
    let L_u : (Fin 9 → ℝ) →L[ℝ] Jet5Ang := (jets5Deriv h (proj3 u)).comp proj3
    have hΦ_fd : HasFDerivAt Φ
        ((fderiv ℝ F_map (jets5 h (proj3 u), u)).comp (L_u.prod (ContinuousLinearMap.id ℝ (Fin 9 → ℝ)))) u := by
      have h1 : HasFDerivAt (fun v => (jets5 h (proj3 v), v))
          (L_u.prod (ContinuousLinearMap.id ℝ (Fin 9 → ℝ))) u :=
        ((hasFDerivAt_jets5 hh (proj3 u)).comp u proj3.hasFDerivAt).prodMk (hasFDerivAt_id u)
      have h2 : HasFDerivAt F_map (fderiv ℝ F_map (jets5 h (proj3 u), u)) (jets5 h (proj3 u), u) :=
        (hsm_u.differentiableAt (by simp)).hasFDerivAt
      exact HasFDerivAt.comp (f := fun v => (jets5 h (proj3 v), v)) (g := F_map) u h2 h1
    have hT_fd : HasFDerivAt T
        (ContinuousLinearMap.id ℝ (Fin 9 → ℝ) - A_lin.comp (fderiv ℝ Φ u)) u := by
      rw [hΦ_fd.fderiv]
      exact (hasFDerivAt_id u).sub (A_lin.hasFDerivAt.comp u hΦ_fd)
    refine ⟨hT_fd.differentiableAt, ?_⟩
    rw [hT_fd.fderiv]
    -- Rewrite `id - A ∘ DΦ(u) = A ∘ (DΦ₀(u₀) - DΦ(u))`!
    have hsub : ContinuousLinearMap.id ℝ (Fin 9 → ℝ) - A_lin.comp (fderiv ℝ Φ u) =
        A_lin.comp (fderiv ℝ (fun v => F_map (jets5 h₀ (proj3 v), v)) u₀ - fderiv ℝ Φ u) := by
      rw [ContinuousLinearMap.comp_sub, hA_inv]
    rw [hsub]
    have hdu : dist u u₀ ≤ δ := Metric.mem_closedBall.mp hu
    have hdu2 : dist u u₀ < δ₂ := by
      have : δ ≤ δ₂ / 2 := ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)
      linarith
    have hL0_diff : ‖(jets5Deriv h₀ (proj3 u)).comp proj3 - L_j0‖ < min 1 (1 / (8 * cA * cDF)) := by
      simpa [dist_eq_norm, L_j0] using hδ₂ hdu2
    have hL_diff : ‖L_u - L_j0‖ ≤ 1 / (4 * cA * cDF) := by
      have htri : ‖L_u - L_j0‖ ≤ ‖L_u - (jets5Deriv h₀ (proj3 u)).comp proj3‖ +
          ‖(jets5Deriv h₀ (proj3 u)).comp proj3 - L_j0‖ := by
        simpa [sub_add_sub_cancel] using norm_add_le (L_u - (jets5Deriv h₀ (proj3 u)).comp proj3)
          ((jets5Deriv h₀ (proj3 u)).comp proj3 - L_j0)
      have hε_b : ε ≤ 1 / (8 * cA * cDF) :=
        ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)
      have hL0_b : ‖(jets5Deriv h₀ (proj3 u)).comp proj3 - L_j0‖ ≤ 1 / (8 * cA * cDF) :=
        hL0_diff.le.trans (min_le_right _ _)
      have hadd : 1 / (8 * cA * cDF) + 1 / (8 * cA * cDF) = 1 / (4 * cA * cDF) := by
        field_simp [hcA_pos.ne', hcDF_pos.ne']; ring
      linarith [hDJ_near u]
    have hL_norm : ‖L_u.prod (ContinuousLinearMap.id ℝ (Fin 9 → ℝ))‖ ≤ M_L := by
      have hL_u_le : ‖L_u‖ ≤ ‖L_j0‖ + 2 := by
        have htri : ‖L_u‖ ≤ ‖L_u - (jets5Deriv h₀ (proj3 u)).comp proj3‖ +
            ‖(jets5Deriv h₀ (proj3 u)).comp proj3 - L_j0‖ + ‖L_j0‖ := by
          have h1 : ‖L_u‖ ≤ ‖L_u - L_j0‖ + ‖L_j0‖ := by
            simpa [sub_add_cancel] using norm_add_le (L_u - L_j0) L_j0
          have h2 : ‖L_u - L_j0‖ ≤ ‖L_u - (jets5Deriv h₀ (proj3 u)).comp proj3‖ +
              ‖(jets5Deriv h₀ (proj3 u)).comp proj3 - L_j0‖ := by
            simpa [sub_add_sub_cancel] using norm_add_le (L_u - (jets5Deriv h₀ (proj3 u)).comp proj3)
              ((jets5Deriv h₀ (proj3 u)).comp proj3 - L_j0)
          linarith
        have hε1 : ε ≤ 1 := ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _)
        have hL01 : ‖(jets5Deriv h₀ (proj3 u)).comp proj3 - L_j0‖ ≤ 1 := hL0_diff.le.trans (min_le_left _ _)
        linarith [hDJ_near u]
      have hid_le : ‖ContinuousLinearMap.id ℝ (Fin 9 → ℝ)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
      have hprod : ‖L_u.prod (ContinuousLinearMap.id ℝ (Fin 9 → ℝ))‖ ≤ max ‖L_u‖ ‖ContinuousLinearMap.id ℝ (Fin 9 → ℝ)‖ := by
        refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w => ?_
        rw [ContinuousLinearMap.prod_apply, Prod.norm_def, max_le_iff]
        exact ⟨(L_u.le_opNorm w).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg w)),
               ((ContinuousLinearMap.id ℝ (Fin 9 → ℝ)).le_opNorm w).trans
                 (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg w))⟩
      have hmax : max ‖L_u‖ ‖ContinuousLinearMap.id ℝ (Fin 9 → ℝ)‖ ≤ M_L := by
        rw [max_le_iff]; refine ⟨?_, ?_⟩ <;> dsimp only [M_L] <;> linarith [norm_nonneg proj3, norm_nonneg L_j0]
      exact hprod.trans hmax
    have hDF_diff : ‖fderiv ℝ F_map (jets5 h (proj3 u), u) - fderiv ℝ F_map p₀‖ < 1 / (8 * cA * M_L) := by
      simpa [dist_eq_norm] using hDF_close (lt_of_lt_of_le hmem (min_le_right _ _))
    have hprod_diff : ‖L_j0.prod (ContinuousLinearMap.id ℝ (Fin 9 → ℝ)) -
        L_u.prod (ContinuousLinearMap.id ℝ (Fin 9 → ℝ))‖ ≤ ‖L_u - L_j0‖ := by
      refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun w => ?_
      have heq : (L_j0.prod (ContinuousLinearMap.id ℝ (Fin 9 → ℝ)) -
          L_u.prod (ContinuousLinearMap.id ℝ (Fin 9 → ℝ))) w = (-(L_u - L_j0) w, 0) := by
        ext <;> simp
      rw [heq, Prod.norm_def, norm_zero, max_eq_left (norm_nonneg _), norm_neg]
      exact (L_u - L_j0).le_opNorm w
    have hΦ_diff : ‖fderiv ℝ (fun v => F_map (jets5 h₀ (proj3 v), v)) u₀ - fderiv ℝ Φ u‖ ≤ 1 / (2 * cA) := by
      rw [hΦ₀_fd.fderiv, hΦ_fd.fderiv]
      set DF0 := fderiv ℝ F_map p₀
      set DFu := fderiv ℝ F_map (jets5 h (proj3 u), u)
      set P0 := L_j0.prod (ContinuousLinearMap.id ℝ (Fin 9 → ℝ))
      set Pu := L_u.prod (ContinuousLinearMap.id ℝ (Fin 9 → ℝ))
      have hsplit : DF0.comp P0 - DFu.comp Pu = DF0.comp (P0 - Pu) + (DF0 - DFu).comp Pu := by
        ext w; simp [sub_eq_add_neg]
      rw [hsplit]
      have t1 : ‖DF0.comp (P0 - Pu)‖ ≤ 1 / (4 * cA) := by
        calc ‖DF0.comp (P0 - Pu)‖ ≤ ‖DF0‖ * ‖P0 - Pu‖ := ContinuousLinearMap.opNorm_comp_le _ _
          _ ≤ cDF * (1 / (4 * cA * cDF)) :=
              mul_le_mul (by dsimp only [cDF, DF0]; linarith) (hprod_diff.trans hL_diff) (norm_nonneg _) hcDF_pos.le
          _ = 1 / (4 * cA) := by field_simp [hcA_pos.ne', hcDF_pos.ne']
      have t2 : ‖(DF0 - DFu).comp Pu‖ ≤ 1 / (4 * cA) := by
        have hsym : ‖DF0 - DFu‖ = ‖DFu - DF0‖ := norm_sub_rev _ _
        calc ‖(DF0 - DFu).comp Pu‖ ≤ ‖DF0 - DFu‖ * ‖Pu‖ := ContinuousLinearMap.opNorm_comp_le _ _
          _ ≤ (1 / (8 * cA * M_L)) * M_L := by
              rw [hsym]; exact mul_le_mul hDF_diff.le hL_norm (norm_nonneg _) (by positivity)
          _ = 1 / (8 * cA) := by field_simp [hcA_pos.ne', hM_L_pos.ne']
          _ ≤ 1 / (4 * cA) := by
              apply div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith)
      have hadd : 1 / (4 * cA) + 1 / (4 * cA) = 1 / (2 * cA) := by field_simp [hcA_pos.ne']; ring
      linarith [norm_add_le (DF0.comp (P0 - Pu)) ((DF0 - DFu).comp Pu)]
    calc ‖A_lin.comp (fderiv ℝ (fun v => F_map (jets5 h₀ (proj3 v), v)) u₀ - fderiv ℝ Φ u)‖
        ≤ ‖A_lin‖ * ‖fderiv ℝ (fun v => F_map (jets5 h₀ (proj3 v), v)) u₀ - fderiv ℝ Φ u‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ cA * (1 / (2 * cA)) :=
          mul_le_mul (by dsimp only [cA]; linarith) hΦ_diff (norm_nonneg _) hcA_pos.le
      _ = 1 / 2 := by field_simp [hcA_pos.ne']
  -- `T` is `(1/2)`-Lipschitz on `closedBall u₀ δ`!
  have hT_lip : LipschitzOnWith (1 / 2 : ℝ≥0) T (Metric.closedBall u₀ δ) := by
    refine (convex_closedBall u₀ δ).lipschitzOnWith_of_nnnorm_fderiv_le
      (fun u hu => (hT_diff u hu).1) fun u hu => ?_
    exact_mod_cast (hT_diff u hu).2
  -- `T` maps `closedBall u₀ δ` into `closedBall u₀ δ`!
  have hT_u0 : dist (T u₀) u₀ ≤ δ / 2 := by
    have hJ0_dist : dist (jets5 h (proj3 u₀), u₀) p₀ < r₀ := by
      rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, dist_eq_norm]
      have hε_r0 : ε ≤ r₀ := (min_le_right _ _).trans (min_le_left _ _)
      have hlt : ‖jets5 h (proj3 u₀) - jets5 h₀ (proj3 u₀)‖ < ε := by
        rw [pi_norm_lt_iff hε_pos]; intro j
        rw [pi_norm_lt_iff hε_pos]; intro k
        simpa [jets5, Real.norm_eq_abs, abs_sub_comm] using hnear (proj3 u₀ j) k.val (by omega)
      exact lt_of_lt_of_le hlt hε_r0
    have hΦ0 : ‖Φ u₀‖ < δ / (2 * cA) := by
      have h1 := hF_close hJ0_dist
      simpa [Φ, p₀, hzero, dist_eq_norm] using h1
    rw [dist_eq_norm, show T u₀ - u₀ = -A_lin (Φ u₀) by dsimp only [T]; abel, norm_neg]
    calc ‖A_lin (Φ u₀)‖ ≤ ‖A_lin‖ * ‖Φ u₀‖ := A_lin.le_opNorm _
      _ ≤ cA * (δ / (2 * cA)) :=
          mul_le_mul (by dsimp only [cA]; linarith) hΦ0.le (norm_nonneg _) hcA_pos.le
      _ = δ / 2 := by field_simp [hcA_pos.ne']
  have hT_maps : Set.MapsTo T (Metric.closedBall u₀ δ) (Metric.closedBall u₀ δ) := by
    intro u hu
    rw [Metric.mem_closedBall]
    have h1 := hT_lip.dist_le_mul u hu u₀ (Metric.mem_closedBall_self hδ_pos.le)
    have h2 : dist u u₀ ≤ δ := Metric.mem_closedBall.mp hu
    calc dist (T u) u₀ ≤ dist (T u) (T u₀) + dist (T u₀) u₀ := dist_triangle _ _ _
      _ ≤ ((1 / 2 : ℝ≥0) : ℝ) * dist u u₀ + δ / 2 := add_le_add h1 hT_u0
      _ ≤ (1 / 2 : ℝ) * δ + δ / 2 := by push_cast; linarith
      _ = δ := by ring
  -- Apply Banach's Fixed Point Theorem on the complete closed ball `closedBall u₀ δ`!
  have hcontr : ContractingWith (1 / 2 : ℝ≥0) (hT_maps.restrict T _ _) := by
    refine ⟨by norm_num, ?_⟩
    rw [lipschitzWith_iff_dist_le_mul]
    intro ⟨u, hu⟩ ⟨v, hv⟩
    exact hT_lip.dist_le_mul u hu v hv
  obtain ⟨u, hu_mem, hfix, _, _⟩ := hcontr.exists_fixedPoint'
    (Metric.isClosed_closedBall.isComplete) hT_maps
    (Metric.mem_closedBall_self hδ_pos.le) (edist_ne_top _ _)
  refine ⟨u, hu_mem, ?_⟩
  have hAu0 : A_lin (Φ u) = 0 := by
    have h1 : u - A_lin (Φ u) = u := hfix
    have h2 := sub_eq_zero.mpr h1
    simpa [sub_sub_cancel_left] using h2
  exact A.injective (by simpa [A_lin] using hAu0)

/-! ### Part 4: Exact 8-point trilinear determinant lemma (`(μ, ν₁, ν₂) ∈ {0, 1}³`) -/

/-- If a `9×9` matrix family `M(μ, ν₁, ν₂)` has columns `3..8` constant, top-right `4×3`
(`rows 0..3, cols 6..8`) zero, column `0` affine in `μ` (`v₀ + μ • u₀` on rows `0..3`, independent
of `ν₁, ν₂`), column `1` affine in `ν₁` with slope `(0, b₁)` constant in `μ, ν₂`, and column `2`
affine in `ν₂` with slope `(0, b₂)` constant in `μ, ν₁`, and both diagonal blocks have nonzero
determinant, then at least one vertex `(μ, ν₁, ν₂) ∈ {0, 1}³` has `(M μ ν₁ ν₂).det ≠ 0`! -/
theorem exists_nonzero_det_trilinear
    (M : ℝ → ℝ → ℝ → Matrix (Fin 9) (Fin 9) ℝ)
    (u₀ : Fin 4 → ℝ) (b₁ b₂ : Fin 5 → ℝ)
    (c345 : Fin 4 → Fin 3 → ℝ) (c678 : Fin 5 → Fin 3 → ℝ)
    (hcol0_indep : ∀ μ ν₁ ν₂ i, M μ ν₁ ν₂ i 0 = M μ 0 0 i 0)
    (hcol0_lin : ∀ μ (i : Fin 4), M μ 0 0 ⟨i.val, by omega⟩ 0 = M 0 0 0 ⟨i.val, by omega⟩ 0 + μ * u₀ i)
    (hcol1_lin : ∀ μ ν₁ ν₂ (i : Fin 9),
      M μ ν₁ ν₂ i 1 = M μ 0 0 i 1 + ν₁ * if h : i.val < 4 then 0 else b₁ ⟨i.val - 4, by omega⟩)
    (hcol2_lin : ∀ μ ν₁ ν₂ (i : Fin 9),
      M μ ν₁ ν₂ i 2 = M μ 0 0 i 2 + ν₂ * if h : i.val < 4 then 0 else b₂ ⟨i.val - 4, by omega⟩)
    (hcol345 : ∀ μ ν₁ ν₂ (k : Fin 3) (i : Fin 4),
      M μ ν₁ ν₂ ⟨i.val, by omega⟩ ⟨k.val + 3, by omega⟩ = c345 i k)
    (hcol345_const : ∀ μ ν₁ ν₂ (k : Fin 3) (i : Fin 9),
      M μ ν₁ ν₂ i ⟨k.val + 3, by omega⟩ = M 0 0 0 i ⟨k.val + 3, by omega⟩)
    (hcol678_top : ∀ μ ν₁ ν₂ (k : Fin 3) (i : Fin 4),
      M μ ν₁ ν₂ ⟨i.val, by omega⟩ ⟨k.val + 6, by omega⟩ = 0)
    (hcol678_bot : ∀ μ ν₁ ν₂ (k : Fin 3) (i : Fin 5),
      M μ ν₁ ν₂ ⟨i.val + 4, by omega⟩ ⟨k.val + 6, by omega⟩ = c678 i k)
    (hdet4 : (Matrix.of fun (i j : Fin 4) =>
      if _h : j.val = 0 then u₀ i else c345 i ⟨j.val - 1, by omega⟩).det ≠ 0)
    (hdet5 : (Matrix.of fun (i j : Fin 5) =>
      if h0 : j.val = 0 then b₁ i else if _h1 : j.val = 1 then b₂ i else c678 i ⟨j.val - 2, by omega⟩).det ≠ 0) :
    ∃ μ ν₁ ν₂ : ℝ, (μ = 0 ∨ μ = 1) ∧ (ν₁ = 0 ∨ ν₁ = 1) ∧ (ν₂ = 0 ∨ ν₂ = 1) ∧
      (M μ ν₁ ν₂).det ≠ 0 := by
  let col_b1 : Fin 9 → ℝ := fun i => if h : i.val < 4 then 0 else b₁ ⟨i.val - 4, by omega⟩
  let col_b2 : Fin 9 → ℝ := fun i => if h : i.val < 4 then 0 else b₂ ⟨i.val - 4, by omega⟩
  -- For fixed `μ`, the mixed difference in `(ν₁, ν₂)` isolates replacing cols `1, 2` by `col_b1, col_b2`!
  let N (μ : ℝ) : Matrix (Fin 9) (Fin 9) ℝ :=
    ((M μ 0 0).updateCol 1 col_b1).updateCol 2 col_b2
  have hdiff_ν (μ : ℝ) :
      (M μ 1 1).det - (M μ 1 0).det - (M μ 0 1).det + (M μ 0 0).det = (N μ).det := by
    have hM_eq (ν₁ ν₂ : ℝ) :
        M μ ν₁ ν₂ = ((M μ 0 0).updateCol 1 (fun i => M μ 0 0 i 1 + ν₁ * col_b1 i)).updateCol
          2 (fun i => M μ 0 0 i 2 + ν₂ * col_b2 i) := by
      ext i j
      fin_cases j
      · change M μ ν₁ ν₂ i 0 = M μ 0 0 i 0; exact hcol0_indep μ ν₁ ν₂ i
      · change M μ ν₁ ν₂ i 1 = M μ 0 0 i 1 + ν₁ * col_b1 i; exact hcol1_lin μ ν₁ ν₂ i
      · change M μ ν₁ ν₂ i 2 = M μ 0 0 i 2 + ν₂ * col_b2 i; exact hcol2_lin μ ν₁ ν₂ i
      · change M μ ν₁ ν₂ i 3 = M μ 0 0 i 3
        exact (hcol345_const μ ν₁ ν₂ 0 i).trans (hcol345_const μ 0 0 0 i).symm
      · change M μ ν₁ ν₂ i 4 = M μ 0 0 i 4
        exact (hcol345_const μ ν₁ ν₂ 1 i).trans (hcol345_const μ 0 0 1 i).symm
      · change M μ ν₁ ν₂ i 5 = M μ 0 0 i 5
        exact (hcol345_const μ ν₁ ν₂ 2 i).trans (hcol345_const μ 0 0 2 i).symm
      · change M μ ν₁ ν₂ i 6 = M μ 0 0 i 6
        by_cases hi : i.val < 4
        · have h1 := hcol678_top μ ν₁ ν₂ 0 ⟨i.val, hi⟩; have h2 := hcol678_top μ 0 0 0 ⟨i.val, hi⟩
          exact h1.trans h2.symm
        · have hi_lt := i.isLt; have hi' : i = ⟨(i.val - 4) + 4, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [hi']; exact (hcol678_bot μ ν₁ ν₂ 0 ⟨i.val - 4, by omega⟩).trans (hcol678_bot μ 0 0 0 ⟨i.val - 4, by omega⟩).symm
      · change M μ ν₁ ν₂ i 7 = M μ 0 0 i 7
        by_cases hi : i.val < 4
        · have h1 := hcol678_top μ ν₁ ν₂ 1 ⟨i.val, hi⟩; have h2 := hcol678_top μ 0 0 1 ⟨i.val, hi⟩
          exact h1.trans h2.symm
        · have hi_lt := i.isLt; have hi' : i = ⟨(i.val - 4) + 4, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [hi']; exact (hcol678_bot μ ν₁ ν₂ 1 ⟨i.val - 4, by omega⟩).trans (hcol678_bot μ 0 0 1 ⟨i.val - 4, by omega⟩).symm
      · change M μ ν₁ ν₂ i 8 = M μ 0 0 i 8
        by_cases hi : i.val < 4
        · have h1 := hcol678_top μ ν₁ ν₂ 2 ⟨i.val, hi⟩; have h2 := hcol678_top μ 0 0 2 ⟨i.val, hi⟩
          exact h1.trans h2.symm
        · have hi_lt := i.isLt; have hi' : i = ⟨(i.val - 4) + 4, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [hi']; exact (hcol678_bot μ ν₁ ν₂ 2 ⟨i.val - 4, by omega⟩).trans (hcol678_bot μ 0 0 2 ⟨i.val - 4, by omega⟩).symm
    let A0 := M μ 0 0
    let A1 := A0.updateCol 1 (fun i => A0 i 1 + col_b1 i)
    have h11 : (M μ 1 1).det = A1.det + (A1.updateCol 2 col_b2).det := by
      rw [hM_eq 1 1]
      have hupd : (A0.updateCol 1 (fun i => A0 i 1 + 1 * col_b1 i)).updateCol 2
          (fun i => A0 i 2 + 1 * col_b2 i) = A1.updateCol 2 ((fun i => A0 i 2) + col_b2) := by
        ext i j; fin_cases j <;> simp [A1]
      have hbase : A1.updateCol 2 (fun i => A0 i 2) = A1 := by
        ext i j; fin_cases j <;> simp [A1]
      rw [hupd, Matrix.det_updateCol_add, hbase]
    have h10 : (M μ 1 0).det = A1.det := by
      rw [hM_eq 1 0]
      have hbase : (A0.updateCol 1 (fun i => A0 i 1 + 1 * col_b1 i)).updateCol 2
          (fun i => A0 i 2 + 0 * col_b2 i) = A1 := by
        ext i j; fin_cases j <;> simp [A1]
      rw [hbase]
    have h01 : (M μ 0 1).det = A0.det + (A0.updateCol 2 col_b2).det := by
      rw [hM_eq 0 1]
      have hupd : (A0.updateCol 1 (fun i => A0 i 1 + 0 * col_b1 i)).updateCol 2
          (fun i => A0 i 2 + 1 * col_b2 i) = A0.updateCol 2 ((fun i => A0 i 2) + col_b2) := by
        ext i j; fin_cases j <;> simp
      have hbase : A0.updateCol 2 (fun i => A0 i 2) = A0 := by
        ext i j; fin_cases j <;> simp
      rw [hupd, Matrix.det_updateCol_add, hbase]
    have hsplit : (A1.updateCol 2 col_b2).det = (A0.updateCol 2 col_b2).det + (N μ).det := by
      have hcomm : A1.updateCol 2 col_b2 = (A0.updateCol 2 col_b2).updateCol 1 ((fun i => A0 i 1) + col_b1) := by
        ext i j; fin_cases j <;> simp [A1]
      have hb1 : (A0.updateCol 2 col_b2).updateCol 1 (fun i => A0 i 1) = A0.updateCol 2 col_b2 := by
        ext i j; fin_cases j <;> simp
      have hb2 : (A0.updateCol 2 col_b2).updateCol 1 col_b1 = N μ := by
        ext i j; fin_cases j <;> simp [N, A0]
      rw [hcomm, Matrix.det_updateCol_add, hb1, hb2]
    linarith
  let pCol : Fin 9 → Fin 9 := ![0, 3, 4, 5, 1, 2, 6, 7, 8]
  let pColInv : Fin 9 → Fin 9 := ![0, 4, 5, 1, 2, 3, 6, 7, 8]
  let σ : Equiv.Perm (Fin 9) :=
    { toFun := pCol
      invFun := pColInv
      left_inv := fun i => by fin_cases i <;> rfl
      right_inv := fun i => by fin_cases i <;> rfl }
  let e : Fin 4 ⊕ Fin 5 ≃ Fin 9 := finSumFinEquiv
  let A_mat (μ : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
    Matrix.of fun i j => N μ (e (Sum.inl i)) (σ (e (Sum.inl j)))
  let C_mat (μ : ℝ) : Matrix (Fin 5) (Fin 4) ℝ :=
    Matrix.of fun i j => N μ (e (Sum.inr i)) (σ (e (Sum.inl j)))
  let B_mat : Matrix (Fin 5) (Fin 5) ℝ :=
    Matrix.of fun i j =>
      if h0 : j.val = 0 then b₁ i else if _h1 : j.val = 1 then b₂ i else c678 i ⟨j.val - 2, by omega⟩
  have hsign_sq : (Equiv.Perm.sign σ : ℝ) * (Equiv.Perm.sign σ : ℝ) = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  have hN_det (μ : ℝ) : (N μ).det = (Equiv.Perm.sign σ : ℝ) * (A_mat μ).det * B_mat.det := by
    have hperm : ((N μ).submatrix id σ).det = (Equiv.Perm.sign σ : ℝ) * (N μ).det := by
      simpa using Matrix.det_permute' σ (N μ)
    have hreidx : ((N μ).submatrix id σ).det = ((N μ).submatrix e (σ ∘ e)).det := by
      have h1 := Matrix.det_reindex_self e.symm ((N μ).submatrix id σ)
      have h2 : Matrix.reindex e.symm e.symm ((N μ).submatrix id σ) = (N μ).submatrix e (σ ∘ e) := by
        ext r c; simp [Matrix.reindex_apply, Matrix.submatrix_apply]
      rw [h2] at h1; exact h1.symm
    have hblk : (N μ).submatrix e (σ ∘ e) = Matrix.fromBlocks (A_mat μ) 0 (C_mat μ) B_mat := by
      ext (i | i) (j | j)
      · rfl
      · change N μ (e (Sum.inl i)) (σ (e (Sum.inr j))) = 0
        have hi : e (Sum.inl i) = ⟨i.val, by omega⟩ := Fin.ext (by simp [e, finSumFinEquiv])
        fin_cases j
        · change col_b1 (e (Sum.inl i)) = 0; rw [hi]; simp [col_b1, i.isLt]
        · change col_b2 (e (Sum.inl i)) = 0; rw [hi]; simp [col_b2, i.isLt]
        · change M μ 0 0 (e (Sum.inl i)) 6 = 0; rw [hi]; exact hcol678_top μ 0 0 0 i
        · change M μ 0 0 (e (Sum.inl i)) 7 = 0; rw [hi]; exact hcol678_top μ 0 0 1 i
        · change M μ 0 0 (e (Sum.inl i)) 8 = 0; rw [hi]; exact hcol678_top μ 0 0 2 i
      · rfl
      · change N μ (e (Sum.inr i)) (σ (e (Sum.inr j))) = B_mat i j
        have hi : e (Sum.inr i) = ⟨i.val + 4, by omega⟩ := Fin.ext (by simp [e, finSumFinEquiv]; omega)
        fin_cases j
        · change col_b1 (e (Sum.inr i)) = b₁ i
          rw [hi]; simp only [col_b1, show ¬ (i.val + 4 < 4) by omega, ↓reduceDIte, Nat.add_sub_cancel]
        · change col_b2 (e (Sum.inr i)) = b₂ i
          rw [hi]; simp only [col_b2, show ¬ (i.val + 4 < 4) by omega, ↓reduceDIte, Nat.add_sub_cancel]
        · change M μ 0 0 (e (Sum.inr i)) 6 = c678 i 0; rw [hi]; exact hcol678_bot μ 0 0 0 i
        · change M μ 0 0 (e (Sum.inr i)) 7 = c678 i 1; rw [hi]; exact hcol678_bot μ 0 0 1 i
        · change M μ 0 0 (e (Sum.inr i)) 8 = c678 i 2; rw [hi]; exact hcol678_bot μ 0 0 2 i
    have hdet_blk : ((N μ).submatrix id σ).det = (A_mat μ).det * B_mat.det := by
      rw [hreidx, hblk, Matrix.det_fromBlocks_zero₁₂]
    calc (N μ).det = (Equiv.Perm.sign σ : ℝ) * ((Equiv.Perm.sign σ : ℝ) * (N μ).det) := by
          rw [← mul_assoc, hsign_sq, one_mul]
      _ = (Equiv.Perm.sign σ : ℝ) * ((A_mat μ).det * B_mat.det) := by rw [← hperm, hdet_blk]
      _ = (Equiv.Perm.sign σ : ℝ) * (A_mat μ).det * B_mat.det := by ring
  let A_slope : Matrix (Fin 4) (Fin 4) ℝ :=
    Matrix.of fun i j => if _h : j.val = 0 then u₀ i else c345 i ⟨j.val - 1, by omega⟩
  have hA1 : (A_mat 1).det - (A_mat 0).det = A_slope.det := by
    have hcol : A_mat 1 = (A_mat 0).updateCol 0 ((fun i => A_mat 0 i 0) + u₀) := by
      ext i j
      have hi : e (Sum.inl i) = ⟨i.val, by omega⟩ := Fin.ext (by simp [e, finSumFinEquiv])
      fin_cases j
      · change M 1 0 0 (e (Sum.inl i)) 0 = M 0 0 0 (e (Sum.inl i)) 0 + u₀ i
        rw [hi, hcol0_lin 1 i, one_mul]
      · change M 1 0 0 (e (Sum.inl i)) 3 = M 0 0 0 (e (Sum.inl i)) 3
        rw [hi]; exact (hcol345 1 0 0 0 i).trans (hcol345 0 0 0 0 i).symm
      · change M 1 0 0 (e (Sum.inl i)) 4 = M 0 0 0 (e (Sum.inl i)) 4
        rw [hi]; exact (hcol345 1 0 0 1 i).trans (hcol345 0 0 0 1 i).symm
      · change M 1 0 0 (e (Sum.inl i)) 5 = M 0 0 0 (e (Sum.inl i)) 5
        rw [hi]; exact (hcol345 1 0 0 2 i).trans (hcol345 0 0 0 2 i).symm
    rw [hcol, Matrix.det_updateCol_add]
    have h0eq : (A_mat 0).updateCol 0 (fun i => A_mat 0 i 0) = A_mat 0 := by
      ext i j; simp only [Matrix.updateCol_apply]; by_cases hj : j = 0 <;> simp [hj]
    have h1eq : (A_mat 0).updateCol 0 u₀ = A_slope := by
      ext i j
      have hi : e (Sum.inl i) = ⟨i.val, by omega⟩ := Fin.ext (by simp [e, finSumFinEquiv])
      fin_cases j
      · simp [A_slope]
      · change M 0 0 0 (e (Sum.inl i)) 3 = c345 i 0; rw [hi]; exact hcol345 0 0 0 0 i
      · change M 0 0 0 (e (Sum.inl i)) 4 = c345 i 1; rw [hi]; exact hcol345 0 0 0 1 i
      · change M 0 0 0 (e (Sum.inl i)) 5 = c345 i 2; rw [hi]; exact hcol345 0 0 0 2 i
    rw [h0eq, h1eq]; ring
  have hsum_ne :
      ((M 1 1 1).det - (M 1 1 0).det - (M 1 0 1).det + (M 1 0 0).det) -
      ((M 0 1 1).det - (M 0 1 0).det - (M 0 0 1).det + (M 0 0 0).det) ≠ 0 := by
    rw [hdiff_ν 1, hdiff_ν 0, hN_det 1, hN_det 0]
    have hfac : (Equiv.Perm.sign σ : ℝ) * (A_mat 1).det * B_mat.det -
        (Equiv.Perm.sign σ : ℝ) * (A_mat 0).det * B_mat.det =
        (Equiv.Perm.sign σ : ℝ) * ((A_mat 1).det - (A_mat 0).det) * B_mat.det := by ring
    rw [hfac, hA1]
    have hsign_ne : (Equiv.Perm.sign σ : ℝ) ≠ 0 := fun h0 => by rw [h0, zero_mul] at hsign_sq; norm_num at hsign_sq
    exact mul_ne_zero (mul_ne_zero hsign_ne hdet4) hdet5
  by_contra hall
  push Not at hall
  have h000 : (M 0 0 0).det = 0 := hall 0 0 0 (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)
  have h001 : (M 0 0 1).det = 0 := hall 0 0 1 (Or.inl rfl) (Or.inl rfl) (Or.inr rfl)
  have h010 : (M 0 1 0).det = 0 := hall 0 1 0 (Or.inl rfl) (Or.inr rfl) (Or.inl rfl)
  have h011 : (M 0 1 1).det = 0 := hall 0 1 1 (Or.inl rfl) (Or.inr rfl) (Or.inr rfl)
  have h100 : (M 1 0 0).det = 0 := hall 1 0 0 (Or.inr rfl) (Or.inl rfl) (Or.inl rfl)
  have h101 : (M 1 0 1).det = 0 := hall 1 0 1 (Or.inr rfl) (Or.inl rfl) (Or.inr rfl)
  have h110 : (M 1 1 0).det = 0 := hall 1 1 0 (Or.inr rfl) (Or.inr rfl) (Or.inl rfl)
  have h111 : (M 1 1 1).det = 0 := hall 1 1 1 (Or.inr rfl) (Or.inr rfl) (Or.inr rfl)
  rw [h000, h001, h010, h011, h100, h101, h110, h111] at hsum_ne
  norm_num at hsum_ne

end

end MinkowskiBilliard.V4
