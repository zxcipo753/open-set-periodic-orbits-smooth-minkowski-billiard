module

public import MinkowskiBilliardLean.V4.SharpOrder4Geom
public import MinkowskiBilliardLean.V4.OrderCriteria

/-!
# Sharpness of the Generic Order-4 Triangular Obstruction (`V4.SharpGenericNorms` & `V4.SharpGenericTables`)

Completes the unified `side : Bool` construction:
- `side = true`: nonempty `C⁵`-open neighborhood of smooth norms `F`, each realizing a positively
  curved table `Ω` and a regular triangular orbit of exact order 4 (`SharpGenericNorms`).
- `side = false`: nonempty `C⁵`-open neighborhood of positively curved tables `Ω`, each realizing
  a smooth reversible strongly convex norm `F` and a regular triangular orbit of exact order 4
  (`SharpGenericTables`).
-/

@[expose] public section

open Set Filter Topology Function Real
open scoped ContDiff

namespace MinkowskiBilliard.V4

open V3 V3.Planar

noncomputable section

/-! ### Part 1: Basic geometric & linear-algebraic helpers -/

private lemma direction_ne_zero (t : ℝ) : direction t ≠ 0 := by
  intro h
  have h0 : Real.cos t = 0 := by simpa [direction] using congrArg (fun x : P => x 0) h
  have h1 : Real.sin t = 0 := by simpa [direction] using congrArg (fun x : P => x 1) h
  have := Real.cos_sq_add_sin_sq t
  rw [h0, h1] at this; norm_num at this

private lemma strongGauge_comp_dir_smooth {h : P → ℝ} (hh : StrongGauge h) :
    ContDiff ℝ ∞ (h ∘ direction) :=
  contDiff_iff_contDiffAt.mpr fun t =>
    (hh.smooth _ (direction_ne_zero t)).comp t direction_smooth.contDiffAt

private lemma strongGauge_dir_pos_lower_bound {h : P → ℝ} (hh : StrongGauge h) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ t : ℝ, c₀ ≤ h (direction t) := by
  have hcont : Continuous (h ∘ direction) := (strongGauge_comp_dir_smooth hh).continuous
  obtain ⟨t₀, _, hmin⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.mpr (by positivity : (0 : ℝ) ≤ 2 * π)) hcont.continuousOn
  refine ⟨h (direction t₀), hh.pos _ (direction_ne_zero t₀), fun t => ?_⟩
  let k : ℤ := ⌊t / (2 * π)⌋
  let t' : ℝ := t - (k : ℝ) * (2 * π)
  have h2pi : (0 : ℝ) < 2 * π := by positivity
  have ht'_mem : t' ∈ Icc (0 : ℝ) (2 * π) := by
    refine ⟨?_, ?_⟩
    · have hk := Int.floor_le (t / (2 * π))
      have h1 : (k : ℝ) * (2 * π) ≤ t := (le_div_iff₀ h2pi).mp hk
      linarith
    · have hk := Int.lt_floor_add_one (t / (2 * π))
      have h1 : t < ((k : ℝ) + 1) * (2 * π) := (div_lt_iff₀ h2pi).mp hk
      linarith
  have hdir_eq : direction t' = direction t := by
    ext c; fin_cases c <;>
      simp [direction, t', Real.cos_sub_int_mul_two_pi, Real.sin_sub_int_mul_two_pi]
  rw [← hdir_eq]
  exact hmin ht'_mem

private lemma binary_power_matrix_bijective {n : ℕ} (idx : Fin (n + 1) → Idx)
    (hinj : Function.Injective idx)
    {w : Idx → ℝ} (hw : ∀ k : Fin (n + 1), w (idx k) ≠ 0)
    {L : Idx → ℝ × ℝ}
    (hsep : ∀ i k : Idx, i ≠ k → (L i).1 * (L k).2 - (L i).2 * (L k).1 ≠ 0) :
    let M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
      Matrix.of fun m k => w (idx k) * ((L (idx k)).1 + (m.val : ℝ) * (L (idx k)).2) ^ n
    M.det ≠ 0 ∧ Function.Bijective (Matrix.mulVecLin M) := by
  intro M
  have hnz : ∀ i : Idx, (L i).1 ≠ 0 ∨ (L i).2 ≠ 0 := by
    intro i
    have hki : i ≠ (i.1, !i.2) := by
      intro h; have := congrArg Prod.snd h; cases i.2 <;> simp at this
    have hdet := hsep i (i.1, !i.2) hki
    by_contra h; push Not at h
    rw [h.1, h.2] at hdet; simp at hdet
  have hmul_inj : Function.Injective (Matrix.mulVecLin M) := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro v hv
    let S : Finset Idx := Finset.univ.image idx
    have hcard : S.card ≤ n + 1 := by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]
    have hli := binary_powers_linearIndependent (n := n) hcard
      (α := fun i => (L i).1) (β := fun i => (L i).2)
      (fun i _ => hnz i) (fun i _ j _ hne => hsep i j hne)
    let e : Fin (n + 1) ≃ S := Equiv.ofBijective
      (fun k => ⟨idx k, Finset.mem_image_of_mem _ (Finset.mem_univ k)⟩)
      ⟨fun a b h => hinj (congrArg Subtype.val h),
       fun ⟨x, hx⟩ => by
         obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hx
         exact ⟨k, rfl⟩⟩
    have hsum0 : ∑ s : S, (w s.1 * v (e.symm s)) •
        (fun m : Fin (n + 1) => ((L s.1).1 + (m.val : ℝ) * (L s.1).2) ^ n) = 0 := by
      funext m
      have hm : (Matrix.mulVecLin M v) m = 0 := congrFun hv m
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, M, Matrix.of_apply] at hm
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      rw [← Equiv.sum_comp e, ← hm]
      apply Finset.sum_congr rfl; intro k _
      have hek : (e k).1 = idx k := rfl
      rw [Equiv.symm_apply_apply, hek]; ring
    have hcoeff := Fintype.linearIndependent_iff.mp hli (fun s => w s.1 * v (e.symm s)) hsum0
    funext k
    have hk := hcoeff (e k)
    have hek : (e k).1 = idx k := rfl
    rw [Equiv.symm_apply_apply, hek] at hk
    exact (mul_eq_zero.mp hk).resolve_left (hw k)
  have hbij : Function.Bijective (Matrix.mulVecLin M) :=
    ⟨hmul_inj, LinearMap.injective_iff_surjective.mp hmul_inj⟩
  have hdet : M.det ≠ 0 := by
    intro h0
    obtain ⟨v, hv, hMv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
    exact hv (hmul_inj (by simpa [Matrix.mulVecLin_apply] using hMv))
  exact ⟨hdet, hbij⟩

private lemma exists_cle_left_inv {L : (Fin 9 → ℝ) →L[ℝ] (Fin 9 → ℝ)}
    (hdet : (Matrix.of fun i j : Fin 9 => L (Pi.single j 1) i).det ≠ 0) :
    ∃ A : (Fin 9 → ℝ) ≃L[ℝ] (Fin 9 → ℝ),
      (A : (Fin 9 → ℝ) →L[ℝ] (Fin 9 → ℝ)).comp L = ContinuousLinearMap.id ℝ (Fin 9 → ℝ) := by
  let M : Matrix (Fin 9) (Fin 9) ℝ := Matrix.of fun i j => L (Pi.single j 1) i
  have hL_eq : ∀ v : Fin 9 → ℝ, L v = Matrix.mulVecLin M v := by
    intro v
    have hv : v = ∑ j : Fin 9, v j • Pi.single j (1 : ℝ) := by
      ext i; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hv]
    rw [map_sum]
    ext i
    simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul,
      Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, M, Matrix.of_apply]
    apply Finset.sum_congr rfl; intro j _; ring
  have hunit : IsUnit M.det := isUnit_iff_ne_zero.mpr hdet
  let e : (Fin 9 → ℝ) ≃ₗ[ℝ] (Fin 9 → ℝ) :=
    { toLinearMap := Matrix.mulVecLin M⁻¹
      invFun := Matrix.mulVecLin M
      left_inv := fun v => by
        simp [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M hunit]
      right_inv := fun v => by
        simp [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M hunit] }
  refine ⟨e.toContinuousLinearEquiv, ContinuousLinearMap.ext fun v => ?_⟩
  change Matrix.mulVecLin M⁻¹ (L v) = v
  rw [hL_eq v]
  simp [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M hunit]

/-! ### Part 2: Exact dependence of `buildData` and `F_map` on high jets -/

private lemma R3_congr_d {X : Idx → P} {b : Axis} {d₁ d₂ : Jet5} {x1 : Six}
    (hd : ∀ i : Idx, ∀ k : Fin 5, k.val < 3 → d₁ i k = d₂ i k) :
    R3 X b d₁ x1 = R3 X b d₂ x1 := by
  have h0 (i : Idx) : d₁ i 0 = d₂ i 0 := hd i 0 (by decide)
  have h1 (i : Idx) : d₁ i 1 = d₂ i 1 := hd i 1 (by decide)
  have h2 (i : Idx) : d₁ i 2 = d₂ i 2 := hd i 2 (by decide)
  unfold R3 γ1 Tvec
  simp only [h0, h1, h2]

private lemma R4_congr_d {X : Idx → P} {b : Axis} {d₁ d₂ : Jet5} {x1 x2 : Six}
    (hd : ∀ i : Idx, ∀ k : Fin 5, k.val < 4 → d₁ i k = d₂ i k) :
    R4 X b d₁ x1 x2 = R4 X b d₂ x1 x2 := by
  have h0 (i : Idx) : d₁ i 0 = d₂ i 0 := hd i 0 (by decide)
  have h1 (i : Idx) : d₁ i 1 = d₂ i 1 := hd i 1 (by decide)
  have h2 (i : Idx) : d₁ i 2 = d₂ i 2 := hd i 2 (by decide)
  have h3 (i : Idx) : d₁ i 3 = d₂ i 3 := hd i 3 (by decide)
  unfold R4 γ4Red γ3 γ2 γ1 Tvec
  simp only [h0, h1, h2, h3]

private lemma rhs2_congr_d {X : Idx → P} {b : Axis} {d₁ d₂ : Jet5} {x1 : Six}
    (hd : ∀ i : Idx, ∀ k : Fin 5, k.val < 3 → d₁ i k = d₂ i k) :
    rhs2 X b d₁ x1 = rhs2 X b d₂ x1 := by
  have h0 (i : Idx) : d₁ i 0 = d₂ i 0 := hd i 0 (by decide)
  have h1 (i : Idx) : d₁ i 1 = d₂ i 1 := hd i 1 (by decide)
  have h2 (i : Idx) : d₁ i 2 = d₂ i 2 := hd i 2 (by decide)
  funext i; unfold rhs2 γ1 Tvec; simp only [h0, h1, h2]

private lemma buildData_low_eq (side : Bool) {J₁ J₂ : Jet5Ang} {u₁ u₂ : Fin 9 → ℝ}
    (hJ : ∀ j : Fin 3, ∀ k : Fin 5, k.val < 4 → J₁ j k = J₂ j k)
    (hu : ∀ m : Fin 9, m.val < 6 → u₁ m = u₂ m) :
    let B₁ := buildData side J₁ u₁
    let B₂ := buildData side J₂ u₂
    B₁.θ = B₂.θ ∧ B₁.α_f = B₂.α_f ∧ B₁.q_g = B₂.q_g ∧ B₁.w_f = B₂.w_f ∧
    B₁.X = B₂.X ∧ B₁.ang = B₂.ang ∧ B₁.ev = B₂.ev ∧ B₁.dv = B₂.dv ∧
    (∀ i : Idx, ∀ k : Fin 5, k.val < 3 → B₁.d i k = B₂.d i k) := by
  intro B₁ B₂
  have hθ : B₁.θ = B₂.θ := funext fun j => hu ⟨j.val, by omega⟩ (by simp; omega)
  have hqg : B₁.q_g = B₂.q_g := funext fun j => by
    simp only [B₁, B₂, buildData, hJ j 0 (by decide), hJ j 1 (by decide),
      show u₁ ⟨j.val, by omega⟩ = u₂ ⟨j.val, by omega⟩ from hu ⟨j.val, by omega⟩ (by simp; omega)]
  have hαf : B₁.α_f = B₂.α_f := funext fun j => by
    have h1 := congrFun hqg (j - 1)
    have h2 := congrFun hqg (j + 1)
    have h3 := congrFun hqg j
    simp only [B₁, B₂, buildData] at h1 h2 h3 ⊢
    rw [h1, h2, h3]
  have hwf : B₁.w_f = B₂.w_f := by
    have hu_eq (j : Fin 3) : u₁ ⟨j.val, by omega⟩ = u₂ ⟨j.val, by omega⟩ := hu ⟨j.val, by omega⟩ (by dsimp; omega)
    have h0 : u₁ ⟨(0 : Fin 3).val, by omega⟩ = u₂ ⟨(0 : Fin 3).val, by omega⟩ := hu_eq 0
    have h1 : u₁ ⟨(1 : Fin 3).val, by omega⟩ = u₂ ⟨(1 : Fin 3).val, by omega⟩ := hu_eq 1
    have h2 : u₁ ⟨(2 : Fin 3).val, by omega⟩ = u₂ ⟨(2 : Fin 3).val, by omega⟩ := hu_eq 2
    simp only [B₁, B₂, buildData, h0, h1, h2]
  have hX : B₁.X = B₂.X := funext fun i => by
    change (if i.2 = side then B₁.q_g i.1 else B₁.w_f i.1) = (if i.2 = side then B₂.q_g i.1 else B₂.w_f i.1)
    rw [hqg, hwf]
  have hang : B₁.ang = B₂.ang := funext fun i => by
    change (if i.2 = side then B₁.θ i.1 else B₁.α_f i.1) = (if i.2 = side then B₂.θ i.1 else B₂.α_f i.1)
    rw [hθ, hαf]
  have hdg_low : ∀ (j : Fin 3) (k : Fin 5), k.val < 3 →
      graphJet5OfSupport (b₀ (j, side)) (B₁.θ j) (fun m => if h : m.val < 5 then J₁ j ⟨m.val, h⟩ else 0) k =
      graphJet5OfSupport (b₀ (j, side)) (B₂.θ j) (fun m => if h : m.val < 5 then J₂ j ⟨m.val, h⟩ else 0) k := by
    intro j k hk
    have ht : B₁.θ j = B₂.θ j := congrFun hθ j
    have hj0 := hJ j 0 (by decide)
    have hj1 := hJ j 1 (by decide)
    have hj2 := hJ j 2 (by decide)
    have hj3 := hJ j 3 (by decide)
    match k with
    | 0 => simp [graphJet5OfSupport, ht]
    | 1 => simp [graphJet5OfSupport, ht, hj0, hj2]
    | 2 => simp [graphJet5OfSupport, ht, hj0, hj1, hj2, hj3]
    | 3 => simp at hk
    | 4 => simp at hk
  have hd_low : ∀ (i : Idx) (k : Fin 5), k.val < 3 → B₁.d i k = B₂.d i k := by
    intro ⟨j, m⟩ k hk
    by_cases hm : m = side
    · subst hm
      have h1 : B₁.d (j, m) k = graphJet5OfSupport (b₀ (j, m)) (B₁.θ j)
          (fun r => if h : r.val < 5 then J₁ j ⟨r.val, h⟩ else 0) k := by simp [B₁, buildData]
      have h2 : B₂.d (j, m) k = graphJet5OfSupport (b₀ (j, m)) (B₂.θ j)
          (fun r => if h : r.val < 5 then J₂ j ⟨r.val, h⟩ else 0) k := by simp [B₂, buildData]
      rw [h1, h2]; exact hdg_low j k hk
    · have hm' : m = !side := by cases side <;> cases m <;> simp_all
      subst hm'
      have hne : (!side) ≠ side := by cases side <;> decide
      match k with
      | 0 =>
        have ha : B₁.ang (j, !side) = B₂.ang (j, !side) := congrFun hang (j, !side)
        simp only [B₁, B₂, buildData, hne, ↓reduceIte, Matrix.cons_val_zero] at ha ⊢
        rw [ha]
      | 1 =>
        have hnc : normalCoeff B₁.X b₀ = normalCoeff B₂.X b₀ := by rw [hX]
        have hev0 : eEdge b₀ (fun i _ => axisSin (b₀ i) (B₁.ang i) / axisCos (b₀ i) (B₁.ang i)) =
            eEdge b₀ (fun i _ => axisSin (b₀ i) (B₂.ang i) / axisCos (b₀ i) (B₂.ang i)) := by rw [hang]
        have hdg1 : (fun r => normalCoeff B₁.X b₀ (r, side) *
            graphJet5OfSupport (b₀ (r, side)) (B₁.θ r)
              (fun t => if h : t.val < 5 then J₁ r ⟨t.val, h⟩ else 0) 1) =
            (fun r => normalCoeff B₂.X b₀ (r, side) *
            graphJet5OfSupport (b₀ (r, side)) (B₂.θ r)
              (fun t => if h : t.val < 5 then J₂ r ⟨t.val, h⟩ else 0) 1) := by
          funext r; rw [hnc, hdg_low r 1 (by decide)]
        have h1 : B₁.d (j, !side) 1 = dvFree side
            (fun r => normalCoeff B₁.X b₀ (r, side) *
              graphJet5OfSupport (b₀ (r, side)) (B₁.θ r)
                (fun t => if h : t.val < 5 then J₁ r ⟨t.val, h⟩ else 0) 1)
            (eEdge b₀ (fun i _ => axisSin (b₀ i) (B₁.ang i) / axisCos (b₀ i) (B₁.ang i))) j /
            normalCoeff B₁.X b₀ (j, !side) := by simp [B₁, buildData, hne]
        have h2 : B₂.d (j, !side) 1 = dvFree side
            (fun r => normalCoeff B₂.X b₀ (r, side) *
              graphJet5OfSupport (b₀ (r, side)) (B₂.θ r)
                (fun t => if h : t.val < 5 then J₂ r ⟨t.val, h⟩ else 0) 1)
            (eEdge b₀ (fun i _ => axisSin (b₀ i) (B₂.ang i) / axisCos (b₀ i) (B₂.ang i))) j /
            normalCoeff B₂.X b₀ (j, !side) := by simp [B₂, buildData, hne]
        rw [h1, h2, hdg1, hnc, hev0]
      | 2 =>
        simp only [B₁, B₂, buildData, hne, ↓reduceIte, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
        exact hu ⟨j.val + 3, by omega⟩ (by simp; omega)
      | 3 => simp at hk
      | 4 => simp at hk
  have hev : B₁.ev = B₂.ev := by
    funext i
    change sign i * inner ℝ (velocity (b₀ i) (B₁.d i 0)) (velocity (b₀ (forward i)) (B₁.d (forward i) 0)) =
      sign i * inner ℝ (velocity (b₀ i) (B₂.d i 0)) (velocity (b₀ (forward i)) (B₂.d (forward i) 0))
    rw [hd_low i 0 (by decide), hd_low (forward i) 0 (by decide)]
  have hdv : B₁.dv = B₂.dv := by
    funext i
    change normalCoeff B₁.X b₀ i * B₁.d i 1 = normalCoeff B₂.X b₀ i * B₂.d i 1
    rw [hX, hd_low i 1 (by decide)]
  exact ⟨hθ, hαf, hqg, hwf, hX, hang, hev, hdv, hd_low⟩

private lemma buildData_veryLow_eq (side : Bool) {J₁ J₂ : Jet5Ang} {u₁ u₂ : Fin 9 → ℝ}
    (hJ : ∀ j : Fin 3, ∀ k : Fin 5, k.val < 3 → J₁ j k = J₂ j k)
    (hu : ∀ m : Fin 9, m.val < 3 → u₁ m = u₂ m) :
    let B₁ := buildData side J₁ u₁
    let B₂ := buildData side J₂ u₂
    B₁.θ = B₂.θ ∧ B₁.X = B₂.X ∧ B₁.ang = B₂.ang ∧ B₁.ev = B₂.ev ∧ B₁.dv = B₂.dv ∧
    (∀ i : Idx, ∀ k : Fin 5, k.val < 2 → B₁.d i k = B₂.d i k) := by
  intro B₁ B₂
  have hθ : B₁.θ = B₂.θ := funext fun j => hu ⟨j.val, by omega⟩ (by simp)
  have hqg : B₁.q_g = B₂.q_g := funext fun j => by
    simp only [B₁, B₂, buildData, hJ j 0 (by decide), hJ j 1 (by decide),
      show u₁ ⟨j.val, by omega⟩ = u₂ ⟨j.val, by omega⟩ from hu ⟨j.val, by omega⟩ (by simp)]
  have hαf : B₁.α_f = B₂.α_f := funext fun j => by
    have h1 := congrFun hqg (j - 1)
    have h2 := congrFun hqg (j + 1)
    have h3 := congrFun hqg j
    simp only [B₁, B₂, buildData] at h1 h2 h3 ⊢
    rw [h1, h2, h3]
  have hwf : B₁.w_f = B₂.w_f := by
    have hu_eq (j : Fin 3) : u₁ ⟨j.val, by omega⟩ = u₂ ⟨j.val, by omega⟩ := hu ⟨j.val, by omega⟩ (by simp)
    have h0 : u₁ ⟨(0 : Fin 3).val, by omega⟩ = u₂ ⟨(0 : Fin 3).val, by omega⟩ := hu_eq 0
    have h1 : u₁ ⟨(1 : Fin 3).val, by omega⟩ = u₂ ⟨(1 : Fin 3).val, by omega⟩ := hu_eq 1
    have h2 : u₁ ⟨(2 : Fin 3).val, by omega⟩ = u₂ ⟨(2 : Fin 3).val, by omega⟩ := hu_eq 2
    simp only [B₁, B₂, buildData, h0, h1, h2]
  have hX : B₁.X = B₂.X := funext fun i => by
    change (if i.2 = side then B₁.q_g i.1 else B₁.w_f i.1) = (if i.2 = side then B₂.q_g i.1 else B₂.w_f i.1)
    rw [hqg, hwf]
  have hang : B₁.ang = B₂.ang := funext fun i => by
    change (if i.2 = side then B₁.θ i.1 else B₁.α_f i.1) = (if i.2 = side then B₂.θ i.1 else B₂.α_f i.1)
    rw [hθ, hαf]
  have hdg_low : ∀ (j : Fin 3) (k : Fin 5), k.val < 2 →
      graphJet5OfSupport (b₀ (j, side)) (B₁.θ j) (fun m => if h : m.val < 5 then J₁ j ⟨m.val, h⟩ else 0) k =
      graphJet5OfSupport (b₀ (j, side)) (B₂.θ j) (fun m => if h : m.val < 5 then J₂ j ⟨m.val, h⟩ else 0) k := by
    intro j k hk
    have ht : B₁.θ j = B₂.θ j := congrFun hθ j
    match k with
    | 0 => simp [graphJet5OfSupport, ht]
    | 1 => simp [graphJet5OfSupport, ht, hJ j 0 (by decide), hJ j 2 (by decide)]
    | 2 => simp at hk
    | 3 => simp at hk
    | 4 => simp at hk
  have hd_low : ∀ (i : Idx) (k : Fin 5), k.val < 2 → B₁.d i k = B₂.d i k := by
    intro ⟨j, m⟩ k hk
    by_cases hm : m = side
    · subst hm
      have h1 : B₁.d (j, m) k = graphJet5OfSupport (b₀ (j, m)) (B₁.θ j)
          (fun r => if h : r.val < 5 then J₁ j ⟨r.val, h⟩ else 0) k := by simp [B₁, buildData]
      have h2 : B₂.d (j, m) k = graphJet5OfSupport (b₀ (j, m)) (B₂.θ j)
          (fun r => if h : r.val < 5 then J₂ j ⟨r.val, h⟩ else 0) k := by simp [B₂, buildData]
      rw [h1, h2]; exact hdg_low j k hk
    · have hm' : m = !side := by cases side <;> cases m <;> simp_all
      subst hm'
      have hne : (!side) ≠ side := by cases side <;> decide
      match k with
      | 0 =>
        have ha : B₁.ang (j, !side) = B₂.ang (j, !side) := congrFun hang (j, !side)
        simp only [B₁, B₂, buildData, hne, ↓reduceIte, Matrix.cons_val_zero] at ha ⊢
        rw [ha]
      | 1 =>
        have hnc : normalCoeff B₁.X b₀ = normalCoeff B₂.X b₀ := by rw [hX]
        have hev0 : eEdge b₀ (fun i _ => axisSin (b₀ i) (B₁.ang i) / axisCos (b₀ i) (B₁.ang i)) =
            eEdge b₀ (fun i _ => axisSin (b₀ i) (B₂.ang i) / axisCos (b₀ i) (B₂.ang i)) := by rw [hang]
        have hdg1 : (fun r => normalCoeff B₁.X b₀ (r, side) *
            graphJet5OfSupport (b₀ (r, side)) (B₁.θ r)
              (fun t => if h : t.val < 5 then J₁ r ⟨t.val, h⟩ else 0) 1) =
            (fun r => normalCoeff B₂.X b₀ (r, side) *
            graphJet5OfSupport (b₀ (r, side)) (B₂.θ r)
              (fun t => if h : t.val < 5 then J₂ r ⟨t.val, h⟩ else 0) 1) := by
          funext r; rw [hnc, hdg_low r 1 (by decide)]
        have h1 : B₁.d (j, !side) 1 = dvFree side
            (fun r => normalCoeff B₁.X b₀ (r, side) *
              graphJet5OfSupport (b₀ (r, side)) (B₁.θ r)
                (fun t => if h : t.val < 5 then J₁ r ⟨t.val, h⟩ else 0) 1)
            (eEdge b₀ (fun i _ => axisSin (b₀ i) (B₁.ang i) / axisCos (b₀ i) (B₁.ang i))) j /
            normalCoeff B₁.X b₀ (j, !side) := by simp [B₁, buildData, hne]
        have h2 : B₂.d (j, !side) 1 = dvFree side
            (fun r => normalCoeff B₂.X b₀ (r, side) *
              graphJet5OfSupport (b₀ (r, side)) (B₂.θ r)
                (fun t => if h : t.val < 5 then J₂ r ⟨t.val, h⟩ else 0) 1)
            (eEdge b₀ (fun i _ => axisSin (b₀ i) (B₂.ang i) / axisCos (b₀ i) (B₂.ang i))) j /
            normalCoeff B₂.X b₀ (j, !side) := by simp [B₂, buildData, hne]
        rw [h1, h2, hdg1, hnc, hev0]
      | 2 => simp at hk
      | 3 => simp at hk
      | 4 => simp at hk
  have hev : B₁.ev = B₂.ev := by
    funext i
    change sign i * inner ℝ (velocity (b₀ i) (B₁.d i 0)) (velocity (b₀ (forward i)) (B₁.d (forward i) 0)) =
      sign i * inner ℝ (velocity (b₀ i) (B₂.d i 0)) (velocity (b₀ (forward i)) (B₂.d (forward i) 0))
    rw [hd_low i 0 (by decide), hd_low (forward i) 0 (by decide)]
  have hdv : B₁.dv = B₂.dv := by
    funext i
    change normalCoeff B₁.X b₀ i * B₁.d i 1 = normalCoeff B₂.X b₀ i * B₂.d i 1
    rw [hX, hd_low i 1 (by decide)]
  exact ⟨hθ, hX, hang, hev, hdv, hd_low⟩

private lemma F_map_lt4_indep (side : Bool) {J₁ J₂ : Jet5Ang} {u₁ u₂ : Fin 9 → ℝ}
    (hJ : ∀ j : Fin 3, ∀ k : Fin 5, k.val < 4 → J₁ j k = J₂ j k)
    (hu : ∀ m : Fin 9, m.val < 6 → u₁ m = u₂ m)
    {i : Fin 9} (hi : i.val < 4) :
    F_map side (J₁, u₁) i = F_map side (J₂, u₂) i := by
  rcases buildData_low_eq side hJ hu with ⟨_, _, _, _, hX, _, hev, hdv, hd⟩
  simp only [F_map, hi, ↓reduceDIte]
  rw [hX, hev, hdv]
  exact R3_congr_d hd

private lemma sum_idx_split (side : Bool) (f : Idx → ℝ) :
    ∑ i : Idx, f i = (∑ j : Fin 3, f (j, side)) + (∑ j : Fin 3, f (j, !side)) := by
  rw [Fintype.sum_prod_type]
  cases side
  · simp [Finset.sum_add_distrib, add_comm]
  · simp [Finset.sum_add_distrib]

/-- Exact linear decomposition of `F_map side (J, u) i` for `i < 4` (`R3`) in `(J · 3, u 3..5)`. -/
private lemma F_map_lt4_decomp (side : Bool) (J : Jet5Ang) (u : Fin 9 → ℝ)
    {i : Fin 9} (hi : i.val < 4) :
    let B := buildData side J u
    let J0 : Jet5Ang := fun j k => if k.val < 3 then J j k else 0
    let u0 : Fin 9 → ℝ := fun m => if m.val < 3 then u m else 0
    let x1 := linFormVec B.dv B.ev (rayVal i.val)
    F_map side (J, u) i =
      (∑ j : Fin 3, normalCoeff B.X b₀ (j, side) *
          (axisSign (b₀ (j, side)) * J j 3 /
            (axisCos (b₀ (j, side)) (B.θ j) ^ 4 * (J j 0 + J j 2) ^ 3)) * x1 (j, side) ^ 3) +
      (∑ j : Fin 3, normalCoeff B.X b₀ (j, !side) * u ⟨j.val + 3, by omega⟩ * x1 (j, !side) ^ 3) +
      F_map side (J0, u0) i := by
  intro B J0 u0 x1
  rcases buildData_veryLow_eq side (J₁ := J) (J₂ := J0) (u₁ := u) (u₂ := u0)
    (fun j k hk => by simp [J0, hk]) (fun m hm => by simp [u0, hm]) with
    ⟨hθ, hX, _, hev, hdv, hd_low⟩
  let B0 := buildData side J0 u0
  simp only [F_map, hi, ↓reduceDIte]
  rw [R3_split B.X b₀ B.d x1, R3_split B0.X b₀ B0.d (linFormVec B0.dv B0.ev (rayVal i.val))]
  have hrest : R3 B.X b₀ (zeroJet 2 B.d) x1 =
      R3 B0.X b₀ (zeroJet 2 B0.d) (linFormVec B0.dv B0.ev (rayVal i.val)) := by
    rw [← hX, ← hev, ← hdv]
    apply R3_congr_d
    intro idx k hk
    match k with
    | 0 => simpa [zeroJet] using hd_low idx 0 (by decide)
    | 1 => simpa [zeroJet] using hd_low idx 1 (by decide)
    | 2 => simp [zeroJet]
    | 3 => simp at hk
    | 4 => simp at hk
  have hX' : B.X = B0.X := hX
  have hev' : B.ev = B0.ev := hev
  have hdv' : B.dv = B0.dv := hdv
  rw [hrest, ← hX', ← hev', ← hdv']
  have hd_g (j : Fin 3) : B.d (j, side) 2 - B0.d (j, side) 2 =
      axisSign (b₀ (j, side)) * J j 3 / (axisCos (b₀ (j, side)) (B.θ j) ^ 4 * (J j 0 + J j 2) ^ 3) := by
    have ht : B.θ j = B0.θ j := congrFun hθ j
    have h1 : B.d (j, side) 2 = graphJet5OfSupport (b₀ (j, side)) (B.θ j)
        (fun r => if h : r.val < 5 then J j ⟨r.val, h⟩ else 0) 2 := by simp [B, buildData]
    have h2 : B0.d (j, side) 2 = graphJet5OfSupport (b₀ (j, side)) (B.θ j)
        (fun r => if h : r.val < 5 then J0 j ⟨r.val, h⟩ else 0) 2 := by simp [B0, buildData, ht]
    rw [h1, h2]
    simp [graphJet5OfSupport, J0]
    ring
  have hd_f (j : Fin 3) : B.d (j, !side) 2 = u ⟨j.val + 3, by omega⟩ ∧ B0.d (j, !side) 2 = 0 := by
    have hne : (!side) ≠ side := by cases side <;> decide
    constructor
    · simp [B, buildData, hne]
    · simp [B0, buildData, hne, u0]
  rw [sum_idx_split side (fun k => normalCoeff B.X b₀ k * B.d k 2 * x1 k ^ 3),
      sum_idx_split side (fun k => normalCoeff B.X b₀ k * B0.d k 2 * x1 k ^ 3)]
  have hsum_g : ∑ j : Fin 3, normalCoeff B.X b₀ (j, side) * B.d (j, side) 2 * x1 (j, side) ^ 3 =
      (∑ j : Fin 3, normalCoeff B.X b₀ (j, side) *
        (axisSign (b₀ (j, side)) * J j 3 / (axisCos (b₀ (j, side)) (B.θ j) ^ 4 * (J j 0 + J j 2) ^ 3)) *
        x1 (j, side) ^ 3) +
      ∑ j : Fin 3, normalCoeff B.X b₀ (j, side) * B0.d (j, side) 2 * x1 (j, side) ^ 3 := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro j _
    have := hd_g j; linear_combination normalCoeff B.X b₀ (j, side) * x1 (j, side) ^ 3 * this
  have hsum_f : ∑ j : Fin 3, normalCoeff B.X b₀ (j, !side) * B0.d (j, !side) 2 * x1 (j, !side) ^ 3 = 0 :=
    Finset.sum_eq_zero fun j _ => by rw [(hd_f j).2]; ring
  have hsum_f' : ∑ j : Fin 3, normalCoeff B.X b₀ (j, !side) * B.d (j, !side) 2 * x1 (j, !side) ^ 3 =
      ∑ j : Fin 3, normalCoeff B.X b₀ (j, !side) * u ⟨j.val + 3, by omega⟩ * x1 (j, !side) ^ 3 :=
    Finset.sum_congr rfl fun j _ => by rw [(hd_f j).1]
  rw [hsum_g, hsum_f, hsum_f']; ring

/-- Exact linear decomposition of `F_map side (J, u) i` for `i ≥ 4` (`R4`) in `(J · 4, u 6..8)`. -/
private lemma F_map_ge4_decomp (side : Bool) (J : Jet5Ang) (u : Fin 9 → ℝ)
    {i : Fin 9} (hi : ¬ i.val < 4) :
    let B := buildData side J u
    let J0 : Jet5Ang := fun j k => if k.val < 4 then J j k else 0
    let u0 : Fin 9 → ℝ := fun m => if m.val < 6 then u m else 0
    let x1 := linFormVec B.dv B.ev (rayVal (i.val - 4))
    F_map side (J, u) i =
      (∑ j : Fin 3, normalCoeff B.X b₀ (j, side) *
          (J j 4 / (axisCos (b₀ (j, side)) (B.θ j) ^ 5 * (J j 0 + J j 2) ^ 4)) * x1 (j, side) ^ 4) +
      (∑ j : Fin 3, normalCoeff B.X b₀ (j, !side) * u ⟨j.val + 6, by omega⟩ * x1 (j, !side) ^ 4) +
      F_map side (J0, u0) i := by
  intro B J0 u0 x1
  rcases buildData_low_eq side (J₁ := J) (J₂ := J0) (u₁ := u) (u₂ := u0)
    (fun j k hk => by simp [J0, hk]) (fun m hm => by simp [u0, hm]) with
    ⟨hθ, _, _, _, hX, _, hev, hdv, hd_low⟩
  let B0 := buildData side J0 u0
  simp only [F_map, hi, ↓reduceDIte]
  have hx1_eq : linFormVec B0.dv B0.ev (rayVal (i.val - 4)) = x1 := by rw [← hdv, ← hev]
  have hx2_eq : solveBlock4 B0.dv B0.ev (-rhs2 B0.X b₀ B0.d x1) =
      solveBlock4 B.dv B.ev (-rhs2 B.X b₀ B.d x1) := by
    rw [← hdv, ← hev, ← hX]
    congr 2; exact (rhs2_congr_d hd_low).symm
  rw [hx1_eq, hx2_eq]
  set x2 := solveBlock4 B.dv B.ev (-rhs2 B.X b₀ B.d x1)
  rw [R4_split B.X b₀ B.d x1 x2, R4_split B0.X b₀ B0.d x1 x2]
  have hrest : R4 B.X b₀ (zeroJet 3 B.d) x1 x2 = R4 B0.X b₀ (zeroJet 3 B0.d) x1 x2 := by
    rw [← hX]
    apply R4_congr_d
    intro idx k hk
    match k with
    | 0 => simpa [zeroJet] using hd_low idx 0 (by decide)
    | 1 => simpa [zeroJet] using hd_low idx 1 (by decide)
    | 2 => simpa [zeroJet] using hd_low idx 2 (by decide)
    | 3 => simp [zeroJet]
    | 4 => simp at hk
  have hX' : B.X = B0.X := hX
  rw [hrest, ← hX']
  have hd_g (j : Fin 3) : B.d (j, side) 3 - B0.d (j, side) 3 =
      J j 4 / (axisCos (b₀ (j, side)) (B.θ j) ^ 5 * (J j 0 + J j 2) ^ 4) := by
    have ht : B.θ j = B0.θ j := congrFun hθ j
    have h1 : B.d (j, side) 3 = graphJet5OfSupport (b₀ (j, side)) (B.θ j)
        (fun r => if h : r.val < 5 then J j ⟨r.val, h⟩ else 0) 3 := by simp [B, buildData]
    have h2 : B0.d (j, side) 3 = graphJet5OfSupport (b₀ (j, side)) (B.θ j)
        (fun r => if h : r.val < 5 then J0 j ⟨r.val, h⟩ else 0) 3 := by simp [B0, buildData, ht]
    rw [h1, h2]
    simp [graphJet5OfSupport, J0]
    ring
  have hd_f (j : Fin 3) : B.d (j, !side) 3 = u ⟨j.val + 6, by omega⟩ ∧ B0.d (j, !side) 3 = 0 := by
    have hne : (!side) ≠ side := by cases side <;> decide
    constructor
    · simp [B, buildData, hne]
    · simp [B0, buildData, hne, u0]
  rw [sum_idx_split side (fun k => normalCoeff B.X b₀ k * B.d k 3 * x1 k ^ 4),
      sum_idx_split side (fun k => normalCoeff B.X b₀ k * B0.d k 3 * x1 k ^ 4)]
  have hsum_g : ∑ j : Fin 3, normalCoeff B.X b₀ (j, side) * B.d (j, side) 3 * x1 (j, side) ^ 4 =
      (∑ j : Fin 3, normalCoeff B.X b₀ (j, side) *
        (J j 4 / (axisCos (b₀ (j, side)) (B.θ j) ^ 5 * (J j 0 + J j 2) ^ 4)) * x1 (j, side) ^ 4) +
      ∑ j : Fin 3, normalCoeff B.X b₀ (j, side) * B0.d (j, side) 3 * x1 (j, side) ^ 4 := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro j _
    have := hd_g j; linear_combination normalCoeff B.X b₀ (j, side) * x1 (j, side) ^ 4 * this
  have hsum_f : ∑ j : Fin 3, normalCoeff B.X b₀ (j, !side) * B0.d (j, !side) 3 * x1 (j, !side) ^ 4 = 0 :=
    Finset.sum_eq_zero fun j _ => by rw [(hd_f j).2]; ring
  have hsum_f' : ∑ j : Fin 3, normalCoeff B.X b₀ (j, !side) * B.d (j, !side) 3 * x1 (j, !side) ^ 4 =
      ∑ j : Fin 3, normalCoeff B.X b₀ (j, !side) * u ⟨j.val + 6, by omega⟩ * x1 (j, !side) ^ 4 :=
    Finset.sum_congr rfl fun j _ => by rw [(hd_f j).1]
  rw [hsum_g, hsum_f, hsum_f']; ring

/-! ### Part 3: Directional derivative helpers for `F_map` at base points -/

private lemma axisCos_givenAng₀_ne (side : Bool) (j : Fin 3) :
    axisCos (b₀ (j, side)) (givenAng₀ side j) ≠ 0 := by
  cases side <;> fin_cases j <;>
    simp [b₀, axisCos, givenAng₀, cos_ψ₀.1, cos_ψ₀.2.1, cos_ψ₀.2.2,
      sin_φ₀.1, sin_φ₀.2.1, sin_φ₀.2.2]

private lemma axisSign_b₀_ne (i : Idx) : axisSign (b₀ i) ≠ 0 := by
  dsimp only [axisSign]; split_ifs <;> norm_num

private lemma r0_base_ne {η : ℝ} (hη0 : 0 < η) (j : Fin 3) :
    1 + ![0, η, 3 * η] j ≠ 0 := by
  fin_cases j <;> simp <;> linarith

private lemma linFormVec_rayVal (dv ev : Six) (m : ℕ) (i : Idx) :
    linFormVec dv ev (rayVal m) i = (linForm dv ev i).1 + (m : ℝ) * (linForm dv ev i).2 := by
  simp [linFormVec, rayVal]; ring

private def sJ (a : Fin 3) (k : Fin 5) : Jet5Ang := fun j m => if j = a ∧ m = k then 1 else 0

private lemma deriv_F_map_eq (side : Bool) {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1 / 4)
    (j3 j4 d3 d4 : Fin 3 → ℝ) (v : Jet5Ang × (Fin 9 → ℝ)) (i : Fin 9) :
    let p := (baseJ η j3 j4, baseU side d3 d4)
    fderiv ℝ (F_map side) p v i = deriv (fun t : ℝ => F_map side (p + t • v) i) 0 := by
  intro p
  have hF_d : HasFDerivAt (F_map side) (fderiv ℝ (F_map side) p) p :=
    ((contDiffAt_F_map side hη0 hη1 j3 j4 d3 d4).1.differentiableAt (by simp)).hasFDerivAt
  have h1 : HasDerivAt (fun t : ℝ => p + t • v) v 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const v |>.const_add p
  have h2 : HasDerivAt (fun t : ℝ => F_map side (p + t • v)) (fderiv ℝ (F_map side) p v) 0 := by
    have hF_d0 : HasFDerivAt (F_map side) (fderiv ℝ (F_map side) p) (p + (0 : ℝ) • v) := by simpa using hF_d
    exact hF_d0.comp_hasDerivAt 0 h1
  have h3 : HasDerivAt (fun t : ℝ => F_map side (p + t • v) i) (fderiv ℝ (F_map side) p v i) 0 :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 9 => ℝ) i).hasFDerivAt.comp_hasDerivAt 0 h2
  exact h3.deriv.symm

private lemma deriv_F_map_sJ4 (side : Bool) {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1 / 4)
    (j3 j4 d3 d4 : Fin 3 → ℝ) (a : Fin 3) (i : Fin 9) :
    let p := (baseJ η j3 j4, baseU side d3 d4)
    let B0 := buildData side (baseJ η 0 0) (baseU side 0 0)
    fderiv ℝ (F_map side) p (sJ a 4, 0) i =
      if i.val < 4 then 0
      else normalCoeff B0.X b₀ (a, side) /
          (axisCos (b₀ (a, side)) (givenAng₀ side a) ^ 5 * (1 + ![0, η, 3 * η] a) ^ 4) *
        ((linForm B0.dv B0.ev (a, side)).1 + ((i.val - 4 : ℕ) : ℝ) * (linForm B0.dv B0.ev (a, side)).2) ^ 4 := by
  intro p B0
  rw [deriv_F_map_eq side hη0 hη1 j3 j4 d3 d4]
  by_cases hi : i.val < 4
  · simp only [hi, ↓reduceIte]
    have hconst : (fun t : ℝ => F_map side (p + t • (sJ a 4, 0)) i) = fun _ => F_map side p i := by
      funext t
      simp only [p, Prod.smul_mk, Prod.mk_add_mk, smul_zero, add_zero]
      apply F_map_lt4_indep side _ (fun _ _ => rfl) hi
      intro j k hk
      have : k ≠ 4 := fun h => by subst h; simp at hk
      simp [sJ, this]
    rw [hconst, deriv_const]
  · simp only [hi, ↓reduceIte]
    set coeff := normalCoeff B0.X b₀ (a, side) /
      (axisCos (b₀ (a, side)) (givenAng₀ side a) ^ 5 * (1 + ![0, η, 3 * η] a) ^ 4) *
      ((linForm B0.dv B0.ev (a, side)).1 + ((i.val - 4 : ℕ) : ℝ) * (linForm B0.dv B0.ev (a, side)).2) ^ 4
    have hlow0 := buildData_veryLow_eq side (J₁ := baseJ η j3 j4) (J₂ := baseJ η 0 0)
      (u₁ := baseU side d3 d4) (u₂ := baseU side 0 0)
      (fun j k hk => by match k with | 0 | 1 | 2 => rfl | 3 | 4 => simp at hk)
      (fun m hm => by simp [baseU, hm])
    have hθ0 (j : Fin 3) : B0.θ j = givenAng₀ side j := by simp [B0, buildData, baseU]
    have haff : (fun t : ℝ => F_map side (p + t • (sJ a 4, 0)) i) = fun t => F_map side p i + t * coeff := by
      funext t
      simp only [p, Prod.smul_mk, Prod.mk_add_mk, smul_zero, add_zero]
      have h1 := F_map_ge4_decomp side (baseJ η j3 j4 + t • sJ a 4) (baseU side d3 d4) hi
      have h2 := F_map_ge4_decomp side (baseJ η j3 j4) (baseU side d3 d4) hi
      have hJeq : (fun j k => if k.val < 4 then (baseJ η j3 j4 + t • sJ a 4) j k else 0) =
          (fun j k => if k.val < 4 then baseJ η j3 j4 j k else 0) := by
        funext j k; split_ifs with hk
        · have : k ≠ 4 := fun h => by subst h; simp at hk
          simp [sJ, this]
        · rfl
      have hlt := buildData_veryLow_eq side (J₁ := baseJ η j3 j4 + t • sJ a 4) (J₂ := baseJ η 0 0)
        (u₁ := baseU side d3 d4) (u₂ := baseU side 0 0)
        (fun j k hk => by match k with | 0 | 1 | 2 => simp [baseJ, sJ] | 3 | 4 => simp at hk)
        (fun m hm => by simp [baseU, hm])
      have hsub : F_map side (baseJ η j3 j4 + t • sJ a 4, baseU side d3 d4) i -
          F_map side (baseJ η j3 j4, baseU side d3 d4) i = t * coeff := by
        rw [h1, h2, hJeq, hlt.1, hlt.2.1, hlt.2.2.2.1, hlt.2.2.2.2.1,
            hlow0.1, hlow0.2.1, hlow0.2.2.2.1, hlow0.2.2.2.2.1]
        have hsd :
            (∑ j : Fin 3, normalCoeff B0.X b₀ (j, side) *
              ((baseJ η j3 j4 + t • sJ a 4) j 4 / (axisCos (b₀ (j, side)) (B0.θ j) ^ 5 *
                ((baseJ η j3 j4 + t • sJ a 4) j 0 + (baseJ η j3 j4 + t • sJ a 4) j 2) ^ 4)) *
              linFormVec B0.dv B0.ev (rayVal (i.val - 4)) (j, side) ^ 4) -
            (∑ j : Fin 3, normalCoeff B0.X b₀ (j, side) *
              (baseJ η j3 j4 j 4 / (axisCos (b₀ (j, side)) (B0.θ j) ^ 5 *
                (baseJ η j3 j4 j 0 + baseJ η j3 j4 j 2) ^ 4)) *
              linFormVec B0.dv B0.ev (rayVal (i.val - 4)) (j, side) ^ 4) = t * coeff := by
          rw [← Finset.sum_sub_distrib, Finset.sum_eq_single a]
          · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, sJ, and_self, ↓reduceIte,
              Fin.reduceEq, and_false, mul_zero, add_zero, hθ0, linFormVec_rayVal, baseJ]
            dsimp only [coeff]; ring
          · intro j _ hja; simp [sJ, hja]
          · intro ha; exact absurd (Finset.mem_univ a) ha
        linarith
      linarith
    rw [haff]
    have hd : HasDerivAt (fun t : ℝ => F_map side p i + t * coeff) coeff 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const coeff).const_add (F_map side p i)
    exact hd.deriv

private lemma deriv_F_map_sJ03_top (side : Bool) {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1 / 4)
    (j3 j4 d3 d4 : Fin 3 → ℝ) {i : Fin 9} (hi : i.val < 4) :
    let p := (baseJ η j3 j4, baseU side d3 d4)
    let B0 := buildData side (baseJ η 0 0) (baseU side 0 0)
    fderiv ℝ (F_map side) p (sJ 0 3, 0) i =
      normalCoeff B0.X b₀ (0, side) *
        (axisSign (b₀ (0, side)) /
          (axisCos (b₀ (0, side)) (givenAng₀ side 0) ^ 4 * (1 + ![0, η, 3 * η] 0) ^ 3)) *
      ((linForm B0.dv B0.ev (0, side)).1 + (i.val : ℝ) * (linForm B0.dv B0.ev (0, side)).2) ^ 3 := by
  intro p B0
  rw [deriv_F_map_eq side hη0 hη1 j3 j4 d3 d4]
  set coeff := normalCoeff B0.X b₀ (0, side) *
    (axisSign (b₀ (0, side)) /
      (axisCos (b₀ (0, side)) (givenAng₀ side 0) ^ 4 * (1 + ![0, η, 3 * η] 0) ^ 3)) *
    ((linForm B0.dv B0.ev (0, side)).1 + (i.val : ℝ) * (linForm B0.dv B0.ev (0, side)).2) ^ 3
  have hlow0 := buildData_veryLow_eq side (J₁ := baseJ η j3 j4) (J₂ := baseJ η 0 0)
    (u₁ := baseU side d3 d4) (u₂ := baseU side 0 0)
    (fun j k hk => by match k with | 0 | 1 | 2 => rfl | 3 | 4 => simp at hk)
    (fun m hm => by simp [baseU, hm])
  have hθ0 (j : Fin 3) : B0.θ j = givenAng₀ side j := by simp [B0, buildData, baseU]
  have haff : (fun t : ℝ => F_map side (p + t • (sJ 0 3, 0)) i) = fun t => F_map side p i + t * coeff := by
    funext t
    simp only [p, Prod.smul_mk, Prod.mk_add_mk, smul_zero, add_zero]
    have h1 := F_map_lt4_decomp side (baseJ η j3 j4 + t • sJ 0 3) (baseU side d3 d4) hi
    have h2 := F_map_lt4_decomp side (baseJ η j3 j4) (baseU side d3 d4) hi
    have hJeq : (fun j k => if k.val < 3 then (baseJ η j3 j4 + t • sJ 0 3) j k else 0) =
        (fun j k => if k.val < 3 then baseJ η j3 j4 j k else 0) := by
      funext j k; split_ifs with hk
      · have : k ≠ 3 := fun h => by subst h; simp at hk
        simp [sJ, this]
      · rfl
    have hlt := buildData_veryLow_eq side (J₁ := baseJ η j3 j4 + t • sJ 0 3) (J₂ := baseJ η 0 0)
      (u₁ := baseU side d3 d4) (u₂ := baseU side 0 0)
      (fun j k hk => by match k with | 0 | 1 | 2 => simp [baseJ, sJ] | 3 | 4 => simp at hk)
      (fun m hm => by simp [baseU, hm])
    have hsub : F_map side (baseJ η j3 j4 + t • sJ 0 3, baseU side d3 d4) i -
        F_map side (baseJ η j3 j4, baseU side d3 d4) i = t * coeff := by
      rw [h1, h2, hJeq, hlt.1, hlt.2.1, hlt.2.2.2.1, hlt.2.2.2.2.1,
          hlow0.1, hlow0.2.1, hlow0.2.2.2.1, hlow0.2.2.2.2.1]
      have hsd :
          (∑ j : Fin 3, normalCoeff B0.X b₀ (j, side) *
            (axisSign (b₀ (j, side)) * (baseJ η j3 j4 + t • sJ 0 3) j 3 /
              (axisCos (b₀ (j, side)) (B0.θ j) ^ 4 *
                ((baseJ η j3 j4 + t • sJ 0 3) j 0 + (baseJ η j3 j4 + t • sJ 0 3) j 2) ^ 3)) *
            linFormVec B0.dv B0.ev (rayVal i.val) (j, side) ^ 3) -
          (∑ j : Fin 3, normalCoeff B0.X b₀ (j, side) *
            (axisSign (b₀ (j, side)) * baseJ η j3 j4 j 3 /
              (axisCos (b₀ (j, side)) (B0.θ j) ^ 4 * (baseJ η j3 j4 j 0 + baseJ η j3 j4 j 2) ^ 3)) *
            linFormVec B0.dv B0.ev (rayVal i.val) (j, side) ^ 3) = t * coeff := by
        rw [← Finset.sum_sub_distrib, Finset.sum_eq_single (0 : Fin 3)]
        · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, sJ, and_self, ↓reduceIte,
            Fin.reduceEq, and_false, mul_zero, add_zero, hθ0, linFormVec_rayVal, baseJ]
          dsimp only [coeff]; ring
        · intro j _ hj0; simp [sJ, hj0]
        · intro h0; exact absurd (Finset.mem_univ (0 : Fin 3)) h0
      linarith
    linarith
  rw [haff]
  have hd : HasDerivAt (fun t : ℝ => F_map side p i + t * coeff) coeff 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const coeff).const_add (F_map side p i)
  exact hd.deriv

private lemma deriv_F_map_col345_top (side : Bool) {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1 / 4)
    (j3 j4 d3 d4 : Fin 3 → ℝ) (k : Fin 3) {i : Fin 9} (hi : i.val < 4) :
    let p := (baseJ η j3 j4, baseU side d3 d4)
    let B0 := buildData side (baseJ η 0 0) (baseU side 0 0)
    fderiv ℝ (F_map side) p (0, Pi.single (⟨k.val + 3, by omega⟩ : Fin 9) (1 : ℝ)) i =
      normalCoeff B0.X b₀ (k, !side) *
        ((linForm B0.dv B0.ev (k, !side)).1 + (i.val : ℝ) * (linForm B0.dv B0.ev (k, !side)).2) ^ 3 := by
  intro p B0
  rw [deriv_F_map_eq side hη0 hη1 j3 j4 d3 d4]
  set coeff := normalCoeff B0.X b₀ (k, !side) *
    ((linForm B0.dv B0.ev (k, !side)).1 + (i.val : ℝ) * (linForm B0.dv B0.ev (k, !side)).2) ^ 3
  have hlow0 := buildData_veryLow_eq side (J₁ := baseJ η j3 j4) (J₂ := baseJ η 0 0)
    (u₁ := baseU side d3 d4) (u₂ := baseU side 0 0)
    (fun j r hr => by match r with | 0 | 1 | 2 => rfl | 3 | 4 => simp at hr)
    (fun m hm => by simp [baseU, hm])
  set e3 : Fin 9 → ℝ := Pi.single (⟨k.val + 3, by omega⟩ : Fin 9) (1 : ℝ)
  have haff : (fun t : ℝ => F_map side (p + t • (0, e3)) i) =
      fun t => F_map side p i + t * coeff := by
    funext t
    simp only [p, Prod.smul_mk, Prod.mk_add_mk, smul_zero, add_zero]
    have h1 := F_map_lt4_decomp side (baseJ η j3 j4) (baseU side d3 d4 + t • e3) hi
    have h2 := F_map_lt4_decomp side (baseJ η j3 j4) (baseU side d3 d4) hi
    have hueq : (fun m => if m.val < 3 then (baseU side d3 d4 + t • e3) m else 0) =
        (fun m => if m.val < 3 then baseU side d3 d4 m else 0) := by
      funext m; split_ifs with hm
      · have hne : m ≠ ⟨k.val + 3, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
        simp [e3, hne]
      · rfl
    have hlt := buildData_veryLow_eq side (J₁ := baseJ η j3 j4) (J₂ := baseJ η 0 0)
      (u₁ := baseU side d3 d4 + t • e3) (u₂ := baseU side 0 0)
      (fun j r hr => by match r with | 0 | 1 | 2 => rfl | 3 | 4 => simp at hr)
      (fun m hm => by
        have hne : m ≠ ⟨k.val + 3, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
        simp [e3, baseU, hm, hne])
    have hsub : F_map side (baseJ η j3 j4, baseU side d3 d4 + t • e3) i -
        F_map side (baseJ η j3 j4, baseU side d3 d4) i = t * coeff := by
      rw [h1, h2, hueq, hlt.1, hlt.2.1, hlt.2.2.2.1, hlt.2.2.2.2.1,
          hlow0.1, hlow0.2.1, hlow0.2.2.2.1, hlow0.2.2.2.2.1]
      have hsd :
          (∑ j : Fin 3, normalCoeff B0.X b₀ (j, !side) *
            (baseU side d3 d4 + t • e3) ⟨j.val + 3, by omega⟩ *
            linFormVec B0.dv B0.ev (rayVal i.val) (j, !side) ^ 3) -
          (∑ j : Fin 3, normalCoeff B0.X b₀ (j, !side) *
            baseU side d3 d4 ⟨j.val + 3, by omega⟩ *
            linFormVec B0.dv B0.ev (rayVal i.val) (j, !side) ^ 3) = t * coeff := by
        rw [← Finset.sum_sub_distrib, Finset.sum_eq_single k]
        · simp only [e3, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same, linFormVec_rayVal]
          dsimp only [coeff]; ring
        · intro j _ hjk
          have hne : (⟨j.val + 3, by omega⟩ : Fin 9) ≠ ⟨k.val + 3, by omega⟩ := fun h =>
            hjk (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
          simp [e3, hne]
        · intro hk; exact absurd (Finset.mem_univ k) hk
      linarith
    linarith
  change deriv (fun t : ℝ => F_map side (p + t • (0, e3)) i) 0 = coeff
  rw [haff]
  have hd : HasDerivAt (fun t : ℝ => F_map side p i + t * coeff) coeff 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const coeff).const_add (F_map side p i)
  exact hd.deriv

private lemma deriv_F_map_col345_bot_indep (side : Bool) {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1 / 4)
    (j3 j4₁ j4₂ d3 d4₁ d4₂ : Fin 3 → ℝ) (k : Fin 3) {i : Fin 9} (hi : ¬ i.val < 4) :
    fderiv ℝ (F_map side) (baseJ η j3 j4₁, baseU side d3 d4₁) (0, Pi.single (⟨k.val + 3, by omega⟩ : Fin 9) (1 : ℝ)) i =
    fderiv ℝ (F_map side) (baseJ η j3 j4₂, baseU side d3 d4₂) (0, Pi.single (⟨k.val + 3, by omega⟩ : Fin 9) (1 : ℝ)) i := by
  rw [deriv_F_map_eq side hη0 hη1 j3 j4₁ d3 d4₁, deriv_F_map_eq side hη0 hη1 j3 j4₂ d3 d4₂]
  set p₁ := (baseJ η j3 j4₁, baseU side d3 d4₁)
  set p₂ := (baseJ η j3 j4₂, baseU side d3 d4₂)
  set e : Fin 9 → ℝ := Pi.single (⟨k.val + 3, by omega⟩ : Fin 9) (1 : ℝ)
  have hdiff_const : ∀ t : ℝ,
      F_map side (p₁ + t • (0, e)) i - F_map side (p₂ + t • (0, e)) i =
      F_map side p₁ i - F_map side p₂ i := by
    intro t
    simp only [p₁, p₂, Prod.smul_mk, Prod.mk_add_mk, smul_zero, add_zero]
    have h1 := F_map_ge4_decomp side (baseJ η j3 j4₁) (baseU side d3 d4₁ + t • e) hi
    have h2 := F_map_ge4_decomp side (baseJ η j3 j4₂) (baseU side d3 d4₂ + t • e) hi
    have h10 := F_map_ge4_decomp side (baseJ η j3 j4₁) (baseU side d3 d4₁) hi
    have h20 := F_map_ge4_decomp side (baseJ η j3 j4₂) (baseU side d3 d4₂) hi
    have hJeq : (fun j r => if r.val < 4 then baseJ η j3 j4₁ j r else 0) =
        (fun j r => if r.val < 4 then baseJ η j3 j4₂ j r else 0) := by
      funext j r; match r with | 0 | 1 | 2 | 3 => rfl | 4 => simp
    have hueq (s : ℝ) : (fun m => if m.val < 6 then (baseU side d3 d4₁ + s • e) m else 0) =
        (fun m => if m.val < 6 then (baseU side d3 d4₂ + s • e) m else 0) := by
      funext m; split_ifs with hm
      · simp only [Pi.add_apply, Pi.smul_apply]
        congr 1; by_cases h0 : m.val < 3 <;> simp [baseU, h0, hm]
      · rfl
    have hlow (j4 d4 : Fin 3 → ℝ) (s : ℝ) := buildData_veryLow_eq side (J₁ := baseJ η j3 j4) (J₂ := baseJ η 0 0)
      (u₁ := baseU side d3 d4 + s • e) (u₂ := baseU side 0 0)
      (fun j r hr => by match r with | 0 | 1 | 2 => rfl | 3 | 4 => simp at hr)
      (fun m hm => by
        have hne : m ≠ ⟨k.val + 3, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
        simp [e, baseU, hm, hne])
    have hu6 (d4 : Fin 3 → ℝ) (j : Fin 3) :
        (baseU side d3 d4 + t • e) ⟨j.val + 6, by omega⟩ = baseU side d3 d4 ⟨j.val + 6, by omega⟩ := by
      have hne : (⟨j.val + 6, by omega⟩ : Fin 9) ≠ ⟨k.val + 3, by omega⟩ := fun h => by
        have := congrArg Fin.val h; dsimp at this; omega
      simp [e, hne]
    have hueq0 := hueq 0; simp only [zero_smul, add_zero] at hueq0; rw [h1, h2, h10, h20, hJeq, hueq t, hueq0]
    simp only [hu6,
      (hlow j4₁ d4₁ t).1, (hlow j4₁ d4₁ t).2.1, (hlow j4₁ d4₁ t).2.2.2.1, (hlow j4₁ d4₁ t).2.2.2.2.1,
      (hlow j4₂ d4₂ t).1, (hlow j4₂ d4₂ t).2.1, (hlow j4₂ d4₂ t).2.2.2.1, (hlow j4₂ d4₂ t).2.2.2.2.1]
    have hl0 := hlow j4₁ d4₁ 0
    have hl0' := hlow j4₂ d4₂ 0
    simp only [zero_smul, add_zero] at hl0 hl0'
    rw [hl0.1, hl0.2.1, hl0.2.2.2.1, hl0.2.2.2.2.1, hl0'.1, hl0'.2.1, hl0'.2.2.2.1, hl0'.2.2.2.2.1]
    ring
  have heq : (fun t : ℝ => F_map side (p₁ + t • (0, e)) i) =
      fun t => F_map side (p₂ + t • (0, e)) i + (F_map side p₁ i - F_map side p₂ i) :=
    funext fun t => by have := hdiff_const t; linarith
  rw [heq, deriv_add_const]

private lemma deriv_F_map_col678 (side : Bool) {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1 / 4)
    (j3 j4 d3 d4 : Fin 3 → ℝ) (k : Fin 3) (i : Fin 9) :
    let p := (baseJ η j3 j4, baseU side d3 d4)
    let B0 := buildData side (baseJ η 0 0) (baseU side 0 0)
    fderiv ℝ (F_map side) p (0, Pi.single (⟨k.val + 6, by omega⟩ : Fin 9) (1 : ℝ)) i =
      if i.val < 4 then 0
      else normalCoeff B0.X b₀ (k, !side) *
        ((linForm B0.dv B0.ev (k, !side)).1 + ((i.val - 4 : ℕ) : ℝ) * (linForm B0.dv B0.ev (k, !side)).2) ^ 4 := by
  intro p B0
  rw [deriv_F_map_eq side hη0 hη1 j3 j4 d3 d4]
  by_cases hi : i.val < 4
  · simp only [hi, ↓reduceIte]
    have hconst : (fun t : ℝ => F_map side (p + t • (0, Pi.single ⟨k.val + 6, by omega⟩ 1)) i) =
        fun _ => F_map side p i := by
      funext t
      simp only [p, Prod.smul_mk, Prod.mk_add_mk, smul_zero, add_zero]
      apply F_map_lt4_indep side (fun _ _ _ => rfl) _ hi
      intro m hm
      have hne : m ≠ ⟨k.val + 6, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
      simp [hne]
    rw [hconst, deriv_const]
  · simp only [hi, ↓reduceIte]
    set coeff := normalCoeff B0.X b₀ (k, !side) *
      ((linForm B0.dv B0.ev (k, !side)).1 + ((i.val - 4 : ℕ) : ℝ) * (linForm B0.dv B0.ev (k, !side)).2) ^ 4
    have hlow0 := buildData_veryLow_eq side (J₁ := baseJ η j3 j4) (J₂ := baseJ η 0 0)
      (u₁ := baseU side d3 d4) (u₂ := baseU side 0 0)
      (fun j r hr => by match r with | 0 | 1 | 2 => rfl | 3 | 4 => simp at hr)
      (fun m hm => by simp [baseU, hm])
    set e6 : Fin 9 → ℝ := Pi.single (⟨k.val + 6, by omega⟩ : Fin 9) (1 : ℝ)
    have haff : (fun t : ℝ => F_map side (p + t • (0, e6)) i) =
        fun t => F_map side p i + t * coeff := by
      funext t
      simp only [p, Prod.smul_mk, Prod.mk_add_mk, smul_zero, add_zero]
      have h1 := F_map_ge4_decomp side (baseJ η j3 j4) (baseU side d3 d4 + t • e6) hi
      have h2 := F_map_ge4_decomp side (baseJ η j3 j4) (baseU side d3 d4) hi
      have hueq : (fun m => if m.val < 6 then (baseU side d3 d4 + t • e6) m else 0) =
          (fun m => if m.val < 6 then baseU side d3 d4 m else 0) := by
        funext m; split_ifs with hm
        · have hne : m ≠ ⟨k.val + 6, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
          simp [e6, hne]
        · rfl
      have hlt := buildData_veryLow_eq side (J₁ := baseJ η j3 j4) (J₂ := baseJ η 0 0)
        (u₁ := baseU side d3 d4 + t • e6) (u₂ := baseU side 0 0)
        (fun j r hr => by match r with | 0 | 1 | 2 => rfl | 3 | 4 => simp at hr)
        (fun m hm => by
          have hne : m ≠ ⟨k.val + 6, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
          simp [e6, baseU, hm, hne])
      have hsub : F_map side (baseJ η j3 j4, baseU side d3 d4 + t • e6) i -
          F_map side (baseJ η j3 j4, baseU side d3 d4) i = t * coeff := by
        rw [h1, h2, hueq, hlt.1, hlt.2.1, hlt.2.2.2.1, hlt.2.2.2.2.1,
            hlow0.1, hlow0.2.1, hlow0.2.2.2.1, hlow0.2.2.2.2.1]
        have hsd :
            (∑ j : Fin 3, normalCoeff B0.X b₀ (j, !side) *
              (baseU side d3 d4 + t • e6) ⟨j.val + 6, by omega⟩ *
              linFormVec B0.dv B0.ev (rayVal (i.val - 4)) (j, !side) ^ 4) -
            (∑ j : Fin 3, normalCoeff B0.X b₀ (j, !side) *
              baseU side d3 d4 ⟨j.val + 6, by omega⟩ *
              linFormVec B0.dv B0.ev (rayVal (i.val - 4)) (j, !side) ^ 4) = t * coeff := by
          rw [← Finset.sum_sub_distrib, Finset.sum_eq_single k]
          · simp only [e6, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same, linFormVec_rayVal, coeff]
            ring
          · intro j _ hjk
            have hne : (⟨j.val + 6, by omega⟩ : Fin 9) ≠ ⟨k.val + 6, by omega⟩ := fun h =>
              hjk (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
            simp [e6, hne]
          · intro hk; exact absurd (Finset.mem_univ k) hk
        linarith
      linarith
    change deriv (fun t : ℝ => F_map side (p + t • (0, e6)) i) 0 = coeff
    rw [haff]
    have hd : HasDerivAt (fun t : ℝ => F_map side p i + t * coeff) coeff 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const coeff).const_add (F_map side p i)
    exact hd.deriv

/-! ### Part 4: Base root `(j3₀, j4_μ, d3₀, d4_μ)` and nondegenerate Jacobian vertex `(μ, ν₁, ν₂)` -/

private lemma exists_base_root_and_ker (side : Bool) {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1 / 4) :
    ∃ (j3₀ j4₀ d3₀ d4₀ : Fin 3 → ℝ) (κ : Fin 5 → ℝ),
      let c_g (j : Fin 3) : ℝ := axisCos (b₀ (j, side)) (givenAng₀ side j)
      let r0 (j : Fin 3) : ℝ := 1 + ![0, η, 3 * η] j
      let j4_μ (μ : ℝ) : Fin 3 → ℝ :=
        ![j4₀ 0 + μ * (c_g 0 ^ 5 * r0 0 ^ 4),
          j4₀ 1 + μ * (κ 0 * c_g 1 ^ 5 * r0 1 ^ 4),
          j4₀ 2 + μ * (κ 1 * c_g 2 ^ 5 * r0 2 ^ 4)]
      let d4_μ (μ : ℝ) : Fin 3 → ℝ := ![d4₀ 0 + μ * κ 2, d4₀ 1 + μ * κ 3, d4₀ 2 + μ * κ 4]
      ∀ μ : ℝ, F_map side (baseJ η j3₀ (j4_μ μ), baseU side d3₀ (d4_μ μ)) = 0 := by
  let c_g (j : Fin 3) : ℝ := axisCos (b₀ (j, side)) (givenAng₀ side j)
  let σ_g (j : Fin 3) : ℝ := axisSign (b₀ (j, side))
  let r0 (j : Fin 3) : ℝ := 1 + ![0, η, 3 * η] j
  have hc_ne : ∀ j, c_g j ≠ 0 := axisCos_givenAng₀_ne side
  have hσ_sq : ∀ j, σ_g j ^ 2 = 1 := fun j => axisSign_sq _
  have hr0_ne : ∀ j, r0 j ≠ 0 := r0_base_ne hη0
  let B0 := buildData side (baseJ η 0 0) (baseU side 0 0)
  rcases buildData_at_base side hη0 hη1 0 0 0 0 with ⟨_, _, _, hidx0, _, _, hsep, _⟩
  have hnc_ne : ∀ i : Idx, normalCoeff B0.X b₀ i ≠ 0 := fun i => (hidx0 i).2.1
  let L : Idx → ℝ × ℝ := linForm B0.dv B0.ev
  let nc : Idx → ℝ := normalCoeff B0.X b₀
  -- Step 1: Solve `R3 = 0` on `rayVal 0..3`
  let idx3 : Fin 4 → Idx := ![(0, side), (0, !side), (1, !side), (2, !side)]
  have hinj3 : Function.Injective idx3 := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> try rfl
    all_goals simp [idx3] at hab
  have hbij3 := (binary_power_matrix_bijective idx3 hinj3 (fun k => hnc_ne (idx3 k)) hsep).2
  obtain ⟨w3, hw3⟩ := hbij3.2 (fun m : Fin 4 => -F_map side (baseJ η 0 0, baseU side 0 0) ⟨m.val, by omega⟩)
  let j3₀ : Fin 3 → ℝ := ![w3 0 * (σ_g 0 * c_g 0 ^ 4 * r0 0 ^ 3), 0, 0]
  let d3₀ : Fin 3 → ℝ := ![w3 1, w3 2, w3 3]
  have hR3_zero : ∀ (j4 d4 : Fin 3 → ℝ) (i : Fin 9), i.val < 4 →
      F_map side (baseJ η j3₀ j4, baseU side d3₀ d4) i = 0 := by
    intro j4 d4 i hi
    have hlow := buildData_veryLow_eq side (J₁ := baseJ η j3₀ j4) (J₂ := baseJ η 0 0)
      (u₁ := baseU side d3₀ d4) (u₂ := baseU side 0 0)
      (fun j k hk => by match k with | 0 | 1 | 2 => rfl | 3 | 4 => simp at hk)
      (fun m hm => by simp [baseU, hm])
    have hdec := F_map_lt4_decomp side (baseJ η j3₀ j4) (baseU side d3₀ d4) hi
    have hJ0_eq : (fun j k => if k.val < 3 then baseJ η j3₀ j4 j k else 0) = baseJ η 0 0 := by
      funext j k; match k with | 0 | 1 | 2 | 3 | 4 => simp [baseJ]
    have hu0_eq : (fun m => if m.val < 3 then baseU side d3₀ d4 m else 0) = baseU side 0 0 := by
      funext m
      by_cases h0 : m.val < 3
      · simp [baseU, h0]
      · by_cases h1 : m.val < 6 <;> simp [baseU, h0, h1]
    dsimp only at hdec; rw [hJ0_eq, hu0_eq, hlow.1, hlow.2.1, hlow.2.2.2.1, hlow.2.2.2.2.1] at hdec
    rw [hdec]
    have hm := congrFun hw3 ⟨i.val, hi⟩
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.of_apply, idx3] at hm
    rw [Fin.sum_univ_four] at hm
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.tail_cons, Matrix.head_cons, B0] at hm
    simp only [Fin.sum_univ_three, baseJ, baseU, show ¬ ((0 : Fin 3).val + 3 < 3) by decide,
      show (0 : Fin 3).val + 3 < 6 by decide, show ¬ ((1 : Fin 3).val + 3 < 3) by decide,
      show (1 : Fin 3).val + 3 < 6 by decide, show ¬ ((2 : Fin 3).val + 3 < 3) by decide,
      show (2 : Fin 3).val + 3 < 6 by decide, ↓reduceDIte, j3₀, d3₀, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
      linFormVec_rayVal]
    have hθ0 : B0.θ 0 = givenAng₀ side 0 := by simp [B0, buildData, baseU]
    rw [hθ0]
    have hc0_simp : σ_g 0 * (w3 0 * (σ_g 0 * c_g 0 ^ 4 * r0 0 ^ 3)) / (c_g 0 ^ 4 * r0 0 ^ 3) = w3 0 := by
      have h1 : σ_g 0 * σ_g 0 = 1 := by rw [← sq]; exact hσ_sq 0
      field_simp [hc_ne 0, hr0_ne 0]; linear_combination w3 0 * h1
    have h0_eq : axisSign (b₀ (0, side)) * (w3 0 * (σ_g 0 * c_g 0 ^ 4 * r0 0 ^ 3)) /
        (axisCos (b₀ (0, side)) (givenAng₀ side 0) ^ 4 * (1 + 0) ^ 3) = w3 0 := by
      simpa [c_g, σ_g, r0] using hc0_simp
    rw [h0_eq]
    simp only [mul_zero, zero_div, zero_mul, add_zero]
    have hfin : (⟨i.val, by omega⟩ : Fin 9) = i := Fin.ext rfl
    rw [hfin] at hm
    have hd3_0 : ![w3 1, w3 2, w3 3] ⟨(0 : Fin 3).val + 3 - 3, by omega⟩ = w3 1 := rfl
    have hd3_1 : ![w3 1, w3 2, w3 3] ⟨(1 : Fin 3).val + 3 - 3, by omega⟩ = w3 2 := rfl
    have hd3_2 : ![w3 1, w3 2, w3 3] ⟨(2 : Fin 3).val + 3 - 3, by omega⟩ = w3 3 := rfl
    rw [hd3_0, hd3_1, hd3_2]
    linear_combination hm
  -- Step 2: Solve `R4 = 0` on `rayVal 0..4` and `ker₄`
  let idx4 : Fin 5 → Idx := ![(1, side), (2, side), (0, !side), (1, !side), (2, !side)]
  have hinj4 : Function.Injective idx4 := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> try rfl
    all_goals simp [idx4] at hab
  have hbij4 := (binary_power_matrix_bijective idx4 hinj4 (fun k => hnc_ne (idx4 k)) hsep).2
  obtain ⟨w4, hw4⟩ := hbij4.2 (fun m : Fin 5 => -F_map side (baseJ η j3₀ 0, baseU side d3₀ 0) ⟨m.val + 4, by omega⟩)
  obtain ⟨κ, hκ⟩ := hbij4.2 (fun m : Fin 5 => -nc (0, side) * ((L (0, side)).1 + (m.val : ℝ) * (L (0, side)).2) ^ 4)
  let j4₀ : Fin 3 → ℝ := ![0, w4 0 * (c_g 1 ^ 5 * r0 1 ^ 4), w4 1 * (c_g 2 ^ 5 * r0 2 ^ 4)]
  let d4₀ : Fin 3 → ℝ := ![w4 2, w4 3, w4 4]
  refine ⟨j3₀, j4₀, d3₀, d4₀, κ, fun μ => funext fun i => ?_⟩
  by_cases hi : i.val < 4
  · exact hR3_zero _ _ i hi
  · let j4μ : Fin 3 → ℝ :=
      ![j4₀ 0 + μ * (c_g 0 ^ 5 * r0 0 ^ 4),
        j4₀ 1 + μ * (κ 0 * c_g 1 ^ 5 * r0 1 ^ 4),
        j4₀ 2 + μ * (κ 1 * c_g 2 ^ 5 * r0 2 ^ 4)]
    let d4μ : Fin 3 → ℝ := ![d4₀ 0 + μ * κ 2, d4₀ 1 + μ * κ 3, d4₀ 2 + μ * κ 4]
    have hlow := buildData_veryLow_eq side (J₁ := baseJ η j3₀ j4μ) (J₂ := baseJ η 0 0)
      (u₁ := baseU side d3₀ d4μ) (u₂ := baseU side 0 0)
      (fun j k hk => by match k with | 0 | 1 | 2 => rfl | 3 | 4 => simp at hk)
      (fun m hm => by simp [baseU, hm])
    have hdec := F_map_ge4_decomp side (baseJ η j3₀ j4μ) (baseU side d3₀ d4μ) hi
    have hJ0_eq : (fun j k => if k.val < 4 then baseJ η j3₀ j4μ j k else 0) = baseJ η j3₀ 0 := by
      funext j k; match k with | 0 | 1 | 2 | 3 | 4 => simp [baseJ]
    have hu0_eq : (fun m => if m.val < 6 then baseU side d3₀ d4μ m else 0) = baseU side d3₀ 0 := by
      funext m
      by_cases h0 : m.val < 3
      · simp [baseU, h0, show m.val < 6 by omega]
      · by_cases h1 : m.val < 6 <;> simp [baseU, h0, h1]
    dsimp only at hdec; rw [hJ0_eq, hu0_eq, hlow.1, hlow.2.1, hlow.2.2.2.1, hlow.2.2.2.2.1] at hdec
    rw [hdec]
    let m : Fin 5 := ⟨i.val - 4, by omega⟩
    have hm_val : (m.val : ℝ) = ((i.val - 4 : ℕ) : ℝ) := rfl
    have hm_idx : (⟨m.val + 4, by omega⟩ : Fin 9) = i := Fin.ext (by dsimp [m]; omega)
    have hw4_m := congrFun hw4 m
    have hκ_m := congrFun hκ m
    rw [hm_idx] at hw4_m
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.of_apply, idx4, hm_val] at hw4_m hκ_m
    rw [Fin.sum_univ_five] at hw4_m hκ_m
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.cons_val_four, Matrix.tail_cons, Matrix.head_cons, nc, L, B0] at hw4_m hκ_m
    have hθ_eq (j : Fin 3) : (buildData side (baseJ η 0 0) (baseU side 0 0)).θ j = givenAng₀ side j := by simp [buildData, baseU]
    simp only [Fin.sum_univ_three, baseJ, baseU, hθ_eq, linFormVec_rayVal,
      show ¬ ((0 : Fin 3).val + 6 < 3) by decide, show ¬ ((0 : Fin 3).val + 6 < 6) by decide,
      show ¬ ((1 : Fin 3).val + 6 < 3) by decide, show ¬ ((1 : Fin 3).val + 6 < 6) by decide,
      show ¬ ((2 : Fin 3).val + 6 < 3) by decide, show ¬ ((2 : Fin 3).val + 6 < 6) by decide,
      ↓reduceDIte, j4μ, d4μ, j4₀, d4₀, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    have h0_s : (0 + μ * (c_g 0 ^ 5 * r0 0 ^ 4)) / (axisCos (b₀ (0, side)) (givenAng₀ side 0) ^ 5 * (1 + 0) ^ 4) = μ := by
      have hc0 : axisCos (b₀ (0, side)) (givenAng₀ side 0) ≠ 0 := hc_ne 0
      simp only [zero_add, add_zero, c_g, r0, Matrix.cons_val_zero]; field_simp [hc0]
    have h1_s : (w4 0 * (c_g 1 ^ 5 * r0 1 ^ 4) + μ * (κ 0 * c_g 1 ^ 5 * r0 1 ^ 4)) /
        (axisCos (b₀ (1, side)) (givenAng₀ side 1) ^ 5 * (1 + η) ^ 4) = w4 0 + μ * κ 0 := by
      have hc1 : axisCos (b₀ (1, side)) (givenAng₀ side 1) ≠ 0 := hc_ne 1
      have hr1 : 1 + η ≠ 0 := by simpa [r0] using hr0_ne 1
      simp only [c_g, r0, Matrix.cons_val_one, Matrix.cons_val_zero]; field_simp [hc1, hr1]
    have h2_s : (w4 1 * (c_g 2 ^ 5 * r0 2 ^ 4) + μ * (κ 1 * c_g 2 ^ 5 * r0 2 ^ 4)) /
        (axisCos (b₀ (2, side)) (givenAng₀ side 2) ^ 5 * (1 + 3 * η) ^ 4) = w4 1 + μ * κ 1 := by
      have hc2 : axisCos (b₀ (2, side)) (givenAng₀ side 2) ≠ 0 := hc_ne 2
      have hr2 : 1 + 3 * η ≠ 0 := by simpa [r0] using hr0_ne 2
      simp only [c_g, r0, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]; field_simp [hc2, hr2]
    have hd4_0 : ![w4 2 + μ * κ 2, w4 3 + μ * κ 3, w4 4 + μ * κ 4] ⟨(0 : Fin 3).val + 6 - 6, by omega⟩ = w4 2 + μ * κ 2 := rfl
    have hd4_1 : ![w4 2 + μ * κ 2, w4 3 + μ * κ 3, w4 4 + μ * κ 4] ⟨(1 : Fin 3).val + 6 - 6, by omega⟩ = w4 3 + μ * κ 3 := rfl
    have hd4_2 : ![w4 2 + μ * κ 2, w4 3 + μ * κ 3, w4 4 + μ * κ 4] ⟨(2 : Fin 3).val + 6 - 6, by omega⟩ = w4 4 + μ * κ 4 := rfl
    rw [h0_s, h1_s, h2_s, hd4_0, hd4_1, hd4_2]; simp only [Pi.zero_apply]
    linear_combination hw4_m + μ * hκ_m

set_option maxHeartbeats 400000 in
/-- Realize a base smooth strongly convex even gauge `h₀` and root `u₀` with invertible `9×9`
total Jacobian of `u ↦ F_map side (jets5 h₀ (proj3 u), u)` at `u₀`! -/
private lemma exists_invertible_base (side : Bool) {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1 / 4)
    {η_g : ℝ} (h3η : 3 * η < η_g)
    (hreal_g : ∀ Δ : Fin 3 → Fin 6 → ℝ, (∀ i : Fin 3, ∀ k : Fin 6, k.val ≤ 2 → |Δ i k| < η_g) →
      ∃ h : P → ℝ, StrongGauge h ∧ Homogeneous h ∧
        ∀ i : Fin 3, ∀ k : Fin 6,
          iteratedDeriv k.val (h ∘ direction) (givenAng₀ side i) =
            iteratedDeriv k.val (givenBase ∘ direction) (givenAng₀ side i) + Δ i k) :
    ∃ (h₀ : P → ℝ) (j3₀ j4₀ d3₀ d4₀ : Fin 3 → ℝ),
      StrongGauge h₀ ∧ Homogeneous h₀ ∧
      jets5 h₀ (givenAng₀ side) = baseJ η j3₀ j4₀ ∧
      F_map side (jets5 h₀ (proj3 (baseU side d3₀ d4₀)), baseU side d3₀ d4₀) = 0 ∧
      ∃ A : (Fin 9 → ℝ) ≃L[ℝ] (Fin 9 → ℝ),
        (A : (Fin 9 → ℝ) →L[ℝ] (Fin 9 → ℝ)).comp
          (fderiv ℝ (fun u => F_map side (jets5 h₀ (proj3 u), u)) (baseU side d3₀ d4₀)) =
          ContinuousLinearMap.id ℝ (Fin 9 → ℝ) := by
  obtain ⟨j3₀, j4₀, d3₀, d4₀, κ, hroot_μ⟩ := exists_base_root_and_ker side hη0 hη1
  let c_g (j : Fin 3) : ℝ := axisCos (b₀ (j, side)) (givenAng₀ side j)
  let σ_g (j : Fin 3) : ℝ := axisSign (b₀ (j, side))
  let r0 (j : Fin 3) : ℝ := 1 + ![0, η, 3 * η] j
  have hc_ne : ∀ j, c_g j ≠ 0 := axisCos_givenAng₀_ne side
  have hσ_ne : ∀ j, σ_g j ≠ 0 := fun j => axisSign_b₀_ne (j, side)
  have hr0_ne : ∀ j, r0 j ≠ 0 := r0_base_ne hη0
  let j4_μ (μ : ℝ) : Fin 3 → ℝ :=
    ![j4₀ 0 + μ * (c_g 0 ^ 5 * r0 0 ^ 4),
      j4₀ 1 + μ * (κ 0 * c_g 1 ^ 5 * r0 1 ^ 4),
      j4₀ 2 + μ * (κ 1 * c_g 2 ^ 5 * r0 2 ^ 4)]
  let d4_μ (μ : ℝ) : Fin 3 → ℝ := ![d4₀ 0 + μ * κ 2, d4₀ 1 + μ * κ 3, d4₀ 2 + μ * κ 4]
  let J_μ (μ : ℝ) : Jet5Ang := baseJ η j3₀ (j4_μ μ)
  let u_μ (μ : ℝ) : Fin 9 → ℝ := baseU side d3₀ (d4_μ μ)
  let p_μ (μ : ℝ) : Jet5Ang × (Fin 9 → ℝ) := (J_μ μ, u_μ μ)
  have hgb_dir : givenBase ∘ direction = fun _ => (1 : ℝ) := by
    funext t
    simp only [Function.comp_apply, givenBase, EuclideanSpace.norm_eq, Fin.sum_univ_two,
      direction, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs,
      sq_abs, Real.cos_sq_add_sin_sq, Real.sqrt_one]
  have hgb_d0 (t : ℝ) : iteratedDeriv 0 (givenBase ∘ direction) t = 1 := by
    rw [hgb_dir, iteratedDeriv_zero]
  have hgb_dsucc (k : ℕ) (t : ℝ) : iteratedDeriv (k + 1) (givenBase ∘ direction) t = 0 := by
    rw [hgb_dir, iteratedDeriv_succ', deriv_const']
    exact iteratedDeriv_const_zero (x := t)
  have hex_h (μ ν₁ ν₂ : ℝ) :
      ∃ h : P → ℝ, StrongGauge h ∧ Homogeneous h ∧
        jets5 h (givenAng₀ side) = J_μ μ ∧
        (∀ j : Fin 3, iteratedDeriv 5 (h ∘ direction) (givenAng₀ side j) = ![0, ν₁, ν₂] j) := by
    let Δ : Fin 3 → Fin 6 → ℝ := fun j k =>
      match k with
      | 0 => 0
      | 1 => 0
      | 2 => ![0, η, 3 * η] j
      | 3 => j3₀ j
      | 4 => j4_μ μ j
      | 5 => ![0, ν₁, ν₂] j
    have hΔ : ∀ j : Fin 3, ∀ k : Fin 6, k.val ≤ 2 → |Δ j k| < η_g := by
      intro j k hk
      match k with
      | 0 => simp [Δ]; linarith
      | 1 => simp [Δ]; linarith
      | 2 => fin_cases j <;> simp [Δ] <;> (try rw [abs_of_nonneg (by linarith)]) <;> linarith
      | 3 => simp at hk
      | 4 => simp at hk
      | 5 => simp at hk
    obtain ⟨h, hh, hev, hjets⟩ := hreal_g Δ hΔ
    refine ⟨h, hh, hev, ?_, fun j => ?_⟩
    · funext j k
      match k with
      | 0 => simpa [jets5, J_μ, baseJ, Δ, hgb_d0] using hjets j 0
      | 1 => simpa [jets5, J_μ, baseJ, Δ, hgb_dsucc 0] using hjets j 1
      | 2 => simpa [jets5, J_μ, baseJ, Δ, hgb_dsucc 1] using hjets j 2
      | 3 => simpa [jets5, J_μ, baseJ, Δ, hgb_dsucc 2] using hjets j 3
      | 4 => simpa [jets5, J_μ, baseJ, Δ, hgb_dsucc 3] using hjets j 4
    · simpa [Δ, hgb_dsucc 4] using hjets j 5
  choose h_v hh_v hev_v hjets_v h5_v using hex_h
  let Φ (μ ν₁ ν₂ : ℝ) : (Fin 9 → ℝ) → (Fin 9 → ℝ) :=
    fun u => F_map side (jets5 (h_v μ ν₁ ν₂) (proj3 u), u)
  let M (μ ν₁ ν₂ : ℝ) : Matrix (Fin 9) (Fin 9) ℝ :=
    Matrix.of fun i a => (fderiv ℝ (Φ μ ν₁ ν₂) (u_μ μ) (Pi.single a 1)) i
  let L_F (μ : ℝ) : Jet5Ang × (Fin 9 → ℝ) →L[ℝ] (Fin 9 → ℝ) := fderiv ℝ (F_map side) (p_μ μ)
  have hF_diff (μ : ℝ) : HasFDerivAt (F_map side) (L_F μ) (p_μ μ) :=
    ((contDiffAt_F_map side hη0 hη1 j3₀ (j4_μ μ) d3₀ (d4_μ μ)).1.differentiableAt (by simp)).hasFDerivAt
  have hproj_u (μ : ℝ) : proj3 (u_μ μ) = givenAng₀ side := by
    funext j; simp [proj3, u_μ, baseU, show j.val < 3 by omega]
  have hΦ_fderiv (μ ν₁ ν₂ : ℝ) :
      fderiv ℝ (Φ μ ν₁ ν₂) (u_μ μ) =
        (L_F μ).comp (((jets5Deriv (h_v μ ν₁ ν₂) (givenAng₀ side)).comp proj3).prod
          (ContinuousLinearMap.id ℝ (Fin 9 → ℝ))) := by
    have hj_d : HasFDerivAt (fun u => jets5 (h_v μ ν₁ ν₂) (proj3 u))
        ((jets5Deriv (h_v μ ν₁ ν₂) (givenAng₀ side)).comp proj3) (u_μ μ) := by
      have h1 := (hasFDerivAt_jets5 (strongGauge_comp_dir_smooth (hh_v μ ν₁ ν₂)) (proj3 (u_μ μ))).comp
        (u_μ μ) proj3.hasFDerivAt
      rwa [hproj_u μ] at h1
    have hp_d : HasFDerivAt (fun u => (jets5 (h_v μ ν₁ ν₂) (proj3 u), u))
        (((jets5Deriv (h_v μ ν₁ ν₂) (givenAng₀ side)).comp proj3).prod
          (ContinuousLinearMap.id ℝ (Fin 9 → ℝ))) (u_μ μ) :=
      hj_d.prodMk (hasFDerivAt_id (u_μ μ))
    have hF' : HasFDerivAt (F_map side) (L_F μ) (jets5 (h_v μ ν₁ ν₂) (proj3 (u_μ μ)), u_μ μ) := by
      have hp_eq : (jets5 (h_v μ ν₁ ν₂) (proj3 (u_μ μ)), u_μ μ) = p_μ μ := by
        rw [hproj_u μ, hjets_v μ ν₁ ν₂]
      rw [hp_eq]; exact hF_diff μ
    exact (HasFDerivAt.comp (f := fun u => (jets5 (h_v μ ν₁ ν₂) (proj3 u), u)) (g := F_map side) (u_μ μ) hF' hp_d).fderiv
  have hjets5Deriv_single (μ ν₁ ν₂ : ℝ) (a : Fin 3) :
      jets5Deriv (h_v μ ν₁ ν₂) (givenAng₀ side) (Pi.single a 1) =
        ∑ k : Fin 5, iteratedDeriv (k.val + 1) (h_v μ ν₁ ν₂ ∘ direction) (givenAng₀ side a) • sJ a k := by
    funext j m
    simp only [jets5Deriv, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul, sJ, Pi.single_apply]
    by_cases hja : j = a
    · subst hja; simp
    · simp [hja]
  have hM_col_ge3 (μ ν₁ ν₂ : ℝ) (a : Fin 9) (ha : ¬ a.val < 3) (i : Fin 9) :
      M μ ν₁ ν₂ i a = L_F μ (0, Pi.single a 1) i := by
    simp only [M, Matrix.of_apply, hΦ_fderiv, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply]
    have hp0 : proj3 (Pi.single a (1 : ℝ)) = 0 := by
      funext j; simp only [proj3, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
        AddHom.coe_mk, Pi.zero_apply, Pi.single_apply]
      have hne : (⟨j.val, by omega⟩ : Fin 9) ≠ a := fun h => ha (by rw [← h]; exact j.isLt)
      simp [hne]
    rw [hp0, map_zero]
  have hM_col_lt3 (μ ν₁ ν₂ : ℝ) (a : Fin 3) (i : Fin 9) :
      M μ ν₁ ν₂ i ⟨a.val, by omega⟩ =
        L_F μ (0, Pi.single ⟨a.val, by omega⟩ 1) i +
        ∑ k : Fin 5, iteratedDeriv (k.val + 1) (h_v μ ν₁ ν₂ ∘ direction) (givenAng₀ side a) *
          L_F μ (sJ a k, 0) i := by
    simp only [M, Matrix.of_apply, hΦ_fderiv, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply]
    have hp_eq : proj3 (Pi.single ⟨a.val, by omega⟩ (1 : ℝ)) = Pi.single a 1 := by
      funext j
      simp only [proj3, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
        Pi.single_apply]
      by_cases hja : j = a
      · subst hja; simp
      · have hne : (⟨j.val, by omega⟩ : Fin 9) ≠ ⟨a.val, by omega⟩ := fun h =>
          hja (Fin.ext (by simpa using congrArg Fin.val h))
        simp [hja, hne]
    rw [hp_eq, hjets5Deriv_single]
    have hsplit : (∑ k : Fin 5, iteratedDeriv (k.val + 1) (h_v μ ν₁ ν₂ ∘ direction) (givenAng₀ side a) • sJ a k,
        Pi.single (⟨a.val, by omega⟩ : Fin 9) (1 : ℝ)) =
        (0, Pi.single ⟨a.val, by omega⟩ 1) +
        ∑ k : Fin 5, iteratedDeriv (k.val + 1) (h_v μ ν₁ ν₂ ∘ direction) (givenAng₀ side a) • (sJ a k, (0 : Fin 9 → ℝ)) := by
      ext1
      · simp [Prod.fst_sum]
      · simp [Prod.snd_sum]
    rw [hsplit, map_add, map_sum]
    simp only [Pi.add_apply, Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul]
  have hLF_top_indep_μ (μ : ℝ) (v : Jet5Ang × (Fin 9 → ℝ)) {i : Fin 9} (hi : i.val < 4) :
      L_F μ v i = L_F 0 v i := by
    have h1 := deriv_F_map_eq side hη0 hη1 j3₀ (j4_μ μ) d3₀ (d4_μ μ) v i
    have h2 := deriv_F_map_eq side hη0 hη1 j3₀ (j4_μ 0) d3₀ (d4_μ 0) v i
    have hfun : (fun t : ℝ => F_map side ((baseJ η j3₀ (j4_μ μ), baseU side d3₀ (d4_μ μ)) + t • v) i) =
        fun t : ℝ => F_map side ((baseJ η j3₀ (j4_μ 0), baseU side d3₀ (d4_μ 0)) + t • v) i := by
      funext t
      apply F_map_lt4_indep side _ _ hi
      · intro j k hk
        simp only [Prod.smul_fst, Pi.add_apply, Pi.smul_apply]
        congr 1; match k with | 0 | 1 | 2 | 3 => rfl | 4 => simp at hk
      · intro m hm
        simp only [Prod.smul_snd, Pi.add_apply, Pi.smul_apply]
        congr 1; by_cases h0 : m.val < 3 <;> simp [baseU, h0, hm]
    exact h1.trans ((congrArg (fun f => deriv f 0) hfun).trans h2.symm)
  let B0 := buildData side (baseJ η 0 0) (baseU side 0 0)
  rcases buildData_at_base side hη0 hη1 0 0 0 0 with ⟨_, _, _, hidx0, _, _, hsep0, _⟩
  let L : Idx → ℝ × ℝ := linForm B0.dv B0.ev
  let nc : Idx → ℝ := normalCoeff B0.X b₀
  let u0_vec : Fin 4 → ℝ := fun i =>
    nc (0, side) * σ_g 0 * c_g 0 * r0 0 * ((L (0, side)).1 + (i.val : ℝ) * (L (0, side)).2) ^ 3
  let b1_vec : Fin 5 → ℝ := fun i =>
    nc (1, side) / (c_g 1 ^ 5 * r0 1 ^ 4) * ((L (1, side)).1 + (i.val : ℝ) * (L (1, side)).2) ^ 4
  let b2_vec : Fin 5 → ℝ := fun i =>
    nc (2, side) / (c_g 2 ^ 5 * r0 2 ^ 4) * ((L (2, side)).1 + (i.val : ℝ) * (L (2, side)).2) ^ 4
  let c345 : Fin 4 → Fin 3 → ℝ := fun i k =>
    nc (k, !side) * ((L (k, !side)).1 + (i.val : ℝ) * (L (k, !side)).2) ^ 3
  let c678 : Fin 5 → Fin 3 → ℝ := fun i k =>
    nc (k, !side) * ((L (k, !side)).1 + (i.val : ℝ) * (L (k, !side)).2) ^ 4
  have hjet_val (μ ν₁ ν₂ : ℝ) (a : Fin 3) (k : Fin 5) :
      iteratedDeriv (k.val + 1) (h_v μ ν₁ ν₂ ∘ direction) (givenAng₀ side a) =
        match k with
        | 0 => 0
        | 1 => ![0, η, 3 * η] a
        | 2 => j3₀ a
        | 3 => j4_μ μ a
        | 4 => ![0, ν₁, ν₂] a := by
    match k with
    | 0 => have := congrFun (congrFun (hjets_v μ ν₁ ν₂) a) 1; simpa [jets5, J_μ, baseJ] using this
    | 1 => have := congrFun (congrFun (hjets_v μ ν₁ ν₂) a) 2; simpa [jets5, J_μ, baseJ] using this
    | 2 => have := congrFun (congrFun (hjets_v μ ν₁ ν₂) a) 3; simpa [jets5, J_μ, baseJ] using this
    | 3 => have := congrFun (congrFun (hjets_v μ ν₁ ν₂) a) 4; simpa [jets5, J_μ, baseJ] using this
    | 4 => exact h5_v μ ν₁ ν₂ a
  have hdet4 : (Matrix.of fun (i j : Fin 4) =>
      if _h : j.val = 0 then u0_vec i else c345 i ⟨j.val - 1, by omega⟩).det ≠ 0 := by
    let idx3 : Fin 4 → Idx := ![(0, side), (0, !side), (1, !side), (2, !side)]
    have hinj3 : Function.Injective idx3 := by
      intro a b hab
      fin_cases a <;> fin_cases b <;> try rfl
      all_goals simp [idx3] at hab
    let w : Idx → ℝ := fun idx =>
      if idx = (0, side) then nc (0, side) * σ_g 0 * c_g 0 * r0 0 else nc idx
    have hw : ∀ k : Fin 4, w (idx3 k) ≠ 0 := by
      intro k; match k with
      | 0 =>
        simp only [idx3, Matrix.cons_val_zero, w, ↓reduceIte]
        exact mul_ne_zero (mul_ne_zero (mul_ne_zero (hidx0 (0, side)).2.1 (hσ_ne 0)) (hc_ne 0)) (hr0_ne 0)
      | 1 =>
        have hne : idx3 1 ≠ (0, side) := by simp [idx3]
        simp only [w, hne, ↓reduceIte]; exact (hidx0 _).2.1
      | 2 =>
        have hne : idx3 2 ≠ (0, side) := by simp [idx3]
        simp only [w, hne, ↓reduceIte]; exact (hidx0 _).2.1
      | 3 =>
        have hne : idx3 3 ≠ (0, side) := by simp [idx3]
        simp only [w, hne, ↓reduceIte]; exact (hidx0 _).2.1
    have hM_eq : (Matrix.of fun (i j : Fin 4) =>
        if _h : j.val = 0 then u0_vec i else c345 i ⟨j.val - 1, by omega⟩) =
        Matrix.of fun m k => w (idx3 k) * ((L (idx3 k)).1 + (m.val : ℝ) * (L (idx3 k)).2) ^ 3 := by
      ext i j; match j with
      | 0 => simp [u0_vec, w, idx3]
      | 1 => simp [c345, w, idx3]
      | 2 => simp [c345, w, idx3]
      | 3 => simp [c345, w, idx3]
    rw [hM_eq]
    exact (binary_power_matrix_bijective idx3 hinj3 hw hsep0).1
  have hdet5 : (Matrix.of fun (i j : Fin 5) =>
      if h0 : j.val = 0 then b1_vec i else if _h1 : j.val = 1 then b2_vec i else c678 i ⟨j.val - 2, by omega⟩).det ≠ 0 := by
    let idx4 : Fin 5 → Idx := ![(1, side), (2, side), (0, !side), (1, !side), (2, !side)]
    have hinj4 : Function.Injective idx4 := by
      intro a b hab
      fin_cases a <;> fin_cases b <;> try rfl
      all_goals simp [idx4] at hab
    let w : Idx → ℝ := fun idx =>
      if idx = (1, side) then nc (1, side) / (c_g 1 ^ 5 * r0 1 ^ 4)
      else if idx = (2, side) then nc (2, side) / (c_g 2 ^ 5 * r0 2 ^ 4)
      else nc idx
    have hw : ∀ k : Fin 5, w (idx4 k) ≠ 0 := by
      intro k; match k with
      | 0 =>
        simp only [idx4, Matrix.cons_val_zero, w, ↓reduceIte]
        exact div_ne_zero (hidx0 (1, side)).2.1 (mul_ne_zero (pow_ne_zero 5 (hc_ne 1)) (pow_ne_zero 4 (hr0_ne 1)))
      | 1 =>
        have h1 : idx4 1 = (2, side) := rfl
        rw [h1]; simp only [w, Prod.mk.injEq, Fin.reduceEq, false_and, ↓reduceIte]
        exact div_ne_zero (hidx0 (2, side)).2.1 (mul_ne_zero (pow_ne_zero 5 (hc_ne 2)) (pow_ne_zero 4 (hr0_ne 2)))
      | 2 =>
        have hne1 : idx4 2 ≠ (1, side) := by simp [idx4]
        have hne2 : idx4 2 ≠ (2, side) := by simp [idx4]
        simp only [w, hne1, hne2, ↓reduceIte]; exact (hidx0 _).2.1
      | 3 =>
        have hne1 : idx4 3 ≠ (1, side) := by simp [idx4]
        have hne2 : idx4 3 ≠ (2, side) := by simp [idx4]
        simp only [w, hne1, hne2, ↓reduceIte]; exact (hidx0 _).2.1
      | 4 =>
        have hne1 : idx4 4 ≠ (1, side) := by simp [idx4]
        have hne2 : idx4 4 ≠ (2, side) := by simp [idx4]
        simp only [w, hne1, hne2, ↓reduceIte]; exact (hidx0 _).2.1
    have hM_eq : (Matrix.of fun (i j : Fin 5) =>
        if h0 : j.val = 0 then b1_vec i else if _h1 : j.val = 1 then b2_vec i else c678 i ⟨j.val - 2, by omega⟩) =
        Matrix.of fun m k => w (idx4 k) * ((L (idx4 k)).1 + (m.val : ℝ) * (L (idx4 k)).2) ^ 4 := by
      ext i j; match j with
      | 0 => simp [b1_vec, w, idx4]
      | 1 => simp [b2_vec, w, idx4]
      | 2 => simp [c678, w, idx4]
      | 3 => simp [c678, w, idx4]
      | 4 => simp [c678, w, idx4]
    rw [hM_eq]
    exact (binary_power_matrix_bijective idx4 hinj4 hw hsep0).1
  obtain ⟨μ, ν₁, ν₂, _, _, _, hdet_ne⟩ := exists_nonzero_det_trilinear M u0_vec b1_vec b2_vec c345 c678
    -- hcol0_indep
    (fun μ ν₁ ν₂ i => by
      change M μ ν₁ ν₂ i ⟨(0 : Fin 3).val, by omega⟩ = M μ 0 0 i ⟨(0 : Fin 3).val, by omega⟩
      rw [hM_col_lt3, hM_col_lt3]
      congr 1; apply Finset.sum_congr rfl; intro k _
      rw [hjet_val μ ν₁ ν₂ 0 k, hjet_val μ 0 0 0 k]
      match k with | 0 | 1 | 2 | 3 | 4 => simp)
    -- hcol0_lin
    (fun μ i => by
      have hi : (⟨i.val, by omega⟩ : Fin 9).val < 4 := i.isLt
      change M μ 0 0 ⟨i.val, by omega⟩ ⟨(0 : Fin 3).val, by omega⟩ =
        M 0 0 0 ⟨i.val, by omega⟩ ⟨(0 : Fin 3).val, by omega⟩ + μ * u0_vec i
      rw [hM_col_lt3, hM_col_lt3, hLF_top_indep_μ μ _ hi]
      have hsJ03_μ := deriv_F_map_sJ03_top side hη0 hη1 j3₀ (j4_μ μ) d3₀ (d4_μ μ) hi
      have hsJ03_0 := deriv_F_map_sJ03_top side hη0 hη1 j3₀ (j4_μ 0) d3₀ (d4_μ 0) hi
      have hsJ4_μ := deriv_F_map_sJ4 side hη0 hη1 j3₀ (j4_μ μ) d3₀ (d4_μ μ) 0 ⟨i.val, by omega⟩
      have hsJ4_0 := deriv_F_map_sJ4 side hη0 hη1 j3₀ (j4_μ 0) d3₀ (d4_μ 0) 0 ⟨i.val, by omega⟩
      simp only [hi, ↓reduceIte] at hsJ4_μ hsJ4_0
      simp only [Fin.sum_univ_five, hjet_val, Matrix.cons_val_zero,
        hLF_top_indep_μ μ (sJ 0 0, 0) hi, hLF_top_indep_μ μ (sJ 0 1, 0) hi,
        hLF_top_indep_μ μ (sJ 0 2, 0) hi]
      change _ + (0 * _ + _ + _ + j4_μ μ 0 * L_F μ (sJ 0 3, 0) _ + 0 * L_F μ (sJ 0 4, 0) _) =
        _ + (0 * _ + _ + _ + j4_μ 0 0 * L_F 0 (sJ 0 3, 0) _ + 0 * L_F 0 (sJ 0 4, 0) _) + μ * u0_vec i
      rw [show L_F μ (sJ 0 3, 0) ⟨i.val, by omega⟩ = _ from hsJ03_μ,
          show L_F 0 (sJ 0 3, 0) ⟨i.val, by omega⟩ = _ from hsJ03_0,
          show L_F μ (sJ 0 4, 0) ⟨i.val, by omega⟩ = 0 from hsJ4_μ,
          show L_F 0 (sJ 0 4, 0) ⟨i.val, by omega⟩ = 0 from hsJ4_0]
      simp only [j4_μ, Matrix.cons_val_zero, zero_mul, add_zero, mul_zero]
      have hsimp : (μ * (c_g 0 ^ 5 * r0 0 ^ 4)) * (nc (0, side) * (σ_g 0 / (c_g 0 ^ 4 * r0 0 ^ 3)) *
          ((L (0, side)).1 + (i.val : ℝ) * (L (0, side)).2) ^ 3) = μ * u0_vec i := by
        dsimp [u0_vec]; field_simp [hc_ne 0, hr0_ne 0]
      have hr0_0 : (1 : ℝ) = r0 0 := by simp [r0]
      have hcg_0 : axisCos (b₀ (0, side)) (givenAng₀ side 0) = c_g 0 := rfl
      have hσg_0 : axisSign (b₀ (0, side)) = σ_g 0 := rfl
      dsimp only [nc, L] at hsimp
      rw [hr0_0, hcg_0, hσg_0]
      linarith)
    -- hcol1_lin
    (fun μ ν₁ ν₂ i => by
      change M μ ν₁ ν₂ i ⟨(1 : Fin 3).val, by omega⟩ =
        M μ 0 0 i ⟨(1 : Fin 3).val, by omega⟩ + ν₁ * if h : i.val < 4 then 0 else b1_vec ⟨i.val - 4, by omega⟩
      rw [hM_col_lt3, hM_col_lt3]
      have hsJ4 := deriv_F_map_sJ4 side hη0 hη1 j3₀ (j4_μ μ) d3₀ (d4_μ μ) 1 i
      simp only [Fin.sum_univ_five, hjet_val, Matrix.cons_val_one]
      change _ + (_ + _ + _ + _ + ν₁ * L_F μ (sJ 1 4, 0) i) =
        _ + (_ + _ + _ + _ + 0 * L_F μ (sJ 1 4, 0) i) + _
      rw [show L_F μ (sJ 1 4, 0) i = _ from hsJ4]
      by_cases hi : i.val < 4
      · simp [hi]
      · simp only [hi, ↓reduceIte, ↓reduceDIte, b1_vec]; ring)
    -- hcol2_lin
    (fun μ ν₁ ν₂ i => by
      change M μ ν₁ ν₂ i ⟨(2 : Fin 3).val, by omega⟩ =
        M μ 0 0 i ⟨(2 : Fin 3).val, by omega⟩ + ν₂ * if h : i.val < 4 then 0 else b2_vec ⟨i.val - 4, by omega⟩
      rw [hM_col_lt3, hM_col_lt3]
      have hsJ4 := deriv_F_map_sJ4 side hη0 hη1 j3₀ (j4_μ μ) d3₀ (d4_μ μ) 2 i
      simp only [Fin.sum_univ_five, hjet_val, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
      change _ + (_ + _ + _ + _ + ν₂ * L_F μ (sJ 2 4, 0) i) =
        _ + (_ + _ + _ + _ + 0 * L_F μ (sJ 2 4, 0) i) + _
      rw [show L_F μ (sJ 2 4, 0) i = _ from hsJ4]
      by_cases hi : i.val < 4
      · simp [hi]
      · simp only [hi, ↓reduceIte, ↓reduceDIte, b2_vec]; ring)
    -- hcol345
    (fun μ ν₁ ν₂ k i => by
      rw [hM_col_ge3 μ ν₁ ν₂ ⟨k.val + 3, by omega⟩ (by simp)]
      exact deriv_F_map_col345_top side hη0 hη1 j3₀ (j4_μ μ) d3₀ (d4_μ μ) k i.isLt)
    -- hcol345_const
    (fun μ ν₁ ν₂ k i => by
      rw [hM_col_ge3 μ ν₁ ν₂ ⟨k.val + 3, by omega⟩ (by simp),
          hM_col_ge3 0 0 0 ⟨k.val + 3, by omega⟩ (by simp)]
      by_cases hi : i.val < 4
      · rw [deriv_F_map_col345_top side hη0 hη1 j3₀ (j4_μ μ) d3₀ (d4_μ μ) k hi,
            deriv_F_map_col345_top side hη0 hη1 j3₀ (j4_μ 0) d3₀ (d4_μ 0) k hi]
      · exact deriv_F_map_col345_bot_indep side hη0 hη1 j3₀ (j4_μ μ) (j4_μ 0) d3₀ (d4_μ μ) (d4_μ 0) k hi)
    -- hcol678_top
    (fun μ ν₁ ν₂ k i => by
      rw [hM_col_ge3 μ ν₁ ν₂ ⟨k.val + 6, by omega⟩ (by simp)]
      have h := deriv_F_map_col678 side hη0 hη1 j3₀ (j4_μ μ) d3₀ (d4_μ μ) k ⟨i.val, by omega⟩
      simpa [i.isLt] using h)
    -- hcol678_bot
    (fun μ ν₁ ν₂ k i => by
      rw [hM_col_ge3 μ ν₁ ν₂ ⟨k.val + 6, by omega⟩ (by simp)]
      have h := deriv_F_map_col678 side hη0 hη1 j3₀ (j4_μ μ) d3₀ (d4_μ μ) k ⟨i.val + 4, by omega⟩
      simpa [show ¬ (i.val + 4 < 4) by omega, c678] using h)
    hdet4 hdet5
  obtain ⟨A, hA⟩ := exists_cle_left_inv hdet_ne
  refine ⟨h_v μ ν₁ ν₂, j3₀, j4_μ μ, d3₀, d4_μ μ, hh_v μ ν₁ ν₂, hev_v μ ν₁ ν₂, hjets_v μ ν₁ ν₂, ?_, A, hA⟩
  rw [hproj_u μ, hjets_v μ ν₁ ν₂]
  exact hroot_μ μ

/-! ### Part 5: Unified sharpness theorem (`side = true` for norms, `side = false` for tables) -/

set_option maxHeartbeats 400000 in
private theorem sharp_generic_side (side : Bool) :
    ∃ (h₀ : P → ℝ) (ε : ℝ), StrongGauge h₀ ∧ Homogeneous h₀ ∧ 0 < ε ∧
      ∀ h : P → ℝ, StrongGauge h → Near h₀ h 5 ε →
        ∃ (h_free : P → ℝ) (ψ φ ℓ lam : Fin 3 → ℝ),
          StrongGauge h_free ∧ Homogeneous h_free ∧
          (∀ j : Fin 3, 0 < ℓ j) ∧
          (∀ j : Fin 3, 0 < lam j) ∧
          (∀ j : Fin 3,
            supportPt (if side then h_free else h) (ψ (j + 1)) -
              supportPt (if side then h_free else h) (ψ j) = ℓ j • direction (φ j)) ∧
          (∀ j : Fin 3,
            supportPt (if side then h else h_free) (φ (j - 1)) -
              supportPt (if side then h else h_free) (φ j) = lam j • direction (ψ j)) ∧
          (∀ j : Fin 3, inner ℝ (direction (ψ j)) (direction (φ j)) < 0) ∧
          (∀ j : Fin 3, 0 < inner ℝ (direction (ψ (j + 1))) (direction (φ j))) ∧
          (∀ j : Fin 3, axisCos (b₀ (j, false)) (ψ j) ≠ 0) ∧
          (∀ j : Fin 3, axisCos (b₀ (j, true)) (φ j) ≠ 0) ∧
          let X : Idx → P := fun i =>
            if i.2 then supportPt (if side then h else h_free) (φ i.1)
            else supportPt (if side then h_free else h) (ψ i.1)
          let d : Jet5 := fun i k =>
            if i.2 then
              graphJet5OfSupport (b₀ (i.1, true)) (φ i.1)
                (fun m => iteratedDeriv m.val ((if side then h else h_free) ∘ direction) (φ i.1)) k
            else
              graphJet5OfSupport (b₀ (i.1, false)) (ψ i.1)
                (fun m => iteratedDeriv m.val ((if side then h_free else h) ∘ direction) (ψ i.1)) k
          let dv := dDiag X b₀ d
          let ev := eEdge b₀ d
          (∀ j : Fin 3, schurDiag dv ev j = Moff dv ev j * Moff dv ev (j - 1) / Moff dv ev (j + 1)) ∧
          (∀ v : P,
            let x1 := linFormVec dv ev v
            let x2 := solveBlock4 dv ev (-rhs2 X b₀ d x1)
            R3 X b₀ d x1 = 0 ∧ R4 X b₀ d x1 x2 = 0) ∧
          (∃ v : P,
            let x1 := linFormVec dv ev v
            let x2 := solveBlock4 dv ev (-rhs2 X b₀ d x1)
            let x3 := solveBlock4 dv ev (-rhs3 X b₀ d x1 x2)
            R5 X b₀ d x1 x2 x3 ≠ 0) := by
  obtain ⟨η_g, hηg_pos, hreal_g_all⟩ := realize_even_jets_uniform givenBase_strong givenBase_hom
  obtain ⟨η_f, hηf_pos, hreal_f_all⟩ := realize_even_jets_uniform (freeHexBase_strong side) (freeHexBase_hom side)
  have hsep_g : ∀ i j : Fin 3, i ≠ j →
      1 / 2 ≤ ‖direction (givenAng₀ side i) - direction (givenAng₀ side j)‖ ∧
      1 / 2 ≤ ‖direction (givenAng₀ side i) + direction (givenAng₀ side j)‖ := fun i j hij =>
    ⟨by linarith [(givenAng₀_sep side i j hij).1], by linarith [(givenAng₀_sep side i j hij).2]⟩
  let η : ℝ := min (1 / 8) (min (η_g / 8) (η_f / 40))
  have hη0 : 0 < η := by positivity
  have hη1 : η < 1 / 4 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have h3η : 3 * η < η_g := by
    have : η ≤ η_g / 8 := (min_le_right _ _).trans (min_le_left _ _)
    linarith
  have h15η : 15 * η < η_f / 2 := by
    have : η ≤ η_f / 40 := (min_le_right _ _).trans (min_le_right _ _)
    linarith
  obtain ⟨h₀, j3₀, j4₀, d3₀, d4₀, hh₀, hev₀, hjets₀, hzero₀, hinv₀⟩ :=
    exists_invertible_base side hη0 hη1 h3η (hreal_g_all (givenAng₀ side) hsep_g)
  let J₀ : Jet5Ang := baseJ η j3₀ j4₀
  let u₀ : Fin 9 → ℝ := baseU side d3₀ d4₀
  let p₀ : Jet5Ang × (Fin 9 → ℝ) := (J₀, u₀)
  have hproj_u₀ : proj3 u₀ = givenAng₀ side := by
    funext j; simp [proj3, u₀, baseU, show j.val < 3 by omega]
  have hjets₀' : jets5 h₀ (proj3 u₀) = J₀ := by rw [hproj_u₀]; exact hjets₀
  rcases buildData_at_base side hη0 hη1 j3₀ j4₀ d3₀ d4₀ with
    ⟨hX0, hang0, hclen0, hidx0, hm0, hs20, hdet0, hρ0⟩
  rcases contDiffAt_F_map side hη0 hη1 j3₀ j4₀ d3₀ d4₀ with
    ⟨hsm_F, hαf_sm, hwf_sm, hqg_sm, hclen_sm, hd_sm, hdv_sm, hev_sm, hnc_sm⟩
  have hcont_θ (j : Fin 3) : ContinuousAt (fun p : Jet5Ang × (Fin 9 → ℝ) => (buildData side p.1 p.2).θ j) p₀ :=
    ((continuous_apply (⟨j.val, by omega⟩ : Fin 9)).comp continuous_snd).continuousAt
  have hcont_αf (j : Fin 3) : ContinuousAt (fun p : Jet5Ang × (Fin 9 → ℝ) => (buildData side p.1 p.2).α_f j) p₀ :=
    (hαf_sm j).continuousAt
  have hcont_wf (j : Fin 3) : ContinuousAt (fun p : Jet5Ang × (Fin 9 → ℝ) => (buildData side p.1 p.2).w_f j) p₀ :=
    (hwf_sm j).continuousAt
  have hcont_qg (j : Fin 3) : ContinuousAt (fun p : Jet5Ang × (Fin 9 → ℝ) => (buildData side p.1 p.2).q_g j) p₀ :=
    (hqg_sm j).continuousAt
  have hcont_clen (j : Fin 3) : ContinuousAt (fun p : Jet5Ang × (Fin 9 → ℝ) => (buildData side p.1 p.2).c_len j) p₀ :=
    (hclen_sm j).continuousAt
  have hcont_d (i : Idx) (k : Fin 5) : ContinuousAt (fun p : Jet5Ang × (Fin 9 → ℝ) => (buildData side p.1 p.2).d i k) p₀ :=
    (hd_sm i k).continuousAt
  have hcont_dv (i : Idx) : ContinuousAt (fun p : Jet5Ang × (Fin 9 → ℝ) => (buildData side p.1 p.2).dv i) p₀ :=
    (hdv_sm i).continuousAt
  have hcont_ev (i : Idx) : ContinuousAt (fun p : Jet5Ang × (Fin 9 → ℝ) => (buildData side p.1 p.2).ev i) p₀ :=
    (hev_sm i).continuousAt
  have hcont_nc (i : Idx) : ContinuousAt (fun p : Jet5Ang × (Fin 9 → ℝ) => normalCoeff (buildData side p.1 p.2).X b₀ i) p₀ :=
    (hnc_sm i).continuousAt
  have hopen_ev : ∀ᶠ p : Jet5Ang × (Fin 9 → ℝ) in 𝓝 p₀,
      let B := buildData side p.1 p.2
      det2 (direction (B.θ 1)) (direction (B.θ 2)) ≠ 0 ∧
      (∀ j : Fin 3, 0 < B.c_len j) ∧
      (∀ j : Fin 3, 0 < inner ℝ (direction (freeAng₀ side j))
        (if side then B.q_g (j - 1) - B.q_g j else B.q_g (j + 1) - B.q_g j)) ∧
      (∀ j : Fin 3, inner ℝ (direction (B.ang (j, false))) (direction (B.ang (j, true))) < 0) ∧
      (∀ j : Fin 3, 0 < inner ℝ (direction (B.ang (j + 1, false))) (direction (B.ang (j, true)))) ∧
      (∀ i : Idx, axisCos (b₀ i) (B.ang i) ≠ 0 ∧ B.ev i ≠ 0 ∧ normalCoeff B.X b₀ i ≠ 0 ∧ B.dv i ≠ 0) ∧
      (∀ j : Fin 3, Moff B.dv B.ev j ≠ 0) ∧
      schurDiag B.dv B.ev 2 ≠ 0 ∧
      ((linForm B.dv B.ev (0, !side)).1 ≠ 0 ∨ (linForm B.dv B.ev (0, !side)).2 ≠ 0) ∧
      (∀ i j : Fin 3, i ≠ j →
        1 / 2 ≤ ‖direction (B.α_f i) - direction (B.α_f j)‖ ∧
        1 / 2 ≤ ‖direction (B.α_f i) + direction (B.α_f j)‖) ∧
      (∀ j : Fin 3,
        let h0f := inner ℝ (B.w_f j) (direction (B.α_f j))
        let h1f := inner ℝ (B.w_f j) (rot90 (direction (B.α_f j)))
        let ρf := -1 / (axisCos (b₀ (j, !side)) (B.α_f j) ^ 3 * B.d (j, !side) 1)
        |h0f - freeHexBase side (direction (B.α_f j))| < η_f ∧
        |h1f - deriv (freeHexBase side ∘ direction) (B.α_f j)| < η_f ∧
        |(ρf - h0f) - iteratedDeriv 2 (freeHexBase side ∘ direction) (B.α_f j)| < η_f) := by
    have hdir_c : Continuous direction := direction_smooth.continuous
    have hrot_c : Continuous rot90 := by
      have hL : ContDiff ℝ ∞ rot90 := by
        have : rot90 = (LinearMap.toContinuousLinearMap
            { toFun := rot90
              map_add' := fun u v => by ext c; fin_cases c <;> (simp [rot90_apply]; try ring)
              map_smul' := fun a u => by ext c; fin_cases c <;> simp [rot90_apply] } : P →L[ℝ] P) := rfl
        rw [this]; exact ContinuousLinearMap.contDiff _
      exact hL.continuous
    have hac_c (b : Bool) : Continuous (axisCos b) := by
      cases b <;> [exact Real.continuous_sin; exact Real.continuous_cos]
    have hcont_ang' (i : Idx) : ContinuousAt (fun p : Jet5Ang × (Fin 9 → ℝ) => (buildData side p.1 p.2).ang i) p₀ := by
      by_cases hm : i.2 = side
      · have : (fun p : Jet5Ang × (Fin 9 → ℝ) => (buildData side p.1 p.2).ang i) =
            fun p => (buildData side p.1 p.2).θ i.1 := funext fun _ => by simp [buildData, hm]
        rw [this]; exact hcont_θ i.1
      · have : (fun p : Jet5Ang × (Fin 9 → ℝ) => (buildData side p.1 p.2).ang i) =
            fun p => (buildData side p.1 p.2).α_f i.1 := funext fun _ => by simp [buildData, hm]
        rw [this]; exact hcont_αf i.1
    have h1 : ∀ᶠ p : Jet5Ang × (Fin 9 → ℝ) in 𝓝 p₀,
        det2 (direction ((buildData side p.1 p.2).θ 1)) (direction ((buildData side p.1 p.2).θ 2)) ≠ 0 := by
      have hcoord (c : Fin 2) : Continuous (fun v : P => v c) :=
        (EuclideanSpace.proj c).continuous
      have hct : ContinuousAt (fun p : Jet5Ang × (Fin 9 → ℝ) =>
          det2 (direction ((buildData side p.1 p.2).θ 1)) (direction ((buildData side p.1 p.2).θ 2))) p₀ := by
        unfold det2
        exact (((hcoord 0).comp hdir_c).continuousAt.comp (hcont_θ 1) |>.mul
          (((hcoord 1).comp hdir_c).continuousAt.comp (hcont_θ 2))).sub
          (((hcoord 1).comp hdir_c).continuousAt.comp (hcont_θ 1) |>.mul
          (((hcoord 0).comp hdir_c).continuousAt.comp (hcont_θ 2)))
      apply hct.eventually_ne
      have ht1 : (buildData side p₀.1 p₀.2).θ 1 = givenAng₀ side 1 := by simp [p₀, u₀, buildData, baseU]
      have ht2 : (buildData side p₀.1 p₀.2).θ 2 = givenAng₀ side 2 := by simp [p₀, u₀, buildData, baseU]
      rw [ht1, ht2]; have hsq : 0 < √3 := by positivity
      cases side
      · simp [givenAng₀, det2, direction, cos_ψ₀.2.1, cos_ψ₀.2.2, sin_ψ₀.2.1, sin_ψ₀.2.2]; nlinarith
      · simp [givenAng₀, det2, direction, cos_φ₀.2.1, cos_φ₀.2.2, sin_φ₀.2.1, sin_φ₀.2.2]
    have h2 : ∀ᶠ p : Jet5Ang × (Fin 9 → ℝ) in 𝓝 p₀, ∀ j : Fin 3, 0 < (buildData side p.1 p.2).c_len j := by
      rw [eventually_all]; intro j
      exact (hcont_clen j).eventually (lt_mem_nhds (by dsimp only [p₀, J₀, u₀]; rw [hclen0 j]; positivity))
    have h3 : ∀ᶠ p : Jet5Ang × (Fin 9 → ℝ) in 𝓝 p₀, ∀ j : Fin 3,
        0 < inner ℝ (direction (freeAng₀ side j))
          (if side then (buildData side p.1 p.2).q_g (j - 1) - (buildData side p.1 p.2).q_g j
           else (buildData side p.1 p.2).q_g (j + 1) - (buildData side p.1 p.2).q_g j) := by
      rw [eventually_all]; intro j
      have hct : ContinuousAt (fun p : Jet5Ang × (Fin 9 → ℝ) =>
          inner ℝ (direction (freeAng₀ side j))
            (if side then (buildData side p.1 p.2).q_g (j - 1) - (buildData side p.1 p.2).q_g j
             else (buildData side p.1 p.2).q_g (j + 1) - (buildData side p.1 p.2).q_g j)) p₀ := by
        cases side
        · exact continuousAt_const.inner ((hcont_qg (j + 1)).sub (hcont_qg j))
        · exact continuousAt_const.inner ((hcont_qg (j - 1)).sub (hcont_qg j))
      apply hct.eventually (lt_mem_nhds _)
      cases side
      · have hq (k : Fin 3) : (buildData false p₀.1 p₀.2).q_g k = direction (ψ₀ k) := by
          simpa [p₀, J₀, u₀, buildData] using (hX0 k).1
        simp only [Bool.false_eq_true, ↓reduceIte, freeAng₀, hq, eq_chord_base, inner_smul_right,
          real_inner_self_eq_norm_sq]
        have hn : ‖direction (φ₀ j)‖ = 1 := by
          simp [EuclideanSpace.norm_eq, Fin.sum_univ_two, direction, Real.cos_sq_add_sin_sq]
        rw [hn]; positivity
      · have hq (k : Fin 3) : (buildData true p₀.1 p₀.2).q_g k = direction (φ₀ k) := by
          simpa [p₀, J₀, u₀, buildData] using (hX0 k).2
        simp only [↓reduceIte, freeAng₀, hq, eq_jump_base, inner_smul_right, real_inner_self_eq_norm_sq]
        have hn : ‖direction (ψ₀ j)‖ = 1 := by
          simp [EuclideanSpace.norm_eq, Fin.sum_univ_two, direction, Real.cos_sq_add_sin_sq]
        rw [hn]; positivity
    have h4 : ∀ᶠ p : Jet5Ang × (Fin 9 → ℝ) in 𝓝 p₀, ∀ j : Fin 3,
        inner ℝ (direction ((buildData side p.1 p.2).ang (j, false)))
          (direction ((buildData side p.1 p.2).ang (j, true))) < 0 := by
      rw [eventually_all]; intro j
      have hct : ContinuousAt (fun p : Jet5Ang × (Fin 9 → ℝ) =>
          inner ℝ (direction ((buildData side p.1 p.2).ang (j, false)))
            (direction ((buildData side p.1 p.2).ang (j, true)))) p₀ :=
        (hdir_c.continuousAt.comp (hcont_ang' (j, false))).inner (hdir_c.continuousAt.comp (hcont_ang' (j, true)))
      apply hct.eventually (gt_mem_nhds _)
      dsimp only [p₀, J₀, u₀]; rw [(hang0 j).1, (hang0 j).2]
      have hsq : 0 < √3 := by positivity
      fin_cases j <;>
        simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, direction,
          cos_ψ₀.1, cos_ψ₀.2.1, cos_ψ₀.2.2, sin_ψ₀.1, sin_ψ₀.2.1, sin_ψ₀.2.2,
          cos_φ₀.1, cos_φ₀.2.1, cos_φ₀.2.2, sin_φ₀.1, sin_φ₀.2.1, sin_φ₀.2.2] <;>
        nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]
    have h5 : ∀ᶠ p : Jet5Ang × (Fin 9 → ℝ) in 𝓝 p₀, ∀ j : Fin 3,
        0 < inner ℝ (direction ((buildData side p.1 p.2).ang (j + 1, false)))
          (direction ((buildData side p.1 p.2).ang (j, true))) := by
      rw [eventually_all]; intro j
      have hct : ContinuousAt (fun p : Jet5Ang × (Fin 9 → ℝ) =>
          inner ℝ (direction ((buildData side p.1 p.2).ang (j + 1, false)))
            (direction ((buildData side p.1 p.2).ang (j, true)))) p₀ :=
        (hdir_c.continuousAt.comp (hcont_ang' (j + 1, false))).inner (hdir_c.continuousAt.comp (hcont_ang' (j, true)))
      apply hct.eventually (lt_mem_nhds _)
      dsimp only [p₀, J₀, u₀]; rw [(hang0 (j + 1)).1, (hang0 j).2]
      have hsq : 0 < √3 := by positivity
      fin_cases j <;>
        simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, direction,
          cos_ψ₀.1, cos_ψ₀.2.1, cos_ψ₀.2.2, sin_ψ₀.1, sin_ψ₀.2.1, sin_ψ₀.2.2,
          cos_φ₀.1, cos_φ₀.2.1, cos_φ₀.2.2, sin_φ₀.1, sin_φ₀.2.1, sin_φ₀.2.2] <;>
        nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]
    have h6 : ∀ᶠ p : Jet5Ang × (Fin 9 → ℝ) in 𝓝 p₀, ∀ i : Idx,
        axisCos (b₀ i) ((buildData side p.1 p.2).ang i) ≠ 0 ∧
        (buildData side p.1 p.2).ev i ≠ 0 ∧
        normalCoeff (buildData side p.1 p.2).X b₀ i ≠ 0 ∧
        (buildData side p.1 p.2).dv i ≠ 0 := by
      rw [eventually_all]; intro ⟨j, m⟩
      refine (((hac_c (b₀ (j, m))).continuousAt.comp (hcont_ang' (j, m))).eventually_ne ?_).and
        (((hcont_ev (j, m)).eventually_ne (hidx0 (j, m)).1).and
          (((hcont_nc (j, m)).eventually_ne (hidx0 (j, m)).2.1).and
            ((hcont_dv (j, m)).eventually_ne (hidx0 (j, m)).2.2)))
      dsimp only [p₀, J₀, u₀, Function.comp_apply]; cases m
      · rw [(hang0 j).1]; exact axisCos_givenAng₀_ne false j
      · rw [(hang0 j).2]; exact axisCos_givenAng₀_ne true j
    have h7 : ∀ᶠ p : Jet5Ang × (Fin 9 → ℝ) in 𝓝 p₀, ∀ j : Fin 3,
        Moff (buildData side p.1 p.2).dv (buildData side p.1 p.2).ev j ≠ 0 := by
      rw [eventually_all]; intro j
      have hct : ContinuousAt (fun p : Jet5Ang × (Fin 9 → ℝ) =>
          Moff (buildData side p.1 p.2).dv (buildData side p.1 p.2).ev j) p₀ :=
        ((hcont_ev (j, false)).neg.mul (hcont_ev (j, true))).div (hcont_dv (j, true)) (hidx0 (j, true)).2.2
      exact hct.eventually_ne (hm0 j)
    have h8 : ∀ᶠ p : Jet5Ang × (Fin 9 → ℝ) in 𝓝 p₀,
        schurDiag (buildData side p.1 p.2).dv (buildData side p.1 p.2).ev 2 ≠ 0 := by
      have hct : ContinuousAt (fun p : Jet5Ang × (Fin 9 → ℝ) =>
          schurDiag (buildData side p.1 p.2).dv (buildData side p.1 p.2).ev 2) p₀ :=
        ((hcont_dv (2, false)).sub (((hcont_ev (2, false)).pow 2).div (hcont_dv (2, true)) (hidx0 (2, true)).2.2)).sub
          (((hcont_ev (2 - 1, true)).pow 2).div (hcont_dv (2 - 1, true)) (hidx0 (2 - 1, true)).2.2)
      exact hct.eventually_ne hs20
    have h9 : ∀ᶠ p : Jet5Ang × (Fin 9 → ℝ) in 𝓝 p₀,
        (linForm (buildData side p.1 p.2).dv (buildData side p.1 p.2).ev (0, !side)).1 ≠ 0 ∨
        (linForm (buildData side p.1 p.2).dv (buildData side p.1 p.2).ev (0, !side)).2 ≠ 0 := by
      have hct_L0 : ContinuousAt (fun p : Jet5Ang × (Fin 9 → ℝ) =>
          linForm (buildData side p.1 p.2).dv (buildData side p.1 p.2).ev (0, !side)) p₀ := by
        cases side
        · have h1 : ContinuousAt (fun p : Jet5Ang × (Fin 9 → ℝ) =>
              -((buildData false p.1 p.2).ev (0, false) * 1 + (buildData false p.1 p.2).ev (0, true) * 0) /
                (buildData false p.1 p.2).dv (0, true)) p₀ :=
            (((hcont_ev (0, false)).mul continuousAt_const).add ((hcont_ev (0, true)).mul continuousAt_const)).neg.div
              (hcont_dv (0, true)) (hidx0 (0, true)).2.2
          have h2 : ContinuousAt (fun p : Jet5Ang × (Fin 9 → ℝ) =>
              -((buildData false p.1 p.2).ev (0, false) * 0 + (buildData false p.1 p.2).ev (0, true) * 1) /
                (buildData false p.1 p.2).dv (0, true)) p₀ :=
            (((hcont_ev (0, false)).mul continuousAt_const).add ((hcont_ev (0, true)).mul continuousAt_const)).neg.div
              (hcont_dv (0, true)) (hidx0 (0, true)).2.2
          simpa [linForm, linFormPos] using h1.prodMk h2
        · simpa [linForm, linFormPos] using (continuousAt_const (y := ((1 : ℝ), (0 : ℝ))))
      have hnz0 : (linForm (buildData side p₀.1 p₀.2).dv (buildData side p₀.1 p₀.2).ev (0, !side)).1 ≠ 0 ∨
          (linForm (buildData side p₀.1 p₀.2).dv (buildData side p₀.1 p₀.2).ev (0, !side)).2 ≠ 0 := by
        have hdet := hdet0 (0, !side) (0, side) (by intro h; cases side <;> simp at h)
        by_contra h; push Not at h; rw [h.1, h.2] at hdet; simp at hdet
      rcases hnz0 with hL1 | hL2
      · exact ((continuous_fst.continuousAt.comp hct_L0).eventually_ne hL1).mono fun _ h => Or.inl h
      · exact ((continuous_snd.continuousAt.comp hct_L0).eventually_ne hL2).mono fun _ h => Or.inr h
    have h10 : ∀ᶠ p : Jet5Ang × (Fin 9 → ℝ) in 𝓝 p₀, ∀ i j : Fin 3, i ≠ j →
        1 / 2 ≤ ‖direction ((buildData side p.1 p.2).α_f i) - direction ((buildData side p.1 p.2).α_f j)‖ ∧
        1 / 2 ≤ ‖direction ((buildData side p.1 p.2).α_f i) + direction ((buildData side p.1 p.2).α_f j)‖ := by
      rw [eventually_all]; intro i; rw [eventually_all]; intro j
      by_cases hij : i = j
      · exact Eventually.of_forall fun _ h => absurd hij h
      · have hct1 : ContinuousAt (fun p : Jet5Ang × (Fin 9 → ℝ) =>
            ‖direction ((buildData side p.1 p.2).α_f i) - direction ((buildData side p.1 p.2).α_f j)‖) p₀ :=
          ((hdir_c.continuousAt.comp (hcont_αf i)).sub (hdir_c.continuousAt.comp (hcont_αf j))).norm
        have hct2 : ContinuousAt (fun p : Jet5Ang × (Fin 9 → ℝ) =>
            ‖direction ((buildData side p.1 p.2).α_f i) + direction ((buildData side p.1 p.2).α_f j)‖) p₀ :=
          ((hdir_c.continuousAt.comp (hcont_αf i)).add (hdir_c.continuousAt.comp (hcont_αf j))).norm
        have hα0 (k : Fin 3) : (buildData side p₀.1 p₀.2).α_f k = freeAng₀ side k := by
          cases side
          · exact (hang0 k).2
          · exact (hang0 k).1
        have hsep_f := givenAng₀_sep (!side) i j hij
        have hfree_eq (k : Fin 3) : freeAng₀ side k = givenAng₀ (!side) k := by cases side <;> rfl
        have hgt1 : (1 / 2 : ℝ) < ‖direction ((buildData side p₀.1 p₀.2).α_f i) -
            direction ((buildData side p₀.1 p₀.2).α_f j)‖ := by
          rw [hα0 i, hα0 j, hfree_eq i, hfree_eq j]; linarith [hsep_f.1]
        have hgt2 : (1 / 2 : ℝ) < ‖direction ((buildData side p₀.1 p₀.2).α_f i) +
            direction ((buildData side p₀.1 p₀.2).α_f j)‖ := by
          rw [hα0 i, hα0 j, hfree_eq i, hfree_eq j]; linarith [hsep_f.2]
        exact ((hct1.eventually (lt_mem_nhds hgt1)).and (hct2.eventually (lt_mem_nhds hgt2))).mono
          fun _ h _ => ⟨h.1.le, h.2.le⟩
    have h11 : ∀ᶠ p : Jet5Ang × (Fin 9 → ℝ) in 𝓝 p₀, ∀ j : Fin 3,
        let B := buildData side p.1 p.2
        let h0f := inner ℝ (B.w_f j) (direction (B.α_f j))
        let h1f := inner ℝ (B.w_f j) (rot90 (direction (B.α_f j)))
        let ρf := -1 / (axisCos (b₀ (j, !side)) (B.α_f j) ^ 3 * B.d (j, !side) 1)
        |h0f - freeHexBase side (direction (B.α_f j))| < η_f ∧
        |h1f - deriv (freeHexBase side ∘ direction) (B.α_f j)| < η_f ∧
        |(ρf - h0f) - iteratedDeriv 2 (freeHexBase side ∘ direction) (B.α_f j)| < η_f := by
      rw [eventually_all]; intro j
      have hf_sm : ContDiff ℝ ∞ (freeHexBase side ∘ direction) :=
        strongGauge_comp_dir_smooth (freeHexBase_strong side)
      have hα0 : (buildData side p₀.1 p₀.2).α_f j = freeAng₀ side j := by
        cases side
        · exact (hang0 j).2
        · exact (hang0 j).1
      have hw0 : (buildData side p₀.1 p₀.2).w_f j = direction (freeAng₀ side j) := by
        cases side
        · exact (hX0 j).2
        · exact (hX0 j).1
      have hct_h0f : ContinuousAt (fun p : Jet5Ang × (Fin 9 → ℝ) =>
          inner ℝ ((buildData side p.1 p.2).w_f j) (direction ((buildData side p.1 p.2).α_f j))) p₀ :=
        (hcont_wf j).inner (hdir_c.continuousAt.comp (hcont_αf j))
      have hct_h1f : ContinuousAt (fun p : Jet5Ang × (Fin 9 → ℝ) =>
          inner ℝ ((buildData side p.1 p.2).w_f j) (rot90 (direction ((buildData side p.1 p.2).α_f j)))) p₀ :=
        (hcont_wf j).inner (hrot_c.continuousAt.comp (hdir_c.continuousAt.comp (hcont_αf j)))
      have hd1_ne : (buildData side p₀.1 p₀.2).d (j, !side) 1 ≠ 0 := by
        intro h0
        have hdv0 : (buildData side p₀.1 p₀.2).dv (j, !side) = 0 := by
          change normalCoeff _ b₀ (j, !side) * (buildData side p₀.1 p₀.2).d (j, !side) 1 = 0
          rw [h0, mul_zero]
        exact (hidx0 (j, !side)).2.2 hdv0
      have hac_ne : axisCos (b₀ (j, !side)) ((buildData side p₀.1 p₀.2).α_f j) ≠ 0 := by
        rw [hα0]; cases side
        · exact axisCos_givenAng₀_ne true j
        · exact axisCos_givenAng₀_ne false j
      have hct_ρf : ContinuousAt (fun p : Jet5Ang × (Fin 9 → ℝ) =>
          -1 / (axisCos (b₀ (j, !side)) ((buildData side p.1 p.2).α_f j) ^ 3 *
            (buildData side p.1 p.2).d (j, !side) 1)) p₀ :=
        continuousAt_const.div
          ((((hac_c _).continuousAt.comp (hcont_αf j)).pow 3).mul (hcont_d (j, !side) 1))
          (mul_ne_zero (pow_ne_zero 3 hac_ne) hd1_ne)
      have hct_f0 : ContinuousAt (fun p : Jet5Ang × (Fin 9 → ℝ) =>
          freeHexBase side (direction ((buildData side p.1 p.2).α_f j))) p₀ :=
        hf_sm.continuous.continuousAt.comp (hcont_αf j)
      have hct_f1 : ContinuousAt (fun p : Jet5Ang × (Fin 9 → ℝ) =>
          deriv (freeHexBase side ∘ direction) ((buildData side p.1 p.2).α_f j)) p₀ :=
        (hf_sm.continuous_iteratedDeriv 1 (by simp)).continuousAt.comp (hcont_αf j) |>.congr
          (Eventually.of_forall fun p => by simp [iteratedDeriv_one])
      have hct_f2 : ContinuousAt (fun p : Jet5Ang × (Fin 9 → ℝ) =>
          iteratedDeriv 2 (freeHexBase side ∘ direction) ((buildData side p.1 p.2).α_f j)) p₀ :=
        (hf_sm.continuous_iteratedDeriv 2 (by simp)).continuousAt.comp (hcont_αf j)
      have hjets_f := freeHexBase_jets side j
      have hdir_norm : ‖direction (freeAng₀ side j)‖ = 1 := by
        simp [EuclideanSpace.norm_eq, Fin.sum_univ_two, direction, Real.cos_sq_add_sin_sq]
      have hdir_orth : inner ℝ (direction (freeAng₀ side j)) (rot90 (direction (freeAng₀ side j))) = 0 := by
        simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, direction, rot90_apply]; ring
      have hev0 : |inner ℝ ((buildData side p₀.1 p₀.2).w_f j) (direction ((buildData side p₀.1 p₀.2).α_f j)) -
          freeHexBase side (direction ((buildData side p₀.1 p₀.2).α_f j))| < η_f := by
        rw [hα0, hw0, real_inner_self_eq_norm_sq, hdir_norm, hjets_f.1]; simpa using hηf_pos
      have hev1 : |inner ℝ ((buildData side p₀.1 p₀.2).w_f j) (rot90 (direction ((buildData side p₀.1 p₀.2).α_f j))) -
          deriv (freeHexBase side ∘ direction) ((buildData side p₀.1 p₀.2).α_f j)| < η_f := by
        rw [hα0, hw0, hdir_orth, hjets_f.2.1]; simpa using hηf_pos
      have hev2 : |(-1 / (axisCos (b₀ (j, !side)) ((buildData side p₀.1 p₀.2).α_f j) ^ 3 *
            (buildData side p₀.1 p₀.2).d (j, !side) 1) -
          inner ℝ ((buildData side p₀.1 p₀.2).w_f j) (direction ((buildData side p₀.1 p₀.2).α_f j))) -
          iteratedDeriv 2 (freeHexBase side ∘ direction) ((buildData side p₀.1 p₀.2).α_f j)| < η_f := by
        rw [hα0, hw0, real_inner_self_eq_norm_sq, hdir_norm, hjets_f.2.2]
        have hρ_b := (hρ0 j).2
        have : -1 / (axisCos (b₀ (j, !side)) (freeAng₀ side j) ^ 3 * (buildData side p₀.1 p₀.2).d (j, !side) 1) -
            1 ^ 2 - 3 =
            -1 / (axisCos (b₀ (j, !side)) (freeAng₀ side j) ^ 3 * (buildData side p₀.1 p₀.2).d (j, !side) 1) - 4 := by
          ring
        rw [this]; linarith
      exact (((hct_h0f.sub hct_f0).abs.eventually (gt_mem_nhds hev0)).and
        (((hct_h1f.sub hct_f1).abs.eventually (gt_mem_nhds hev1)).and
          (((hct_ρf.sub hct_h0f).sub hct_f2).abs.eventually (gt_mem_nhds hev2))))
    exact h1.and (h2.and (h3.and (h4.and (h5.and (h6.and (h7.and (h8.and (h9.and (h10.and h11)))))))))
  obtain ⟨r_open, hr_open_pos, hr_open⟩ := Metric.eventually_nhds_iff.mp hopen_ev
  have hjets0_cont : ContinuousAt (fun u : Fin 9 → ℝ => jets5 h₀ (proj3 u)) u₀ :=
    ((hasFDerivAt_jets5 (strongGauge_comp_dir_smooth hh₀) (proj3 u₀)).comp u₀ proj3.hasFDerivAt).continuousAt
  obtain ⟨δ_j, hδj_pos, hδj⟩ := Metric.continuousAt_iff.mp hjets0_cont (r_open / 2) (by positivity)
  let δ₀ : ℝ := min (r_open / 2) (δ_j / 2)
  have hδ₀_pos : 0 < δ₀ := by positivity
  obtain ⟨δ, ε_bn, hδ_pos, hδ_le, hε_bn_pos, hbn⟩ :=
    banach_newton_uniform (strongGauge_comp_dir_smooth hh₀)
      (by rw [hjets₀']; exact hsm_F) hzero₀ hinv₀ hδ₀_pos
  let ε : ℝ := min ε_bn (r_open / 4)
  have hε_pos : 0 < ε := by positivity
  refine ⟨h₀, ε, hh₀, hev₀, hε_pos, fun h hh hnear => ?_⟩
  have hnear_bn : Near h₀ h 5 ε_bn := fun t j hj => (hnear t j hj).trans_le (min_le_left _ _)
  obtain ⟨u, hu_ball, hFu_zero⟩ := hbn h (strongGauge_comp_dir_smooth hh) hnear_bn
  have hp_mem : dist (jets5 h (proj3 u), u) p₀ < r_open := by
    rw [Prod.dist_eq, max_lt_iff]
    constructor
    · have h1 : dist (jets5 h (proj3 u)) (jets5 h₀ (proj3 u)) ≤ ε := by
        rw [dist_pi_le_iff hε_pos.le]; intro j
        rw [dist_pi_le_iff hε_pos.le]; intro k
        rw [Real.dist_eq, abs_sub_comm]
        exact (hnear (proj3 u j) k.val (by omega)).le
      have h2 : dist (jets5 h₀ (proj3 u)) J₀ < r_open / 2 := by
        rw [← hjets₀']
        apply hδj
        have : dist u u₀ ≤ δ := Metric.mem_closedBall.mp hu_ball
        have : δ ≤ δ_j / 2 := hδ_le.trans (min_le_right _ _)
        linarith
      have h3 : ε ≤ r_open / 4 := min_le_right _ _
      exact (dist_triangle _ (jets5 h₀ (proj3 u)) _).trans_lt (by linarith)
    · have : dist u u₀ ≤ δ := Metric.mem_closedBall.mp hu_ball
      have : δ ≤ r_open / 2 := hδ_le.trans (min_le_left _ _)
      linarith
  have hopen := hr_open hp_mem
  let B := buildData side (jets5 h (proj3 u)) u
  rcases hopen with ⟨hD_ne, hclen_pos, hdiff_pos, hin, hout, hidx_ne, hm_ne, hs2_ne, hL0_nz, hsep_f, hprox_f⟩
  let d_base : Jet5 := fun i k =>
    if i.2 = side then
      graphJet5OfSupport (b₀ i) (B.θ i.1) (fun m => iteratedDeriv m.val (h ∘ direction) (B.θ i.1)) k
    else B.d i k
  have hd_base_low : ∀ i : Idx, ∀ k : Fin 5, k.val < 4 → d_base i k = B.d i k := by
    intro ⟨j, m⟩ k hk
    by_cases hm : m = side
    · subst hm
      have h1 : d_base (j, m) k = graphJet5OfSupport (b₀ (j, m)) (B.θ j)
          (fun r => iteratedDeriv r.val (h ∘ direction) (B.θ j)) k := by simp [d_base]
      have h2 : B.d (j, m) k = graphJet5OfSupport (b₀ (j, m)) (B.θ j)
          (fun r => if hr : r.val < 5 then jets5 h (proj3 u) j ⟨r.val, hr⟩ else 0) k := by simp [B, buildData]
      rw [h1, h2]
      match k with
      | 0 => simp [graphJet5OfSupport]
      | 1 => simp [graphJet5OfSupport, jets5, proj3, B, buildData]
      | 2 => simp [graphJet5OfSupport, jets5, proj3, B, buildData]
      | 3 => simp [graphJet5OfSupport, jets5, proj3, B, buildData]
      | 4 => simp at hk
    · simp [d_base, hm]
  obtain ⟨v₀, hv₀_ne⟩ : ∃ v₀ : P, linFormVec B.dv B.ev v₀ (0, !side) ≠ 0 := by
    rcases hL0_nz with h1 | h2
    · exact ⟨!₂[1, 0], by simpa [linFormVec] using h1⟩
    · exact ⟨!₂[0, 1], by simpa [linFormVec] using h2⟩
  let d_with (c : ℝ) : Jet5 := fun i k => if i = (0, !side) ∧ k = 4 then c else d_base i k
  have hd_with_low (c : ℝ) : ∀ i : Idx, ∀ k : Fin 5, k.val < 4 → d_with c i k = B.d i k := by
    intro i k hk
    have hk4 : k ≠ 4 := fun h => by subst h; simp at hk
    simpa [d_with, hk4] using hd_base_low i k hk
  obtain ⟨c_R5, hR5_ne⟩ : ∃ c : ℝ,
      let x1 := linFormVec B.dv B.ev v₀
      let x2 := solveBlock4 B.dv B.ev (-rhs2 B.X b₀ (d_with c) x1)
      let x3 := solveBlock4 B.dv B.ev (-rhs3 B.X b₀ (d_with c) x1 x2)
      R5 B.X b₀ (d_with c) x1 x2 x3 ≠ 0 := by
    by_cases h0 :
        let x1 := linFormVec B.dv B.ev v₀
        let x2 := solveBlock4 B.dv B.ev (-rhs2 B.X b₀ (d_with 0) x1)
        let x3 := solveBlock4 B.dv B.ev (-rhs3 B.X b₀ (d_with 0) x1 x2)
        R5 B.X b₀ (d_with 0) x1 x2 x3 ≠ 0
    · exact ⟨0, h0⟩
    · dsimp only at h0; push Not at h0
      refine ⟨1, ?_⟩
      set x1 := linFormVec B.dv B.ev v₀
      have hr2 : rhs2 B.X b₀ (d_with 1) x1 = rhs2 B.X b₀ (d_with 0) x1 :=
        rhs2_congr_d fun i k hk => by rw [hd_with_low 1 i k (by omega), hd_with_low 0 i k (by omega)]
      set x2 := solveBlock4 B.dv B.ev (-rhs2 B.X b₀ (d_with 0) x1)
      have hr3 : rhs3 B.X b₀ (d_with 1) x1 x2 = rhs3 B.X b₀ (d_with 0) x1 x2 := by
        funext i; unfold rhs3 γ2 γ1 Tvec
        have h0' (k : Idx) : d_with 1 k 0 = d_with 0 k 0 := by
          rw [hd_with_low 1 k 0 (by decide), hd_with_low 0 k 0 (by decide)]
        have h1' (k : Idx) : d_with 1 k 1 = d_with 0 k 1 := by
          rw [hd_with_low 1 k 1 (by decide), hd_with_low 0 k 1 (by decide)]
        have h2' (k : Idx) : d_with 1 k 2 = d_with 0 k 2 := by
          rw [hd_with_low 1 k 2 (by decide), hd_with_low 0 k 2 (by decide)]
        have h3' (k : Idx) : d_with 1 k 3 = d_with 0 k 3 := by
          rw [hd_with_low 1 k 3 (by decide), hd_with_low 0 k 3 (by decide)]
        simp only [h0', h1', h2', h3']
      set x3 := solveBlock4 B.dv B.ev (-rhs3 B.X b₀ (d_with 0) x1 x2)
      dsimp only; rw [hr2, hr3]
      rw [R5_split B.X b₀ (d_with 0) x1 x2 x3] at h0
      have hz_eq : zeroJet 4 (d_with 1) = zeroJet 4 (d_with 0) := by
        funext i k; simp only [zeroJet]
        split_ifs with hk
        · rfl
        · have : k.val < 4 := by omega
          rw [hd_with_low 1 i k this, hd_with_low 0 i k this]
      have hdiff : (∑ i : Idx, normalCoeff B.X b₀ i * d_with 1 i 4 * x1 i ^ 5) -
          (∑ i : Idx, normalCoeff B.X b₀ i * d_with 0 i 4 * x1 i ^ 5) =
          normalCoeff B.X b₀ (0, !side) * x1 (0, !side) ^ 5 := by
        rw [← Finset.sum_sub_distrib, Finset.sum_eq_single (0, !side)]
        · simp [d_with]
        · intro i _ hi; simp [d_with, hi]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      have hval : R5 B.X b₀ (d_with 1) x1 x2 x3 = normalCoeff B.X b₀ (0, !side) * x1 (0, !side) ^ 5 := by
        rw [R5_split B.X b₀ (d_with 1) x1 x2 x3, hz_eq]; linarith
      rw [hval]
      exact mul_ne_zero (hidx_ne (0, !side)).2.2.1 (pow_ne_zero 5 hv₀_ne)
  let J_free (j : Fin 3) : Fin 6 → ℝ :=
    supportJet5OfGraph (b₀ (j, !side)) (B.α_f j)
      (inner ℝ (B.w_f j) (direction (B.α_f j)))
      (inner ℝ (B.w_f j) (rot90 (direction (B.α_f j))))
      (d_with c_R5 (j, !side))
  let Δ_free (j : Fin 3) (k : Fin 6) : ℝ :=
    J_free j k - iteratedDeriv k.val (freeHexBase side ∘ direction) (B.α_f j)
  have hΔ_free : ∀ j : Fin 3, ∀ k : Fin 6, k.val ≤ 2 → |Δ_free j k| < η_f := by
    intro j k hk
    have hdk1 : d_with c_R5 (j, !side) 1 = B.d (j, !side) 1 := hd_with_low c_R5 (j, !side) 1 (by decide)
    match k with
    | 0 => simpa [Δ_free, J_free, supportJet5OfGraph, iteratedDeriv_zero] using (hprox_f j).1
    | 1 => simpa [Δ_free, J_free, supportJet5OfGraph, iteratedDeriv_one] using (hprox_f j).2.1
    | 2 => simpa [Δ_free, J_free, supportJet5OfGraph, hdk1] using (hprox_f j).2.2
    | 3 => simp at hk
    | 4 => simp at hk
    | 5 => simp at hk
  obtain ⟨h_free, hh_free, hev_free, hjets_free⟩ := hreal_f_all B.α_f hsep_f Δ_free hΔ_free
  have hfree_jet_eq (j : Fin 3) (k : Fin 6) :
      iteratedDeriv k.val (h_free ∘ direction) (B.α_f j) = J_free j k := by
    rw [hjets_free j k]; simp [Δ_free]
  have hsup_g (j : Fin 3) : supportPt h (B.θ j) = B.q_g j := by
    rw [supportPt_eq hh (B.θ j)]
    simp [B, buildData, jets5, proj3, iteratedDeriv_zero, iteratedDeriv_one]
  have hsup_f (j : Fin 3) : supportPt h_free (B.α_f j) = B.w_f j := by
    rw [supportPt_eq hh_free (B.α_f j)]
    have h0 := hfree_jet_eq j 0
    have h1 := hfree_jet_eq j 1
    simp only [Fin.val_zero, Fin.val_one, iteratedDeriv_zero, iteratedDeriv_one, Function.comp_apply,
      J_free, supportJet5OfGraph, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
    rw [h0, h1, real_inner_comm (direction (B.α_f j)) (B.w_f j), real_inner_comm (rot90 (direction (B.α_f j))) (B.w_f j), ← direction_decomp (B.α_f j) (B.w_f j)]
  have hfree_graph_eq (j : Fin 3) :
      graphJet5OfSupport (b₀ (j, !side)) (B.α_f j)
        (fun m => iteratedDeriv m.val (h_free ∘ direction) (B.α_f j)) = d_with c_R5 (j, !side) := by
    have hfun : (fun m : Fin 6 => iteratedDeriv m.val (h_free ∘ direction) (B.α_f j)) = J_free j :=
      funext (hfree_jet_eq j)
    rw [hfun]
    have hac : axisCos (b₀ (j, !side)) (B.α_f j) ≠ 0 := by
      have hne : (!side) ≠ side := by cases side <;> decide
      simpa [B, buildData, hne] using (hidx_ne (j, !side)).1
    have hd1 : d_with c_R5 (j, !side) 1 ≠ 0 := by
      rw [hd_with_low c_R5 (j, !side) 1 (by decide)]
      intro h0
      have hdv0 : B.dv (j, !side) = 0 := by
        change normalCoeff B.X b₀ (j, !side) * B.d (j, !side) 1 = 0
        rw [h0, mul_zero]
      exact (hidx_ne (j, !side)).2.2.2 hdv0
    have hd0 : d_with c_R5 (j, !side) 0 = axisSin (b₀ (j, !side)) (B.α_f j) / axisCos (b₀ (j, !side)) (B.α_f j) := by
      rw [hd_with_low c_R5 (j, !side) 0 (by decide)]
      have hne : (!side) ≠ side := by cases side <;> decide
      simp [B, buildData, hne]
    exact graphJet5_of_supportJet5 hac hd1 hd0
  let ψ : Fin 3 → ℝ := fun j => B.ang (j, false)
  let φ : Fin 3 → ℝ := fun j => B.ang (j, true)
  let ℓ : Fin 3 → ℝ := if side then B.c_len else fun j => ‖B.q_g (j + 1) - B.q_g j‖
  let lam : Fin 3 → ℝ := if side then fun j => ‖B.q_g (j - 1) - B.q_g j‖ else B.c_len
  have hX_eq : (fun i : Idx =>
      if i.2 then supportPt (if side then h else h_free) (φ i.1)
      else supportPt (if side then h_free else h) (ψ i.1)) = B.X := by
    funext ⟨j, m⟩
    change (if m then supportPt (if side then h else h_free) (φ j)
      else supportPt (if side then h_free else h) (ψ j)) = if m = side then B.q_g j else B.w_f j
    cases side <;> cases m
    · have hψ : ψ j = B.θ j := by simp [ψ, B, buildData]
      simp only [Bool.false_eq_true, ↓reduceIte, hψ]; exact hsup_g j
    · have hφ : φ j = B.α_f j := by simp [φ, B, buildData]
      simp only [↓reduceIte, Bool.false_eq_true, hφ]; exact hsup_f j
    · have hψ : ψ j = B.α_f j := by simp [ψ, B, buildData]
      simp only [Bool.false_eq_true, ↓reduceIte, hψ]; exact hsup_f j
    · have hφ : φ j = B.θ j := by simp [φ, B, buildData]
      simp only [↓reduceIte, hφ]; exact hsup_g j
  have hd_eq : (fun (i : Idx) (k : Fin 5) =>
      if i.2 then
        graphJet5OfSupport (b₀ (i.1, true)) (φ i.1)
          (fun m => iteratedDeriv m.val ((if side then h else h_free) ∘ direction) (φ i.1)) k
      else
        graphJet5OfSupport (b₀ (i.1, false)) (ψ i.1)
          (fun m => iteratedDeriv m.val ((if side then h_free else h) ∘ direction) (ψ i.1)) k) = d_with c_R5 := by
    funext ⟨j, m⟩ k
    cases side <;> cases m
    · simp only [Bool.false_eq_true, ↓reduceIte, ψ]
      have hψ : B.ang (j, false) = B.θ j := by simp [B, buildData]
      rw [hψ]; simp [d_with, d_base]
    · simp only [Bool.false_eq_true, ↓reduceIte, φ]
      have hφ : B.ang (j, true) = B.α_f j := by simp [B, buildData]
      rw [hφ]; exact congrFun (hfree_graph_eq j) k
    · simp only [Bool.false_eq_true, ↓reduceIte, ψ]
      have hψ : B.ang (j, false) = B.α_f j := by simp [B, buildData]
      rw [hψ]; exact congrFun (hfree_graph_eq j) k
    · simp only [↓reduceIte, φ]
      have hφ : B.ang (j, true) = B.θ j := by simp [B, buildData]
      rw [hφ]; simp [d_with, d_base]
  have hdv_eq : dDiag B.X b₀ (d_with c_R5) = B.dv := by
    funext i; change normalCoeff B.X b₀ i * d_with c_R5 i 1 = normalCoeff B.X b₀ i * B.d i 1
    rw [hd_with_low c_R5 i 1 (by decide)]
  have hev_eq : eEdge b₀ (d_with c_R5) = B.ev := by
    funext i
    change sign i * inner ℝ (velocity (b₀ i) (d_with c_R5 i 0)) (velocity (b₀ (forward i)) (d_with c_R5 (forward i) 0)) =
      sign i * inner ℝ (velocity (b₀ i) (B.d i 0)) (velocity (b₀ (forward i)) (B.d (forward i) 0))
    rw [hd_with_low c_R5 i 0 (by decide), hd_with_low c_R5 (forward i) 0 (by decide)]
  have hw_diff := buildData_w_diff side (jets5 h (proj3 u)) u hD_ne
  refine ⟨h_free, ψ, φ, ℓ, lam, hh_free, hev_free, ?_, ?_, ?_, ?_, hin, hout,
    fun j => (hidx_ne (j, false)).1, fun j => (hidx_ne (j, true)).1, ?_, ?_, ?_⟩
  · intro j; cases side
    · simp only [ℓ, Bool.false_eq_true, ↓reduceIte]
      have hne : B.q_g (j + 1) - B.q_g j ≠ 0 := fun h0 => by
        have hpos := hdiff_pos j
        simp only [Bool.false_eq_true, ↓reduceIte] at hpos
        rw [h0, inner_zero_right] at hpos; exact lt_irrefl 0 hpos
      exact norm_pos_iff.mpr hne
    · simpa [ℓ] using hclen_pos j
  · intro j; cases side
    · simpa [lam] using hclen_pos j
    · simp only [lam, ↓reduceIte]
      have hne : B.q_g (j - 1) - B.q_g j ≠ 0 := fun h0 => by
        have hpos := hdiff_pos j
        simp only [↓reduceIte] at hpos
        rw [h0, inner_zero_right] at hpos; exact lt_irrefl 0 hpos
      exact norm_pos_iff.mpr hne
  · intro j; cases side
    · simp only [Bool.false_eq_true, ↓reduceIte, ψ, φ, ℓ]
      have hψ (k : Fin 3) : B.ang (k, false) = B.θ k := by simp [B, buildData]
      have hφ : B.ang (j, true) = B.α_f j := by simp [B, buildData]
      rw [hψ (j + 1), hψ j, hφ, hsup_g (j + 1), hsup_g j]
      exact (direction_angleNear (by simpa using hdiff_pos j)).symm
    · simp only [↓reduceIte, ψ, φ, ℓ]
      have hψ (k : Fin 3) : B.ang (k, false) = B.α_f k := by simp [B, buildData]
      have hφ : B.ang (j, true) = B.θ j := by simp [B, buildData]
      rw [hψ (j + 1), hψ j, hφ, hsup_f (j + 1), hsup_f j]
      exact hw_diff.1 rfl j
  · intro j; cases side
    · simp only [Bool.false_eq_true, ↓reduceIte, ψ, φ, lam]
      have hφ (k : Fin 3) : B.ang (k, true) = B.α_f k := by simp [B, buildData]
      have hψ : B.ang (j, false) = B.θ j := by simp [B, buildData]
      rw [hφ (j - 1), hφ j, hψ, hsup_f (j - 1), hsup_f j]
      exact hw_diff.2 rfl j
    · simp only [↓reduceIte, ψ, φ, lam]
      have hφ (k : Fin 3) : B.ang (k, true) = B.θ k := by simp [B, buildData]
      have hψ : B.ang (j, false) = B.α_f j := by simp [B, buildData]
      rw [hφ (j - 1), hφ j, hψ, hsup_g (j - 1), hsup_g j]
      exact (direction_angleNear (by simpa using hdiff_pos j)).symm
  · intro j
    rw [hX_eq, hd_eq, hdv_eq, hev_eq]
    exact buildData_rank1 side (jets5 h (proj3 u)) u
      (fun i => (hidx_ne i).2.2.1) (fun i => (hidx_ne i).2.1) (fun i => (hidx_ne i).2.2.2) j
  · intro v
    dsimp only; rw [hX_eq, hd_eq, hdv_eq, hev_eq]
    have hR3 : ∀ w : P, R3 B.X b₀ B.d (linFormVec B.dv B.ev w) = 0 :=
      R3_eq_zero_of_rayVal B.X b₀ B.d fun m => by
        change R3 B.X b₀ B.d (linFormVec B.dv B.ev (rayVal m.val)) = 0
        have hm := congrFun hFu_zero ⟨m.val, by omega⟩
        simpa [F_map, B, show m.val < 4 by omega] using hm
    have hR4 : ∀ w : P,
        let x1 := linFormVec B.dv B.ev w
        let x2 := solveBlock4 B.dv B.ev (-rhs2 B.X b₀ B.d x1)
        R4 B.X b₀ B.d x1 x2 = 0 :=
      R4_eq_zero_of_rayVal B.X b₀ B.d fun m => by
        change let x1 := linFormVec B.dv B.ev (rayVal m.val)
               let x2 := solveBlock4 B.dv B.ev (-rhs2 B.X b₀ B.d x1)
               R4 B.X b₀ B.d x1 x2 = 0
        have hm := congrFun hFu_zero ⟨m.val + 4, by omega⟩
        simpa [F_map, B, show ¬ (m.val + 4 < 4) by omega] using hm
    refine ⟨?_, ?_⟩
    · rw [R3_congr_d (fun i k hk => hd_with_low c_R5 i k (by omega))]; exact hR3 v
    · rw [rhs2_congr_d (fun i k hk => hd_with_low c_R5 i k (by omega)),
          R4_congr_d (hd_with_low c_R5)]; exact hR4 v
  · dsimp only; rw [hX_eq, hd_eq, hdv_eq, hev_eq]
    exact ⟨v₀, hR5_ne⟩

/-! ### Part 6: Final exported sharpness theorems (`V4.SharpGenericNorms` & `V4.SharpGenericTables`) -/

/-- **Sharpness for generic norms (`V4.SharpGenericNorms`)**:
There exists a nonempty `C⁵`-open set of smooth reversible strongly convex planar norms such that
every norm in this open set admits a smooth positively curved table with a regular triangular orbit
of exact order `4`. -/
theorem sharp_generic_norms : SharpGenericNorms := by
  obtain ⟨h₀, ε, hh₀, hev₀, hε_pos, hside⟩ := sharp_generic_side true
  obtain ⟨F₀, hF₀, hF₀_eq⟩ := smoothNorm_of_even_strongGauge hh₀ hev₀
  refine ⟨F₀, hF₀, 5, ε, hε_pos, fun F hF hnear => ?_⟩
  have hhF : StrongGauge (F : P → ℝ) :=
    ⟨fun a ha x => by simpa [Real.norm_of_nonneg ha] using map_smul_eq_mul F a x,
     fun x hx => (hF.2.2 x hx).1, fun x hx => hF.pos hx, fun x hx => (hF.2.2 x hx).2⟩
  have hnear' : Near h₀ (F : P → ℝ) 5 ε := by rwa [← hF₀_eq]
  obtain ⟨h_free, ψ, φ, ℓ, lam, hh_free, _, hℓ, _, hchord, hjump, hin, hout, hc_f, hc_t,
    hrank1, hR34, hR5⟩ := hside (F : P → ℝ) hhF hnear'
  let μ := StrongGauge.dual h_free
  have hμ : StrongGauge μ := hh_free.strong_dual le_rfl
  let Ω : Set P := StrongGauge.body μ 0
  have hΩ : Domain Ω := hμ.body_domain le_rfl 0
  have hp : Positive Ω := hμ.body_positive 0
  have ho : (0 : P) ∈ Ω := hμ.body_mem 0
  have hsup : support Ω = h_free := funext fun x => by simpa using hh_free.realizes le_rfl 0 x
  have htri := triangle_of_support_pair hF hΩ hp ho hℓ
    (by simpa [hsup] using hchord) (by simpa using hjump) hin hout hc_f hc_t
  rcases htri with ⟨hs, hcontact, f, hlg, hfjets⟩
  refine ⟨Ω, hΩ, hp, (supportPt (support Ω) (ψ 0), normalized F (direction (φ 0))), hs, ?_⟩
  have hX_eq : atContact F Ω (supportPt (support Ω) (ψ 0), normalized F (direction (φ 0))) =
      fun i : Idx => if i.2 then supportPt (F : P → ℝ) (φ i.1) else supportPt h_free (ψ i.1) := by
    funext ⟨j, m⟩; cases m
    · simpa [hsup] using (hcontact j).1
    · exact (hcontact j).2
  have hd_eq : (fun (i : Idx) (k : Fin 5) => iteratedDeriv (k.val + 1) (f i) 0) =
      fun i k => if i.2 then
          graphJet5OfSupport (b₀ (i.1, true)) (φ i.1)
            (fun m => iteratedDeriv m.val ((F : P → ℝ) ∘ direction) (φ i.1)) k
        else
          graphJet5OfSupport (b₀ (i.1, false)) (ψ i.1)
            (fun m => iteratedDeriv m.val (h_free ∘ direction) (ψ i.1)) k := by
    funext ⟨j, m⟩ k; cases m
    · simpa [hsup] using (hfjets j k).1
    · exact (hfjets j k).2
  apply exactOrder_four_of_action_jets hF hΩ hs hlg
  · intro j; dsimp only; rw [hX_eq, hd_eq]; simpa using hrank1 j
  · intro v; dsimp only; rw [hX_eq, hd_eq]; simpa using hR34 v
  · dsimp only; rw [hX_eq, hd_eq]; simpa using hR5

/-- **Sharpness for generic tables (`V4.SharpGenericTables`)**:
There exists a nonempty `C⁵`-open set of smooth positively curved planar tables such that every
table in this open set admits a smooth reversible strongly convex norm with a regular triangular
orbit of exact order `4`. -/
theorem sharp_generic_tables : SharpGenericTables := by
  obtain ⟨h₀, ε₁, hh₀, _, hε₁_pos, hside⟩ := sharp_generic_side false
  obtain ⟨c₀, hc₀_pos, hc₀_le⟩ := strongGauge_dir_pos_lower_bound hh₀
  let μ₀ := StrongGauge.dual h₀
  have hμ₀ : StrongGauge μ₀ := hh₀.strong_dual le_rfl
  let Ω₀ : Set P := StrongGauge.body μ₀ 0
  have hΩ₀ : Domain Ω₀ := hμ₀.body_domain le_rfl 0
  have hp₀ : Positive Ω₀ := hμ₀.body_positive 0
  have hsup₀ : support Ω₀ = h₀ := funext fun x => by simpa using hh₀.realizes le_rfl 0 x
  let ε : ℝ := min ε₁ c₀
  have hε_pos : 0 < ε := by positivity
  refine ⟨Ω₀, hΩ₀, hp₀, 5, ε, hε_pos, fun Ω hΩ hp hnear => ?_⟩
  have hpos_Ω : ∀ t : ℝ, 0 < support Ω (direction t) := by
    intro t
    have h0 := hnear t 0 (by omega)
    rw [hsup₀, iteratedDeriv_zero, iteratedDeriv_zero] at h0
    have h1 : |h₀ (direction t) - support Ω (direction t)| < c₀ :=
      lt_of_lt_of_le h0 (min_le_right _ _)
    linarith [(abs_lt.mp h1).2, hc₀_le t]
  have ho : (0 : P) ∈ Ω := zero_mem_of_support_pos hΩ hpos_Ω
  have hsup_eq : support Ω = centered Ω 0 := by
    funext v; rw [Polar.support_translate hΩ 0 v, inner_zero_right, add_zero]
  have hhΩ : StrongGauge (support Ω) := hsup_eq ▸ Polar.strong_centered hΩ hp ho
  have hnear' : Near h₀ (support Ω) 5 ε₁ := fun t j hj => by
    have := hnear t j hj; rw [hsup₀] at this
    exact lt_of_lt_of_le this (min_le_left _ _)
  obtain ⟨h_free, ψ, φ, ℓ, lam, hh_free, hev_free, hℓ, _, hchord, hjump, hin, hout, hc_f, hc_t,
    hrank1, hR34, hR5⟩ := hside (support Ω) hhΩ hnear'
  obtain ⟨F, hF, hF_eq⟩ := smoothNorm_of_even_strongGauge hh_free hev_free
  have htri := triangle_of_support_pair hF hΩ hp ho hℓ
    (by simpa using hchord) (by simpa [hF_eq] using hjump) hin hout hc_f hc_t
  rcases htri with ⟨hs, hcontact, f, hlg, hfjets⟩
  refine ⟨F, hF, (supportPt (support Ω) (ψ 0), normalized F (direction (φ 0))), hs, ?_⟩
  have hX_eq : atContact F Ω (supportPt (support Ω) (ψ 0), normalized F (direction (φ 0))) =
      fun i : Idx => if i.2 then supportPt h_free (φ i.1) else supportPt (support Ω) (ψ i.1) := by
    funext ⟨j, m⟩; cases m
    · exact (hcontact j).1
    · simpa [hF_eq] using (hcontact j).2
  have hd_eq : (fun (i : Idx) (k : Fin 5) => iteratedDeriv (k.val + 1) (f i) 0) =
      fun i k => if i.2 then
          graphJet5OfSupport (b₀ (i.1, true)) (φ i.1)
            (fun m => iteratedDeriv m.val (h_free ∘ direction) (φ i.1)) k
        else
          graphJet5OfSupport (b₀ (i.1, false)) (ψ i.1)
            (fun m => iteratedDeriv m.val (support Ω ∘ direction) (ψ i.1)) k := by
    funext ⟨j, m⟩ k; cases m
    · exact (hfjets j k).1
    · simpa [hF_eq] using (hfjets j k).2
  apply exactOrder_four_of_action_jets hF hΩ hs hlg
  · intro j; dsimp only; rw [hX_eq, hd_eq]; simpa using hrank1 j
  · intro v; dsimp only; rw [hX_eq, hd_eq]; simpa using hR34 v
  · dsimp only; rw [hX_eq, hd_eq]; simpa using hR5

end

end MinkowskiBilliard.V4
