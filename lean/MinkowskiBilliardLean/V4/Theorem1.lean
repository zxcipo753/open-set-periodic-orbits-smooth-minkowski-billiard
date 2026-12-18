module

public import MinkowskiBilliardLean.V4.SpecGate
public import MinkowskiBilliardLean.V4.Theorem1Copy0
public import MinkowskiBilliardLean.V4.Theorem1Copy1
public import MinkowskiBilliardLean.V3.ConvexSequence

/-! # Full `v4.0.0` Theorem 1: Single Near-Euclidean Norm Realizing Every Period `q ≥ Q`

Glues Copy 0 (`V4.Copy0.copy0_package`, parity `m % 2`, unrotated) and Copy 1
(`V4.Copy1.copy1_package`, parity `(m + 1) % 2`, rotated by a separating planar rotation
`R = rot2 m φ`) into a single smooth reversible strongly convex norm `F Q` for every
sufficiently large `Q ≥ Q₀`, realizing every integer `q ≥ Q` as the least period of an open
family on some smooth bounded convex table (simply connected for `d = 2`), with quantitative
`O_{d,k}(Q^{-1/2})` convergence in every `C^k(S^{d-1})`. -/

@[expose] public section
noncomputable section

open Set Filter Topology Function Real
open scoped ContDiff

namespace MinkowskiBilliard.V4

open Circular Caps Shear T1

section Helpers

variable {m : ℕ} [NeZero m]

omit [NeZero m] in
private lemma dist_iteratedFDeriv_comp_isometry (g : E m ≃ₗᵢ[ℝ] E m) (f₁ f₂ : E m → ℝ)
    (x : E m) (k : ℕ) :
    dist (iteratedFDeriv ℝ k (f₁ ∘ g) x) (iteratedFDeriv ℝ k (f₂ ∘ g) x) =
      dist (iteratedFDeriv ℝ k f₁ (g x)) (iteratedFDeriv ℝ k f₂ (g x)) := by
  have hcoe : (⇑g.toContinuousLinearEquiv : E m → E m) = ⇑g := rfl
  have h1 : iteratedFDeriv ℝ k (f₁ ∘ g) x =
      (iteratedFDeriv ℝ k f₁ (g x)).compContinuousLinearMap (fun _ => (g : E m →L[ℝ] E m)) := by
    rw [← iteratedFDerivWithin_univ, ← iteratedFDerivWithin_univ]
    have hg := g.toContinuousLinearEquiv.iteratedFDerivWithin_comp_right f₁ uniqueDiffOn_univ (mem_univ (g x)) k
    simpa only [Set.preimage_univ, hcoe] using hg
  have h2 : iteratedFDeriv ℝ k (f₂ ∘ g) x =
      (iteratedFDeriv ℝ k f₂ (g x)).compContinuousLinearMap (fun _ => (g : E m →L[ℝ] E m)) := by
    rw [← iteratedFDerivWithin_univ, ← iteratedFDerivWithin_univ]
    have hg := g.toContinuousLinearEquiv.iteratedFDerivWithin_comp_right f₂ uniqueDiffOn_univ (mem_univ (g x)) k
    simpa only [Set.preimage_univ, hcoe] using hg
  rw [dist_eq_norm, dist_eq_norm, h1, h2]
  have hsub : (iteratedFDeriv ℝ k f₁ (g x)).compContinuousLinearMap (fun _ => (g : E m →L[ℝ] E m)) -
      (iteratedFDeriv ℝ k f₂ (g x)).compContinuousLinearMap (fun _ => (g : E m →L[ℝ] E m)) =
      (iteratedFDeriv ℝ k f₁ (g x) - iteratedFDeriv ℝ k f₂ (g x)).compContinuousLinearMap
        (fun _ => (g : E m →L[ℝ] E m)) := by
    ext v; simp
  rw [hsub, ContinuousMultilinearMap.norm_compContinuous_linearIsometryEquiv]

omit [NeZero m] in
private lemma isOpen_outside {I : Type} [Fintype I] (r : ℝ) (u : I → E m) :
    IsOpen {x : E m | Outside r u x} := by
  have heq : {x : E m | Outside r u x} = ⋂ i : I, {x : E m | r * |height (u i) x| < ‖base (u i) x‖} := by
    ext x; simp [Outside, Cone, not_le]
  rw [heq]
  exact isOpen_iInter_of_finite fun i =>
    isOpen_lt (continuous_const.mul (height (u i)).continuous.abs) (base (u i)).continuous.norm

omit [NeZero m] in
private lemma not_mem_span_of_outside {I : Type} [Fintype I] {r : ℝ} (hr : 0 ≤ r)
    {u : I → E m} (ha : Axes u) {x : E m} (hx : Outside r u x) (i : I) :
    x ∉ Submodule.span ℝ ({u i} : Set (E m)) := by
  intro hmem
  obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.mp hmem
  have h1 : inner ℝ (u i) (u i) = 1 := by
    rw [real_inner_self_eq_norm_sq, ha.1 i, one_pow]
  have hb : base (u i) (u i) = 0 := by
    have hh : height (u i) (u i) = 1 := h1
    unfold base; simp [hh]
  have hcone : Cone r (u i) (t • u i) := by
    unfold Cone
    rw [map_smul, hb, smul_zero, norm_zero]
    exact mul_nonneg hr (abs_nonneg _)
  exact hx i hcone

omit [NeZero m] in
private lemma ne_zero_of_outside {I : Type} [Fintype I] {r : ℝ}
    {u : I → E m} (i₀ : I) {x : E m} (hx : Outside r u x) : x ≠ 0 := by
  intro h0; subst h0
  apply hx i₀
  unfold Cone
  rw [map_zero, map_zero, norm_zero, abs_zero, mul_zero]

omit [NeZero m] in
private lemma not_mem_span_symm {a b : E m} (hb : b ≠ 0)
    (hab : a ∉ Submodule.span ℝ ({b} : Set (E m))) :
    b ∉ Submodule.span ℝ ({a} : Set (E m)) := by
  intro hmem
  obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp hmem
  have ht0 : t ≠ 0 := by
    intro h0; subst h0; rw [zero_smul] at ht; exact hb ht.symm
  exact hab (Submodule.mem_span_singleton.mpr ⟨t⁻¹, by rw [← ht, smul_smul, inv_mul_cancel₀ ht0, one_smul]⟩)

private lemma rot2_symm_eq (φ : ℝ) (x : E m) :
    (rot2 m φ).symm x = rot2 m (2 * π - φ) x := by
  ext i
  change rot2Fun m (-φ) x i = rot2Fun m (2 * π - φ) x i
  unfold rot2Fun
  simp only [Real.cos_two_pi_sub, Real.sin_two_pi_sub, Real.cos_neg, Real.sin_neg]

private lemma exists_two_way_separating_rot2 {A₀ A₁ : Set (E m)} (hA₀ : A₀.Finite) (hA₁ : A₁.Finite)
    {Θ₀ Θ₁ : Set ℝ} (hΘ₀ : Θ₀.Finite) (hΘ₁ : Θ₁.Finite) :
    ∃ φ : ℝ,
      (∀ a ∈ A₀, ∀ θ ∈ Θ₁, rot2 m φ (V3.left2 θ) ∉ Submodule.span ℝ ({a} : Set (E m))) ∧
      (∀ a ∈ A₁, ∀ θ ∈ Θ₀, (rot2 m φ).symm (V3.left2 θ) ∉ Submodule.span ℝ ({a} : Set (E m))) := by
  have hl_eq (θ : ℝ) : V3.left2 (m := m) θ = V3.dir2 (θ + π / 2) := by
    unfold V3.left2 V3.dir2; rw [cos_add_pi_div_two, sin_add_pi_div_two]
  let bad₁ : Set ℝ := ⋃ a ∈ A₀, ⋃ θ ∈ Θ₁,
    {φ ∈ Ioo (0 : ℝ) (2 * π) | rot2 m φ (V3.left2 θ) ∈ Submodule.span ℝ ({a} : Set (E m))}
  let bad₂ : Set ℝ := ⋃ a ∈ A₁, ⋃ θ ∈ Θ₀,
    {φ ∈ Ioo (0 : ℝ) (2 * π) | (rot2 m φ).symm (V3.left2 θ) ∈ Submodule.span ℝ ({a} : Set (E m))}
  have hbad₁ : bad₁.Finite := by
    refine hA₀.biUnion fun a _ => hΘ₁.biUnion fun θ _ => ?_
    simpa only [hl_eq θ] using rot2_apply_dir2_span_finite a (θ + π / 2)
  have hbad₂ : bad₂.Finite := by
    refine hA₁.biUnion fun a _ => hΘ₀.biUnion fun θ _ => ?_
    let S : Set ℝ := {ψ ∈ Ioo (0 : ℝ) (2 * π) | rot2 m ψ (V3.dir2 (θ + π / 2)) ∈ Submodule.span ℝ ({a} : Set (E m))}
    have hS : S.Finite := rot2_apply_dir2_span_finite a (θ + π / 2)
    have hsub : {φ ∈ Ioo (0 : ℝ) (2 * π) | (rot2 m φ).symm (V3.left2 θ) ∈ Submodule.span ℝ ({a} : Set (E m))} ⊆
        (fun φ => 2 * π - φ) ⁻¹' S := by
      intro φ ⟨hφ_mem, hφ_sp⟩
      refine ⟨⟨by linarith [hφ_mem.2], by linarith [hφ_mem.1]⟩, ?_⟩
      rwa [← hl_eq θ, ← rot2_symm_eq φ]
    exact (hS.preimage (fun x _ y _ hxy => by linarith)).subset hsub
  have hinf : (Ioo (0 : ℝ) (2 * π)).Infinite := Set.Ioo_infinite (by positivity)
  obtain ⟨φ, hφ_mem, hφ_not⟩ := (hinf.sdiff (hbad₁.union hbad₂)).nonempty
  refine ⟨φ, fun a ha θ hθ hsp => hφ_not (Or.inl ?_), fun a ha θ hθ hsp => hφ_not (Or.inr ?_)⟩
  · exact Set.mem_biUnion ha (Set.mem_biUnion hθ ⟨hφ_mem, hsp⟩)
  · exact Set.mem_biUnion ha (Set.mem_biUnion hθ ⟨hφ_mem, hsp⟩)

end Helpers

/-- **Theorem 1 (`v4.0.0`)**:
For every dimension `d ≥ 2`, there exist `Q₀ : ℕ` and a family of smooth reversible strongly
convex norms `F Q` converging to the Euclidean norm at quantitative rate `O_{d,k}(Q^{-1/2})`
in every `C^k(S^{d-1})`, such that for every `Q ≥ Q₀` and every integer `q ≥ Q`, there is a
smooth bounded convex table `Ω` (simply connected when `d = 2`) on which `(F Q, Ω)` admits
an open `2(d - 1)`-parameter family of `q`-periodic billiard orbits. -/
theorem theorem_1 : Theorem1 := by
  classical
  intro d hd
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 := ⟨d - 1, by omega⟩
  have : NeZero m := ⟨by omega⟩
  -- Step 1: Independent perturbed grids and initial bend choices for Copy 0 and Copy 1
  obtain ⟨pg₀⟩ := V3.PerturbedGrid.exists (V3.gridOf m)
  obtain ⟨pg₁⟩ := V3.PerturbedGrid.exists (V4.Dual.gridOf m)
  obtain ⟨r₀, hr₀, -, hmain_out₀_0, hlap_out₀_0⟩ := V3.reserve_special_axes pg₀
  obtain ⟨r₁, hr₁, -, hmain_out₁_0, hlap_out₁_0⟩ := V4.Dual.reserve_special_axes pg₁
  obtain ⟨bc₀⟩ := V3.exists_bend_choice pg₀ hmain_out₀_0
  obtain ⟨bc₁⟩ := V4.Dual.exists_bend_choice pg₁ hmain_out₁_0
  -- Finite sets of all fixed non-special directions (plus special axes) for both copies
  let B0_main : Set (E m) := range (pg₀.mainDir (m := m))
  let B0_lap : Set (E m) :=
    (fun p : Fin (V3.gridOf m).B × Fin (V3.gridOf m).K => pg₀.lapDir p.1 p.2) ''
      {p | ∀ idx : V3.SpecIdx m, V3.specSiteLap idx ≠ p}
  let B0_pflip : Set (E m) :=
    range (fun p : Fin (V3.gridOf m).B × Fin 2 =>
      V3.pFlipDir (m := m) (pg₀.mainDirAng ((V3.gridOf m).gapLeft p.1) + π / 2) bc₀.θ p.2)
  let B0_qbend : Set (E m) :=
    range (fun p : {i : Fin m // 0 < i.val} × Bool × Fin 7 =>
      let s := V3.qbendGap p.1.1 p.2.1
      V3.qDir (pg₀.mainDirAng ((V3.gridOf m).gapLeft s) + π / 2) bc₀.θ
        (V3.qbendSign p.2.1) (V3.perpAxis p.1.1) p.2.2)
  let B0_out : Set (E m) := B0_main ∪ B0_lap ∪ B0_pflip ∪ B0_qbend
  let A0 : Set (E m) := B0_out ∪ range (V3.specAxis pg₀)
  let B1_main : Set (E m) := range (pg₁.mainDir (m := m))
  let B1_lap : Set (E m) :=
    (fun p : Fin (V4.Dual.gridOf m).B × Fin (V4.Dual.gridOf m).K => pg₁.lapDir p.1 p.2) ''
      {p | ∀ idx : V4.Dual.SpecIdx m, V4.Dual.specSiteLap idx ≠ p}
  let B1_pflip : Set (E m) :=
    range (fun p : Fin (V4.Dual.gridOf m).B × Fin 2 =>
      V3.pFlipDir (m := m) (pg₁.mainDirAng ((V4.Dual.gridOf m).gapLeft p.1) + π / 2) bc₁.θ p.2)
  let B1_qbend : Set (E m) :=
    range (fun p : {i : Fin m // 0 < i.val} × Bool × Fin 7 =>
      let s := V4.Dual.qbendGap p.1.1 p.2.1
      V3.qDir (pg₁.mainDirAng ((V4.Dual.gridOf m).gapLeft s) + π / 2) bc₁.θ
        (V3.qbendSign p.2.1) (V3.perpAxis p.1.1) p.2.2)
  let B1_out : Set (E m) := B1_main ∪ B1_lap ∪ B1_pflip ∪ B1_qbend
  let A1 : Set (E m) := B1_out ∪ range (V4.Dual.specAxis pg₁)
  have hB0_fin : B0_out.Finite :=
    (((Set.finite_range _).union ((Set.toFinite _).image _)).union (Set.finite_range _)).union
      (Set.finite_range _)
  have hB1_fin : B1_out.Finite :=
    (((Set.finite_range _).union ((Set.toFinite _).image _)).union (Set.finite_range _)).union
      (Set.finite_range _)
  have hA0_fin : A0.Finite := hB0_fin.union (Set.finite_range _)
  have hA1_fin : A1.Finite := hB1_fin.union (Set.finite_range _)
  have hB0_out0 : ∀ x ∈ B0_out, Outside r₀ (V3.specAxis pg₀) x := by
    intro x hx
    rcases hx with (((⟨p, rfl⟩ | ⟨⟨s, l⟩, hsl, rfl⟩) | ⟨⟨s, j⟩, rfl⟩) | ⟨⟨⟨i, hi⟩, isOut, j⟩, rfl⟩)
    · exact hmain_out₀_0 p
    · exact hlap_out₀_0 s l hsl
    · exact bc₀.hpflip_out s j
    · exact bc₀.hqbend_out i hi isOut j
  have hB1_out1 : ∀ y ∈ B1_out, Outside r₁ (V4.Dual.specAxis pg₁) y := by
    intro y hy
    rcases hy with (((⟨p, rfl⟩ | ⟨⟨s, l⟩, hsl, rfl⟩) | ⟨⟨s, j⟩, rfl⟩) | ⟨⟨⟨i, hi⟩, isOut, j⟩, rfl⟩)
    · exact hmain_out₁_0 p
    · exact hlap_out₁_0 s l hsl
    · exact bc₁.hpflip_out s j
    · exact bc₁.hqbend_out i hi isOut j
  let idx0_0 : V3.SpecIdx m := ((⟨0, NeZero.pos m⟩, false), .inl ⟨0, by decide⟩)
  let idx1_0 : V4.Dual.SpecIdx m := ((⟨0, Nat.succ_pos m⟩, false), .inl ⟨0, by decide⟩)
  -- Step 2: Separating planar rotation `R = rot2 m φ` for all special axes vs opposite directions
  let Θ₀ : Set ℝ := range (fun idx : V3.SpecIdx m =>
    pg₀.lapDirAng (V3.specSiteLap idx).1 (V3.specSiteLap idx).2)
  let Θ₁ : Set ℝ := range (fun idx : V4.Dual.SpecIdx m =>
    pg₁.lapDirAng (V4.Dual.specSiteLap idx).1 (V4.Dual.specSiteLap idx).2)
  have hΘ₀_fin : Θ₀.Finite := Set.finite_range _
  have hΘ₁_fin : Θ₁.Finite := Set.finite_range _
  obtain ⟨φ, hφ0, hφ1⟩ := exists_two_way_separating_rot2 hA0_fin hA1_fin hΘ₀_fin hΘ₁_fin
  let R : E m ≃ₗᵢ[ℝ] E m := rot2 m φ
  have hspec0_eq (idx : V3.SpecIdx m) :
      V3.specAxis pg₀ idx = V3.left2 (pg₀.lapDirAng (V3.specSiteLap idx).1 (V3.specSiteLap idx).2) := rfl
  have hspec1_eq (idx : V4.Dual.SpecIdx m) :
      V4.Dual.specAxis pg₁ idx = V3.left2 (pg₁.lapDirAng (V4.Dual.specSiteLap idx).1 (V4.Dual.specSiteLap idx).2) := rfl
  -- Combined special axis family `u : V3.SpecIdx m ⊕ V4.Dual.SpecIdx m → E m`
  let u : V3.SpecIdx m ⊕ V4.Dual.SpecIdx m → E m :=
    Sum.elim (V3.specAxis pg₀) (fun idx => R (V4.Dual.specAxis pg₁ idx))
  have hu_axes : Axes u := by
    refine ⟨?_, ?_⟩
    · rintro (idx₀ | idx₁)
      · exact (V3.specAxes pg₀).1 idx₀
      · change ‖R (V4.Dual.specAxis pg₁ idx₁)‖ = 1
        rw [R.norm_map]; exact (V4.Dual.specAxes pg₁).1 idx₁
    · rintro (i₀ | i₁) (j₀ | j₁) hij
      · exact (V3.specAxes pg₀).2 i₀ j₀ (fun h => hij (congrArg Sum.inl h))
      · change R (V4.Dual.specAxis pg₁ j₁) ∉ Submodule.span ℝ ({V3.specAxis pg₀ i₀} : Set (E m))
        rw [hspec1_eq j₁]
        exact hφ0 (V3.specAxis pg₀ i₀) (Or.inr ⟨i₀, rfl⟩) _ ⟨j₁, rfl⟩
      · change V3.specAxis pg₀ j₀ ∉ Submodule.span ℝ ({R (V4.Dual.specAxis pg₁ i₁)} : Set (E m))
        have hne0 : V3.specAxis pg₀ j₀ ≠ 0 := by
          intro h0; have := (V3.specAxes pg₀).1 j₀; rw [h0, norm_zero] at this; norm_num at this
        apply not_mem_span_symm hne0
        rw [hspec1_eq i₁]
        exact hφ0 (V3.specAxis pg₀ j₀) (Or.inr ⟨j₀, rfl⟩) _ ⟨i₁, rfl⟩
      · change R (V4.Dual.specAxis pg₁ j₁) ∉ Submodule.span ℝ ({R (V4.Dual.specAxis pg₁ i₁)} : Set (E m))
        intro hmem
        obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp hmem
        have ht' : t • V4.Dual.specAxis pg₁ i₁ = V4.Dual.specAxis pg₁ j₁ :=
          R.injective (by rw [map_smul, ht])
        exact (V4.Dual.specAxes pg₁).2 i₁ j₁ (fun h => hij (congrArg Sum.inr h))
          (Submodule.mem_span_singleton.mpr ⟨t, ht'⟩)
  -- Step 3: Reserve common cone radius `r > 0` separating all combined axes and avoiding `B0_out ∪ R '' B1_out`
  let B_all : Set (E m) := B0_out ∪ R '' B1_out
  have hB_all_fin : B_all.Finite := hB0_fin.union (hB1_fin.image _)
  have hB_avoid : ∀ x ∈ B_all, ∀ i, x ∉ Submodule.span ℝ ({u i} : Set (E m)) := by
    intro x hx i
    rcases hx with hx0 | ⟨y, hy1, rfl⟩
    · rcases i with idx₀ | idx₁
      · exact not_mem_span_of_outside hr₀.le (V3.specAxes pg₀) (hB0_out0 x hx0) idx₀
      · change x ∉ Submodule.span ℝ ({R (V4.Dual.specAxis pg₁ idx₁)} : Set (E m))
        apply not_mem_span_symm (ne_zero_of_outside idx0_0 (hB0_out0 x hx0))
        rw [hspec1_eq idx₁]
        exact hφ0 x (Or.inl hx0) _ ⟨idx₁, rfl⟩
    · rcases i with idx₀ | idx₁
      · change R y ∉ Submodule.span ℝ ({V3.specAxis pg₀ idx₀} : Set (E m))
        intro hmem
        obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp hmem
        have hsym : y ∈ Submodule.span ℝ ({R.symm (V3.specAxis pg₀ idx₀)} : Set (E m)) :=
          Submodule.mem_span_singleton.mpr ⟨t, by
            have := congrArg R.symm ht
            simpa [map_smul] using this⟩
        have hnot : y ∉ Submodule.span ℝ ({R.symm (V3.specAxis pg₀ idx₀)} : Set (E m)) := by
          apply not_mem_span_symm (ne_zero_of_outside idx1_0 (hB1_out1 y hy1))
          rw [hspec0_eq idx₀]
          exact hφ1 y (Or.inl hy1) _ ⟨idx₀, rfl⟩
        exact hnot hsym
      · change R y ∉ Submodule.span ℝ ({R (V4.Dual.specAxis pg₁ idx₁)} : Set (E m))
        intro hmem
        obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp hmem
        have ht' : t • V4.Dual.specAxis pg₁ idx₁ = y := R.injective (by rw [map_smul, ht])
        exact not_mem_span_of_outside hr₁.le (V4.Dual.specAxes pg₁) (hB1_out1 y hy1) idx₁
          (Submodule.mem_span_singleton.mpr ⟨t, ht'⟩)
  obtain ⟨r, hr, hsep, hB_out⟩ := reserve hu_axes hB_all_fin hB_avoid
  -- Open roundness sets `U₀` (Copy 0) and `U₁` (Copy 1) + projected separation & bend choices
  let U₀ : Set (E m) := {x : E m | Outside r u x}
  let U₁ : Set (E m) := {y : E m | Outside r u (R y)}
  have hU₀_open : IsOpen U₀ := isOpen_outside r u
  have hU₁_open : IsOpen U₁ := hU₀_open.preimage R.continuous
  have hOut0_of_U0 : ∀ {x : E m}, x ∈ U₀ → Outside r (V3.specAxis pg₀) x :=
    fun hx idx => hx (Sum.inl idx)
  have hOut1_of_U1 : ∀ {y : E m}, y ∈ U₁ → Outside r (V4.Dual.specAxis pg₁) y := by
    intro y hy idx hcone
    exact hy (Sum.inr idx) ((cone_isometry_iff R r (V4.Dual.specAxis pg₁ idx) y).mpr hcone)
  have hsep₀ : Separated r (V3.specAxis pg₀) := by
    intro j x hx hj i hij
    exact hsep (Sum.inl j) x hx hj (Sum.inl i) (fun h => hij (Sum.inl.inj h))
  have hsep₁ : Separated r (V4.Dual.specAxis pg₁) := by
    intro j x hx hj i hij
    have hRx : R x ≠ 0 := fun h => hx (R.injective (by simpa using h))
    have h1 := hsep (Sum.inr j) (R x) hRx ((cone_isometry_iff R r _ x).mpr hj) (Sum.inr i)
      (fun h => hij (Sum.inr.inj h))
    simpa only [u, Sum.elim_inr, height_isometry, base_isometry, R.norm_map] using h1
  have hU0_main : ∀ p : Fin (V3.gridOf m).P, pg₀.mainDir p ∈ U₀ :=
    fun p => hB_out _ (Or.inl (Or.inl (Or.inl (Or.inl ⟨p, rfl⟩))))
  have hU0_lap : ∀ (s : Fin (V3.gridOf m).B) (l : Fin (V3.gridOf m).K),
      (∀ idx : V3.SpecIdx m, V3.specSiteLap idx ≠ (s, l)) → pg₀.lapDir s l ∈ U₀ :=
    fun s l hsl => hB_out _ (Or.inl (Or.inl (Or.inl (Or.inr ⟨(s, l), hsl, rfl⟩))))
  have hU0_pflip : ∀ (s : Fin (V3.gridOf m).B) (j : Fin 2),
      V3.pFlipDir (pg₀.mainDirAng ((V3.gridOf m).gapLeft s) + π / 2) bc₀.θ j ∈ U₀ :=
    fun s j => hB_out _ (Or.inl (Or.inl (Or.inr ⟨(s, j), rfl⟩)))
  have hU0_qbend : ∀ (i : Fin m) (hi : 0 < i.val) (isOut : Bool) (j : Fin 7),
      let s := V3.qbendGap i isOut
      V3.qDir (pg₀.mainDirAng ((V3.gridOf m).gapLeft s) + π / 2) bc₀.θ
        (V3.qbendSign isOut) (V3.perpAxis i) j ∈ U₀ :=
    fun i hi isOut j => hB_out _ (Or.inl (Or.inr ⟨(⟨i, hi⟩, isOut, j), rfl⟩))
  have hU1_main : ∀ p : Fin (V4.Dual.gridOf m).P, pg₁.mainDir p ∈ U₁ :=
    fun p => hB_out _ (Or.inr ⟨_, Or.inl (Or.inl (Or.inl ⟨p, rfl⟩)), rfl⟩)
  have hU1_lap : ∀ (s : Fin (V4.Dual.gridOf m).B) (l : Fin (V4.Dual.gridOf m).K),
      (∀ idx : V4.Dual.SpecIdx m, V4.Dual.specSiteLap idx ≠ (s, l)) → pg₁.lapDir s l ∈ U₁ :=
    fun s l hsl => hB_out _ (Or.inr ⟨_, Or.inl (Or.inl (Or.inr ⟨(s, l), hsl, rfl⟩)), rfl⟩)
  have hU1_pflip : ∀ (s : Fin (V4.Dual.gridOf m).B) (j : Fin 2),
      V3.pFlipDir (pg₁.mainDirAng ((V4.Dual.gridOf m).gapLeft s) + π / 2) bc₁.θ j ∈ U₁ :=
    fun s j => hB_out _ (Or.inr ⟨_, Or.inl (Or.inr ⟨(s, j), rfl⟩), rfl⟩)
  have hU1_qbend : ∀ (i : Fin m) (hi : 0 < i.val) (isOut : Bool) (j : Fin 7),
      let s := V4.Dual.qbendGap i isOut
      V3.qDir (pg₁.mainDirAng ((V4.Dual.gridOf m).gapLeft s) + π / 2) bc₁.θ
        (V3.qbendSign isOut) (V3.perpAxis i) j ∈ U₁ :=
    fun i hi isOut j => hB_out _ (Or.inr ⟨_, Or.inr ⟨(⟨i, hi⟩, isOut, j), rfl⟩, rfl⟩)
  let bc₀' : V3.BendChoice pg₀ r :=
    { bc₀ with
      hpflip_out := fun s j => hOut0_of_U0 (hU0_pflip s j)
      hqbend_out := fun i hi isOut j => hOut0_of_U0 (hU0_qbend i hi isOut j) }
  let bc₁' : V4.Dual.BendChoice pg₁ r :=
    { bc₁ with
      hpflip_out := fun s j => hOut1_of_U1 (hU1_pflip s j)
      hqbend_out := fun i hi isOut j => hOut1_of_U1 (hU1_qbend i hi isOut j) }
  -- Step 4: Invoke Copy 0 and Copy 1 quantitative packages
  obtain ⟨N₀, C_d₀, C_jet₀, G₀, hN₀_ge1, hCd₀_ge1, hCjet₀_nn, hG₀_props, hG₀_sub⟩ :=
    Copy0.copy0_package m pg₀ hr hsep₀ (fun p => hOut0_of_U0 (hU0_main p))
      (fun s l hsl => hOut0_of_U0 (hU0_lap s l hsl))
      bc₀' U₀ hU₀_open hU0_main hU0_lap hU0_pflip hU0_qbend
  obtain ⟨N₁, C_d₁, C_jet₁, G₁, hN₁_ge1, hCd₁_ge1, hCjet₁_nn, hG₁_props, hG₁_sub⟩ :=
    Copy1.copy1_package m pg₁ hr hsep₁ (fun p => hOut1_of_U1 (hU1_main p))
      (fun s l hsl => hOut1_of_U1 (hU1_lap s l hsl))
      bc₁' U₁ hU₁_open hU1_main hU1_lap hU1_pflip hU1_qbend
  let N_min : ℕ := max N₀ N₁
  let C_d : ℕ := max C_d₀ C_d₁
  let C_jet : ℕ → ℝ := fun k => max (C_jet₀ k) (C_jet₁ k)
  have hN_min_ge1 : 1 ≤ N_min := hN₀_ge1.trans (le_max_left _ _)
  have hCd_ge1 : 1 ≤ C_d := hCd₀_ge1.trans (le_max_left _ _)
  have hCjet_nn (k : ℕ) : 0 ≤ C_jet k := (hCjet₀_nn k).trans (le_max_left _ _)
  -- Step 5: Glue Copy 0 and rotated Copy 1 caps into a single norm `F_N N` for every `N ≥ N_min`
  let G_all (N : ℕ) : V3.SpecIdx m ⊕ V4.Dual.SpecIdx m → E m → ℝ :=
    Sum.elim (G₀ N) (fun idx y => G₁ N idx (R.symm y))
  have hF_N_ex : ∀ N : ℕ, N_min ≤ N →
      ∃ F : Gauge (m + 1), SmoothNorm F ∧
        (∀ x, Outside r u x → (F : E m → ℝ) =ᶠ[𝓝 x] fun y => ‖y‖) ∧
        (∀ i x, Cone r (u i) x → 0 < height (u i) x → (F : E m → ℝ) =ᶠ[𝓝 x] lift (u i) (G_all N i)) ∧
        (∀ (k : ℕ) (x : E m), x ∈ Metric.sphere (0 : E m) 1 →
          dist (iteratedFDeriv ℝ k F x) (iteratedFDeriv ℝ k (fun y : E m => ‖y‖) x) ≤
            C_jet k / (N : ℝ)) := by
    intro N hN
    have hN0 : N₀ ≤ N := (le_max_left _ _).trans hN
    have hN1 : N₁ ≤ N := (le_max_right _ _).trans hN
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    have hstr : ∀ i, Strong (G_all N i) := by
      rintro (idx₀ | idx₁)
      · exact (hG₀_props N hN0 idx₀).1
      · exact strong_comp_isometry (hG₁_props N hN1 idx₁).1 R.symm
    have hround : ∀ i y, r ≤ ‖y‖ → G_all N i y = bowl 1 y := by
      rintro (idx₀ | idx₁) y hy
      · exact (hG₀_props N hN0 idx₀).2.1 y hy
      · change G₁ N idx₁ (R.symm y) = bowl 1 y
        rw [(hG₁_props N hN1 idx₁).2.1 (R.symm y) (by simpa using hy), bowl_isometry]
    obtain ⟨F, hF_sm, hF_out, hF_cone, hF_jet⟩ := glue_caps_rate hu_axes hsep hstr hround
    refine ⟨F, hF_sm, hF_out, hF_cone, fun k x hx => ?_⟩
    refine hF_jet k (C_jet k / (N : ℝ)) x hx (div_nonneg (hCjet_nn k) hN_pos.le) ?_
    rintro (idx₀ | idx₁)
    · exact ((hG₀_props N hN0 idx₀).2.2 k x hx).trans
        (div_le_div_of_nonneg_right (le_max_left _ _) hN_pos.le)
    · have hcap_eq : singleCap (u (Sum.inr idx₁)) (G_all N (Sum.inr idx₁)) =
          singleCap (V4.Dual.specAxis pg₁ idx₁) (G₁ N idx₁) ∘ R.symm := by
        funext z
        change singleCap (R (V4.Dual.specAxis pg₁ idx₁)) (G₁ N idx₁ ∘ R.symm) z =
          singleCap (V4.Dual.specAxis pg₁ idx₁) (G₁ N idx₁) (R.symm z)
        simpa using singleCap_isometry R (V4.Dual.specAxis pg₁ idx₁) (G₁ N idx₁) (R.symm z)
      have hnorm_eq : (fun y : E m => ‖y‖) = (fun y : E m => ‖y‖) ∘ R.symm := by
        funext z; simp
      rw [hcap_eq, hnorm_eq, dist_iteratedFDeriv_comp_isometry R.symm]
      have hx' : R.symm x ∈ Metric.sphere (0 : E m) 1 := by
        simpa [Metric.mem_sphere] using hx
      exact ((hG₁_props N hN1 idx₁).2.2 k (R.symm x) hx').trans
        (div_le_div_of_nonneg_right (le_max_right _ _) hN_pos.le)
  -- Step 6: Define `Q₀ := C_d * N_min ^ 2` and `F Q` for all `Q : ℕ`
  let Q₀ : ℕ := C_d * N_min ^ 2
  have hsqrt_ge (Q : ℕ) (hQ : Q₀ ≤ Q) : N_min ≤ Nat.sqrt (Q / C_d) := by
    rw [Nat.le_sqrt]
    have hdiv : N_min * N_min ≤ Q / C_d := by
      rw [Nat.le_div_iff_mul_le (by omega : 0 < C_d)]
      have : C_d * (N_min * N_min) = Q₀ := by dsimp only [Q₀]; ring
      linarith
    exact hdiv
  let F : ℕ → Gauge (m + 1) := fun Q =>
    if hQ : Q₀ ≤ Q then (hF_N_ex (Nat.sqrt (Q / C_d)) (hsqrt_ge Q hQ)).choose
    else euclideanGauge (m + 1)
  have hF_sm : ∀ Q, SmoothNorm (F Q) := by
    intro Q
    dsimp only [F]
    split_ifs with hQ
    · exact (hF_N_ex (Nat.sqrt (Q / C_d)) (hsqrt_ge Q hQ)).choose_spec.1
    · exact euclideanGauge_smoothNorm (m + 1)
  have hrate : ∀ k : ℕ, ∃ C : ℝ, ∀ Q ≥ Q₀, ∀ x ∈ Metric.sphere (0 : V (m + 1)) 1,
      dist (iteratedFDeriv ℝ k (F Q) x) (iteratedFDeriv ℝ k (fun y : V (m + 1) => ‖y‖) x) ≤
        C / Real.sqrt (Q : ℝ) := by
    intro k
    refine ⟨2 * Real.sqrt (C_d : ℝ) * C_jet k, fun Q hQ x hx => ?_⟩
    dsimp only [F]
    rw [dite_eq_left hQ]
    let N := Nat.sqrt (Q / C_d)
    have hN : N_min ≤ N := hsqrt_ge Q hQ
    have hN1 : 1 ≤ N := hN_min_ge1.trans hN
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    have hQ_pos : (0 : ℝ) < (Q : ℝ) := by
      have hQ0_pos : 0 < Q₀ := by dsimp only [Q₀]; nlinarith
      exact_mod_cast (lt_of_lt_of_le hQ0_pos hQ)
    have hCd_pos : (0 : ℝ) < (C_d : ℝ) := by exact_mod_cast (by omega : 0 < C_d)
    have hlt_sq : Q / C_d < (N + 1) * (N + 1) := Nat.lt_succ_sqrt (Q / C_d)
    have hQ_lt : Q < C_d * ((N + 1) * (N + 1)) := by
      have hdiv_lt : Q < C_d * (Q / C_d + 1) := by
        have hmod := Nat.mod_lt Q (by omega : 0 < C_d)
        have hdm := Nat.div_add_mod Q C_d
        nlinarith
      have hle : Q / C_d + 1 ≤ (N + 1) * (N + 1) := hlt_sq
      exact lt_of_lt_of_le hdiv_lt (Nat.mul_le_mul_left C_d hle)
    have hQ_le_real : (Q : ℝ) ≤ (2 * Real.sqrt (C_d : ℝ) * (N : ℝ)) ^ 2 := by
      have h1 : (Q : ℝ) < (C_d : ℝ) * (((N : ℝ) + 1) ^ 2) := by
        exact_mod_cast (by simpa [sq] using hQ_lt : Q < C_d * (N + 1) ^ 2)
      have h2 : (N : ℝ) + 1 ≤ 2 * (N : ℝ) := by
        have : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
        linarith
      have h3 : ((N : ℝ) + 1) ^ 2 ≤ (2 * (N : ℝ)) ^ 2 := by nlinarith
      have h4 : (C_d : ℝ) * (2 * (N : ℝ)) ^ 2 = (2 * Real.sqrt (C_d : ℝ) * (N : ℝ)) ^ 2 := by
        rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hCd_pos.le]; ring
      nlinarith
    have hsqrt_le : Real.sqrt (Q : ℝ) ≤ 2 * Real.sqrt (C_d : ℝ) * (N : ℝ) := by
      have hnn : 0 ≤ 2 * Real.sqrt (C_d : ℝ) * (N : ℝ) := by positivity
      calc Real.sqrt (Q : ℝ)
          ≤ Real.sqrt ((2 * Real.sqrt (C_d : ℝ) * (N : ℝ)) ^ 2) := Real.sqrt_le_sqrt hQ_le_real
        _ = 2 * Real.sqrt (C_d : ℝ) * (N : ℝ) := Real.sqrt_sq hnn
    have hstep := (hF_N_ex N hN).choose_spec.2.2.2 k x hx
    refine hstep.trans ?_
    rw [div_le_div_iff₀ hN_pos (Real.sqrt_pos.mpr hQ_pos)]
    have hmul := mul_le_mul_of_nonneg_left hsqrt_le (hCjet_nn k)
    linarith
  refine ⟨Q₀, F, hF_sm, smoothLimit_of_rate hrate, hrate, ?_⟩
  -- Step 7: Realize EVERY period `q ≥ Q` for EVERY `Q ≥ Q₀` via Copy 0 (matching parity) or Copy 1 (opposite parity)
  intro Q hQ q hq
  let N := Nat.sqrt (Q / C_d)
  have hN : N_min ≤ N := hsqrt_ge Q hQ
  have hN0 : N₀ ≤ N := (le_max_left _ _).trans hN
  have hN1 : N₁ ≤ N := (le_max_right _ _).trans hN
  have hCdN2_le_q : C_d * N ^ 2 ≤ q := by
    have h1 : N ^ 2 ≤ Q / C_d := by simpa [sq] using Nat.sqrt_le (Q / C_d)
    have h2 : C_d * N ^ 2 ≤ C_d * (Q / C_d) := Nat.mul_le_mul_left C_d h1
    have h3 : C_d * (Q / C_d) ≤ Q := Nat.mul_div_le Q C_d
    exact h2.trans (h3.trans hq)
  have hFQ_eq : F Q = (hF_N_ex N hN).choose := by dsimp only [F]; rw [dite_eq_left hQ]
  rw [hFQ_eq]
  set FN := (hF_N_ex N hN).choose
  have hFN_spec := (hF_N_ex N hN).choose_spec
  by_cases hpar : q % 2 = m % 2
  · -- Copy 0: parity `m % 2`
    obtain ⟨S₀, hS₀_par, hS₀_le⟩ :=
      hG₀_sub N hN0 FN hFN_spec.1 (fun x hx => hFN_spec.2.1 x hx)
        (fun idx x hcone hht => hFN_spec.2.2.1 (Sum.inl idx) x hcone hht)
    have hcard_le : Fintype.card S₀.I ≤ q :=
      hS₀_le.trans ((Nat.mul_le_mul_right (N ^ 2) (le_max_left C_d₀ C_d₁)).trans hCdN2_le_q)
    let r_sub : ℕ := (q - Fintype.card S₀.I) / 2
    have hq_eq : Fintype.card S₀.I + 2 * r_sub = q := by omega
    obtain ⟨Ω, hΩ, hfam⟩ := S₀.openFamily_add_even r_sub
    rw [hq_eq] at hfam
    exact ⟨Ω, hΩ, fun _ => hΩ.simplyConnected, hfam⟩
  · -- Copy 1: parity `(m + 1) % 2`, realized on `gaugeComp FN R` and pushed forward by `R`
    have hpar1 : q % 2 = (m + 1) % 2 := by omega
    have hFN_R_sm : SmoothNorm (gaugeComp FN R) := gaugeComp_smoothNorm hFN_spec.1 R
    have hFN_R_round : ∀ y ∈ U₁, (gaugeComp FN R : E m → ℝ) =ᶠ[𝓝 y] fun z => ‖z‖ := by
      intro y hy
      have h1 := hFN_spec.2.1 (R y) hy
      filter_upwards [R.continuous.continuousAt.eventually h1] with z hz
      change FN (R z) = ‖z‖
      rw [hz, R.norm_map]
    have hFN_R_caps : ∀ (idx : V4.Dual.SpecIdx m) (y : E m),
        Cone r (V4.Dual.specAxis pg₁ idx) y → 0 < height (V4.Dual.specAxis pg₁ idx) y →
        (gaugeComp FN R : E m → ℝ) =ᶠ[𝓝 y] lift (V4.Dual.specAxis pg₁ idx) (G₁ N idx) := by
      intro idx y hcone hht
      have hcone' : Cone r (u (Sum.inr idx)) (R y) :=
        (cone_isometry_iff R r (V4.Dual.specAxis pg₁ idx) y).mpr hcone
      have hht' : 0 < height (u (Sum.inr idx)) (R y) := by
        simpa only [u, Sum.elim_inr, height_isometry] using hht
      have h1 := hFN_spec.2.2.1 (Sum.inr idx) (R y) hcone' hht'
      filter_upwards [R.continuous.continuousAt.eventually h1] with z hz
      change FN (R z) = lift (V4.Dual.specAxis pg₁ idx) (G₁ N idx) z
      rw [hz]
      exact lift_isometry R (V4.Dual.specAxis pg₁ idx) (G₁ N idx) z
    obtain ⟨S₁, hS₁_par, hS₁_le⟩ := hG₁_sub N hN1 (gaugeComp FN R) hFN_R_sm hFN_R_round hFN_R_caps
    have hcard_le : Fintype.card S₁.I ≤ q :=
      hS₁_le.trans ((Nat.mul_le_mul_right (N ^ 2) (le_max_right C_d₀ C_d₁)).trans hCdN2_le_q)
    let r_sub : ℕ := (q - Fintype.card S₁.I) / 2
    have hq_eq : Fintype.card S₁.I + 2 * r_sub = q := by omega
    obtain ⟨Ω₁, hΩ₁, hfam₁⟩ := S₁.openFamily_add_even r_sub
    rw [hq_eq] at hfam₁
    have hΩ : V3.Domain (R '' Ω₁) := domain_image_isometry hΩ₁ R
    exact ⟨R '' Ω₁, hΩ, fun _ => hΩ.simplyConnected, openFamily_of_isometry hFN_spec.1 R hfam₁⟩

end MinkowskiBilliard.V4
