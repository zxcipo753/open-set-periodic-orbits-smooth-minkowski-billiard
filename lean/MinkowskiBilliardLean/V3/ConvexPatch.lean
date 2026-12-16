module

public import MinkowskiBilliardLean.V3.LapDrift
public import MinkowskiBilliardLean.V3.SwitchSchedule
public import MinkowskiBilliardLean.SmoothGluing
public import MinkowskiBilliardLean.RepairNormals
public import MinkowskiBilliardLean.RetainedChanges

/-! General spherical charts `sphChart v W`, universal flat-wall reflection,
    forward/reverse 1-coordinate planar change patches (with exact planar tilted normal),
    2-edge middle-lap repair patches, and arbitrarily scaled global convex switch walls. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff
namespace MinkowskiBilliard.V3

open Real Circular Caps Shear

section OrthoSpherical

variable {m : ℕ}

/-- An orthonormal transverse frame `W : Fin m → E m` orthogonal to unit direction `v : E m`. -/
structure OrthoFrame (v : E m) (W : Fin m → E m) : Prop where
  hunit : inner ℝ v v = 1
  horth : ∀ k, inner ℝ v (W k) = 0
  hW : ∀ j k, inner ℝ (W j) (W k) = if j = k then 1 else 0

theorem OrthoFrame.norm_v {v : E m} {W : Fin m → E m} (h : OrthoFrame v W) : ‖v‖ = 1 := by
  have hsq : ‖v‖ ^ 2 = 1 := by rw [← real_inner_self_eq_norm_sq, h.hunit]
  nlinarith [norm_nonneg v]

theorem OrthoFrame.transport {v1 v2 : E m} {W1 : Fin m → E m}
    (h1 : OrthoFrame v1 W1) (hv2 : inner ℝ v2 v2 = 1) (hne : v1 ≠ v2) :
    OrthoFrame v2 (fun k => refl v1 v2 (W1 k)) := by
  have hself : refl v1 v2 v1 = v2 := by
    unfold refl
    have hnorm : ‖v2 - v1‖ ^ 2 = 2 - 2 * inner ℝ v2 v1 := by
      rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
        hv2, h1.hunit, real_inner_comm v1 v2]; ring
    have hnz : ‖v2 - v1‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne.symm))
    have hin : inner ℝ (v2 - v1) v1 = inner ℝ v2 v1 - 1 := by
      rw [inner_sub_left, h1.hunit]
    rw [hin, hnorm, show 2 * (inner ℝ v2 v1 - 1) / (2 - 2 * inner ℝ v2 v1) = -1 by
      have hne2 : 2 - 2 * inner ℝ v2 v1 ≠ 0 := by rw [← hnorm]; exact hnz
      rw [div_eq_iff hne2]; ring]
    module
  refine ⟨hv2, fun k => ?_, fun j k => ?_⟩
  · calc inner ℝ v2 (refl v1 v2 (W1 k))
        = inner ℝ (refl v1 v2 v1) (refl v1 v2 (W1 k)) := by rw [hself]
      _ = inner ℝ v1 (W1 k) := refl_inner hne v1 (W1 k)
      _ = 0 := h1.horth k
  · rw [refl_inner hne, h1.hW j k]

/-- Standard spherical chart around unit direction `v` with orthonormal transverse frame `W`. -/
def sphChart (v : E m) (W : Fin m → E m) (u : U m) : E m :=
  radial u • v + ∑ k : Fin m, u k • W k

@[simp] theorem sphChart_zero (v : E m) (W : Fin m → E m) : sphChart v W 0 = v := by
  simp [sphChart]

def sphLin (W : Fin m → E m) : U m →L[ℝ] E m :=
  ∑ k : Fin m, (ContinuousLinearMap.proj k : U m →L[ℝ] ℝ).smulRight (W k)

theorem sphLin_apply (W : Fin m → E m) (u : U m) :
    sphLin W u = ∑ k : Fin m, u k • W k := by
  simp [sphLin]

theorem sphChart_eq (v : E m) (W : Fin m → E m) (u : U m) :
    sphChart v W u = radial u • v + sphLin W u := by
  rw [sphChart, sphLin_apply]

theorem sphChart_smooth (v : E m) (W : Fin m → E m) :
    ∀ᶠ u in 𝓝 (0 : U m), ContDiffAt ℝ ∞ (sphChart v W) u := by
  filter_upwards [radial_near] with u hu
  have h1 : ContDiffAt ℝ ∞ (fun y : U m => radial y • v + sphLin W y) u :=
    (hu.1.smul contDiffAt_const).add (sphLin W).contDiff.contDiffAt
  exact h1.congr_of_eventuallyEq (Eventually.of_forall fun y => sphChart_eq v W y)

theorem sphChart_deriv (v : E m) (W : Fin m → E m) (u : U m) :
    fderiv ℝ (sphChart v W) 0 u = fderiv ℝ radial 0 u • v + sphLin W u := by
  have hd := ((radial_near (m := m)).self_of_nhds.1.differentiableAt (by simp)).hasFDerivAt
  have heq : sphChart v W = fun y => radial y • v + sphLin W y := funext (sphChart_eq v W)
  rw [heq]
  exact DFunLike.congr_fun (((hd.smul_const v).add (sphLin W).hasFDerivAt).fderiv) u

theorem sphLin_perp {v : E m} {W : Fin m → E m} (h : OrthoFrame v W) (u : U m) :
    inner ℝ v (sphLin W u) = 0 := by
  rw [sphLin_apply, inner_sum]
  exact Finset.sum_eq_zero fun k _ => by rw [inner_smul_right, h.horth k, mul_zero]

theorem sphLin_sq {v : E m} {W : Fin m → E m} (h : OrthoFrame v W) (u : U m) :
    inner ℝ (sphLin W u) (sphLin W u) = norm2 u := by
  rw [sphLin_apply, inner_sum]
  unfold norm2
  apply Finset.sum_congr rfl
  intro j _
  rw [sum_inner]
  rw [Finset.sum_eq_single j]
  · rw [real_inner_smul_left, inner_smul_right, h.hW j j, ite_eq_left rfl]; ring
  · intro k _ hkj
    rw [real_inner_smul_left, inner_smul_right, h.hW k j, ite_eq_right hkj]; ring
  · simp

theorem sphChart_inner_v {v : E m} {W : Fin m → E m} (h : OrthoFrame v W) (u : U m) :
    inner ℝ v (sphChart v W u) = radial u := by
  rw [sphChart_eq, inner_add_right, inner_smul_right, h.hunit, sphLin_perp h, mul_one, add_zero]

theorem sphChart_norm {v : E m} {W : Fin m → E m} (h : OrthoFrame v W) :
    ∀ᶠ u in 𝓝 (0 : U m), ‖sphChart v W u‖ = 1 := by
  filter_upwards [radial_near] with u hu
  have he : inner ℝ (sphChart v W u) (sphChart v W u) = 1 := by
    have hp : inner ℝ (sphLin W u) v = 0 := by rw [real_inner_comm, sphLin_perp h]
    rw [sphChart_eq, inner_add_left, inner_add_right, inner_add_right,
      real_inner_smul_left, real_inner_smul_left, inner_smul_right, inner_smul_right,
      h.hunit, sphLin_perp h, hp, sphLin_sq h]
    linarith [hu.2.2]
  rw [real_inner_self_eq_norm_sq] at he
  nlinarith [norm_nonneg (sphChart v W u)]

theorem sphLin_ker {v : E m} {W : Fin m → E m} (h : OrthoFrame v W) {u : U m}
    (hu : sphLin W u = 0) : u = 0 := by
  have he := (sphLin_sq h u).symm
  rw [hu, inner_zero_left] at he
  ext j
  have hl : (u j) ^ 2 ≤ norm2 u :=
    Finset.single_le_sum (f := fun k => (u k) ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
  exact sq_eq_zero_iff.mp (le_antisymm (hl.trans_eq he) (sq_nonneg _))

theorem sphChart_full {v : E m} {W : Fin m → E m} (h : OrthoFrame v W) (y : E m)
    (hv : height v y = 0) (ht : ∀ u, inner ℝ (fderiv ℝ (sphChart v W) 0 u) y = 0) : y = 0 := by
  change inner ℝ v y = 0 at hv
  let L : (ℝ × U m) →L[ℝ] E m :=
    (ContinuousLinearMap.fst ℝ ℝ (U m)).smulRight v +
    (sphLin W).comp (ContinuousLinearMap.snd ℝ ℝ (U m))
  have hi : L.IsInvertible := by
    apply Caps.invertible _ (by simp [E, V, U, K, Module.finrank_prod, add_comm])
    rintro ⟨t, u⟩ he
    change t • v + sphLin W u = 0 at he
    have hh := congrArg (fun z => inner ℝ v z) he
    rw [inner_add_right, inner_smul_right, h.hunit, sphLin_perp h, inner_zero_right, mul_one, add_zero] at hh
    subst t
    rw [zero_smul, zero_add] at he
    exact Prod.ext rfl (sphLin_ker h he)
  obtain ⟨⟨t, u⟩, he⟩ := hi.surjective y
  change t • v + sphLin W u = y at he
  have hh := ht u
  rw [sphChart_deriv, inner_add_left, real_inner_smul_left, hv, mul_zero, zero_add] at hh
  refine inner_self_eq_zero.mp (show inner ℝ y y = 0 from ?_)
  conv_lhs => lhs; rw [← he]
  rw [inner_add_left, real_inner_smul_left, hv, hh, mul_zero, zero_add]

theorem sphChart_deform {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {v : E m} {W : Fin m → E m} {q : P → U m → E m} (h : OrthoFrame v W)
    (hs : ∀ᶠ z in 𝓝 0, ContDiffAt ℝ ∞ (uncurry q) z) (he : q 0 =ᶠ[𝓝 0] sphChart v W) :
    Deform v q := by
  refine ⟨hs, he.eq_of_nhds.trans (sphChart_zero v W), ?_, ?_⟩
  · filter_upwards [he, sphChart_norm h] with u hu hv
    rw [hu, hv]
  · rw [he.fderiv_eq]
    exact sphChart_full h

theorem sphChart_round_realized {F : Gauge (m + 1)} {v : E m} {W : Fin m → E m}
    (h : OrthoFrame v W) (hf : (F : E m → ℝ) =ᶠ[𝓝 v] fun x => ‖x‖) :
    Realized F (sphChart v W) v :=
  round_realized (sphChart_smooth v W) (sphChart_zero v W) (sphChart_norm h) (sphChart_full h) hf

/-- Universal flat-wall reflection law for ANY two distinct unit directions `v1 ≠ v2`! -/
theorem sphChart_flat {v1 v2 : E m} {W1 : Fin m → E m} (u : U m) :
    ∃ t : ℝ, sphChart v1 W1 u - sphChart v2 (fun k => refl v1 v2 (W1 k)) u = t • (v1 - v2) := by
  let c (k : Fin m) : ℝ := -(2 * inner ℝ (v2 - v1) (W1 k) / ‖v2 - v1‖ ^ 2)
  refine ⟨radial u + ∑ k : Fin m, u k * c k, ?_⟩
  unfold sphChart
  have hWdiff (k : Fin m) : W1 k - refl v1 v2 (W1 k) = c k • (v1 - v2) := by
    unfold refl c
    rw [sub_sub_cancel, show v2 - v1 = -(v1 - v2) by abel, smul_neg, neg_smul]
  calc radial u • v1 + (∑ k : Fin m, u k • W1 k) -
        (radial u • v2 + ∑ k : Fin m, u k • refl v1 v2 (W1 k))
      = radial u • (v1 - v2) + ((∑ k : Fin m, u k • W1 k) -
          (∑ k : Fin m, u k • refl v1 v2 (W1 k))) := by rw [smul_sub]; abel
    _ = radial u • (v1 - v2) + ∑ k : Fin m, u k • (W1 k - refl v1 v2 (W1 k)) := by
          rw [← Finset.sum_sub_distrib]
          congr 1; exact Finset.sum_congr rfl fun k _ => (smul_sub _ _ _).symm
    _ = radial u • (v1 - v2) + ∑ k : Fin m, (u k * c k) • (v1 - v2) := by
          congr 1; apply Finset.sum_congr rfl; intro k _; rw [hWdiff k, smul_smul]
    _ = (radial u + ∑ k : Fin m, u k * c k) • (v1 - v2) := by
          rw [← Finset.sum_smul, add_smul]

end OrthoSpherical

section PlanarPatches

variable {m : ℕ} [NeZero m]

/-- 2D determinant in the `(e0, e1)` plane. -/
def planarDet (x y : E m) : ℝ :=
  inner ℝ (e0 (m := m)) x * inner ℝ (e1 (m := m)) y -
    inner ℝ (e1 (m := m)) x * inner ℝ (e0 (m := m)) y

/-- Exact 2D Cramer's rule in the `(e0, e1)` plane. -/
theorem planar_resolve {a b d : E m} (ha : IsPlanar a) (hb : IsPlanar b) (hd : IsPlanar d)
    (hdet : planarDet a b ≠ 0) :
    d = (planarDet d b / planarDet a b) • a + (planarDet a d / planarDet a b) • b := by
  have hR : IsPlanar ((planarDet d b / planarDet a b) • a + (planarDet a d / planarDet a b) • b) :=
    (ha.smul _).add (hb.smul _)
  apply IsPlanar.eq_of_inner hd hR 0
  · have hd0 : dir2 (m := m) 0 = e0 := by simp [dir2]
    rw [hd0, inner_add_right, inner_smul_right, inner_smul_right]
    unfold planarDet at hdet ⊢
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff hdet]; ring
  · have hl0 : left2 (m := m) 0 = e1 := by simp [left2]
    rw [hl0, inner_add_right, inner_smul_right, inner_smul_right]
    unfold planarDet at hdet ⊢
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff hdet]; ring

omit [NeZero m] in
theorem fderiv_radial_zero : fderiv ℝ (radial (m := m)) 0 = 0 := by
  have hsq : ∀ᶠ u : U m in 𝓝 0, radial u ^ 2 = 1 - norm2 u :=
    radial_near.mono fun _ h => h.2.2
  have hdr : DifferentiableAt ℝ (radial (m := m)) 0 :=
    radial_near.self_of_nhds.1.differentiableAt (by simp)
  have h1 : HasFDerivAt (fun u : U m => radial u ^ 2) ((2 * radial (0 : U m)) • fderiv ℝ radial 0) 0 := by
    convert hdr.hasFDerivAt.pow 2 using 1
    ext y; simp
  have h2 : HasFDerivAt (fun u : U m => 1 - norm2 u) (0 : U m →L[ℝ] ℝ) 0 := by
    have hnorm : HasFDerivAt (fun u : U m => norm2 u) (0 : U m →L[ℝ] ℝ) 0 := by
      have he (j : K m) : HasFDerivAt (fun u : U m => (u j) ^ 2) (0 : U m →L[ℝ] ℝ) 0 := by
        have hp : HasFDerivAt (fun u : U m => u j) (ContinuousLinearMap.proj j) 0 :=
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : K m => ℝ) j).hasFDerivAt
        convert hp.pow 2 using 1
        ext y; simp
      simpa only [norm2, Finset.sum_const_zero] using
        HasFDerivAt.fun_sum (u := Finset.univ) (fun j _ => he j)
    simpa only [zero_sub, neg_zero] using (hasFDerivAt_const (1 : ℝ) (0 : U m)).fun_sub hnorm
  have heq := h1.unique (h2.congr_of_eventuallyEq hsq)
  rw [radial_zero, mul_one] at heq
  exact smul_right_injective (U m →L[ℝ] ℝ) (by norm_num : (2 : ℝ) ≠ 0) (heq.trans (smul_zero 2).symm)

/-- If a vector `n : E m` is orthogonal to all passive frame vectors `W k` (`k ≠ i`),
    where `v` and `W i` are planar and `(v, W)` is an orthonormal frame, then `n` is planar! -/
theorem isPlanar_of_orth_passive {v : E m} {W : Fin m → E m} {i : Fin m}
    (hF : OrthoFrame v W) (hv : IsPlanar v) (hWi : IsPlanar (W i))
    {n : E m} (horth : ∀ k, k ≠ i → inner ℝ (W k) n = 0) : IsPlanar n := by
  -- Express n in the orthonormal basis {v} ∪ {W k} of E m
  let L : (ℝ × U m) →L[ℝ] E m :=
    (ContinuousLinearMap.fst ℝ ℝ (U m)).smulRight v +
    (sphLin W).comp (ContinuousLinearMap.snd ℝ ℝ (U m))
  have hi : L.IsInvertible := by
    apply Caps.invertible _ (by simp [E, V, U, K, Module.finrank_prod, add_comm])
    rintro ⟨t, u⟩ he
    change t • v + sphLin W u = 0 at he
    have hh := congrArg (fun z => inner ℝ v z) he
    rw [inner_add_right, inner_smul_right, hF.hunit, sphLin_perp hF, inner_zero_right, mul_one, add_zero] at hh
    subst t
    rw [zero_smul, zero_add] at he
    exact Prod.ext rfl (sphLin_ker hF he)
  obtain ⟨⟨t, u⟩, he⟩ := hi.surjective n
  change t • v + sphLin W u = n at he
  have huk (k : Fin m) (hk : k ≠ i) : u k = 0 := by
    have h0 := horth k hk
    rw [← he, inner_add_right, inner_smul_right, real_inner_comm v (W k), hF.horth k, mul_zero, zero_add,
      sphLin_apply, inner_sum] at h0
    rw [Finset.sum_eq_single k] at h0
    · rw [inner_smul_right, hF.hW k k, ite_eq_left rfl, mul_one] at h0; exact h0
    · intro j _ hjk
      rw [inner_smul_right, hF.hW k j, ite_eq_right hjk.symm, mul_zero]
    · simp
  have hn_eq : n = t • v + u i • W i := by
    rw [← he, sphLin_apply, Finset.sum_eq_single i]
    · intro k _ hk; rw [huk k hk, zero_smul]
    · simp
  rw [hn_eq]
  exact (hv.smul t).add (hWi.smul (u i))

/-- Forward 1-coordinate planar change patch: transforms `sphChart v0 W0 u` → `sphChart v2 W2 (Ψ p u)`. -/
def sphModFwd {P : Type} (v0 v1 v2 : E m) (W1 W2 : Fin m → E m) (Ψ : P → U m → U m)
    (p : P) (u : U m) : E m :=
  let Δ := sphChart v2 W2 u - sphChart v2 W2 (Ψ p u)
  sphChart v1 W1 u + (-(planarDet Δ (v1 - v2) / planarDet (v1 - v0) (v1 - v2))) • (v1 - v0)

/-- Reverse 1-coordinate planar change patch: transforms `sphChart v0 W0 (Ψ p u)` → `sphChart v2 W2 u`. -/
def sphModRev {P : Type} (v0 v1 v2 : E m) (W0 W1 : Fin m → E m) (Ψ : P → U m → U m)
    (p : P) (u : U m) : E m :=
  let Δ := sphChart v0 W0 (Ψ p u) - sphChart v0 W0 u
  sphChart v1 W1 u + (planarDet Δ (v0 - v1) / planarDet (v1 - v2) (v0 - v1)) • (v1 - v2)

theorem sphModFwd_laws {P : Type} {v0 v1 v2 : E m} {W0 W1 W2 : Fin m → E m}
    {Ψ : P → U m → U m} {i : Fin m}
    (hv0 : IsPlanar v0) (hv1 : IsPlanar v1) (hv2 : IsPlanar v2) (hW2i : IsPlanar (W2 i))
    (hdet : planarDet (v1 - v0) (v1 - v2) ≠ 0)
    (hW1 : W1 = fun k => refl v0 v1 (W0 k)) (hW2 : W2 = fun k => refl v1 v2 (W1 k))
    (hpass : ∀ p u k, k ≠ i → Ψ p u k = u k) (p : P) (u : U m) :
    (∃ t1 : ℝ, sphChart v0 W0 u - sphModFwd v0 v1 v2 W1 W2 Ψ p u = t1 • (v0 - v1)) ∧
    (∃ t2 : ℝ, sphModFwd v0 v1 v2 W1 W2 Ψ p u - sphChart v2 W2 (Ψ p u) = t2 • (v1 - v2)) := by
  let Δ := sphChart v2 W2 u - sphChart v2 W2 (Ψ p u)
  let cA := planarDet Δ (v1 - v2) / planarDet (v1 - v0) (v1 - v2)
  let cB := planarDet (v1 - v0) Δ / planarDet (v1 - v0) (v1 - v2)
  have hΔ_eq : Δ = (radial u - radial (Ψ p u)) • v2 + (u i - Ψ p u i) • W2 i := by
    dsimp only [Δ]; unfold sphChart
    have hsum : (∑ k : Fin m, u k • W2 k) - (∑ k : Fin m, Ψ p u k • W2 k) = (u i - Ψ p u i) • W2 i := by
      rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i]
      · rw [sub_smul]
      · intro k _ hk; rw [hpass p u k hk, sub_self]
      · simp
    rw [sub_smul]; linear_combination (norm := module) hsum
  have hΔ_pl : IsPlanar Δ := by rw [hΔ_eq]; exact (hv2.smul _).add (hW2i.smul _)
  have hres := planar_resolve (hv1.sub hv0) (hv1.sub hv2) hΔ_pl hdet
  constructor
  · obtain ⟨t0, ht0⟩ := sphChart_flat (v1 := v0) (v2 := v1) (W1 := W0) u
    rw [← hW1] at ht0
    refine ⟨t0 - cA, ?_⟩
    unfold sphModFwd
    change sphChart v0 W0 u - (sphChart v1 W1 u + (-cA) • (v1 - v0)) = _
    rw [show sphChart v0 W0 u - (sphChart v1 W1 u + (-cA) • (v1 - v0)) =
      (sphChart v0 W0 u - sphChart v1 W1 u) + cA • (v1 - v0) by module, ht0,
      show v1 - v0 = -(v0 - v1) by abel]
    module
  · obtain ⟨t0, ht0⟩ := sphChart_flat (v1 := v1) (v2 := v2) (W1 := W1) u
    rw [← hW2] at ht0
    refine ⟨t0 + cB, ?_⟩
    unfold sphModFwd
    change (sphChart v1 W1 u + (-cA) • (v1 - v0)) - sphChart v2 W2 (Ψ p u) = _
    have hsub : (sphChart v1 W1 u + (-cA) • (v1 - v0)) - sphChart v2 W2 (Ψ p u) =
        (sphChart v1 W1 u - sphChart v2 W2 u) + (Δ + (-cA) • (v1 - v0)) := by dsimp only [Δ]; abel
    rw [hsub, ht0, hres]
    dsimp only [cA, cB]; module

theorem sphModRev_laws {P : Type} {v0 v1 v2 : E m} {W0 W1 W2 : Fin m → E m}
    {Ψ : P → U m → U m} {i : Fin m}
    (hv0 : IsPlanar v0) (hv1 : IsPlanar v1) (hv2 : IsPlanar v2) (hW0i : IsPlanar (W0 i))
    (hdet : planarDet (v1 - v2) (v0 - v1) ≠ 0)
    (hW1 : W1 = fun k => refl v0 v1 (W0 k)) (hW2 : W2 = fun k => refl v1 v2 (W1 k))
    (hpass : ∀ p u k, k ≠ i → Ψ p u k = u k) (p : P) (u : U m) :
    (∃ t1 : ℝ, sphChart v0 W0 (Ψ p u) - sphModRev v0 v1 v2 W0 W1 Ψ p u = t1 • (v0 - v1)) ∧
    (∃ t2 : ℝ, sphModRev v0 v1 v2 W0 W1 Ψ p u - sphChart v2 W2 u = t2 • (v1 - v2)) := by
  let Δ := sphChart v0 W0 (Ψ p u) - sphChart v0 W0 u
  let cA := planarDet Δ (v0 - v1) / planarDet (v1 - v2) (v0 - v1)
  let cB := planarDet (v1 - v2) Δ / planarDet (v1 - v2) (v0 - v1)
  have hΔ_eq : Δ = (radial (Ψ p u) - radial u) • v0 + (Ψ p u i - u i) • W0 i := by
    dsimp only [Δ]; unfold sphChart
    have hsum : (∑ k : Fin m, Ψ p u k • W0 k) - (∑ k : Fin m, u k • W0 k) = (Ψ p u i - u i) • W0 i := by
      rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i]
      · rw [sub_smul]
      · intro k _ hk; rw [hpass p u k hk, sub_self]
      · simp
    rw [sub_smul]; linear_combination (norm := module) hsum
  have hΔ_pl : IsPlanar Δ := by rw [hΔ_eq]; exact (hv0.smul _).add (hW0i.smul _)
  have hres := planar_resolve (hv1.sub hv2) (hv0.sub hv1) hΔ_pl hdet
  constructor
  · obtain ⟨t0, ht0⟩ := sphChart_flat (v1 := v0) (v2 := v1) (W1 := W0) u
    rw [← hW1] at ht0
    refine ⟨t0 + cB, ?_⟩
    unfold sphModRev
    change sphChart v0 W0 (Ψ p u) - (sphChart v1 W1 u + cA • (v1 - v2)) = _
    have hsub : sphChart v0 W0 (Ψ p u) - (sphChart v1 W1 u + cA • (v1 - v2)) =
        (sphChart v0 W0 u - sphChart v1 W1 u) + (Δ - cA • (v1 - v2)) := by dsimp only [Δ]; abel
    rw [hsub, ht0, hres]
    dsimp only [cA, cB]; module
  · obtain ⟨t0, ht0⟩ := sphChart_flat (v1 := v1) (v2 := v2) (W1 := W1) u
    rw [← hW2] at ht0
    refine ⟨t0 + cA, ?_⟩
    unfold sphModRev
    change (sphChart v1 W1 u + cA • (v1 - v2)) - sphChart v2 W2 u = _
    rw [show (sphChart v1 W1 u + cA • (v1 - v2)) - sphChart v2 W2 u =
      (sphChart v1 W1 u - sphChart v2 W2 u) + cA • (v1 - v2) by module, ht0]
    module

private theorem planarDet_smooth {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {f : X → E m} {b : E m} {x : X} (hf : ContDiffAt ℝ ∞ f x) :
    ContDiffAt ℝ ∞ (fun z => planarDet (f z) b) x := by
  unfold planarDet
  exact (((innerSL ℝ (e0 (m := m))).contDiff.contDiffAt.comp x hf).mul contDiffAt_const).sub
    (((innerSL ℝ (e1 (m := m))).contDiff.contDiffAt.comp x hf).mul contDiffAt_const)

theorem sphModFwd_deform {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {v0 v1 v2 : E m} {W1 W2 : Fin m → E m} {Ψ : P → U m → U m}
    (hF1 : OrthoFrame v1 W1)
    (hΨ_sm : ∀ᶠ z in 𝓝 (0 : P × U m), ContDiffAt ℝ ∞ (uncurry Ψ) z)
    (hΨ_zero : Ψ 0 0 = 0)
    (hΨ_id : Ψ 0 =ᶠ[𝓝 0] id) :
    Deform v1 (sphModFwd v0 v1 v2 W1 W2 Ψ) := by
  apply sphChart_deform hF1
  · have ht : Tendsto (uncurry Ψ) (𝓝 (0 : P × U m)) (𝓝 0) := by
      have h0 : uncurry Ψ 0 = 0 := hΨ_zero
      simpa only [h0] using hΨ_sm.self_of_nhds.continuousAt.tendsto
    have hu : Tendsto (Prod.snd : P × U m → U m) (𝓝 0) (𝓝 0) := continuous_snd.tendsto _
    filter_upwards [hΨ_sm, ht.eventually (sphChart_smooth v2 W2),
      hu.eventually (sphChart_smooth v2 W2), hu.eventually (sphChart_smooth v1 W1)]
      with z hψ hsΨ hs2 hs1
    have hΔ : ContDiffAt ℝ ∞ (fun y : P × U m => sphChart v2 W2 y.2 - sphChart v2 W2 (uncurry Ψ y)) z :=
      (hs2.comp z contDiffAt_snd).sub (hsΨ.comp z hψ)
    have hlam : ContDiffAt ℝ ∞ (fun y : P × U m =>
        -(planarDet (sphChart v2 W2 y.2 - sphChart v2 W2 (uncurry Ψ y)) (v1 - v2) /
          planarDet (v1 - v0) (v1 - v2))) z :=
      ((planarDet_smooth hΔ).div_const _).neg
    exact (hs1.comp z contDiffAt_snd).add (hlam.smul contDiffAt_const)
  · filter_upwards [hΨ_id] with u hu
    unfold sphModFwd
    rw [hu, id_eq, sub_self]
    simp [planarDet]

theorem sphModRev_deform {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {v0 v1 v2 : E m} {W0 W1 : Fin m → E m} {Ψ : P → U m → U m}
    (hF1 : OrthoFrame v1 W1)
    (hΨ_sm : ∀ᶠ z in 𝓝 (0 : P × U m), ContDiffAt ℝ ∞ (uncurry Ψ) z)
    (hΨ_zero : Ψ 0 0 = 0)
    (hΨ_id : Ψ 0 =ᶠ[𝓝 0] id) :
    Deform v1 (sphModRev v0 v1 v2 W0 W1 Ψ) := by
  apply sphChart_deform hF1
  · have ht : Tendsto (uncurry Ψ) (𝓝 (0 : P × U m)) (𝓝 0) := by
      have h0 : uncurry Ψ 0 = 0 := hΨ_zero
      simpa only [h0] using hΨ_sm.self_of_nhds.continuousAt.tendsto
    have hu : Tendsto (Prod.snd : P × U m → U m) (𝓝 0) (𝓝 0) := continuous_snd.tendsto _
    filter_upwards [hΨ_sm, ht.eventually (sphChart_smooth v0 W0),
      hu.eventually (sphChart_smooth v0 W0), hu.eventually (sphChart_smooth v1 W1)]
      with z hψ hsΨ hs0 hs1
    have hΔ : ContDiffAt ℝ ∞ (fun y : P × U m => sphChart v0 W0 (uncurry Ψ y) - sphChart v0 W0 y.2) z :=
      (hsΨ.comp z hψ).sub (hs0.comp z contDiffAt_snd)
    have hlam : ContDiffAt ℝ ∞ (fun y : P × U m =>
        planarDet (sphChart v0 W0 (uncurry Ψ y) - sphChart v0 W0 y.2) (v0 - v1) /
          planarDet (v1 - v2) (v0 - v1)) z :=
      (planarDet_smooth hΔ).div_const _
    exact (hs1.comp z contDiffAt_snd).add (hlam.smul contDiffAt_const)
  · filter_upwards [hΨ_id] with u hu
    unfold sphModRev
    rw [hu, id_eq, sub_self]
    simp [planarDet]

omit [NeZero m] in
private theorem adjust_passive_deriv_zero {i : K m} {a : U m → ℝ}
    (ha : ContDiffAt ℝ ∞ a 0) (k : K m) (hk : k ≠ i) :
    fderiv ℝ (fun u : U m => adjust i a u i) 0 (Pi.single k (1 : ℝ)) = 0 ∧
    fderiv ℝ (fun u : U m => radial (adjust i a u)) 0 (Pi.single k (1 : ℝ)) = 0 := by
  have h1 : HasFDerivAt (fun u : U m => adjust i a u i)
      (a 0 • (ContinuousLinearMap.proj i : U m →L[ℝ] ℝ)) 0 := by
    have heq : (fun u : U m => adjust i a u i) = fun u => a u * u i := by
      ext u; simp [adjust, dilate_self]
    rw [heq]
    have hd := (ha.differentiableAt (by simp)).hasFDerivAt.fun_mul
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : K m => ℝ) i).hasFDerivAt
    simpa only [ContinuousLinearMap.proj_apply, Pi.zero_apply, zero_smul, add_zero] using hd
  have h1_val : fderiv ℝ (fun u : U m => adjust i a u i) 0 (Pi.single k (1 : ℝ)) = 0 := by
    rw [h1.fderiv, smul_apply, ContinuousLinearMap.proj_apply, Pi.single_eq_of_ne hk.symm, smul_zero]
  have hadj_sm : ContDiffAt ℝ ∞ (adjust i a) 0 := smooth_dilate i ha contDiffAt_id
  have hrad : HasFDerivAt (fun u : U m => radial (adjust i a u)) (0 : U m →L[ℝ] ℝ) 0 := by
    have hr := (radial_near (m := m)).self_of_nhds.1.differentiableAt (by simp) |>.hasFDerivAt
    rw [fderiv_radial_zero] at hr
    have hcomp : HasFDerivAt (fun u : U m => radial (adjust i a u))
        ((0 : U m →L[ℝ] ℝ).comp (fderiv ℝ (adjust i a) 0)) 0 :=
      (show HasFDerivAt radial (0 : U m →L[ℝ] ℝ) (adjust i a 0) by
        rw [adjust_zero]; exact hr).comp 0 (hadj_sm.differentiableAt (by simp)).hasFDerivAt
    simpa only [ContinuousLinearMap.zero_comp] using hcomp
  exact ⟨h1_val, by rw [hrad.fderiv, zero_apply]⟩

theorem sphModFwd_normal_planar {v0 v1 v2 : E m} {W1 W2 : Fin m → E m}
    {i : K m} {a : U m → ℝ}
    (hF1 : OrthoFrame v1 W1) (hv1 : IsPlanar v1) (hW1i : IsPlanar (W1 i))
    (ha : ContDiffAt ℝ ∞ a 0)
    (himm : Immersed (sphModFwd v0 v1 v2 W1 W2 (fun _ : Unit => adjust i a) ())
      (normal v1 (sphModFwd v0 v1 v2 W1 W2 (fun _ : Unit => adjust i a) ()))) :
    IsPlanar (normal v1 (sphModFwd v0 v1 v2 W1 W2 (fun _ : Unit => adjust i a) ()) 0) := by
  let q := sphModFwd v0 v1 v2 W1 W2 (fun _ : Unit => adjust i a) ()
  let n := normal v1 q 0
  apply isPlanar_of_orth_passive hF1 hv1 hW1i
  intro k hk
  have hΔ_eq (u : U m) : sphChart v2 W2 u - sphChart v2 W2 (adjust i a u) =
      (radial u - radial (adjust i a u)) • v2 + (u i - adjust i a u i) • W2 i := by
    unfold sphChart
    have hsum : (∑ j : Fin m, u j • W2 j) - (∑ j : Fin m, adjust i a u j • W2 j) =
        (u i - adjust i a u i) • W2 i := by
      rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i]
      · rw [sub_smul]
      · intro j _ hj; rw [adjust, dilate_other hj, sub_self]
      · simp
    rw [sub_smul]; linear_combination (norm := module) hsum
  have hadj_sm : ContDiffAt ℝ ∞ (adjust i a) 0 := smooth_dilate i ha contDiffAt_id
  have hrad_diff : DifferentiableAt ℝ (radial (m := m)) 0 :=
    radial_near.self_of_nhds.1.differentiableAt (by simp)
  have hrad_adj_diff : DifferentiableAt ℝ (fun u => radial (adjust i a u)) 0 :=
    (show DifferentiableAt ℝ radial (adjust i a 0) by rw [adjust_zero]; exact hrad_diff).comp 0
      (hadj_sm.differentiableAt (by simp))
  have hadj_i_diff : DifferentiableAt ℝ (fun u : U m => adjust i a u i) 0 :=
    ((ContinuousLinearMap.proj i : U m →L[ℝ] ℝ).differentiableAt.comp 0
      (hadj_sm.differentiableAt (by simp)))
  have hΔ_diff : DifferentiableAt ℝ (fun u => sphChart v2 W2 u - sphChart v2 W2 (adjust i a u)) 0 := by
    have heq : (fun u => sphChart v2 W2 u - sphChart v2 W2 (adjust i a u)) =
        fun u => (radial u - radial (adjust i a u)) • v2 + (u i - adjust i a u i) • W2 i :=
      funext hΔ_eq
    rw [heq]
    exact ((hrad_diff.sub hrad_adj_diff).smul_const v2).add
      (((ContinuousLinearMap.proj i : U m →L[ℝ] ℝ).differentiableAt.sub hadj_i_diff).smul_const (W2 i))
  have hΔ_deriv_k : fderiv ℝ (fun u => sphChart v2 W2 u - sphChart v2 W2 (adjust i a u)) 0
      (Pi.single k (1 : ℝ)) = 0 := by
    have heq : (fun u => sphChart v2 W2 u - sphChart v2 W2 (adjust i a u)) =
        fun u => (radial u - radial (adjust i a u)) • v2 + (u i - adjust i a u i) • W2 i :=
      funext hΔ_eq
    rw [heq]
    have hd1 : HasFDerivAt (fun u => (radial u - radial (adjust i a u)) • v2)
        ((fderiv ℝ radial 0 - fderiv ℝ (fun u => radial (adjust i a u)) 0).smulRight v2) 0 :=
      (hrad_diff.hasFDerivAt.fun_sub hrad_adj_diff.hasFDerivAt).smul_const v2
    have hd2 : HasFDerivAt (fun u => (u i - adjust i a u i) • W2 i)
        (((ContinuousLinearMap.proj i : U m →L[ℝ] ℝ) - fderiv ℝ (fun u => adjust i a u i) 0).smulRight (W2 i)) 0 :=
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : K m => ℝ) i).hasFDerivAt.fun_sub
        hadj_i_diff.hasFDerivAt).smul_const (W2 i)
    rw [(hd1.fun_add hd2).fderiv]
    have hp := adjust_passive_deriv_zero ha k hk
    simp only [add_apply, ContinuousLinearMap.smulRight_apply, sub_apply, fderiv_radial_zero,
      zero_apply, hp.1, hp.2, ContinuousLinearMap.proj_apply, Pi.single_eq_of_ne hk.symm,
      sub_self, zero_smul, add_zero]
  -- Now compute HasFDerivAt for q at 0
  let DΔ := fderiv ℝ (fun u => sphChart v2 W2 u - sphChart v2 W2 (adjust i a u)) 0
  let Ldet : U m →L[ℝ] ℝ :=
    (-(1 / planarDet (v1 - v0) (v1 - v2))) •
      (inner ℝ (e1 (m := m)) (v1 - v2) • ((innerSL ℝ (e0 (m := m))).comp DΔ) -
        inner ℝ (e0 (m := m)) (v1 - v2) • ((innerSL ℝ (e1 (m := m))).comp DΔ))
  have hlam_hd : HasFDerivAt (fun u => -(planarDet (sphChart v2 W2 u - sphChart v2 W2 (adjust i a u)) (v1 - v2) /
      planarDet (v1 - v0) (v1 - v2))) Ldet 0 := by
    have he0 := (innerSL ℝ (e0 (m := m))).hasFDerivAt.comp 0 hΔ_diff.hasFDerivAt
    have he1 := (innerSL ℝ (e1 (m := m))).hasFDerivAt.comp 0 hΔ_diff.hasFDerivAt
    have hdet_hd := (((he0.mul_const (inner ℝ (e1 (m := m)) (v1 - v2))).fun_sub
      (he1.mul_const (inner ℝ (e0 (m := m)) (v1 - v2)))).mul_const
      (planarDet (v1 - v0) (v1 - v2))⁻¹).neg
    refine (hdet_hd.congr_of_eventuallyEq (Eventually.of_forall fun u => ?_)).congr_fderiv ?_
    · simp only [Pi.neg_apply, planarDet, Function.comp_apply, innerSL_apply_apply, div_eq_mul_inv]
    · ext y; simp [Ldet, DΔ, smul_eq_mul]
  have hsc_hd : HasFDerivAt (sphChart v1 W1) (fderiv ℝ (sphChart v1 W1) 0) 0 :=
    ((sphChart_smooth v1 W1).self_of_nhds.differentiableAt (by simp)).hasFDerivAt
  have hq_hd : HasFDerivAt q (fderiv ℝ (sphChart v1 W1) 0 + Ldet.smulRight (v1 - v0)) 0 :=
    (hsc_hd.fun_add (hlam_hd.smul_const (v1 - v0))).congr_of_eventuallyEq
      (Eventually.of_forall fun u => by simp only [q, sphModFwd, neg_smul])
  have hq_deriv_k : fderiv ℝ q 0 (Pi.single k (1 : ℝ)) = W1 k := by
    rw [hq_hd.fderiv]
    simp only [add_apply, ContinuousLinearMap.smulRight_apply, Ldet, DΔ, smul_apply, sub_apply,
      ContinuousLinearMap.comp_apply, hΔ_deriv_k, map_zero, smul_zero, sub_self, zero_smul,
      add_zero, sphChart_deriv, fderiv_radial_zero, zero_apply, zero_add, sphLin_apply]
    rw [Finset.sum_eq_single k]
    · simp
    · intro j _ hjk; rw [Pi.single_eq_of_ne hjk, zero_smul]
    · simp
  have hq_diff : DifferentiableAt ℝ q 0 := hq_hd.differentiableAt
  have horth_n := (himm.near.self_of_nhds.2 n).mpr ⟨1, by rw [one_smul]⟩ (Pi.single k (1 : ℝ))
  rw [form_deriv hq_diff, innerSL_apply_apply, hq_deriv_k] at horth_n
  exact horth_n

theorem sphModRev_normal_planar {v0 v1 v2 : E m} {W0 W1 : Fin m → E m}
    {i : K m} {a : U m → ℝ}
    (hF1 : OrthoFrame v1 W1) (hv1 : IsPlanar v1) (hW1i : IsPlanar (W1 i))
    (ha : ContDiffAt ℝ ∞ a 0)
    (himm : Immersed (sphModRev v0 v1 v2 W0 W1 (fun _ : Unit => adjust i a) ())
      (normal v1 (sphModRev v0 v1 v2 W0 W1 (fun _ : Unit => adjust i a) ()))) :
    IsPlanar (normal v1 (sphModRev v0 v1 v2 W0 W1 (fun _ : Unit => adjust i a) ()) 0) := by
  let q := sphModRev v0 v1 v2 W0 W1 (fun _ : Unit => adjust i a) ()
  let n := normal v1 q 0
  apply isPlanar_of_orth_passive hF1 hv1 hW1i
  intro k hk
  have hΔ_eq (u : U m) : sphChart v0 W0 (adjust i a u) - sphChart v0 W0 u =
      (radial (adjust i a u) - radial u) • v0 + (adjust i a u i - u i) • W0 i := by
    unfold sphChart
    have hsum : (∑ j : Fin m, adjust i a u j • W0 j) - (∑ j : Fin m, u j • W0 j) =
        (adjust i a u i - u i) • W0 i := by
      rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i]
      · rw [sub_smul]
      · intro j _ hj; rw [adjust, dilate_other hj, sub_self]
      · simp
    rw [sub_smul]; linear_combination (norm := module) hsum
  have hadj_sm : ContDiffAt ℝ ∞ (adjust i a) 0 := smooth_dilate i ha contDiffAt_id
  have hrad_diff : DifferentiableAt ℝ (radial (m := m)) 0 :=
    radial_near.self_of_nhds.1.differentiableAt (by simp)
  have hrad_adj_diff : DifferentiableAt ℝ (fun u => radial (adjust i a u)) 0 :=
    (show DifferentiableAt ℝ radial (adjust i a 0) by rw [adjust_zero]; exact hrad_diff).comp 0
      (hadj_sm.differentiableAt (by simp))
  have hadj_i_diff : DifferentiableAt ℝ (fun u : U m => adjust i a u i) 0 :=
    ((ContinuousLinearMap.proj i : U m →L[ℝ] ℝ).differentiableAt.comp 0
      (hadj_sm.differentiableAt (by simp)))
  have hΔ_diff : DifferentiableAt ℝ (fun u => sphChart v0 W0 (adjust i a u) - sphChart v0 W0 u) 0 := by
    have heq : (fun u => sphChart v0 W0 (adjust i a u) - sphChart v0 W0 u) =
        fun u => (radial (adjust i a u) - radial u) • v0 + (adjust i a u i - u i) • W0 i :=
      funext hΔ_eq
    rw [heq]
    exact ((hrad_adj_diff.sub hrad_diff).smul_const v0).add
      ((hadj_i_diff.sub (ContinuousLinearMap.proj i : U m →L[ℝ] ℝ).differentiableAt).smul_const (W0 i))
  have hΔ_deriv_k : fderiv ℝ (fun u => sphChart v0 W0 (adjust i a u) - sphChart v0 W0 u) 0
      (Pi.single k (1 : ℝ)) = 0 := by
    have heq : (fun u => sphChart v0 W0 (adjust i a u) - sphChart v0 W0 u) =
        fun u => (radial (adjust i a u) - radial u) • v0 + (adjust i a u i - u i) • W0 i :=
      funext hΔ_eq
    rw [heq]
    have hd1 : HasFDerivAt (fun u => (radial (adjust i a u) - radial u) • v0)
        ((fderiv ℝ (fun u => radial (adjust i a u)) 0 - fderiv ℝ radial 0).smulRight v0) 0 :=
      (hrad_adj_diff.hasFDerivAt.fun_sub hrad_diff.hasFDerivAt).smul_const v0
    have hd2 : HasFDerivAt (fun u => (adjust i a u i - u i) • W0 i)
        ((fderiv ℝ (fun u => adjust i a u i) 0 - (ContinuousLinearMap.proj i : U m →L[ℝ] ℝ)).smulRight (W0 i)) 0 :=
      (hadj_i_diff.hasFDerivAt.fun_sub
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : K m => ℝ) i).hasFDerivAt).smul_const (W0 i)
    rw [(hd1.fun_add hd2).fderiv]
    have hp := adjust_passive_deriv_zero ha k hk
    simp only [add_apply, ContinuousLinearMap.smulRight_apply, sub_apply, fderiv_radial_zero,
      zero_apply, hp.1, hp.2, ContinuousLinearMap.proj_apply, Pi.single_eq_of_ne hk.symm,
      sub_self, zero_smul, add_zero]
  let DΔ := fderiv ℝ (fun u => sphChart v0 W0 (adjust i a u) - sphChart v0 W0 u) 0
  let Ldet : U m →L[ℝ] ℝ :=
    (1 / planarDet (v1 - v2) (v0 - v1)) •
      (inner ℝ (e1 (m := m)) (v0 - v1) • ((innerSL ℝ (e0 (m := m))).comp DΔ) -
        inner ℝ (e0 (m := m)) (v0 - v1) • ((innerSL ℝ (e1 (m := m))).comp DΔ))
  have hlam_hd : HasFDerivAt (fun u => planarDet (sphChart v0 W0 (adjust i a u) - sphChart v0 W0 u) (v0 - v1) /
      planarDet (v1 - v2) (v0 - v1)) Ldet 0 := by
    have he0 := (innerSL ℝ (e0 (m := m))).hasFDerivAt.comp 0 hΔ_diff.hasFDerivAt
    have he1 := (innerSL ℝ (e1 (m := m))).hasFDerivAt.comp 0 hΔ_diff.hasFDerivAt
    have hdet_hd := ((he0.mul_const (inner ℝ (e1 (m := m)) (v0 - v1))).fun_sub
      (he1.mul_const (inner ℝ (e0 (m := m)) (v0 - v1)))).mul_const
      (planarDet (v1 - v2) (v0 - v1))⁻¹
    refine (hdet_hd.congr_of_eventuallyEq (Eventually.of_forall fun u => ?_)).congr_fderiv ?_
    · simp only [planarDet, Function.comp_apply, innerSL_apply_apply, div_eq_mul_inv]
    · ext y; simp [Ldet, DΔ, smul_eq_mul]
  have hsc_hd : HasFDerivAt (sphChart v1 W1) (fderiv ℝ (sphChart v1 W1) 0) 0 :=
    ((sphChart_smooth v1 W1).self_of_nhds.differentiableAt (by simp)).hasFDerivAt
  have hq_hd : HasFDerivAt q (fderiv ℝ (sphChart v1 W1) 0 + Ldet.smulRight (v1 - v2)) 0 :=
    (hsc_hd.fun_add (hlam_hd.smul_const (v1 - v2))).congr_of_eventuallyEq
      (Eventually.of_forall fun u => by simp only [q, sphModRev])
  have hq_deriv_k : fderiv ℝ q 0 (Pi.single k (1 : ℝ)) = W1 k := by
    rw [hq_hd.fderiv]
    simp only [add_apply, ContinuousLinearMap.smulRight_apply, Ldet, DΔ, smul_apply, sub_apply,
      ContinuousLinearMap.comp_apply, hΔ_deriv_k, map_zero, smul_zero, sub_self, zero_smul,
      add_zero, sphChart_deriv, fderiv_radial_zero, zero_apply, zero_add, sphLin_apply]
    rw [Finset.sum_eq_single k]
    · simp
    · intro j _ hjk; rw [Pi.single_eq_of_ne hjk, zero_smul]
    · simp
  have hq_diff : DifferentiableAt ℝ q 0 := hq_hd.differentiableAt
  have horth_n := (himm.near.self_of_nhds.2 n).mpr ⟨1, by rw [one_smul]⟩ (Pi.single k (1 : ℝ))
  rw [form_deriv hq_diff, innerSL_apply_apply, hq_deriv_k] at horth_n
  exact horth_n

/-- Two-edge middle-lap repair patches with strictly positive action weights. -/
def sphRep1 (v0 v1 : E m) (W1 : Fin m → E m) (a0 : ℝ) (H : U m → ℝ) (u : U m) : E m :=
  sphChart v1 W1 u + (a0 * H u) • (v1 - v0)

def sphRep2 (v2 v3 : E m) (W2 : Fin m → E m) (b0 : ℝ) (H : U m → ℝ) (u : U m) : E m :=
  sphChart v2 W2 u + (b0 * H u) • (v2 - v3)

/-- Positive repair coefficients `(a0, b0)` for 4 consecutive counterclockwise circle directions. -/
theorem exists_pos_repair_coeffs {α0 α1 α2 α3 : ℝ}
    (h01 : 0 < α1 - α0) (h12 : 0 < α2 - α1) (h23 : 0 < α3 - α2) (htot : α3 - α0 < π / 2) :
    ∃ a0 b0 : ℝ, 0 < a0 ∧ 0 < b0 ∧
      a0 • (left2 (m := m) α1 - left2 α0) + b0 • (left2 α3 - left2 α2) = left2 α2 - left2 α1 := by
  have hvec (x y : ℝ) : left2 (m := m) y - left2 x =
      (-2 * sin ((y - x) / 2)) • dir2 ((x + y) / 2) := by
    unfold left2 dir2
    have h1 : -sin y - (-sin x) = -2 * sin ((y - x) / 2) * cos ((x + y) / 2) := by
      have ha := sin_add ((x + y) / 2) ((y - x) / 2)
      have hb := sin_sub ((x + y) / 2) ((y - x) / 2)
      rw [show (x + y) / 2 + (y - x) / 2 = y by ring] at ha
      rw [show (x + y) / 2 - (y - x) / 2 = x by ring] at hb
      linarith
    have h2 : cos y - cos x = -2 * sin ((y - x) / 2) * sin ((x + y) / 2) := by
      have ha := cos_add ((x + y) / 2) ((y - x) / 2)
      have hb := cos_sub ((x + y) / 2) ((y - x) / 2)
      rw [show (x + y) / 2 + (y - x) / 2 = y by ring] at ha
      rw [show (x + y) / 2 - (y - x) / 2 = x by ring] at hb
      linarith
    rw [smul_add, smul_smul, smul_smul, ← h1, ← h2]; module
  let m1 := (α0 + α1) / 2
  let m2 := (α1 + α2) / 2
  let m3 := (α2 + α3) / 2
  have h12' : 0 < m2 - m1 := by dsimp only [m1, m2]; linarith
  have h23' : 0 < m3 - m2 := by dsimp only [m2, m3]; linarith
  have h13' : m3 - m1 < π / 2 := by dsimp only [m1, m3]; linarith
  have hs01 : 0 < sin ((α1 - α0) / 2) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [pi_pos])
  have hs12 : 0 < sin ((α2 - α1) / 2) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [pi_pos])
  have hs23 : 0 < sin ((α3 - α2) / 2) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [pi_pos])
  have hsm12 : 0 < sin (m2 - m1) := sin_pos_of_pos_of_lt_pi h12' (by linarith [pi_pos])
  have hsm23 : 0 < sin (m3 - m2) := sin_pos_of_pos_of_lt_pi h23' (by linarith [pi_pos])
  have hsm13 : 0 < sin (m3 - m1) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [pi_pos])
  let a0 := (sin ((α2 - α1) / 2) / sin ((α1 - α0) / 2)) * (sin (m3 - m2) / sin (m3 - m1))
  let b0 := (sin ((α2 - α1) / 2) / sin ((α3 - α2) / 2)) * (sin (m2 - m1) / sin (m3 - m1))
  refine ⟨a0, b0, by positivity, by positivity, ?_⟩
  rw [hvec α0 α1, hvec α2 α3, hvec α1 α2, smul_smul, smul_smul]
  have hdir_id : sin (m3 - m2) • dir2 (m := m) m1 + sin (m2 - m1) • dir2 m3 =
      sin (m3 - m1) • dir2 m2 := by
    unfold dir2
    have hcos : sin (m3 - m2) * cos m1 + sin (m2 - m1) * cos m3 = sin (m3 - m1) * cos m2 := by
      rw [sin_sub, sin_sub, sin_sub]; ring
    have hsin : sin (m3 - m2) * sin m1 + sin (m2 - m1) * sin m3 = sin (m3 - m1) * sin m2 := by
      rw [sin_sub, sin_sub, sin_sub]; ring
    rw [smul_add, smul_add, smul_add, smul_smul, smul_smul, smul_smul, smul_smul, smul_smul, smul_smul]
    calc (sin (m3 - m2) * cos m1) • e0 + (sin (m3 - m2) * sin m1) • e1 +
          ((sin (m2 - m1) * cos m3) • e0 + (sin (m2 - m1) * sin m3) • e1)
        = (sin (m3 - m2) * cos m1 + sin (m2 - m1) * cos m3) • e0 +
          (sin (m3 - m2) * sin m1 + sin (m2 - m1) * sin m3) • e1 := by module
      _ = (sin (m3 - m1) * cos m2) • e0 + (sin (m3 - m1) * sin m2) • e1 := by rw [hcos, hsin]
  have ha_simp : a0 * (-2 * sin ((α1 - α0) / 2)) =
      (-2 * sin ((α2 - α1) / 2) / sin (m3 - m1)) * sin (m3 - m2) := by
    dsimp only [a0]; field_simp [hs01.ne', hsm13.ne']
  have hb_simp : b0 * (-2 * sin ((α3 - α2) / 2)) =
      (-2 * sin ((α2 - α1) / 2) / sin (m3 - m1)) * sin (m2 - m1) := by
    dsimp only [b0]; field_simp [hs23.ne', hsm13.ne']
  rw [ha_simp, hb_simp, mul_smul, mul_smul, ← smul_add, hdir_id, smul_smul]
  congr 1
  field_simp [hsm13.ne']

end PlanarPatches

section RepairPatches

variable {m : ℕ}

theorem sphRep_laws {v0 v1 v2 v3 : E m} {W0 W1 W2 W3 : Fin m → E m}
    {a0 b0 : ℝ} {H : U m → ℝ}
    (hW1 : W1 = fun k => refl v0 v1 (W0 k))
    (hW2 : W2 = fun k => refl v1 v2 (W1 k))
    (hW3 : W3 = fun k => refl v2 v3 (W2 k))
    (hbal : a0 • (v1 - v0) + b0 • (v3 - v2) = v2 - v1) (u : U m) :
    (∃ t1 : ℝ, sphChart v0 W0 u - sphRep1 v0 v1 W1 a0 H u = t1 • (v0 - v1)) ∧
    (∃ t2 : ℝ, sphRep1 v0 v1 W1 a0 H u - sphRep2 v2 v3 W2 b0 H u = t2 • (v1 - v2)) ∧
    (∃ t3 : ℝ, sphRep2 v2 v3 W2 b0 H u - sphChart v3 W3 u = t3 • (v2 - v3)) := by
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨t0, ht0⟩ := sphChart_flat (v1 := v0) (v2 := v1) (W1 := W0) u
    rw [← hW1] at ht0
    refine ⟨t0 + a0 * H u, ?_⟩
    unfold sphRep1
    rw [show sphChart v0 W0 u - (sphChart v1 W1 u + (a0 * H u) • (v1 - v0)) =
      (sphChart v0 W0 u - sphChart v1 W1 u) + (a0 * H u) • (v0 - v1) by module, ht0]
    module
  · obtain ⟨t0, ht0⟩ := sphChart_flat (v1 := v1) (v2 := v2) (W1 := W1) u
    rw [← hW2] at ht0
    refine ⟨t0 - H u, ?_⟩
    unfold sphRep1 sphRep2
    have hdiff : (a0 * H u) • (v1 - v0) - (b0 * H u) • (v2 - v3) = H u • (v2 - v1) := by
      rw [← hbal, smul_add, smul_smul, smul_smul, mul_comm (H u) a0, mul_comm (H u) b0,
          show v3 - v2 = -(v2 - v3) by abel, smul_neg]; abel
    rw [show (sphChart v1 W1 u + (a0 * H u) • (v1 - v0)) -
        (sphChart v2 W2 u + (b0 * H u) • (v2 - v3)) =
        (sphChart v1 W1 u - sphChart v2 W2 u) +
        ((a0 * H u) • (v1 - v0) - (b0 * H u) • (v2 - v3)) by abel, ht0, hdiff,
        show v2 - v1 = -(v1 - v2) by abel]
    module
  · obtain ⟨t0, ht0⟩ := sphChart_flat (v1 := v2) (v2 := v3) (W1 := W2) u
    rw [← hW3] at ht0
    refine ⟨t0 + b0 * H u, ?_⟩
    unfold sphRep2
    rw [show (sphChart v2 W2 u + (b0 * H u) • (v2 - v3)) - sphChart v3 W3 u =
      (sphChart v2 W2 u - sphChart v3 W3 u) + (b0 * H u) • (v2 - v3) by module, ht0]
    module

theorem sphRep1_deform {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {v0 v1 : E m} {W1 : Fin m → E m} {a0 : ℝ} {H : P → U m → ℝ}
    (hF1 : OrthoFrame v1 W1) (hH : Corrections H) :
    Deform v1 (fun p => sphRep1 v0 v1 W1 a0 (H p)) := by
  apply sphChart_deform hF1
  · have ht : Tendsto (Prod.snd : P × U m → U m) (𝓝 0) (𝓝 0) := continuous_snd.tendsto _
    filter_upwards [hH.smooth, ht.eventually (sphChart_smooth v1 W1)] with z hz hs
    exact (hs.comp z contDiffAt_snd).add ((contDiffAt_const.mul hz).smul contDiffAt_const)
  · exact Eventually.of_forall fun u => by simp [sphRep1, hH.zero]

theorem sphRep2_deform {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {v2 v3 : E m} {W2 : Fin m → E m} {b0 : ℝ} {H : P → U m → ℝ}
    (hF2 : OrthoFrame v2 W2) (hH : Corrections H) :
    Deform v2 (fun p => sphRep2 v2 v3 W2 b0 (H p)) := by
  apply sphChart_deform hF2
  · have ht : Tendsto (Prod.snd : P × U m → U m) (𝓝 0) (𝓝 0) := continuous_snd.tendsto _
    filter_upwards [hH.smooth, ht.eventually (sphChart_smooth v2 W2)] with z hz hs
    exact (hs.comp z contDiffAt_snd).add ((contDiffAt_const.mul hz).smul contDiffAt_const)
  · exact Eventually.of_forall fun u => by simp [sphRep2, hH.zero]

theorem sphRep_normal {v0 v1 : E m} {W1 : Fin m → E m} {a0 : ℝ} {H : U m → ℝ}
    (hF1 : OrthoFrame v1 W1) (hH : Critical H) :
    normal v1 (sphRep1 v0 v1 W1 a0 H) 0 = v1 := by
  let q := sphChart v1 W1
  have hq : Deform v1 (fun _ : ℝ => q) :=
    sphChart_deform hF1 ((continuousAt_snd.eventually (sphChart_smooth v1 W1)).mono
      fun _ hu => hu.comp _ contDiffAt_snd) EventuallyEq.rfl
  have he : fderiv ℝ (sphRep1 v0 v1 W1 a0 H) 0 = fderiv ℝ q 0 := by
    have h1 := ((sphChart_smooth v1 W1).self_of_nhds.differentiableAt (by simp)).hasFDerivAt
    have h2 := ((hH.smooth.self_of_nhds.differentiableAt (by simp)).hasFDerivAt.const_mul a0).smul_const (v1 - v0)
    exact (h1.add h2).fderiv.trans (by rw [hH.deriv]; ext y; simp [q])
  have hd : DifferentiableAt ℝ (sphRep1 v0 v1 W1 a0 H) 0 :=
    ((sphChart_smooth v1 W1).self_of_nhds.differentiableAt (by simp)).add
      (((hH.smooth.self_of_nhds.differentiableAt (by simp)).const_mul a0).smul_const _)
  have hd' : DifferentiableAt ℝ q 0 :=
    (sphChart_smooth v1 W1).self_of_nhds.differentiableAt (by simp)
  have hf : fderiv ℝ (form (sphRep1 v0 v1 W1 a0 H)) 0 = fderiv ℝ (form q) 0 := by
    ext x : 1
    rw [form_deriv hd, form_deriv hd', he]
  unfold normal polar Caps.system
  rw [hf]
  exact hq.normal_zero

theorem sphRep2_normal {v2 v3 : E m} {W2 : Fin m → E m} {b0 : ℝ} {H : U m → ℝ}
    (hF2 : OrthoFrame v2 W2) (hH : Critical H) :
    normal v2 (sphRep2 v2 v3 W2 b0 H) 0 = v2 := by
  have heq : sphRep2 v2 v3 W2 b0 H = sphRep1 v3 v2 W2 b0 H := rfl
  rw [heq]
  exact sphRep_normal hF2 hH

theorem sphRep1_inner {v0 v1 : E m} {W1 : Fin m → E m} (hF1 : OrthoFrame v1 W1)
    (a0 : ℝ) (H : U m → ℝ) (u : U m) :
    inner ℝ v1 (sphRep1 v0 v1 W1 a0 H u) = radial u + a0 * (1 - inner ℝ v1 v0) * H u := by
  unfold sphRep1
  rw [inner_add_right, sphChart_inner_v hF1, inner_smul_right, inner_sub_right, hF1.hunit]
  ring

theorem sphRep2_inner {v2 v3 : E m} {W2 : Fin m → E m} (hF2 : OrthoFrame v2 W2)
    (b0 : ℝ) (H : U m → ℝ) (u : U m) :
    inner ℝ v2 (sphRep2 v2 v3 W2 b0 H u) = radial u + b0 * (1 - inner ℝ v2 v3) * H u := by
  unfold sphRep2
  rw [inner_add_right, sphChart_inner_v hF2, inner_smul_right, inner_sub_right, hF2.hunit]
  ring

end RepairPatches

section ScaledSwitchWall

/-- Arbitrarily scaled (`c > 0`) global smooth convex switch wall supporting `0` and `pts`. -/
theorem swWall_scaled {d : ℕ} {β σ c : ℝ} {e w Q : V d} {pts : Finset (V d)}
    (hc : 0 < c) (hβ0 : 0 < β) (hβ1 : β < π / 2) (hσ : σ ^ 2 = 1)
    (hee : inner ℝ e e = 1) (hww : inner ℝ w w = 1) (hew : inner ℝ e w = 0)
    (h0 : inner ℝ (-w) (0 - Q) < 0) (hpts : ∀ p ∈ pts, inner ℝ (-w) (p - Q) < 0) :
    ∃ W : V d → ℝ,
      ContDiff ℝ ∞ W ∧ ConvexOn ℝ univ W ∧
      W Q = 0 ∧ fderiv ℝ W Q = innerSL ℝ (-w) ∧
      W 0 < 0 ∧ (∀ p ∈ pts, W p < 0) ∧
      ∀ᶠ U in 𝓝 β, ∀ z : V d, inner ℝ e z = 0 → inner ℝ w z = 0 →
        W (Q + c • swShift β e w σ U + z) = 0 ∧
        fderiv ℝ W (Q + c • swShift β e w σ U + z) =
          (cos (U - β))⁻¹ • innerSL ℝ (swNormal β e w σ U) := by
  classical
  let sc (p : V d) : V d := Q + c⁻¹ • (p - Q)
  let pts' : Finset (V d) := insert (sc 0) (pts.image sc)
  have hpts' : ∀ p ∈ pts', inner ℝ (-w) (p - Q) < 0 := by
    intro p hp
    rcases Finset.mem_insert.mp hp with rfl | hp'
    · dsimp only [sc]
      rw [add_sub_cancel_left, inner_smul_right]
      exact mul_neg_of_pos_of_neg (inv_pos.mpr hc) h0
    · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp'
      dsimp only [sc]
      rw [add_sub_cancel_left, inner_smul_right]
      exact mul_neg_of_pos_of_neg (inv_pos.mpr hc) (hpts q hq)
  obtain ⟨W0, hW0_sm, hW0_conv, hW0_Q, hW0_dQ, _, hW0_pts, hW0_near⟩ :=
    swWall_exists hβ0 hβ1 hσ hee hww hew pts' h0 hpts'
  let W : V d → ℝ := fun y => c * W0 (sc y)
  have hsc_sm : ContDiff ℝ ∞ sc := by
    have h1 : ContDiff ℝ ∞ (fun p : V d => p - Q) := contDiff_id.sub contDiff_const
    have h2 : ContDiff ℝ ∞ (fun _ : V d => c⁻¹) := contDiff_const
    exact contDiff_const.add (h2.smul h1)
  have hsc_deriv (y : V d) : HasFDerivAt sc (c⁻¹ • ContinuousLinearMap.id ℝ (V d)) y := by
    have h1 := ((hasFDerivAt_id (𝕜 := ℝ) y).sub_const Q).const_smul c⁻¹
    exact h1.const_add Q
  have hW_fderiv (y : V d) : fderiv ℝ W y = fderiv ℝ W0 (sc y) := by
    have hd0 := (hW0_sm.differentiable (by simp) (sc y)).hasFDerivAt
    have hd1 := (hd0.comp y (hsc_deriv y)).const_mul c
    have hEq : c • (fderiv ℝ W0 (sc y)).comp (c⁻¹ • ContinuousLinearMap.id ℝ (V d)) =
        fderiv ℝ W0 (sc y) := by
      ext v
      simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
        map_smul, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul]
    exact hd1.fderiv.trans hEq
  refine ⟨W, contDiff_const.mul (hW0_sm.comp hsc_sm), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
    have hlin : sc (a • x + b • y) = a • sc x + b • sc y := by
      dsimp only [sc]
      have h1 : a • x + b • y - Q = a • (x - Q) + b • (y - Q) := by
        calc a • x + b • y - Q
            = a • x + b • y - (a + b) • Q := by rw [hab, one_smul]
          _ = a • (x - Q) + b • (y - Q) := by module
      calc Q + c⁻¹ • (a • x + b • y - Q)
          = (a + b) • Q + c⁻¹ • (a • (x - Q) + b • (y - Q)) := by rw [h1, hab, one_smul]
        _ = a • (Q + c⁻¹ • (x - Q)) + b • (Q + c⁻¹ • (y - Q)) := by module
    dsimp only [W]
    rw [hlin]
    have hgc := hW0_conv.2 (mem_univ (sc x)) (mem_univ (sc y)) ha hb hab
    simp only [smul_eq_mul] at hgc ⊢
    nlinarith
  · dsimp only [W, sc]; rw [sub_self, smul_zero, add_zero, hW0_Q, mul_zero]
  · rw [hW_fderiv]; dsimp only [sc]; rw [sub_self, smul_zero, add_zero, hW0_dQ]
  · dsimp only [W]
    exact mul_neg_of_pos_of_neg hc (hW0_pts (sc 0) (Finset.mem_insert_self _ _))
  · intro p hp
    dsimp only [W]
    exact mul_neg_of_pos_of_neg hc
      (hW0_pts (sc p) (Finset.mem_insert_of_mem (Finset.mem_image_of_mem sc hp)))
  · filter_upwards [hW0_near] with U hU
    intro z hze hzw
    have hsc_eq : sc (Q + c • swShift β e w σ U + z) = Q + swShift β e w σ U + c⁻¹ • z := by
      dsimp only [sc]
      rw [show Q + c • swShift β e w σ U + z - Q = c • swShift β e w σ U + z by abel,
          smul_add, smul_smul, inv_mul_cancel₀ hc.ne', one_smul, add_assoc]
    have hze' : inner ℝ e (c⁻¹ • z) = 0 := by rw [inner_smul_right, hze, mul_zero]
    have hzw' : inner ℝ w (c⁻¹ • z) = 0 := by rw [inner_smul_right, hzw, mul_zero]
    obtain ⟨h1, h2⟩ := hU (c⁻¹ • z) hze' hzw'
    refine ⟨?_, ?_⟩
    · dsimp only [W]; rw [hsc_eq, h1, mul_zero]
    · rw [hW_fderiv, hsc_eq, h2]

end ScaledSwitchWall

end MinkowskiBilliard.V3

