module

public import MinkowskiBilliardLean.V3.RigiditySpec
public import MinkowskiBilliardLean.LocalInversion
public import MinkowskiBilliardLean.LinearizedReflection
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Function.Jacobian

/-! Local smooth charts on the outgoing section, `VanishThrough` jet calculus,
    local smoothness of the billiard map on regular steps, chart-invariance of `OrderLE`,
    and finite-order nullity (`OrderLE` -> `Hypersurfaces`, `CollisionNull`, `NoInterior`). -/

@[expose] public section
noncomputable section
open Set Filter Topology Function MeasureTheory
open scoped ContDiff
namespace MinkowskiBilliard.V3

/-! ### Part 1: `VanishThrough` Jet Calculus -/

section VanishThrough

variable {E E' G G₁ G₂ G₃ : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup G₁] [NormedSpace ℝ G₁]
  [NormedAddCommGroup G₂] [NormedSpace ℝ G₂]
  [NormedAddCommGroup G₃] [NormedSpace ℝ G₃]

/-- `f` and all its Fréchet derivatives through order `r` vanish at `x`. -/
def VanishThrough (f : E → G) (x : E) (r : ℕ) : Prop :=
  ∀ j ≤ r, iteratedFDeriv ℝ j f x = 0

theorem iteratedFDeriv_zero_eq_zero_iff (f : E → G) (x : E) :
    iteratedFDeriv ℝ 0 f x = 0 ↔ f x = 0 := by
  constructor
  · intro h
    have := congrArg (fun m : ContinuousMultilinearMap ℝ (fun _ : Fin 0 => E) G => m Fin.elim0) h
    simpa [iteratedFDeriv_zero_apply] using this
  · intro h
    ext m
    simp [iteratedFDeriv_zero_apply, h]

theorem iteratedFDeriv_eq_of_eventuallyEq {f g : E → G} {x : E}
    (h : f =ᶠ[𝓝 x] g) : ∀ j, iteratedFDeriv ℝ j f x = iteratedFDeriv ℝ j g x := by
  intro j
  induction j generalizing x with
  | zero =>
    ext m
    simp [iteratedFDeriv_zero_apply, h.self_of_nhds]
  | succ k ih =>
    rw [iteratedFDeriv_succ_eq_comp_left, iteratedFDeriv_succ_eq_comp_left]
    simp only [Function.comp_apply]
    congr 1
    apply Filter.EventuallyEq.fderiv_eq
    filter_upwards [eventually_eventually_nhds.mpr h] with y hy
    exact ih hy

theorem VanishThrough.congr {f g : E → G} {x : E} {r : ℕ}
    (hf : VanishThrough f x r) (heq : f =ᶠ[𝓝 x] g) : VanishThrough g x r :=
  fun j hj => (iteratedFDeriv_eq_of_eventuallyEq heq j).symm.trans (hf j hj)

theorem VanishThrough.mono {f : E → G} {x : E} {r₁ r₂ : ℕ}
    (hf : VanishThrough f x r₂) (h : r₁ ≤ r₂) : VanishThrough f x r₁ :=
  fun j hj => hf j (hj.trans h)

theorem VanishThrough.zero_apply {f : E → G} {x : E} {r : ℕ}
    (hf : VanishThrough f x r) : f x = 0 :=
  (iteratedFDeriv_zero_eq_zero_iff f x).mp (hf 0 (Nat.zero_le _))

theorem VanishThrough.to_fderiv {f : E → G} {x : E} {r : ℕ}
    (hf : VanishThrough f x (r + 1)) : VanishThrough (fderiv ℝ f) x r := by
  intro j hj
  have h1 := hf (j + 1) (Nat.add_le_add_right hj 1)
  ext m v
  have h2 := congrArg (fun M : ContinuousMultilinearMap ℝ (fun _ : Fin (j + 1) => E) G => M (Fin.snoc m v)) h1
  simpa [iteratedFDeriv_succ_apply_right] using h2

theorem VanishThrough.of_fderiv {f : E → G} {x : E} {r : ℕ}
    (h0 : f x = 0) (hd : VanishThrough (fderiv ℝ f) x r) : VanishThrough f x (r + 1) := by
  intro j hj
  cases j with
  | zero => exact (iteratedFDeriv_zero_eq_zero_iff f x).mpr h0
  | succ k =>
    ext m
    rw [iteratedFDeriv_succ_apply_right, hd k (Nat.le_of_succ_le_succ hj)]
    simp

theorem VanishThrough.add {f g : E → G} {x : E} {r : ℕ}
    (hf_sm : ContDiffAt ℝ ∞ f x) (hg_sm : ContDiffAt ℝ ∞ g x)
    (hf : VanishThrough f x r) (hg : VanishThrough g x r) :
    VanishThrough (fun y => f y + g y) x r := by
  induction r generalizing G f g with
  | zero =>
    intro j hj
    obtain rfl : j = 0 := Nat.eq_zero_of_le_zero hj
    exact (iteratedFDeriv_zero_eq_zero_iff _ x).mpr (by rw [hf.zero_apply, hg.zero_apply, add_zero])
  | succ k ih =>
    apply VanishThrough.of_fderiv (by rw [hf.zero_apply, hg.zero_apply, add_zero])
    have heq : fderiv ℝ (fun y => f y + g y) =ᶠ[𝓝 x] fun y => fderiv ℝ f y + fderiv ℝ g y := by
      filter_upwards [(hf_sm.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).eventually (by simp),
        (hg_sm.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).eventually (by simp)] with y hyf hyg
      exact fderiv_add (hyf.differentiableAt one_ne_zero) (hyg.differentiableAt one_ne_zero)
    exact (ih (hf_sm.fderiv_right (by simp)) (hg_sm.fderiv_right (by simp))
      hf.to_fderiv hg.to_fderiv).congr heq.symm

theorem VanishThrough.neg {f : E → G} {x : E} {r : ℕ}
    (hf : VanishThrough f x r) : VanishThrough (fun y => -f y) x r := by
  induction r generalizing G f with
  | zero =>
    intro j hj
    obtain rfl : j = 0 := Nat.eq_zero_of_le_zero hj
    exact (iteratedFDeriv_zero_eq_zero_iff _ x).mpr (by rw [hf.zero_apply, neg_zero])
  | succ k ih =>
    apply VanishThrough.of_fderiv (by rw [hf.zero_apply, neg_zero])
    have heq : fderiv ℝ (fun y => -f y) =ᶠ[𝓝 x] fun y => -fderiv ℝ f y :=
      Filter.EventuallyEq.of_eq (funext fun y => fderiv_neg)
    exact (ih hf.to_fderiv).congr heq.symm

theorem VanishThrough.sub {f g : E → G} {x : E} {r : ℕ}
    (hf_sm : ContDiffAt ℝ ∞ f x) (hg_sm : ContDiffAt ℝ ∞ g x)
    (hf : VanishThrough f x r) (hg : VanishThrough g x r) :
    VanishThrough (fun y => f y - g y) x r := by
  have h := hf.add hf_sm (hg_sm.neg) hg.neg
  simpa only [sub_eq_add_neg] using h

theorem VanishThrough.clm_comp (L : G₁ →L[ℝ] G₂) {f : E → G₁} {x : E} {r : ℕ}
    (hf_sm : ContDiffAt ℝ ∞ f x) (hf : VanishThrough f x r) :
    VanishThrough (fun y => L (f y)) x r := by
  induction r generalizing G₁ G₂ f with
  | zero =>
    intro j hj
    obtain rfl : j = 0 := Nat.eq_zero_of_le_zero hj
    exact (iteratedFDeriv_zero_eq_zero_iff _ x).mpr (by rw [hf.zero_apply, map_zero])
  | succ k ih =>
    apply VanishThrough.of_fderiv (by rw [hf.zero_apply, map_zero])
    have heq : fderiv ℝ (fun y => L (f y)) =ᶠ[𝓝 x] fun y => L.comp (fderiv ℝ f y) := by
      filter_upwards [(hf_sm.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).eventually (by simp)] with y hy
      exact L.hasFDerivAt.comp y (hy.differentiableAt one_ne_zero).hasFDerivAt |>.fderiv
    let postL : (E →L[ℝ] G₁) →L[ℝ] (E →L[ℝ] G₂) := ContinuousLinearMap.compL ℝ E G₁ G₂ L
    exact (ih postL (hf_sm.fderiv_right (by simp)) hf.to_fderiv).congr heq.symm

/-- Continuous bilinear product rule for `VanishThrough`: if `g₁` vanishes through order `r`
    and `g₁, g₂` are smooth at `x`, then `y ↦ B (g₁ y) (g₂ y)` vanishes through order `r`. -/
theorem VanishThrough.bilinear_left (B : G₁ →L[ℝ] G₂ →L[ℝ] G₃)
    {g₁ : E → G₁} {g₂ : E → G₂} {x : E} {r : ℕ}
    (h1_sm : ContDiffAt ℝ ∞ g₁ x) (h2_sm : ContDiffAt ℝ ∞ g₂ x)
    (h1 : VanishThrough g₁ x r) :
    VanishThrough (fun y => B (g₁ y) (g₂ y)) x r := by
  induction r generalizing G₁ G₂ G₃ g₁ g₂ with
  | zero =>
    intro j hj
    obtain rfl : j = 0 := Nat.eq_zero_of_le_zero hj
    exact (iteratedFDeriv_zero_eq_zero_iff _ x).mpr (by rw [h1.zero_apply, map_zero]; simp)
  | succ k ih =>
    apply VanishThrough.of_fderiv (by rw [h1.zero_apply, map_zero]; simp)
    let B₁ : (E →L[ℝ] G₁) →L[ℝ] G₂ →L[ℝ] (E →L[ℝ] G₃) :=
      ((ContinuousLinearMap.compL ℝ E G₁ G₃).comp B.flip).flip
    let B₂ : G₁ →L[ℝ] (E →L[ℝ] G₂) →L[ℝ] (E →L[ℝ] G₃) :=
      (ContinuousLinearMap.compL ℝ E G₂ G₃).comp B
    have heq : fderiv ℝ (fun y => B (g₁ y) (g₂ y)) =ᶠ[𝓝 x]
        fun y => B₁ (fderiv ℝ g₁ y) (g₂ y) + B₂ (g₁ y) (fderiv ℝ g₂ y) := by
      filter_upwards [(h1_sm.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).eventually (by simp),
        (h2_sm.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).eventually (by simp)] with y hy1 hy2
      have hd1 := (hy1.differentiableAt one_ne_zero).hasFDerivAt
      have hd2 := (hy2.differentiableAt one_ne_zero).hasFDerivAt
      have hB := B.hasFDerivAt_of_bilinear hd1 hd2
      rw [hB.fderiv]
      ext v
      simp [B₁, B₂, add_comm]
    have h1d_sm : ContDiffAt ℝ ∞ (fderiv ℝ g₁) x := h1_sm.fderiv_right (by simp)
    have h2d_sm : ContDiffAt ℝ ∞ (fderiv ℝ g₂) x := h2_sm.fderiv_right (by simp)
    have hterm1_sm : ContDiffAt ℝ ∞ (fun y => B₁ (fderiv ℝ g₁ y) (g₂ y)) x := by
      have hbf : ContDiffAt ℝ ∞ (fun y => B.flip (g₂ y)) x :=
        (ContinuousLinearMap.contDiff B.flip).contDiffAt.comp x h2_sm
      simpa [B₁] using hbf.clm_comp h1d_sm
    have hterm2_sm : ContDiffAt ℝ ∞ (fun y => B₂ (g₁ y) (fderiv ℝ g₂ y)) x := by
      have hb : ContDiffAt ℝ ∞ (fun y => B (g₁ y)) x :=
        (ContinuousLinearMap.contDiff B).contDiffAt.comp x h1_sm
      simpa [B₂] using hb.clm_comp h2d_sm
    have hterm1 := ih B₁ h1d_sm h2_sm h1.to_fderiv
    have hterm2 := ih B₂ h1_sm h2d_sm (h1.mono (Nat.le_succ k))
    exact (hterm1.add hterm1_sm hterm2_sm hterm2).congr heq.symm

theorem VanishThrough.bilinear_right (B : G₁ →L[ℝ] G₂ →L[ℝ] G₃)
    {g₁ : E → G₁} {g₂ : E → G₂} {x : E} {r : ℕ}
    (h1_sm : ContDiffAt ℝ ∞ g₁ x) (h2_sm : ContDiffAt ℝ ∞ g₂ x)
    (h2 : VanishThrough g₂ x r) :
    VanishThrough (fun y => B (g₁ y) (g₂ y)) x r := by
  simpa [ContinuousLinearMap.flip_apply] using VanishThrough.bilinear_left B.flip h2_sm h1_sm h2

theorem VanishThrough.comp {f : E' → G} {τ : E → E'} {x : E} {r : ℕ}
    (hf_sm : ContDiffAt ℝ ∞ f (τ x)) (hτ_sm : ContDiffAt ℝ ∞ τ x)
    (hf : VanishThrough f (τ x) r) : VanishThrough (f ∘ τ) x r := by
  induction r generalizing G f with
  | zero =>
    intro j hj
    obtain rfl : j = 0 := Nat.eq_zero_of_le_zero hj
    exact (iteratedFDeriv_zero_eq_zero_iff _ x).mpr (hf.zero_apply)
  | succ k ih =>
    apply VanishThrough.of_fderiv (by exact hf.zero_apply)
    have heq : fderiv ℝ (f ∘ τ) =ᶠ[𝓝 x]
        fun y => ContinuousLinearMap.compL ℝ E E' G (fderiv ℝ f (τ y)) (fderiv ℝ τ y) := by
      filter_upwards [hτ_sm.continuousAt.eventually ((hf_sm.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).eventually (by simp)),
        (hτ_sm.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).eventually (by simp)] with y hyf hyτ
      exact ((hyf.differentiableAt one_ne_zero).hasFDerivAt.comp y
        (hyτ.differentiableAt one_ne_zero).hasFDerivAt).fderiv
    have h1_sm : ContDiffAt ℝ ∞ (fderiv ℝ f ∘ τ) x :=
      (hf_sm.fderiv_right (by simp)).comp x hτ_sm
    have h2_sm : ContDiffAt ℝ ∞ (fderiv ℝ τ) x := hτ_sm.fderiv_right (by simp)
    have h1_van : VanishThrough (fderiv ℝ f ∘ τ) x k :=
      ih (hf_sm.fderiv_right (by simp)) hf.to_fderiv
    exact (VanishThrough.bilinear_left (ContinuousLinearMap.compL ℝ E E' G) h1_sm h2_sm h1_van).congr heq.symm

theorem VanishThrough.of_clm_apply_inv {A : E → (G₁ →L[ℝ] G₂)} {u : E → G₁} {x : E} {r : ℕ}
    [CompleteSpace G₁] [CompleteSpace G₂]
    (hA_sm : ContDiffAt ℝ ∞ A x) (hA_inv : (A x).IsInvertible)
    (hu_sm : ContDiffAt ℝ ∞ u x)
    (hAu : VanishThrough (fun y => A y (u y)) x r) : VanishThrough u x r := by
  have hinv_sm : ContDiffAt ℝ ∞ (fun y => (A y).inverse) x :=
    hA_inv.contDiffAt_map_inverse.comp x hA_sm
  have hprod_sm : ContDiffAt ℝ ∞ (fun y => A y (u y)) x := hA_sm.clm_apply hu_sm
  have hB := VanishThrough.bilinear_right
    (ContinuousLinearMap.id ℝ (G₂ →L[ℝ] G₁)) hinv_sm hprod_sm hAu
  refine hB.congr ?_
  filter_upwards [hA_sm.continuousAt.eventually hA_inv.eventually_nhds] with y hy
  exact hy.inverse_apply_eq.mpr rfl

theorem VanishThrough.inv_sub_inv {A B : E → (G₁ →L[ℝ] G₂)} {x : E} {r : ℕ}
    [CompleteSpace G₁] [CompleteSpace G₂]
    (hA_sm : ContDiffAt ℝ ∞ A x) (hB_sm : ContDiffAt ℝ ∞ B x)
    (hA_inv : (A x).IsInvertible) (hB_inv : (B x).IsInvertible)
    (hAB : VanishThrough (fun y => A y - B y) x r) :
    VanishThrough (fun y => (A y).inverse - (B y).inverse) x r := by
  have hAi_sm : ContDiffAt ℝ ∞ (fun y => (A y).inverse) x :=
    hA_inv.contDiffAt_map_inverse.comp x hA_sm
  have hBi_sm : ContDiffAt ℝ ∞ (fun y => (B y).inverse) x :=
    hB_inv.contDiffAt_map_inverse.comp x hB_sm
  have hmid_sm : ContDiffAt ℝ ∞ (fun y => ContinuousLinearMap.compL ℝ G₂ G₁ G₂ (B y - A y) (B y).inverse) x :=
    (hB_sm.sub hA_sm).clm_comp hBi_sm
  have hmid_van : VanishThrough (fun y => ContinuousLinearMap.compL ℝ G₂ G₁ G₂ (B y - A y) (B y).inverse) x r := by
    have hneg : VanishThrough (fun y => B y - A y) x r := by
      simpa only [neg_sub] using hAB.neg
    exact VanishThrough.bilinear_left (ContinuousLinearMap.compL ℝ G₂ G₁ G₂) (hB_sm.sub hA_sm) hBi_sm hneg
  have hfull := VanishThrough.bilinear_right (ContinuousLinearMap.compL ℝ G₂ G₂ G₁) hAi_sm hmid_sm hmid_van
  refine hfull.congr ?_
  filter_upwards [hA_sm.continuousAt.eventually hA_inv.eventually_nhds,
    hB_sm.continuousAt.eventually hB_inv.eventually_nhds] with y hAy hBy
  ext w
  change (A y).inverse ((B y - A y) ((B y).inverse w)) = (A y).inverse w - (B y).inverse w
  apply hAy.inverse_apply_eq.mpr
  rw [map_sub, (hAy.inverse_apply_eq.mp rfl).symm, sub_apply, (hBy.inverse_apply_eq.mp rfl).symm]

end VanishThrough

/-! ### Part 2: Householder Orthogonal Frames and Tangent Embeddings -/

section OrthoFrame

variable {d : ℕ}

def sectionAxis (hd : 2 ≤ d) : V d := EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ)

theorem sectionAxis_norm (hd : 2 ≤ d) : ‖sectionAxis hd‖ = 1 := by
  simp [sectionAxis]

/-- Householder isometry mapping `sectionAxis hd` to any given unit vector `n : V d`. -/
def householder (hd : 2 ≤ d) (n : V d) (_hn : ‖n‖ = 1) : V d ≃ₗᵢ[ℝ] V d :=
  if hne : n = sectionAxis hd then LinearIsometryEquiv.refl ℝ (V d)
  else
    let u : V d := ‖n - sectionAxis hd‖⁻¹ • (n - sectionAxis hd)
    have hu_norm : ‖u‖ = 1 := by
      have hpos : ‖n - sectionAxis hd‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne)
      simp [u, norm_smul, inv_mul_cancel₀ hpos]
    have huu : inner ℝ u u = 1 := by rw [real_inner_self_eq_norm_sq, hu_norm]; norm_num
    let R : V d →ₗ[ℝ] V d :=
      { toFun := fun x => x - (2 * inner ℝ u x) • u
        map_add' := fun x y => by rw [inner_add_right, mul_add, add_smul]; abel
        map_smul' := fun c x => by
          simp only [RingHom.id_apply, inner_smul_right, smul_sub, smul_smul]; ring_nf }
    have hinv : ∀ x, R (R x) = x := fun x => by
      dsimp only [R, LinearMap.coe_mk, AddHom.coe_mk]
      rw [inner_sub_right, inner_smul_right, huu, mul_one]
      module
    have hnorm : ∀ x, ‖R x‖ = ‖x‖ := fun x => by
      have hsq : ‖R x‖ ^ 2 = ‖x‖ ^ 2 := by
        dsimp only [R, LinearMap.coe_mk, AddHom.coe_mk]
        rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, hu_norm, mul_one,
          sq_abs, real_inner_comm x u]
        ring
      nlinarith [norm_nonneg (R x), norm_nonneg x]
    { toLinearEquiv := LinearEquiv.ofInvolutive R hinv
      norm_map' := hnorm }

theorem householder_e0 (hd : 2 ≤ d) (n : V d) (hn : ‖n‖ = 1) :
    householder hd n hn (sectionAxis hd) = n := by
  unfold householder
  split_ifs with hne
  · simpa using hne.symm
  · change sectionAxis hd - (2 * inner ℝ (‖n - sectionAxis hd‖⁻¹ • (n - sectionAxis hd)) (sectionAxis hd)) • (‖n - sectionAxis hd‖⁻¹ • (n - sectionAxis hd)) = n
    have hpos : ‖n - sectionAxis hd‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne)
    have hsq : ‖n - sectionAxis hd‖ ^ 2 = 2 - 2 * inner ℝ n (sectionAxis hd) := by
      rw [norm_sub_sq_real, hn, sectionAxis_norm hd]; ring
    have hin : inner ℝ (n - sectionAxis hd) (sectionAxis hd) = -(‖n - sectionAxis hd‖ ^ 2 / 2) := by
      rw [inner_sub_left, real_inner_self_eq_norm_sq, sectionAxis_norm hd]
      linarith
    rw [real_inner_smul_left, hin, smul_smul]
    have hcoeff : 2 * (‖n - sectionAxis hd‖⁻¹ * -(‖n - sectionAxis hd‖ ^ 2 / 2)) * ‖n - sectionAxis hd‖⁻¹ = -1 := by
      field_simp [hpos]
    rw [hcoeff, neg_one_smul]
    abel

theorem householder_inner (hd : 2 ≤ d) (n : V d) (hn : ‖n‖ = 1) (x y : V d) :
    inner ℝ (householder hd n hn x) (householder hd n hn y) = inner ℝ x y :=
  (householder hd n hn).inner_map_map x y

/-- Isometric coordinate inclusion of `Fin (d - 1) → ℝ` onto `nᗮ`. -/
def tangEmb (hd : 2 ≤ d) (n : V d) (hn : ‖n‖ = 1) : (Fin (d - 1) → ℝ) →L[ℝ] V d :=
  (householder hd n hn).toContinuousLinearEquiv.toContinuousLinearMap.comp
    (LinearMap.toContinuousLinearMap
      { toFun := fun u => WithLp.toLp 2 (fun i : Fin d => if h : i.val = 0 then 0 else u ⟨i.val - 1, by omega⟩)
        map_add' := fun u v => by ext i; dsimp only; split_ifs with h <;> simp [h]
        map_smul' := fun c u => by ext i; dsimp only; split_ifs with h <;> simp [h] })

/-- Orthogonal coordinate projection `V d → (Fin (d - 1) → ℝ)` along `n`. -/
def tangProj (hd : 2 ≤ d) (n : V d) (hn : ‖n‖ = 1) : V d →L[ℝ] (Fin (d - 1) → ℝ) :=
  (LinearMap.toContinuousLinearMap
    { toFun := fun y (j : Fin (d - 1)) => y ⟨j.val + 1, by omega⟩
      map_add' := fun x y => by ext j; simp
      map_smul' := fun c x => by ext j; simp }).comp
    (householder hd n hn).symm.toContinuousLinearEquiv.toContinuousLinearMap

theorem inner_n_tangEmb (hd : 2 ≤ d) (n : V d) (hn : ‖n‖ = 1) (u : Fin (d - 1) → ℝ) :
    inner ℝ n (tangEmb hd n hn u) = 0 := by
  have heq : inner ℝ n (tangEmb hd n hn u) = inner ℝ (householder hd n hn (sectionAxis hd)) (tangEmb hd n hn u) :=
    congrArg (fun v => inner ℝ v (tangEmb hd n hn u)) (householder_e0 hd n hn).symm
  rw [heq]
  unfold tangEmb
  simp only [ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap',
    LinearMap.coe_mk, AddHom.coe_mk]
  change inner ℝ (householder hd n hn (sectionAxis hd)) (householder hd n hn _) = 0
  rw [householder_inner, sectionAxis, EuclideanSpace.inner_single_left]
  simp

theorem tangProj_tangEmb (hd : 2 ≤ d) (n : V d) (hn : ‖n‖ = 1) (u : Fin (d - 1) → ℝ) :
    tangProj hd n hn (tangEmb hd n hn u) = u := by
  ext j
  unfold tangProj tangEmb
  simp only [ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap',
    LinearMap.coe_mk, AddHom.coe_mk]
  change ((householder hd n hn).symm (householder hd n hn _)).ofLp ⟨j.val + 1, _⟩ = u j
  rw [LinearIsometryEquiv.symm_apply_apply]
  simp

theorem tangProj_n (hd : 2 ≤ d) (n : V d) (hn : ‖n‖ = 1) :
    tangProj hd n hn n = 0 := by
  ext j
  unfold tangProj
  simp only [ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap',
    LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply]
  change ((householder hd n hn).symm n).ofLp ⟨j.val + 1, _⟩ = 0
  have h1 : (householder hd n hn).symm n = sectionAxis hd := by
    apply (householder hd n hn).injective
    rw [LinearIsometryEquiv.apply_symm_apply, householder_e0 hd n hn]
  rw [h1, sectionAxis]
  have hne : (⟨j.val + 1, by omega⟩ : Fin d) ≠ ⟨0, by omega⟩ := by
    intro h; exact Nat.succ_ne_zero j.val (congrArg Fin.val h)
  simp [hne]

theorem tangEmb_tangProj_add (hd : 2 ≤ d) (n : V d) (hn : ‖n‖ = 1) (y : V d) :
    tangEmb hd n hn (tangProj hd n hn y) + inner ℝ n y • n = y := by
  apply (householder hd n hn).symm.injective
  have hsymm_n : (householder hd n hn).symm n = sectionAxis hd := by
    apply (householder hd n hn).injective
    rw [LinearIsometryEquiv.apply_symm_apply, householder_e0 hd n hn]
  have h0 : inner ℝ n y = (householder hd n hn).symm y ⟨0, by omega⟩ := by
    rw [← LinearIsometryEquiv.inner_map_map (householder hd n hn).symm, hsymm_n, sectionAxis,
      EuclideanSpace.inner_single_left]
    simp
  rw [map_add, map_smul, hsymm_n]
  ext i
  unfold tangEmb tangProj
  simp only [ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap',
    LinearMap.coe_mk, AddHom.coe_mk, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  change ((householder hd n hn).symm (householder hd n hn _)).ofLp i + inner ℝ n y * (sectionAxis hd).ofLp i = _
  rw [LinearIsometryEquiv.symm_apply_apply]
  by_cases hi : i.val = 0
  · have hi0 : i = ⟨0, by omega⟩ := Fin.ext hi
    rw [hi0]
    simp [sectionAxis, h0]
  · have hne : i ≠ ⟨0, by omega⟩ := fun h => hi (congrArg Fin.val h)
    have hidx : (⟨i.val - 1 + 1, by omega⟩ : Fin d) = i := Fin.ext (by dsimp only; omega)
    simp [hi, sectionAxis, hne, hidx]

theorem tangEmb_tangProj_of_ortho (hd : 2 ≤ d) (n : V d) (hn : ‖n‖ = 1) {y : V d}
    (hy : inner ℝ n y = 0) : tangEmb hd n hn (tangProj hd n hn y) = y := by
  have h := tangEmb_tangProj_add hd n hn y
  rwa [hy, zero_smul, add_zero] at h

/-- Linear equivalence splitting `Parameters d = Fin (2*(d-1)) → ℝ` into two `(d-1)`-blocks. -/
def splitParam (d : ℕ) : Parameters d ≃L[ℝ] (Fin (d - 1) → ℝ) × (Fin (d - 1) → ℝ) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun z =>
        (fun i => z ⟨i.val, by omega⟩, fun j => z ⟨(d - 1) + j.val, by omega⟩)
      invFun := fun p k =>
        if h : k.val < d - 1 then p.1 ⟨k.val, h⟩ else p.2 ⟨k.val - (d - 1), by omega⟩
      map_add' := fun x y => by ext <;> rfl
      map_smul' := fun c x => by ext <;> rfl
      left_inv := fun z => by
        ext k
        by_cases h : k.val < d - 1
        · simp [h]
        · have hk : (⟨(d - 1) + (k.val - (d - 1)), by omega⟩ : Fin (2 * (d - 1))) = k :=
            Fin.ext (by dsimp only; omega)
          simp [h, hk]
      right_inv := fun ⟨u, v⟩ => by
        ext j
        · simp [j.isLt]
        · have hge : ¬ ((d - 1) + j.val < d - 1) := by omega
          simp [hge] }

end OrthoFrame

/-! ### Part 3: Local Boundary Charts, Unit-Velocity Charts, and Homeomorphic Section Charts -/

section SectionCharts

variable {d : ℕ}

/-- Near any boundary point with a `Defining` function, `y ∈ frontier Ω ↔ g y = 0`. -/
theorem Defining.frontier_iff {Ω : Set (V d)} {x₀ : V d} {g : V d → ℝ}
    (hg : Defining Ω x₀ g) :
    ∀ᶠ y in 𝓝 x₀, y ∈ frontier Ω ↔ g y = 0 := by
  have hdiff_ne : ∀ᶠ y in 𝓝 x₀, fderiv ℝ g y ≠ 0 := by
    have hc : ContinuousAt (fderiv ℝ g) x₀ :=
      (hg.2.2.self_of_nhds.1.fderiv_right (by simp : (1 : WithTop ℕ∞) + 1 ≤ ∞)).continuousAt
    exact hc.eventually (isOpen_ne.mem_nhds hg.2.1)
  filter_upwards [eventually_eventually_nhds.mpr hg.2.2, hdiff_ne] with y hy hne
  constructor
  · intro hfr
    have hcont : ContinuousAt g y := (hy.self_of_nhds.1.differentiableAt (by simp)).continuousAt
    by_contra hgz
    rcases lt_or_gt_of_ne hgz with hlt | hgt
    · have hmem : Ω ∈ 𝓝 y := by
        filter_upwards [hy, hcont.eventually (gt_mem_nhds hlt)] with z hz hzg
        exact hz.2.mpr hzg
      exact hfr.2 (mem_interior_iff_mem_nhds.mpr hmem)
    · have hdisj : Ωᶜ ∈ 𝓝 y := by
        filter_upwards [hy, hcont.eventually (lt_mem_nhds hgt)] with z hz hzg hΩ
        linarith [hz.2.mp hΩ]
      exact (mem_closure_iff_nhds.mp hfr.1 Ωᶜ hdisj).elim fun z ⟨hzc, hzΩ⟩ => hzc hzΩ
  · intro hg0
    have hy_not_Ω : y ∉ Ω := fun hΩ => lt_irrefl (0 : ℝ) (hg0 ▸ hy.self_of_nhds.2.mp hΩ)
    have hnot_int : y ∉ interior Ω := fun hi => hy_not_Ω (interior_subset hi)
    refine ⟨?_, hnot_int⟩
    obtain ⟨v, hv⟩ : ∃ v, fderiv ℝ g y v < 0 := by
      obtain ⟨w, hw⟩ : ∃ w, fderiv ℝ g y w ≠ 0 := by
        by_contra hall; push Not at hall; exact hne (ContinuousLinearMap.ext hall)
      rcases lt_or_gt_of_ne hw with hlt | hgt
      · exact ⟨w, hlt⟩
      · exact ⟨-w, by rw [map_neg]; linarith⟩
    have hdef_y : Defining Ω y g := ⟨hg0, hne, hy⟩
    have hent := hdef_y.enters hv
    rw [mem_closure_iff_nhds]
    intro U hU
    have htend : Tendsto (fun t : ℝ => y + t • v) (𝓝[>] 0) (𝓝 y) := by
      simpa using (line_hasDerivAt y v 0).continuousAt.continuousWithinAt (s := Ioi 0) |>.tendsto
    obtain ⟨t, htU, htΩ⟩ := ((htend.eventually hU).and hent).exists
    exact ⟨y + t • v, htU, htΩ⟩

/-- Smooth local boundary graph chart around any `x₀ ∈ frontier Ω` with `Defining Ω x₀ g`. -/
theorem boundary_chart (hd : 2 ≤ d) {Ω : Set (V d)} {x₀ : V d} {g : V d → ℝ}
    (hg : Defining Ω x₀ g) :
    ∃ (n : V d) (hn : ‖n‖ = 1) (h : (Fin (d - 1) → ℝ) → ℝ),
      fderiv ℝ g x₀ = ‖fderiv ℝ g x₀‖ • innerSL ℝ n ∧
      h 0 = 0 ∧ fderiv ℝ h 0 = 0 ∧
      (∀ᶠ u in 𝓝 (0 : Fin (d - 1) → ℝ), ContDiffAt ℝ ∞ h u ∧
        x₀ + tangEmb hd n hn u + h u • n ∈ frontier Ω) ∧
      (∀ᶠ y in 𝓝 x₀, y ∈ frontier Ω ↔
        inner ℝ n (y - x₀) = h (tangProj hd n hn (y - x₀))) := by
  let ν : V d := (InnerProductSpace.toDual ℝ (V d)).symm (fderiv ℝ g x₀)
  have hν_eq : fderiv ℝ g x₀ = innerSL ℝ ν := by
    ext v; simp [ν, InnerProductSpace.toDual_symm_apply]
  have hν_norm : ‖ν‖ = ‖fderiv ℝ g x₀‖ := by
    rw [hν_eq, innerSL_apply_norm]
  have hν_pos : 0 < ‖ν‖ := norm_pos_iff.mpr fun h0 => hg.2.1 (by rw [hν_eq, h0, map_zero])
  let n : V d := ‖ν‖⁻¹ • ν
  have hn : ‖n‖ = 1 := by
    simp [n, norm_smul, inv_mul_cancel₀ hν_pos.ne']
  have hfg : fderiv ℝ g x₀ = ‖fderiv ℝ g x₀‖ • innerSL ℝ n := by
    ext v
    rw [← hν_norm, hν_eq, smul_apply, innerSL_apply_apply, innerSL_apply_apply,
      real_inner_smul_left, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hν_pos.ne', one_mul]
  let E_T := (Fin (d - 1) → ℝ) × ℝ
  let Φ : E_T → E_T := fun p => (p.1, g (x₀ + tangEmb hd n hn p.1 + p.2 • n))
  have hΦ0 : Φ 0 = 0 := Prod.ext rfl (by simp [Φ, hg.1])
  have hΦ_sm : ∀ᶠ p in 𝓝 (0 : E_T), ContDiffAt ℝ ∞ Φ p := by
    have hlin : Continuous (fun p : E_T => x₀ + tangEmb hd n hn p.1 + p.2 • n) := by fun_prop
    have h0 : x₀ + tangEmb hd n hn (0 : E_T).1 + (0 : E_T).2 • n = x₀ := by simp
    filter_upwards [(hlin.continuousAt.tendsto.mono_right (by rw [h0])).eventually hg.2.2] with p hp
    have harg : ContDiffAt ℝ ∞ (fun q : E_T => x₀ + tangEmb hd n hn q.1 + q.2 • n) p := by fun_prop
    exact contDiffAt_fst.prodMk (hp.1.comp p harg)
  have hΦ_inj : ∀ p : E_T, fderiv ℝ Φ 0 p = 0 → p = 0 := by
    intro ⟨u, t⟩ hp
    have harg : HasFDerivAt (fun q : E_T => x₀ + tangEmb hd n hn q.1 + q.2 • n)
        ((tangEmb hd n hn).comp (ContinuousLinearMap.fst ℝ _ _) +
          (ContinuousLinearMap.snd ℝ _ _).smulRight n) (0 : E_T) := by
      have h1 := ((tangEmb hd n hn).hasFDerivAt.comp (0 : E_T) (hasFDerivAt_fst)).const_add x₀
      have h2 := (hasFDerivAt_snd (𝕜 := ℝ) (E := Fin (d - 1) → ℝ) (F := ℝ) (p := (0 : E_T))).smul_const n
      exact h1.fun_add h2
    have hg0 : HasFDerivAt g (fderiv ℝ g x₀) (x₀ + tangEmb hd n hn (0 : E_T).1 + (0 : E_T).2 • n) := by
      simpa using (hg.2.2.self_of_nhds.1.differentiableAt (by simp)).hasFDerivAt
    have hΦd : HasFDerivAt Φ
        ((ContinuousLinearMap.fst ℝ _ _).prod ((fderiv ℝ g x₀).comp
          ((tangEmb hd n hn).comp (ContinuousLinearMap.fst ℝ _ _) +
            (ContinuousLinearMap.snd ℝ _ _).smulRight n))) (0 : E_T) :=
      hasFDerivAt_fst.prodMk (hg0.comp (0 : E_T) harg)
    rw [hΦd.fderiv] at hp
    have hu0 : u = 0 := congrArg Prod.fst hp
    have ht0 : fderiv ℝ g x₀ (tangEmb hd n hn u) + t * fderiv ℝ g x₀ n = 0 := by
      have h := congrArg Prod.snd hp
      change fderiv ℝ g x₀ (tangEmb hd n hn u + t • n) = 0 at h
      rwa [map_add, map_smul, smul_eq_mul] at h
    rw [hu0, map_zero, map_zero, zero_add, hfg, smul_apply,
      innerSL_apply_apply, real_inner_self_eq_norm_sq, hn, one_pow, smul_eq_mul, mul_one] at ht0
    have ht_eq : t = 0 := (mul_eq_zero.mp ht0).resolve_right (by rw [← hν_norm]; exact hν_pos.ne')
    exact Prod.ext hu0 ht_eq
  obtain ⟨Ψ, hΨ0, hΨL, hΨR⟩ := Caps.inverse_germ hΦ0 hΦ_sm rfl hΦ_inj
  let h : (Fin (d - 1) → ℝ) → ℝ := fun u => (Ψ (u, 0)).2
  have hh0 : h 0 = 0 := congrArg Prod.snd hΨ0
  have hΨ_u : ∀ᶠ u in 𝓝 (0 : Fin (d - 1) → ℝ),
      ContDiffAt ℝ ∞ Ψ (u, 0) ∧ Φ (Ψ (u, 0)) = (u, 0) := by
    have hc : Continuous (fun u : Fin (d - 1) → ℝ => (u, (0 : ℝ))) := continuous_id.prodMk continuous_const
    exact (hc.continuousAt.tendsto.mono_right (by simp)).eventually hΨR
  have hΨ_fst : ∀ᶠ u in 𝓝 (0 : Fin (d - 1) → ℝ), (Ψ (u, 0)).1 = u :=
    hΨ_u.mono fun u hu => congrArg Prod.fst hu.2
  have hg_h : ∀ᶠ u in 𝓝 (0 : Fin (d - 1) → ℝ),
      g (x₀ + tangEmb hd n hn u + h u • n) = 0 := by
    filter_upwards [hΨ_u] with u hu
    have h1 : (Ψ (u, 0)).1 = u := congrArg Prod.fst hu.2
    have h2 : g (x₀ + tangEmb hd n hn (Ψ (u, 0)).1 + (Ψ (u, 0)).2 • n) = 0 := congrArg Prod.snd hu.2
    rwa [h1] at h2
  have hh_sm : ∀ᶠ u in 𝓝 (0 : Fin (d - 1) → ℝ), ContDiffAt ℝ ∞ h u :=
    hΨ_u.mono fun u hu => by
      have hpair : ContDiffAt ℝ ∞ (fun v : Fin (d - 1) → ℝ => (v, (0 : ℝ))) u :=
        contDiffAt_id.prodMk contDiffAt_const
      exact contDiffAt_snd.comp u (hu.1.comp u hpair)
  have hX_cont : ContinuousAt (fun u => x₀ + tangEmb hd n hn u + h u • n) 0 := by
    exact ((continuousAt_const.add (tangEmb hd n hn).continuous.continuousAt).add
      (hh_sm.self_of_nhds.continuousAt.smul continuousAt_const))
  have hX0 : x₀ + tangEmb hd n hn 0 + h 0 • n = x₀ := by simp [hh0]
  have hh_deriv0 : fderiv ℝ h 0 = 0 := by
    have harg : HasFDerivAt (fun u => x₀ + tangEmb hd n hn u + h u • n)
        (tangEmb hd n hn + (fderiv ℝ h 0).smulRight n) 0 := by
      have h1 := ((tangEmb hd n hn).hasFDerivAt (x := 0)).const_add x₀
      have h2 := ((hh_sm.self_of_nhds.differentiableAt (by simp)).hasFDerivAt).smul_const n
      exact h1.fun_add h2
    have hg0 : HasFDerivAt g (fderiv ℝ g x₀) (x₀ + tangEmb hd n hn 0 + h 0 • n) := by
      rw [hX0]; exact (hg.2.2.self_of_nhds.1.differentiableAt (by simp)).hasFDerivAt
    have hcomp := hg0.comp (0 : Fin (d - 1) → ℝ) harg
    have hzero : HasFDerivAt (fun u : Fin (d - 1) → ℝ => g (x₀ + tangEmb hd n hn u + h u • n))
        (0 : (Fin (d - 1) → ℝ) →L[ℝ] ℝ) (0 : Fin (d - 1) → ℝ) :=
      (hasFDerivAt_const (0 : ℝ) (0 : Fin (d - 1) → ℝ)).congr_of_eventuallyEq hg_h
    have heq := hcomp.unique hzero
    ext u
    have hu := DFunLike.congr_fun heq u
    rw [ContinuousLinearMap.comp_apply, add_apply, ContinuousLinearMap.smulRight_apply,
      zero_apply, hfg] at hu
    simp only [smul_apply, innerSL_apply_apply, inner_add_right, inner_smul_right,
      inner_n_tangEmb, real_inner_self_eq_norm_sq, hn, one_pow, smul_eq_mul,
      mul_one, zero_add] at hu
    exact (mul_eq_zero.mp hu).resolve_left (by rw [← hν_norm]; exact hν_pos.ne')
  refine ⟨n, hn, h, hfg, hh0, hh_deriv0, ?_, ?_⟩
  · filter_upwards [hh_sm, hg_h,
      (hX_cont.tendsto.mono_right (by rw [hX0])).eventually (Defining.frontier_iff hg)]
      with u hu_sm hgu hfr
    exact ⟨hu_sm, hfr.mpr hgu⟩
  · let π : V d → E_T := fun y => (tangProj hd n hn (y - x₀), inner ℝ n (y - x₀))
    have hπ_cont : Continuous π := by
      unfold π; exact ((tangProj hd n hn).continuous.comp (continuous_id.sub continuous_const)).prodMk
        ((innerSL ℝ n).continuous.comp (continuous_id.sub continuous_const))
    have hπ0 : π x₀ = 0 := Prod.ext (by simp [π]) (by simp [π])
    have hπ_ev : ∀ᶠ y in 𝓝 x₀, Ψ (Φ (π y)) = π y :=
      (hπ_cont.continuousAt.tendsto.mono_right (by rw [hπ0])).eventually hΨL
    have hΦ_eq (y : V d) : Φ (π y) = (tangProj hd n hn (y - x₀), g y) := by
      apply Prod.ext
      · rfl
      · dsimp only [Φ, π]
        have hdecomp := tangEmb_tangProj_add hd n hn (y - x₀)
        rw [add_assoc, hdecomp, add_sub_cancel]
    have hu_ev : ∀ᶠ y in 𝓝 x₀, g (x₀ + tangEmb hd n hn (tangProj hd n hn (y - x₀)) +
        h (tangProj hd n hn (y - x₀)) • n) = 0 := by
      have hc : Continuous (fun y : V d => tangProj hd n hn (y - x₀)) :=
        (tangProj hd n hn).continuous.comp (continuous_id.sub continuous_const)
      exact (hc.continuousAt.tendsto.mono_right (by simp)).eventually hg_h
    filter_upwards [Defining.frontier_iff hg, hπ_ev, hu_ev] with y hfr hinv hgh
    rw [hfr]
    constructor
    · intro hgy
      have h1 := congrArg Prod.snd hinv
      rw [hΦ_eq, hgy] at h1
      exact h1.symm
    · intro hteq
      have hy_eq : y = x₀ + tangEmb hd n hn (tangProj hd n hn (y - x₀)) +
          h (tangProj hd n hn (y - x₀)) • n := by
        rw [← hteq, add_assoc, tangEmb_tangProj_add, add_sub_cancel]
      rw [hy_eq]; exact hgh

/-- Explicit smooth local homeomorphism chart on the outgoing section around any `s₀ ∈ outgoing F Ω`. -/
theorem exists_homeomorphic_chart (hd : 2 ≤ d) {F : Gauge d} (hF : SmoothNorm F)
    {Ω : Set (V d)} (_hΩ : Table Ω) {s₀ : State d} (hs₀ : s₀ ∈ outgoing F Ω) :
    ∃ (D : Set (Parameters d)) (φ : Parameters d → State d)
      (W : Set (State d)) (ψ : State d → Parameters d),
      IsOpen D ∧ (0 : Parameters d) ∈ D ∧ φ 0 = s₀ ∧
      Chart F Ω D φ ∧ InjOn φ D ∧
      IsOpen W ∧ s₀ ∈ W ∧ φ '' D = W ∩ outgoing F Ω ∧
      (∀ s ∈ W, ContDiffAt ℝ ∞ ψ s) ∧
      (∀ x ∈ D, ψ (φ x) = x) ∧
      (∀ s ∈ W ∩ outgoing F Ω, φ (ψ s) = s ∧ ψ s ∈ D) := by
  obtain ⟨g, hg, hin⟩ := hs₀.2.2
  obtain ⟨nX, hnX, h, -, hh0, -, hX_ev, hfr_ev⟩ := boundary_chart hd hg
  let p₀ : V d := (InnerProductSpace.toDual ℝ (V d)).symm (momentum F s₀.2)
  have hv₀_ne : s₀.2 ≠ 0 := unit_ne_zero hs₀.2.1
  have hp₀_eq : momentum F s₀.2 = innerSL ℝ p₀ := by
    ext v; simp [p₀, InnerProductSpace.toDual_symm_apply]
  have hp₀_v₀ : inner ℝ p₀ s₀.2 = 1 := by
    rw [← innerSL_apply_apply, ← hp₀_eq, hF.euler hv₀_ne, hs₀.2.1]
  have hp₀_pos : 0 < ‖p₀‖ := norm_pos_iff.mpr fun h0 => by rw [h0, inner_zero_left] at hp₀_v₀; norm_num at hp₀_v₀
  let nV : V d := ‖p₀‖⁻¹ • p₀
  have hnV : ‖nV‖ = 1 := by
    simp [nV, norm_smul, inv_mul_cancel₀ hp₀_pos.ne']
  have hmom_nV (z : V d) : momentum F s₀.2 z = ‖p₀‖ * inner ℝ nV z := by
    rw [hp₀_eq, innerSL_apply_apply, real_inner_smul_left, ← mul_assoc, mul_inv_cancel₀ hp₀_pos.ne', one_mul]
  let X : (Fin (d - 1) → ℝ) → V d := fun u => s₀.1 + tangEmb hd nX hnX u + h u • nX
  let Vch : (Fin (d - 1) → ℝ) → V d := fun w => normalized F (s₀.2 + tangEmb hd nV hnV w)
  let πX : V d → (Fin (d - 1) → ℝ) := fun x => tangProj hd nX hnX (x - s₀.1)
  let πV : V d → (Fin (d - 1) → ℝ) := fun v => tangProj hd nV hnV ((momentum F s₀.2 v)⁻¹ • v - s₀.2)
  let φ : Parameters d → State d := fun z => (X (splitParam d z).1, Vch (splitParam d z).2)
  let ψ : State d → Parameters d := fun s => (splitParam d).symm (πX s.1, πV s.2)
  have hVarg_ne (w : Fin (d - 1) → ℝ) : s₀.2 + tangEmb hd nV hnV w ≠ 0 := by
    intro h0
    have h1 := congrArg (momentum F s₀.2) h0
    rw [map_add, map_zero, hF.euler hv₀_ne, hs₀.2.1, hmom_nV, inner_n_tangEmb, mul_zero, add_zero] at h1
    norm_num at h1
  have hVch_unit (w : Fin (d - 1) → ℝ) : F (Vch w) = 1 := hF.unit (hVarg_ne w)
  have hVch_sm (w : Fin (d - 1) → ℝ) : ContDiffAt ℝ ∞ Vch w := by
    have harg : ContDiffAt ℝ ∞ (fun t : Fin (d - 1) → ℝ => s₀.2 + tangEmb hd nV hnV t) w :=
      contDiffAt_const.add (tangEmb hd nV hnV).contDiff.contDiffAt
    exact (hF.unit_smooth (hVarg_ne w)).comp (f := fun t : Fin (d - 1) → ℝ => s₀.2 + tangEmb hd nV hnV t) w harg
  have hπX_X (u : Fin (d - 1) → ℝ) : πX (X u) = u := by
    simp only [πX, X, add_assoc, add_sub_cancel_left, map_add, map_smul, tangProj_tangEmb,
      tangProj_n, smul_zero, add_zero]
  have hπV_Vch (w : Fin (d - 1) → ℝ) : πV (Vch w) = w := by
    have hpos : 0 < F (s₀.2 + tangEmb hd nV hnV w) := hF.pos (hVarg_ne w)
    have hmom : momentum F s₀.2 (Vch w) = (F (s₀.2 + tangEmb hd nV hnV w))⁻¹ := by
      dsimp only [Vch, normalized]
      rw [ContinuousLinearMap.map_smul, ContinuousLinearMap.map_add, smul_eq_mul, hF.euler hv₀_ne,
        hs₀.2.1, hmom_nV, inner_n_tangEmb, mul_zero, add_zero, mul_one]
    dsimp only [πV]
    rw [hmom, inv_inv]
    dsimp only [Vch, normalized]
    rw [smul_smul, mul_inv_cancel₀ hpos.ne', one_smul, add_sub_cancel_left, tangProj_tangEmb]
  have hψ_φ (z : Parameters d) : ψ (φ z) = z := by
    simp [ψ, φ, hπX_X, hπV_Vch]
  have hφ0 : φ 0 = s₀ := by
    apply Prod.ext
    · simp [φ, X, hh0]
    · simp [φ, Vch, normalized, hs₀.2.1]
  have hψ_sm : ∀ s : State d, 0 < momentum F s₀.2 s.2 → ContDiffAt ℝ ∞ ψ s := by
    intro s hs
    have hπX_sm : ContDiffAt ℝ ∞ (fun t : State d => πX t.1) s := by unfold πX; fun_prop
    have hinv_sm : ContDiffAt ℝ ∞ (fun t : State d => (momentum F s₀.2 t.2)⁻¹) s :=
      ((momentum F s₀.2).contDiff.contDiffAt.comp s contDiffAt_snd).inv hs.ne'
    have hπV_sm : ContDiffAt ℝ ∞ (fun t : State d => πV t.2) s := by
      unfold πV
      exact (tangProj hd nV hnV).contDiff.contDiffAt.comp _
        ((hinv_sm.smul contDiffAt_snd).sub contDiffAt_const)
    exact (splitParam d).symm.contDiff.contDiffAt.comp _ (hπX_sm.prodMk hπV_sm)
  have hφ_sm_ev : ∀ᶠ z in 𝓝 (0 : Parameters d), ContDiffAt ℝ ∞ φ z ∧
      (φ z).1 ∈ frontier Ω ∧ (φ z).1 ∈ {x | Defining Ω x g ∧ fderiv ℝ g x (φ z).2 < 0} := by
    have hX_sm_ev : ∀ᶠ z in 𝓝 (0 : Parameters d), ContDiffAt ℝ ∞ h (splitParam d z).1 ∧
        X (splitParam d z).1 ∈ frontier Ω := by
      have hc : Continuous (fun z : Parameters d => (splitParam d z).1) :=
        continuous_fst.comp (splitParam d).continuous
      exact (hc.continuousAt.tendsto.mono_right (by simp)).eventually hX_ev
    have hX_cont0 : ContinuousAt (fun z => (φ z).1) 0 := by
      have hsp1 : ContDiffAt ℝ ∞ (fun z : Parameters d => (splitParam d z).1) 0 :=
        contDiffAt_fst.comp 0 (splitParam d).contDiff.contDiffAt
      have hh0_sm : ContDiffAt ℝ ∞ h (splitParam d 0).1 := hX_sm_ev.self_of_nhds.1
      have h1 : ContDiffAt ℝ ∞ (fun z => X (splitParam d z).1) 0 := by
        unfold X
        exact (contDiffAt_const.add ((tangEmb hd nX hnX).contDiff.contDiffAt.comp 0 hsp1)).add
          ((hh0_sm.comp (f := fun z => (splitParam d z).1) 0 hsp1).smul contDiffAt_const)
      exact h1.continuousAt
    have hφ_cont0 : ContinuousAt φ 0 := by
      have hsp2 : ContinuousAt (fun z : Parameters d => (splitParam d z).2) 0 :=
        (continuous_snd.comp (splitParam d).continuous).continuousAt
      have hv0 : ContinuousAt Vch ((fun z : Parameters d => (splitParam d z).2) 0) := (hVch_sm _).continuousAt
      exact hX_cont0.prodMk (hv0.comp (f := fun z : Parameters d => (splitParam d z).2) hsp2)
    have hdef_ev : ∀ᶠ x in 𝓝 s₀.1, ContDiffAt ℝ ∞ g x ∧ fderiv ℝ g x ≠ 0 ∧
        (∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ g y ∧ (y ∈ Ω ↔ g y < 0)) := by
      have hne_ev : ∀ᶠ x in 𝓝 s₀.1, fderiv ℝ g x ≠ 0 :=
        (hg.2.2.self_of_nhds.1.fderiv_right (by simp : (1 : WithTop ℕ∞) + 1 ≤ ∞)).continuousAt.eventually
          (isOpen_ne.mem_nhds hg.2.1)
      filter_upwards [hg.2.2, hne_ev, eventually_eventually_nhds.mpr hg.2.2] with x hx1 hx2 hx3
      exact ⟨hx1.1, hx2, hx3⟩
    have hin_ev : ∀ᶠ s in 𝓝 s₀, fderiv ℝ g s.1 s.2 < 0 := by
      have hcont : ContinuousAt (fun s : State d => fderiv ℝ g s.1 s.2) s₀ :=
        ((hg.2.2.self_of_nhds.1.fderiv_right (by simp : (1 : WithTop ℕ∞) + 1 ≤ ∞)).continuousAt.comp
          continuousAt_fst).clm_apply continuousAt_snd
      exact hcont.eventually (gt_mem_nhds hin)
    filter_upwards [hX_sm_ev, (hX_cont0.tendsto.mono_right (by rw [hφ0])).eventually (hdef_ev.and (Defining.frontier_iff hg)),
      (hφ_cont0.tendsto.mono_right (by rw [hφ0])).eventually hin_ev] with z ⟨hhz, hfrz⟩ ⟨hdefz, hfr_g⟩ hinz
    have hsp1z : ContDiffAt ℝ ∞ (fun t : Parameters d => (splitParam d t).1) z :=
      contDiffAt_fst.comp z (splitParam d).contDiff.contDiffAt
    have hX_sm : ContDiffAt ℝ ∞ (fun t => X (splitParam d t).1) z := by
      unfold X
      exact (contDiffAt_const.add ((tangEmb hd nX hnX).contDiff.contDiffAt.comp z hsp1z)).add
        ((hhz.comp (f := fun t => (splitParam d t).1) z hsp1z).smul contDiffAt_const)
    have hV_sm : ContDiffAt ℝ ∞ (fun t => Vch (splitParam d t).2) z :=
      (hVch_sm _).comp z (contDiffAt_snd.comp z (splitParam d).contDiff.contDiffAt)
    exact ⟨hX_sm.prodMk hV_sm, hfrz, ⟨⟨hfr_g.mp hfrz, hdefz.2.1, hdefz.2.2⟩, hinz⟩⟩
  have hmom_pos_ev : ∀ᶠ s in 𝓝 s₀, 0 < momentum F s₀.2 s.2 := by
    have hc : Continuous (fun s : State d => momentum F s₀.2 s.2) :=
      (momentum F s₀.2).continuous.comp continuous_snd
    exact hc.continuousAt.eventually (lt_mem_nhds (show (0 : ℝ) < momentum F s₀.2 s₀.2 by rw [hF.euler hv₀_ne, hs₀.2.1]; norm_num))
  have hW0_ev : ∀ᶠ s in 𝓝 s₀, 0 < momentum F s₀.2 s.2 ∧
      (s.1 ∈ frontier Ω ↔ inner ℝ nX (s.1 - s₀.1) = h (tangProj hd nX hnX (s.1 - s₀.1))) :=
    hmom_pos_ev.and (continuousAt_fst.tendsto.eventually hfr_ev)
  obtain ⟨rD, hrD_pos, hD_prop⟩ := Metric.eventually_nhds_iff.mp hφ_sm_ev
  obtain ⟨W₀, hW₀_sub, hW₀_open, hs₀_W₀⟩ := mem_nhds_iff.mp hW0_ev
  have hψ_cont_W₀ : ContinuousOn ψ W₀ := fun s hs => (hψ_sm s (hW₀_sub hs).1).continuousAt.continuousWithinAt
  have hψ0 : ψ s₀ = 0 := by rw [← hφ0, hψ_φ]
  let W : Set (State d) := W₀ ∩ ψ ⁻¹' Metric.ball 0 rD
  have hW_open : IsOpen W := hψ_cont_W₀.isOpen_inter_preimage hW₀_open Metric.isOpen_ball
  have hs₀_W : s₀ ∈ W := ⟨hs₀_W₀, by simp [hψ0, hrD_pos]⟩
  have hφ_cont_D : ContinuousOn φ (Metric.ball 0 rD) := fun z hz =>
    (hD_prop hz).1.continuousAt.continuousWithinAt
  let D : Set (Parameters d) := Metric.ball 0 rD ∩ φ ⁻¹' W
  have hD_open : IsOpen D := hφ_cont_D.isOpen_inter_preimage Metric.isOpen_ball hW_open
  have h0_D : (0 : Parameters d) ∈ D := ⟨Metric.mem_ball_self hrD_pos, show φ 0 ∈ W by rwa [hφ0]⟩
  have hφ_out : MapsTo φ D (outgoing F Ω) := fun z hz =>
    let ⟨_, hfr, hdef, hlt⟩ := hD_prop hz.1
    ⟨hfr, hVch_unit _, g, hdef, hlt⟩
  have hφ_inj_D : InjOn φ D := fun z₁ _ z₂ _ heq => by
    have := congrArg ψ heq; rwa [hψ_φ, hψ_φ] at this
  have hφ_fderiv_inj : ∀ z ∈ D, Injective (fderiv ℝ φ z) := by
    intro z hz
    have hsm_φ : DifferentiableAt ℝ φ z := (hD_prop hz.1).1.differentiableAt (by simp)
    have hsm_ψ : DifferentiableAt ℝ ψ (φ z) := (hψ_sm (φ z) (hW₀_sub hz.2.1).1).differentiableAt (by simp)
    have hcomp : (fderiv ℝ ψ (φ z)).comp (fderiv ℝ φ z) = ContinuousLinearMap.id ℝ (Parameters d) := by
      have h1 := (hsm_ψ.hasFDerivAt.comp z hsm_φ.hasFDerivAt).unique
        ((hasFDerivAt_id z).congr_of_eventuallyEq (Filter.EventuallyEq.of_eq (funext hψ_φ)))
      exact h1
    intro v₁ v₂ hv
    have := congrArg (fderiv ℝ ψ (φ z)) hv
    simpa [← ContinuousLinearMap.comp_apply, hcomp] using this
  have hφ_ψ_on_W : ∀ s ∈ W ∩ outgoing F Ω, φ (ψ s) = s := by
    rintro s ⟨⟨hsW₀, _⟩, hfr, hFs, _⟩
    obtain ⟨hmom_pos, hfr_eq⟩ := hW₀_sub hsW₀
    have hht : inner ℝ nX (s.1 - s₀.1) = h (πX s.1) := hfr_eq.mp hfr
    apply Prod.ext
    · simp only [φ, ψ, ContinuousLinearEquiv.apply_symm_apply, X, πX]
      rw [← hht, add_assoc, tangEmb_tangProj_add, add_sub_cancel]
    · simp only [φ, ψ, ContinuousLinearEquiv.apply_symm_apply, Vch, πV]
      have hortho : inner ℝ nV ((momentum F s₀.2 s.2)⁻¹ • s.2 - s₀.2) = 0 := by
        have h1 : momentum F s₀.2 ((momentum F s₀.2 s.2)⁻¹ • s.2 - s₀.2) = 0 := by
          rw [map_sub, map_smul, smul_eq_mul, inv_mul_cancel₀ hmom_pos.ne', hF.euler hv₀_ne, hs₀.2.1, sub_self]
        rw [hmom_nV] at h1
        exact (mul_eq_zero.mp h1).resolve_left hp₀_pos.ne'
      rw [tangEmb_tangProj_of_ortho hd nV hnV hortho, add_sub_cancel]
      have hinv_pos : 0 < (momentum F s₀.2 s.2)⁻¹ := inv_pos.mpr hmom_pos
      unfold normalized
      rw [map_smul_eq_mul, Real.norm_eq_abs, abs_of_pos hinv_pos, hFs, mul_one, inv_inv,
        smul_smul, mul_inv_cancel₀ hmom_pos.ne', one_smul]
  refine ⟨D, φ, W, ψ, hD_open, h0_D, hφ0,
    ⟨hD_open, hφ_out, fun z hz => ⟨(hD_prop hz.1).1, hφ_fderiv_inj z hz⟩⟩,
    hφ_inj_D, hW_open, hs₀_W, ?_, fun s hs => hψ_sm s (hW₀_sub hs.1).1, fun z _ => hψ_φ z, ?_⟩
  · ext s
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨hz.2, hφ_out hz⟩
    · intro hs
      have hψD : ψ s ∈ D := ⟨hs.1.2, show φ (ψ s) ∈ W by rw [hφ_ψ_on_W s hs]; exact hs.1⟩
      exact ⟨ψ s, hψD, hφ_ψ_on_W s hs⟩
  · intro s hs
    exact ⟨hφ_ψ_on_W s hs, ⟨hs.1.2, show φ (ψ s) ∈ W by rw [hφ_ψ_on_W s hs]; exact hs.1⟩⟩

/-- Every smooth norm and smooth table in dimension `d ≥ 2` admits smooth outgoing charts. -/
theorem hasCharts_of_table (hd : 2 ≤ d) {F : Gauge d} (hF : SmoothNorm F)
    {Ω : Set (V d)} (hΩ : Table Ω) : HasCharts F Ω := by
  intro s hs
  obtain ⟨D, φ, _, _, _, h0, hφ0, hCh, _⟩ := exists_homeomorphic_chart hd hF hΩ hs
  exact ⟨D, φ, hCh, 0, h0, hφ0⟩

/-- Any chart `φ` near `x` with `φ x = s₀` factors through a homeomorphic chart `φ₀`
    by a local `C^∞` diffeomorphism `τ` (`φ =ᶠ[𝓝 x] φ₀ ∘ τ`). -/
theorem chart_local_diffeo (hd : 2 ≤ d) {F : Gauge d} (hF : SmoothNorm F)
    {Ω : Set (V d)} (hΩ : Table Ω) {D₁ D₂ : Set (Parameters d)}
    {φ₁ φ₂ : Parameters d → State d} (hC₁ : Chart F Ω D₁ φ₁) (hC₂ : Chart F Ω D₂ φ₂)
    {x₁ x₂ : Parameters d} (hx₁ : x₁ ∈ D₁) (hx₂ : x₂ ∈ D₂) (heq : φ₁ x₁ = φ₂ x₂) :
    ∃ τ : Parameters d → Parameters d, τ x₁ = x₂ ∧ (∀ᶠ y in 𝓝 x₁, ContDiffAt ℝ ∞ τ y) ∧
      (fderiv ℝ τ x₁).IsInvertible ∧ φ₁ =ᶠ[𝓝 x₁] φ₂ ∘ τ := by
  obtain ⟨D₀, φ₀, W₀, ψ₀, hD₀_op, h0_D₀, hφ₀0, hC₀, _, hW₀_op, hs₀_W₀, _, hψ₀_sm, hψφ₀, hφψ₀⟩ :=
    exists_homeomorphic_chart hd hF hΩ (hC₁.2.1 hx₁)
  have hfactor : ∀ (D : Set (Parameters d)) (φ : Parameters d → State d)
      (hC : Chart F Ω D φ) (x : Parameters d) (hx : x ∈ D) (hφx : φ x = φ₁ x₁),
      let σ := ψ₀ ∘ φ
      σ x = 0 ∧ (∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ σ y) ∧
        (fderiv ℝ σ x).IsInvertible ∧ φ =ᶠ[𝓝 x] φ₀ ∘ σ := by
    intro D φ hC x hx hφx
    have hcont : ContinuousAt φ x := (hC.2.2 x hx).1.continuousAt
    have hW_ev : ∀ᶠ y in 𝓝 x, y ∈ D ∧ φ y ∈ W₀ :=
      Filter.inter_mem (hC.1.mem_nhds hx) ((hcont.tendsto.mono_right (by rw [hφx])).eventually (hW₀_op.mem_nhds hs₀_W₀))
    have hσx : ψ₀ (φ x) = 0 := by rw [hφx, ← hφ₀0, hψφ₀ 0 h0_D₀]
    have hσ_sm : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ (ψ₀ ∘ φ) y := by
      filter_upwards [hW_ev] with y ⟨hyD, hyW⟩
      exact (hψ₀_sm (φ y) hyW).comp y (hC.2.2 y hyD).1
    have hφ_eq : φ =ᶠ[𝓝 x] φ₀ ∘ (ψ₀ ∘ φ) := by
      filter_upwards [hW_ev] with y ⟨hyD, hyW⟩
      exact (hφψ₀ (φ y) ⟨hyW, hC.2.1 hyD⟩).1.symm
    have hσ_inj : ∀ v, fderiv ℝ (ψ₀ ∘ φ) x v = 0 → v = 0 := by
      intro v hv
      have hd_φ₀ : DifferentiableAt ℝ φ₀ ((ψ₀ ∘ φ) x) := by
        change DifferentiableAt ℝ φ₀ (ψ₀ (φ x)); rw [hσx]
        exact (hC₀.2.2 0 h0_D₀).1.differentiableAt (by simp)
      have hd_σ : DifferentiableAt ℝ (ψ₀ ∘ φ) x := hσ_sm.self_of_nhds.differentiableAt (by simp)
      have hfd_eq : fderiv ℝ φ x = (fderiv ℝ φ₀ 0).comp (fderiv ℝ (ψ₀ ∘ φ) x) := by
        rw [hφ_eq.fderiv_eq, fderiv_comp x hd_φ₀ hd_σ]
        change (fderiv ℝ φ₀ (ψ₀ (φ x))).comp _ = _
        rw [hσx]
      apply (hC.2.2 x hx).2
      rw [hfd_eq, ContinuousLinearMap.comp_apply, hv, map_zero, map_zero]
    exact ⟨hσx, hσ_sm, Caps.invertible _ rfl hσ_inj, hφ_eq⟩
  obtain ⟨hσ₁0, hσ₁_sm, _, hφ₁_eq⟩ := hfactor D₁ φ₁ hC₁ x₁ hx₁ rfl
  obtain ⟨hσ₂0, hσ₂_sm, hσ₂_inv, hφ₂_eq⟩ := hfactor D₂ φ₂ hC₂ x₂ hx₂ heq.symm
  let σ₂_shift : Parameters d → Parameters d := fun z => (ψ₀ ∘ φ₂) (x₂ + z)
  have hshift0 : σ₂_shift 0 = 0 := by simpa [σ₂_shift] using hσ₂0
  have hshift_sm : ∀ᶠ z in 𝓝 (0 : Parameters d), ContDiffAt ℝ ∞ σ₂_shift z := by
    have hc : Continuous (fun z : Parameters d => x₂ + z) := continuous_const.add continuous_id
    filter_upwards [(hc.continuousAt.tendsto.mono_right (by simp)).eventually hσ₂_sm] with z hz
    exact hz.comp z (contDiffAt_const.add contDiffAt_id)
  have hshift_fd : fderiv ℝ σ₂_shift 0 = fderiv ℝ (ψ₀ ∘ φ₂) x₂ := by
    have hd : HasFDerivAt (ψ₀ ∘ φ₂) (fderiv ℝ (ψ₀ ∘ φ₂) x₂) (x₂ + id (0 : Parameters d)) := by
      simpa using (hσ₂_sm.self_of_nhds.differentiableAt (by simp)).hasFDerivAt
    have h1 := hd.comp (0 : Parameters d) ((hasFDerivAt_id (0 : Parameters d)).const_add x₂)
    rw [ContinuousLinearMap.comp_id] at h1
    exact h1.fderiv
  have hshift_inj : ∀ v, fderiv ℝ σ₂_shift 0 v = 0 → v = 0 := by
    rw [hshift_fd]; obtain ⟨e, he⟩ := hσ₂_inv; intro v hv; rw [← he] at hv; exact e.injective (hv.trans (map_zero e).symm)
  obtain ⟨ρ, hρ0, hρL, hρR⟩ := Caps.inverse_germ hshift0 hshift_sm rfl hshift_inj
  let τ : Parameters d → Parameters d := fun y => x₂ + ρ ((ψ₀ ∘ φ₁) y)
  have hτx₁ : τ x₁ = x₂ := by
    change x₂ + ρ ((ψ₀ ∘ φ₁) x₁) = x₂
    rw [hσ₁0, hρ0, add_zero]
  have hσ₁_tend : Tendsto (ψ₀ ∘ φ₁) (𝓝 x₁) (𝓝 0) := by
    have h := hσ₁_sm.self_of_nhds.continuousAt.tendsto
    rwa [hσ₁0] at h
  have hτ_sm_ev : ∀ᶠ y in 𝓝 x₁, ContDiffAt ℝ ∞ τ y := by
    filter_upwards [hσ₁_sm, hσ₁_tend.eventually hρR] with y hyσ hyρ
    exact contDiffAt_const.add (hyρ.1.comp y hyσ)
  have hτ_sm : ContDiffAt ℝ ∞ τ x₁ := hτ_sm_ev.self_of_nhds
  have hφ_comp : φ₁ =ᶠ[𝓝 x₁] φ₂ ∘ τ := by
    have hτ_tend : Tendsto τ (𝓝 x₁) (𝓝 x₂) := by
      simpa [hτx₁] using hτ_sm.continuousAt.tendsto
    filter_upwards [hφ₁_eq, hσ₁_tend.eventually hρR, hτ_tend.eventually hφ₂_eq] with y hy1 hyR hy2
    have h2 : (ψ₀ ∘ φ₂) (τ y) = (ψ₀ ∘ φ₁) y := hyR.2
    change φ₁ y = φ₂ (τ y)
    rw [hy1, hy2]; simp only [Function.comp_apply]; exact congrArg φ₀ h2.symm
  have hτ_inj : ∀ v, fderiv ℝ τ x₁ v = 0 → v = 0 := by
    intro v hv
    have hd_φ₂ : DifferentiableAt ℝ φ₂ x₂ := (hC₂.2.2 x₂ hx₂).1.differentiableAt (by simp)
    have hd_τ : DifferentiableAt ℝ τ x₁ := hτ_sm.differentiableAt (by simp)
    have hfd_eq : fderiv ℝ φ₁ x₁ = (fderiv ℝ φ₂ x₂).comp (fderiv ℝ τ x₁) := by
      rw [hφ_comp.fderiv_eq, fderiv_comp x₁ (by rwa [hτx₁]) hd_τ, hτx₁]
    apply (hC₁.2.2 x₁ hx₁).2
    rw [hfd_eq, ContinuousLinearMap.comp_apply, hv, map_zero, map_zero]
  exact ⟨τ, hτx₁, hτ_sm_ev, Caps.invertible _ rfl hτ_inj, hφ_comp⟩

end SectionCharts

/-! ### Part 4: Smoothness of One Billiard Step on Convex Tables -/

section SmoothBilliard

variable {d : ℕ}

/-- Smooth local billiard step near any regular transition `Step F Ω s₀ s₁` on a convex table. -/
theorem step_smooth_near {F : Gauge d} (hF : SmoothNorm F)
    {Ω : Set (V d)} (hΩ : Domain Ω) {s₀ s₁ : State d} (hstep : Step F Ω s₀ s₁) :
    ∃ B : State d → State d, (∀ᶠ s in 𝓝 s₀, ContDiffAt ℝ ∞ B s) ∧ B s₀ = s₁ ∧
      ∀ᶠ s in 𝓝 s₀, s ∈ outgoing F Ω → Step F Ω s (B s) ∧ billiard F Ω s = B s := by
  obtain ⟨hs₀_out, ⟨hfr₁, t₀, ht₀_pos, hs₁_eq, _⟩, hFs₁, ⟨g₁, hg₁, hin₁, hout₁, htan₁⟩⟩ := hstep
  -- Step 1: Solve first-hit flight time `g₁ (x + t • v) = 0` smoothly near `(s₀, t₀)`.
  let E_fl := State d × ℝ
  let Φ_fl : E_fl → E_fl := fun p => (p.1, g₁ (s₀.1 + p.1.1 + (t₀ + p.2) • (s₀.2 + p.1.2)))
  have hΦ_fl0 : Φ_fl 0 = 0 := Prod.ext rfl (by simp [Φ_fl, ← hs₁_eq, hg₁.1])
  have hΦ_fl_sm : ∀ᶠ p in 𝓝 (0 : E_fl), ContDiffAt ℝ ∞ Φ_fl p := by
    have harg : Continuous (fun p : E_fl => s₀.1 + p.1.1 + (t₀ + p.2) • (s₀.2 + p.1.2)) := by fun_prop
    have h0 : s₀.1 + (0 : E_fl).1.1 + (t₀ + (0 : E_fl).2) • (s₀.2 + (0 : E_fl).1.2) = s₁.1 := by
      simp [hs₁_eq]
    filter_upwards [(harg.continuousAt.tendsto.mono_right (by rw [h0])).eventually hg₁.2.2] with p hp
    have harg_sm : ContDiffAt ℝ ∞ (fun q : E_fl => s₀.1 + q.1.1 + (t₀ + q.2) • (s₀.2 + q.1.2)) p := by fun_prop
    exact contDiffAt_fst.prodMk (hp.1.comp p harg_sm)
  have hΦ_fl_inj : ∀ p : E_fl, fderiv ℝ Φ_fl 0 p = 0 → p = 0 := by
    intro ⟨ds, dt⟩ hp
    have hds0 : ds = 0 := by
      have hfull := (hΦ_fl_sm.self_of_nhds.differentiableAt (by simp)).hasFDerivAt
      have hfst : HasFDerivAt (fun q : E_fl => (Φ_fl q).1)
          ((ContinuousLinearMap.fst ℝ (State d) ℝ).comp (fderiv ℝ Φ_fl 0)) 0 :=
        hasFDerivAt_fst.comp 0 hfull
      have heq := hfst.unique (hasFDerivAt_fst (𝕜 := ℝ) (E := State d) (F := ℝ) (p := (0 : E_fl)))
      exact (DFunLike.congr_fun heq ⟨ds, dt⟩).symm.trans (congrArg Prod.fst hp)
    subst hds0
    have hline : HasDerivAt (fun τ : ℝ => g₁ (s₀.1 + (t₀ + τ) • s₀.2)) (fderiv ℝ g₁ s₁.1 s₀.2) 0 := by
      have h1 : HasDerivAt (fun τ : ℝ => s₀.1 + (t₀ + τ) • s₀.2) s₀.2 0 := by
        simpa using (((hasDerivAt_id' (0 : ℝ)).const_add t₀).smul_const s₀.2).const_add s₀.1
      have h2 : HasFDerivAt g₁ (fderiv ℝ g₁ s₁.1) (s₀.1 + (t₀ + (0 : ℝ)) • s₀.2) := by
        simpa [← hs₁_eq] using (hg₁.2.2.self_of_nhds.1.differentiableAt (by simp)).hasFDerivAt
      exact h2.comp_hasDerivAt 0 h1
    have hcomp : HasDerivAt (fun τ : ℝ => (Φ_fl (0, τ)).2) (fderiv ℝ g₁ s₁.1 s₀.2) 0 := by
      simpa [Φ_fl] using hline
    have hcomp2 : HasDerivAt (fun τ : ℝ => (Φ_fl (0, τ)).2) ((fderiv ℝ Φ_fl 0 (0, 1)).2) 0 := by
      have h1 : HasDerivAt (fun τ : ℝ => ((0 : State d), τ)) (0, 1) 0 :=
        (hasDerivAt_const (0 : ℝ) (0 : State d)).prodMk (hasDerivAt_id' 0)
      have h2 := (hΦ_fl_sm.self_of_nhds.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt 0 h1
      exact hasFDerivAt_snd.comp_hasDerivAt 0 h2
    have hfd_one : (fderiv ℝ Φ_fl 0 (0, 1)).2 = fderiv ℝ g₁ s₁.1 s₀.2 := hcomp2.unique hcomp
    have hsm : (fderiv ℝ Φ_fl 0 (0, dt)).2 = dt * fderiv ℝ g₁ s₁.1 s₀.2 := by
      have : ((0 : State d), dt) = dt • ((0 : State d), (1 : ℝ)) := by ext <;> simp
      rw [this, map_smul, Prod.smul_snd, smul_eq_mul, hfd_one]
    have hdt0 : dt * fderiv ℝ g₁ s₁.1 s₀.2 = 0 := by rw [← hsm, hp]; rfl
    exact Prod.ext rfl ((mul_eq_zero.mp hdt0).resolve_right hin₁.ne')
  obtain ⟨Ψ_fl, hΨ_fl0, _, hΨ_flR⟩ := Caps.inverse_germ hΦ_fl0 hΦ_fl_sm rfl hΦ_fl_inj
  let tHit : State d → ℝ := fun s => t₀ + (Ψ_fl (s - s₀, 0)).2
  let xHit : State d → V d := fun s => s.1 + tHit s • s.2
  have htHit0 : tHit s₀ = t₀ := by
    change t₀ + (Ψ_fl (s₀ - s₀, (0 : ℝ))).2 = t₀
    have h0 : (s₀ - s₀, (0 : ℝ)) = (0 : E_fl) := Prod.ext (sub_self s₀) rfl
    rw [h0, hΨ_fl0]; simp
  have hxHit0 : xHit s₀ = s₁.1 := by simp [xHit, htHit0, hs₁_eq]
  have hfl_ev : ∀ᶠ s in 𝓝 s₀, ContDiffAt ℝ ∞ tHit s ∧ ContDiffAt ℝ ∞ xHit s ∧
      0 < tHit s ∧ g₁ (xHit s) = 0 ∧ xHit s ∈ frontier Ω := by
    have hc : Continuous (fun s : State d => (s - s₀, (0 : ℝ))) :=
      (continuous_id.sub continuous_const).prodMk continuous_const
    have hc0 : (s₀ - s₀, (0 : ℝ)) = (0 : E_fl) := Prod.ext (sub_self s₀) rfl
    have hΨ_ev := (hc.continuousAt.tendsto.mono_right (by rw [hc0])).eventually hΨ_flR
    have ht_sm : ∀ᶠ s in 𝓝 s₀, ContDiffAt ℝ ∞ tHit s :=
      hΨ_ev.mono fun s hs => by
        have harg : ContDiffAt ℝ ∞ (fun q : State d => (q - s₀, (0 : ℝ))) s :=
          (contDiffAt_id.sub contDiffAt_const).prodMk contDiffAt_const
        exact contDiffAt_const.add (contDiffAt_snd.comp s (hs.1.comp s harg))
    have hx_sm : ∀ᶠ s in 𝓝 s₀, ContDiffAt ℝ ∞ xHit s :=
      ht_sm.mono fun s hs => contDiffAt_fst.add (hs.smul contDiffAt_snd)
    have ht_pos : ∀ᶠ s in 𝓝 s₀, 0 < tHit s :=
      (ht_sm.self_of_nhds.continuousAt.tendsto.mono_right (by rw [htHit0])).eventually (lt_mem_nhds ht₀_pos)
    have hx_fr : ∀ᶠ s in 𝓝 s₀, xHit s ∈ frontier Ω ↔ g₁ (xHit s) = 0 :=
      (hx_sm.self_of_nhds.continuousAt.tendsto.mono_right (by rw [hxHit0])).eventually (Defining.frontier_iff hg₁)
    filter_upwards [hΨ_ev, ht_sm, hx_sm, ht_pos, hx_fr] with s hs hts hxs htp hfr
    have h1 : (Ψ_fl (s - s₀, 0)).1 = s - s₀ := congrArg Prod.fst hs.2
    have h2 : g₁ (s₀.1 + (Ψ_fl (s - s₀, 0)).1.1 + (t₀ + (Ψ_fl (s - s₀, 0)).2) •
        (s₀.2 + (Ψ_fl (s - s₀, 0)).1.2)) = 0 := congrArg Prod.snd hs.2
    have hg0 : g₁ (xHit s) = 0 := by
      simpa [xHit, tHit, h1, add_sub_cancel] using h2
    exact ⟨hts, hxs, htp, hg0, hfr.mpr hg0⟩
  -- Step 2: Solve reflection `(F(w) - 1, momentum F w - momentum F v + σ • fderiv ℝ g₁ x) = (0, 0)`.
  have hσ₀_ex : ∃ σ₀ : ℝ, 0 < σ₀ ∧
      momentum F s₀.2 - momentum F s₁.2 = σ₀ • fderiv ℝ g₁ s₁.1 := by
    let α := momentum F s₀.2 - momentum F s₁.2
    let ν := fderiv ℝ g₁ s₁.1
    obtain ⟨u₀, hu₀⟩ : ∃ u₀, ν u₀ ≠ 0 := by
      by_contra hall; push Not at hall; exact hg₁.2.1 (ContinuousLinearMap.ext hall)
    let σ₀ := α u₀ / ν u₀
    have hα_eq : α = σ₀ • ν := by
      ext T
      have hker : ν (T - (ν T / ν u₀) • u₀) = 0 := by
        simp [map_sub, map_smul, div_mul_cancel₀ _ hu₀]
      have h0 : α (T - (ν T / ν u₀) • u₀) = 0 := sub_eq_zero.mpr (htan₁ _ hker)
      simp only [map_sub, map_smul, smul_eq_mul, sub_eq_zero] at h0
      rw [h0, smul_apply, smul_eq_mul]
      dsimp only [σ₀]; ring
    have hσ₀_pos : 0 < σ₀ := by
      have hv_ne : s₀.2 ≠ s₁.2 := by
        intro heq; rw [heq] at hin₁; linarith
      have hstrict : 0 < α s₀.2 := by
        simp only [α, sub_apply, hF.euler (unit_ne_zero hs₀_out.2.1),
          hs₀_out.2.1]
        linarith [hF.strict_support hFs₁ hs₀_out.2.1 hv_ne.symm]
      rw [hα_eq, smul_apply, smul_eq_mul] at hstrict
      exact pos_of_mul_pos_left hstrict hin₁.le
    exact ⟨σ₀, hσ₀_pos, hα_eq⟩
  obtain ⟨σ₀, hσ₀_pos, hσ₀_eq⟩ := hσ₀_ex
  let E_ref := State d × V d × ℝ
  let Y_ref := State d × (V d →L[ℝ] ℝ) × ℝ
  let Φ_ref : E_ref → Y_ref := fun p =>
    (p.1,
     momentum F (s₁.2 + p.2.1) - momentum F (s₀.2 + p.1.2) + (σ₀ + p.2.2) • fderiv ℝ g₁ (s₁.1 + p.1.1),
     F (s₁.2 + p.2.1) - 1)
  have hΦ_ref0 : Φ_ref 0 = 0 := by
    refine Prod.ext rfl (Prod.ext ?_ ?_)
    · simp only [Φ_ref, Prod.fst_zero, Prod.snd_zero, add_zero]
      have h1 : momentum F s₁.2 - momentum F s₀.2 = -(σ₀ • fderiv ℝ g₁ s₁.1) := by
        rw [← hσ₀_eq]; abel
      rw [h1, neg_add_cancel]
    · simp [Φ_ref, hFs₁]
  have hΦ_ref_sm : ∀ᶠ p in 𝓝 (0 : E_ref), ContDiffAt ℝ ∞ Φ_ref p := by
    have hne1 : s₁.2 ≠ 0 := unit_ne_zero hFs₁
    have hne0 : s₀.2 ≠ 0 := unit_ne_zero hs₀_out.2.1
    have hc1 : Continuous (fun p : E_ref => s₁.2 + p.2.1) := by fun_prop
    have hc0 : Continuous (fun p : E_ref => s₀.2 + p.1.2) := by fun_prop
    have hcx : Continuous (fun p : E_ref => s₁.1 + p.1.1) := by fun_prop
    filter_upwards [
      (hc1.continuousAt.tendsto.mono_right (by simp)).eventually (isOpen_ne.mem_nhds hne1),
      (hc0.continuousAt.tendsto.mono_right (by simp)).eventually (isOpen_ne.mem_nhds hne0),
      (hcx.continuousAt.tendsto.mono_right (by simp)).eventually hg₁.2.2] with p hp1 hp0 hpx
    have hF1 : ContDiffAt ℝ ∞ (fun q : E_ref => F (s₁.2 + q.2.1)) p :=
      (hF.2.2 _ hp1).1.comp p (by fun_prop)
    have hm1 : ContDiffAt ℝ ∞ (fun q : E_ref => momentum F (s₁.2 + q.2.1)) p :=
      ((hF.2.2 _ hp1).1.fderiv_right (by simp)).comp p (by fun_prop)
    have hm0 : ContDiffAt ℝ ∞ (fun q : E_ref => momentum F (s₀.2 + q.1.2)) p :=
      ((hF.2.2 _ hp0).1.fderiv_right (by simp)).comp p (by fun_prop)
    have hgx : ContDiffAt ℝ ∞ (fun q : E_ref => fderiv ℝ g₁ (s₁.1 + q.1.1)) p :=
      (hpx.1.fderiv_right (by simp)).comp p (by fun_prop)
    exact contDiffAt_fst.prodMk (((hm1.sub hm0).add ((contDiffAt_const.add (contDiffAt_snd.comp p contDiffAt_snd)).smul hgx)).prodMk
      (hF1.sub contDiffAt_const))
  have hdim_ref : Module.finrank ℝ E_ref = Module.finrank ℝ Y_ref := by
    simp only [E_ref, Y_ref, Module.finrank_prod, Caps.dual_dim]
  have hΦ_ref_inj : ∀ p : E_ref, fderiv ℝ Φ_ref 0 p = 0 → p = 0 := by
    intro ⟨ds, dw, dσ⟩ hp
    have hds0 : ds = 0 := by
      have hfull := (hΦ_ref_sm.self_of_nhds.differentiableAt (by simp)).hasFDerivAt
      have hfst : HasFDerivAt (fun q : E_ref => (Φ_ref q).1)
          ((ContinuousLinearMap.fst ℝ (State d) _).comp (fderiv ℝ Φ_ref 0)) 0 :=
        hasFDerivAt_fst.comp 0 hfull
      have heq := hfst.unique (hasFDerivAt_fst (𝕜 := ℝ) (E := State d) (F := V d × ℝ) (p := (0 : E_ref)))
      exact (DFunLike.congr_fun heq ⟨ds, dw, dσ⟩).symm.trans (congrArg Prod.fst hp)
    subst hds0
    let γ : ℝ → E_ref := fun τ => (0, τ • dw, τ * dσ)
    have hγ0 : γ 0 = 0 := Prod.ext rfl (Prod.ext (by simp [γ]) (by simp [γ]))
    have hγ : HasDerivAt γ (0, dw, dσ) 0 := by
      have h1 : HasDerivAt (fun _ : ℝ => (0 : State d)) 0 0 := hasDerivAt_const (0 : ℝ) (0 : State d)
      have h2 : HasDerivAt (fun τ : ℝ => τ • dw) dw 0 := by
        simpa using (hasDerivAt_id' (0 : ℝ)).smul_const dw
      have h3 : HasDerivAt (fun τ : ℝ => τ * dσ) dσ 0 := by
        simpa using (hasDerivAt_id' (0 : ℝ)).mul_const dσ
      exact h1.prodMk (h2.prodMk h3)
    have hcomp0 : HasDerivAt (Φ_ref ∘ γ) 0 0 := by
      have hfd : HasFDerivAt Φ_ref (fderiv ℝ Φ_ref 0) (γ 0) := by
        rw [hγ0]; exact (hΦ_ref_sm.self_of_nhds.differentiableAt (by simp)).hasFDerivAt
      have h1 := hfd.comp_hasDerivAt 0 hγ
      rwa [hp] at h1
    have hne1 : s₁.2 ≠ 0 := unit_ne_zero hFs₁
    have h_m : HasDerivAt (fun τ : ℝ => (Φ_ref (γ τ)).2.1)
        (fderiv ℝ (momentum F) s₁.2 dw + dσ • fderiv ℝ g₁ s₁.1) 0 := by
      have hm_fd : HasFDerivAt (momentum F) (fderiv ℝ (momentum F) s₁.2) (s₁.2 + (0 : ℝ) • dw) := by
        simpa using (hF.momentum_diff hne1).hasFDerivAt
      have h1 : HasDerivAt (fun τ : ℝ => momentum F (s₁.2 + τ • dw))
          (fderiv ℝ (momentum F) s₁.2 dw) 0 :=
        hm_fd.comp_hasDerivAt 0 (line_hasDerivAt s₁.2 dw 0)
      have h2 : HasDerivAt (fun τ : ℝ => (σ₀ + τ * dσ) • fderiv ℝ g₁ s₁.1)
          (dσ • fderiv ℝ g₁ s₁.1) 0 := by
        simpa using (((hasDerivAt_id' (0 : ℝ)).mul_const dσ).const_add σ₀).smul_const (fderiv ℝ g₁ s₁.1)
      have h3 := (h1.fun_sub (hasDerivAt_const (0 : ℝ) (momentum F s₀.2))).fun_add h2
      simpa [Φ_ref, γ] using h3
    have h_F : HasDerivAt (fun τ : ℝ => (Φ_ref (γ τ)).2.2) (momentum F s₁.2 dw) 0 := by
      have hF_fd : HasFDerivAt (F : V d → ℝ) (momentum F s₁.2) (s₁.2 + (0 : ℝ) • dw) := by
        simpa [momentum] using (hF.diff hne1).hasFDerivAt
      have h1 : HasDerivAt (fun τ : ℝ => F (s₁.2 + τ • dw) - 1) (momentum F s₁.2 dw) 0 := by
        simpa using (hF_fd.comp_hasDerivAt 0 (line_hasDerivAt s₁.2 dw 0)).sub_const 1
      simpa [Φ_ref, γ] using h1
    have heq_m : fderiv ℝ (momentum F) s₁.2 dw + dσ • fderiv ℝ g₁ s₁.1 = 0 := by
      let proj1 : Y_ref →L[ℝ] (V d →L[ℝ] ℝ) :=
        (ContinuousLinearMap.fst ℝ (V d →L[ℝ] ℝ) ℝ).comp (ContinuousLinearMap.snd ℝ (State d) _)
      simpa [proj1] using h_m.unique (proj1.hasFDerivAt.comp_hasDerivAt 0 hcomp0)
    have heq_F : momentum F s₁.2 dw = 0 := by
      let proj2 : Y_ref →L[ℝ] ℝ :=
        (ContinuousLinearMap.snd ℝ (V d →L[ℝ] ℝ) ℝ).comp (ContinuousLinearMap.snd ℝ (State d) _)
      simpa [proj2] using h_F.unique (proj2.hasFDerivAt.comp_hasDerivAt 0 hcomp0)
    have hdσ0 : dσ = 0 := by
      have hval := DFunLike.congr_fun heq_m s₁.2
      simp only [add_apply, smul_apply, smul_eq_mul,
        zero_apply, Assembly.momentum_radial hF hne1, zero_add] at hval
      exact (mul_eq_zero.mp hval).resolve_right hout₁.ne
    have hdw0 : dw = 0 := by
      rw [hdσ0, zero_smul, add_zero] at heq_m
      by_contra hdw_ne
      have hpos := (hF.2.2 s₁.2 hne1).2 dw hdw_ne
      rw [energy_hessian (hF.2.2 s₁.2 hne1).1] at hpos
      have h1 : fderiv ℝ F s₁.2 dw = 0 := heq_F
      have h2 : hessianDiag F s₁.2 dw = 0 := DFunLike.congr_fun heq_m dw
      rw [h1, h2] at hpos
      norm_num at hpos
    exact Prod.ext rfl (Prod.ext hdw0 hdσ0)
  obtain ⟨Ψ_ref, hΨ_ref0, _, hΨ_refR⟩ := Caps.inverse_germ hΦ_ref0 hΦ_ref_sm hdim_ref hΦ_ref_inj
  let wRef : State d → V d := fun p => s₁.2 + (Ψ_ref (p - (s₁.1, s₀.2), 0, 0)).2.1
  let B : State d → State d := fun s => (xHit s, wRef (xHit s, s.2))
  have hB0 : B s₀ = s₁ := by
    apply Prod.ext hxHit0
    change s₁.2 + (Ψ_ref ((xHit s₀, s₀.2) - (s₁.1, s₀.2), (0 : V d →L[ℝ] ℝ), (0 : ℝ))).2.1 = s₁.2
    have h0 : ((xHit s₀, s₀.2) - (s₁.1, s₀.2), (0 : V d →L[ℝ] ℝ), (0 : ℝ)) = (0 : Y_ref) := by
      rw [hxHit0, sub_self]; rfl
    rw [h0, hΨ_ref0]; simp
  have hwRef_ev : ∀ᶠ p in 𝓝 (s₁.1, s₀.2), ContDiffAt ℝ ∞ wRef p ∧
      F (wRef p) = 1 ∧ ∃ σ : ℝ,
        momentum F (wRef p) - momentum F p.2 + σ • fderiv ℝ g₁ p.1 = 0 := by
    have hc : Continuous (fun p : State d => (p - (s₁.1, s₀.2), (0 : V d →L[ℝ] ℝ), (0 : ℝ))) :=
      (continuous_id.sub continuous_const).prodMk (continuous_const.prodMk continuous_const)
    have hc0 : ((s₁.1, s₀.2) - (s₁.1, s₀.2), (0 : V d →L[ℝ] ℝ), (0 : ℝ)) = (0 : Y_ref) :=
      Prod.ext (sub_self _) (Prod.ext rfl rfl)
    filter_upwards [(hc.continuousAt.tendsto.mono_right (by rw [hc0])).eventually hΨ_refR] with p hp
    have h1 : (Ψ_ref (p - (s₁.1, s₀.2), 0, 0)).1 = p - (s₁.1, s₀.2) := congrArg Prod.fst hp.2
    have h2 := congrArg (fun y : Y_ref => y.2.1) hp.2
    have h3 := congrArg (fun y : Y_ref => y.2.2) hp.2
    have hw_sm : ContDiffAt ℝ ∞ wRef p := by
      have harg : ContDiffAt ℝ ∞ (fun q : State d => (q - (s₁.1, s₀.2), (0 : V d →L[ℝ] ℝ), (0 : ℝ))) p :=
        (contDiffAt_id.sub contDiffAt_const).prodMk (contDiffAt_const.prodMk contDiffAt_const)
      exact contDiffAt_const.add (contDiffAt_fst.comp p (contDiffAt_snd.comp p (hp.1.comp p harg)))
    refine ⟨hw_sm, ?_, σ₀ + (Ψ_ref (p - (s₁.1, s₀.2), 0, 0)).2.2, ?_⟩
    · have h3' : F (wRef p) - 1 = 0 := by simpa [Φ_ref, wRef] using h3
      linarith
    · simpa [Φ_ref, wRef, h1, add_sub_cancel] using h2
  have hpair_cont : ContinuousAt (fun s : State d => (xHit s, s.2)) s₀ :=
    hfl_ev.self_of_nhds.2.1.continuousAt.prodMk continuousAt_snd
  have hB_sm_ev : ∀ᶠ s in 𝓝 s₀, ContDiffAt ℝ ∞ B s := by
    filter_upwards [hfl_ev, (hpair_cont.tendsto.mono_right (by rw [hxHit0])).eventually hwRef_ev]
      with s hsfl hsw
    exact hsfl.2.1.prodMk (hsw.1.comp (f := fun t : State d => (xHit t, t.2)) s (hsfl.2.1.prodMk contDiffAt_snd))
  have hB_sm : ContDiffAt ℝ ∞ B s₀ := hB_sm_ev.self_of_nhds
  refine ⟨B, hB_sm_ev, hB0, ?_⟩
  have hdef_ev : ∀ᶠ x in 𝓝 s₁.1, fderiv ℝ g₁ x ≠ 0 ∧
      ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ g₁ y ∧ (y ∈ Ω ↔ g₁ y < 0) := by
    have hne : ∀ᶠ x in 𝓝 s₁.1, fderiv ℝ g₁ x ≠ 0 :=
      (hg₁.2.2.self_of_nhds.1.fderiv_right (by simp : (1 : WithTop ℕ∞) + 1 ≤ ∞)).continuousAt.eventually
        (isOpen_ne.mem_nhds hg₁.2.1)
    exact hne.and (eventually_eventually_nhds.mpr hg₁.2.2)
  have hin_ev : ∀ᶠ s in 𝓝 s₀, 0 < fderiv ℝ g₁ (xHit s) s.2 := by
    have hfd_cont : ContinuousAt (fderiv ℝ g₁) (xHit s₀) := by
      rw [hxHit0]; exact (hg₁.2.2.self_of_nhds.1.fderiv_right (by simp : (1 : WithTop ℕ∞) + 1 ≤ ∞)).continuousAt
    have hc : ContinuousAt (fun s : State d => fderiv ℝ g₁ (xHit s) s.2) s₀ :=
      (hfd_cont.comp hfl_ev.self_of_nhds.2.1.continuousAt).clm_apply continuousAt_snd
    exact hc.eventually (lt_mem_nhds (show (0 : ℝ) < fderiv ℝ g₁ (xHit s₀) s₀.2 by rwa [hxHit0]))
  have hout_ev : ∀ᶠ s in 𝓝 s₀, fderiv ℝ g₁ (xHit s) (B s).2 < 0 := by
    have hfd_cont : ContinuousAt (fderiv ℝ g₁) (xHit s₀) := by
      rw [hxHit0]; exact (hg₁.2.2.self_of_nhds.1.fderiv_right (by simp : (1 : WithTop ℕ∞) + 1 ≤ ∞)).continuousAt
    have hc : ContinuousAt (fun s : State d => fderiv ℝ g₁ (xHit s) (B s).2) s₀ :=
      (hfd_cont.comp hfl_ev.self_of_nhds.2.1.continuousAt).clm_apply
        (continuousAt_snd.comp hB_sm.continuousAt)
    exact hc.eventually (gt_mem_nhds (show fderiv ℝ g₁ (xHit s₀) (B s₀).2 < 0 by rw [hxHit0, hB0]; exact hout₁))
  filter_upwards [hfl_ev, (hpair_cont.tendsto.mono_right (by rw [hxHit0])).eventually hwRef_ev,
    (hfl_ev.self_of_nhds.2.1.continuousAt.tendsto.mono_right (by rw [hxHit0])).eventually hdef_ev,
    hin_ev, hout_ev] with s ⟨_, _, htp, hgx, hfrx⟩ ⟨_, hFw, σ, hσ_eq⟩ ⟨hne_g, hdef_g⟩ hsin hsout hs_out
  obtain ⟨g₀, hg₀, hgin₀⟩ := hs_out.2.2
  have hflight : FirstFlight Ω s.1 s.2 (xHit s) :=
    convex_firstFlight hΩ.1.2.2.1 hΩ.2 hg₀ hgin₀ htp hfrx
  have hdef_x : Defining Ω (xHit s) g₁ := ⟨hgx, hne_g, hdef_g⟩
  have hrefl : Reflects F Ω (xHit s) s.2 (B s).2 := by
    refine ⟨g₁, hdef_x, hsin, hsout, fun T hT => ?_⟩
    have hval := DFunLike.congr_fun hσ_eq T
    simp only [add_apply, sub_apply,
      smul_apply, smul_eq_mul, zero_apply, hT,
      mul_zero, add_zero, sub_eq_zero] at hval
    exact hval.symm
  have hst : Step F Ω s (B s) := ⟨hs_out, hflight, hFw, hrefl⟩
  refine ⟨hst, ?_⟩
  unfold billiard
  have hex : ∃ u, Step F Ω s u := ⟨B s, hst⟩
  rw [dite_eq_left hex]
  exact Step.unique hF hΩ.1.2.2.1 hex.choose_spec hst

/-- Smoothness of the `k`-th iterate `(billiard F Ω)^[k]` near any regular orbit of length `q ≥ k`. -/
theorem iterate_billiard_smooth_near {F : Gauge d} (hF : SmoothNorm F)
    {Ω : Set (V d)} (hΩ : Domain Ω) {s₀ : State d} {q : ℕ}
    (hreg : RegularOrbit F Ω q s₀) :
    ∀ k ≤ q, ∃ Bk : State d → State d, (∀ᶠ s in 𝓝 s₀, ContDiffAt ℝ ∞ Bk s) ∧
      Bk s₀ = (billiard F Ω)^[k] s₀ ∧
      ∀ᶠ s in 𝓝 s₀, s ∈ outgoing F Ω →
        (billiard F Ω)^[k] s = Bk s ∧ (billiard F Ω)^[k] s ∈ outgoing F Ω := by
  intro k hk
  induction k with
  | zero =>
    refine ⟨id, Filter.Eventually.of_forall fun _ => contDiffAt_id, rfl,
      Filter.Eventually.of_forall fun s hs => ⟨rfl, hs⟩⟩
  | succ j ih =>
    obtain ⟨Bj, hBj_sm, hBj0, hBj_ev⟩ := ih (Nat.le_of_succ_le hk)
    have hstep_j : Step F Ω ((billiard F Ω)^[j] s₀) ((billiard F Ω)^[j + 1] s₀) := by
      obtain ⟨u, hu, hunique⟩ := hreg.2.2.2 j (Nat.lt_of_succ_le hk)
      have hbu : billiard F Ω ((billiard F Ω)^[j] s₀) = u := by
        classical
        have hex : ∃ w, Step F Ω ((billiard F Ω)^[j] s₀) w := ⟨u, hu⟩
        change (if h : ∃ w, Step F Ω ((billiard F Ω)^[j] s₀) w then h.choose else _) = u
        rw [dite_eq_left hex]
        exact hunique hex.choose hex.choose_spec
      rw [Function.iterate_succ_apply', hbu]
      exact hu
    obtain ⟨B1, hB1_sm, hB10, hB1_ev⟩ := step_smooth_near hF hΩ hstep_j
    have hBj_tend : Tendsto Bj (𝓝 s₀) (𝓝 ((billiard F Ω)^[j] s₀)) :=
      hBj_sm.self_of_nhds.continuousAt.tendsto.mono_right (by rw [hBj0])
    have hcomp_sm : ∀ᶠ s in 𝓝 s₀, ContDiffAt ℝ ∞ (B1 ∘ Bj) s := by
      filter_upwards [hBj_sm, hBj_tend.eventually hB1_sm] with s hsj hs1
      exact hs1.comp s hsj
    refine ⟨B1 ∘ Bj, hcomp_sm, by simp [hBj0, hB10], ?_⟩
    filter_upwards [hBj_ev, hBj_tend.eventually hB1_ev] with s hsj hs1 hs_out
    obtain ⟨heqj, houtj⟩ := hsj hs_out
    have hBj_out : Bj s ∈ outgoing F Ω := by rwa [← heqj]
    obtain ⟨hst1, hbill1⟩ := hs1 hBj_out
    have hout_next : B1 (Bj s) ∈ outgoing F Ω :=
      let ⟨g, hg, _, hout, _⟩ := hst1.2.2.2
      ⟨hst1.2.1.1, hst1.2.2.1, g, hg, hout⟩
    rw [Function.iterate_succ_apply', heqj, hbill1]
    exact ⟨rfl, hout_next⟩

/-- At any periodic triangle `s ∈ triangles F Ω`, `defect F Ω φ` is `C^∞` on a neighborhood of `x`. -/
theorem defect_smooth_near {F : Gauge d} (hF : SmoothNorm F)
    {Ω : Set (V d)} (hΩ : Domain Ω) {s : State d} (hs : s ∈ triangles F Ω)
    {D : Set (Parameters d)} {φ : Parameters d → State d} (hC : Chart F Ω D φ)
    {x : Parameters d} (hx : x ∈ D) (hφx : φ x = s) :
    ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ (defect F Ω φ) y := by
  obtain ⟨B3, hB3_sm, _, hB3_ev⟩ := iterate_billiard_smooth_near hF hΩ hs 3 le_rfl
  have hcont : ContinuousAt φ x := (hC.2.2 x hx).1.continuousAt
  have hφ_tend : Tendsto φ (𝓝 x) (𝓝 s) := hcont.tendsto.mono_right (by rw [hφx])
  have heq : defect F Ω φ =ᶠ[𝓝 x] fun y => B3 (φ y) - φ y := by
    filter_upwards [hC.1.mem_nhds hx, hφ_tend.eventually hB3_ev] with y hyD hyB
    unfold defect
    rw [(hyB (hC.2.1 hyD)).1]
  filter_upwards [hC.1.mem_nhds hx, hφ_tend.eventually hB3_sm, eventually_eventually_nhds.mpr heq]
    with y hyD hyB3 hyeq
  exact ((hyB3.comp y (hC.2.2 y hyD).1).sub (hC.2.2 y hyD).1).congr_of_eventuallyEq hyeq

theorem defect_smooth_at {F : Gauge d} (hF : SmoothNorm F)
    {Ω : Set (V d)} (hΩ : Domain Ω) {s : State d} (hs : s ∈ triangles F Ω)
    {D : Set (Parameters d)} {φ : Parameters d → State d} (hC : Chart F Ω D φ)
    {x : Parameters d} (hx : x ∈ D) (hφx : φ x = s) :
    ContDiffAt ℝ ∞ (defect F Ω φ) x :=
  (defect_smooth_near hF hΩ hs hC hx hφx).self_of_nhds

/-- Chart-invariance of `OrderLE`: it suffices to prove nonvanishing through order `r`
    in ONE chart `(D₀, φ₀)` containing `s`. -/
theorem orderLE_of_one_chart (hd : 2 ≤ d) {F : Gauge d} (hF : SmoothNorm F)
    {Ω : Set (V d)} (hΩ : Domain Ω) {s : State d} (hs : s ∈ triangles F Ω) {r : ℕ}
    {D₀ : Set (Parameters d)} {φ₀ : Parameters d → State d} (hC₀ : Chart F Ω D₀ φ₀)
    {x₀ : Parameters d} (hx₀ : x₀ ∈ D₀) (hφ₀x : φ₀ x₀ = s)
    (hnz : ¬ VanishThrough (defect F Ω φ₀) x₀ r) :
    OrderLE F Ω s r := by
  intro D φ hC x hx hφx
  have hsm := defect_smooth_at hF hΩ hs hC hx hφx
  refine ⟨hsm, ?_⟩
  obtain ⟨τ, hτx, hτ_sm_ev, _, hφ_eq⟩ :=
    chart_local_diffeo hd hF hΩ.1 hC₀ hC hx₀ hx (hφ₀x.trans hφx.symm)
  by_contra hall
  push Not at hall
  have hvan_φ : VanishThrough (defect F Ω φ) x r := by
    intro j hj
    cases j with
    | zero =>
      refine (iteratedFDeriv_zero_eq_zero_iff _ x).mpr ?_
      unfold defect; rw [hφx, hs.2.1, sub_self]
    | succ k => exact hall (k + 1) (Nat.succ_pos k) hj
  have hdef_eq : defect F Ω φ₀ =ᶠ[𝓝 x₀] defect F Ω φ ∘ τ := by
    filter_upwards [hφ_eq] with y hy
    simp [defect, hy]
  have hvan_comp : VanishThrough (defect F Ω φ ∘ τ) x₀ r :=
    VanishThrough.comp (by rwa [hτx]) hτ_sm_ev.self_of_nhds (by rwa [hτx])
  exact hnz (hvan_comp.congr hdef_eq.symm)

end SmoothBilliard

/-! ### Part 5: Finite-Order Nullity (`OrderLE` -> `Hypersurfaces`, `CollisionNull`, `NoInterior`) -/

section FiniteOrderNullity

variable {d : ℕ}

/-- A smooth scalar function with nowhere-vanishing gradient on an open set `D ⊆ Parameters d`
    has a zero set of Lebesgue measure zero. -/
theorem regular_zero_set_null (hd : 2 ≤ d) {D : Set (Parameters d)} {g : Parameters d → ℝ}
    (hD : IsOpen D) (hg : ∀ x ∈ D, ContDiffAt ℝ ∞ g x ∧ fderiv ℝ g x ≠ 0) :
    volume {x ∈ D | g x = 0} = 0 := by
  have hpos_dim : 0 < 2 * (d - 1) := by omega
  have hlocal : ∀ x ∈ {y ∈ D | g y = 0}, ∃ U, IsOpen U ∧ x ∈ U ∧
      volume (U ∩ {y ∈ D | g y = 0}) = 0 := by
    rintro x ⟨hxD, hgx⟩
    obtain ⟨hgx_sm, hgx_ne⟩ := hg x hxD
    obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin (2 * (d - 1)), fderiv ℝ g x (Pi.single i₀ 1) ≠ 0 := by
      by_contra hall; push Not at hall
      apply hgx_ne; ext v
      have hv : v = ∑ i : Fin (2 * (d - 1)), v i • Pi.single i (1 : ℝ) := by
        ext j; simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hv]
      simp [map_sum, map_smul, hall]
    let Φ : Parameters d → Parameters d := fun z => Function.update z i₀ (g (x + z))
    have hΦ0 : Φ 0 = 0 := by
      ext j; by_cases hj : j = i₀ <;> simp [Φ, hj, hgx]
    have hΦ_sm : ∀ᶠ z in 𝓝 (0 : Parameters d), ContDiffAt ℝ ∞ Φ z := by
      have hc : Continuous (fun z : Parameters d => x + z) := continuous_const.add continuous_id
      filter_upwards [(hc.continuousAt.tendsto.mono_right (by simp)).eventually (hD.mem_nhds hxD)] with z hz
      rw [contDiffAt_pi]; intro j
      by_cases hj : j = i₀
      · subst hj
        have : (fun w => Φ w j) = fun w => g (x + w) := funext fun w => by simp [Φ]
        rw [this]; exact (hg _ hz).1.comp z (contDiffAt_const.add contDiffAt_id)
      · have : (fun w => Φ w j) = fun w => w j := funext fun w => by simp [Φ, hj]
        rw [this]
        exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (2 * (d - 1)) => ℝ) j).contDiff.contDiffAt
    have hΦ_inj : ∀ v : Parameters d, fderiv ℝ Φ 0 v = 0 → v = 0 := by
      intro v hv
      have hfd_j (j : Fin (2 * (d - 1))) :
          fderiv ℝ Φ 0 v j = if j = i₀ then fderiv ℝ g x v else v j := by
        have hcomp := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (2 * (d - 1)) => ℝ) j).hasFDerivAt.comp 0
          (hΦ_sm.self_of_nhds.differentiableAt (by simp)).hasFDerivAt
        by_cases hj : j = i₀
        · subst hj
          have h1 : (fun w => Φ w j) = fun w => g (x + w) := funext fun w => by simp [Φ]
          have hg_at : HasFDerivAt g (fderiv ℝ g x) (x + id (0 : Parameters d)) := by
            simpa using (hgx_sm.differentiableAt (by simp)).hasFDerivAt
          have h2 : HasFDerivAt (fun w => Φ w j) (fderiv ℝ g x) 0 := by
            rw [h1]
            have h3 := hg_at.comp 0 ((hasFDerivAt_id (0 : Parameters d)).const_add x)
            rw [ContinuousLinearMap.comp_id] at h3
            exact h3
          simpa using DFunLike.congr_fun (hcomp.unique h2) v
        · have h1 : (fun w => Φ w j) = fun w => w j := funext fun w => by simp [Φ, hj]
          have h2 : HasFDerivAt (fun w => Φ w j) (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (2 * (d - 1)) => ℝ) j) 0 := by
            rw [h1]; exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (2 * (d - 1)) => ℝ) j).hasFDerivAt
          simpa [hj] using DFunLike.congr_fun (hcomp.unique h2) v
      have hv_ne : ∀ j, j ≠ i₀ → v j = 0 := fun j hj => by
        have := congrArg (fun f : Parameters d => f j) hv
        rw [hfd_j j, ite_eq_right hj] at this; exact this
      have hv_eq : v = v i₀ • Pi.single i₀ (1 : ℝ) := by
        ext j; by_cases hj : j = i₀
        · subst hj; simp
        · simp [hj, hv_ne j hj]
      have hvi : fderiv ℝ g x v = 0 := by
        have := congrArg (fun f : Parameters d => f i₀) hv
        rwa [hfd_j i₀, ite_eq_left rfl] at this
      rw [hv_eq, map_smul, smul_eq_mul] at hvi
      have hvi0 : v i₀ = 0 := (mul_eq_zero.mp hvi).resolve_right hi₀
      rw [hv_eq, hvi0, zero_smul]
    obtain ⟨Ψ, hΨ0, hΨL, hΨR⟩ := Caps.inverse_germ hΦ0 hΦ_sm rfl hΦ_inj
    obtain ⟨r₁, hr₁, hballR⟩ := Metric.eventually_nhds_iff.mp hΨR
    have hΦ_cont : ContinuousAt Φ 0 := hΦ_sm.self_of_nhds.continuousAt
    have hU_ev : ∀ᶠ z in 𝓝 (0 : Parameters d), Ψ (Φ z) = z ∧ Φ z ∈ Metric.ball 0 r₁ :=
      hΨL.and ((hΦ_cont.tendsto.mono_right (by rw [hΦ0])).eventually (Metric.ball_mem_nhds 0 hr₁))
    obtain ⟨r₂, hr₂, hballL⟩ := Metric.eventually_nhds_iff.mp hU_ev
    let U : Set (Parameters d) := (fun y => y - x) ⁻¹' Metric.ball 0 r₂
    have hU_open : IsOpen U := Metric.isOpen_ball.preimage (continuous_id.sub continuous_const)
    have hxU : x ∈ U := by simp [U, hr₂]
    refine ⟨U, hU_open, hxU, ?_⟩
    let H : Submodule ℝ (Parameters d) := LinearMap.ker (LinearMap.proj i₀)
    have hH_ne : H ≠ ⊤ := by
      intro htop
      have hmem : (Pi.single i₀ (1 : ℝ) : Parameters d) ∈ H := htop.symm ▸ Submodule.mem_top
      simp [H] at hmem
    have hH_null : volume (H : Set (Parameters d)) = 0 :=
      MeasureTheory.Measure.addHaar_submodule volume H hH_ne
    let S : Set (Parameters d) := (H : Set (Parameters d)) ∩ Metric.ball 0 r₁
    have hS_null : volume S = 0 := measure_mono_null Set.inter_subset_left hH_null
    have hdiff_on : DifferentiableOn ℝ (fun w => x + Ψ w) S := fun w hw =>
      ((hballR hw.2).1.differentiableAt (by simp)).const_add x |>.differentiableWithinAt
    have himg_null : volume ((fun w => x + Ψ w) '' S) = 0 :=
      MeasureTheory.addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume hdiff_on hS_null
    refine measure_mono_null ?_ himg_null
    rintro y ⟨hyU, -, hgy⟩
    have hz := hballL hyU
    refine ⟨Φ (y - x), ⟨?_, hz.2⟩, ?_⟩
    · show Φ (y - x) i₀ = 0
      simp [Φ, add_sub_cancel, hgy]
    · dsimp only
      have hz1 : Ψ (Φ (y - x)) = y - x := hz.1
      rw [hz1, add_sub_cancel]
  choose U hU_op hxU hU_null using hlocal
  let ι := {y : Parameters d // y ∈ {z ∈ D | g z = 0}}
  obtain ⟨T, hT_cnt, hT_eq⟩ := TopologicalSpace.isOpen_iUnion_countable (fun i : ι => U i.1 i.2) (fun i => hU_op i.1 i.2)
  have hsub : {y ∈ D | g y = 0} ⊆ ⋃ i ∈ T, U i.1 i.2 ∩ {y ∈ D | g y = 0} := by
    intro y hy
    have hmem : y ∈ ⋃ i : ι, U i.1 i.2 := Set.mem_iUnion.mpr ⟨⟨y, hy⟩, hxU y hy⟩
    rw [← hT_eq] at hmem
    obtain ⟨i, hiT, hyi⟩ := Set.mem_iUnion₂.mp hmem
    exact Set.mem_iUnion₂.mpr ⟨i, hiT, hyi, hy⟩
  refine measure_mono_null hsub ?_
  exact measure_biUnion_null_iff hT_cnt |>.mpr fun i _ => hU_null i.1 i.2

/-- `Hypersurfaces` implies `CollisionNull` in every chart. -/
theorem collisionNull_of_hypersurfaces (hd : 2 ≤ d) {F : Gauge d} (hF : SmoothNorm F)
    {Ω : Set (V d)} (hΩ : Table Ω) {U : Set (State d)}
    (hH : Hypersurfaces F Ω U) : CollisionNull F Ω U := by
  obtain ⟨Dn, φn, gn, hng, hU_sub⟩ := hH
  intro D φ hC
  have hsub : D ∩ φ ⁻¹' U ⊆ ⋃ n : ℕ, D ∩ φ ⁻¹' (φn n '' {y ∈ Dn n | gn n y = 0}) := by
    rintro x ⟨hxD, hxU⟩
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp (hU_sub hxU)
    exact Set.mem_iUnion.mpr ⟨n, hxD, hn⟩
  refine measure_mono_null hsub (measure_iUnion_null fun n => ?_)
  let S := D ∩ φ ⁻¹' (φn n '' {y ∈ Dn n | gn n y = 0})
  have hlocal : ∀ x ∈ S, ∃ B, IsOpen B ∧ x ∈ B ∧ volume (B ∩ S) = 0 := by
    rintro x ⟨hxD, y, ⟨hyDn, hgy⟩, hφ_eq⟩
    obtain ⟨hCn, _, hgn_reg⟩ := hng n
    obtain ⟨τ, hτx, hτ_sm_ev, hτ_inv, hφ_τ⟩ :=
      chart_local_diffeo hd hF hΩ hC hCn hxD hyDn hφ_eq.symm
    have hτ_sm : ContDiffAt ℝ ∞ τ x := hτ_sm_ev.self_of_nhds
    have hgn_y : ContDiffAt ℝ ∞ (gn n) (τ x) := by rw [hτx]; exact (hgn_reg y hyDn).1
    have hgτ_sm : ContDiffAt ℝ ∞ (gn n ∘ τ) x := hgn_y.comp x hτ_sm
    have hgτ_ne : fderiv ℝ (gn n ∘ τ) x ≠ 0 := by
      rw [fderiv_comp x (hgn_y.differentiableAt (by simp)) (hτ_sm.differentiableAt (by simp)), hτx]
      obtain ⟨e, he⟩ := hτ_inv
      rw [← he]
      intro hzero
      apply (hgn_reg y hyDn).2
      ext v
      have := DFunLike.congr_fun hzero (e.symm v)
      simpa using this
    have hopen_ev : ∀ᶠ z in 𝓝 x, z ∈ D ∧ τ z ∈ Dn n ∧ ContDiffAt ℝ ∞ (gn n ∘ τ) z ∧
        fderiv ℝ (gn n ∘ τ) z ≠ 0 ∧ φ z = φn n (τ z) := by
      have hτ_cont : ContinuousAt τ x := hτ_sm.continuousAt
      have hne_ev : ∀ᶠ z in 𝓝 x, fderiv ℝ (gn n ∘ τ) z ≠ 0 :=
        (hgτ_sm.fderiv_right (by simp : (1 : WithTop ℕ∞) + 1 ≤ ∞)).continuousAt.eventually
          (isOpen_ne.mem_nhds hgτ_ne)
      filter_upwards [hC.1.mem_nhds hxD,
        (hτ_cont.tendsto.mono_right (by rw [hτx])).eventually (hCn.1.mem_nhds hyDn),
        hτ_sm_ev, hne_ev, hφ_τ] with z h1 h2 h3 h4 h5
      exact ⟨h1, h2, (hgn_reg (τ z) h2).1.comp z h3, h4, h5⟩
    obtain ⟨B, hB_sub, hB_op, hxB⟩ := mem_nhds_iff.mp hopen_ev
    refine ⟨B, hB_op, hxB, ?_⟩
    have hnull := regular_zero_set_null hd hB_op (fun z hz => ⟨(hB_sub hz).2.2.1, (hB_sub hz).2.2.2.1⟩)
    refine measure_mono_null ?_ hnull
    rintro z ⟨hzB, -, w, ⟨hwDn, hgw⟩, hφw⟩
    refine ⟨hzB, ?_⟩
    have hτz_Dn : τ z ∈ Dn n := (hB_sub hzB).2.1
    have hφz_eq : φn n (τ z) = φn n w := (hB_sub hzB).2.2.2.2.symm.trans hφw.symm
    have hτz_eq : τ z = w := (hng n).2.1 hτz_Dn hwDn hφz_eq
    show gn n (τ z) = 0
    rw [hτz_eq]; exact hgw
  choose B hB_op hxB hB_null using hlocal
  let ι := {x : Parameters d // x ∈ S}
  obtain ⟨T, hT_cnt, hT_eq⟩ := TopologicalSpace.isOpen_iUnion_countable (fun i : ι => B i.1 i.2) (fun i => hB_op i.1 i.2)
  have hcov : S ⊆ ⋃ i ∈ T, B i.1 i.2 ∩ S := by
    intro x hx
    have hmem : x ∈ ⋃ i : ι, B i.1 i.2 := Set.mem_iUnion.mpr ⟨⟨x, hx⟩, hxB x hx⟩
    rw [← hT_eq] at hmem
    obtain ⟨i, hiT, hxi⟩ := Set.mem_iUnion₂.mp hmem
    exact Set.mem_iUnion₂.mpr ⟨i, hiT, hxi, hx⟩
  exact measure_mono_null hcov (measure_biUnion_null_iff hT_cnt |>.mpr fun i _ => hB_null i.1 i.2)

/-- `CollisionNull` + `HasCharts` implies `NoInterior`. -/
theorem noInterior_of_collisionNull {F : Gauge d} {Ω : Set (V d)} {U : Set (State d)}
    (hCh : HasCharts F Ω) (hNull : CollisionNull F Ω U) : NoInterior F Ω U := by
  intro W hW hsub
  by_contra hne
  obtain ⟨s, hsW, hsOut⟩ := Set.nonempty_iff_ne_empty.mpr hne
  obtain ⟨D, φ, hC, x, hxD, rfl⟩ := hCh s hsOut
  have hcont : ContinuousOn φ D := fun z hz => (hC.2.2 z hz).1.continuousAt.continuousWithinAt
  have hopen : IsOpen (D ∩ φ ⁻¹' W) := hcont.isOpen_inter_preimage hC.1 hW
  have hpos : 0 < volume (D ∩ φ ⁻¹' W) := hopen.measure_pos volume ⟨x, hxD, hsW⟩
  have hle : D ∩ φ ⁻¹' W ⊆ D ∩ φ ⁻¹' U := fun z ⟨hzD, hzW⟩ => ⟨hzD, hsub ⟨hzW, hC.2.1 hzD⟩⟩
  have hzero : volume (D ∩ φ ⁻¹' W) = 0 := measure_mono_null hle (hNull D φ hC)
  exact hpos.ne' hzero

/-- Every bounded open nonempty table in `V d` has a nonempty outgoing section and hence a dummy regular chart. -/
theorem exists_dummy_hypersurface (hd : 2 ≤ d) {F : Gauge d} (hF : SmoothNorm F)
    {Ω : Set (V d)} (hΩ : Table Ω) :
    ∃ (D : Set (Parameters d)) (φ : Parameters d → State d) (g : Parameters d → ℝ),
      Chart F Ω D φ ∧ InjOn φ D ∧ ∀ x ∈ D, ContDiffAt ℝ ∞ g x ∧ fderiv ℝ g x ≠ 0 := by
  have hΩ_ne : Ω.Nonempty := hΩ.2.1.nonempty
  obtain ⟨x₀, hx₀⟩ := hΩ_ne
  obtain ⟨R, hR⟩ := hΩ.1.subset_ball x₀
  have hfr_ne : (frontier Ω).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hcl : IsClosed Ω := closure_subset_iff_isClosed.mp fun y hy => by
      by_contra hyΩ
      have hmem : y ∈ frontier Ω := ⟨hy, fun hi => hyΩ (interior_subset hi)⟩
      rw [hemp] at hmem; exact hmem
    have hclopen : IsClopen Ω := ⟨hcl, hΩ.2.2.1⟩
    have huniv : Ω = Set.univ := (isClopen_iff.mp hclopen).resolve_left (Set.nonempty_iff_ne_empty.mp ⟨x₀, hx₀⟩)
    have hmem : x₀ + (max R 1 + 1) • sectionAxis hd ∈ Metric.ball x₀ R := hR (huniv.symm ▸ mem_univ _)
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, sectionAxis_norm hd, mul_one,
      Real.norm_eq_abs, abs_of_pos (by positivity)] at hmem
    linarith [le_max_left R 1]
  obtain ⟨x, hx_fr⟩ := hfr_ne
  obtain ⟨g₀, hg₀⟩ := hΩ.2.2.2 x hx_fr
  obtain ⟨v₀, hv₀⟩ : ∃ v₀, fderiv ℝ g₀ x v₀ < 0 := by
    obtain ⟨w, hw⟩ : ∃ w, fderiv ℝ g₀ x w ≠ 0 := by
      by_contra hall; push Not at hall; exact hg₀.2.1 (ContinuousLinearMap.ext hall)
    rcases lt_or_gt_of_ne hw with hlt | hgt
    · exact ⟨w, hlt⟩
    · exact ⟨-w, by rw [map_neg]; linarith⟩
  have hv₀_ne : v₀ ≠ 0 := fun h0 => by rw [h0, map_zero] at hv₀; exact lt_irrefl _ hv₀
  have hs_out : (x, normalized F v₀) ∈ outgoing F Ω := by
    refine ⟨hx_fr, hF.unit hv₀_ne, g₀, hg₀, ?_⟩
    rw [normalized, map_smul, smul_eq_mul]
    exact mul_neg_of_pos_of_neg (inv_pos.mpr (hF.pos hv₀_ne)) hv₀
  obtain ⟨D, φ, _, _, _, _, _, hC, hInj, _⟩ := exists_homeomorphic_chart hd hF hΩ hs_out
  let i₀ : Fin (2 * (d - 1)) := ⟨0, by omega⟩
  let g : Parameters d → ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (2 * (d - 1)) => ℝ) i₀
  refine ⟨D, φ, g, hC, hInj, fun z _ => ⟨(ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (2 * (d - 1)) => ℝ) i₀).contDiff.contDiffAt, ?_⟩⟩
  rw [(ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (2 * (d - 1)) => ℝ) i₀).fderiv]
  intro h0
  have := DFunLike.congr_fun h0 (Pi.single i₀ (1 : ℝ))
  simp at this

theorem RegularOrbit.mem_outgoing {F : Gauge d} {Ω : Set (V d)} {q : ℕ} {s : State d}
    (hreg : RegularOrbit F Ω q s) : s ∈ outgoing F Ω := by
  obtain ⟨u, hu, _⟩ := hreg.2.2.2 0 hreg.1
  exact hu.1

/-- One chart suffices for both the upper and lower bounds on the order. -/
theorem exactOrder_of_one_chart (hd : 2 ≤ d) {F : Gauge d} (hF : SmoothNorm F)
    {Ω : Set (V d)} (hΩ : Domain Ω) {s : State d} (hs : s ∈ triangles F Ω)
    {D : Set (Parameters d)} {φ : Parameters d → State d} (hC : Chart F Ω D φ)
    {x : Parameters d} (hx : x ∈ D) (hφ : φ x = s) {k : ℕ}
    (hvan : VanishThrough (defect F Ω φ) x k)
    (hne : iteratedFDeriv ℝ (k + 1) (defect F Ω φ) x ≠ 0) :
    ExactOrder F Ω s (k + 1) := by
  refine ⟨⟨D, φ, hC, x, hx, hφ⟩, orderLE_of_one_chart hd hF hΩ hs hC hx hφ
    (fun h => hne (h _ le_rfl)), ?_⟩
  intro D' ψ hC' y hy hψ j hj
  obtain ⟨τ, hτ, hsm, _, heq⟩ :=
    chart_local_diffeo hd hF hΩ.1 hC' hC hy hx (hψ.trans hφ.symm)
  have hcomp : defect F Ω ψ =ᶠ[𝓝 y] defect F Ω φ ∘ τ :=
    heq.mono fun z hz => by simp [defect, hz]
  have hdiff := defect_smooth_at hF hΩ hs hC hx hφ
  have h : VanishThrough (defect F Ω φ ∘ τ) y k :=
    VanishThrough.comp (by rwa [hτ]) hsm.self_of_nhds (by rwa [hτ])
  exact (h.congr hcomp.symm) j (Nat.le_of_lt_succ hj)

theorem ExactOrder.nonzero {F : Gauge d} {Ω : Set (V d)} {s : State d} {k : ℕ}
    (ho : ExactOrder F Ω s k) {D : Set (Parameters d)} {φ : Parameters d → State d}
    (hC : Chart F Ω D φ) {x : Parameters d} (hx : x ∈ D) (hφ : φ x = s) :
    iteratedFDeriv ℝ k (defect F Ω φ) x ≠ 0 := by
  obtain ⟨j, _, hj, hne⟩ := (ho.2.1 D φ hC x hx hφ).2
  exact (lt_or_eq_of_le hj).elim (fun h => (hne (ho.2.2 D φ hC x hx hφ j h)).elim)
    (fun h => h ▸ hne)

/-- The first nonzero derivative in any chart gives the intrinsic order. -/
theorem OrderLE.exists_exact (hd : 2 ≤ d) {F : Gauge d} (hF : SmoothNorm F)
    {Ω : Set (V d)} (hΩ : Domain Ω) {s : State d} (hs : s ∈ triangles F Ω)
    {r : ℕ} (ho : OrderLE F Ω s r) : ∃ k < r, ExactOrder F Ω s (k + 1) := by
  classical
  obtain ⟨D, φ, hC, x, hx, hφ⟩ := hasCharts_of_table hd hF hΩ.1 s (RegularOrbit.mem_outgoing hs)
  obtain ⟨j, _, hj, hne⟩ := (ho D φ hC x hx hφ).2
  have hex : ∃ i, iteratedFDeriv ℝ i (defect F Ω φ) x ≠ 0 := ⟨j, hne⟩
  have hle : Nat.find hex ≤ j := Nat.find_min' hex hne
  have hmin := Nat.find_spec hex
  cases he : Nat.find hex with
  | zero =>
    rw [he] at hmin
    exact (hmin ((iteratedFDeriv_zero_eq_zero_iff _ x).mpr
      (by unfold defect; rw [hφ, hs.2.1, sub_self]))).elim
  | succ k =>
    refine ⟨k, by omega, exactOrder_of_one_chart hd hF hΩ hs hC hx hφ ?_ (he ▸ hmin)⟩
    intro i hi
    exact not_not.mp (Nat.find_min hex (by omega : i < Nat.find hex))

/-- The order may vary without any common upper bound on the set being covered. -/
theorem hypersurfaces_of_finite_order (hd : 2 ≤ d) {F : Gauge d} (hF : SmoothNorm F)
    {Ω : Set (V d)} (hΩ : Domain Ω) {U : Set (State d)} (hU : U ⊆ triangles F Ω)
    (hord : ∀ s ∈ U, ∃ r, OrderLE F Ω s r) : Hypersurfaces F Ω U := by
  obtain ⟨D_dum, φ_dum, g_dum, hC_dum, hInj_dum, hg_dum⟩ := exists_dummy_hypersurface hd hF hΩ.1
  let exactAt (k : ℕ) (s : State d) : Prop := s ∈ triangles F Ω ∧ ExactOrder F Ω s k
  have hcover_stratum : ∀ k : ℕ,
      ∃ (Dn : ℕ → Set (Parameters d)) (φn : ℕ → Parameters d → State d) (gn : ℕ → Parameters d → ℝ),
        (∀ n, Chart F Ω (Dn n) (φn n) ∧ InjOn (φn n) (Dn n) ∧
          ∀ x ∈ Dn n, ContDiffAt ℝ ∞ (gn n) x ∧ fderiv ℝ (gn n) x ≠ 0) ∧
        {s | exactAt (k + 1) s} ⊆ ⋃ n, φn n '' {x ∈ Dn n | gn n x = 0} := by
    intro k
    have hlocal : ∀ s : {s // exactAt (k + 1) s},
        ∃ (D : Set (Parameters d)) (φ : Parameters d → State d) (g : Parameters d → ℝ) (W : Set (State d)),
          IsOpen W ∧ s.1 ∈ W ∧ Chart F Ω D φ ∧ InjOn φ D ∧
          (∀ x ∈ D, ContDiffAt ℝ ∞ g x ∧ fderiv ℝ g x ≠ 0) ∧
          W ∩ {t | exactAt (k + 1) t} ⊆ φ '' {x ∈ D | g x = 0} := by
      rintro ⟨s, hs_tri, horder⟩
      obtain ⟨D₀, φ₀, W₀, ψ₀, hD₀_op, h0_D₀, hφ₀0, hC₀, hφ₀_inj, hW₀_op, hsW₀, _, hψ₀_sm, hψφ₀, hφψ₀⟩ :=
        exists_homeomorphic_chart hd hF hΩ.1 (RegularOrbit.mem_outgoing hs_tri)
      have hsm₀_ev : ∀ᶠ x in 𝓝 (0 : Parameters d), ContDiffAt ℝ ∞ (defect F Ω φ₀) x :=
        defect_smooth_near hF hΩ hs_tri hC₀ h0_D₀ hφ₀0
      have hsm₀ := hsm₀_ev.self_of_nhds
      have hne₀ := ExactOrder.nonzero horder hC₀ h0_D₀ hφ₀0
      obtain ⟨m_vec, hm_ne⟩ : ∃ m_vec : Fin (k + 1) → Parameters d,
          iteratedFDeriv ℝ (k + 1) (defect F Ω φ₀) 0 m_vec ≠ 0 := by
        by_contra hall; push Not at hall; exact hne₀ (ContinuousMultilinearMap.ext hall)
      obtain ⟨α, hα_ne⟩ : ∃ α : State d →L[ℝ] ℝ,
          α (iteratedFDeriv ℝ (k + 1) (defect F Ω φ₀) 0 m_vec) ≠ 0 := by
        by_contra hall; push Not at hall; apply hm_ne
        have h1 : (iteratedFDeriv ℝ (k + 1) (defect F Ω φ₀) 0 m_vec).1 = 0 := by
          ext j
          have := hall ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) j).comp
            ((WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).toContinuousLinearMap.comp (ContinuousLinearMap.fst ℝ (V d) (V d))))
          simpa using this
        have h2 : (iteratedFDeriv ℝ (k + 1) (defect F Ω φ₀) 0 m_vec).2 = 0 := by
          ext j
          have := hall ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) j).comp
            ((WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).toContinuousLinearMap.comp (ContinuousLinearMap.snd ℝ (V d) (V d))))
          simpa using this
        exact Prod.ext h1 h2
      let evalTail : ContinuousMultilinearMap ℝ (fun _ : Fin k => Parameters d) (State d) →L[ℝ] ℝ :=
        α.comp (ContinuousMultilinearMap.apply ℝ (fun _ : Fin k => Parameters d) (State d) (Fin.tail m_vec))
      let g : Parameters d → ℝ := fun x => evalTail (iteratedFDeriv ℝ k (defect F Ω φ₀) x)
      have hg_sm_ev : ∀ᶠ x in 𝓝 (0 : Parameters d), ContDiffAt ℝ ∞ g x :=
        hsm₀_ev.mono fun x hx => evalTail.contDiff.contDiffAt.comp x (hx.iteratedFDeriv_right (by simp))
      have hg_sm : ContDiffAt ℝ ∞ g 0 := hg_sm_ev.self_of_nhds
      have hg_ne0 : fderiv ℝ g 0 ≠ 0 := by
        intro hzero
        have hfd : fderiv ℝ g 0 (m_vec 0) = α (iteratedFDeriv ℝ (k + 1) (defect F Ω φ₀) 0 m_vec) := by
          have hd1 : DifferentiableAt ℝ (iteratedFDeriv ℝ k (defect F Ω φ₀)) 0 :=
            (hsm₀.iteratedFDeriv_right (m := 1) (by simp)).differentiableAt one_ne_zero
          have hcomp := evalTail.hasFDerivAt.comp 0 hd1.hasFDerivAt
          have hval := DFunLike.congr_fun hcomp.fderiv (m_vec 0)
          simp only [ContinuousLinearMap.comp_apply, evalTail, ContinuousMultilinearMap.apply_apply] at hval
          exact hval.trans (by rw [iteratedFDeriv_succ_apply_left])
        rw [hzero, zero_apply] at hfd
        exact hα_ne hfd.symm
      have hopen_ev : ∀ᶠ x in 𝓝 (0 : Parameters d), x ∈ D₀ ∧ ContDiffAt ℝ ∞ g x ∧ fderiv ℝ g x ≠ 0 := by
        have hne_ev : ∀ᶠ x in 𝓝 (0 : Parameters d), fderiv ℝ g x ≠ 0 :=
          (hg_sm.fderiv_right (by simp : (1 : WithTop ℕ∞) + 1 ≤ ∞)).continuousAt.eventually
            (isOpen_ne.mem_nhds hg_ne0)
        exact Filter.inter_mem (hD₀_op.mem_nhds h0_D₀) (hg_sm_ev.and hne_ev)
      obtain ⟨D', hD'_sub, hD'_op, h0_D'⟩ := mem_nhds_iff.mp hopen_ev
      have hψ_cont : ContinuousOn ψ₀ W₀ := fun t ht => (hψ₀_sm t ht).continuousAt.continuousWithinAt
      let W' : Set (State d) := W₀ ∩ ψ₀ ⁻¹' D'
      have hW'_op : IsOpen W' := hψ_cont.isOpen_inter_preimage hW₀_op hD'_op
      have hs_W' : s ∈ W' := ⟨hsW₀, show ψ₀ s ∈ D' by rw [← hφ₀0, hψφ₀ 0 h0_D₀]; exact h0_D'⟩
      have hD'_sub0 : D' ⊆ D₀ := fun x hx => (hD'_sub hx).1
      have hC' : Chart F Ω D' φ₀ :=
        ⟨hD'_op, hC₀.2.1.mono_left hD'_sub0, fun x hx => hC₀.2.2 x (hD'_sub0 hx)⟩
      refine ⟨D', φ₀, g, W', hW'_op, hs_W', hC', hφ₀_inj.mono hD'_sub0,
        fun x hx => (hD'_sub hx).2, ?_⟩
      rintro t ⟨⟨htW₀, htD'⟩, ht_tri, horder_t⟩
      have ht_out : t ∈ outgoing F Ω := RegularOrbit.mem_outgoing ht_tri
      have hφ_eq : φ₀ (ψ₀ t) = t := (hφψ₀ t ⟨htW₀, ht_out⟩).1
      refine ⟨ψ₀ t, ⟨htD', ?_⟩, hφ_eq⟩
      have hvan_k := horder_t.2.2 D' φ₀ hC' (ψ₀ t) htD' hφ_eq k (Nat.lt_succ_self k)
      show evalTail (iteratedFDeriv ℝ k (defect F Ω φ₀) (ψ₀ t)) = 0
      rw [hvan_k, map_zero]
    choose Dloc φloc gloc Wloc hWloc_op hsWloc hCloc hInjloc hgloc hsubloc using hlocal
    let ι := {s : State d // exactAt (k + 1) s}
    obtain ⟨T, hT_cnt, hT_eq⟩ := TopologicalSpace.isOpen_iUnion_countable Wloc hWloc_op
    by_cases hTne : T.Nonempty
    · obtain ⟨f, hf⟩ := hT_cnt.exists_eq_range hTne
      refine ⟨fun n => Dloc (f n), fun n => φloc (f n), fun n => gloc (f n),
        fun n => ⟨hCloc (f n), hInjloc (f n), hgloc (f n)⟩, ?_⟩
      intro t ht
      have hmem : t ∈ ⋃ i : ι, Wloc i := Set.mem_iUnion.mpr ⟨⟨t, ht⟩, hsWloc ⟨t, ht⟩⟩
      rw [← hT_eq, hf] at hmem
      obtain ⟨i, ⟨n, rfl⟩, hti⟩ := Set.mem_iUnion₂.mp hmem
      exact Set.mem_iUnion.mpr ⟨n, hsubloc (f n) ⟨hti, ht⟩⟩
    · rw [Set.not_nonempty_iff_eq_empty] at hTne
      refine ⟨fun _ => D_dum, fun _ => φ_dum, fun _ => g_dum,
        fun _ => ⟨hC_dum, hInj_dum, hg_dum⟩, ?_⟩
      intro t ht
      have hmem : t ∈ ⋃ i : ι, Wloc i := Set.mem_iUnion.mpr ⟨⟨t, ht⟩, hsWloc ⟨t, ht⟩⟩
      rw [← hT_eq, hTne] at hmem
      simp at hmem
  choose Ds φs gs hgs hcovs using hcover_stratum
  refine ⟨fun n => Ds n.unpair.1 n.unpair.2, fun n => φs n.unpair.1 n.unpair.2,
    fun n => gs n.unpair.1 n.unpair.2, fun n => hgs _ _, ?_⟩
  intro s hs
  obtain ⟨r, hr⟩ := hord s hs
  obtain ⟨k, _, hk⟩ := OrderLE.exists_exact hd hF hΩ (hU hs) hr
  obtain ⟨m, hm⟩ := Set.mem_iUnion.mp (hcovs k ⟨hU hs, hk⟩)
  exact Set.mem_iUnion.mpr ⟨Nat.pair k m, by simpa only [Nat.unpair_pair] using hm⟩

/-- The finite-order obstruction for triangles with a uniform bound. -/
theorem obstruction_of_orderLE (hd : 2 ≤ d) {F : Gauge d} (hF : SmoothNorm F)
    {Ω : Set (V d)} (hΩ : Domain Ω) {r : ℕ}
    (hord : ∀ s ∈ triangles F Ω, OrderLE F Ω s r) :
    HasCharts F Ω ∧ (∀ s ∈ triangles F Ω, OrderLE F Ω s r) ∧
      Hypersurfaces F Ω (triangles F Ω) ∧ CollisionNull F Ω (triangles F Ω) ∧
      NoInterior F Ω (triangles F Ω) := by
  have hCh := hasCharts_of_table hd hF hΩ.1
  have hHyp := hypersurfaces_of_finite_order hd hF hΩ (Subset.refl (triangles F Ω))
    (fun s hs => ⟨r, hord s hs⟩)
  have hNull : CollisionNull F Ω (triangles F Ω) := collisionNull_of_hypersurfaces hd hF hΩ.1 hHyp
  exact ⟨hCh, hord, hHyp, hNull, noInterior_of_collisionNull hCh hNull⟩

end FiniteOrderNullity

end MinkowskiBilliard.V3

