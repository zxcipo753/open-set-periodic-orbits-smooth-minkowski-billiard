module

public import MinkowskiBilliardLean.V4.AnalyticGluing
public import MinkowskiBilliardLean.V3.AlgebraicSpec
public import MinkowskiBilliardLean.V3.SectionCharts
public import Mathlib.Analysis.Convex.Gauge
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

/-! Bipolar radial gauges of smooth positively curved convex tables, real-analytic
parameterizations of algebraic patches, and extraction of local real-analytic radial gauge
germs from analytic maps matching a smooth boundary to infinite order. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function Metric
open scoped ContDiff
namespace MinkowskiBilliard.V4

open V3

section Bipolar

variable {d : ℕ}

/-- Two bounded open convex sets with the same support function are equal. -/
theorem eq_of_support_eq {Ω₁ Ω₂ : Set (V d)} (h₁ : Domain Ω₁) (h₂ : Domain Ω₂)
    (hsup : ∀ v : V d, support Ω₁ v = support Ω₂ v) : Ω₁ = Ω₂ := by
  have hcl_sub (A B : Set (V d)) (hA : Domain A) (hB : Domain B)
      (hle : ∀ v : V d, support A v ≤ support B v) : closure A ⊆ closure B := by
    intro x hx
    by_contra hnot
    obtain ⟨L, s, hB_lt, hx_gt⟩ := geometric_hahn_banach_closed_point hB.2.closure isClosed_closure hnot
    let v : V d := (InnerProductSpace.toDual ℝ (V d)).symm L
    have hvL (y : V d) : inner ℝ v y = L y := by
      simp [v, InnerProductSpace.toDual_symm_apply]
    obtain ⟨y, hy, hmax⟩ := Polar.max_exists hB (Polar.pull (ContinuousLinearEquiv.refl ℝ (V d)) v)
    have hsupB : support B v = inner ℝ v y :=
      IsGreatest.csSup_eq ⟨⟨y, hy, rfl⟩, by rintro _ ⟨z, hz, rfl⟩; exact hmax z hz⟩
    have hsupA : inner ℝ v x ≤ support A v := by
      obtain ⟨z, hz, hmaxA⟩ := Polar.max_exists hA (Polar.pull (ContinuousLinearEquiv.refl ℝ (V d)) v)
      have heq : support A v = inner ℝ v z :=
        IsGreatest.csSup_eq ⟨⟨z, hz, rfl⟩, by rintro _ ⟨w, hw, rfl⟩; exact hmaxA w hw⟩
      rw [heq]; exact hmaxA x hx
    have h1 : inner ℝ v y < s := by rw [hvL]; exact hB_lt y hy
    have h2 : s < inner ℝ v x := by rw [hvL]; exact hx_gt
    linarith [hle v]
  have hcl : closure Ω₁ = closure Ω₂ :=
    Subset.antisymm (hcl_sub Ω₁ Ω₂ h₁ h₂ fun v => (hsup v).le)
      (hcl_sub Ω₂ Ω₁ h₂ h₁ fun v => (hsup v).ge)
  have hint (A : Set (V d)) (hA : Domain A) : interior (closure A) = A := by
    apply Subset.antisymm _ (interior_maximal subset_closure hA.1.2.2.1)
    intro x hx
    obtain ⟨o, ho⟩ := hA.1.2.1.nonempty
    by_cases hxo : x = o
    · rwa [hxo]
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds hx)
    obtain ⟨δ, hδ, hball_o⟩ := Metric.mem_nhds_iff.mp (hA.1.2.2.1.mem_nhds ho)
    let t : ℝ := r / (2 * ‖x - o‖)
    have ht_pos : 0 < t := div_pos hr (mul_pos two_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hxo)))
    let y : V d := x + t • (x - o)
    have hy_mem : y ∈ closure A := interior_subset (hball (by
      rw [mem_ball, dist_eq_norm]
      have : y - x = t • (x - o) := by simp [y]
      rw [this, norm_smul, Real.norm_of_nonneg ht_pos.le]
      dsimp [t]
      have hne : ‖x - o‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hxo)
      field_simp [hne]; linarith))
    obtain ⟨y', hy'A, hy'dist⟩ := Metric.mem_closure_iff.mp hy_mem (t * δ) (mul_pos ht_pos hδ)
    let o' : V d := o + t⁻¹ • (y - y')
    have ho'A : o' ∈ A := hball_o (by
      rw [mem_ball, dist_eq_norm]
      have : o' - o = t⁻¹ • (y - y') := by simp [o']
      rw [this, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ht_pos.le)]
      have h1 : ‖y - y'‖ < t * δ := by simpa [dist_eq_norm] using hy'dist
      calc t⁻¹ * ‖y - y'‖ < t⁻¹ * (t * δ) := mul_lt_mul_of_pos_left h1 (inv_pos.mpr ht_pos)
        _ = δ := by field_simp [ht_pos.ne'])
    have hx_combo : (t / (1 + t)) • o' + (1 / (1 + t)) • y' = x := by
      have h1 : (1 : ℝ) + t ≠ 0 := by linarith
      ext i
      simp only [o', y, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
      field_simp [h1, ht_pos.ne']
      ring
    rw [← hx_combo]
    exact hA.2 ho'A hy'A (div_nonneg ht_pos.le (by linarith)) (div_nonneg zero_le_one (by linarith))
      (by field_simp [show (1 : ℝ) + t ≠ 0 by linarith]; ring)
  rw [← hint Ω₁ h₁, ← hint Ω₂ h₂, hcl]

/-- Every smooth bounded positively curved convex table `Ω` with interior point `o ∈ Ω`
is the open unit ball `StrongGauge.body μ o = {x | μ (x - o) < 1}` of a `StrongGauge μ`. -/
theorem strongGauge_of_domain (hd : 2 ≤ d) {Ω : Set (V d)} (hΩ : Domain Ω) (hp : Positive Ω)
    {o : V d} (ho : o ∈ Ω) :
    ∃ μ : V d → ℝ, StrongGauge μ ∧ StrongGauge.body μ o = Ω := by
  let f := centered Ω o
  have hf : StrongGauge f := Polar.strong_centered hΩ hp ho
  let μ := StrongGauge.dual f
  have hμ : StrongGauge μ := hf.strong_dual hd
  refine ⟨μ, hμ, eq_of_support_eq (hμ.body_domain hd o) hΩ fun v => ?_⟩
  rw [hf.realizes hd o v, Polar.support_translate hΩ o v]

end Bipolar

section AlgebraicChart

variable {d : ℕ}

/-- Real multivariate polynomials are real-analytic (`ContDiff ℝ ω`) on `V d`. -/
theorem mvPolynomial_contDiff_omega (p : MvPolynomial (Fin d) ℝ) :
    ContDiff ℝ ω (fun x : V d => MvPolynomial.eval (fun i => x i) p) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    simpa only [MvPolynomial.eval_C] using (contDiff_const (c := a) : ContDiff ℝ ω fun _ : V d => a)
  | add p q hp hq =>
    simpa only [MvPolynomial.eval_add] using hp.add hq
  | mul_X p i hp =>
    have hX : ContDiff ℝ ω (fun x : V d => x i) :=
      (EuclideanSpace.proj i : V d →L[ℝ] ℝ).contDiff
    simpa only [MvPolynomial.eval_mul, MvPolynomial.eval_X] using hp.mul hX

/-- The partial derivative of `eval · p` in basis direction `e_i` equals `eval · (pderiv i p)`. -/
theorem mvPolynomial_fderiv_single (p : MvPolynomial (Fin d) ℝ) (x : V d) (i : Fin d) :
    fderiv ℝ (fun y : V d => MvPolynomial.eval (fun j => y j) p) x (EuclideanSpace.single i 1) =
      MvPolynomial.eval (fun j => x j) (MvPolynomial.pderiv i p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
    have hdp := ((mvPolynomial_contDiff_omega p).differentiable (by simp) x).hasFDerivAt
    have hdq := ((mvPolynomial_contDiff_omega q).differentiable (by simp) x).hasFDerivAt
    have hadd : fderiv ℝ (fun y : V d => MvPolynomial.eval (fun j => y j) (p + q)) x =
        fderiv ℝ (fun y : V d => MvPolynomial.eval (fun j => y j) p) x +
        fderiv ℝ (fun y : V d => MvPolynomial.eval (fun j => y j) q) x := by
      simpa only [MvPolynomial.eval_add] using (hdp.fun_add hdq).fderiv
    rw [hadd, add_apply, hp, hq, map_add, MvPolynomial.eval_add]
  | mul_X p k hp =>
    have hdp := ((mvPolynomial_contDiff_omega p).differentiable (by simp) x).hasFDerivAt
    have hdk : HasFDerivAt (fun y : V d => y k) (EuclideanSpace.proj k : V d →L[ℝ] ℝ) x :=
      (EuclideanSpace.proj k : V d →L[ℝ] ℝ).hasFDerivAt
    have hmul : fderiv ℝ (fun y : V d => MvPolynomial.eval (fun j => y j) (p * MvPolynomial.X k)) x =
        MvPolynomial.eval (fun j => x j) p • (EuclideanSpace.proj k : V d →L[ℝ] ℝ) +
        x k • fderiv ℝ (fun y : V d => MvPolynomial.eval (fun j => y j) p) x := by
      simpa only [MvPolynomial.eval_mul, MvPolynomial.eval_X] using (hdp.fun_mul hdk).fderiv
    rw [hmul, add_apply, smul_apply,
      smul_apply, smul_eq_mul, smul_eq_mul, hp,
      MvPolynomial.pderiv_mul, MvPolynomial.eval_add, MvPolynomial.eval_mul, MvPolynomial.eval_mul,
      MvPolynomial.eval_X, MvPolynomial.pderiv_X]
    by_cases hik : i = k
    · subst hik
      simp [EuclideanSpace.proj, EuclideanSpace.single]; ring
    · have hne : k ≠ i := Ne.symm hik
      simp [EuclideanSpace.proj, EuclideanSpace.single, hne]; ring

/-- Real-analytic local graph chart for an `algebraicPatch A` around any `x₀ ∈ A`. -/
theorem algebraicPatch_analytic_chart (hd : 2 ≤ d) {A : Set (V d)} (ha : algebraicPatch A)
    {x₀ : V d} (hx₀ : x₀ ∈ A) :
    ∃ (γ : (Fin (d - 1) → ℝ) → V d) (pr : V d →L[ℝ] (Fin (d - 1) → ℝ)),
      γ 0 = x₀ ∧ ContDiffAt ℝ ω γ 0 ∧ Injective (fderiv ℝ γ 0) ∧
      (∀ᶠ u in 𝓝 (0 : Fin (d - 1) → ℝ), γ u ∈ A ∧ pr (γ u - x₀) = u) ∧
      (∀ᶠ y in 𝓝 x₀, y ∈ A → γ (pr (y - x₀)) = y) := by
  obtain ⟨_, p, W, hWo, _, hA_eq, hreg⟩ := ha
  obtain ⟨i₀, hi₀⟩ := hreg x₀ hx₀
  have hx₀W : x₀ ∈ W := (hA_eq ▸ hx₀).1
  have hp0 : MvPolynomial.eval (fun j => x₀ j) p = 0 := (hA_eq ▸ hx₀).2
  let e : Fin (d - 1) ↪ Fin d :=
    (Fin.succAboveEmb (Fin.cast (by omega : d = d - 1 + 1) i₀)).trans
      (Fin.castOrderIso (by omega : d - 1 + 1 = d)).toOrderEmbedding.toEmbedding
  let pr : V d →L[ℝ] (Fin (d - 1) → ℝ) :=
    ContinuousLinearMap.pi fun k => (EuclideanSpace.proj (e k) : V d →L[ℝ] ℝ)
  let Pfun : V d → ℝ := fun y => MvPolynomial.eval (fun j => y j) p
  let Φ : V d → (Fin (d - 1) → ℝ) × ℝ := fun y => (pr (y - x₀), Pfun y)
  have hΦ_om : ContDiffAt ℝ ω Φ x₀ :=
    (pr.contDiff.comp (contDiff_id.sub contDiff_const)).contDiffAt.prodMk
      (mvPolynomial_contDiff_omega p).contDiffAt
  have hΦ0 : Φ x₀ = (0, 0) := by simp [Φ, Pfun, hp0]
  have hΦ_inj : Injective (fderiv ℝ Φ x₀) := by
    have hfd : fderiv ℝ Φ x₀ = pr.prod (fderiv ℝ Pfun x₀) := by
      have h2 := ((pr.hasFDerivAt.comp x₀ ((hasFDerivAt_id x₀).sub_const x₀)).prodMk
        ((mvPolynomial_contDiff_omega p).differentiable (by simp) x₀).hasFDerivAt).fderiv
      simpa [Φ] using h2
    change Injective (fderiv ℝ Φ x₀).toLinearMap
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    have hv' : (pr v, fderiv ℝ Pfun x₀ v) = (0, 0) := by
      change (pr.prod (fderiv ℝ Pfun x₀)) v = 0
      rw [← hfd]; exact hv
    have hprv : ∀ k : Fin (d - 1), v (e k) = 0 := fun k => congrFun (congrArg Prod.fst hv') k
    have hv_eq : v = v i₀ • EuclideanSpace.single i₀ 1 := by
      ext j
      by_cases hj : j = i₀
      · subst hj; simp [EuclideanSpace.single]
      · have hne' : j ≠ i₀ := hj
        have hsingle : (EuclideanSpace.single i₀ (1 : ℝ)) j = 0 := by
          simp [EuclideanSpace.single, hne']
        simp only [PiLp.smul_apply, smul_eq_mul, hsingle, mul_zero]
        have hj' : Fin.cast (by omega : d = d - 1 + 1) j ≠ Fin.cast (by omega : d = d - 1 + 1) i₀ :=
          fun h => hj (Fin.ext (by simpa using congrArg Fin.val h))
        obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq hj'
        have hek : e k = j := by dsimp [e]; rw [hk]; simp
        rw [← hek]; exact hprv k
    have hdpv : fderiv ℝ Pfun x₀ v = 0 := congrArg Prod.snd hv'
    rw [hv_eq, map_smul, smul_eq_mul, mvPolynomial_fderiv_single p x₀ i₀] at hdpv
    have hvi0 : v i₀ = 0 := (mul_eq_zero.mp hdpv).resolve_right hi₀
    rw [hv_eq, hvi0, zero_smul]
  have hfin : Module.finrank ℝ (V d) = Module.finrank ℝ ((Fin (d - 1) → ℝ) × ℝ) := by
    rw [Module.finrank_prod, Module.finrank_pi, Module.finrank_self,
      finrank_euclideanSpace_fin, Fintype.card_fin]; omega
  have hΦ_surj : Surjective (fderiv ℝ Φ x₀) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mp hΦ_inj
  let eL : V d ≃L[ℝ] (Fin (d - 1) → ℝ) × ℝ :=
    ContinuousLinearEquiv.ofBijective (fderiv ℝ Φ x₀)
      (LinearMap.ker_eq_bot.mpr hΦ_inj) (LinearMap.range_eq_top.mpr hΦ_surj)
  have hfd_eq : HasFDerivAt Φ (eL : V d →L[ℝ] (Fin (d - 1) → ℝ) × ℝ) x₀ := by
    have : (eL : V d →L[ℝ] (Fin (d - 1) → ℝ) × ℝ) = fderiv ℝ Φ x₀ := by
      ext v <;> rfl
    rw [this]
    exact (hΦ_om.differentiableAt (by simp)).hasFDerivAt
  let Ψ := hΦ_om.localInverse hfd_eq (by simp)
  have hΨ_om : ContDiffAt ℝ ω Ψ (0, 0) := by
    rw [← hΦ0]; exact hΦ_om.to_localInverse hfd_eq (by simp)
  have hΨ0 : Ψ (0, 0) = x₀ := by
    rw [← hΦ0]; exact hΦ_om.localInverse_apply_image hfd_eq (by simp)
  have hstrict := hΦ_om.hasStrictFDerivAt' hfd_eq (by simp)
  have hRL : ∀ᶠ z in 𝓝 ((0 : Fin (d - 1) → ℝ), (0 : ℝ)), Φ (Ψ z) = z := by
    rw [← hΦ0]; exact hstrict.eventually_right_inverse
  have hLR : ∀ᶠ y in 𝓝 x₀, Ψ (Φ y) = y := hstrict.eventually_left_inverse
  let γ : (Fin (d - 1) → ℝ) → V d := fun u => Ψ (u, 0)
  have hγ_om : ContDiffAt ℝ ω γ 0 :=
    hΨ_om.comp (0 : Fin (d - 1) → ℝ) (contDiffAt_id.prodMk contDiffAt_const)
  have hγ0 : γ 0 = x₀ := hΨ0
  have hγ_pair : ∀ᶠ u in 𝓝 (0 : Fin (d - 1) → ℝ), Φ (γ u) = (u, 0) :=
    ((continuous_id.prodMk continuous_const).tendsto (0 : Fin (d - 1) → ℝ)).eventually hRL
  have hγ_cont : ContinuousAt γ 0 := hγ_om.continuousAt
  refine ⟨γ, pr, hγ0, hγ_om, ?_, ?_, ?_⟩
  · have hcomp : (fun u => pr (γ u - x₀)) =ᶠ[𝓝 (0 : Fin (d - 1) → ℝ)] id :=
      hγ_pair.mono fun u hu => congrArg Prod.fst hu
    have hfd_comp := ((pr.hasFDerivAt (x := γ 0 - x₀)).comp (0 : Fin (d - 1) → ℝ)
      ((hγ_om.differentiableAt (by simp)).hasFDerivAt.sub_const x₀)).unique
        ((hasFDerivAt_id (0 : Fin (d - 1) → ℝ)).congr_of_eventuallyEq hcomp)
    intro u₁ u₂ heq
    have h1 := congrArg (fun T => T u₁) hfd_comp
    have h2 := congrArg (fun T => T u₂) hfd_comp
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h1 h2
    rw [← h1, ← h2, heq]
  · filter_upwards [hγ_pair, hγ_cont.eventually (hWo.mem_nhds (hγ0 ▸ hx₀W))] with u hu hW
    exact ⟨hA_eq.symm ▸ ⟨hW, congrArg Prod.snd hu⟩, congrArg Prod.fst hu⟩
  · filter_upwards [hLR] with y hy hyA
    have hp_y : Pfun y = 0 := (hA_eq ▸ hyA).2
    have hΦy : Φ y = (pr (y - x₀), 0) := Prod.ext rfl hp_y
    change Ψ (pr (y - x₀), 0) = y
    rwa [← hΦy]

end AlgebraicChart

section ExtractRadialGauge

variable {d : ℕ}

/-- Given a `StrongGauge μ`, a real-analytic map `Z : E → V d` (`ContDiffAt ℝ ω Z 0`) with
`μ (Z 0) = 1`, and a `C^∞` map `Z_act : E → V d` staying on `{μ = 1}` with the exact same
infinite Taylor jet as `Z` at `0` whose derivative maps onto `ker (fderiv ℝ μ (Z 0))`,
extracts a local real-analytic `PosHom` radial gauge germ `g` near `u = ‖Z 0‖⁻¹ • Z 0`
matching `μ` to infinite order at `u` and satisfying `g (Z z) = 1` identically near `0`. -/
theorem extract_radial_gauge (hd : 2 ≤ d)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {μ : V d → ℝ} (hμ : StrongGauge μ)
    {Z Z_act : E → V d} (hZ_om : ContDiffAt ℝ ω Z 0) (hZa_sm : ContDiffAt ℝ ∞ Z_act 0)
    (hZ0 : μ (Z 0) = 1) (hZa_on : ∀ᶠ z in 𝓝 (0 : E), μ (Z_act z) = 1)
    (hjet : ∀ k, iteratedFDeriv ℝ k Z 0 = iteratedFDeriv ℝ k Z_act 0)
    (hsurj : LinearMap.ker (fderiv ℝ μ (Z 0)).toLinearMap ≤ LinearMap.range (fderiv ℝ Z 0).toLinearMap) :
    let u : V d := ‖Z 0‖⁻¹ • Z 0
    ∃ (g : V d → ℝ) (ρ : ℝ), 0 < ρ ∧
      ContDiffAt ℝ ω g u ∧
      (∀ y ∈ ball u ρ, ContDiffAt ℝ ∞ g y) ∧
      (∀ᶠ y in 𝓝 u, ∀ a : ℝ, 0 < a → g (a • y) = a * g y) ∧
      (∀ k, iteratedFDeriv ℝ k g u = iteratedFDeriv ℝ k μ u) ∧
      (∀ᶠ z in 𝓝 (0 : E), g (Z z) = 1) := by
  intro u
  have hZ0_ne : Z 0 ≠ 0 := by intro h0; rw [h0, hμ.zero] at hZ0; norm_num at hZ0
  have hu_norm : ‖u‖ = 1 := by
    simp [u, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hZ0_ne)]
  have hu_ne : u ≠ 0 := by intro h0; simp [h0] at hu_norm
  let emb : (Fin (d - 1) → ℝ) →L[ℝ] V d := V3.tangEmb hd u hu_norm
  let pr : V d →L[ℝ] (Fin (d - 1) → ℝ) := V3.tangProj hd u hu_norm
  have hpr_emb (ξ : Fin (d - 1) → ℝ) : pr (emb ξ) = ξ := V3.tangProj_tangEmb hd u hu_norm ξ
  have hpr_u : pr u = 0 := by
    have h1 := V3.tangEmb_tangProj_add hd u hu_norm u
    rw [real_inner_self_eq_norm_sq, hu_norm, one_pow, one_smul, add_eq_right] at h1
    have h2 := congrArg pr h1
    rw [hpr_emb, map_zero] at h2
    exact h2
  have hdecomp (x : V d) : x = inner ℝ u x • u + emb (pr x) := by
    rw [add_comm]; exact (V3.tangEmb_tangProj_add hd u hu_norm x).symm
  let unitVec : V d → V d := fun x => ‖x‖⁻¹ • x
  have hunit_om (x : V d) (hx : x ≠ 0) : ContDiffAt ℝ ω unitVec x :=
    ((contDiffAt_id.norm ℝ hx).inv (norm_ne_zero_iff.mpr hx)).smul contDiffAt_id
  let F_dir : E → (Fin (d - 1) → ℝ) := fun z => pr (unitVec (Z z))
  have hFdir_om : ContDiffAt ℝ ω F_dir 0 :=
    pr.contDiff.contDiffAt.comp _ ((hunit_om (Z 0) hZ0_ne).comp 0 hZ_om)
  have hFdir_surj : Surjective (fderiv ℝ F_dir 0) := by
    have hfd_unit : fderiv ℝ (fun x => pr (unitVec x)) (Z 0) = ‖Z 0‖⁻¹ • pr := by
      have hn : HasFDerivAt (fun x : V d => ‖x‖⁻¹)
          (fderiv ℝ (fun x : V d => ‖x‖⁻¹) (Z 0)) (Z 0) :=
        (((contDiffAt_id.norm ℝ hZ0_ne).inv (norm_ne_zero_iff.mpr hZ0_ne)).differentiableAt
          (by simp : (ω : ℕ∞ω) ≠ 0)).hasFDerivAt
      have hu_fd := hn.fun_smul (hasFDerivAt_id (Z 0))
      have hcomp : fderiv ℝ (fun x => pr (unitVec x)) (Z 0) =
          pr.comp (‖Z 0‖⁻¹ • ContinuousLinearMap.id ℝ (V d) +
            (fderiv ℝ (fun x => ‖x‖⁻¹) (Z 0)).smulRight (Z 0)) :=
        (pr.hasFDerivAt.comp (Z 0) hu_fd).fderiv
      ext v j
      rw [hcomp]
      simp only [ContinuousLinearMap.comp_apply, add_apply,
        ContinuousLinearMap.smulRight_apply, smul_apply,
        ContinuousLinearMap.id_apply, map_add, map_smul, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul]
      have hprZ : pr (Z 0) = 0 := by
        have : Z 0 = ‖Z 0‖ • u := by simp [u, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hZ0_ne)]
        rw [this, map_smul, hpr_u, smul_zero]
      simp [hprZ]
    have hfd_comp : fderiv ℝ F_dir 0 = (‖Z 0‖⁻¹ • pr).comp (fderiv ℝ Z 0) := by
      have h1 : HasFDerivAt (fun x => pr (unitVec x)) (‖Z 0‖⁻¹ • pr) (Z 0) := by
        rw [← hfd_unit]
        exact ((pr.contDiff.contDiffAt.comp _ (hunit_om (Z 0) hZ0_ne)).differentiableAt
          (by simp : (ω : ℕ∞ω) ≠ 0)).hasFDerivAt
      have h2 := (hZ_om.differentiableAt (by simp : (ω : ℕ∞ω) ≠ 0)).hasFDerivAt
      exact (h1.comp (0 : E) h2).fderiv
    intro ξ
    let c : ℝ := fderiv ℝ μ (Z 0) (emb (‖Z 0‖ • ξ))
    let w : V d := emb (‖Z 0‖ • ξ) - c • Z 0
    have hw_ker : fderiv ℝ μ (Z 0) w = 0 := by
      simp [w, c, hμ.hom.euler hμ.smooth hZ0_ne, hZ0]
    obtain ⟨v, hv⟩ := hsurj hw_ker
    change fderiv ℝ Z 0 v = w at hv
    refine ⟨v, ?_⟩
    rw [hfd_comp, ContinuousLinearMap.comp_apply]
    change ‖Z 0‖⁻¹ • pr (fderiv ℝ Z 0 v) = ξ
    rw [hv]
    have hprZ : pr (Z 0) = 0 := by
      have : Z 0 = ‖Z 0‖ • u := by simp [u, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hZ0_ne)]
      rw [this, map_smul, hpr_u, smul_zero]
    simp [w, hpr_emb, hprZ, smul_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hZ0_ne)]
  let K := LinearMap.ker (fderiv ℝ F_dir 0).toLinearMap
  obtain ⟨sec, hsec⟩ := LinearMap.exists_rightInverse_of_surjective (fderiv ℝ F_dir 0).toLinearMap
    (LinearMap.range_eq_top.mpr hFdir_surj)
  let secL : (Fin (d - 1) → ℝ) →L[ℝ] E := sec.toContinuousLinearMap
  let L : (Fin (d - 1) → ℝ) × K →L[ℝ] E :=
    secL.comp (ContinuousLinearMap.fst ℝ _ _) + K.subtypeL.comp (ContinuousLinearMap.snd ℝ _ _)
  have hL_inj : Injective L := by
    change Injective L.toLinearMap
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨y, k⟩ h0
    have h1 : secL y + k.1 = 0 := h0
    have h2 : fderiv ℝ F_dir 0 (secL y + k.1) = 0 := by rw [h1, map_zero]
    have hk0 : fderiv ℝ F_dir 0 k.1 = 0 := k.2
    rw [map_add, hk0, add_zero] at h2
    have hy : y = 0 := by
      have := DFunLike.congr_fun hsec y
      simpa [secL] using this.symm.trans h2
    have hk : k = 0 := Subtype.ext (by simpa [hy] using h1)
    exact Prod.ext hy hk
  have hL_surj : Surjective L := by
    intro v
    let y := fderiv ℝ F_dir 0 v
    have hk : v - secL y ∈ K := by
      change fderiv ℝ F_dir 0 (v - secL y) = 0
      rw [map_sub]
      have hsy : fderiv ℝ F_dir 0 (sec y) = y := DFunLike.congr_fun hsec y
      change y - fderiv ℝ F_dir 0 (sec y) = 0
      rw [hsy, sub_self]
    refine ⟨(y, ⟨v - secL y, hk⟩), ?_⟩
    change secL y + (v - secL y) = v
    abel
  let eE : ((Fin (d - 1) → ℝ) × K) ≃L[ℝ] E :=
    ContinuousLinearEquiv.ofBijective L (LinearMap.ker_eq_bot.mpr hL_inj)
      (LinearMap.range_eq_top.mpr hL_surj)
  let Ψ_fwd : ((Fin (d - 1) → ℝ) × K) → ((Fin (d - 1) → ℝ) × K) :=
    fun p => (F_dir (eE p), p.2)
  have hΨfwd_om : ContDiffAt ℝ ω Ψ_fwd 0 :=
    ((show ContDiffAt ℝ ω F_dir (eE 0) by simpa using hFdir_om).comp
      (0 : (Fin (d - 1) → ℝ) × K) (eE.contDiff (n := ω)).contDiffAt).prodMk contDiffAt_snd
  have hΨfwd0 : Ψ_fwd 0 = 0 :=
    Prod.ext (by simp only [Ψ_fwd, map_zero, F_dir, unitVec]; exact hpr_u) rfl
  have hΨfwd_fd : HasFDerivAt Ψ_fwd ((ContinuousLinearEquiv.refl ℝ ((Fin (d - 1) → ℝ) × K)) :
      ((Fin (d - 1) → ℝ) × K) →L[ℝ] ((Fin (d - 1) → ℝ) × K)) 0 := by
    have h1 : HasFDerivAt (fun p => F_dir (eE p)) ((fderiv ℝ F_dir 0).comp eE.toContinuousLinearMap) 0 :=
      (show HasFDerivAt F_dir (fderiv ℝ F_dir 0) (eE 0) by
        simpa using (hFdir_om.differentiableAt (by simp)).hasFDerivAt).comp
        (0 : (Fin (d - 1) → ℝ) × K) eE.hasFDerivAt
    have heq : ((fderiv ℝ F_dir 0).comp eE.toContinuousLinearMap) = ContinuousLinearMap.fst ℝ _ _ := by
      apply ContinuousLinearMap.ext
      rintro ⟨y, k⟩
      change fderiv ℝ F_dir 0 (secL y + k.1) = y
      rw [map_add, show fderiv ℝ F_dir 0 k.1 = 0 from k.2, add_zero]
      exact DFunLike.congr_fun hsec y
    rw [heq] at h1
    simpa using h1.prodMk (hasFDerivAt_snd (𝕜 := ℝ) (p := (0 : (Fin (d - 1) → ℝ) × K)))
  let Φ := hΨfwd_om.localInverse hΨfwd_fd (by simp)
  have hΦ_om : ContDiffAt ℝ ω Φ 0 := by
    rw [← hΨfwd0]; exact hΨfwd_om.to_localInverse hΨfwd_fd (by simp)
  have hΦ0 : Φ 0 = 0 := by
    conv_lhs => rw [← hΨfwd0]
    exact hΨfwd_om.localInverse_apply_image hΨfwd_fd (by simp)
  have hstrict := hΨfwd_om.hasStrictFDerivAt' hΨfwd_fd (by simp)
  have hRL : ∀ᶠ p in 𝓝 (0 : (Fin (d - 1) → ℝ) × K), Ψ_fwd (Φ p) = p := by
    rw [← hΨfwd0]; exact hstrict.eventually_right_inverse
  have hLR : ∀ᶠ p in 𝓝 (0 : (Fin (d - 1) → ℝ) × K), Φ (Ψ_fwd p) = p := hstrict.eventually_left_inverse
  let Z' : ((Fin (d - 1) → ℝ) × K) → V d := fun p => Z (eE (Φ p))
  have hZ'_om : ContDiffAt ℝ ω Z' 0 :=
    ((show ContDiffAt ℝ ω Z (eE (Φ 0)) by simpa [hΦ0] using hZ_om).comp (Φ 0)
      (eE.contDiff (n := ω)).contDiffAt).comp 0 hΦ_om
  have hZ'0 : Z' 0 = Z 0 := by simp [Z', hΦ0]
  let ρ_fn : ((Fin (d - 1) → ℝ) × K) → ℝ := fun p => ‖Z' p‖⁻¹
  have hρ_om : ContDiffAt ℝ ω ρ_fn 0 :=
    ((contDiffAt_id.norm ℝ (hZ'0 ▸ hZ0_ne)).comp 0 hZ'_om).inv
      (by change ‖Z' 0‖ ≠ 0; rw [hZ'0]; exact norm_ne_zero_iff.mpr hZ0_ne)
  let s : (Fin (d - 1) → ℝ) → V d := fun ξ => Real.sqrt (1 - ‖emb ξ‖ ^ 2) • u + emb ξ
  have hs_om : ContDiffAt ℝ ω s 0 := by
    have h1 : ContDiffAt ℝ ω (fun ξ : Fin (d - 1) → ℝ => 1 - ‖emb ξ‖ ^ 2) 0 :=
      contDiffAt_const.sub ((contDiff_id.norm_sq ℝ).contDiffAt.comp 0 emb.contDiff.contDiffAt)
    have hpos : (1 : ℝ) - ‖emb 0‖ ^ 2 ≠ 0 := by simp
    exact ((Real.contDiffAt_sqrt hpos).comp 0 h1).smul contDiffAt_const |>.add emb.contDiff.contDiffAt
  have hs0 : s 0 = u := by simp [s]
  have hunit_Z'_eq : ∀ᶠ p in 𝓝 (0 : (Fin (d - 1) → ℝ) × K), unitVec (Z' p) = s p.1 := by
    have hcontZ : ContinuousAt Z' 0 := hZ'_om.continuousAt
    have hinner_pos : 0 < inner ℝ u (unitVec (Z' 0)) := by
      rw [hZ'0]; simp [unitVec, u, hu_norm]
    have hcontI : ContinuousAt (fun p => inner ℝ u (unitVec (Z' p))) 0 :=
      continuousAt_const.inner ((hunit_om (Z' 0) (hZ'0 ▸ hZ0_ne)).continuousAt.comp hcontZ)
    filter_upwards [hRL, hcontZ.eventually_ne (hZ'0 ▸ hZ0_ne),
      hcontI.eventually (lt_mem_nhds hinner_pos)] with p hp hnz hpos
    have hpreq : pr (unitVec (Z' p)) = p.1 := congrArg Prod.fst hp
    have hnorm1 : ‖unitVec (Z' p)‖ = 1 := by
      simp [unitVec, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hnz)]
    have hdec := hdecomp (unitVec (Z' p))
    rw [hpreq] at hdec
    have hpyth : (inner ℝ u (unitVec (Z' p))) ^ 2 + ‖emb p.1‖ ^ 2 = 1 := by
      have hsq : ‖inner ℝ u (unitVec (Z' p)) • u + emb p.1‖ ^ 2 = 1 := by rw [← hdec, hnorm1, one_pow]
      rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, hu_norm, mul_one, sq_abs] at hsq
      have horth : inner ℝ (inner ℝ u (unitVec (Z' p)) • u) (emb p.1) = 0 := by
        rw [real_inner_smul_left, V3.inner_n_tangEmb hd u hu_norm, mul_zero]
      rw [horth] at hsq
      linarith
    have hsqrt : inner ℝ u (unitVec (Z' p)) = Real.sqrt (1 - ‖emb p.1‖ ^ 2) := by
      rw [← Real.sqrt_sq hpos.le]; congr 1; linarith
    rw [hdec, hsqrt]
  have hμs_sm : ContDiffAt ℝ ∞ (fun ξ => μ (s ξ)) 0 :=
    (show ContDiffAt ℝ ∞ μ (s 0) by rw [hs0]; exact hμ.smooth u hu_ne).comp 0 (hs_om.of_le (by simp))
  have hρ_vanish : ∀ n, iteratedFDeriv ℝ n (fun p : (Fin (d - 1) → ℝ) × K => ρ_fn p - μ (s p.1)) 0 = 0 := by
    let τ : ((Fin (d - 1) → ℝ) × K) → E := fun p => eE (Φ p)
    have hτ_sm : ContDiffAt ℝ ∞ τ 0 :=
      (eE.contDiff.contDiffAt).comp 0 (hΦ_om.of_le (by simp))
    have hτ0 : τ 0 = 0 := by simp [τ, hΦ0]
    have hμZ_eq : ∀ᶠ p in 𝓝 (0 : (Fin (d - 1) → ℝ) × K),
        ρ_fn p - μ (s p.1) = ρ_fn p * (1 - μ (Z' p)) := by
      have hcontZ : ContinuousAt Z' 0 := hZ'_om.continuousAt
      filter_upwards [hunit_Z'_eq, hcontZ.eventually_ne (hZ'0 ▸ hZ0_ne)] with p hup hnz
      have hZp : Z' p = ‖Z' p‖ • s p.1 := by
        rw [← hup]; simp [unitVec, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hnz)]
      have hμZp : μ (Z' p) = ‖Z' p‖ * μ (s p.1) := by
        conv_lhs => rw [hZp]
        exact hμ.hom ‖Z' p‖ (norm_nonneg _) (s p.1)
      dsimp only [ρ_fn]
      rw [hμZp]
      have hne : ‖Z' p‖ ≠ 0 := norm_ne_zero_iff.mpr hnz
      field_simp [hne]
    have h1_vanish : ∀ n, V3.VanishThrough (fun p => (1 : ℝ) - μ (Z' p)) 0 n := by
      intro n
      have hZ_diff : V3.VanishThrough (fun z => Z z - Z_act z) 0 n := fun j _ => by
        change iteratedFDeriv ℝ j (Z - Z_act) 0 = 0
        rw [iteratedFDeriv_sub_at j (hZ_om.of_le (by simp : (j : ℕ∞ω) ≤ ω)) (hZa_sm.of_le (by simp : (j : ℕ∞ω) ≤ ∞)),
          hjet j, sub_self]
      have hZa0 : Z_act 0 = Z 0 := by
        have h0 : Z 0 - Z_act 0 = 0 :=
          (V3.iteratedFDeriv_zero_eq_zero_iff (fun z => Z z - Z_act z) 0).mp (hZ_diff 0 (Nat.zero_le _))
        exact (sub_eq_zero.mp h0).symm
      have hμ_diff : V3.VanishThrough (fun z => μ (Z z) - μ (Z_act z)) 0 n :=
        hZ_diff.postcomp (hZ_om.of_le (by simp)) hZa_sm (hZa0 ▸ hμ.smooth (Z 0) hZ0_ne)
      have hμ_one : V3.VanishThrough (fun z => (1 : ℝ) - μ (Z z)) 0 n := by
        have heq : (fun z => (1 : ℝ) - μ (Z z)) =ᶠ[𝓝 (0 : E)] fun z => -(μ (Z z) - μ (Z_act z)) :=
          hZa_on.mono fun z hz => by dsimp only; rw [hz]; ring
        exact (hμ_diff.neg).congr heq.symm
      have hμ_one_sm : ContDiffAt ℝ ∞ (fun z => (1 : ℝ) - μ (Z z)) (τ 0) := by
        rw [hτ0]
        exact contDiffAt_const.sub ((hμ.smooth (Z 0) hZ0_ne).comp 0 (hZ_om.of_le (by simp)))
      exact V3.VanishThrough.comp (f := fun z => (1 : ℝ) - μ (Z z)) (τ := τ) hμ_one_sm hτ_sm (by rw [hτ0]; exact hμ_one)
    intro n
    have hμZ'_sm : ContDiffAt ℝ ∞ (fun p => (1 : ℝ) - μ (Z' p)) 0 :=
      contDiffAt_const.sub ((show ContDiffAt ℝ ∞ μ (Z' 0) by rw [hZ'0]; exact hμ.smooth (Z 0) hZ0_ne).comp
        0 (hZ'_om.of_le (by simp)))
    have hprod := (h1_vanish n).bilinear_right (ContinuousLinearMap.mul ℝ ℝ)
      (hρ_om.of_le (by simp)) hμZ'_sm
    exact (hprod.congr (hμZ_eq.mono fun _ h => h.symm)) n le_rfl
  have hρ_indep : ∀ᶠ p in 𝓝 (0 : (Fin (d - 1) → ℝ) × K), ρ_fn p = ρ_fn (p.1, 0) := by
    let Dk : ((Fin (d - 1) → ℝ) × K) → (K →L[ℝ] ℝ) :=
      fun p => (fderiv ℝ ρ_fn p).comp (ContinuousLinearMap.inr ℝ (Fin (d - 1) → ℝ) K)
    have hDk_om : ContDiffAt ℝ ω Dk 0 :=
      (hρ_om.fderiv_right (by simp)).clm_comp
        (contDiffAt_const (c := ContinuousLinearMap.inr ℝ (Fin (d - 1) → ℝ) K))
    have hDk_zero : ∀ n, iteratedFDeriv ℝ n Dk 0 = 0 := by
      have heq_fd : Dk =ᶠ[𝓝 (0 : (Fin (d - 1) → ℝ) × K)]
          fun p => (fderiv ℝ (fun q : (Fin (d - 1) → ℝ) × K => ρ_fn q - μ (s q.1)) p).comp
            (ContinuousLinearMap.inr ℝ (Fin (d - 1) → ℝ) K) := by
        have hμs_fst : ContDiffAt ℝ ∞ (fun q : (Fin (d - 1) → ℝ) × K => μ (s q.1)) 0 :=
          ContDiffAt.comp (g := fun ξ => μ (s ξ)) (0 : (Fin (d - 1) → ℝ) × K) hμs_sm contDiffAt_fst
        filter_upwards [(hρ_om.of_le (by simp : (1 : ℕ∞ω) ≤ ω)).eventually (by simp),
          (hμs_fst.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).eventually (by simp)] with p hp1 hp2
        have hμ_inr : (fderiv ℝ (fun q : (Fin (d - 1) → ℝ) × K => μ (s q.1)) p).comp
            (ContinuousLinearMap.inr ℝ (Fin (d - 1) → ℝ) K) = 0 := by
          ext k
          have hd_p : DifferentiableAt ℝ (fun q : (Fin (d - 1) → ℝ) × K => μ (s q.1)) p :=
            hp2.differentiableAt one_ne_zero
          have hmap0 : HasDerivAt (fun t : ℝ => p + t • ((0 : Fin (d - 1) → ℝ), k)) ((0 : Fin (d - 1) → ℝ), k) 0 := by
            simpa using (hasDerivAt_const (0 : ℝ) p).fun_add ((hasDerivAt_id (0 : ℝ)).smul_const ((0 : Fin (d - 1) → ℝ), k))
          have hline := ((show HasFDerivAt (fun q : (Fin (d - 1) → ℝ) × K => μ (s q.1)) _ (p + (0 : ℝ) • ((0 : Fin (d - 1) → ℝ), k)) by
            simpa using hd_p.hasFDerivAt).comp_hasDerivAt (0 : ℝ) hmap0).deriv
          have hconst2 : deriv (fun t : ℝ => μ (s ((p + t • ((0 : Fin (d - 1) → ℝ), k)).1))) 0 = 0 := by
            have : (fun t : ℝ => μ (s ((p + t • ((0 : Fin (d - 1) → ℝ), k)).1))) = fun _ => μ (s p.1) := by
              ext t; simp
            rw [this, deriv_const]
          simpa [ContinuousLinearMap.comp_apply] using hline.symm.trans hconst2
        rw [fderiv_fun_sub (hp1.differentiableAt one_ne_zero) (hp2.differentiableAt one_ne_zero),
          ContinuousLinearMap.sub_comp, hμ_inr, sub_zero]
      intro n
      rw [(heq_fd.iteratedFDeriv ℝ n).eq_of_nhds]
      have hfd_van : V3.VanishThrough
          (fun p => fderiv ℝ (fun q : (Fin (d - 1) → ℝ) × K => ρ_fn q - μ (s q.1)) p - 0) 0 n := by
        simpa using V3.VanishThrough.to_fderiv (fun j _ => hρ_vanish j) (r := n)
      have hdiff_sm : ContDiffAt ℝ ∞ (fun q : (Fin (d - 1) → ℝ) × K => ρ_fn q - μ (s q.1)) 0 :=
        (hρ_om.of_le (by simp)).sub (ContDiffAt.comp (g := fun ξ => μ (s ξ)) (0 : (Fin (d - 1) → ℝ) × K) hμs_sm contDiffAt_fst)
      have hg_sm : ContDiffAt ℝ ∞
          (fun T : ((Fin (d - 1) → ℝ) × K) →L[ℝ] ℝ => T.comp (ContinuousLinearMap.inr ℝ (Fin (d - 1) → ℝ) K)) 0 :=
        contDiffAt_id.clm_comp contDiffAt_const
      have hpost := hfd_van.postcomp (hdiff_sm.fderiv_right (by simp)) contDiffAt_const hg_sm
      simpa using hpost n le_rfl
    have hDk_zero_ev : Dk =ᶠ[𝓝 (0 : (Fin (d - 1) → ℝ) × K)] 0 :=
      AnalyticAt.eventuallyEq_zero_of_iteratedFDeriv hDk_om.analyticAt hDk_zero
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp
      (hDk_zero_ev.and ((hρ_om.of_le (by simp : (1 : ℕ∞ω) ≤ ω)).eventually (by simp)))
    filter_upwards [Metric.ball_mem_nhds (0 : (Fin (d - 1) → ℝ) × K) hr] with p hp
    have hline_const : ∀ t ∈ Icc (0 : ℝ) 1,
        HasDerivAt (fun t : ℝ => ρ_fn (p.1, t • p.2)) 0 t := by
      intro t ht
      have hmem : (p.1, t • p.2) ∈ ball (0 : (Fin (d - 1) → ℝ) × K) r := by
        rw [mem_ball, dist_zero_right] at hp ⊢
        rw [Prod.norm_def] at hp ⊢
        have ht1 : |t| ≤ 1 := abs_le.mpr ⟨by linarith [ht.1], ht.2⟩
        have h1 : ‖p.1‖ < r := lt_of_le_of_lt (le_max_left _ _) hp
        have h2 : ‖t • p.2‖ < r := by
          rw [norm_smul, Real.norm_eq_abs]
          calc |t| * ‖p.2‖ ≤ 1 * ‖p.2‖ := mul_le_mul_of_nonneg_right ht1 (norm_nonneg _)
            _ = ‖p.2‖ := one_mul _
            _ < r := lt_of_le_of_lt (le_max_right _ _) hp
        exact max_lt h1 h2
      have hhd := ((hball hmem).2.differentiableAt one_ne_zero).hasFDerivAt
      have hmap : HasDerivAt (fun t : ℝ => (p.1, t • p.2)) ((0 : Fin (d - 1) → ℝ), p.2) t := by
        have heq : (fun t : ℝ => (p.1, t • p.2)) = fun t => (p.1, (0 : K)) + t • ((0 : Fin (d - 1) → ℝ), p.2) := by
          ext t <;> simp
        rw [heq]
        simpa using (hasDerivAt_const t (p.1, (0 : K))).fun_add ((hasDerivAt_id t).smul_const ((0 : Fin (d - 1) → ℝ), p.2))
      have hc := hhd.comp_hasDerivAt t hmap
      have hval : fderiv ℝ ρ_fn (p.1, t • p.2) ((0 : Fin (d - 1) → ℝ), p.2) = 0 := by
        have h0 := congrArg (fun T => T p.2) (hball hmem).1
        simpa [Dk] using h0
      rwa [hval] at hc
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ => ρ_fn (p.1, t • p.2))
      (fun _ => 0) zero_lt_one
      (fun t ht => (hline_const t ht).continuousAt.continuousWithinAt)
      (fun t ht => hline_const t (Ioo_subset_Icc_self ht))
    have h0 : ρ_fn (p.1, (1 : ℝ) • p.2) - ρ_fn (p.1, (0 : ℝ) • p.2) = 0 := by linarith
    simpa [sub_eq_zero] using h0
  let g : V d → ℝ := fun x => ‖x‖ * ρ_fn (pr (unitVec x), 0)
  have hg_om : ContDiffAt ℝ ω g u := by
    have h1 : ContDiffAt ℝ ω (fun x : V d => (pr (unitVec x), (0 : K))) u :=
      (pr.contDiff.contDiffAt.comp _ (hunit_om u hu_ne)).prodMk contDiffAt_const
    have hval : (pr (unitVec u), (0 : K)) = 0 := by
      ext <;> simp [unitVec, hu_norm, hpr_u]
    have hρ_comp : ContDiffAt ℝ ω (fun x : V d => ρ_fn (pr (unitVec x), (0 : K))) u :=
      ContDiffAt.comp (g := ρ_fn) u (by rw [hval]; exact hρ_om) h1
    exact (contDiffAt_id.norm ℝ hu_ne).mul hρ_comp
  obtain ⟨pg, rg, hpg⟩ := hg_om.analyticAt
  have hrg_pos : 0 < rg := hpg.r_pos
  obtain ⟨ρ, hρ_pos, hρ_lt⟩ : ∃ ρ : ℝ, 0 < ρ ∧ ENNReal.ofReal ρ < rg := by
    by_cases htop : rg = ⊤
    · exact ⟨1, one_pos, by rw [htop]; exact ENNReal.ofReal_lt_top⟩
    · have hpos : 0 < rg.toReal := ENNReal.toReal_pos hrg_pos.ne' htop
      refine ⟨rg.toReal / 2, half_pos hpos, ?_⟩
      calc ENNReal.ofReal (rg.toReal / 2) < ENNReal.ofReal rg.toReal :=
            (ENNReal.ofReal_lt_ofReal_iff hpos).mpr (half_lt_self hpos)
        _ = rg := ENNReal.ofReal_toReal htop
  refine ⟨g, ρ, hρ_pos, hg_om, ?_, ?_, ?_, ?_⟩
  · intro y hy
    have hy_eb : y ∈ Metric.eball u rg := by
      rw [Metric.mem_eball, edist_dist]
      exact (ENNReal.ofReal_le_ofReal (mem_ball.mp hy).le).trans_lt hρ_lt
    exact (hpg.analyticAt_of_mem hy_eb).contDiffAt (n := ∞)
  · filter_upwards [eventually_ne_nhds hu_ne] with x hx a ha
    dsimp only [g, unitVec]
    rw [norm_smul, Real.norm_of_nonneg ha.le, mul_inv, smul_smul, mul_assoc]
    congr 2
    have : a⁻¹ * ‖x‖⁻¹ * a = ‖x‖⁻¹ := by field_simp [ha.ne']
    rw [this]
  · let q0 : ℝ × (Fin (d - 1) → ℝ) := (1, 0)
    let pol : ℝ × (Fin (d - 1) → ℝ) → V d := fun q => q.1 • s q.2
    let invPol : V d → ℝ × (Fin (d - 1) → ℝ) := fun x => (‖x‖, pr (unitVec x))
    have hpol_eq : ∀ᶠ x in 𝓝 u, pol (invPol x) = x := by
      have hinner_pos : 0 < inner ℝ u (unitVec u) := by
        simp [unitVec, hu_norm]
      have hcontI : ContinuousAt (fun x => inner ℝ u (unitVec x)) u :=
        continuousAt_const.inner (hunit_om u hu_ne).continuousAt
      filter_upwards [eventually_ne_nhds hu_ne, hcontI.eventually (lt_mem_nhds hinner_pos)] with x hx hpos
      have hnorm1 : ‖unitVec x‖ = 1 := by
        simp [unitVec, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]
      have hdec := hdecomp (unitVec x)
      have hpyth : (inner ℝ u (unitVec x)) ^ 2 + ‖emb (pr (unitVec x))‖ ^ 2 = 1 := by
        have hsq : ‖inner ℝ u (unitVec x) • u + emb (pr (unitVec x))‖ ^ 2 = 1 := by
          rw [← hdec, hnorm1, one_pow]
        rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, hu_norm, mul_one, sq_abs] at hsq
        have horth : inner ℝ (inner ℝ u (unitVec x) • u) (emb (pr (unitVec x))) = 0 := by
          rw [real_inner_smul_left, V3.inner_n_tangEmb hd u hu_norm, mul_zero]
        rw [horth] at hsq
        linarith
      have hsqrt : inner ℝ u (unitVec x) = Real.sqrt (1 - ‖emb (pr (unitVec x))‖ ^ 2) := by
        rw [← Real.sqrt_sq hpos.le]; congr 1; linarith
      have hs_eq : s (pr (unitVec x)) = unitVec x := by
        dsimp only [s]; rw [← hsqrt, ← hdec]
      simp only [pol, invPol, hs_eq, unitVec, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hx), one_smul]
    have hdiff_pol : ∀ n, V3.VanishThrough (fun q : ℝ × (Fin (d - 1) → ℝ) => g (pol q) - μ (pol q)) q0 n := by
      have heq_pol : ∀ᶠ q in 𝓝 q0,
          g (pol q) - μ (pol q) = q.1 * (ρ_fn (q.2, 0) - μ (s q.2)) := by
        have hpos1 : ∀ᶠ q in 𝓝 q0, 0 < q.1 ∧ ‖emb q.2‖ < 1 := by
          refine (continuousAt_fst.eventually (lt_mem_nhds one_pos)).and ?_
          have hc : ContinuousAt (fun q : ℝ × (Fin (d - 1) → ℝ) => ‖emb q.2‖) q0 :=
            (emb.continuous.comp continuous_snd).norm.continuousAt
          exact hc.eventually (gt_mem_nhds (by simp [q0] : ‖emb q0.2‖ < 1))
        filter_upwards [hpos1] with q ⟨hq1, hq2⟩
        have hs_norm : ‖s q.2‖ = 1 := by
          have hsq : ‖s q.2‖ ^ 2 = 1 := by
            dsimp only [s]
            rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, hu_norm, mul_one, sq_abs,
              Real.sq_sqrt (by nlinarith [norm_nonneg (emb q.2), hq2])]
            have horth : inner ℝ (Real.sqrt (1 - ‖emb q.2‖ ^ 2) • u) (emb q.2) = 0 := by
              rw [real_inner_smul_left, V3.inner_n_tangEmb hd u hu_norm, mul_zero]
            rw [horth]
            ring
          nlinarith [norm_nonneg (s q.2)]
        have hunit_s : unitVec (q.1 • s q.2) = s q.2 := by
          dsimp only [unitVec]
          rw [norm_smul, Real.norm_of_nonneg hq1.le, hs_norm, mul_one, smul_smul,
            inv_mul_cancel₀ hq1.ne', one_smul]
        have hprs : pr (s q.2) = q.2 := by simp [s, map_add, map_smul, hpr_u, hpr_emb]
        dsimp only [g, pol]
        rw [norm_smul, Real.norm_of_nonneg hq1.le, hs_norm, mul_one, hunit_s, hprs,
          hμ.hom q.1 hq1.le (s q.2)]
        ring
      have hvan_snd : ∀ n, V3.VanishThrough (fun q : ℝ × (Fin (d - 1) → ℝ) => ρ_fn (q.2, 0) - μ (s q.2)) q0 n := by
        intro n
        have h1 : V3.VanishThrough (fun p : (Fin (d - 1) → ℝ) × K => ρ_fn p - μ (s p.1)) 0 n :=
          fun j _ => hρ_vanish j
        have h2 : ContDiffAt ℝ ∞ (fun p : (Fin (d - 1) → ℝ) × K => ρ_fn p - μ (s p.1)) 0 :=
          (hρ_om.of_le (by simp)).sub (ContDiffAt.comp (g := fun ξ => μ (s ξ)) (0 : (Fin (d - 1) → ℝ) × K) hμs_sm contDiffAt_fst)
        have hmap : ContDiffAt ℝ ∞ (fun q : ℝ × (Fin (d - 1) → ℝ) => (q.2, (0 : K))) q0 :=
          contDiffAt_snd.prodMk contDiffAt_const
        exact V3.VanishThrough.comp (f := fun p : (Fin (d - 1) → ℝ) × K => ρ_fn p - μ (s p.1))
          (τ := fun q : ℝ × (Fin (d - 1) → ℝ) => (q.2, (0 : K))) h2 hmap h1
      intro n
      have hdiff_sm_q0 : ContDiffAt ℝ ∞ (fun q : ℝ × (Fin (d - 1) → ℝ) => ρ_fn (q.2, 0) - μ (s q.2)) q0 :=
        (ContDiffAt.comp (g := ρ_fn) q0 (hρ_om.of_le (by simp)) (contDiffAt_snd.prodMk contDiffAt_const)).sub
          (ContDiffAt.comp (g := fun ξ => μ (s ξ)) q0 hμs_sm contDiffAt_snd)
      have hprod := (hvan_snd n).bilinear_right (ContinuousLinearMap.mul ℝ ℝ) contDiffAt_fst hdiff_sm_q0
      exact hprod.congr (heq_pol.mono fun _ h => h.symm)
    intro k
    have hinv_sm : ContDiffAt ℝ ∞ invPol u :=
      (contDiffAt_id.norm ℝ hu_ne).prodMk (pr.contDiff.contDiffAt.comp _ ((hunit_om u hu_ne).of_le (by simp)))
    have hinv_u : invPol u = q0 := by simp [invPol, q0, unitVec, hu_norm, hpr_u]
    have hpol_sm : ContDiffAt ℝ ∞ pol q0 :=
      contDiffAt_fst.smul (ContDiffAt.comp (g := s) q0 (hs_om.of_le (by simp)) contDiffAt_snd)
    have hpol_q0 : pol q0 = u := by simp [pol, q0, hs0]
    have hdiff_u : ContDiffAt ℝ ∞ (fun x => g x - μ x) (pol q0) := by
      rw [hpol_q0]; exact (hg_om.of_le (by simp)).sub (hμ.smooth u hu_ne)
    have hdiff_sm : ContDiffAt ℝ ∞ (fun q => g (pol q) - μ (pol q)) (invPol u) := by
      rw [hinv_u]; exact hdiff_u.comp q0 hpol_sm
    have hcomp_van := V3.VanishThrough.comp hdiff_sm hinv_sm (by rw [hinv_u]; exact hdiff_pol k)
    have hzero : iteratedFDeriv ℝ k (g - μ) u = 0 :=
      (hcomp_van.congr (hpol_eq.mono fun x hx => by simp [hx])) k le_rfl
    have hsub := iteratedFDeriv_sub_at k (hg_om.of_le (by simp : (k : ℕ∞ω) ≤ ω))
      ((hμ.smooth u hu_ne).of_le (by simp : (k : ℕ∞ω) ≤ ∞))
    exact sub_eq_zero.mp (hsub.symm.trans hzero)
  · have hcontZ : ContinuousAt Z 0 := hZ_om.continuousAt
    let toP : E → (Fin (d - 1) → ℝ) × K := fun z => Ψ_fwd (eE.symm z)
    have htoP_cont : ContinuousAt toP 0 :=
      (show ContinuousAt Ψ_fwd (eE.symm 0) by simpa using hΨfwd_om.continuousAt).comp
        eE.symm.continuous.continuousAt
    have htoP0 : toP 0 = 0 := by simp [toP, hΨfwd0]
    filter_upwards [hcontZ.eventually_ne hZ0_ne,
      (eE.symm.continuous.tendsto (0 : E)).eventually (by simpa using hLR),
      (htoP_cont.tendsto.mono_right (by rw [htoP0])).eventually hρ_indep] with z hnz hlr hind
    have hZ_eq : Z z = Z' (toP z) := by
      simp only [Z', toP, hlr, ContinuousLinearEquiv.apply_symm_apply]
    have hfst : (toP z).1 = pr (unitVec (Z z)) := by
      simp [toP, Ψ_fwd, F_dir]
    dsimp only [g]
    rw [← hfst, ← hind]
    dsimp only [ρ_fn]
    rw [← hZ_eq, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hnz)]

end ExtractRadialGauge

/-! ### Part 4: Deduplicated Multi-Site Analytic Gluing

When gluing real-analytic radial gauge germs at a finite list of directions `u : Fin m → V d`
that may have repetitions (or antipodal pairs in the symmetric case), analyticity plus
infinite-order agreement with the ambient gauge forces overlapping/antipodal germs to agree
locally, so we can deduplicate representatives and apply `cone_glue_strong` / `cone_glue_symmetric`. -/

section DedupGluing

private lemma exists_dedup_list {α : Type*} (R : α → α → Prop) [DecidableRel R]
    (hR_refl : ∀ x, R x x) (hR_symm : ∀ x y, R x y → R y x) :
    ∀ (l : List α), ∃ L : List α, (∀ a ∈ L, a ∈ l) ∧
      L.Pairwise (fun a b => ¬ R a b) ∧ (∀ a ∈ l, ∃ b ∈ L, R a b)
  | [] => ⟨[], by simp, List.Pairwise.nil, by simp⟩
  | x :: xs => by
    obtain ⟨L, hsub, hpair, hcov⟩ := exists_dedup_list R hR_refl hR_symm xs
    by_cases h : ∃ b ∈ L, R x b
    · refine ⟨L, fun a ha => List.mem_cons_of_mem x (hsub a ha), hpair, ?_⟩
      intro a ha
      rcases List.mem_cons.mp ha with rfl | ha'
      · exact h
      · exact hcov a ha'
    · push Not at h
      refine ⟨x :: L, ?_, ?_, ?_⟩
      · intro a ha
        rcases List.mem_cons.mp ha with hax | ha'
        · subst hax; exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem x (hsub a ha')
      · exact List.pairwise_cons.mpr ⟨fun b hb => h b hb, hpair⟩
      · intro a ha
        rcases List.mem_cons.mp ha with hax | ha'
        · subst hax; exact ⟨a, List.mem_cons_self .., hR_refl a⟩
        · obtain ⟨b, hb, hrb⟩ := hcov a ha'
          exact ⟨b, List.mem_cons_of_mem x hb, hrb⟩

/-- Multi-site `StrongGauge` gluing allowing repeated directions among `u : Fin m → V d`,
provided each germ `g i` is real analytic at `u i` and matches `f` to all orders there. -/
theorem dedup_cone_glue_strong {d : ℕ} (hd : 2 ≤ d) (m : ℕ) {f : V d → ℝ} (hf : StrongGauge f)
    (u : Fin m → V d) (hu : ∀ i, ‖u i‖ = 1)
    (g : Fin m → V d → ℝ) (ρ : Fin m → ℝ) (hρ : ∀ i, 0 < ρ i)
    (hg_om : ∀ i, ContDiffAt ℝ ω (g i) (u i))
    (hg_sm : ∀ i, ∀ y ∈ ball (u i) (ρ i), ContDiffAt ℝ ∞ (g i) y)
    (hg_hom : ∀ i, ∀ᶠ x in 𝓝 (u i), ∀ a : ℝ, 0 < a → g i (a • x) = a * g i x)
    (hjet : ∀ i j, iteratedFDeriv ℝ j (g i) (u i) = iteratedFDeriv ℝ j f (u i))
    (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ f' : V d → ℝ, StrongGauge f' ∧
      (∀ i, f' =ᶠ[𝓝 (u i)] g i) ∧
      (∀ x ∈ Metric.sphere (0 : V d) 1, ∀ j ≤ k,
        dist (iteratedFDeriv ℝ j f' x) (iteratedFDeriv ℝ j f x) < ε) := by
  classical
  obtain ⟨L, _, hpair, hcov⟩ := exists_dedup_list (fun a b : Fin m => u a = u b)
    (fun _ => rfl) (fun _ _ h => h.symm) (List.finRange m)
  let N := L.length
  let idx : Fin N → Fin m := fun r => L.get r
  have hpair_fin : Pairwise (fun r s : Fin N => u (idx r) ≠ u (idx s)) := by
    intro r s hrs
    rcases lt_or_gt_of_ne hrs with hlt | hgt
    · exact List.pairwise_iff_get.mp hpair r s hlt
    · exact Ne.symm (List.pairwise_iff_get.mp hpair s r hgt)
  obtain ⟨f', hf', hnear, _, hclose⟩ := cone_glue_strong hd N hf
    (fun r => u (idx r)) (fun r => hu (idx r)) hpair_fin
    (fun r => g (idx r)) (fun r => ρ (idx r)) (fun r => hρ (idx r))
    (fun r => hg_sm (idx r)) (fun r => hg_hom (idx r)) (fun r => hjet (idx r))
    k one_pos hε
  refine ⟨f', hf', ?_, hclose⟩
  intro i
  obtain ⟨j, hjL, heq⟩ := hcov i (List.mem_finRange i)
  obtain ⟨r, rfl⟩ := List.mem_iff_get.mp hjL
  have hsame : g i =ᶠ[𝓝 (u i)] g (idx r) :=
    AnalyticAt.eventuallyEq_of_iteratedFDeriv (hg_om i).analyticAt (heq ▸ hg_om (idx r)).analyticAt fun n => by
      rw [hjet i n, heq, ← hjet (idx r) n]
  exact (heq ▸ hnear r).trans hsame.symm

/-- Multi-site symmetric `SmoothNorm` gluing allowing both repeated AND antipodal directions
among `u : Fin m → V d`, provided each germ `g i` is real analytic at `u i` and matches `F` to all
orders there. -/
theorem dedup_cone_glue_symmetric {d : ℕ} (hd : 2 ≤ d) (m : ℕ) {F : Gauge d} (hF : SmoothNorm F)
    (u : Fin m → V d) (hu : ∀ i, ‖u i‖ = 1)
    (g : Fin m → V d → ℝ) (ρ : Fin m → ℝ) (hρ : ∀ i, 0 < ρ i)
    (hg_om : ∀ i, ContDiffAt ℝ ω (g i) (u i))
    (hg_sm : ∀ i, ∀ y ∈ ball (u i) (ρ i), ContDiffAt ℝ ∞ (g i) y)
    (hg_hom : ∀ i, ∀ᶠ x in 𝓝 (u i), ∀ a : ℝ, 0 < a → g i (a • x) = a * g i x)
    (hjet : ∀ i j, iteratedFDeriv ℝ j (g i) (u i) = iteratedFDeriv ℝ j (F : V d → ℝ) (u i))
    (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ F' : Gauge d, SmoothNorm F' ∧
      (∀ i, (F' : V d → ℝ) =ᶠ[𝓝 (u i)] g i) ∧
      (∀ x ∈ Metric.sphere (0 : V d) 1, ∀ j ≤ k,
        dist (iteratedFDeriv ℝ j (F' : V d → ℝ) x) (iteratedFDeriv ℝ j (F : V d → ℝ) x) < ε) := by
  classical
  let R : Fin m → Fin m → Prop := fun a b => u a = u b ∨ u a = -u b
  have hR_refl : ∀ a, R a a := fun _ => Or.inl rfl
  have hR_symm : ∀ a b, R a b → R b a := by
    rintro a b (h | h)
    · exact Or.inl h.symm
    · exact Or.inr (neg_eq_iff_eq_neg.mp h.symm)
  obtain ⟨L, _, hpair, hcov⟩ := exists_dedup_list R hR_refl hR_symm (List.finRange m)
  let N := L.length
  let idx : Fin N → Fin m := fun r => L.get r
  have hpair_fin : Pairwise (fun r s : Fin N => u (idx r) ≠ u (idx s) ∧ u (idx r) ≠ -u (idx s)) := by
    intro r s hrs
    rcases lt_or_gt_of_ne hrs with hlt | hgt
    · exact not_or.mp (List.pairwise_iff_get.mp hpair r s hlt)
    · have hnr : ¬ R (idx r) (idx s) := fun hr => List.pairwise_iff_get.mp hpair s r hgt (hR_symm _ _ hr)
      exact not_or.mp hnr
  obtain ⟨F', hF', hnear, _, hclose⟩ := cone_glue_symmetric hd N hF
    (fun r => u (idx r)) (fun r => hu (idx r)) hpair_fin
    (fun r => g (idx r)) (fun r => ρ (idx r)) (fun r => hρ (idx r))
    (fun r => hg_sm (idx r)) (fun r => hg_hom (idx r)) (fun r => hjet (idx r))
    k one_pos hε
  refine ⟨F', hF', ?_, hclose⟩
  intro i
  obtain ⟨j, hjL, heq⟩ := hcov i (List.mem_finRange i)
  obtain ⟨r, rfl⟩ := List.mem_iff_get.mp hjL
  rcases heq with heq | hneg
  · have hsame : g i =ᶠ[𝓝 (u i)] g (idx r) :=
      AnalyticAt.eventuallyEq_of_iteratedFDeriv (hg_om i).analyticAt (heq ▸ hg_om (idx r)).analyticAt fun n => by
        rw [hjet i n, heq, ← hjet (idx r) n]
    exact (heq ▸ hnear r).trans hsame.symm
  · let g_neg : V d → ℝ := fun x => g (idx r) (-x)
    have hneg' : -u i = u (idx r) := by rw [hneg, neg_neg]
    have hgneg_om : ContDiffAt ℝ ω g_neg (u i) :=
      ContDiffAt.comp (g := g (idx r)) (u i) (hneg'.symm ▸ hg_om (idx r)) contDiffAt_id.neg
    have hgneg_jet : ∀ n, iteratedFDeriv ℝ n g_neg (u i) = iteratedFDeriv ℝ n (F : V d → ℝ) (u i) := by
      intro n
      have hvan_r : V3.VanishThrough (fun x => g (idx r) x - (F : V d → ℝ) x) (-u i) n := by
        intro j _
        rw [hneg']
        change iteratedFDeriv ℝ j (g (idx r) - (F : V d → ℝ)) (u (idx r)) = 0
        have hu_nz : u (idx r) ≠ 0 := by intro h0; have := hu (idx r); simp [h0] at this
        rw [iteratedFDeriv_sub_at j ((hg_om (idx r)).of_le (by simp)) ((hF.2.2 _ hu_nz).1.of_le (by simp)),
          hjet (idx r) j, sub_self]
      have hsm_r : ContDiffAt ℝ ∞ (fun x => g (idx r) x - (F : V d → ℝ) x) (-u i) := by
        rw [hneg']
        have hu_nz : u (idx r) ≠ 0 := by intro h0; have := hu (idx r); simp [h0] at this
        exact ((hg_om (idx r)).of_le (by simp)).sub (hF.2.2 _ hu_nz).1
      have hvan_comp := V3.VanishThrough.comp hsm_r contDiffAt_id.neg hvan_r
      have hFeven : (fun x : V d => F (-x)) = (F : V d → ℝ) := funext fun x => map_neg_eq_map F x
      have h0 : iteratedFDeriv ℝ n (g_neg - (F : V d → ℝ)) (u i) = 0 := by
        have hfun : (g_neg - (F : V d → ℝ)) = (fun x => g (idx r) x - (F : V d → ℝ) x) ∘ Neg.neg := by
          ext x; simp [g_neg, map_neg_eq_map]
        rw [hfun]
        exact hvan_comp n le_rfl
      have hui_nz : u i ≠ 0 := by intro h0; have := hu i; simp [h0] at this
      have hsub := iteratedFDeriv_sub_at n (hgneg_om.of_le (by simp : (n : ℕ∞ω) ≤ ω))
        ((hF.2.2 _ hui_nz).1.of_le (by simp : (n : ℕ∞ω) ≤ ∞))
      exact sub_eq_zero.mp (hsub.symm.trans h0)
    have hsame : g i =ᶠ[𝓝 (u i)] g_neg :=
      AnalyticAt.eventuallyEq_of_iteratedFDeriv (hg_om i).analyticAt hgneg_om.analyticAt fun n => by
        rw [hjet i n, ← hgneg_jet n]
    have hF'_neg : (F' : V d → ℝ) =ᶠ[𝓝 (u i)] g_neg := by
      have hpull : ∀ᶠ x in 𝓝 (u i), (F' : V d → ℝ) (-x) = g (idx r) (-x) :=
        ((continuous_neg.tendsto (u i)).mono_right (by rw [hneg'])).eventually (hnear r)
      filter_upwards [hpull] with x hx
      simpa [g_neg, map_neg_eq_map] using hx
    exact hF'_neg.trans hsame.symm

end DedupGluing

end MinkowskiBilliard.V4
