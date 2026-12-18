module

public import MinkowskiBilliardLean.V3.SectionCharts
public import MinkowskiBilliardLean.V4.SpecGate
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! Section 17 Closing Theorem: Necessary curvature rank bound
`∑_{j ≠ i} rank(II_{X_j}) ≥ d - 1` at any regular fixed point of `B^q` with `dB^q = I`,
and its immediate planar corollary that every orbit in an open planar periodic family
hits at least two contacts of positive curvature. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff
namespace MinkowskiBilliard.V4

open V3

section GaugeHessian

variable {d : ℕ} {F : Gauge d}

/-- Positive homogeneity of degree `0` for `momentum F`: `dF(t • z) = dF(z)` for `t > 0`. -/
theorem momentum_smul_pos (hF : SmoothNorm F) {z : V d} (hz : z ≠ 0) {t : ℝ} (ht : 0 < t) :
    momentum F (t • z) = momentum F z := by
  have hfn : (fun x : V d => F (t • x)) = fun x => t * F x := by
    funext x; rw [map_smul_eq_mul, Real.norm_eq_abs, abs_of_pos ht]
  have hd1 : HasFDerivAt (fun x : V d => F (t • x))
      ((momentum F (t • z)).comp (t • ContinuousLinearMap.id ℝ (V d))) z := by
    have hsm : HasFDerivAt (fun x : V d => t • x) (t • ContinuousLinearMap.id ℝ (V d)) z :=
      (hasFDerivAt_id z).const_smul t
    exact (hF.diff (smul_ne_zero ht.ne' hz)).hasFDerivAt.comp z hsm
  have hd2 : HasFDerivAt (fun x : V d => t * F x) (t • momentum F z) z :=
    (hF.diff hz).hasFDerivAt.const_mul t
  rw [hfn] at hd1
  have heq := hd1.unique hd2
  ext w
  have hw := congrArg (fun L : V d →L[ℝ] ℝ => L w) heq
  simp only [ContinuousLinearMap.comp_apply, smul_apply,
    ContinuousLinearMap.id_apply, smul_eq_mul, map_smul] at hw
  exact mul_left_cancel₀ ht.ne' hw

/-- Radial nullity of `D²F`: `D²F(z)(z) = 0`. -/
theorem fderiv_momentum_self (hF : SmoothNorm F) {z : V d} (hz : z ≠ 0) :
    fderiv ℝ (momentum F) z z = 0 := by
  have hd : DifferentiableAt ℝ (momentum F) z :=
    ((hF.2.2 z hz).1.fderiv_right (m := 1) (by simp)).differentiableAt one_ne_zero
  have hd1 : HasFDerivAt (momentum F) (fderiv ℝ (momentum F) z) ((1 + (0 : ℝ)) • z) := by
    simpa using hd.hasFDerivAt
  have hl : HasDerivAt (fun t : ℝ => (1 + t) • z) z 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).const_add 1).smul_const z
  have hcomp : HasDerivAt (fun t : ℝ => momentum F ((1 + t) • z))
      (fderiv ℝ (momentum F) z z) 0 := hd1.comp_hasDerivAt 0 hl
  have hconst : (fun t : ℝ => momentum F ((1 + t) • z)) =ᶠ[𝓝 (0 : ℝ)] fun _ => momentum F z := by
    filter_upwards [lt_mem_nhds (show (-1 : ℝ) < 0 by norm_num)] with t ht
    exact momentum_smul_pos hF hz (by linarith)
  exact hcomp.unique ((hasDerivAt_const 0 (momentum F z)).congr_of_eventuallyEq hconst)

/-- Symmetry of `D²F(z)`: `D²F(z)(u)(v) = D²F(z)(v)(u)`. -/
theorem fderiv_momentum_symm (hF : SmoothNorm F) {z : V d} (hz : z ≠ 0) (u v : V d) :
    fderiv ℝ (momentum F) z u v = fderiv ℝ (momentum F) z v u := by
  have h2 : ContDiffAt ℝ 2 F z := (hF.2.2 z hz).1.of_le (by simp)
  exact h2.isSymmSndFDerivAt (by simp) u v

/-- Relation between `hessianDiag (F²/2)` and `D²F`. -/
theorem energy_hessian_eq (hF : SmoothNorm F) {z : V d} (hz : z ≠ 0) (v : V d) :
    hessianDiag (fun y => F y ^ 2 / 2) z v =
      (momentum F z v) ^ 2 + F z * fderiv ℝ (momentum F) z v v := by
  have hF_ev : ∀ᶠ y in 𝓝 z, y ≠ 0 := isOpen_ne.mem_nhds hz
  have hfd_eq : fderiv ℝ (fun y => F y ^ 2 / 2) =ᶠ[𝓝 z] fun y => F y • momentum F y := by
    filter_upwards [hF_ev] with y hy
    have h1 := ((hF.diff hy).hasFDerivAt.pow 2).mul_const (1 / 2 : ℝ)
    have hfun : (fun x : V d => F x ^ 2 / 2) = fun x => F x ^ 2 * (1 / 2 : ℝ) := by
      funext x; ring
    rw [hfun, h1.fderiv]
    ext w
    simp [momentum]
    ring
  have hdm : DifferentiableAt ℝ (momentum F) z :=
    ((hF.2.2 z hz).1.fderiv_right (m := 1) (by simp)).differentiableAt one_ne_zero
  have hd_prod := (hF.diff hz).hasFDerivAt.smul hdm.hasFDerivAt
  have h2 : fderiv ℝ (fderiv ℝ (fun y => F y ^ 2 / 2)) z =
      F z • fderiv ℝ (momentum F) z + (fderiv ℝ F z).smulRight (momentum F z) := by
    rw [hfd_eq.fderiv_eq]
    exact hd_prod.fderiv
  unfold hessianDiag
  rw [h2]
  simp [momentum, sq]
  ring

/-- Positive semidefiniteness of `D²F(z)`, with kernel strictly `ℝ • z`. -/
theorem fderiv_momentum_nonneg_and_ker (hF : SmoothNorm F) {z : V d} (hz : z ≠ 0) (w : V d) :
    0 ≤ fderiv ℝ (momentum F) z w w ∧
      (fderiv ℝ (momentum F) z w w = 0 → ∃ c : ℝ, w = c • z) := by
  have hFz : 0 < F z := hF.pos hz
  let c : ℝ := momentum F z w / F z
  let w_perp : V d := w - c • z
  have hm_perp : momentum F z w_perp = 0 := by
    simp only [w_perp, map_sub, map_smul, smul_eq_mul, hF.euler hz, c]
    field_simp [hFz.ne']
    ring
  have hq_eq : fderiv ℝ (momentum F) z w_perp w_perp = fderiv ℝ (momentum F) z w w := by
    have h1 : fderiv ℝ (momentum F) z w_perp = fderiv ℝ (momentum F) z w := by
      simp [w_perp, map_sub, map_smul, fderiv_momentum_self hF hz]
    rw [h1, map_sub, map_smul, smul_eq_mul,
      fderiv_momentum_symm hF hz w z, fderiv_momentum_self hF hz,
      zero_apply, mul_zero, sub_zero]
  by_cases h0 : w_perp = 0
  · have hw : w = c • z := sub_eq_zero.mp h0
    have hq0 : fderiv ℝ (momentum F) z w w = 0 := by
      simp [← hq_eq, h0]
    exact ⟨hq0.ge, fun _ => ⟨c, hw⟩⟩
  · have hpos := (hF.2.2 z hz).2 w_perp h0
    rw [energy_hessian_eq hF hz w_perp, hm_perp, zero_pow two_ne_zero, zero_add, hq_eq] at hpos
    have hqpos : 0 < fderiv ℝ (momentum F) z w w :=
      pos_of_mul_pos_right hpos hFz.le
    exact ⟨hqpos.le, fun he => (hqpos.ne' he).elim⟩

end GaugeHessian

section RankBound

variable {d : ℕ} {F : Gauge d} {Ω : Set (V d)}

private theorem iterate_smooth_near (hF : SmoothNorm F) (hΩ : Domain Ω)
    {q : ℕ} {D : Set (Parameters d)} {φ : Parameters d → State d}
    (hC : Chart F Ω D φ) {x : Parameters d} (hx : x ∈ D)
    (hfix : RegularFixed F Ω q (φ x)) (k : ℕ) (hk : k ≤ q) :
    ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ ((billiard F Ω)^[k] ∘ φ) y ∧
      (billiard F Ω)^[k] (φ y) ∈ outgoing F Ω ∧
      (k < q → Step F Ω ((billiard F Ω)^[k] (φ y)) ((billiard F Ω)^[k + 1] (φ y))) := by
  have hstep_at (j : ℕ) (hj : j < q) :
      Step F Ω ((billiard F Ω)^[j] (φ x)) ((billiard F Ω)^[j + 1] (φ x)) := by
    obtain ⟨u, hu, _⟩ := hfix.2.2 j hj
    rw [Function.iterate_succ_apply', hu.map_eq hF hΩ.1.2.2.1]
    exact hu
  have hstep_of (k : ℕ) (hk : k ≤ q) :
      ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ ((billiard F Ω)^[k] ∘ φ) y ∧
        (billiard F Ω)^[k] (φ y) ∈ outgoing F Ω := by
    induction k with
    | zero =>
      filter_upwards [hC.1.mem_nhds hx] with y hy
      exact ⟨(hC.2.2 y hy).1, hC.2.1 hy⟩
    | succ k ih =>
      have hk_lt : k < q := Nat.lt_of_succ_le hk
      have ih' := ih hk_lt.le
      obtain ⟨B, hBsm, _, hBeq⟩ := step_smooth_near hF hΩ (hstep_at k hk_lt)
      have hcont : ContinuousAt ((billiard F Ω)^[k] ∘ φ) x := ih'.self_of_nhds.1.continuousAt
      have hev_eq : ((billiard F Ω)^[k + 1] ∘ φ) =ᶠ[𝓝 x] B ∘ ((billiard F Ω)^[k] ∘ φ) := by
        filter_upwards [ih', hcont.tendsto.eventually hBeq] with y ⟨_, hy_out⟩ hBy
        change (billiard F Ω)^[k + 1] (φ y) = B ((billiard F Ω)^[k] (φ y))
        rw [Function.iterate_succ_apply']
        exact (hBy hy_out).2
      filter_upwards [ih', hcont.tendsto.eventually hBsm, hcont.tendsto.eventually hBeq,
        eventually_eventually_nhds.mpr hev_eq] with y ⟨hy_sm, hy_out⟩ hBsm_y hBy heq_y
      have hsm_next : ContDiffAt ℝ ∞ ((billiard F Ω)^[k + 1] ∘ φ) y :=
        (hBsm_y.comp y hy_sm).congr_of_eventuallyEq heq_y
      have hst_next : Step F Ω ((billiard F Ω)^[k] (φ y)) ((billiard F Ω)^[k + 1] (φ y)) := by
        rw [Function.iterate_succ_apply']
        have hBy' := hBy hy_out
        change Step F Ω (((billiard F Ω)^[k] ∘ φ) y) (billiard F Ω (((billiard F Ω)^[k] ∘ φ) y))
        rw [hBy'.2]
        exact hBy'.1
      exact ⟨hsm_next, hst_next.out⟩
  have hbase := hstep_of k hk
  by_cases hlt : k < q
  · obtain ⟨B, _, _, hBeq⟩ := step_smooth_near hF hΩ (hstep_at k hlt)
    have hcont : ContinuousAt ((billiard F Ω)^[k] ∘ φ) x := hbase.self_of_nhds.1.continuousAt
    filter_upwards [hbase, hcont.tendsto.eventually hBeq] with y ⟨hsm, hout⟩ hBy
    refine ⟨hsm, hout, fun _ => ?_⟩
    rw [Function.iterate_succ_apply']
    have hBy' := hBy hout
    change Step F Ω (((billiard F Ω)^[k] ∘ φ) y) (billiard F Ω (((billiard F Ω)^[k] ∘ φ) y))
    rw [hBy'.2]
    exact hBy'.1
  · filter_upwards [hbase] with y ⟨hsm, hout⟩
    exact ⟨hsm, hout, fun hk' => (hlt hk').elim⟩

private theorem clm_proportional_of_ker {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {L f : E →L[ℝ] ℝ} {v : E} (hv : L v ≠ 0) (hker : ∀ T, L T = 0 → f T = 0) :
    f = (f v / L v) • L := by
  ext w
  have ht : L (L v • w - L w • v) = 0 := by simp [mul_comm]
  have hf := hker _ ht
  simp only [map_sub, map_smul, smul_eq_mul, sub_eq_zero] at hf
  simp only [smul_apply, smul_eq_mul]
  field_simp [hv]
  linarith

private theorem fderiv_mem_tangent {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hΩ : Domain Ω) {X : E → V d} {x : E} {g : V d → ℝ}
    (hX : ContDiffAt ℝ ∞ X x) (hg : Defining Ω (X x) g)
    (hfr : ∀ᶠ y in 𝓝 x, X y ∈ frontier Ω) (u : E) :
    fderiv ℝ g (X x) (fderiv ℝ X x u) = 0 := by
  have hg0 : g ∘ X =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [hfr, hX.continuousAt.eventually (hg.frontier_zero hΩ.1.2.2.1)] with y hy hgy
    exact hgy hy
  have hd : HasFDerivAt (g ∘ X) ((fderiv ℝ g (X x)).comp (fderiv ℝ X x)) x :=
    (hg.2.2.self_of_nhds.1.differentiableAt (by simp)).hasFDerivAt.comp x
      (hX.differentiableAt (by simp)).hasFDerivAt
  have h0 := hd.unique ((hasFDerivAt_const (0 : ℝ) x).congr_of_eventuallyEq hg0)
  exact congrArg (fun L : E →L[ℝ] ℝ => L u) h0

theorem curvature_rank_bound : CurvatureRankBound := by
  intro d hd F hF Ω hΩ q hq D φ hC x hx s hfix hderiv g hg i₀
  have : NeZero q := ⟨by omega⟩
  let Φ : ℕ → Parameters d → State d := fun k y => (billiard F Ω)^[k] (φ y)
  let X : ℕ → Parameters d → V d := fun k y => (Φ k y).1
  let Vv : ℕ → Parameters d → V d := fun k y => (Φ k y).2
  have hΦ : ∀ k ≤ q, ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ (Φ k) y ∧ Φ k y ∈ outgoing F Ω ∧
      (k < q → Step F Ω (Φ k y) (Φ (k + 1) y)) :=
    fun k hk => iterate_smooth_near hF hΩ hC hx hfix k hk
  have hXsm (k : ℕ) (hk : k ≤ q) : ContDiffAt ℝ ∞ (X k) x :=
    (hΦ k hk).self_of_nhds.1.fst
  have hVsm (k : ℕ) (hk : k ≤ q) : ContDiffAt ℝ ∞ (Vv k) x :=
    (hΦ k hk).self_of_nhds.1.snd
  have hΦq_eq : Φ q x = Φ 0 x := hfix.2.1
  have hΦq_fd : fderiv ℝ (Φ q) x = fderiv ℝ (Φ 0) x := by
    have hdiff : HasFDerivAt (fun y => Φ q y - Φ 0 y)
        (fderiv ℝ (Φ q) x - fderiv ℝ (Φ 0) x) x :=
      ((hΦ q le_rfl).self_of_nhds.1.differentiableAt (by simp)).hasFDerivAt.sub
        ((hΦ 0 (Nat.zero_le q)).self_of_nhds.1.differentiableAt (by simp)).hasFDerivAt
    exact sub_eq_zero.mp (hdiff.fderiv.symm.trans hderiv)
  have hXq_eq : X q x = X 0 x := congrArg Prod.fst hΦq_eq
  have hVq_eq : Vv q x = Vv 0 x := congrArg Prod.snd hΦq_eq
  have hXq_fd : fderiv ℝ (X q) x = fderiv ℝ (X 0) x := by
    have h1 : HasFDerivAt (X q) ((ContinuousLinearMap.fst ℝ (V d) (V d)).comp (fderiv ℝ (Φ q) x)) x :=
      hasFDerivAt_fst.comp x ((hΦ q le_rfl).self_of_nhds.1.differentiableAt (by simp)).hasFDerivAt
    have h2 : HasFDerivAt (X 0) ((ContinuousLinearMap.fst ℝ (V d) (V d)).comp (fderiv ℝ (Φ 0) x)) x :=
      hasFDerivAt_fst.comp x ((hΦ 0 (Nat.zero_le q)).self_of_nhds.1.differentiableAt (by simp)).hasFDerivAt
    rw [h1.fderiv, h2.fderiv, hΦq_fd]
  have hVq_fd : fderiv ℝ (Vv q) x = fderiv ℝ (Vv 0) x := by
    have h1 : HasFDerivAt (Vv q) ((ContinuousLinearMap.snd ℝ (V d) (V d)).comp (fderiv ℝ (Φ q) x)) x :=
      hasFDerivAt_snd.comp x ((hΦ q le_rfl).self_of_nhds.1.differentiableAt (by simp)).hasFDerivAt
    have h2 : HasFDerivAt (Vv 0) ((ContinuousLinearMap.snd ℝ (V d) (V d)).comp (fderiv ℝ (Φ 0) x)) x :=
      hasFDerivAt_snd.comp x ((hΦ 0 (Nat.zero_le q)).self_of_nhds.1.differentiableAt (by simp)).hasFDerivAt
    rw [h1.fderiv, h2.fderiv, hΦq_fd]
  have hδX_mem (j : Fin q) (u : Parameters d) :
      fderiv ℝ (X j.val) x u ∈ LinearMap.ker (fderiv ℝ (g j) (X j.val x)).toLinearMap := by
    apply fderiv_mem_tangent hΩ (hXsm j.val j.isLt.le) (hg j)
    filter_upwards [hΦ j.val j.isLt.le] with y hy
    exact hy.2.1.1
  let L_i : Parameters d →ₗ[ℝ] LinearMap.ker (fderiv ℝ (g i₀) (X i₀.val x)).toLinearMap :=
    { toFun := fun u => ⟨fderiv ℝ (X i₀.val) x u, hδX_mem i₀ u⟩
      map_add' := fun u v => by ext; simp
      map_smul' := fun c u => by ext; simp }
  let K : Submodule ℝ (Parameters d) := LinearMap.ker L_i
  have hdim_ker_g : Module.finrank ℝ (LinearMap.ker (fderiv ℝ (g i₀) (X i₀.val x)).toLinearMap) = d - 1 := by
    have hne : fderiv ℝ (g i₀) (X i₀.val x) ≠ 0 := (hg i₀).2.1
    have hrk := LinearMap.finrank_range_add_finrank_ker (fderiv ℝ (g i₀) (X i₀.val x)).toLinearMap
    have hrg : Module.finrank ℝ (LinearMap.range (fderiv ℝ (g i₀) (X i₀.val x)).toLinearMap) = 1 := by
      have htop : LinearMap.range (fderiv ℝ (g i₀) (X i₀.val x)).toLinearMap = ⊤ := by
        rw [eq_top_iff]
        intro r _
        obtain ⟨w, hw⟩ : ∃ w, fderiv ℝ (g i₀) (X i₀.val x) w ≠ 0 := by
          by_contra! hall
          exact hne (ContinuousLinearMap.ext hall)
        exact ⟨(r / fderiv ℝ (g i₀) (X i₀.val x) w) • w, by simp [hw]⟩
      rw [htop, finrank_top, Module.finrank_self]
    rw [hrg, finrank_euclideanSpace_fin] at hrk
    omega
  have hdim_K : d - 1 ≤ Module.finrank ℝ K := by
    have hrk := LinearMap.finrank_range_add_finrank_ker L_i
    have hparam : Module.finrank ℝ (Parameters d) = 2 * (d - 1) := by
      simp [Parameters]
    have hle : Module.finrank ℝ (LinearMap.range L_i) ≤
        Module.finrank ℝ (LinearMap.ker (fderiv ℝ (g i₀) (X i₀.val x)).toLinearMap) :=
      Submodule.finrank_le _
    rw [hdim_ker_g] at hle
    rw [hparam] at hrk
    change d - 1 ≤ Module.finrank ℝ (LinearMap.ker L_i)
    omega
  let Ψ : K →ₗ[ℝ]
      (j : {j : Fin q // j ∈ Finset.univ.erase i₀}) →
        LinearMap.range (secondForm (g j.1) (X j.1.val x)) :=
    { toFun := fun u j =>
        ⟨secondForm (g j.1) (X j.1.val x) ⟨fderiv ℝ (X j.1.val) x u.1, hδX_mem j.1 u.1⟩,
          ⟨_, rfl⟩⟩
      map_add' := fun u v => by
        funext j
        apply Subtype.ext
        ext w
        change secondForm (g j.1) (X j.1.val x) ⟨fderiv ℝ (X j.1.val) x (u.1 + v.1), _⟩ w =
          secondForm (g j.1) (X j.1.val x) ⟨fderiv ℝ (X j.1.val) x u.1, _⟩ w +
          secondForm (g j.1) (X j.1.val x) ⟨fderiv ℝ (X j.1.val) x v.1, _⟩ w
        simp [secondForm]
      map_smul' := fun c u => by
        funext j
        apply Subtype.ext
        ext w
        change secondForm (g j.1) (X j.1.val x) ⟨fderiv ℝ (X j.1.val) x (c • u.1), _⟩ w =
          c * secondForm (g j.1) (X j.1.val x) ⟨fderiv ℝ (X j.1.val) x u.1, _⟩ w
        simp [secondForm] }
  have hΨ_inj : Injective Ψ := by
    rw [injective_iff_map_eq_zero]
    intro ⟨u, huK⟩ hΨu
    have hu_i₀ : fderiv ℝ (X i₀.val) x u = 0 := congrArg Subtype.val huK
    have hII_zero (j : Fin q) :
        fderiv ℝ (fderiv ℝ (g j)) (X j.val x) (fderiv ℝ (X j.val) x u) (fderiv ℝ (X j.val) x u) = 0 := by
      by_cases hji : j = i₀
      · subst hji; simp [hu_i₀]
      · have hjmem : j ∈ Finset.univ.erase i₀ := Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩
        have h1 := congrFun hΨu ⟨j, hjmem⟩
        have h2 := congrArg (fun z => z.1 ⟨fderiv ℝ (X j.val) x u, hδX_mem j u⟩) h1
        exact h2
    let P : ℕ → Parameters d → (V d →L[ℝ] ℝ) := fun k y => momentum F (Vv k y)
    have hPsm (k : ℕ) (hk : k ≤ q) : ContDiffAt ℝ ∞ (P k) x := by
      have hvne : Vv k x ≠ 0 := unit_ne_zero (hΦ k hk).self_of_nhds.2.1.2.1
      exact ((hF.2.2 _ hvne).1.fderiv_right (by simp)).comp x (hVsm k hk)
    have hPq_fd : fderiv ℝ (P q) x = fderiv ℝ (P 0) x := by
      have hvne0 : Vv 0 x ≠ 0 := unit_ne_zero (hΦ 0 (Nat.zero_le q)).self_of_nhds.2.1.2.1
      have hdm0 : DifferentiableAt ℝ (momentum F) (Vv 0 x) :=
        ((hF.2.2 _ hvne0).1.fderiv_right (m := 1) (by simp)).differentiableAt one_ne_zero
      have h1 : HasFDerivAt (P q) ((fderiv ℝ (momentum F) (Vv q x)).comp (fderiv ℝ (Vv q) x)) x :=
        (hVq_eq.symm ▸ hdm0).hasFDerivAt.comp x ((hVsm q le_rfl).differentiableAt (by simp)).hasFDerivAt
      have h2 : HasFDerivAt (P 0) ((fderiv ℝ (momentum F) (Vv 0 x)).comp (fderiv ℝ (Vv 0) x)) x :=
        hdm0.hasFDerivAt.comp x ((hVsm 0 (Nat.zero_le q)).differentiableAt (by simp)).hasFDerivAt
      rw [h1.fderiv, h2.fderiv, hVq_eq, hVq_fd]
    have href_zero (k : ℕ) (hk : k < q) :
        (fderiv ℝ (P k) x u - fderiv ℝ (P (k + 1)) x u) (fderiv ℝ (X (k + 1)) x u) = 0 := by
      let j : Fin q := ⟨(k + 1) % q, Nat.mod_lt _ hq⟩
      have hXeq : X (k + 1) x = X j.val x := by
        by_cases hkq : k + 1 < q
        · simp [j, Nat.mod_eq_of_lt hkq]
        · have hkq' : k + 1 = q := by omega
          simp [j, hkq', hXq_eq]
      have hXfd : fderiv ℝ (X (k + 1)) x u = fderiv ℝ (X j.val) x u := by
        by_cases hkq : k + 1 < q
        · simp [j, Nat.mod_eq_of_lt hkq]
        · have hkq' : k + 1 = q := by omega
          simp [j, hkq', hXq_fd]
      have hgj : Defining Ω (X (k + 1) x) (g j) := hXeq.symm ▸ hg j
      have hst_ev : ∀ᶠ y in 𝓝 x, Step F Ω (Φ k y) (Φ (k + 1) y) :=
        (hΦ k hk.le).mono fun y hy => hy.2.2 hk
      have hgn_x : fderiv ℝ (g j) (X (k + 1) x) (Vv (k + 1) x) < 0 := by
        obtain ⟨-, -, -, g', hg', _, hneg', _⟩ := hst_ev.self_of_nhds
        have hle := hgj.nonpos (hg'.enters hneg')
        have hne : fderiv ℝ (g j) (X (k + 1) x) (Vv (k + 1) x) ≠ 0 := by
          intro h0
          obtain ⟨w, hw⟩ : ∃ w, fderiv ℝ (g j) (X (k + 1) x) w < 0 := by
            obtain ⟨w0, hw0⟩ : ∃ w0, fderiv ℝ (g j) (X (k + 1) x) w0 ≠ 0 := by
              by_contra! hall; exact hgj.2.1 (ContinuousLinearMap.ext hall)
            rcases lt_or_gt_of_ne hw0 with h | h
            · exact ⟨w0, h⟩
            · exact ⟨-w0, by simp [h]⟩
          exact hneg'.ne (hgj.tangent hg' hw h0)
        exact lt_of_le_of_ne hle hne
      let dg_fun : Parameters d → (V d →L[ℝ] ℝ) := fun y => fderiv ℝ (g j) (X (k + 1) y)
      let num : Parameters d → ℝ := fun y => (P k y - P (k + 1) y) (Vv (k + 1) y)
      let den : Parameters d → ℝ := fun y => dg_fun y (Vv (k + 1) y)
      let lam : Parameters d → ℝ := fun y => num y / den y
      have hdg_sm : ContDiffAt ℝ ∞ dg_fun x :=
        (hgj.2.2.self_of_nhds.1.fderiv_right (by simp)).comp x (hXsm (k + 1) hk)
      have hnum_sm : ContDiffAt ℝ ∞ num x :=
        ((hPsm k hk.le).sub (hPsm (k + 1) hk)).clm_apply (hVsm (k + 1) hk)
      have hden_sm : ContDiffAt ℝ ∞ den x := hdg_sm.clm_apply (hVsm (k + 1) hk)
      have hlam_sm : ContDiffAt ℝ ∞ lam x := hnum_sm.div hden_sm hgn_x.ne
      have heq_ev : (fun y => P k y - P (k + 1) y) =ᶠ[𝓝 x] fun y => lam y • dg_fun y := by
        have hden_neg : ∀ᶠ y in 𝓝 x, den y < 0 :=
          hden_sm.continuousAt.eventually (gt_mem_nhds hgn_x)
        filter_upwards [hst_ev, hden_neg,
          (hΦ (k + 1) hk).mono (fun y hy => hy.2.1.1),
          (hXsm (k + 1) hk).continuousAt.eventually (hgj.frontier_zero hΩ.1.2.2.1),
          (hXsm (k + 1) hk).continuousAt.eventually (eventually_eventually_nhds.mpr hgj.2.2),
          hdg_sm.continuousAt.eventually (isOpen_ne.mem_nhds hgj.2.1)]
          with y hsty hdeny hyfr hyg0 hydef hydne
        have hdefy : Defining Ω (X (k + 1) y) (g j) := ⟨hyg0 hyfr, hydne, hydef⟩
        obtain ⟨-, -, -, gy, hgy, _, _, hrefy⟩ := hsty
        apply clm_proportional_of_ker hdeny.ne
        intro T hT
        have hTy : fderiv ℝ gy (X (k + 1) y) T = 0 := hdefy.tangent hgy hdeny hT
        simp only [sub_apply, sub_eq_zero]
        exact hrefy T hTy
      have hdL : HasFDerivAt (fun y => P k y - P (k + 1) y)
          (fderiv ℝ (P k) x - fderiv ℝ (P (k + 1)) x) x :=
        ((hPsm k hk.le).differentiableAt (by simp)).hasFDerivAt.sub
          ((hPsm (k + 1) hk).differentiableAt (by simp)).hasFDerivAt
      have hdR : HasFDerivAt (fun y => lam y • dg_fun y)
          ((fderiv ℝ lam x).smulRight (dg_fun x) + lam x • fderiv ℝ dg_fun x) x := by
        convert (hlam_sm.differentiableAt (by simp)).hasFDerivAt.smul
          (hdg_sm.differentiableAt (by simp)).hasFDerivAt using 1
        abel
      have hfd_eq := hdL.unique (hdR.congr_of_eventuallyEq heq_ev)
      have hval := congrArg (fun L => L u (fderiv ℝ (X (k + 1)) x u)) hfd_eq
      simp only [sub_apply, add_apply, ContinuousLinearMap.smulRight_apply,
        smul_apply, smul_eq_mul] at hval
      have hdg_fd : fderiv ℝ dg_fun x u =
          fderiv ℝ (fderiv ℝ (g j)) (X (k + 1) x) (fderiv ℝ (X (k + 1)) x u) := by
        have hcomp : HasFDerivAt dg_fun
            ((fderiv ℝ (fderiv ℝ (g j)) (X (k + 1) x)).comp (fderiv ℝ (X (k + 1)) x)) x :=
          ((hgj.2.2.self_of_nhds.1.fderiv_right (m := 1) (by simp)).differentiableAt
            one_ne_zero).hasFDerivAt.comp x ((hXsm (k + 1) hk).differentiableAt (by simp)).hasFDerivAt
        rw [hcomp.fderiv]
        rfl
      rw [sub_apply, hval, hdg_fd, hXfd, hXeq]
      have htan0 : dg_fun x (fderiv ℝ (X j.val) x u) = 0 := by
        change fderiv ℝ (g j) (X (k + 1) x) (fderiv ℝ (X j.val) x u) = 0
        rw [hXeq]
        exact hδX_mem j u
      rw [htan0, mul_zero, zero_add, hII_zero j, mul_zero]
    let Δ : ℕ → Parameters d → V d := fun k y => X (k + 1) y - X k y
    have hΔ_ne (k : ℕ) (hk : k < q) : Δ k x ≠ 0 := by
      obtain ⟨_, ⟨_, t, ht, hxt, _⟩, _, _⟩ := (hΦ k hk.le).self_of_nhds.2.2 hk
      have hsub : Δ k x = t • Vv k x := by
        change X (k + 1) x - X k x = t • Vv k x
        rw [show X (k + 1) x = X k x + t • Vv k x from hxt]
        abel
      rw [hsub]
      exact smul_ne_zero ht.ne' (unit_ne_zero (hΦ k hk.le).self_of_nhds.2.1.2.1)
    have hP_eq_Δ (k : ℕ) (hk : k < q) : P k =ᶠ[𝓝 x] fun y => momentum F (Δ k y) := by
      filter_upwards [hΦ k hk.le] with y hy
      obtain ⟨_, ⟨_, t, ht, hxt, _⟩, _, _⟩ := hy.2.2 hk
      have hsub : Δ k y = t • Vv k y := by
        change X (k + 1) y - X k y = t • Vv k y
        rw [show X (k + 1) y = X k y + t • Vv k y from hxt]
        abel
      rw [hsub]
      exact (momentum_smul_pos hF (unit_ne_zero hy.2.1.2.1) ht).symm
    have hδP_eq (k : ℕ) (hk : k < q) :
        fderiv ℝ (P k) x u =
          fderiv ℝ (momentum F) (Δ k x) (fderiv ℝ (X (k + 1)) x u - fderiv ℝ (X k) x u) := by
      have hdΔ : HasFDerivAt (Δ k) (fderiv ℝ (X (k + 1)) x - fderiv ℝ (X k) x) x :=
        ((hXsm (k + 1) hk).differentiableAt (by simp)).hasFDerivAt.sub
          ((hXsm k hk.le).differentiableAt (by simp)).hasFDerivAt
      have hdm : DifferentiableAt ℝ (momentum F) (Δ k x) :=
        ((hF.2.2 _ (hΔ_ne k hk)).1.fderiv_right (m := 1) (by simp)).differentiableAt one_ne_zero
      have hcomp := (hdm.hasFDerivAt.comp x hdΔ).congr_of_eventuallyEq (hP_eq_Δ k hk)
      rw [hcomp.fderiv]
      rfl
    have hsum_zero :
        ∑ k ∈ Finset.range q,
          fderiv ℝ (momentum F) (Δ k x)
            (fderiv ℝ (X (k + 1)) x u - fderiv ℝ (X k) x u)
            (fderiv ℝ (X (k + 1)) x u - fderiv ℝ (X k) x u) = 0 := by
      have hterm (k : ℕ) (hk : k ∈ Finset.range q) :
          fderiv ℝ (momentum F) (Δ k x)
            (fderiv ℝ (X (k + 1)) x u - fderiv ℝ (X k) x u)
            (fderiv ℝ (X (k + 1)) x u - fderiv ℝ (X k) x u) =
            fderiv ℝ (P k) x u (fderiv ℝ (X (k + 1)) x u) -
              fderiv ℝ (P k) x u (fderiv ℝ (X k) x u) := by
        rw [← hδP_eq k (Finset.mem_range.mp hk), map_sub]
      rw [Finset.sum_congr rfl hterm]
      have hterm2 (k : ℕ) (hk : k ∈ Finset.range q) :
          fderiv ℝ (P k) x u (fderiv ℝ (X (k + 1)) x u) -
            fderiv ℝ (P k) x u (fderiv ℝ (X k) x u) =
            fderiv ℝ (P (k + 1)) x u (fderiv ℝ (X (k + 1)) x u) -
              fderiv ℝ (P k) x u (fderiv ℝ (X k) x u) := by
        have hr := href_zero k (Finset.mem_range.mp hk)
        rw [sub_apply, sub_eq_zero] at hr
        rw [hr]
      rw [Finset.sum_congr rfl hterm2,
        Finset.sum_range_sub (fun k => fderiv ℝ (P k) x u (fderiv ℝ (X k) x u))]
      rw [hPq_fd, hXq_fd, sub_self]
    have hpar (k : ℕ) (hk : k < q) :
        ∃ c : ℝ, fderiv ℝ (X (k + 1)) x u - fderiv ℝ (X k) x u = c • Vv k x := by
      have hnonneg : ∀ m ∈ Finset.range q,
          0 ≤ fderiv ℝ (momentum F) (Δ m x)
            (fderiv ℝ (X (m + 1)) x u - fderiv ℝ (X m) x u)
            (fderiv ℝ (X (m + 1)) x u - fderiv ℝ (X m) x u) :=
        fun m hm => (fderiv_momentum_nonneg_and_ker hF (hΔ_ne m (Finset.mem_range.mp hm)) _).1
      have hzero := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hsum_zero k (Finset.mem_range.mpr hk)
      obtain ⟨c, hc⟩ := (fderiv_momentum_nonneg_and_ker hF (hΔ_ne k hk) _).2 hzero
      obtain ⟨_, ⟨_, t, _, hxt, _⟩, _, _⟩ := (hΦ k hk.le).self_of_nhds.2.2 hk
      have hsub : Δ k x = t • Vv k x := by
        change X (k + 1) x - X k x = t • Vv k x
        rw [show X (k + 1) x = X k x + t • Vv k x from hxt]; abel
      exact ⟨c * t, by rw [hc, hsub, mul_smul]⟩
    have hprop (j : Fin q) (hj : fderiv ℝ (X j.val) x u = 0) :
        fderiv ℝ (X ((j.val + 1) % q)) x u = 0 := by
      obtain ⟨c, hc⟩ := hpar j.val j.isLt
      rw [hj, sub_zero] at hc
      let j' : Fin q := ⟨(j.val + 1) % q, Nat.mod_lt _ hq⟩
      have hXeq : X (j.val + 1) x = X j'.val x := by
        by_cases hlt : j.val + 1 < q
        · simp [j', Nat.mod_eq_of_lt hlt]
        · have heq : j.val + 1 = q := by omega
          simp [j', heq, hXq_eq]
      have hXfd : fderiv ℝ (X (j.val + 1)) x u = fderiv ℝ (X j'.val) x u := by
        by_cases hlt : j.val + 1 < q
        · simp [j', Nat.mod_eq_of_lt hlt]
        · have heq : j.val + 1 = q := by omega
          simp [j', heq, hXq_fd]
      have htan0 : fderiv ℝ (g j') (X j'.val x) (fderiv ℝ (X j'.val) x u) = 0 := hδX_mem j' u
      rw [← hXfd, hc, map_smul, smul_eq_mul] at htan0
      have hpos_in : 0 < fderiv ℝ (g j') (X j'.val x) (Vv j.val x) := by
        obtain ⟨-, -, -, g', hg', hpos', _, _⟩ := (hΦ j.val j.isLt.le).self_of_nhds.2.2 j.isLt
        have hXeq' : (Φ (j.val + 1) x).1 = X j'.val x := hXeq
        rw [hXeq'] at hg' hpos'
        have hneg_ge : fderiv ℝ (g j') (X j'.val x) (-Vv j.val x) ≤ 0 :=
          (hg j').nonpos (hg'.enters (by rw [map_neg]; linarith))
        have hge : 0 ≤ fderiv ℝ (g j') (X j'.val x) (Vv j.val x) := by
          rw [map_neg] at hneg_ge; linarith
        have hne : fderiv ℝ (g j') (X j'.val x) (Vv j.val x) ≠ 0 := by
          intro h0
          obtain ⟨w, hw⟩ : ∃ w, fderiv ℝ (g j') (X j'.val x) w < 0 := by
            obtain ⟨w0, hw0⟩ : ∃ w0, fderiv ℝ (g j') (X j'.val x) w0 ≠ 0 := by
              by_contra! hall; exact (hg j').2.1 (ContinuousLinearMap.ext hall)
            rcases lt_or_gt_of_ne hw0 with h | h
            · exact ⟨w0, h⟩
            · exact ⟨-w0, by simp [h]⟩
          exact hpos'.ne' ((hg j').tangent hg' hw h0)
        exact lt_of_le_of_ne hge hne.symm
      have hc0 : c = 0 := (mul_eq_zero.mp htan0).resolve_right hpos_in.ne'
      rw [← hXfd, hc, hc0, zero_smul]
    have hall_X (n : ℕ) : fderiv ℝ (X ((i₀.val + n) % q)) x u = 0 := by
      induction n with
      | zero => simpa [Nat.mod_eq_of_lt i₀.isLt] using hu_i₀
      | succ n ih =>
        have hstep := hprop ⟨(i₀.val + n) % q, Nat.mod_lt _ hq⟩ ih
        simpa [Nat.add_assoc, Nat.mod_add_mod] using hstep
    have hX0 : fderiv ℝ (X 0) x u = 0 := by
      have h := hall_X (q - i₀.val)
      have hmod : (i₀.val + (q - i₀.val)) % q = 0 := by
        rw [Nat.add_sub_cancel' i₀.isLt.le, Nat.mod_self]
      rwa [hmod] at h
    have hX1 : fderiv ℝ (X 1) x u = 0 := by
      by_cases h1q : 1 < q
      · have h := hall_X (q - i₀.val + 1)
        have hmod : (i₀.val + (q - i₀.val + 1)) % q = 1 := by
          rw [← Nat.add_assoc, Nat.add_sub_cancel' i₀.isLt.le, Nat.add_mod_left,
            Nat.mod_eq_of_lt h1q]
        rwa [hmod] at h
      · have hq1 : q = 1 := by omega
        subst hq1
        rw [hXq_fd, hX0]
    have hV0 : fderiv ℝ (Vv 0) x u = 0 := by
      have hV_eq_Δ : Vv 0 =ᶠ[𝓝 x] fun y => (F (Δ 0 y))⁻¹ • Δ 0 y := by
        filter_upwards [hΦ 0 (Nat.zero_le q)] with y hy
        obtain ⟨_, ⟨_, t, ht, hxt, _⟩, _, _⟩ := hy.2.2 hq
        have hsub : Δ 0 y = t • Vv 0 y := by
          change X 1 y - X 0 y = t • Vv 0 y
          rw [show X 1 y = X 0 y + t • Vv 0 y from hxt]; abel
        have hFΔ : F (Δ 0 y) = t := by
          rw [hsub, map_smul_eq_mul, Real.norm_eq_abs, abs_of_pos ht, hy.2.1.2.1, mul_one]
        rw [hFΔ, hsub, inv_smul_smul₀ ht.ne']
      have hΔ0_ne : Δ 0 x ≠ 0 := hΔ_ne 0 hq
      have hF0_pos : 0 < F (Δ 0 x) := hF.pos hΔ0_ne
      have hdΔ0 : HasFDerivAt (Δ 0) (fderiv ℝ (X 1) x - fderiv ℝ (X 0) x) x :=
        ((hXsm 1 hq).differentiableAt (by simp)).hasFDerivAt.sub
          ((hXsm 0 (Nat.zero_le q)).differentiableAt (by simp)).hasFDerivAt
      have hdFΔ := (hasDerivAt_inv hF0_pos.ne').comp_hasFDerivAt x
        ((hF.diff hΔ0_ne).hasFDerivAt.comp x hdΔ0)
      have hdV : HasFDerivAt (Vv 0) _ x :=
        (hdFΔ.smul hdΔ0).congr_of_eventuallyEq hV_eq_Δ
      rw [hdV.fderiv]
      simp [hX1, hX0]
    have hφu : fderiv ℝ φ x u = 0 := by
      have hdφ := ((hC.2.2 x hx).1.differentiableAt (by simp)).hasFDerivAt
      have h1 : HasFDerivAt (X 0) ((ContinuousLinearMap.fst ℝ (V d) (V d)).comp (fderiv ℝ φ x)) x :=
        hasFDerivAt_fst.comp x hdφ
      have h2 : HasFDerivAt (Vv 0) ((ContinuousLinearMap.snd ℝ (V d) (V d)).comp (fderiv ℝ φ x)) x :=
        hasFDerivAt_snd.comp x hdφ
      have hfst : (fderiv ℝ φ x u).1 = fderiv ℝ (X 0) x u := by
        rw [h1.fderiv]; rfl
      have hsnd : (fderiv ℝ φ x u).2 = fderiv ℝ (Vv 0) x u := by
        rw [h2.fderiv]; rfl
      exact Prod.ext (hfst.trans hX0) (hsnd.trans hV0)
    exact Subtype.ext ((hC.2.2 x hx).2 (hφu.trans (map_zero _).symm))
  calc d - 1 ≤ Module.finrank ℝ K := hdim_K
    _ ≤ Module.finrank ℝ ((j : {j : Fin q // j ∈ Finset.univ.erase i₀}) →
          LinearMap.range (secondForm (g j.1) (X j.1.val x))) :=
        LinearMap.finrank_le_finrank_of_injective hΨ_inj
    _ = ∑ j : {j : Fin q // j ∈ Finset.univ.erase i₀},
          Module.finrank ℝ (LinearMap.range (secondForm (g j.1) (X j.1.val x))) := by
        have := fun j : {j : Fin q // j ∈ Finset.univ.erase i₀} =>
          Module.Free.of_basis (Module.Basis.ofVectorSpace ℝ
            (LinearMap.range (secondForm (g j.1) (X j.1.val x))))
        exact Module.finrank_pi_fintype ℝ
    _ = ∑ j ∈ Finset.univ.erase i₀, curvatureRank (g j) (X j.val x) := by
        change ∑ j : {j : Fin q // j ∈ Finset.univ.erase i₀},
          curvatureRank (g j.1) (X j.1.val x) = _
        rw [Finset.sum_coe_sort (Finset.univ.erase i₀)
          (fun j => curvatureRank (g j) (X j.val x))]

/-- Planar corollary: every orbit in an open planar periodic family hits at least two
contacts with positive curvature. -/
theorem planar_two_curved : PlanarTwoCurved := by
  intro F hF Ω hΩ q U hfam s hs g hg
  have hreg := hfam.2.2 s hs
  have hq : 1 ≤ q := hreg.1
  have : NeZero q := ⟨by omega⟩
  have hout : s ∈ outgoing F Ω := by
    obtain ⟨_, hu, _⟩ := hreg.2.2.2 0 hreg.1
    exact hu.1
  obtain ⟨D, φ, hC, x, hx, hφx⟩ := hasCharts_of_table (by decide) hF hΩ.1 s hout
  have hfix : RegularFixed F Ω q (φ x) := hφx.symm ▸ ⟨hreg.1, hreg.2.1, hreg.2.2.2⟩
  have hderiv : fderiv ℝ (fun y => (billiard F Ω)^[q] (φ y) - φ y) x = 0 := by
    obtain ⟨W, hWopen, hUW⟩ := hfam.2.1
    have hWmem : φ x ∈ W := by
      have hsW : s ∈ W := (hUW ▸ hs).1
      rwa [hφx]
    have hev : (fun y => (billiard F Ω)^[q] (φ y) - φ y) =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [hC.1.mem_nhds hx,
        (hC.2.2 x hx).1.continuousAt.eventually (hWopen.mem_nhds hWmem)] with y hyD hyW
      have hyU : φ y ∈ U := hUW.symm ▸ ⟨hyW, hC.2.1 hyD⟩
      rw [(hfam.2.2 (φ y) hyU).2.1, sub_self]
    rw [hev.fderiv_eq, fderiv_const_apply]
  have hbound (i : Fin q) :
      1 ≤ ∑ j ∈ Finset.univ.erase i, curvatureRank (g j) (((billiard F Ω)^[j.val] s).1) := by
    have := curvature_rank_bound 2 (by decide) F hF Ω hΩ q hq D φ hC x hx hfix hderiv g
      (by simpa [hφx] using hg) i
    simpa [hφx] using this
  have hpos_of_sum (i : Fin q) :
      ∃ j ∈ Finset.univ.erase i, 0 < curvatureRank (g j) (((billiard F Ω)^[j.val] s).1) := by
    by_contra! hall
    have h0 : ∑ j ∈ Finset.univ.erase i, curvatureRank (g j) (((billiard F Ω)^[j.val] s).1) = 0 :=
      Finset.sum_eq_zero fun j hj => Nat.eq_zero_of_le_zero (hall j hj)
    linarith [hbound i]
  obtain ⟨j₁, _, hj₁_pos⟩ := hpos_of_sum ⟨0, hq⟩
  obtain ⟨j₂, hj₂_mem, hj₂_pos⟩ := hpos_of_sum j₁
  exact ⟨j₁, j₂, (Finset.mem_erase.mp hj₂_mem).1.symm, hj₁_pos, hj₂_pos⟩

end RankBound

end MinkowskiBilliard.V4
