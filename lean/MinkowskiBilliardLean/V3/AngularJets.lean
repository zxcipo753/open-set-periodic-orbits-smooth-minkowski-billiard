module

public import MinkowskiBilliardLean.V3.NormStability
public import MinkowskiBilliardLean.V3.JetAvoidance
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-! Localized even homogeneous functions with independent angular jets. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function Real
open scoped ContDiff
namespace MinkowskiBilliard.V3.Planar

theorem direction_smooth : ContDiff ℝ ∞ direction := by
  apply contDiff_euclidean.mpr
  intro i
  fin_cases i
  · exact contDiff_cos
  · exact contDiff_sin

theorem direction_norm (t : ℝ) : ‖direction t‖ = 1 := by
  rw [EuclideanSpace.norm_eq,Fin.sum_univ_two]
  simp [direction,sq_abs,Real.cos_sq_add_sin_sq]

theorem direction_ne (t : ℝ) : direction t ≠ 0 :=
  norm_ne_zero_iff.mp ((direction_norm t).trans_ne one_ne_zero)

def Separate (θ : Fin 3 → ℝ) := Pairwise fun i j =>
  direction (θ i) ≠ direction (θ j) ∧ direction (θ i) ≠ -direction (θ j)

structure Variation (f : P → ℝ) : Prop where
  hom : Homogeneous f
  smooth : ∀ x, x ≠ 0 → ContDiffAt ℝ ∞ f x

theorem Variation.angular {f : P → ℝ} (hf : Variation f) : ContDiff ℝ ∞ (f ∘ direction) :=
  contDiff_iff_contDiffAt.mpr fun t =>
    (hf.smooth _ (direction_ne t)).comp t direction_smooth.contDiffAt

theorem norm_variation {F : Gauge 2} (hF : SmoothNorm F) : Variation F :=
  ⟨fun a x => map_smul_eq_mul F a x,fun _ hx => (hF.2.2 _ hx).1⟩

def radial (x : P) := ‖x‖⁻¹ • x

theorem radial_dir (t : ℝ) : radial (direction t) = direction t := by
  rw [radial,direction_norm,inv_one,one_smul]

theorem radial_smooth {x : P} (hx : x ≠ 0) : ContDiffAt ℝ ∞ radial x :=
  ((contDiffAt_norm ℝ hx).inv (norm_ne_zero_iff.mpr hx)).smul contDiffAt_id

theorem radial_smul (x : P) {a : ℝ} (ha : 0 < a) : radial (a • x) = radial x := by
  rw [radial,norm_smul,Real.norm_of_nonneg ha.le,mul_inv_rev,smul_smul,mul_assoc,
    inv_mul_cancel₀ ha.ne',mul_one,radial]

def extendEven (f : P → ℝ) (x : P) := ‖x‖ * (f (radial x) + f (-(radial x)))

theorem extendEven_variation {f : P → ℝ} (hf : ContDiff ℝ ∞ f) : Variation (extendEven f) := by
  constructor
  · intro a x
    rcases lt_trichotomy a 0 with ha|rfl|ha
    · have h : radial (a • x) = -radial x := by
        have h' := radial_smul x (neg_pos.mpr ha)
        rw [neg_smul,radial,norm_neg,smul_neg,← radial] at h'
        exact neg_eq_iff_eq_neg.mp h'
      simp only [extendEven,h,norm_smul,neg_neg]
      ring
    · simp [extendEven]
    rw [extendEven,norm_smul,radial_smul x ha,extendEven,mul_assoc]
  intro x hx
  exact (contDiffAt_norm ℝ hx).mul
    ((hf.contDiffAt.comp x (radial_smooth hx)).add
      (hf.contDiffAt.comp x (radial_smooth hx).neg))

def sine (a : ℝ) (x : P) := Real.cos a * x 1 - Real.sin a * x 0

theorem sine_smooth (a : ℝ) : ContDiff ℝ ∞ (sine a) := by
  exact (contDiff_const.mul (EuclideanSpace.proj (1 : Fin 2) : P →L[ℝ] ℝ).contDiff).sub
    (contDiff_const.mul (EuclideanSpace.proj (0 : Fin 2) : P →L[ℝ] ℝ).contDiff)

theorem sine_dir (a t : ℝ) : sine a (direction t) = Real.sin (t-a) := by
  simp [sine,direction,Real.sin_sub,mul_comm]

/-- At one direction, equal the requested centered monomial. Vanish on
neighborhoods of a finite collection of other unit vectors. -/
theorem local_power (a : ℝ) (m : ℕ) {K : Set P} (hk : K.Finite) (hn : direction a ∉ K) :
    ∃ f : P → ℝ, ContDiff ℝ ∞ f ∧
      (∀ᶠ t in 𝓝 a, f (direction t) = (t-a)^m) ∧
      ∀ y ∈ K, ∀ᶠ x in 𝓝 y, f x = 0 := by
  let p := direction a
  have ha : sine a p = 0 := by simp [p,sine_dir]
  have hc := (sine_smooth a).continuous
  have hnear : ∀ᶠ x in 𝓝 p, x ∈ Kᶜ ∧ |sine a x| < 1 :=
    Eventually.and (hk.isClosed.isOpen_compl.mem_nhds hn)
      (hc.abs.continuousAt.eventually (gt_mem_nhds (by simp [ha])))
  obtain ⟨r,hr,hr'⟩ := Metric.mem_nhds_iff.mp hnear
  let b := fun x : P => ‖x-p‖^2
  let f := fun x : P => Smoothing.cutoff ((r/2)^2) (b x) * (arcsin (sine a x))^m
  have hb : ContDiff ℝ ∞ b := (contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)
  have hz (y : P) (hy : r/2 < dist y p) : ∀ᶠ x in 𝓝 y, f x = 0 := by
    filter_upwards [(continuous_id.dist continuous_const).continuousAt.eventually
      (lt_mem_nhds hy)] with x hx
    have hh : (r/2)^2 ≤ |b x| := by
      rw [show b x = dist x p ^ 2 by rw [dist_eq_norm],abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (by positivity) (le_of_lt hx) _
    dsimp only [f]
    rw [Smoothing.cutoff_zero (by positivity) hh,zero_mul]
  refine ⟨f,contDiff_iff_contDiffAt.mpr fun y => ?_,?_,?_⟩
  · by_cases hy : y ∈ Metric.ball p r
    · obtain ⟨hl,hu⟩ := abs_lt.mp (hr' hy).2
      exact ((Smoothing.cutoff_smooth _).comp hb).contDiffAt.mul
        (((Real.contDiffAt_arcsin hl.ne' hu.ne).comp y (sine_smooth a).contDiffAt).pow m)
    have h : r ≤ dist y p := le_of_not_gt hy
    exact contDiffAt_const.congr_of_eventuallyEq (hz y (by linarith))
  · have hlim : Tendsto (b ∘ direction) (𝓝 a) (𝓝 0) :=
      ((hb.continuous.comp direction_smooth.continuous).tendsto a).mono_right (by simp [b,p])
    have hsub : Tendsto (fun t => t-a) (𝓝 a) (𝓝 0) :=
      ((continuous_id.sub continuous_const).tendsto a).mono_right (by simp)
    filter_upwards [hlim.eventually (Smoothing.cutoff_one ((r/2)^2)),
      hsub.eventually (Ioo_mem_nhds (show -(π/2) < 0 by linarith [Real.pi_pos])
        (show (0:ℝ) < π/2 by linarith [Real.pi_pos]))] with t ht ht'
    change Smoothing.cutoff _ (b (direction t)) = 1 at ht
    dsimp only [f]
    rw [ht,one_mul,sine_dir,Real.arcsin_sin ht'.1.le ht'.2.le]
  intro y hy
  have h : r ≤ dist y p := le_of_not_gt fun h => (hr' h).1 hy
  exact hz y (by linarith)


theorem basis_power {θ : Fin 3 → ℝ} (h : Separate θ) (i : Fin 3) (m : Fin 13) :
    ∃ f : P → ℝ, Variation f ∧ ∀ j k, jetValues f θ j k =
      if i = j ∧ m = k then (m.val.factorial : ℝ) else 0 := by
  let u := fun j => direction (θ j)
  let K := (u '' {j | i ≠ j}) ∪ range (fun j => -u j)
  have hk : K.Finite := ((Set.toFinite _).image u).union (finite_range _)
  have hn : u i ∉ K := by
    rintro (⟨j,hj,he⟩|⟨j,he⟩)
    · exact (h hj).1 he.symm
    by_cases e : i = j
    · subst j
      have hz : (2:ℝ) • u i = 0 := by rw [two_smul,← neg_eq_iff_add_eq_zero]; exact he
      exact direction_ne (θ i) ((smul_eq_zero.mp hz).resolve_left two_ne_zero)
    exact (h e).2 he.symm
  obtain ⟨g,hg,he,hz⟩ := local_power (θ i) m.val hk hn
  refine ⟨extendEven g,extendEven_variation hg,fun j k => ?_⟩
  have hneg : ∀ᶠ t in 𝓝 (θ j), g (-direction t) = 0 :=
    direction_smooth.continuous.neg.continuousAt.eventually (hz _ (Or.inr ⟨j,rfl⟩))
  by_cases hij : i = j
  · subst j
    have heq : extendEven g ∘ direction =ᶠ[𝓝 (θ i)] fun t => (t-θ i)^m.val := by
      filter_upwards [he,hneg] with t ht hn
      rw [comp_apply,extendEven,radial_dir,direction_norm,hn,ht,add_zero,one_mul]
    unfold jetValues
    rw [heq.iteratedDeriv_eq k.val,iteratedDeriv_comp_sub_const k.val (fun t => t^m.val)]
    simp only [sub_self,iteratedDeriv_fun_pow_zero]
    simp [Fin.val_inj,eq_comm]
  have heq : extendEven g ∘ direction =ᶠ[𝓝 (θ j)] fun _ => (0:ℝ) := by
    filter_upwards [hneg,direction_smooth.continuous.continuousAt.eventually
      (hz _ (Or.inl ⟨j,hij,rfl⟩))] with t hn ht
    simp only [comp_apply,extendEven,radial_dir,hn,ht,add_zero,mul_zero]
  unfold jetValues
  rw [heq.iteratedDeriv_eq k.val]
  simp [hij]

end MinkowskiBilliard.V3.Planar
