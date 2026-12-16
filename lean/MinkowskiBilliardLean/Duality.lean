module

public import MinkowskiBilliardLean.SpecGate
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Module
public import Mathlib.Tactic.FieldSimp

/-! Support and strict separation from the native strong-convexity hypothesis. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff
namespace MinkowskiBilliard

variable {d : ℕ} {F : Gauge d} {x v w : V d}

theorem line_hasDerivAt (x v : V d) (t : ℝ) :
    HasDerivAt (fun r : ℝ => x + r • v) v t := by
  simpa using (((hasDerivAt_id' t).smul_const v).const_add x)

theorem ray_limit {g : V d → ℝ} (hg : DifferentiableAt ℝ g x) (v : V d) :
    Tendsto (fun t : ℝ => (g (x + t • v) - g x) / t) (𝓝[>] 0)
      (𝓝 (fderiv ℝ g x v)) := by
  have hx : HasFDerivAt g (fderiv ℝ g x) (x + (0:ℝ) • v) := by
    simpa using hg.hasFDerivAt
  simpa [Function.comp_def, div_eq_inv_mul] using
    (hx.comp_hasDerivAt 0 (line_hasDerivAt x v 0)).tendsto_slope_zero_right

theorem SmoothNorm.diff (hf : SmoothNorm F) (hv : v ≠ 0) : DifferentiableAt ℝ F v :=
  (hf.2.2 v hv).1.differentiableAt (by simp)

theorem unit_ne_zero (hv : F v = 1) : v ≠ 0 := by
  intro e
  simp [e] at hv

theorem SmoothNorm.euler (hf : SmoothNorm F) (hv : v ≠ 0) : momentum F v v = F v := by
  have hg : HasFDerivAt F (momentum F v) ((1:ℝ) • v) := by
    simpa [momentum] using (hf.diff hv).hasFDerivAt
  have h := hg.comp_hasDerivAt 1 ((hasDerivAt_id' (1:ℝ)).smul_const v)
  have h' : HasDerivAt (fun t : ℝ => t * F v) (momentum F v v) 1 := by
    rw [one_smul] at h
    apply h.congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds (show (0:ℝ) < 1 by norm_num)] with t ht
    simp [map_smul_eq_mul, Real.norm_eq_abs, abs_of_pos ht]
  simpa using h'.unique ((hasDerivAt_id' (1:ℝ)).mul_const (F v))

theorem SmoothNorm.support (hf : SmoothNorm F) (hv : v ≠ 0) (w : V d) :
    momentum F v w ≤ F w := by
  refine le_of_tendsto (ray_limit (hf.diff hv) w) ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : 0 < t := ht
  rw [div_le_iff₀ ht', sub_le_iff_le_add, mul_comm, add_comm _ (F v)]
  simpa [map_smul_eq_mul, Real.norm_eq_abs, abs_of_pos ht'] using map_add_le_add F v (t • w)

/-- On an open part of a line of constancy its direction is a null vector
of the Hessian, calculated by differentiating the line derivative once more. -/
theorem hessian_line_const {g : V d → ℝ} {t : ℝ} {c : ℝ}
    (hc : ∀ᶠ s : ℝ in 𝓝 t, g (x + s • v) = c ∧ ContDiffAt ℝ ∞ g (x + s • v)) :
    hessianDiag g (x + t • v) v = 0 := by
  have dg : ∀ᶠ s : ℝ in 𝓝 t, fderiv ℝ g (x + s • v) v = 0 := by
    filter_upwards [eventually_eventually_nhds.mpr hc] with s hs
    have he := hs.self_of_nhds.2.differentiableAt (by simp)
    exact (he.hasFDerivAt.comp_hasDerivAt s (line_hasDerivAt x v s)).unique
      ((hasDerivAt_const s c).congr_of_eventuallyEq (hs.mono fun r hr => hr.1))
  have dd : ContDiffAt ℝ 1 (fderiv ℝ g) (x + t • v) :=
    hc.self_of_nhds.2.fderiv_right (by simp)
  have h := (dd.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt t
    (line_hasDerivAt x v t)
  have he := (h.clm_apply (hasDerivAt_const t v)).unique
    ((hasDerivAt_const t (0:ℝ)).congr_of_eventuallyEq dg)
  simpa [hessianDiag] using he

/-- Equality in the support inequality at two unit vectors would make
the energy constant all along their chord. -/
theorem SmoothNorm.strict_support (hf : SmoothNorm F) (hv : F v = 1) (hw : F w = 1)
    (hne : v ≠ w) : momentum F v w < 1 := by
  have hv0 := unit_ne_zero hv
  refine lt_of_le_of_ne ((hf.support hv0 w).trans_eq hw) ?_
  intro e
  have he : momentum F v v = 1 := (hf.euler hv0).trans hv
  have line : ∀ t ∈ Ioo (0 : ℝ) 1, F (v + t • (w - v)) = 1 := by
    intro t ht
    apply le_antisymm
    · rw [show v + t • (w-v) = (1-t) • v + t • w by module]
      have h := F.convexOn.2 (mem_univ v) (mem_univ w) (sub_nonneg.mpr ht.2.le) ht.1.le
        (show 1-t+t = 1 by ring)
      simpa [hv, hw] using h
    · simpa [map_add, map_smul, map_sub, he, e] using hf.support hv0 (v + t • (w - v))
  have hm : (1/2 : ℝ) ∈ Ioo (0:ℝ) 1 := by constructor <;> norm_num
  have hh := (hf.2.2 _ (unit_ne_zero (line _ hm))).2 (w-v) (sub_ne_zero.mpr hne.symm)
  exact hh.ne' (hessian_line_const (c := (1:ℝ)^2 / 2) (by
    filter_upwards [isOpen_Ioo.mem_nhds hm] with t ht
    exact ⟨by rw [line t ht], (((hf.2.2 _ (unit_ne_zero (line t ht))).1.pow 2).div_const 2)⟩))

end MinkowskiBilliard
