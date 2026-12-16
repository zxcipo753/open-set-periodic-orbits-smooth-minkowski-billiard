module

public import MinkowskiBilliardLean.ShearedBall

/-! Implicit charts over a fixed projection and a two-point derivative estimate for the side of a wall. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff
namespace MinkowskiBilliard

namespace Shear

variable {d : ℕ} {w q : V d} {g : V d → ℝ}

def chart (w : V d) (g : V d → ℝ) (x : V d) := base w x + g x • w

theorem chart_smooth (w : V d) (hg : ContDiffAt ℝ ∞ g q) :
    ContDiffAt ℝ ∞ (chart w g) q :=
  (base w).contDiff.contDiffAt.add (hg.smul contDiffAt_const)

theorem chart_regular (hw : ‖w‖ = 1) (hg : ContDiffAt ℝ ∞ g q)
    (hn : fderiv ℝ g q w ≠ 0) :
    ∃ e : V d ≃L[ℝ] V d, HasFDerivAt (chart w g) (e : V d →L[ℝ] V d) q := by
  let D := base w + (fderiv ℝ g q).smulRight w
  have hi : Injective D := by
    apply (LinearMap.ker_eq_bot (f := D.toLinearMap)).mp
    apply LinearMap.ker_eq_bot'.mpr
    intro v hv
    change base w v + fderiv ℝ g q v • w = 0 at hv
    have h := congrArg (height w) hv
    rw [map_add,height_base hw,map_smul,unit_height hw,smul_eq_mul,mul_one,zero_add,map_zero] at h
    rw [h,zero_smul,add_zero] at hv
    have hs := split w v
    rw [hv,zero_add] at hs
    have h' := congrArg (fderiv ℝ g q) hs
    rw [map_smul,smul_eq_mul,h] at h'
    rw [(mul_eq_zero.mp h').resolve_right hn,zero_smul] at hs
    exact hs.symm
  have hs : Surjective D :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := D.toLinearMap) rfl).mp hi
  refine ⟨ContinuousLinearEquiv.ofBijective D (LinearMap.ker_eq_bot.mpr hi)
    (LinearMap.range_eq_top.mpr hs),?_⟩
  exact (base w).hasFDerivAt.add (((hg.differentiableAt (by simp)).hasFDerivAt).smul_const w)

theorem chart_inverse (hw : ‖w‖ = 1) (hz : g q = 0)
    (hg : ∀ᶠ x in 𝓝 q, ContDiffAt ℝ ∞ g x) (hn : fderiv ℝ g q w ≠ 0) :
    ∃ Y : V d → V d, Y (base w q) = q ∧
      ∀ᶠ x in 𝓝 (base w q), ContDiffAt ℝ ∞ Y x ∧ chart w g (Y x) = x := by
  obtain ⟨e,he⟩ := chart_regular hw hg.self_of_nhds hn
  have h := (chart_smooth w hg.self_of_nhds).hasStrictFDerivAt' he (by simp)
  let Y := h.localInverse (chart w g) e q
  have hl : ∀ᶠ x in 𝓝 q, Y (chart w g x) = x := h.eventually_left_inverse
  have hb : chart w g q = base w q := by simp [chart,hz]
  rw [← hb]
  refine ⟨Y,hl.self_of_nhds,?_⟩
  have hc : ContDiffAt ℝ 1 (fderiv ℝ g) q := hg.self_of_nhds.fderiv_right (by simp)
  have hd := (hc.continuousAt.clm_apply (continuousAt_const (y := w))).eventually
    (isOpen_ne.mem_nhds hn)
  rw [← h.map_nhds_eq_of_equiv,eventually_map]
  filter_upwards [hg,hd,eventually_eventually_nhds.mpr hl] with x hx hn' hl'
  refine ⟨?_,by rw [hl'.self_of_nhds]⟩
  obtain ⟨l,he'⟩ := chart_regular hw hx hn'
  have hc' := chart_smooth w hx
  exact (hc'.to_localInverse he' (by simp)).congr_of_eventuallyEq
    ((hc'.hasStrictFDerivAt' he' (by simp)).localInverse_unique hl')

theorem compare_sign {a b : ℝ} (h : |a-b| ≤ |b| / 2) : a < 0 ↔ b < 0 := by
  have h' := abs_le.mp h
  rcases le_or_gt 0 b with hb|hb
  · rw [abs_of_nonneg hb] at h'
    constructor <;> intro <;> linarith
  · rw [abs_of_neg hb] at h'
    constructor <;> intro <;> linarith

theorem graph_side (hw : ‖w‖ = 1) (hg : ContDiffAt ℝ ∞ g q)
    (hn : fderiv ℝ g q w ≠ 0) {Y : V d → V d} (hy : Tendsto Y (𝓝 q) (𝓝 q))
    (he : ∀ᶠ x in 𝓝 q, base w (Y x) = base w x ∧ g (Y x) = 0) :
    ∀ᶠ x in 𝓝 q, g x < 0 ↔ (height w x - height w (Y x)) * fderiv ℝ g q w < 0 := by
  have hp := (hg.hasStrictFDerivAt (by simp)).isLittleO.bound
    (half_pos (abs_pos.mpr hn))
  filter_upwards [he,(tendsto_id.prodMk_nhds hy).eventually hp] with x hx h
  have heq : x - Y x = (height w x - height w (Y x)) • w := by
    have ht := split w (Y x)
    rw [hx.1,base_apply] at ht
    rw [sub_smul]
    rw [sub_eq_iff_eq_add]
    conv_rhs => rhs; rw [← ht]
    abel
  simp only [id_eq,hx.2,sub_zero,heq,map_smul,smul_eq_mul,norm_smul,hw,mul_one,Real.norm_eq_abs] at h
  apply compare_sign
  rw [abs_mul]
  linarith

end Shear
end MinkowskiBilliard
