module

public import MinkowskiBilliardLean.V3.NineInverse

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff
namespace MinkowskiBilliard.Nine.Wide

open Smoothing Real

def trim (a d r x : ℝ) := x + r*ramp ((a-x)/r) - r*ramp ((x-d)/r)

theorem trim_diff (a d r : ℝ) : ContDiff ℝ ∞ (trim a d r) :=
  (contDiff_id.add (contDiff_const.mul (ramp_smooth.comp
    ((contDiff_const.sub contDiff_id).div_const r)))).sub
    (contDiff_const.mul (ramp_smooth.comp ((contDiff_id.sub contDiff_const).div_const r)))

theorem trim_rate {a d r : ℝ} (h : a ≤ d) (hr : 0 < r) (x : ℝ) :
    deriv (trim a d r) x ∈ Icc (0:ℝ) 1 := by
  have h₁ := ((ramp_deriv _).comp x (((hasDerivAt_id' x).const_sub a).div_const r)).const_mul r
  have h₂ := ((ramp_deriv _).comp x (((hasDerivAt_id' x).sub_const d).div_const r)).const_mul r
  have hd : deriv (trim a d r) x =
      1 - smoothTransition ((a-x)/r) - smoothTransition ((x-d)/r) := by
    refine ((hasDerivAt_id' x).add h₁ |>.sub h₂).deriv.trans ?_
    field_simp
    ring
  rw [hd]
  constructor
  · rcases le_total a x with ha|ha
    · rw [smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
        (sub_nonpos.mpr ha) hr.le)]
      linarith [smoothTransition.le_one ((x-d)/r)]
    · rw [smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
        (sub_nonpos.mpr (ha.trans h)) hr.le)]
      linarith [smoothTransition.le_one ((a-x)/r)]
  · linarith [smoothTransition.nonneg ((x-d)/r),smoothTransition.nonneg ((a-x)/r)]

theorem trim_range {a d r : ℝ} (had : a ≤ d) (hr : 0 < r) (x : ℝ) :
    trim a d r x ∈ Icc (a-r) (d+r) := by
  have hg (z : ℝ) : z-r ≤ r*ramp (z/r) := by
    rcases le_total z r with h|h
    · exact (sub_nonpos.mpr h).trans (mul_nonneg hr.le (ramp_nonneg _))
    have hh := congrArg (fun y => r*y) (ramp_linear le_rfl ((one_le_div hr).mpr h))
    simp only [mul_sub,mul_div_cancel₀ _ hr.ne',mul_one] at hh
    linarith [mul_nonneg hr.le (ramp_nonneg 1)]
  have he (z : ℝ) (hz : 0 ≤ z) : r*ramp (z/r) ≤ z := by
    have hh := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) (div_nonneg hz hr.le)
      (smoothTransition.continuous.intervalIntegrable 0 (z/r))
      (continuous_const.intervalIntegrable 0 (z/r)) (fun x _ => smoothTransition.le_one x)
    have ht : ramp (z/r) ≤ z/r := by simpa [ramp,primitive] using hh
    rw [mul_comm]
    exact (le_div_iff₀ hr).mp ht
  unfold trim
  constructor
  · by_cases h : x ≤ d
    · rw [ramp_vanish (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) hr.le)]
      linarith [hg (a-x)]
    · have h' : d ≤ x := le_of_not_ge h
      have h₁ := he (x-d) (sub_nonneg.mpr h')
      have h₂ := mul_nonneg hr.le (ramp_nonneg ((a-x)/r))
      linarith
  · by_cases h : a ≤ x
    · rw [ramp_vanish (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) hr.le)]
      linarith [hg (x-d)]
    · have h' : x ≤ a := le_of_not_ge h
      have h₁ := he (a-x) (sub_nonneg.mpr h')
      have h₂ := mul_nonneg hr.le (ramp_nonneg ((x-d)/r))
      linarith

theorem trim_eq {a d r x : ℝ} (hr : 0 < r) (h : x ∈ Icc a d) : trim a d r x = x := by
  rw [trim,ramp_vanish (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h.1) hr.le),
    ramp_vanish (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h.2) hr.le)]
  ring

theorem trim_exists (i : Idx) :
    ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ (∀ x, deriv g x ∈ Icc (0:ℝ) 1) ∧
      (∀ x, g x ∈ tilt i '' big) ∧ ∀ x ∈ tilt i '' small, g x = x := by
  let K := tilt i '' Icc (-0.02) 0.02
  have hk : Icc (-0.02:ℝ) 0.02 ⊆ big := Icc_subset_Ioo (by norm_num) (by norm_num)
  have hc : IsCompact K := isCompact_Icc.image_of_continuousOn ((tilt_continuous i).mono hk)
  have hn : K.Nonempty := ⟨_,0,by norm_num,rfl⟩
  obtain ⟨a,ha⟩ := hc.exists_isLeast hn
  obtain ⟨d,hd⟩ := hc.exists_isGreatest hn
  have ho := tilt_open i (show IsOpen big from isOpen_Ioo) Subset.rfl
  have hu : K ⊆ tilt i '' big := image_mono hk
  have hl : ∀ᶠ r in 𝓝[>] (0:ℝ), a-r ∈ tilt i '' big :=
    mem_nhdsWithin_of_mem_nhds ((continuousAt_const.sub continuousAt_id).eventually
      (ho.mem_nhds (by simpa using hu ha.1 : a-0 ∈ tilt i '' big)))
  have hr : ∀ᶠ r in 𝓝[>] (0:ℝ), d+r ∈ tilt i '' big :=
    mem_nhdsWithin_of_mem_nhds ((continuousAt_const.add continuousAt_id).eventually
      (ho.mem_nhds (by simpa using hu hd.1 : d+0 ∈ tilt i '' big)))
  obtain ⟨r,hr₀,ha',hd'⟩ := ((show ∀ᶠ r in 𝓝[>] (0:ℝ), 0 < r from self_mem_nhdsWithin).and
    (hl.and hr)).exists
  have hc' : IsPreconnected (tilt i '' big) := isPreconnected_Ioo.image _ (tilt_continuous i)
  refine ⟨trim a d r,trim_diff _ _ _,trim_rate (ha.2 hd.1) hr₀,
    fun x => hc'.Icc_subset ha' hd' (trim_range (ha.2 hd.1) hr₀ x),?_⟩
  intro x hx
  have hv : x ∈ K := image_mono Ioo_subset_Icc_self hx
  exact trim_eq hr₀ ⟨ha.2 hv,hd.2 hv⟩

end MinkowskiBilliard.Nine.Wide
