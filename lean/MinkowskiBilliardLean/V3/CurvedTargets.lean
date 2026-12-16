module

public import MinkowskiBilliardLean.V3.ProjectiveCoefficients

/-! Curved targets cannot accumulate on the tangency locus. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff
namespace MinkowskiBilliard.V3.Planar.Projective

theorem frequently_deriv {g : ℝ → ℝ} (hg : ∀ᶠ t in 𝓝 0, ContinuousAt g t)
    (hz : ∃ᶠ t in 𝓝[≠] 0, g t = 0) : ∃ᶠ t in 𝓝[≠] 0, deriv g t = 0 := by
  have he : g 0 = 0 := isClosed_singleton.mem_of_frequently_of_tendsto
    hz (hg.self_of_nhds.continuousWithinAt.tendsto)
  apply frequently_iff.mpr
  intro U hu
  obtain ⟨V,hV,hsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hu
  obtain ⟨r,hr,hb⟩ := Metric.mem_nhds_iff.mp (inter_mem hV hg)
  obtain ⟨t,ht,hn,ht'⟩ := (hz.and_eventually (Eventually.and self_mem_nhdsWithin
    (mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds (0:ℝ) hr)))).exists
  have hh (y : ℝ) (hy : -r < y ∧ y < r) : y ∈ V ∧ ContinuousAt g y :=
    hb (by simpa [Metric.mem_ball,Real.dist_eq,abs_lt] using hy)
  simp only [Real.dist_eq,sub_zero,abs_lt] at ht'
  rcases lt_or_gt_of_ne (show t ≠ 0 from hn) with h|h
  · obtain ⟨u,hu,hv⟩ := exists_deriv_eq_zero h
      (show ContinuousOn g (Icc t 0) from fun y hy =>
        (hh y ⟨lt_of_lt_of_le ht'.1 hy.1,lt_of_le_of_lt hy.2 hr⟩).2.continuousWithinAt)
      (ht.trans he.symm)
    exact ⟨u,hsub ⟨(hh u ⟨ht'.1.trans hu.1,hu.2.trans hr⟩).1,hu.2.ne⟩,hv⟩
  obtain ⟨u,hu,hv⟩ := exists_deriv_eq_zero h
    (show ContinuousOn g (Icc 0 t) from fun y hy =>
      (hh y ⟨lt_of_lt_of_le (neg_neg_of_pos hr) hy.1,lt_of_le_of_lt hy.2 ht'.2⟩).2.continuousWithinAt)
    (he.trans ht.symm)
  exact ⟨u,hsub ⟨(hh u ⟨(neg_neg_of_pos hr).trans hu.1,hu.2.trans ht'.2⟩).1,hu.1.ne'⟩,hv⟩

theorem curved_lines {x y : ℝ → ℝ}
    (hx : ∀ᶠ t in 𝓝 0, ContDiffAt ℝ ∞ x t) (hy : ∀ᶠ t in 𝓝 0, ContDiffAt ℝ ∞ y t)
    (h : deriv x 0 * deriv (deriv y) 0 - deriv y 0 * deriv (deriv x) 0 ≠ 0)
    (a b c : ℝ) (hne : b ≠ 0 ∨ c ≠ 0) : ∀ᶠ t in 𝓝[≠] 0, a + b*x t + c*y t ≠ 0 := by
  let g := fun t => a + b*x t + c*y t
  have hg : ∀ᶠ t in 𝓝 0, ContinuousAt g t := by
    filter_upwards [hx,hy] with t ht hu
    exact (continuousAt_const.add (continuousAt_const.mul ht.continuousAt)).add
      (continuousAt_const.mul hu.continuousAt)
  have hd : deriv g =ᶠ[𝓝 0] fun t => b * deriv x t + c * deriv y t := by
    filter_upwards [hx,hy] with t ht hu
    exact ((((ht.differentiableAt (by simp)).hasDerivAt.const_mul b).const_add a).add
      ((hu.differentiableAt (by simp)).hasDerivAt.const_mul c)).deriv
  have dd {f : ℝ → ℝ} (hf : ContDiffAt ℝ ∞ f 0) : DifferentiableAt ℝ (deriv f) 0 :=
    ((hf.fderiv_right (m := 1) (by simp)).clm_apply contDiffAt_const).differentiableAt one_ne_zero
  have hd' := ((((dd hx.self_of_nhds).hasDerivAt.const_mul b).add
    ((dd hy.self_of_nhds).hasDerivAt.const_mul c)).congr_of_eventuallyEq hd).deriv
  by_contra hn
  have hz : ∃ᶠ t in 𝓝[≠] 0, g t = 0 := hn
  have h1 := hd.eq_of_nhds.symm.trans (deriv_zero_of_frequently_const hz)
  have h2 := hd'.symm.trans (deriv_zero_of_frequently_const (frequently_deriv hg hz))
  rcases hne with hb|hc
  · apply (mul_ne_zero hb h)
    linear_combination deriv (deriv y) 0 * h1 - deriv y 0 * h2
  apply (mul_ne_zero hc h)
  linear_combination deriv x 0 * h2 - deriv (deriv x) 0 * h1

theorem no_accumulation {x y g : ℝ → ℝ} {b c d : ℝ}
    (hx : ∀ᶠ t in 𝓝 0, ContDiffAt ℝ ∞ x t) (hy : ∀ᶠ t in 𝓝 0, ContDiffAt ℝ ∞ y t)
    (h : deriv x 0 * deriv (deriv y) 0 - deriv y 0 * deriv (deriv x) 0 ≠ 0)
    (hg : Normalized g b c d) :
    ∀ᶠ t in 𝓝[≠] 0, ∀ z B r u : ℝ, z ≠ 0 →
      ∃ m ≤ 5, iteratedDeriv m (field g (x t) (y t) z B r u) 0 ≠ 0 := by
  filter_upwards [avoid (curved_lines hx hy h) b c d] with t ht z B r u hz
  by_contra! he
  exact ht (constraints_of_field hg hz he)

end MinkowskiBilliard.V3.Planar.Projective
