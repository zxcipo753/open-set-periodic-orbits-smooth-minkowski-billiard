module

public import MinkowskiBilliardLean.V3.NineClip

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff
namespace MinkowskiBilliard.Nine.Wide

open Smoothing

/-- Saturate the argument of the slope and add a small strictly
increasing correction in the part discarded by saturation. -/
theorem global_slope (i : Idx) :
    ∃ q : ℝ → ℝ, ContDiff ℝ ∞ q ∧ (∀ t, 0 < deriv q t ∧ |q t| ≤ 0.02) ∧
      EqOn q (deriv (localH i)) (tilt i '' small) := by
  obtain ⟨g,hg,hd,hs,he⟩ := trim_exists i
  let q := fun t : ℝ => deriv (localH i) (g t) + 0.003 * deriv circ (t-g t)
  have hl : ContDiff ℝ ∞ (fun t => deriv (localH i) (g t)) := by
    apply contDiff_iff_contDiffAt.mpr
    intro t
    apply ContDiffAt.comp (f := g) (g := deriv (localH i)) t _ hg.contDiffAt
    obtain ⟨s,h,h'⟩ := hs t
    rw [← h']
    exact smooth_deriv (local_diff i h)
  have hc := (contDiff_infty_iff_deriv.mp circ_smooth).2
  refine ⟨q, hl.add (contDiff_const.mul (hc.comp (contDiff_id.sub hg))),fun t => ?_,fun t ht => ?_⟩
  · obtain ⟨s,h,h'⟩ := hs t
    have h₁ : ContDiffAt ℝ ∞ (deriv (localH i)) (g t) := by
      rw [← h']; exact smooth_deriv (local_diff i h)
    have h₂ : 0 < deriv (deriv (localH i)) (g t) := by rw [← h']; exact local_second i h
    have h₃ : |deriv (localH i) (g t)| ≤ 0.017 := by rw [← h']; exact local_first i h
    have hb (z : ℝ) : |deriv circ z| ≤ 1 := by
      rw [(circ_deriv z).deriv, abs_div,abs_of_pos (circ_pos z),div_le_one (circ_pos z)]
      nlinarith [sq_abs z,circ_sq z,circ_pos z]
    refine ⟨?_,(aa h₃ (ma (ca (by norm_num : (0:ℝ) ≤ 0.003)) (hb _))).trans (by norm_num)⟩
    have dg := (hg.differentiable (by simp) t).hasDerivAt
    have dq := (((h₁.differentiableAt (by simp)).hasDerivAt.comp t dg).add
      (((circ_second _).comp t ((hasDerivAt_id' t).sub dg)).const_mul 0.003))
    refine dq.deriv.symm ▸ ?_
    have hp := div_pos one_pos (pow_pos (circ_pos (t - g t)) 3)
    rcases (hd t).1.eq_or_lt with ht|ht
    · rw [← ht,mul_zero,sub_zero,mul_one,zero_add]
      exact mul_pos (by norm_num) hp
    · exact add_pos_of_pos_of_nonneg (mul_pos h₂ ht) (mul_nonneg (by norm_num)
        (mul_nonneg hp.le (sub_nonneg.mpr (hd t).2)))
  · simp [q,he t ht,circ_slope]

theorem global_profile (i : Idx) :
    ∃ u : ℝ → ℝ, ContDiff ℝ ∞ u ∧ (∀ t, 0 < deriv (deriv u) t ∧ |u t-1| ≤ 0.02*|t|) ∧
      EqOn u (localH i) (tilt i '' small) ∧
      EqOn (deriv u) (deriv (localH i)) (tilt i '' small) := by
  obtain ⟨q,hq,hd,he⟩ := global_slope i
  let u := fun x => 1 + primitive q x
  have hu : ContDiff ℝ ∞ u := contDiff_const.add (smooth_primitive hq)
  have h0 : u 0 = 1 := by simp [u,primitive]
  have du : deriv u = q := funext fun t =>
    ((primitive_deriv hq.continuous t).const_add 1).deriv
  refine ⟨u,hu,fun t => ⟨by rw [du]; exact (hd t).1,?_⟩,?_,by rwa [du]⟩
  · have hb (s : ℝ) (_ : s ∈ (univ : Set ℝ)) : ‖deriv u s‖ ≤ 0.02 := by
      rw [du,Real.norm_eq_abs]
      exact (hd s).2
    simpa [Real.norm_eq_abs,h0] using convex_univ.norm_image_sub_le_of_norm_deriv_le
      (fun s _ => hu.differentiable (by simp) s) hb (mem_univ 0) (mem_univ t)
  · have hc : IsPreconnected (tilt i '' small) :=
      isPreconnected_Ioo.image _ ((tilt_continuous i).mono small_sub)
    have hz : (0:ℝ) ∈ tilt i '' small := ⟨0,small_zero,tilt_zero i⟩
    refine (tilt_open i isOpen_Ioo small_sub).eqOn_of_deriv_eq hc
      (hu.differentiable (by simp)).differentiableOn ?_ (by rwa [du]) hz
      (h0.trans (local_zero i).1.symm)
    rintro _ ⟨t,ht,rfl⟩
    exact ((local_diff i (small_sub ht)).differentiableAt (by simp)).differentiableWithinAt

theorem circ_support (t : ℝ) : 0.99 + 0.14*|t| ≤ circ t := by
  nlinarith [sq_nonneg (0.99*|t| - 0.14), sq_abs t,circ_sq t,circ_pos t,sq_nonneg t]

theorem extend (i : Idx) :
    ∃ H : ℝ → ℝ, StrongProfile H ∧ (∀ s ∈ small, H (tilt i s) = arc i s (ray i s) ∧
      deriv H (tilt i s) = arc i s (Jv i)) ∧ ∀ t, 0.15 ≤ |t| → H t = 0.998*circ t := by
  obtain ⟨u,hu,hd,hu',hd'⟩ := global_profile i
  let w := fun t => 0.998*circ t
  have hw : StrongProfile w := scaled_circ _ (by norm_num)
  have hn : (0:ℝ) < 0.0005 := by norm_num
  refine ⟨blend 0.0005 u w, blend_profile hn hu (fun t => (hd t).1) hw,?_,?_⟩
  · intro s hs
    have ht := tilt_box i (bigB (small_sub hs))
    have he : blend 0.0005 u w =ᶠ[𝓝 (tilt i s)] u := by
      filter_upwards [continuous_abs.continuousAt.eventually (gt_mem_nhds ht)] with t h
      have hc : circ t ≤ 1.0003 := by
        change |t| < 0.023 at h
        nlinarith [sq_abs t,circ_sq t,circ_pos t,abs_nonneg t]
      apply blend_left hn
      change |t| < 0.023 at h
      unfold w
      linarith [(abs_le.mp (hd t).2).1]
    have hj : tilt i s ∈ tilt i '' small := ⟨_,hs,rfl⟩
    have hm := local_match i (small_sub hs)
    exact ⟨he.eq_of_nhds.trans ((hu' hj).trans hm.1),he.deriv_eq.trans ((hd' hj).trans hm.2)⟩
  · intro t ht
    apply blend_right (w := w) hn
    unfold w
    linarith [circ_support t,(abs_le.mp (hd t).2).2]

theorem on_cap {H : ℝ → ℝ} (hh : StrongProfile H)
    (he : ∀ t, 0.15 ≤ |t| → H t = 0.998*circ t) {t : ℝ} (ht : |t| ≤ 0.15) : H t ≤ 1.01 := by
  have hd := hh.1.differentiable (by simp)
  have hd' := (contDiff_infty_iff_deriv.mp hh.1).2.differentiable (by simp)
  have hc : ConvexOn ℝ univ H := convexOn_of_deriv2_nonneg convex_univ
    hh.1.continuous.continuousOn hd.differentiableOn hd'.differentiableOn
    (fun x _ => (hh.2 x).2.le)
  have hl (x : ℝ) (hx : |x| = 0.15) : H x ≤ 1.01 := by
    rw [he x hx.ge]
    nlinarith [circ_sq x,sq_abs x,circ_pos x]
  exact (hc.le_max_of_mem_Icc (mem_univ _) (mem_univ _) (abs_le.mp ht)).trans
    (max_le (hl _ (by norm_num)) (hl _ (by norm_num)))

end MinkowskiBilliard.Nine.Wide
