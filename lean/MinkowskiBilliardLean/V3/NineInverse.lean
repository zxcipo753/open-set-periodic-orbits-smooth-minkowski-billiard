module

public import MinkowskiBilliardLean.V3.NineBounds

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff
namespace MinkowskiBilliard.Nine.Wide

open Smoothing

def big := Ioo (-0.021:ℝ) 0.021
def small := Ioo (-0.02:ℝ) 0.02

theorem bigB {s : ℝ} (hs : s ∈ big) : |s| ≤ 0.021 := (abs_lt.mpr hs).le

theorem small_sub : small ⊆ big := Ioo_subset_Ioo (by norm_num) (by norm_num)

theorem small_zero : (0:ℝ) ∈ small := by norm_num [small]

theorem tilt_continuous (i : Idx) : ContinuousOn (tilt i) big :=
  fun _ hs => (tilt_diff i (bigB hs)).continuousAt.continuousWithinAt

theorem tilt_inj (i : Idx) : InjOn (tilt i) big := by
  have h : ContinuousOn (deriv (tilt i)) big := fun _ hs =>
    (smooth_deriv (tilt_diff i (bigB hs))).continuousAt.continuousWithinAt
  by_cases hp : ∀ s ∈ big, 0 < deriv (tilt i) s
  · exact (strictMonoOn_of_deriv_pos (convex_Ioo _ _) (tilt_continuous i)
      (fun s hs => hp s (interior_subset hs))).injOn
  push Not at hp
  obtain ⟨s,hs,hp⟩ := hp
  apply StrictAntiOn.injOn
  refine strictAntiOn_of_deriv_neg (convex_Ioo _ _) (tilt_continuous i) ?_
  intro t ht
  by_contra! hne
  obtain ⟨z,hz,h0⟩ := isPreconnected_Ioo.intermediate_value hs (interior_subset ht) h
    (show (0:ℝ) ∈ Icc (deriv (tilt i) s) (deriv (tilt i) t) from ⟨hp,hne⟩)
  exact tilt_ne i (bigB hz) h0

theorem tilt_open (i : Idx) {s : Set ℝ} (ho : IsOpen s) (hs : s ⊆ big) :
    IsOpen (tilt i '' s) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro _ ⟨t,ht,rfl⟩
  have hb := bigB (hs ht)
  rw [← ((tilt_diff i hb).hasStrictDerivAt (by simp)).map_nhds_eq (tilt_ne i hb)]
  exact Filter.image_mem_map (ho.mem_nhds ht)

def invSlope (i : Idx) := invFunOn (tilt i) big

theorem inv_eq (i : Idx) {s : ℝ} (hs : s ∈ big) : invSlope i (tilt i s) = s :=
  (tilt_inj i).leftInvOn_invFunOn hs

theorem inv_diff (i : Idx) {s : ℝ} (hs : s ∈ big) :
    ContDiffAt ℝ ∞ (invSlope i) (tilt i s) := by
  have ht := tilt_diff i (bigB hs)
  have hn := tilt_ne i (bigB hs)
  have he : ∀ᶠ t in 𝓝 s, invSlope i (tilt i t) = t :=
    (isOpen_Ioo.eventually_mem hs).mono fun _ h => inv_eq i h
  have de := (ht.differentiableAt (by simp)).hasDerivAt.hasFDerivAt_equiv hn
  have hc := ht.to_localInverse de (by simp)
  exact hc.congr_of_eventuallyEq (((ht.hasStrictDerivAt (by simp)).hasStrictFDerivAt_equiv hn).localInverse_unique he)

def localH (i : Idx) (t : ℝ) := arc i (invSlope i t) (v i + t • Jv i)

theorem local_diff (i : Idx) {s : ℝ} (hs : s ∈ big) :
    ContDiffAt ℝ ∞ (localH i) (tilt i s) :=
  ((arc_smooth i).contDiffAt.comp _ (inv_diff i hs)).clm_apply
    (contDiffAt_const.add (contDiffAt_id.smul contDiffAt_const))

theorem local_match (i : Idx) {s : ℝ} (hs : s ∈ big) :
    localH i (tilt i s) = arc i s (ray i s) ∧
    deriv (localH i) (tilt i s) = arc i s (Jv i) := by
  refine ⟨by simp only [localH,inv_eq i hs,ray_tilt],?_⟩
  have d₁ : HasDerivAt (arc i) (M i (invSlope i (tilt i s))) (invSlope i (tilt i s)) :=
    ((arc_smooth i).differentiable (by simp) _).hasDerivAt
  have d₂ := d₁.scomp (tilt i s) ((inv_diff i hs).differentiableAt (by simp)).hasDerivAt
  have dr := (((hasDerivAt_id' (tilt i s)).smul_const (Jv i)).const_add (v i))
  have de : M i s (ray i s) = 0 :=
    (kernel_line i s (MJ_ne i (bigB hs)) _).mpr ⟨1,(one_smul _ _).symm⟩
  refine (d₂.clm_apply dr).deriv.trans ?_
  simp only [smul_apply,smul_eq_mul,comp_apply,inv_eq i hs,← ray_tilt,de,mul_zero,one_smul,zero_add]

theorem local_zero (i : Idx) : localH i 0 = 1 ∧ deriv (localH i) 0 = 0 := by
  have h := local_match i (small_sub small_zero)
  simp only [tilt_zero,ray_zero,arc_zero,innerSL_apply_apply,vv,real_inner_comm (Jv i),Jvv] at h
  exact h

theorem local_second (i : Idx) {s : ℝ} (hs : s ∈ big) :
    0 < deriv (deriv (localH i)) (tilt i s) := by
  have hd := ((smooth_deriv (local_diff i hs)).differentiableAt (by simp)).hasDerivAt
  have d₁ := hd.comp s ((tilt_diff i (bigB hs)).differentiableAt (by simp)).hasDerivAt
  have d₂ : HasDerivAt (arc i) (M i s) s := ((arc_smooth i).differentiable (by simp) _).hasDerivAt
  have he : ∀ᶠ t in 𝓝 s, deriv (localH i) (tilt i t) = arc i t (Jv i) :=
    (isOpen_Ioo.eventually_mem hs).mono fun _ h => (local_match i h).2
  have heq := d₁.unique ((d₂.clm_apply (hasDerivAt_const s (Jv i))).congr_of_eventuallyEq he)
  rw [map_zero,add_zero] at heq
  have hp := tilt_pos_on i (bigB hs)
  rw [← heq] at hp
  exact pos_of_mul_pos_left (show 0 < deriv (deriv (localH i)) (tilt i s) * (deriv (tilt i) s)^2 by
    linarith) (sq_nonneg _)

theorem local_first (i : Idx) {s : ℝ} (hs : s ∈ big) :
    |deriv (localH i) (tilt i s)| ≤ 0.017 := by
  rw [(local_match i hs).2]
  let f := fun t => arc i t (Jv i)
  have hf (t : ℝ) : HasDerivAt f (M i t (Jv i)) t := by
    simpa [M] using! ((arc_smooth i).differentiable (by simp) t).hasDerivAt.clm_apply
      (hasDerivAt_const t (Jv i))
  have hb (t : ℝ) (ht : t ∈ big) : ‖deriv f t‖ ≤ 0.76 := by
    rw [(hf t).deriv,MJ,Real.norm_eq_abs]
    exact (ma (ma (ma (ca (by norm_num : (0:ℝ) ≤ 2)) ba) ca') (B_box i (bigB ht)).2.le).trans
      (by norm_num)
  have he := (convex_Ioo _ _).norm_image_sub_le_of_norm_deriv_le
    (fun t _ => (hf t).differentiableAt) hb (small_sub small_zero) hs
  have h0 : f 0 = 0 := by unfold f; rw [arc_zero,innerSL_apply_apply,real_inner_comm,Jvv]
  rw [h0,sub_zero,sub_zero,Real.norm_eq_abs,Real.norm_eq_abs] at he
  exact he.trans (by linarith [bigB hs])

end MinkowskiBilliard.Nine.Wide
