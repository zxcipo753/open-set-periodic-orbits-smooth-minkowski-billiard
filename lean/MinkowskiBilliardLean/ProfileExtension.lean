module

public import MinkowskiBilliardLean.ProfileJoin

/-! Extension of any finite collection of strictly convex profile germs with the same exterior circle. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff
namespace MinkowskiBilliard

namespace Smoothing
open Real

theorem flatten {h : ℝ → ℝ} (hh : Germ h) {a η : ℝ} (ha : 0 < a)
    (hk : a < deriv (deriv h) 0) (hη : 0 < η) :
    ∃ u : ℝ → ℝ, ContDiff ℝ ∞ u ∧ u =ᶠ[𝓝 0] h ∧
      ∀ t, 0 < deriv (deriv u) t ∧ u t ≤ 1 - a + (a+η)*circ t := by
  let f := fun t => a * circ t
  have hf : StrongProfile f := scaled_circ _ ha
  have df : deriv f = fun t => a * deriv circ t := funext fun t =>
    ((circ_smooth.differentiable (by simp) t).hasDerivAt.const_mul a).deriv
  have df₀ : deriv f 0 = 0 := by simp [df,circ_slope]
  have df₂ : deriv (deriv f) 0 = a := by
    rw [df,((circ_second 0).const_mul a).deriv,circ_at_zero]
    ring
  let g := h - f
  have hg : ∀ᶠ t in 𝓝 (0:ℝ), ContDiffAt ℝ ∞ g t :=
    hh.1.mono fun t ht => ht.sub hf.1.contDiffAt
  have dg : deriv g =ᶠ[𝓝 0] deriv h - deriv f :=
    hh.1.mono fun t ht => deriv_sub (ht.differentiableAt (by simp))
      (hf.1.differentiable (by simp) t)
  have dg₀ : deriv g 0 = 0 := by rw [dg.eq_of_nhds,Pi.sub_apply,df₀,hh.2.2.1,sub_zero]
  have dg₂ : 0 < deriv (deriv g) 0 := by
    rw [dg.deriv_eq, deriv_sub ((smooth_deriv hh.1.self_of_nhds).differentiableAt (by simp))
      ((smooth_deriv hf.1.contDiffAt).differentiableAt (by simp)), df₂]
    exact sub_pos.mpr hk
  obtain ⟨P,hp,he,hb⟩ := extend_slope hg dg₀ dg₂ hη
  refine ⟨P + f,hp.add hf.1,?_,fun t => ⟨?_,?_⟩⟩
  · filter_upwards [he] with t ht
    simp [ht,g]
  · have hd : deriv (P+f) = deriv P + deriv f := funext fun x =>
      deriv_add (hp.differentiable (by simp) x) (hf.1.differentiable (by simp) x)
    rw [hd,deriv_add ((smooth_deriv hp.contDiffAt).differentiableAt (by simp))
      ((smooth_deriv hf.1.contDiffAt).differentiableAt (by simp))]
    exact add_pos_of_nonneg_of_pos (hb t).1 (hf.2 t).2
  · have hu := (abs_le.mp (hb t).2).2
    have hc : |t| ≤ circ t := by nlinarith [sq_abs t, circ_sq t,circ_pos t]
    simp only [g, Pi.sub_apply,hh.2.1,f,circ_at_zero] at hu
    change P t + a*circ t ≤ _
    linarith [mul_le_mul_of_nonneg_left hc hη.le]

theorem extend_profiles {ι : Type} [Fintype ι] (h : ι → ℝ → ℝ) (hh : ∀ i, Germ (h i))
    {r : ℝ} (hr : 0 < r) :
    ∃ c : ℝ, 0 < c ∧ ∃ H : ι → ℝ → ℝ, ∀ i, StrongProfile (H i) ∧
      H i =ᶠ[𝓝 0] h i ∧ ∀ t, r ≤ |t| → H i t = c * circ t := by
  have he : ∀ᶠ a in 𝓝[>] (0:ℝ), ∀ i, a < deriv (deriv (h i)) 0 :=
    eventually_all.mpr fun i => mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (hh i).2.2.2)
  obtain ⟨a,ha,ha₁,ha₂⟩ := ((show ∀ᶠ x in 𝓝[>] (0:ℝ), 0 < x from self_mem_nhdsWithin).and
    ((show ∀ᶠ x in 𝓝[>] (0:ℝ), x < 1 from mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one)).and he)).exists
  change 0 < a at ha
  change a < 1 at ha₁
  have hcr : 1 < circ r := by nlinarith [circ_sq r,circ_pos r]
  have hlim : ContinuousAt (fun η : ℝ => (1 - a - 4*η) * circ r) 0 := by fun_prop
  have hgap : 1-a < (1-a-4*0)*circ r := by nlinarith
  have he' : ∀ᶠ η in 𝓝[>] (0:ℝ), 1-a < (1-a-4*η)*circ r :=
    mem_nhdsWithin_of_mem_nhds (hlim.eventually (lt_mem_nhds hgap))
  obtain ⟨η,hη,hg⟩ := ((show ∀ᶠ x in 𝓝[>] (0:ℝ), 0 < x from self_mem_nhdsWithin).and he').exists
  change 0 < η at hη
  have hpos : 0 < 1-a-4*η := pos_of_mul_pos_left (by linarith : 0 < (1-a-4*η)*circ r)
    (circ_pos r).le
  let c := 1 - 2*η
  have hc : 0 < c := by unfold c; linarith
  let w := fun t => c * circ t
  have hw : StrongProfile w := scaled_circ _ hc
  choose u hu heq hbu using fun i => flatten (hh i) ha (ha₂ i) hη
  refine ⟨c,hc,fun i => blend η (u i) w, fun i =>
    ⟨blend_profile hη (hu i) (fun t => (hbu i t).1) hw,?_,?_⟩⟩
  · have h0 : η < u i 0 - w 0 := by
      rw [(heq i).eq_of_nhds,(hh i).2.1]
      simp only [w,c,circ_at_zero]
      linarith
    have hnear := ((hu i).continuous.sub hw.1.continuous).continuousAt
      (x := 0) |>.eventually (lt_mem_nhds h0)
    filter_upwards [hnear,heq i] with t ht hi
    exact (blend_left hη (le_of_lt ht)).trans hi
  · intro t ht
    apply blend_right (w := w) hη
    have hct : circ r ≤ circ t := by
      nlinarith [circ_sq t,circ_sq r,circ_pos t,circ_pos r,sq_abs t]
    have hcg := hg.trans_le (mul_le_mul_of_nonneg_left hct hpos.le)
    change η ≤ (1-2*η)*circ t - u i t
    linarith [(hbu i t).2,mul_le_mul_of_nonneg_left (circ_ge t) hη.le]

end Smoothing
end MinkowskiBilliard
