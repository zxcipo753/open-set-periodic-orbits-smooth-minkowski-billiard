module

public import MinkowskiBilliardLean.CompactJets
public import MinkowskiBilliardLean.Cutoff

/-! Stability of strict Hessian positivity on a ball and extension by a fixed smooth cutoff. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff
namespace MinkowskiBilliard

namespace Circular

open Real

variable {d : ℕ} {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {H : P → V d → ℝ} {v x : V d} {r ε : ℝ} {k : ℕ}

open Caps Shear Smoothing

theorem strong_near (h : ContDiffAt ℝ ∞ (uncurry H) (0,x)) (h₀ : H 0 = bowl 1)
    (hs : ∀ᶠ z in 𝓝 ((0:P),x), ContDiffAt ℝ ∞ (uncurry H) z) :
    ∀ᶠ z in 𝓝 ((0:P),x), 0 < H z.1 z.2 ∧ StrongAt (H z.1) z.2 := by
  have hb : 0 < bowl 1 x ∧ StrongAt (bowl 1) x := ⟨bowl_pos one_pos _,bowl_strong one_pos _⟩
  rw [← h₀] at hb
  let R := fun z : (P × V d) × V d => 0 < hessianDiag (H z.1.1) z.1.2 z.2
  have hc (u : V d) (hu : u ∈ Metric.sphere (0:V d) 1) :
      ∀ᶠ z in 𝓝 (((0:P),x),u), R z := by
    have ht := partial_smooth (h := fun p => fderiv ℝ (H p)) (z := ((0:P),x)) (partial_smooth h)
    have hh := ((ht.continuousAt.comp (f := Prod.fst) (continuousAt_fst (p := (((0:P),x),u)))).clm_apply
      continuousAt_snd).clm_apply continuousAt_snd
    exact hh.eventually (lt_mem_nhds (hb.2.2 u (by intro e; simp [e] at hu)))
  filter_upwards [hs,h.continuousAt.eventually (lt_mem_nhds hb.1),
    compact_uniform (R := R) (isCompact_sphere (0:V d) 1) hc] with z hz hp hr
  refine ⟨hp,slice_diff hz,fun u hu => ?_⟩
  have hn := norm_ne_zero_iff.mpr hu
  have hh : 0 < hessianDiag (H z.1) z.2 (‖u‖⁻¹ • u) := hr _ (by simp [norm_smul,hn])
  unfold hessianDiag at hh ⊢
  rw [map_smul,map_smul,smul_apply,smul_eq_mul,smul_eq_mul] at hh
  exact pos_of_mul_pos_right (pos_of_mul_pos_right hh (by positivity)) (by positivity)

def blend (h : V d → ℝ) (δ : ℝ) (x : V d) :=
  bowl 1 x + cutoff (δ^2) (‖x‖^2) * (h x - bowl 1 x)

theorem blend_center (h : V d → ℝ) (δ : ℝ) :
    blend h δ =ᶠ[𝓝 0] h := by
  have ht : Tendsto (fun x : V d => ‖x‖^2) (𝓝 0) (𝓝 0) := by
    simpa using (contDiff_norm_sq ℝ (E := V d) (n := ∞)).continuous.tendsto 0
  filter_upwards [ht.eventually (cutoff_one (δ^2))] with x hx
  rw [blend,hx,one_mul,add_sub_cancel]

theorem blend_outside (h : V d → ℝ) (hr : 0 < r) (hx : r ≤ ‖x‖) : blend h r x = bowl 1 x := by
  rw [blend,cutoff_zero (sq_pos_of_pos hr) (by rw [abs_of_nonneg (sq_nonneg _)]; gcongr),
    zero_mul,add_zero]

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
theorem blend_all (H : P → V d → ℝ) (δ : ℝ) :
    ∀ᶠ y in 𝓝 (0:V d), ∀ p, blend (H p) δ y = H p y := by
  have ht : Tendsto (fun x : V d => ‖x‖^2) (𝓝 0) (𝓝 0) := by
    simpa using (contDiff_norm_sq ℝ (E := V d) (n := ∞)).continuous.tendsto 0
  filter_upwards [ht.eventually (cutoff_one (δ^2))] with x hx
  intro p
  rw [blend,hx,one_mul,add_sub_cancel]

theorem blend_deform (hs : ∀ᶠ z in 𝓝 (0:P × V d), ContDiffAt ℝ ∞ (uncurry H) z)
    (he : H 0 =ᶠ[𝓝 0] bowl 1) (hr : 0 < r) :
    ∃ G : P → V d → ℝ, G 0 = bowl 1 ∧ (∀ᶠ y in 𝓝 0, ∀ p, G p y = H p y) ∧
      (∀ p y, r ≤ ‖y‖ → G p y = bowl 1 y) ∧
      (∀ y, ∀ᶠ z in 𝓝 ((0:P),y), ContDiffAt ℝ ∞ (uncurry G) z) ∧
      ∀ᶠ p in 𝓝 (0:P), Strong (G p) := by
  obtain ⟨a,ha,ha'⟩ := Metric.mem_nhds_iff.mp (eventually_eventually_nhds.mpr hs)
  obtain ⟨b,hb,hb'⟩ := Metric.mem_nhds_iff.mp he
  let δ := min (min a b / 2) r
  have hp : 0 < δ := by unfold δ; positivity
  have hda : δ < a := (min_le_left _ _).trans_lt (by linarith [min_le_left a b])
  have hdb : δ < b := (min_le_left _ _).trans_lt (by linarith [min_le_right a b])
  let G := fun p => blend (H p) δ
  have h₀ : G 0 = bowl 1 := by
    ext y
    by_cases h : δ ≤ ‖y‖
    · exact blend_outside _ hp h
    have eq : H 0 y = bowl 1 y := hb' (by rw [Metric.mem_ball,dist_zero_right]; exact (lt_of_not_ge h).trans hdb)
    simp [G,blend,eq]
  have hg (y : V d) : ∀ᶠ z in 𝓝 ((0:P),y), ContDiffAt ℝ ∞ (uncurry G) z := by
    rcases le_or_gt ‖y‖ δ with h|h
    · have hh : ∀ᶠ z in 𝓝 ((0:P),y), ContDiffAt ℝ ∞ (uncurry H) z :=
        ha' (by rw [Metric.mem_ball,Prod.dist_eq]; simpa [dist_zero_right,ha] using
          (show max (0:ℝ) ‖y‖ < a from max_lt ha (h.trans_lt hda)))
      filter_upwards [hh] with z hz
      have hn : ContDiffAt ℝ ∞ (fun w : P × V d => ‖w.2‖^2) z :=
        (contDiff_norm_sq ℝ).contDiffAt.comp _ contDiffAt_snd
      have hh' := (bowl_smooth (d := d) one_pos).contDiffAt.comp
        (f := Prod.snd) z contDiffAt_snd
      exact hh'.add (((cutoff_smooth (δ^2)).contDiffAt.comp _ hn).mul (hz.sub hh'))
    have ht : ∀ᶠ z : P × V d in 𝓝 ((0:P),y), δ < ‖z.2‖ :=
      continuous_snd.norm.continuousAt.eventually (lt_mem_nhds h)
    filter_upwards [eventually_eventually_nhds.mpr ht] with z hz
    exact ((bowl_smooth one_pos).contDiffAt.comp (f := Prod.snd) z contDiffAt_snd).congr_of_eventuallyEq
      (hz.mono fun _ h' => blend_outside _ hp h'.le)
  refine ⟨G,h₀,blend_all H δ,fun p y hy => blend_outside _ hp
    ((min_le_right _ _).trans hy),hg,?_⟩
  have hu := compact_uniform (a := (0:P))
    (R := fun z : P × V d => 0 < G z.1 z.2 ∧ StrongAt (G z.1) z.2)
    (isCompact_closedBall (0:V d) δ) (fun y _ => strong_near (hg y).self_of_nhds h₀ (hg y))
  filter_upwards [hu] with p hh
  intro y
  by_cases h : ‖y‖ ≤ δ
  · exact hh _ (by rwa [Metric.mem_closedBall,dist_zero_right])
  have eq : G p =ᶠ[𝓝 y] bowl 1 :=
    (continuous_norm.continuousAt.eventually (lt_mem_nhds (lt_of_not_ge h))).mono
      fun _ hz => blend_outside _ hp hz.le
  have h₁ := bowl_pos one_pos y
  obtain ⟨h₂,h₃⟩ := bowl_strong one_pos y
  exact ⟨eq.eq_of_nhds.symm ▸ h₁,h₂.congr_of_eventuallyEq eq,
    fun w hw => by rw [hessian_congr eq]; exact h₃ w hw⟩

end Circular
end MinkowskiBilliard
