module

public import MinkowskiBilliardLean.V3.ConvexMotion

/-! Gluing finitely many smooth convex walls when distinct contacts may share a flat wall. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff
namespace MinkowskiBilliard.V3

open Smoothing

variable {d : ℕ}

theorem glue_walls {I W : Type} [Fintype I] [Fintype W] (q : I → V d) (wallOf : I → W)
    (G : W → V d → ℝ) (hs : ∀ w, ContDiff ℝ ∞ (G w)) (hc : ∀ w, ConvexOn ℝ univ (G w))
    (h0 : ∀ w, G w 0 < 0) (hsep : ∀ w i, wallOf i ≠ w → G w (q i) < 0) :
    ∃ Ω : Set (V d), Table Ω ∧ Convex ℝ Ω ∧
      ∀ i, ∀ᶠ x in 𝓝 (q i), x ∈ Ω ↔ G (wallOf i) x < 0 := by
  classical
  have hε : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ w,
      G w 0 + δ < 0 ∧ ∀ i, wallOf i ≠ w → G w (q i) + δ < 0 := by
    apply eventually_all.mpr
    intro w
    refine Eventually.and ?_ ?_
    · filter_upwards [Ioo_mem_nhdsGT (neg_pos.mpr (h0 w))] with δ hδ
      linarith [hδ.2]
    apply eventually_all.mpr
    intro i
    by_cases h : wallOf i = w
    · exact Eventually.of_forall fun _ hn => (hn h).elim
    filter_upwards [Ioo_mem_nhdsGT (neg_pos.mpr (hsep w i h))] with δ hδ
    exact fun _ => by linarith [hδ.2]
  obtain ⟨δ, hδ, h⟩ := ((eventually_mem_set.mpr (self_mem_nhdsWithin (a := 0)
    (s := Ioi (0 : ℝ)))).and hε).exists
  change 0 < δ at hδ
  have hr : ∀ᶠ r : ℝ in atTop, ∀ i, ‖q i‖ ^ 2 < r :=
    eventually_all.mpr fun i => eventually_gt_atTop _
  obtain ⟨r, hr₀, hr⟩ := ((eventually_gt_atTop (0 : ℝ)).and hr).exists
  let ball := fun x : V d => ‖x‖ ^ 2 + (-r)
  let term := fun w x => ramp (G w x + δ)
  let H := fun x => ramp (ball x) + ∑ w, term w x
  have hb : ContDiff ℝ ∞ ball := (contDiff_id.norm_sq ℝ).add contDiff_const
  have hd : ContDiff ℝ ∞ H := (ramp_smooth.comp hb).add (ContDiff.sum fun w _ =>
    ramp_smooth.comp ((hs w).add contDiff_const))
  have bv : ConvexOn ℝ univ ball :=
    (convexOn_univ_norm.pow (fun _ _ => norm_nonneg _) 2).add_const (-r)
  have hv : ConvexOn ℝ univ H := (ramp_comp bv).add (sum_convex term
    (fun w => ramp_comp ((hc w).add_const δ)))
  have hz : H 0 < ramp δ := by
    have he : ∀ w, term w 0 = 0 := fun w => ramp_vanish (h w).1.le
    have hz : ball 0 ≤ 0 := by simp [ball, hr₀.le]
    simp only [H, ramp_vanish hz, he, Finset.sum_const_zero, add_zero]
    exact (ramp_vanish le_rfl).symm.trans_lt ((ramp_lt hδ).mpr hδ)
  have hbnd : Bornology.IsBounded {x | H x < ramp δ} := by
    apply (Metric.isBounded_ball (x := (0 : V d)) (r := r + δ + 1)).subset
    intro x hx
    have hsum : 0 ≤ ∑ w, term w x := Finset.sum_nonneg fun _ _ => ramp_nonneg _
    have he := (ramp_lt hδ).mp (lt_of_le_of_lt (le_add_of_nonneg_right hsum)
      (show ramp (ball x) + _ < ramp δ from hx))
    rw [Metric.mem_ball, dist_zero_right]
    unfold ball at he
    nlinarith [sq_nonneg (‖x‖ - 1)]
  obtain ⟨hT, hC⟩ := table_sublevel hd hv hz hbnd
  refine ⟨_, hT, hC, fun j => ?_⟩
  have hn : ∀ᶠ x in 𝓝 (q j), ∀ w, w ≠ wallOf j → term w x = 0 := by
    apply eventually_all.mpr
    intro w
    by_cases e : w = wallOf j
    · exact Eventually.of_forall fun _ hn => (hn e).elim
    have hh : Continuous (fun x => G w x + δ) := (hs w).continuous.add continuous_const
    filter_upwards [hh.continuousAt.eventually (gt_mem_nhds ((h w).2 j (Ne.symm e)))] with x hx
    exact fun _ => ramp_vanish hx.le
  have hq : ball (q j) < 0 := by unfold ball; linarith [hr j]
  filter_upwards [hn, hb.continuous.continuousAt.eventually (gt_mem_nhds hq)] with x hx hbx
  change ramp (ball x) + ∑ w, term w x < ramp δ ↔ _
  rw [ramp_vanish hbx.le, zero_add,
    Finset.sum_eq_single (wallOf j) (fun w _ hw => hx w hw) (by simp)]
  unfold term
  rw [ramp_lt hδ]
  constructor <;> intro he <;> linarith

theorem supported_wall_contacts {I W : Type} {σ : Equiv.Perm I} {Q : I → V d}
    {wallOf : I → W} {G : W → V d → ℝ}
    (hinj : Injective Q) (hdiff : ∀ i, wallOf (σ i) ≠ wallOf i)
    (hs : ∀ w, ContDiff ℝ ∞ (G w)) (hz : ∀ i, G (wallOf i) (Q i) = 0)
    (hle : ∀ i j, fderiv ℝ (G (wallOf i)) (Q i) (Q j - Q i) ≤ 0)
    (hlt : ∀ i j, wallOf j ≠ wallOf i → fderiv ℝ (G (wallOf i)) (Q i) (Q j - Q i) < 0) :
    ContactData σ Q (fun i => G (wallOf i)) := by
  refine ⟨hinj, ?_, fun i => Eventually.of_forall fun _ => (hs (wallOf i)).contDiffAt,
    hz, fun i => hlt i (σ i) (hdiff i), fun i => hlt (σ i) i (hdiff i).symm⟩
  intro i j hm
  obtain ⟨a, b, ha, hb, hab, he⟩ := hm
  let L := fderiv ℝ (G (wallOf i)) (Q i)
  have hw (k : I) : L (Q k) ≤ L (Q i) := by
    have := hle i k
    rwa [map_sub, sub_nonpos] at this
  have hd (k : I) (hk : wallOf k ≠ wallOf i) : L (Q k) < L (Q i) := by
    have := hlt i k hk
    rwa [map_sub, sub_neg] at this
  have hg : a * L (Q j) + b * L (Q (σ j)) < a * L (Q i) + b * L (Q i) := by
    by_cases hj : wallOf j = wallOf i
    · have hσ : wallOf (σ j) ≠ wallOf i := hj ▸ hdiff j
      exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left (hw j) ha.le)
        (mul_lt_mul_of_pos_left (hd (σ j) hσ) hb)
    · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left (hd j hj) ha)
        (mul_le_mul_of_nonneg_left (hw (σ j)) hb.le)
  rw [← add_mul, hab, one_mul] at hg
  have he' := congrArg L he
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at he'
  exact hg.ne he'

end MinkowskiBilliard.V3
