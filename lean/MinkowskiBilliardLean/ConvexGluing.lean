module

public import MinkowskiBilliardLean.Smoothing
public import Mathlib.Analysis.InnerProductSpace.Calculus

/-! Realizing finitely many smooth convex boundary germs by one smooth bounded domain. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff
namespace MinkowskiBilliard

open Smoothing
variable {d : ℕ}

/-- A supporting differential, proved by restricting to a straight chord. -/
theorem convex_deriv_bound {g : V d → ℝ} (hc : ConvexOn ℝ univ g)
    {x : V d} (hd : DifferentiableAt ℝ g x) (y : V d) :
    fderiv ℝ g x (y-x) ≤ g y - g x := by
  apply le_of_tendsto (ray_limit hd (y-x))
  filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < 1 by norm_num)] with t ht
  rw [div_le_iff₀ ht.1,show x + t • (y-x) = (1-t) • x + t • y by module]
  have h := hc.2 (mem_univ x) (mem_univ y) (sub_nonneg.mpr ht.2.le) ht.1.le
    (show 1-t+t = 1 by ring)
  simp only [smul_eq_mul] at h
  linarith

theorem table_sublevel {g : V d → ℝ} {t : ℝ} (hs : ContDiff ℝ ∞ g)
    (hc : ConvexOn ℝ univ g) (hn : g 0 < t)
    (hb : Bornology.IsBounded {x | g x < t}) :
    Table {x | g x < t} ∧ Convex ℝ {x | g x < t} := by
  have h : Convex ℝ {x | g x < t} := by simpa using hc.convex_lt t
  have ho := isOpen_lt hs.continuous (continuous_const (y := t))
  refine ⟨⟨hb,⟨⟨0,hn⟩,h.isPreconnected⟩,ho,?_⟩,h⟩
  intro x hx
  have hx' : g x = t := le_antisymm
    (closure_lt_subset_le hs.continuous continuous_const hx.1)
    (le_of_not_gt (fun he => hx.2 (by rw [ho.interior_eq]; exact he)))
  have hd := hs.differentiable (by simp) x
  refine ⟨fun y => g y - t, sub_eq_zero.mpr hx', ?_,
    Eventually.of_forall fun y => ⟨hs.contDiffAt.sub contDiffAt_const,sub_neg.symm⟩⟩
  rw [(hd.hasFDerivAt.sub_const t).fderiv]
  intro hz
  have he := convex_deriv_bound hc hd 0
  rw [hz,zero_apply,hx'] at he
  linarith

/-- Zero sets in a chart are exactly boundary points when the defining
function has a direction of strict decrease there. -/
theorem frontier_of_defining {Ω : Set (V d)} {x v : V d} {g : V d → ℝ}
    (hg : Defining Ω x g) (hv : fderiv ℝ g x v < 0) : x ∈ frontier Ω := by
  have hl : Tendsto (fun t : ℝ => x + t • v) (𝓝[>] 0) (𝓝 x) := by
    simpa using (line_hasDerivAt x v 0).continuousAt.continuousWithinAt (s := Ioi 0) |>.tendsto
  refine ⟨mem_closure_of_tendsto hl (hg.enters hv), fun hi => ?_⟩
  exact (hg.2.2.self_of_nhds.2.mp (interior_subset hi)).ne hg.1

theorem ramp_comp {g : V d → ℝ} (hc : ConvexOn ℝ univ g) :
    ConvexOn ℝ univ (fun x => ramp (g x)) := by
  refine ⟨convex_univ,?_⟩
  intro x hx y hy a b ha hb he
  exact (ramp_mono (hc.2 hx hy ha hb he)).trans (ramp_convex.2
    (mem_univ _) (mem_univ _) ha hb he)

theorem sum_convex {I : Type} [Fintype I] (g : I → V d → ℝ)
    (hc : ∀ i, ConvexOn ℝ univ (g i)) : ConvexOn ℝ univ (fun x => ∑ i, g i x) := by
  refine ⟨convex_univ,?_⟩
  intro x hx y hy a b ha hb he
  simp only [Finset.smul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => (hc i).2 hx hy ha hb he

/-- A sum of smooth increasing convex functions cuts out the table.
Only one summand is active near each designated contact, so the entire
local boundary is preserved there. The first term confines the table. -/
theorem glue_finite {I : Type} [Fintype I] (q : I → V d) (g : I → V d → ℝ)
    (hs : ∀ i, ContDiff ℝ ∞ (g i)) (hc : ∀ i, ConvexOn ℝ univ (g i))
    (h0 : ∀ i, g i 0 < 0) (hsep : ∀ i j, i ≠ j → g i (q j) < 0) :
    ∃ Ω : Set (V d), Table Ω ∧ Convex ℝ Ω ∧
      ∀ j, ∀ᶠ x in 𝓝 (q j), x ∈ Ω ↔ g j x < 0 := by
  classical
  have hε : ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ i,
      g i 0 + δ < 0 ∧ ∀ j, i ≠ j → g i (q j) + δ < 0 := by
    apply eventually_all.mpr
    intro i
    refine Eventually.and ?_ ?_
    · filter_upwards [Ioo_mem_nhdsGT (neg_pos.mpr (h0 i))] with δ hδ
      linarith [hδ.2]
    apply eventually_all.mpr
    intro j
    by_cases h : i = j
    · exact Eventually.of_forall (fun _ hn => (hn h).elim)
    filter_upwards [Ioo_mem_nhdsGT (neg_pos.mpr (hsep i j h))] with δ hδ
    exact fun _ => by linarith [hδ.2]
  obtain ⟨δ, hδ, h⟩ := ((eventually_mem_set.mpr (self_mem_nhdsWithin (a := 0)
    (s := Ioi (0:ℝ)))).and hε).exists
  change 0 < δ at hδ
  have hr : ∀ᶠ r : ℝ in atTop, ∀ i, ‖q i‖^2 < r :=
    eventually_all.mpr fun i => eventually_gt_atTop _
  obtain ⟨r,hr₀,hr⟩ := ((eventually_gt_atTop (0:ℝ)).and hr).exists
  let ball := fun x : V d => ‖x‖^2 + (-r)
  let term := fun i x => ramp (g i x + δ)
  let H := fun x => ramp (ball x) + ∑ i, term i x
  have hb : ContDiff ℝ ∞ ball := (contDiff_id.norm_sq ℝ).add contDiff_const
  have hd : ContDiff ℝ ∞ H := (ramp_smooth.comp hb).add (ContDiff.sum fun i _ =>
    ramp_smooth.comp ((hs i).add contDiff_const))
  have bv : ConvexOn ℝ univ ball :=
    (convexOn_univ_norm.pow (fun _ _ => norm_nonneg _) 2).add_const (-r)
  have hv : ConvexOn ℝ univ H := (ramp_comp bv).add (sum_convex term
    (fun i => ramp_comp ((hc i).add_const δ)))
  have hz : H 0 < ramp δ := by
    have he : ∀ i, term i 0 = 0 := fun i => ramp_vanish (h i).1.le
    have hz : ball 0 ≤ 0 := by simp [ball,hr₀.le]
    simp only [H,ramp_vanish hz,he,Finset.sum_const_zero,add_zero]
    exact (ramp_vanish le_rfl).symm.trans_lt ((ramp_lt hδ).mpr hδ)
  have hbnd : Bornology.IsBounded {x | H x < ramp δ} := by
    apply (Metric.isBounded_ball (x := (0:V d)) (r := r+δ+1)).subset
    intro x hx
    have hsum : 0 ≤ ∑ i, term i x := Finset.sum_nonneg fun _ _ => ramp_nonneg _
    have he := (ramp_lt hδ).mp (lt_of_le_of_lt (le_add_of_nonneg_right hsum)
      (show ramp (ball x) + _ < ramp δ from hx))
    rw [Metric.mem_ball,dist_zero_right]
    unfold ball at he
    nlinarith [sq_nonneg (‖x‖-1)]
  obtain ⟨hT,hC⟩ := table_sublevel hd hv hz hbnd
  refine ⟨_,hT,hC,fun j => ?_⟩
  have hn : ∀ᶠ x in 𝓝 (q j), ∀ i, i ≠ j → term i x = 0 := by
    apply eventually_all.mpr
    intro i
    by_cases e : i = j
    · exact Eventually.of_forall fun _ hn => (hn e).elim
    have hh : Continuous (fun x => g i x + δ) := (hs i).continuous.add continuous_const
    filter_upwards [hh.continuousAt.eventually (gt_mem_nhds ((h i).2 j e))] with x hx
    exact fun _ => ramp_vanish hx.le
  have hq : ball (q j) < 0 := by unfold ball; linarith [hr j]
  filter_upwards [hn,hb.continuous.continuousAt.eventually (gt_mem_nhds hq)] with x hx hbx
  change ramp (ball x) + ∑ i, term i x < ramp δ ↔ _
  rw [ramp_vanish hbx.le, zero_add, Finset.sum_eq_single j (fun i _ hi => hx i hi) (by simp)]
  unfold term
  rw [ramp_lt hδ]
  constructor <;> intro he <;> linarith

end MinkowskiBilliard
