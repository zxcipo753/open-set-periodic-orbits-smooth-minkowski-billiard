module

public import MinkowskiBilliardLean.V4.Prop2Poly
public import MinkowskiBilliardLean.V4.Prop2Flow
public import MinkowskiBilliardLean.V4.OvalCompletion
public import MinkowskiBilliardLean.V3.PhaseOpen

/-! Complete proof of **Proposition 2 (`v4.0.0`)**:
Existence of an open triangular family for a smooth positively curved planar pair `(F, Ω)` is
equivalent to real feasibility of the explicit finite rational polynomial system `(eqsProp2, ineqsProp2)`
over the 36 fourth-jet coordinates, with exact bidirectional realization of the 36-tuple of 4-jets.

Combines:
- `prop2_necessity` (`V4/Prop2Poly.lean`),
- `prop2_analytic_arcs` (`V4/Prop2Flow.lean`),
- `complete_support_of_arcs` (`V4/OvalCompletion.lean`),
- `triangle_of_support_pair` (`V4/PlanarRealize.lean`). -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff RealInnerProductSpace

namespace MinkowskiBilliard.V4

open V3 Planar

/-! ### Part 1: Auxiliary planar geometry, dual-body frontier, and translation invariance -/

private lemma parallel_of_orth_nonzero {u n v : P} (hu : u ≠ 0) (hn : ‖n‖ = 1)
    (hnu : inner ℝ n u = 0) (hvu : inner ℝ v u = 0) :
    v = inner ℝ n v • n := by
  obtain ⟨t, rfl⟩ := exists_direction_of_norm_one hn
  have hdec_u := direction_decomp t u
  rw [hnu, zero_smul, zero_add] at hdec_u
  have hru_ne : inner ℝ (rot90 (direction t)) u ≠ 0 := by
    intro h0; rw [h0, zero_smul] at hdec_u; exact hu hdec_u
  have hdec_v := direction_decomp t v
  have hrv : inner ℝ (rot90 (direction t)) v = 0 := by
    have h1 : inner ℝ v u = inner ℝ (rot90 (direction t)) v * inner ℝ (rot90 (direction t)) u := by
      conv_lhs => rw [hdec_v, hdec_u]
      rw [inner_add_left, inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
        real_inner_comm (rot90 (direction t)) (direction t), inner_rot90_self,
        real_inner_self_eq_norm_sq, norm_rot90, direction_norm]
      simp
    rw [hvu] at h1
    exact (mul_eq_zero.mp h1.symm).resolve_right hru_ne
  rw [hrv, zero_smul, add_zero] at hdec_v
  exact hdec_v

/-- `frontier (dualBody F) = frontier (StrongGauge.body (StrongGauge.dual (F : P → ℝ)) 0)` for any
smooth planar norm `F`. -/
private lemma frontier_dualBody_eq {F : Gauge 2} (hF : SmoothNorm F) :
    frontier (dualBody F) = frontier (StrongGauge.body (StrongGauge.dual (F : P → ℝ)) 0) := by
  have hhF : StrongGauge (F : P → ℝ) :=
    ⟨fun a ha x => by simpa [Real.norm_of_nonneg ha] using map_smul_eq_mul F a x,
     fun x hx => (hF.2.2 x hx).1, fun x hx => hF.pos hx, fun x hx => (hF.2.2 x hx).2⟩
  obtain ⟨H, hH, hdualF, hFH⟩ := Polar.dual_body le_rfl hF
  have hH_sg : StrongGauge (H : P → ℝ) :=
    ⟨fun a ha x => by simpa [Real.norm_of_nonneg ha] using map_smul_eq_mul H a x,
     fun x hx => (hH.2.2 x hx).1, fun x hx => hH.pos hx, fun x hx => (hH.2.2 x hx).2⟩
  have hbody_H : StrongGauge.body (H : P → ℝ) 0 = Polar.ball H := by
    ext x; simp [StrongGauge.body, Polar.ball]
  have hcent : centered (StrongGauge.body (H : P → ℝ) 0) 0 = (F : P → ℝ) := by
    funext v
    have hdom := hH_sg.body_domain le_rfl 0
    apply le_antisymm
    · let A := ContinuousLinearEquiv.refl ℝ P
      obtain ⟨q, hq, hm⟩ := Polar.max_exists hdom (Polar.pull A v)
      rw [centered, Polar.height_eq hdom hq hm]
      simp only [A, sub_zero, Polar.pull_apply, ContinuousLinearEquiv.refl_apply]
      have hq_db : q ∈ dualBody F := by rwa [hdualF, ← hbody_H]
      rw [real_inner_comm]; exact hq_db v
    · by_cases hv0 : v = 0
      · rw [hv0, hhF.zero, (Polar.strong_centered hdom (hH_sg.body_positive 0) (hH_sg.body_mem 0)).zero]
      · have hFv_pos : 0 < F v := hhF.pos v hv0
        let w : P := (F v)⁻¹ • v
        have hFw : F w = 1 := by
          rw [hhF.hom _ (inv_pos.mpr hFv_pos).le, inv_mul_cancel₀ hFv_pos.ne']
        let q : P := momVector F w
        have hq_cl : q ∈ closure (StrongGauge.body (H : P → ℝ) 0) :=
          (hH_sg.frontier_of_val (by simpa using (hFH w hFw).1)).1
        have hge := Polar.height_ge (A := ContinuousLinearEquiv.refl ℝ P) (o := 0) (v := v) hdom hq_cl
        have heul : inner ℝ q w = 1 := by
          have := hhF.hom.euler hhF.smooth (unit_ne_zero hFw)
          rw [hFw] at this; simpa [q, momVector, momentum] using this
        have hinner : inner ℝ v q = F v := by
          have hv_eq : v = F v • w := by dsimp only [w]; rw [smul_smul, mul_inv_cancel₀ hFv_pos.ne', one_smul]
          conv_lhs => rw [hv_eq]
          rw [real_inner_smul_left, real_inner_comm, heul, mul_one]
        simpa [centered, Polar.pull_apply, sub_zero, real_inner_comm, hinner] using hge
  have hbody_eq : StrongGauge.body (H : P → ℝ) 0 = StrongGauge.body (StrongGauge.dual (F : P → ℝ)) 0 := by
    rw [← hcent]
    exact (body_dual_centered_eq le_rfl (hH_sg.body_domain le_rfl 0) (hH_sg.body_positive 0) (hH_sg.body_mem 0)).symm
  rw [hdualF, ← hbody_H, hbody_eq]
  have hd_sg : StrongGauge (StrongGauge.dual (F : P → ℝ)) := hhF.strong_dual le_rfl
  have hcl_eq : closure (StrongGauge.body (StrongGauge.dual (F : P → ℝ)) 0) =
      {x : P | StrongGauge.dual (F : P → ℝ) x ≤ 1} := by
    ext x; constructor
    · intro hx; simpa using hd_sg.closure_le hx
    · intro hx
      have hx' : StrongGauge.dual (F : P → ℝ) x ≤ 1 := hx
      rcases hx'.eq_or_lt with h1 | hlt
      · exact (hd_sg.frontier_of_val (by simpa using h1)).1
      · exact subset_closure (by simpa [StrongGauge.body] using hlt)
  have hint_eq : interior (closure (StrongGauge.body (StrongGauge.dual (F : P → ℝ)) 0)) =
      StrongGauge.body (StrongGauge.dual (F : P → ℝ)) 0 := by
    apply Subset.antisymm
    · intro x hx
      have hx_le : StrongGauge.dual (F : P → ℝ) x ≤ 1 := by
        have := interior_subset hx; rwa [hcl_eq] at this
      by_contra hnot
      have hx1 : StrongGauge.dual (F : P → ℝ) x = 1 :=
        le_antisymm hx_le (not_lt.mp (by simpa [StrongGauge.body] using hnot))
      obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds hx)
      have hxn : ‖x‖ ≠ 0 := by
        intro h0; have hx0 : x = 0 := norm_eq_zero.mp h0
        rw [hx0, hd_sg.zero] at hx1; norm_num at hx1
      have hxn_pos : 0 < ‖x‖ := lt_of_le_of_ne (norm_nonneg x) hxn.symm
      let t : ℝ := 1 + r / (2 * ‖x‖)
      have ht1 : 1 < t := by dsimp only [t]; linarith [div_pos hr (mul_pos two_pos hxn_pos)]
      have hmem : t • x ∈ Metric.ball x r := by
        rw [Metric.mem_ball, dist_eq_norm, show t • x - x = (r / (2 * ‖x‖)) • x by dsimp only [t]; module,
          norm_smul, Real.norm_of_nonneg (div_nonneg hr.le (by positivity))]
        have hcalc : r / (2 * ‖x‖) * ‖x‖ = r / 2 := by field_simp [hxn]
        linarith
      have hle : StrongGauge.dual (F : P → ℝ) (t • x) ≤ 1 := by
        have := interior_subset (hball hmem); rwa [hcl_eq] at this
      rw [hd_sg.hom t (by linarith) x, hx1, mul_one] at hle
      linarith
    · exact interior_maximal subset_closure (hd_sg.body_open 0)
  rw [frontier, frontier, closure_closure, hint_eq, (hd_sg.body_open 0).interior_eq]

/-- Translation equivariance of planar billiard orbits, `Family`, `atContact`, and `GraphAt`
between `Ω₀ = StrongGauge.body μ 0` and `Ω = StrongGauge.body μ o`. -/
private lemma translate_body_billiard {F : Gauge 2} {μ : P → ℝ} (hμ : StrongGauge μ) (o : P) :
    let Ω₀ := StrongGauge.body μ 0
    let Ω := StrongGauge.body μ o
    (∀ x : P, x ∈ Ω ↔ x - o ∈ Ω₀) ∧
    (∀ x : P, x ∈ frontier Ω ↔ x - o ∈ frontier Ω₀) ∧
    (∀ s u : State 2, Step F Ω (s.1 + o, s.2) (u.1 + o, u.2) ↔ Step F Ω₀ s u) ∧
    (∀ s : State 2, (s.1 + o, s.2) ∈ outgoing F Ω ↔ s ∈ outgoing F Ω₀) := by
  intro Ω₀ Ω
  have hmem : ∀ x : P, x ∈ Ω ↔ x - o ∈ Ω₀ := fun x => by simp [Ω, Ω₀, StrongGauge.body]
  have hfr : ∀ x : P, x ∈ frontier Ω ↔ x - o ∈ frontier Ω₀ := fun x => by
    constructor
    · intro hx; exact hμ.frontier_of_val (by simpa using hμ.frontier_val hx)
    · intro hx; exact hμ.frontier_of_val (by simpa using hμ.frontier_val hx)
  have hdef : ∀ (x : P) (g : P → ℝ), Defining Ω (x + o) g →
      Defining Ω₀ x (fun y => g (y + o)) ∧ fderiv ℝ (fun y => g (y + o)) x = fderiv ℝ g (x + o) := by
    intro x g hg
    have htr_sm : ContDiff ℝ ∞ (fun y : P => y + o) := contDiff_id.add contDiff_const
    have htr_fd : HasFDerivAt (fun y : P => y + o) (ContinuousLinearMap.id ℝ P) x :=
      (hasFDerivAt_id x).add_const o
    have hfd_eq : fderiv ℝ (fun y => g (y + o)) x = fderiv ℝ g (x + o) := by
      have h1 : HasFDerivAt (fun y => g (y + o)) ((fderiv ℝ g (x + o)).comp (ContinuousLinearMap.id ℝ P)) x :=
        (hg.2.2.self_of_nhds.1.differentiableAt (by simp)).hasFDerivAt.comp x htr_fd
      simpa using h1.fderiv
    refine ⟨⟨hg.1, by rw [hfd_eq]; exact hg.2.1, ?_⟩, hfd_eq⟩
    have hcont : ContinuousAt (fun y : P => y + o) x := htr_sm.continuous.continuousAt
    filter_upwards [hcont.tendsto.eventually hg.2.2] with y ⟨hsm, hiff_y⟩
    have hiff := hmem (y + o)
    rw [add_sub_cancel_right] at hiff
    exact ⟨hsm.comp y htr_sm.contDiffAt, by rw [← hiff]; exact hiff_y⟩
  have hdef_back : ∀ (x : P) (g : P → ℝ), Defining Ω₀ x g →
      Defining Ω (x + o) (fun y => g (y - o)) ∧ fderiv ℝ (fun y => g (y - o)) (x + o) = fderiv ℝ g x := by
    intro x g hg
    have htr_sm : ContDiff ℝ ∞ (fun y : P => y - o) := contDiff_id.sub contDiff_const
    have htr_fd : HasFDerivAt (fun y : P => y - o) (ContinuousLinearMap.id ℝ P) (x + o) :=
      (hasFDerivAt_id (x + o)).sub_const o
    have hfd_eq : fderiv ℝ (fun y => g (y - o)) (x + o) = fderiv ℝ g x := by
      have hg_at : HasFDerivAt g (fderiv ℝ g x) ((fun y => y - o) (x + o)) := by
        simpa [add_sub_cancel_right] using (hg.2.2.self_of_nhds.1.differentiableAt (by simp)).hasFDerivAt
      have h1 : HasFDerivAt (fun y => g (y - o)) ((fderiv ℝ g x).comp (ContinuousLinearMap.id ℝ P)) (x + o) :=
        hg_at.comp (x + o) htr_fd
      simpa using h1.fderiv
    refine ⟨⟨by simpa [add_sub_cancel_right] using hg.1, by rw [hfd_eq]; exact hg.2.1, ?_⟩, hfd_eq⟩
    have hcont : Tendsto (fun y : P => y - o) (𝓝 (x + o)) (𝓝 x) := by
      simpa [add_sub_cancel_right] using (htr_sm.continuous.continuousAt (x := x + o)).tendsto
    filter_upwards [hcont.eventually hg.2.2] with y ⟨hsm, hiff_y⟩
    exact ⟨hsm.comp y htr_sm.contDiffAt, by rw [hmem y]; exact hiff_y⟩
  have hout : ∀ s : State 2, (s.1 + o, s.2) ∈ outgoing F Ω ↔ s ∈ outgoing F Ω₀ := fun s => by
    constructor
    · rintro ⟨h1, h2, g, hg, hneg⟩
      obtain ⟨hg', hfd'⟩ := hdef s.1 g hg
      exact ⟨by simpa [add_sub_cancel_right] using (hfr _).mp h1, h2, _, hg', by rwa [hfd']⟩
    · rintro ⟨h1, h2, g, hg, hneg⟩
      obtain ⟨hg', hfd'⟩ := hdef_back s.1 g hg
      exact ⟨(hfr _).mpr (by simpa [add_sub_cancel_right] using h1), h2, _, hg', by rwa [hfd']⟩
  have hstep : ∀ s u : State 2, Step F Ω (s.1 + o, s.2) (u.1 + o, u.2) ↔ Step F Ω₀ s u := fun s u => by
    constructor
    · rintro ⟨ho, ⟨hfr_u, t, ht0, heq_u, hseg⟩, hFu, ⟨g, hg, hin, hout_r, href⟩⟩
      obtain ⟨hg', hfd'⟩ := hdef u.1 g hg
      refine ⟨(hout s).mp ho, ⟨by simpa [add_sub_cancel_right] using (hfr _).mp hfr_u, t, ht0, ?_, ?_⟩, hFu,
        ⟨_, hg', by rwa [hfd'], by rwa [hfd'], fun T hT => href T (by rwa [hfd'] at hT)⟩⟩
      · ext c; have := congrArg (fun p : P => p c) heq_u; simp only [PiLp.add_apply, PiLp.smul_apply] at this ⊢; linarith
      · intro r hr
        have h1 := (hmem _).mp (hseg r hr)
        rwa [show s.1 + o + r • s.2 - o = s.1 + r • s.2 by abel] at h1
    · rintro ⟨ho, ⟨hfr_u, t, ht0, heq_u, hseg⟩, hFu, ⟨g, hg, hin, hout_r, href⟩⟩
      obtain ⟨hg', hfd'⟩ := hdef_back u.1 g hg
      refine ⟨(hout s).mpr ho, ⟨(hfr _).mpr (by simpa [add_sub_cancel_right] using hfr_u), t, ht0, ?_, ?_⟩, hFu,
        ⟨_, hg', by rwa [hfd'], by rwa [hfd'], fun T hT => href T (by rwa [hfd'] at hT)⟩⟩
      · rw [heq_u]; ext c; simp [PiLp.add_apply, PiLp.smul_apply]; ring
      · intro r hr
        rw [hmem, show s.1 + o + r • s.2 - o = s.1 + r • s.2 by abel]
        exact hseg r hr
  exact ⟨hmem, hfr, hstep, hout⟩

private lemma translate_regular_orbit {F : Gauge 2} {μ : P → ℝ} (hμ : StrongGauge μ) (o : P)
    {q : ℕ} {s : State 2} (hs : RegularOrbit F (StrongGauge.body μ 0) q s) :
    let Ω₀ := StrongGauge.body μ 0
    let Ω := StrongGauge.body μ o
    let shift : State 2 → State 2 := fun a => (a.1 + o, a.2)
    (∀ k : ℕ, (billiard F Ω)^[k] (shift s) = shift ((billiard F Ω₀)^[k] s)) ∧
    RegularOrbit F Ω q (shift s) := by
  intro Ω₀ Ω shift
  have htr := translate_body_billiard (F := F) hμ o
  have hstep_iff : ∀ a b : State 2, Step F Ω (shift a) (shift b) ↔ Step F Ω₀ a b := htr.2.2.1
  have hstep_iff' : ∀ a u : State 2, Step F Ω (shift a) u ↔ Step F Ω₀ a (u.1 - o, u.2) := fun a u => by
    have hu : u = shift (u.1 - o, u.2) := by ext <;> simp [shift]
    conv_lhs => rw [hu]
    exact hstep_iff a (u.1 - o, u.2)
  have huniq_step : ∀ a : State 2, (∃! u, Step F Ω₀ a u) →
      (∃! u, Step F Ω (shift a) u) ∧ billiard F Ω (shift a) = shift (billiard F Ω₀ a) := by
    intro a ⟨u₀, hu₀, huniq⟩
    have hu₀' : Step F Ω (shift a) (shift u₀) := (hstep_iff a u₀).mpr hu₀
    have huniq' : ∀ u, Step F Ω (shift a) u → u = shift u₀ := fun u hu => by
      have h1 := huniq (u.1 - o, u.2) ((hstep_iff' a u).mp hu)
      rcases u with ⟨u1, u2⟩; rcases u₀ with ⟨v1, v2⟩
      simp only [shift, Prod.mk.injEq] at h1 ⊢
      exact ⟨eq_add_of_sub_eq h1.1, h1.2⟩
    have hb0 : billiard F Ω₀ a = u₀ := by
      unfold billiard
      have hex : ∃ u, Step F Ω₀ a u := ⟨u₀, hu₀⟩
      rw [dite_eq_left_of_eq_true (eq_true hex)]; exact huniq _ hex.choose_spec
    have hb1 : billiard F Ω (shift a) = shift u₀ := by
      unfold billiard
      have hex : ∃ u, Step F Ω (shift a) u := ⟨shift u₀, hu₀'⟩
      rw [dite_eq_left_of_eq_true (eq_true hex)]; exact huniq' _ hex.choose_spec
    exact ⟨⟨shift u₀, hu₀', huniq'⟩, by rw [hb0, hb1]⟩
  have huniq_all : ∀ k : ℕ, ∃! u, Step F Ω₀ ((billiard F Ω₀)^[k] s) u := fun k => by
    have hmul (m : ℕ) : (billiard F Ω₀)^[q * m] s = s := by
      induction m with
      | zero => rfl
      | succ m ih => rw [Nat.mul_succ, Function.iterate_add_apply, hs.2.1, ih]
    have hmod : (billiard F Ω₀)^[k] s = (billiard F Ω₀)^[k % q] s := by
      have hdiv := Nat.div_add_mod k q
      conv_lhs => rw [← hdiv, add_comm, Function.iterate_add_apply]
      rw [hmul]
    rw [hmod]; exact hs.2.2.2 (k % q) (Nat.mod_lt k hs.1)
  have hiter : ∀ k : ℕ, (billiard F Ω)^[k] (shift s) = shift ((billiard F Ω₀)^[k] s) := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
      exact (huniq_step _ (huniq_all k)).2
  have hshift_inj : Function.Injective shift := fun a b hab => by
    rcases a with ⟨a1, a2⟩; rcases b with ⟨b1, b2⟩
    simp only [shift, Prod.mk.injEq] at hab ⊢
    exact ⟨add_right_cancel hab.1, hab.2⟩
  refine ⟨hiter, hs.1, ?_, ?_, ?_⟩
  · change (billiard F Ω)^[q] (shift s) = shift s
    rw [hiter q, hs.2.1]
  · have hper_iff (k : ℕ) : IsPeriodicPt (billiard F Ω) k (shift s) ↔ IsPeriodicPt (billiard F Ω₀) k s := by
      change (billiard F Ω)^[k] (shift s) = shift s ↔ (billiard F Ω₀)^[k] s = s
      rw [hiter k]; exact hshift_inj.eq_iff
    have hmp : minimalPeriod (billiard F Ω) (shift s) = minimalPeriod (billiard F Ω₀) s := by
      apply le_antisymm
      · exact ((hper_iff _).mpr (Function.isPeriodicPt_minimalPeriod _ _)).minimalPeriod_le
          (by rw [hs.2.2.1]; exact hs.1)
      · have hpos_m : 0 < minimalPeriod (billiard F Ω) (shift s) :=
          Function.minimalPeriod_pos_of_mem_periodicPts (by exact ⟨q, hs.1, (hper_iff q).mpr hs.2.1⟩)
        exact ((hper_iff _).mp (Function.isPeriodicPt_minimalPeriod _ _)).minimalPeriod_le hpos_m
    rw [hmp, hs.2.2.1]
  · intro i hi
    rw [hiter i]; exact (huniq_step _ (hs.2.2.2 i hi)).1

/-! ### Part 2: Sufficiency (`eqsProp2` + `ineqsProp2` → smooth positively curved open triangular family) -/

private def fin6Equiv : Fin 6 ≃ Fin 3 × Bool where
  toFun k := (⟨k.val % 3, Nat.mod_lt _ (by decide)⟩, decide (3 ≤ k.val))
  invFun p := ⟨p.1.val + if p.2 then 3 else 0, by have := p.1.isLt; cases p.2 <;> simp <;> omega⟩
  left_inv k := by fin_cases k <;> decide
  right_inv p := by rcases p with ⟨j, sg⟩; fin_cases j <;> cases sg <;> decide

private def fin6Flip : Fin 6 ≃ Fin 6 where
  toFun k := ⟨(k.val + 3) % 6, Nat.mod_lt _ (by decide)⟩
  invFun k := ⟨(k.val + 3) % 6, Nat.mod_lt _ (by decide)⟩
  left_inv k := by fin_cases k <;> decide
  right_inv k := by fin_cases k <;> decide

set_option maxHeartbeats 800000 in
theorem prop2_sufficiency (b : Axis) (z₀ : Inputs)
    (heq : ∀ p ∈ eqsProp2 b, MvPolynomial.aeval z₀ p = 0)
    (hineq : ∀ q ∈ ineqsProp2 b, 0 < MvPolynomial.aeval z₀ q) :
    ∃ F : Gauge 2, SmoothNorm F ∧ ∃ Ω, Domain Ω ∧ Positive Ω ∧
      ∃ U, Family F Ω 3 U ∧ ∃ s ∈ U, ∃ f : Arcs,
        LocalGraphs F Ω s b f ∧ jetCoords (atContact F Ω s) f = z₀ := by
  -- Step 1: Extract the 2D real-analytic Frobenius surface `Z` and the 6 smooth contact arcs `f`!
  obtain ⟨f, ξ, Z, hZ0, hZ_an, hf_prop, hjets, hξ_prop, hξ_free, hZ_arc⟩ :=
    prop2_analytic_arcs b z₀ heq hineq
  let q : Fin 3 → P := fun j => zX z₀ (j, false)
  let p : Fin 3 → P := fun j => zX z₀ (j, true)
  let Ntab : Fin 3 → P := fun j => p (j - 1) - p j
  let Mdual : Fin 3 → P := fun j => q (j + 1) - q j
  -- Step 2: Unpack all strict polynomial inequalities from `hineq`!
  have hN_gap (j k : Fin 3) (hjk : k ≠ j) : 0 < inner ℝ (Ntab j) (q j - q k) := by
    have hmem : pDot (pNtab j) (fun c => pX (j, false) c - pX (k, false) c) ∈ ineqsProp2 b := by
      unfold ineqsProp2
      apply Finset.mem_union_left; apply Finset.mem_union_left; apply Finset.mem_union_left
      apply Finset.mem_union_right
      exact Finset.mem_image.mpr ⟨(j, k), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjk⟩, rfl⟩
    have hpos := hineq _ hmem
    simp only [pDot, pNtab, pX, map_add, map_mul, map_sub, MvPolynomial.aeval_X] at hpos
    simp only [Ntab, q, p, zX, PiLp.inner_apply, PiLp.sub_apply, RCLike.inner_apply, conj_trivial,
      Fin.sum_univ_two]
    linarith only [hpos]
  have hM_pos (j : Fin 3) : 0 < inner ℝ (Mdual j) (p j) := by
    have hmem : pDot (pMdual j) (fun c => pX (j, true) c) ∈ ineqsProp2 b := by
      unfold ineqsProp2
      apply Finset.mem_union_left; apply Finset.mem_union_left; apply Finset.mem_union_right
      exact Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩
    have hpos := hineq _ hmem
    simp only [pDot, pMdual, pX, map_add, map_mul, map_sub, MvPolynomial.aeval_X] at hpos
    simp only [Mdual, q, p, zX, PiLp.inner_apply, PiLp.sub_apply, RCLike.inner_apply, conj_trivial,
      Fin.sum_univ_two]
    linarith only [hpos]
  have hM_add (j k : Fin 3) : 0 < inner ℝ (Mdual j) (p j + p k) := by
    have hmem : pDot (pMdual j) (fun c => pX (j, true) c + pX (k, true) c) ∈ ineqsProp2 b := by
      unfold ineqsProp2
      apply Finset.mem_union_left; apply Finset.mem_union_right
      exact Finset.mem_image.mpr ⟨(j, k), Finset.mem_univ _, rfl⟩
    have hpos := hineq _ hmem
    simp only [pDot, pMdual, pX, map_add, map_mul, map_sub, MvPolynomial.aeval_X] at hpos
    simp only [Mdual, q, p, zX, PiLp.inner_apply, PiLp.sub_apply, PiLp.add_apply,
      RCLike.inner_apply, conj_trivial, Fin.sum_univ_two]
    linarith only [hpos]
  have hM_sub (j k : Fin 3) (hjk : k ≠ j) : 0 < inner ℝ (Mdual j) (p j - p k) := by
    have hmem : pDot (pMdual j) (fun c => pX (j, true) c - pX (k, true) c) ∈ ineqsProp2 b := by
      unfold ineqsProp2
      apply Finset.mem_union_right
      exact Finset.mem_image.mpr ⟨(j, k), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjk⟩, rfl⟩
    have hpos := hineq _ hmem
    simp only [pDot, pMdual, pX, map_add, map_mul, map_sub, MvPolynomial.aeval_X] at hpos
    simp only [Mdual, q, p, zX, PiLp.inner_apply, PiLp.sub_apply, RCLike.inner_apply, conj_trivial,
      Fin.sum_univ_two]
    linarith only [hpos]
  have hDv_neg (i : Idx) : MvPolynomial.aeval z₀ (pDv b i) < 0 := by
    have hmem : -pDv b i ∈ ineqsProp2 b := by
      unfold ineqsProp2
      apply Finset.mem_union_left; apply Finset.mem_union_left; apply Finset.mem_union_left
      apply Finset.mem_union_left; apply Finset.mem_union_right
      exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
    have hpos := hineq _ hmem
    rw [map_neg] at hpos; linarith
  have hN_ne (j : Fin 3) : Ntab j ≠ 0 := by
    intro h0
    have hne : j + 1 ≠ j := by fin_cases j <;> decide
    have := hN_gap j (j + 1) hne
    rw [h0, inner_zero_left] at this; exact lt_irrefl 0 this
  have hM_ne (j : Fin 3) : Mdual j ≠ 0 := by
    intro h0
    have := hM_pos j
    rw [h0, inner_zero_left] at this; exact lt_irrefl 0 this
  have hrow_eval (z : Inputs) (i : Idx) :
      MvPolynomial.aeval z (pRow b i) =
        inner ℝ (if i.2 then zX z (i.1 + 1, false) - zX z (i.1, false)
          else zX z (i.1 - 1, true) - zX z (i.1, true))
          (basisVec (b i) + zD z i 0 • basisVec (!(b i))) := by
    rcases i with ⟨j, sg⟩
    cases sg
    · have h0lt : (0 : Fin 5).val < 4 := by decide
      have h0eq : (⟨(0 : Fin 5).val, h0lt⟩ : Fin 4) = 0 := rfl
      simp only [pRow, pSign, pDot, pT, pX, pD, forward, back, zX, zD, h0lt, ↓reduceDIte, h0eq,
        Bool.false_eq_true, ↓reduceIte, map_mul, map_add, map_sub, MvPolynomial.aeval_C,
        MvPolynomial.aeval_X, eq_ratCast, pBasisVec_cast, Rat.cast_neg, Rat.cast_one,
        PiLp.inner_apply, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, RCLike.inner_apply,
        conj_trivial, smul_eq_mul, Fin.sum_univ_two]
      ring
    · have h0lt : (0 : Fin 5).val < 4 := by decide
      have h0eq : (⟨(0 : Fin 5).val, h0lt⟩ : Fin 4) = 0 := rfl
      simp only [pRow, pSign, pDot, pT, pX, pD, forward, back, zX, zD, h0lt, ↓reduceDIte, h0eq,
        ↓reduceIte, map_mul, map_add, map_sub, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
        eq_ratCast, pBasisVec_cast, Rat.cast_one, PiLp.inner_apply, PiLp.sub_apply,
        PiLp.add_apply, PiLp.smul_apply, RCLike.inner_apply, conj_trivial, smul_eq_mul,
        Fin.sum_univ_two]
      ring
  have hDv_eval (i : Idx) :
      MvPolynomial.aeval z₀ (pDv b i) =
        inner ℝ (if i.2 then Mdual i.1 else Ntab i.1)
          (iteratedDeriv 2 (f i) 0 • basisVec (!(b i))) := by
    have hjet1 : z₀ (Sheet.slot (i, Sum.inr 1)) = iteratedDeriv 2 (f i) 0 := by
      have := congrFun hjets (Sheet.slot (i, Sum.inr 1))
      simpa [jetCoords] using this.symm
    rcases i with ⟨j, sg⟩
    cases sg
    · simp only [pDv, pNc, pSign, pDot, pX, pD, forward, back, Ntab, p, zX,
        Bool.false_eq_true, ↓reduceIte, map_mul, map_add, map_sub, MvPolynomial.aeval_C,
        MvPolynomial.aeval_X, eq_ratCast, pBasisVec_cast, Rat.cast_neg, Rat.cast_one, hjet1,
        PiLp.inner_apply, PiLp.sub_apply, PiLp.smul_apply, RCLike.inner_apply, conj_trivial,
        smul_eq_mul, Fin.sum_univ_two]
      ring
    · simp only [pDv, pNc, pSign, pDot, pX, pD, forward, back, Mdual, q, zX,
        ↓reduceIte, map_mul, map_add, map_sub, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
        eq_ratCast, pBasisVec_cast, Rat.cast_one, hjet1, PiLp.inner_apply, PiLp.sub_apply,
        PiLp.smul_apply, RCLike.inner_apply, conj_trivial, smul_eq_mul, Fin.sum_univ_two]
      ring
  have hrow0 (i : Idx) :
      inner ℝ (if i.2 then Mdual i.1 else Ntab i.1)
        (basisVec (b i) + deriv (f i) 0 • basisVec (!(b i))) = 0 := by
    have h0 := hZ_arc.self_of_nhds i
    rw [hZ0, hrow_eval z₀ i] at h0
    have hd0 : deriv (f i) 0 = zD z₀ i 0 := by simpa [(hξ_prop i).1, hZ0] using h0.2.1
    rw [hd0]; exact h0.2.2
  -- Step 3: Build the table support function `h_tab` (centered at `o = (q 0 + q 1 + q 2) / 3`)!
  let o : P := (3 : ℝ)⁻¹ • (q 0 + q 1 + q 2)
  let uN : Fin 3 → P := fun j => ‖Ntab j‖⁻¹ • Ntab j
  have huN_norm (j : Fin 3) : ‖uN j‖ = 1 := norm_smul_inv_self (hN_ne j)
  have huN_disj : Pairwise fun j k : Fin 3 => uN j ≠ uN k := by
    intro j k hjk heq_n
    have h1 : 0 < inner ℝ (uN j) (q j - q k) := by
      dsimp only [uN]; rw [real_inner_smul_left]
      exact mul_pos (inv_pos.mpr (norm_pos_iff.mpr (hN_ne j))) (hN_gap j k hjk.symm)
    have h2 : 0 < inner ℝ (uN k) (q k - q j) := by
      dsimp only [uN]; rw [real_inner_smul_left]
      exact mul_pos (inv_pos.mpr (norm_pos_iff.mpr (hN_ne k))) (hN_gap k j hjk)
    rw [← heq_n, ← neg_sub (q j) (q k), inner_neg_right] at h2
    linarith
  have huN_pos (j : Fin 3) : 0 < inner ℝ (uN j) (q j - o) := by
    dsimp only [uN]; rw [real_inner_smul_left]
    apply mul_pos (inv_pos.mpr (norm_pos_iff.mpr (hN_ne j)))
    have hdecomp : q j - o = (3 : ℝ)⁻¹ • ((q j - q (j + 1)) + (q j - q (j - 1))) := by
      have h01 : (0 : Fin 3) + 1 = 1 := rfl
      have h02 : (0 : Fin 3) - 1 = 2 := rfl
      have h12 : (1 : Fin 3) + 1 = 2 := rfl
      have h20 : (2 : Fin 3) + 1 = 0 := rfl
      have h21 : (2 : Fin 3) - 1 = 1 := rfl
      dsimp only [o]
      fin_cases j <;> (ext c; simp [h01, h02, h12, h20, h21, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply]; ring)
    rw [hdecomp, inner_smul_right, inner_add_right]
    have h1 : j + 1 ≠ j := by fin_cases j <;> decide
    have h2 : j - 1 ≠ j := by fin_cases j <;> decide
    exact mul_pos (by norm_num) (add_pos (hN_gap j (j + 1) h1) (hN_gap j (j - 1) h2))
  obtain ⟨h_tab, hh_tab_sg, _, htab_arcs⟩ :=
    complete_support_of_arcs (m := 3) (by decide)
      (fun j => q j - o) uN (fun j => b (j, false)) (fun j => f (j, false))
      huN_norm huN_disj
      (fun j => (hf_prop (j, false)).1)
      (fun j => (hf_prop (j, false)).2)
      (fun j => by
        dsimp only [uN]; rw [real_inner_smul_left]
        have := hrow0 (j, false); simp only [Bool.false_eq_true, ↓reduceIte] at this
        rw [this, mul_zero])
      huN_pos
      (fun j k hkj => by
        have h1 : 0 < inner ℝ (uN j) (q j - q k) := by
          dsimp only [uN]; rw [real_inner_smul_left]
          exact mul_pos (inv_pos.mpr (norm_pos_iff.mpr (hN_ne j))) (hN_gap j k hkj)
        have hsub : (q j - o) - (q k - o) = q j - q k := by abel
        rw [← hsub, inner_sub_right] at h1; linarith)
      (fun j => by
        dsimp only [uN]; rw [real_inner_smul_left]
        have h1 := hDv_neg (j, false)
        rw [hDv_eval (j, false)] at h1; simp only [Bool.false_eq_true, ↓reduceIte] at h1
        exact mul_neg_of_pos_of_neg (inv_pos.mpr (norm_pos_iff.mpr (hN_ne j))) h1)
  choose θ_tab hθ_tab_0 hθ_tab_sm hθ_tab_sup hθ_tab_orth htab_gr using htab_arcs
  -- Step 4: Build the EVEN dual support function `h_dual` (`m = 6`, symmetric) and `SmoothNorm F`!
  let uM : Fin 3 → P := fun j => ‖Mdual j‖⁻¹ • Mdual j
  have huM_norm (j : Fin 3) : ‖uM j‖ = 1 := norm_smul_inv_self (hM_ne j)
  let xD : Fin 6 → P := fun k => let ⟨j, sg⟩ := fin6Equiv k; if sg then -p j else p j
  let nD : Fin 6 → P := fun k => let ⟨j, sg⟩ := fin6Equiv k; if sg then -uM j else uM j
  let bD : Fin 6 → Bool := fun k => b ((fin6Equiv k).1, true)
  let fD : Fin 6 → ℝ → ℝ := fun k =>
    let ⟨j, sg⟩ := fin6Equiv k
    if sg then fun s => -f (j, true) (-s) else f (j, true)
  have hfD_deriv (j : Fin 3) (s : ℝ) :
      deriv (fun τ => -f (j, true) (-τ)) s = deriv (f (j, true)) (-s) := by
    by_cases hd : DifferentiableAt ℝ (f (j, true)) (-s)
    · have h1 : HasDerivAt (fun τ => f (j, true) (-τ)) (deriv (f (j, true)) (-s) * (-1)) s :=
        show HasDerivAt (f (j, true) ∘ fun τ => -τ) _ s from hd.hasDerivAt.comp s (hasDerivAt_neg s)
      have h2 := h1.neg
      simpa using h2.deriv
    · have hnd : ¬ DifferentiableAt ℝ (fun τ => -f (j, true) (-τ)) s := by
        intro h; apply hd
        have h' : DifferentiableAt ℝ (fun τ => -f (j, true) (-τ)) (-(-s)) := by rwa [neg_neg]
        have hcomp : DifferentiableAt ℝ (fun τ => -(-f (j, true) (-(-τ)))) (-s) :=
          (DifferentiableAt.comp (-s) h' differentiableAt_id.neg).neg
        have heq : (fun τ => -(-f (j, true) (-(-τ)))) = f (j, true) := by funext τ; simp
        rwa [heq] at hcomp
      rw [deriv_zero_of_not_differentiableAt hd, deriv_zero_of_not_differentiableAt hnd]
  have hfD_d2 (j : Fin 3) :
      iteratedDeriv 2 (fun τ => -f (j, true) (-τ)) 0 = -iteratedDeriv 2 (f (j, true)) 0 := by
    have hd1_eq : deriv (fun τ => -f (j, true) (-τ)) = fun τ => deriv (f (j, true)) (-τ) :=
      funext (hfD_deriv j)
    rw [iteratedDeriv_succ, iteratedDeriv_one, hd1_eq, iteratedDeriv_succ, iteratedDeriv_one]
    have hd1_sm : ContDiffAt ℝ ∞ (deriv (f (j, true))) 0 :=
      (((hf_prop (j, true)).2.self_of_nhds.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const)
    have hd2 : HasDerivAt (deriv (f (j, true))) (deriv (deriv (f (j, true))) 0) (-0) := by
      simpa using (hd1_sm.differentiableAt (by simp)).hasDerivAt
    have hcomp : HasDerivAt (fun τ => deriv (f (j, true)) (-τ)) (deriv (deriv (f (j, true))) 0 * (-1)) 0 :=
      show HasDerivAt (deriv (f (j, true)) ∘ fun τ => -τ) _ 0 from
        hd2.comp (0 : ℝ) (hasDerivAt_neg (0 : ℝ))
    simpa using hcomp.deriv
  have hnD_gap (a c : Fin 6) (hca : c ≠ a) : inner ℝ (nD a) (xD c) < inner ℝ (nD a) (xD a) := by
    have hne : fin6Equiv c ≠ fin6Equiv a := fun h => hca (fin6Equiv.injective h)
    rcases ha : fin6Equiv a with ⟨j, sga⟩
    rcases hc : fin6Equiv c with ⟨k, sgc⟩
    rw [ha, hc] at hne
    have hpos_m : 0 < ‖Mdual j‖⁻¹ := inv_pos.mpr (norm_pos_iff.mpr (hM_ne j))
    cases sga <;> cases sgc
    · have hkj : k ≠ j := fun h => hne (by simp [h])
      have h1 := mul_pos hpos_m (hM_sub j k hkj)
      simp only [nD, xD, ha, hc, uM, Bool.false_eq_true, ↓reduceIte, real_inner_smul_left]
      rw [inner_sub_right] at h1; linarith
    · have h1 := mul_pos hpos_m (hM_add j k)
      simp only [nD, xD, ha, hc, uM, Bool.false_eq_true, ↓reduceIte, real_inner_smul_left, inner_neg_right]
      rw [inner_add_right] at h1; linarith
    · have h1 := mul_pos hpos_m (hM_add j k)
      simp only [nD, xD, ha, hc, uM, Bool.false_eq_true, ↓reduceIte, inner_neg_left, inner_neg_right,
        real_inner_smul_left]
      rw [inner_add_right] at h1; linarith
    · have hkj : k ≠ j := fun h => hne (by simp [h])
      have h1 := mul_pos hpos_m (hM_sub j k hkj)
      simp only [nD, xD, ha, hc, uM, ↓reduceIte, inner_neg_left, inner_neg_right, real_inner_smul_left]
      rw [inner_sub_right] at h1; linarith
  have hnD_disj : Pairwise fun a c : Fin 6 => nD a ≠ nD c := by
    intro a c hac heq_n
    have h1 := hnD_gap a c hac.symm
    have h2 := hnD_gap c a hac
    rw [← heq_n] at h2; linarith
  obtain ⟨h_dual, hh_dual_sg, hh_dual_sym, hdual_arcs⟩ :=
    complete_support_of_arcs (m := 6) (by decide) xD nD bD fD
      (fun k => by rcases h : fin6Equiv k with ⟨j, sg⟩; cases sg <;> simp [nD, h, huM_norm j])
      hnD_disj
      (fun k => by rcases h : fin6Equiv k with ⟨j, sg⟩; cases sg <;> simp [fD, h, (hf_prop (j, true)).1])
      (fun k => by
        rcases h : fin6Equiv k with ⟨j, sg⟩
        cases sg
        · simpa [fD, h] using (hf_prop (j, true)).2
        · have hneg_tend : Tendsto (fun s : ℝ => -s) (𝓝 (0 : ℝ)) (𝓝 (0 : ℝ)) := by
            simpa using (continuous_neg.continuousAt (x := (0 : ℝ))).tendsto
          filter_upwards [hneg_tend.eventually (hf_prop (j, true)).2] with s hs
          have hcomp : ContDiffAt ℝ ∞ (fun τ => f (j, true) (-τ)) s :=
            show ContDiffAt ℝ ∞ (f (j, true) ∘ fun τ => -τ) s from hs.comp s contDiffAt_id.neg
          simpa [fD, h] using hcomp.neg)
      (fun k => by
        rcases h : fin6Equiv k with ⟨j, sg⟩
        have h0 := hrow0 (j, true); simp only [↓reduceIte] at h0
        cases sg
        · simp only [nD, bD, fD, h, uM, Bool.false_eq_true, ↓reduceIte, real_inner_smul_left, h0, mul_zero]
        · simp only [nD, bD, fD, h, uM, ↓reduceIte, hfD_deriv j 0, neg_zero, inner_neg_left,
            real_inner_smul_left, h0, mul_zero, neg_zero])
      (fun k => by
        rcases h : fin6Equiv k with ⟨j, sg⟩
        have hpos_m : 0 < ‖Mdual j‖⁻¹ := inv_pos.mpr (norm_pos_iff.mpr (hM_ne j))
        cases sg <;> simp only [nD, xD, h, uM, Bool.false_eq_true, ↓reduceIte, inner_neg_left,
          inner_neg_right, neg_neg, real_inner_smul_left] <;> exact mul_pos hpos_m (hM_pos j))
      hnD_gap
      (fun k => by
        rcases h : fin6Equiv k with ⟨j, sg⟩
        have hpos_m : 0 < ‖Mdual j‖⁻¹ := inv_pos.mpr (norm_pos_iff.mpr (hM_ne j))
        have h1 := hDv_neg (j, true)
        rw [hDv_eval (j, true)] at h1; simp only [↓reduceIte] at h1
        cases sg
        · simp only [nD, bD, fD, h, uM, Bool.false_eq_true, ↓reduceIte, real_inner_smul_left]
          exact mul_neg_of_pos_of_neg hpos_m h1
        · simp only [nD, bD, fD, h, uM, ↓reduceIte, hfD_d2 j, neg_smul, inner_neg_left,
            inner_neg_right, neg_neg, real_inner_smul_left]
          exact mul_neg_of_pos_of_neg hpos_m h1)
  have hh_dual_even : Homogeneous h_dual := by
    apply hh_dual_sym
    refine ⟨fin6Flip, fun k => ?_⟩
    have hflip : fin6Equiv (fin6Flip k) = ((fin6Equiv k).1, !(fin6Equiv k).2) := by
      fin_cases k <;> decide
    rcases h : fin6Equiv k with ⟨j, sg⟩
    rw [h] at hflip
    cases sg
    · refine ⟨by simp [xD, h, hflip], by simp [nD, h, hflip], by simp [bD, h, hflip], fun s => by simp [fD, h, hflip]⟩
    · refine ⟨by simp [xD, h, hflip], by simp [nD, h, hflip], by simp [bD, h, hflip], fun s => by simp [fD, h, hflip]⟩
  obtain ⟨F, hF, hF_eq⟩ := smoothNorm_of_even_strongGauge hh_dual_sg hh_dual_even
  -- Extract the 3 positive-branch dual arcs `k = fin6Equiv.symm (j, false)`!
  have hdual_pos (j : Fin 3) := hdual_arcs (fin6Equiv.symm (j, false))
  have hdual_pos_clean (j : Fin 3) : ∃ θ : ℝ → ℝ,
      direction (θ 0) = uM j ∧ ContDiffAt ℝ ∞ θ 0 ∧
      (∀ᶠ s in 𝓝 (0 : ℝ), supportPt (F : P → ℝ) (θ s) = arc (p j) (b (j, true)) (f (j, true)) s) ∧
      (∀ᶠ s in 𝓝 (0 : ℝ),
        inner ℝ (direction (θ s)) (basisVec (b (j, true)) + deriv (f (j, true)) s • basisVec (!(b (j, true)))) = 0) ∧
      GraphAt (frontier (dualBody F)) (p j) (b (j, true)) (f (j, true)) := by
    obtain ⟨θ, h0, hsm, hsup, horth, hgr⟩ := hdual_pos j
    have hev : fin6Equiv (fin6Equiv.symm (j, false)) = (j, false) := fin6Equiv.apply_symm_apply _
    rw [frontier_dualBody_eq hF, hF_eq]
    refine ⟨θ, by simpa [nD, hev] using h0, hsm, ?_, ?_, by simpa [xD, bD, fD, hev] using hgr⟩
    · filter_upwards [hsup] with s hs; simpa [hF_eq, xD, bD, fD, hev] using hs
    · filter_upwards [horth] with s hs; simpa [bD, fD, hev] using hs
  choose θ_dual hθ_dual_0 hθ_dual_sm hθ_dual_sup hθ_dual_orth hdual_gr using hdual_pos_clean
  -- Step 5: Define `Ω₀ = body (dual h_tab) 0` and verify `S₀ r ∈ triangles F Ω₀` for all `r` near `(0, 0)`!
  let μ_tab := StrongGauge.dual h_tab
  have hμ_tab : StrongGauge μ_tab := hh_tab_sg.strong_dual le_rfl
  let Ω₀ : Set P := StrongGauge.body μ_tab 0
  have hΩ₀_dom : Domain Ω₀ := hμ_tab.body_domain le_rfl 0
  have hΩ₀_pos : Positive Ω₀ := hμ_tab.body_positive 0
  have h0_mem : (0 : P) ∈ Ω₀ := hμ_tab.body_mem 0
  have hsup_Ω₀ : support Ω₀ = h_tab := by
    funext v; simpa [Ω₀, μ_tab] using hh_tab_sg.realizes le_rfl 0 v
  let ψ : Fin 3 → ℝ × ℝ → ℝ := fun j r => θ_tab j (ξ (j, false) r)
  let φ : Fin 3 → ℝ × ℝ → ℝ := fun j r => θ_dual j (ξ (j, true) r)
  let S₀ : ℝ × ℝ → State 2 := fun r =>
    (supportPt (support Ω₀) (ψ 0 r), normalized F (direction (φ 0 r)))
  have hψ_cont (j : Fin 3) : ContinuousAt (ψ j) (0, 0) :=
    show ContinuousAt (θ_tab j ∘ ξ (j, false)) (0, 0) from
      ((hξ_prop (j, false)).1.symm ▸ (hθ_tab_sm j).continuousAt).comp (hξ_prop (j, false)).2.continuousAt
  have hφ_cont (j : Fin 3) : ContinuousAt (φ j) (0, 0) :=
    show ContinuousAt (θ_dual j ∘ ξ (j, true)) (0, 0) from
      ((hξ_prop (j, true)).1.symm ▸ (hθ_dual_sm j).continuousAt).comp (hξ_prop (j, true)).2.continuousAt
  have hψ0_dir (j : Fin 3) : direction (ψ j (0, 0)) = uN j := by
    simp [ψ, (hξ_prop (j, false)).1, hθ_tab_0 j]
  have hφ0_dir (j : Fin 3) : direction (φ j (0, 0)) = uM j := by
    simp [φ, (hξ_prop (j, true)).1, hθ_dual_0 j]
  -- Gather all neighborhood conditions at `r = (0, 0)` for `triangle_of_support_pair`!
  have htri_ev : ∀ᶠ r in 𝓝 ((0 : ℝ), (0 : ℝ)),
      S₀ r ∈ triangles F Ω₀ ∧
      (∀ j : Fin 3, atContact F Ω₀ (S₀ r) (j, false) = zX (Z r) (j, false) - o ∧
        atContact F Ω₀ (S₀ r) (j, true) = zX (Z r) (j, true)) := by
    have hξ_tend (i : Idx) : Tendsto (ξ i) (𝓝 ((0 : ℝ), (0 : ℝ))) (𝓝 (0 : ℝ)) := by
      simpa [(hξ_prop i).1] using (hξ_prop i).2.continuousAt.tendsto
    have htab_ev : ∀ᶠ r in 𝓝 ((0 : ℝ), (0 : ℝ)), ∀ j : Fin 3,
        supportPt (support Ω₀) (ψ j r) = arc (q j - o) (b (j, false)) (f (j, false)) (ξ (j, false) r) ∧
        inner ℝ (direction (ψ j r))
          (basisVec (b (j, false)) + deriv (f (j, false)) (ξ (j, false) r) • basisVec (!(b (j, false)))) = 0 := by
      rw [eventually_all]; intro j
      filter_upwards [(hξ_tend (j, false)).eventually (hθ_tab_sup j),
        (hξ_tend (j, false)).eventually (hθ_tab_orth j)] with r hr1 hr2
      exact ⟨by rwa [hsup_Ω₀], hr2⟩
    have hdual_ev : ∀ᶠ r in 𝓝 ((0 : ℝ), (0 : ℝ)), ∀ j : Fin 3,
        supportPt (F : P → ℝ) (φ j r) = arc (p j) (b (j, true)) (f (j, true)) (ξ (j, true) r) ∧
        inner ℝ (direction (φ j r))
          (basisVec (b (j, true)) + deriv (f (j, true)) (ξ (j, true) r) • basisVec (!(b (j, true)))) = 0 := by
      rw [eventually_all]; intro j
      filter_upwards [(hξ_tend (j, true)).eventually (hθ_dual_sup j),
        (hξ_tend (j, true)).eventually (hθ_dual_orth j)] with r hr1 hr2
      exact ⟨hr1, hr2⟩
    -- Continuous strict signs at `r = (0, 0)`:
    have hsigns_ev : ∀ᶠ r in 𝓝 ((0 : ℝ), (0 : ℝ)), ∀ j : Fin 3,
        0 < inner ℝ (direction (φ j r)) (zX (Z r) (j + 1, false) - zX (Z r) (j, false)) ∧
        0 < inner ℝ (direction (ψ j r)) (zX (Z r) (j - 1, true) - zX (Z r) (j, true)) ∧
        inner ℝ (direction (ψ j r)) (direction (φ j r)) < 0 ∧
        0 < inner ℝ (direction (ψ (j + 1) r)) (direction (φ j r)) ∧
        axisCos (b (j, false)) (ψ j r) ≠ 0 ∧
        axisCos (b (j, true)) (φ j r) ≠ 0 := by
      rw [eventually_all]; intro j
      have hzX_cont (i : Idx) : ContinuousAt (fun r => zX (Z r) i) (0, 0) := by
        have h1 : ContinuousAt (fun r : ℝ × ℝ => (WithLp.toLp 2 fun c : Fin 2 =>
            Z r (Sheet.slot (i, Sum.inl c)) : P)) (0, 0) := by
          refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).continuousAt.comp ?_
          rw [continuousAt_pi]; intro c
          exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 36 => ℝ)
            (Sheet.slot (i, Sum.inl c))).continuous.continuousAt.comp hZ_an.continuousAt
        exact h1
      have hℓ0 : 0 < inner ℝ (direction (φ j (0, 0))) (zX (Z (0, 0)) (j + 1, false) - zX (Z (0, 0)) (j, false)) := by
        rw [hφ0_dir j, hZ0]
        change 0 < inner ℝ (uM j) (Mdual j)
        dsimp only [uM]; rw [real_inner_smul_left, real_inner_self_eq_norm_sq]
        have hn : 0 < ‖Mdual j‖ := norm_pos_iff.mpr (hM_ne j)
        rw [sq, inv_mul_cancel_left₀ hn.ne']; exact hn
      have hlam0 : 0 < inner ℝ (direction (ψ j (0, 0))) (zX (Z (0, 0)) (j - 1, true) - zX (Z (0, 0)) (j, true)) := by
        rw [hψ0_dir j, hZ0]
        change 0 < inner ℝ (uN j) (Ntab j)
        dsimp only [uN]; rw [real_inner_smul_left, real_inner_self_eq_norm_sq]
        have hn : 0 < ‖Ntab j‖ := norm_pos_iff.mpr (hN_ne j)
        rw [sq, inv_mul_cancel_left₀ hn.ne']; exact hn
      have hin0 : inner ℝ (direction (ψ j (0, 0))) (direction (φ j (0, 0))) < 0 := by
        rw [hψ0_dir j, hφ0_dir j]; dsimp only [uN, uM]
        rw [real_inner_smul_left, inner_smul_right]
        have h1 : inner ℝ (Ntab j) (Mdual j) < 0 := by
          have := hN_gap j (j + 1) (by fin_cases j <;> decide)
          have hneg : Mdual j = -(q j - q (j + 1)) := by dsimp only [Mdual]; abel
          rw [hneg, inner_neg_right]; linarith
        exact mul_neg_of_pos_of_neg (inv_pos.mpr (norm_pos_iff.mpr (hN_ne j)))
          (mul_neg_of_pos_of_neg (inv_pos.mpr (norm_pos_iff.mpr (hM_ne j))) h1)
      have hout0 : 0 < inner ℝ (direction (ψ (j + 1) (0, 0))) (direction (φ j (0, 0))) := by
        rw [hψ0_dir (j + 1), hφ0_dir j]; dsimp only [uN, uM]
        rw [real_inner_smul_left, inner_smul_right]
        have h1 : 0 < inner ℝ (Ntab (j + 1)) (Mdual j) := hN_gap (j + 1) j (by fin_cases j <;> decide)
        exact mul_pos (inv_pos.mpr (norm_pos_iff.mpr (hN_ne (j + 1))))
          (mul_pos (inv_pos.mpr (norm_pos_iff.mpr (hM_ne j))) h1)
      have hcf0 : axisCos (b (j, false)) (ψ j (0, 0)) ≠ 0 := by
        intro h0
        have hor := hrow0 (j, false); simp only [Bool.false_eq_true, ↓reduceIte] at hor
        have hdir : direction (ψ j (0, 0)) = uN j := hψ0_dir j
        have hor' : inner ℝ (direction (ψ j (0, 0)))
            (basisVec (b (j, false)) + deriv (f (j, false)) 0 • basisVec (!(b (j, false)))) = 0 := by
          rw [hdir]; dsimp only [uN]; rw [real_inner_smul_left, hor, mul_zero]
        cases hbj : b (j, false) <;> simp [hbj, axisCos] at h0 <;>
          simp [hbj, basisVec, direction, PiLp.inner_apply, Fin.sum_univ_two, h0] at hor' <;>
          (have hsq := Real.cos_sq_add_sin_sq (ψ j (0, 0)); rw [h0, hor'] at hsq; norm_num at hsq)
      have hct0 : axisCos (b (j, true)) (φ j (0, 0)) ≠ 0 := by
        intro h0
        have hor := hrow0 (j, true); simp only [↓reduceIte] at hor
        have hdir : direction (φ j (0, 0)) = uM j := hφ0_dir j
        have hor' : inner ℝ (direction (φ j (0, 0)))
            (basisVec (b (j, true)) + deriv (f (j, true)) 0 • basisVec (!(b (j, true)))) = 0 := by
          rw [hdir]; dsimp only [uM]; rw [real_inner_smul_left, hor, mul_zero]
        cases hbj : b (j, true) <;> simp [hbj, axisCos] at h0 <;>
          simp [hbj, basisVec, direction, PiLp.inner_apply, Fin.sum_univ_two, h0] at hor' <;>
          (have hsq := Real.cos_sq_add_sin_sq (φ j (0, 0)); rw [h0, hor'] at hsq; norm_num at hsq)
      have hc_ℓ : ContinuousAt (fun r => inner ℝ (direction (φ j r))
          (zX (Z r) (j + 1, false) - zX (Z r) (j, false))) (0, 0) :=
        (direction_contDiff.continuous.continuousAt.comp (hφ_cont j)).inner
          ((hzX_cont (j + 1, false)).sub (hzX_cont (j, false)))
      have hc_lam : ContinuousAt (fun r => inner ℝ (direction (ψ j r))
          (zX (Z r) (j - 1, true) - zX (Z r) (j, true))) (0, 0) :=
        (direction_contDiff.continuous.continuousAt.comp (hψ_cont j)).inner
          ((hzX_cont (j - 1, true)).sub (hzX_cont (j, true)))
      have hc_in : ContinuousAt (fun r => inner ℝ (direction (ψ j r)) (direction (φ j r))) (0, 0) :=
        (direction_contDiff.continuous.continuousAt.comp (hψ_cont j)).inner
          (direction_contDiff.continuous.continuousAt.comp (hφ_cont j))
      have hc_out : ContinuousAt (fun r => inner ℝ (direction (ψ (j + 1) r)) (direction (φ j r))) (0, 0) :=
        (direction_contDiff.continuous.continuousAt.comp (hψ_cont (j + 1))).inner
          (direction_contDiff.continuous.continuousAt.comp (hφ_cont j))
      have hc_axis (b0 : Bool) : Continuous (axisCos b0) := by
        cases b0
        · change Continuous Real.sin; exact Real.continuous_sin
        · change Continuous Real.cos; exact Real.continuous_cos
      have hc_cf : ContinuousAt (fun r => axisCos (b (j, false)) (ψ j r)) (0, 0) :=
        (hc_axis _).continuousAt.comp (hψ_cont j)
      have hc_ct : ContinuousAt (fun r => axisCos (b (j, true)) (φ j r)) (0, 0) :=
        (hc_axis _).continuousAt.comp (hφ_cont j)
      filter_upwards [hc_ℓ.eventually (lt_mem_nhds hℓ0), hc_lam.eventually (lt_mem_nhds hlam0),
        hc_in.eventually (gt_mem_nhds hin0), hc_out.eventually (lt_mem_nhds hout0),
        hc_cf.eventually (eventually_ne_nhds hcf0), hc_ct.eventually (eventually_ne_nhds hct0)]
        with r h1 h2 h3 h4 h5 h6
      exact ⟨h1, h2, h3, h4, h5, h6⟩
    filter_upwards [hZ_arc, htab_ev, hdual_ev, hsigns_ev] with r harc htab hdual hsg
    have hX_eq (j : Fin 3) : supportPt (support Ω₀) (ψ j r) = zX (Z r) (j, false) - o := by
      rw [(htab j).1, (harc (j, false)).1]; simp [arc, q]; abel
    have hP_eq (j : Fin 3) : supportPt (F : P → ℝ) (φ j r) = zX (Z r) (j, true) := by
      rw [(hdual j).1, (harc (j, true)).1]
    have htan_ne (i : Idx) : basisVec (b i) + deriv (f i) (ξ i r) • basisVec (!(b i)) ≠ 0 := by
      intro h0
      have := congrArg (along (b i)) h0
      cases hbi : b i <;> simp [along, basisVec, hbi] at this
    have hchord (j : Fin 3) :
        supportPt (support Ω₀) (ψ (j + 1) r) - supportPt (support Ω₀) (ψ j r) =
          inner ℝ (direction (φ j r)) (zX (Z r) (j + 1, false) - zX (Z r) (j, false)) • direction (φ j r) := by
      rw [hX_eq (j + 1), hX_eq j, sub_sub_sub_cancel_right]
      have hrow_t := (harc (j, true)).2.2
      rw [hrow_eval (Z r) (j, true)] at hrow_t
      simp only [↓reduceIte] at hrow_t
      rw [← (harc (j, true)).2.1] at hrow_t
      exact parallel_of_orth_nonzero (htan_ne (j, true)) (direction_norm _) (hdual j).2 hrow_t
    have hjump (j : Fin 3) :
        supportPt (F : P → ℝ) (φ (j - 1) r) - supportPt (F : P → ℝ) (φ j r) =
          inner ℝ (direction (ψ j r)) (zX (Z r) (j - 1, true) - zX (Z r) (j, true)) • direction (ψ j r) := by
      rw [hP_eq (j - 1), hP_eq j]
      have hrow_f := (harc (j, false)).2.2
      rw [hrow_eval (Z r) (j, false)] at hrow_f
      simp only [Bool.false_eq_true, ↓reduceIte] at hrow_f
      rw [← (harc (j, false)).2.1] at hrow_f
      exact parallel_of_orth_nonzero (htan_ne (j, false)) (direction_norm _) (htab j).2 hrow_f
    have hres := triangle_of_support_pair hF hΩ₀_dom hΩ₀_pos h0_mem (b := b)
      (φ := fun j => φ j r) (ψ := fun j => ψ j r)
      (ℓ := fun j => inner ℝ (direction (φ j r)) (zX (Z r) (j + 1, false) - zX (Z r) (j, false)))
      (lam := fun j => inner ℝ (direction (ψ j r)) (zX (Z r) (j - 1, true) - zX (Z r) (j, true)))
      (fun j => (hsg j).1) hchord hjump
      (fun j => (hsg j).2.2.1) (fun j => (hsg j).2.2.2.1)
      (fun j => (hsg j).2.2.2.2.1) (fun j => (hsg j).2.2.2.2.2)
    refine ⟨hres.1, fun j => ?_⟩
    have hc := hres.2.1 j
    exact ⟨hc.1.trans (hX_eq j), hc.2.trans (hP_eq j)⟩
  -- Step 6: Build the open neighborhood `U₀ ⊆ outgoing F Ω₀` around `s₀ := S₀ (0, 0)` via `readPair`!
  let s₀ : State 2 := S₀ (0, 0)
  have hs₀_tri := htri_ev.self_of_nhds
  have hs₀_out : s₀ ∈ outgoing F Ω₀ := (hs₀_tri.1.2.2.2 0 hs₀_tri.1.1).choose_spec.1.1
  have hs₀_X0 : s₀.1 = q 0 - o := by
    have := (hs₀_tri.2 0).1; simpa [atContact, hZ0, q] using this
  have hs₀_P0 : momVector F s₀.2 = p 0 := by
    have := (hs₀_tri.2 0).2; simpa [atContact, hZ0, p] using this
  let readPair : State 2 → ℝ × ℝ := fun t =>
    (along (b (0, false)) (t.1 - (q 0 - o)), along (b (0, true)) (momVector F t.2 - p 0))
  have hread_s0 : readPair s₀ = (0, 0) :=
    Prod.ext
      (by change along (b (0, false)) (s₀.1 - (q 0 - o)) = 0; rw [hs₀_X0, sub_self]; cases b (0, false) <;> rfl)
      (by change along (b (0, true)) (momVector F s₀.2 - p 0) = 0; rw [hs₀_P0, sub_self]; cases b (0, true) <;> rfl)
  have halong_cont (b0 : Bool) : Continuous (along b0) := by
    cases b0
    · exact PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 0
    · exact PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 1
  have hread_cont : ContinuousAt readPair s₀ := by
    have h1 : ContinuousAt (fun t : State 2 => along (b (0, false)) (t.1 - (q 0 - o))) s₀ :=
      (halong_cont _).continuousAt.comp (continuousAt_fst.sub continuousAt_const)
    have h2 : ContinuousAt (fun t : State 2 => along (b (0, true)) (momVector F t.2 - p 0)) s₀ :=
      (halong_cont _).continuousAt.comp
        (((Chord.mom_smooth hF (unit_ne_zero hs₀_out.2.1)).continuousAt.comp (f := Prod.snd) continuousAt_snd).sub
          continuousAt_const)
    exact h1.prodMk h2
  have hread_tend : Tendsto readPair (𝓝 s₀) (𝓝 ((0 : ℝ), (0 : ℝ))) := by
    simpa [hread_s0] using hread_cont.tendsto
  obtain ⟨δ_per, hδ_per, hball_per⟩ := Metric.mem_nhds_iff.mp htri_ev
  obtain ⟨H, hH, _, hFH⟩ := Polar.dual_body le_rfl hF
  have hread_inv : ∀ᶠ t in 𝓝 s₀, t ∈ outgoing F Ω₀ → S₀ (readPair t) = t := by
    have hgr0_tab : ∀ᶠ y in 𝓝 (q 0 - o), y ∈ frontier Ω₀ ↔
        along (!(b (0, false))) (y - (q 0 - o)) = f (0, false) (along (b (0, false)) (y - (q 0 - o))) :=
      (htab_gr 0).2.2.2
    have hgr0_dual : ∀ᶠ y in 𝓝 (p 0), y ∈ frontier (dualBody F) ↔
        along (!(b (0, true))) (y - p 0) = f (0, true) (along (b (0, true)) (y - p 0)) :=
      (hdual_gr 0).2.2.2
    have hmom_tend : Tendsto (fun t : State 2 => momVector F t.2) (𝓝 s₀) (𝓝 (p 0)) := by
      have hc : ContinuousAt (fun t : State 2 => momVector F t.2) s₀ :=
        show ContinuousAt (momVector F ∘ Prod.snd) s₀ from
          (Chord.mom_smooth hF (unit_ne_zero hs₀_out.2.1)).continuousAt.comp continuousAt_snd
      simpa [hs₀_P0] using hc.tendsto
    have hfst_tend : Tendsto (fun t : State 2 => t.1) (𝓝 s₀) (𝓝 (q 0 - o)) := by
      have hc : ContinuousAt (fun t : State 2 => t.1) s₀ := continuousAt_fst
      simpa [hs₀_X0] using hc.tendsto
    filter_upwards [hfst_tend.eventually hgr0_tab, hmom_tend.eventually hgr0_dual,
      hread_tend.eventually hξ_free, hread_tend.eventually hZ_arc,
      hread_tend.eventually htri_ev] with t ht_tab ht_dual hr_free hr_arc hr_tri hout_t
    set r := readPair t
    have ht1_eq : t.1 = (S₀ r).1 := by
      have hiff := ht_tab.mp hout_t.1
      have hSr1 : (S₀ r).1 = arc (q 0 - o) (b (0, false)) (f (0, false)) r.1 := by
        have h1 := (hr_tri.2 0).1
        have h2 := (hr_arc (0, false)).1
        rw [hr_free.1] at h2
        simp only [atContact, Fin.val_zero, Function.iterate_zero_apply, Bool.false_eq_true, ↓reduceIte] at h1
        rw [h1, h2]; simp [arc, q]; abel
      rw [hSr1]
      ext c
      cases hbf : b (0, false) <;>
        simp only [r, readPair, along, hbf, Bool.not_false, Bool.not_true, ↓reduceIte,
          Bool.false_eq_true, PiLp.sub_apply] at hiff ⊢ <;>
        fin_cases c <;> simp [arc, basisVec] <;> linarith
    have hmom_eq : momVector F t.2 = momVector F (S₀ r).2 := by
      have hp_fr : momVector F t.2 ∈ frontier (dualBody F) := by
        rw [frontier_dualBody_eq hF]
        have hhF : StrongGauge (F : P → ℝ) :=
          ⟨fun a ha x => by simpa [Real.norm_of_nonneg ha] using map_smul_eq_mul F a x,
           fun x hx => (hF.2.2 x hx).1, fun x hx => hF.pos hx, fun x hx => (hF.2.2 x hx).2⟩
        have hdual_val : StrongGauge.dual (F : P → ℝ) (momVector F t.2) = 1 := by
          obtain ⟨θ_t, hθ_t⟩ := exists_direction_of_norm_one (norm_smul_inv_self (unit_ne_zero hout_t.2.1))
          have ht2_eq : t.2 = normalized F (direction θ_t) := by
            have hv_eq : t.2 = ‖t.2‖ • direction θ_t := by
              rw [hθ_t, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr (unit_ne_zero hout_t.2.1)), one_smul]
            have hFd : F (direction θ_t) = ‖t.2‖⁻¹ := by
              have h1 := hout_t.2.1
              conv_lhs at h1 => rw [hv_eq]
              rw [hhF.hom _ (norm_nonneg _)] at h1
              exact eq_inv_of_mul_eq_one_right h1
            simp only [normalized, hFd, inv_inv]; exact hv_eq
          rw [ht2_eq, show momVector F (normalized F (direction θ_t)) = supportPt (F : P → ℝ) θ_t by
            dsimp only [supportPt, momVector]; rw [hF.momentum_unit (direction_ne θ_t)]; rfl]
          exact supportPt_dual_eq hhF θ_t
        exact (hhF.strong_dual le_rfl).frontier_of_val (by simpa using hdual_val)
      have hiff := ht_dual.mp hp_fr
      have hSrP : momVector F (S₀ r).2 = arc (p 0) (b (0, true)) (f (0, true)) r.2 := by
        have h1 := (hr_tri.2 0).2
        have h2 := (hr_arc (0, true)).1
        rw [hr_free.2] at h2
        simp only [atContact, Fin.val_zero, Function.iterate_zero_apply, ↓reduceIte] at h1
        rw [h1, h2]
      rw [hSrP]
      ext c
      cases hbt : b (0, true) <;>
        simp only [r, readPair, along, hbt, Bool.not_false, Bool.not_true, ↓reduceIte,
          Bool.false_eq_true, PiLp.sub_apply] at hiff ⊢ <;>
        fin_cases c <;> simp [arc, basisVec] <;> linarith
    have ht2_eq : t.2 = (S₀ r).2 := by
      have hSr_unit : F (S₀ r).2 = 1 := hF.unit (direction_ne _)
      have h1 := (Chord.momentum_inverse hF hH hFH hout_t.2.1).1
      have h2 := (Chord.momentum_inverse hF hH hFH hSr_unit).1
      rw [← h1, ← h2, hmom_eq]
    exact Prod.ext ht1_eq.symm ht2_eq.symm
  obtain ⟨δ_s, hδ_s, hball_s⟩ := Metric.mem_nhds_iff.mp hread_inv
  let W₀ : Set (State 2) :=
    Metric.ball s₀ δ_s ∩ {t : State 2 | t.2 ≠ 0 ∧ readPair t ∈ Metric.ball ((0 : ℝ), (0 : ℝ)) δ_per}
  have hW₀_open : IsOpen W₀ := by
    refine Metric.isOpen_ball.inter ?_
    rw [isOpen_iff_mem_nhds]
    rintro ⟨x, v⟩ ⟨hv_ne, hr_mem⟩
    have hc_r : ContinuousAt readPair (x, v) := by
      have h1 : ContinuousAt (fun t : State 2 => along (b (0, false)) (t.1 - (q 0 - o))) (x, v) :=
        (halong_cont _).continuousAt.comp (continuousAt_fst.sub continuousAt_const)
      have h2 : ContinuousAt (fun t : State 2 => along (b (0, true)) (momVector F t.2 - p 0)) (x, v) :=
        (halong_cont _).continuousAt.comp
          (((Chord.mom_smooth hF hv_ne).continuousAt.comp (f := Prod.snd) continuousAt_snd).sub
            continuousAt_const)
      exact h1.prodMk h2
    exact Filter.inter_mem (continuousAt_snd.eventually (eventually_ne_nhds hv_ne))
      (hc_r.eventually (Metric.isOpen_ball.mem_nhds hr_mem))
  let U₀ : Set (State 2) := W₀ ∩ outgoing F Ω₀
  have hs₀_U₀ : s₀ ∈ U₀ :=
    ⟨⟨Metric.mem_ball_self hδ_s, unit_ne_zero hs₀_out.2.1,
      by rw [hread_s0]; exact Metric.mem_ball_self hδ_per⟩, hs₀_out⟩
  have hFam₀ : Family F Ω₀ 3 U₀ := by
    refine ⟨⟨s₀, hs₀_U₀⟩, ⟨W₀, hW₀_open, rfl⟩, ?_⟩
    rintro t ⟨⟨ht_s, _, ht_r⟩, ht_out⟩
    have heq_t := hball_s ht_s ht_out
    rw [← heq_t]
    exact (hball_per ht_r).1
  -- Step 7: Translate from `Ω₀` back to `Ω = body μ_tab o`!
  let Ω : Set P := StrongGauge.body μ_tab o
  have hΩ_dom : Domain Ω := hμ_tab.body_domain le_rfl o
  have hΩ_pos : Positive Ω := hμ_tab.body_positive o
  let unshift : State 2 → State 2 := fun t => (t.1 - o, t.2)
  let W : Set (State 2) := unshift ⁻¹' W₀
  have hW_open : IsOpen W := hW₀_open.preimage ((continuous_fst.sub continuous_const).prodMk continuous_snd)
  let U : Set (State 2) := W ∩ outgoing F Ω
  let s : State 2 := (s₀.1 + o, s₀.2)
  have htr := translate_body_billiard (F := F) hμ_tab o
  have hs_U : s ∈ U := by
    refine ⟨?_, (htr.2.2.2 s₀).mpr hs₀_out⟩
    show unshift s ∈ W₀
    have : unshift s = s₀ := by ext <;> simp [unshift, s]
    rw [this]; exact hs₀_U₀.1
  have hFam : Family F Ω 3 U := by
    refine ⟨⟨s, hs_U⟩, ⟨W, hW_open, rfl⟩, ?_⟩
    rintro t ⟨htW, ht_out⟩
    have ht0_out : unshift t ∈ outgoing F Ω₀ := by
      have h1 : ((unshift t).1 + o, (unshift t).2) = t := by ext <;> simp [unshift]
      exact (htr.2.2.2 (unshift t)).mp (by rwa [h1])
    have ht0_reg : RegularOrbit F Ω₀ 3 (unshift t) := hFam₀.2.2 (unshift t) ⟨htW, ht0_out⟩
    have hreg := (translate_regular_orbit (F := F) hμ_tab o ht0_reg).2
    have h1 : ((unshift t).1 + o, (unshift t).2) = t := by ext <;> simp [unshift]
    simpa [h1] using hreg
  -- Verify `atContact F Ω s = zX z₀`, `LocalGraphs F Ω s b f`, and `jetCoords (atContact F Ω s) f = z₀`!
  have hiter_s := (translate_regular_orbit (F := F) hμ_tab o hs₀_tri.1).1
  have hat_eq : atContact F Ω s = zX z₀ := by
    funext i
    rcases i with ⟨j, sg⟩
    have hkj : (billiard F Ω)^[j.val] s = (((billiard F Ω₀)^[j.val] s₀).1 + o, ((billiard F Ω₀)^[j.val] s₀).2) :=
      hiter_s j.val
    cases sg
    · simp only [atContact, Bool.false_eq_true, ↓reduceIte]
      rw [hkj]
      have h1 := (hs₀_tri.2 j).1
      simp only [atContact, Bool.false_eq_true, ↓reduceIte, hZ0] at h1
      rw [h1]; exact sub_add_cancel _ _
    · simp only [atContact, ↓reduceIte]
      rw [hkj]
      have h1 := (hs₀_tri.2 j).2
      simp only [atContact, ↓reduceIte, hZ0] at h1
      exact h1
  have hlg : LocalGraphs F Ω s b f := by
    intro i
    rw [hat_eq]
    rcases i with ⟨j, sg⟩
    cases sg
    · change GraphAt (frontier Ω) (q j) (b (j, false)) (f (j, false))
      have hgr0 := htab_gr j
      refine ⟨(htr.2.1 (q j)).mpr hgr0.1, hgr0.2.1, hgr0.2.2.1, ?_⟩
      have hsub_tend : Tendsto (fun y : P => y - o) (𝓝 (q j)) (𝓝 (q j - o)) :=
        (continuous_id.sub continuous_const).continuousAt.tendsto
      filter_upwards [hsub_tend.eventually hgr0.2.2.2] with y hy
      rw [htr.2.1 y, hy, sub_sub_sub_cancel_right]
    · exact hdual_gr j
  exact ⟨F, hF, Ω, hΩ_dom, hΩ_pos, U, hFam, s, hs_U, f, hlg, by rw [hat_eq]; exact hjets⟩

/-! ### Part 3: Final Assembly — **Proposition 2 (`v4.0.0`)** -/

/-- **Proposition 2 (`v4.0.0`, Finite real polynomial existence criterion with jet correspondence)**:
Existence of an open triangular family for a smooth positively curved planar pair `(F, Ω)` is
equivalent to real feasibility of the explicit finite rational polynomial system
`(eqsProp2, ineqsProp2)` over the 36 fourth-jet coordinates, with exact bidirectional realization. -/
theorem proposition_2 : Proposition2 := by
  refine ⟨eqsProp2, ineqsProp2, ⟨?_, ?_⟩, prop2_sufficiency,
    fun F hF Ω hΩ hp U hFam => prop2_necessity hF hΩ hp hFam⟩
  · rintro ⟨F, hF, Ω, hΩ, hp, U, hFam⟩
    obtain ⟨s, _, b, f, _, heq, hineq⟩ := prop2_necessity hF hΩ hp hFam
    exact ⟨b, jetCoords (atContact F Ω s) f, heq, hineq⟩
  · rintro ⟨b, z, heq, hineq⟩
    obtain ⟨F, hF, Ω, hΩ, hp, U, hFam, _, _, _, _, _⟩ := prop2_sufficiency b z heq hineq
    exact ⟨F, hF, Ω, hΩ, hp, U, hFam⟩

end MinkowskiBilliard.V4
