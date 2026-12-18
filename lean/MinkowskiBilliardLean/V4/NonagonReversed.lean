module

public import MinkowskiBilliardLean.V3.NineArea
public import MinkowskiBilliardLean.V4.SpecGate

/-! Time-reversal of the planar nine-flight open family, proving Theorem 2(i)
with 18 pairwise disjoint branches of least period 9 and total normalized
collision area strictly exceeding `1 / 650`. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function MeasureTheory
open scoped ContDiff
namespace MinkowskiBilliard.V4

section GeneralReversal

variable {d : ℕ} {F : Gauge d} {Ω : Set (V d)}

/-- Reversibility `F (-v) = F v` implies `dF(-v) = -dF(v)`. -/
theorem momentum_neg (hF : SmoothNorm F) {v : V d} (hv : v ≠ 0) :
    momentum F (-v) = -momentum F v := by
  have hcomp : (fun x : V d => F (-x)) = F := funext hF.2.1
  have hd : HasFDerivAt (fun x : V d => F (-x))
      ((momentum F (-v)).comp (-ContinuousLinearMap.id ℝ (V d))) v :=
    (hF.diff (neg_ne_zero.mpr hv)).hasFDerivAt.comp v (hasFDerivAt_id v).neg
  rw [hcomp] at hd
  have heq : (momentum F (-v)).comp (-ContinuousLinearMap.id ℝ (V d)) = momentum F v :=
    hd.unique (hF.diff hv).hasFDerivAt
  ext w
  have hw := congrArg (fun L : V d →L[ℝ] ℝ => L (-w)) heq
  simpa using hw

/-- Reversing two consecutive regular billiard steps produces a regular reversed step. -/
theorem Step.reverse (hF : SmoothNorm F) {s u w : State d}
    (h1 : Step F Ω s u) (h2 : Step F Ω u w) :
    Step F Ω (w.1, -u.2) (u.1, -s.2) := by
  obtain ⟨hs_out, hfl1, hu_unit, g1, hg1, h1in, h1out, h1ref⟩ := h1
  obtain ⟨_, hfl2, _, g2, hg2, h2in, _, _⟩ := h2
  have hw_out : (w.1, -u.2) ∈ outgoing F Ω := by
    refine ⟨hfl2.1, ?_, g2, hg2, ?_⟩
    · rw [hF.2.1]; exact hu_unit
    · rw [map_neg]; linarith
  have hfl_rev : FirstFlight Ω w.1 (-u.2) u.1 := by
    obtain ⟨_, t, ht, hwx, hseg⟩ := hfl2
    refine ⟨hfl1.1, t, ht, ?_, ?_⟩
    · rw [hwx, smul_neg, add_neg_cancel_right]
    · intro r hr
      have htr : t - r ∈ Ioo (0 : ℝ) t := ⟨by linarith [hr.2], by linarith [hr.1]⟩
      have heq : w.1 + r • (-u.2) = u.1 + (t - r) • u.2 := by
        rw [hwx, smul_neg, sub_smul]; abel
      rw [heq]
      exact hseg (t - r) htr
  have hs_unit' : F (-s.2) = 1 := by rw [hF.2.1]; exact hs_out.2.1
  have href : Reflects F Ω u.1 (-u.2) (-s.2) := by
    refine ⟨g1, hg1, ?_, ?_, ?_⟩
    · rw [map_neg]; linarith
    · rw [map_neg]; linarith
    · intro T hT
      rw [momentum_neg hF (unit_ne_zero hu_unit), momentum_neg hF (unit_ne_zero hs_out.2.1)]
      simp only [neg_apply, neg_inj]
      exact (h1ref T hT).symm
  exact ⟨hw_out, hfl_rev, hs_unit', href⟩

end GeneralReversal

namespace NonagonRev

open Nine Nine.Wide
open ConvexDraft (square)

/-- Reversed orbit state at contact `i`: sits at `pos i a` and fires back along
the negated incoming velocity `-(state F (step.symm i) a).2`. -/
def revState (F : Gauge 2) (i : Idx) (a : Param) : State 2 :=
  (pos i a, -(state F (step.symm i) a).2)

def revBranch (F : Gauge 2) (i : Idx) : Set (State 2) :=
  revState F i '' square

def revIdx (k : ℕ) : Idx := (step.symm ^ k) 0

theorem revIdx_succ (k : ℕ) : revIdx (k + 1) = step.symm (revIdx k) := by
  unfold revIdx
  rw [pow_succ']
  rfl

theorem revIdx_nine : revIdx 9 = 0 := by decide

theorem revIdx_ne_zero {k : ℕ} (hk0 : 0 < k) (hk9 : k < 9) : revIdx k ≠ 0 := by
  interval_cases k <;> decide

theorem revIdx_inj : Injective (fun k : Fin 9 => revIdx k.val) := by
  intro a b h
  fin_cases a <;> fin_cases b <;> first | rfl | (exfalso; revert h; decide)

private theorem step_state {F : Gauge 2} (hF : SmoothNorm F) (he : MatchesSquare F)
    {a : Param} (ha : a ∈ square) (i : Idx) :
    Step F Ω (state F i a) (state F (step i) a) := by
  have hst := (square_polygon hF he ha).steps i.val i.isLt
  have h1 : flight F travel a i.val = state F i a := by
    unfold flight; rw [ix_val]; rfl
  have h2 : flight F travel a (i.val + 1) = state F (step i) a := by
    unfold flight
    have hix : ix (i.val + 1) = step i := by
      apply Fin.ext
      change (i.val + 1) % 9 = (i + 1).val
      simp [Fin.val_add]
    rw [hix]; rfl
  rwa [h1, h2] at hst

theorem rev_step {F : Gauge 2} (hF : SmoothNorm F) (he : MatchesSquare F)
    {a : Param} (ha : a ∈ square) (i : Idx) :
    Step F Ω (revState F i a) (revState F (step.symm i) a) := by
  have h1 := step_state hF he ha (step.symm (step.symm i))
  have h2 := step_state hF he ha (step.symm i)
  rw [Equiv.apply_symm_apply] at h1 h2
  exact Step.reverse hF h1 h2

theorem rev_billiard {F : Gauge 2} (hF : SmoothNorm F) (he : MatchesSquare F)
    {a : Param} (ha : a ∈ square) (i : Idx) :
    billiard F Ω (revState F i a) = revState F (step.symm i) a :=
  (rev_step hF he ha i).map_eq hF table_convex.1.2.2.1

theorem rev_iter {F : Gauge 2} (hF : SmoothNorm F) (he : MatchesSquare F)
    {a : Param} (ha : a ∈ square) (k : ℕ) :
    (billiard F Ω)^[k] (revState F 0 a) = revState F (revIdx k) a := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, rev_billiard hF he ha, revIdx_succ]

theorem rev_polygon {F : Gauge 2} (hF : SmoothNorm F) (he : MatchesSquare F)
    {a : Param} (ha : a ∈ square) :
    Polygon F Ω 9 (fun k => revState F (revIdx k) a) := by
  refine ⟨by norm_num, ?_, ?_, ?_⟩
  · rw [revIdx_nine]; rfl
  · intro k hk0 hk9 heq
    change pos (revIdx k) a = pos 0 a at heq
    exact disjoint_left.mp (disjoint_patches (revIdx_ne_zero hk0 hk9))
      (pos_mem ha (revIdx k)) (heq ▸ pos_mem ha 0)
  · intro k _
    rw [revIdx_succ]
    exact rev_step hF he ha (revIdx k)

theorem rev_regular {F : Gauge 2} (hF : SmoothNorm F) (he : MatchesSquare F)
    {a : Param} (ha : a ∈ square) :
    RegularOrbit F Ω 9 (revState F 0 a) :=
  (rev_polygon hF he ha).regular hF table_convex.1.2.2.1

theorem revIdx_add_nine (k : ℕ) : revIdx (k + 9) = revIdx k := by
  have h9 : step.symm ^ 9 = 1 := by ext x; fin_cases x <;> decide
  unfold revIdx
  rw [pow_add, h9, mul_one]

theorem rev_regular_at {F : Gauge 2} (hF : SmoothNorm F) (he : MatchesSquare F)
    {a : Param} (ha : a ∈ square) (k : Fin 9) :
    RegularOrbit F Ω 9 (revState F (revIdx k.val) a) := by
  have hp : Polygon F Ω 9 (fun m => revState F (revIdx (k.val + m)) a) := by
    refine ⟨by norm_num, ?_, ?_, ?_⟩
    · rw [revIdx_add_nine, add_zero]
    · intro m hm0 hm9 heq
      change pos (revIdx (k.val + m)) a = pos (revIdx (k.val + 0)) a at heq
      rw [add_zero] at heq
      have hne : revIdx (k.val + m) ≠ revIdx k.val := by
        intro h
        unfold revIdx at h
        rw [pow_add, Equiv.Perm.mul_apply] at h
        exact revIdx_ne_zero hm0 hm9 ((step.symm ^ k.val).injective h)
      exact disjoint_left.mp (disjoint_patches hne)
        (pos_mem ha (revIdx (k.val + m))) (heq ▸ pos_mem ha (revIdx k.val))
    · intro m _
      rw [← Nat.add_assoc, revIdx_succ]
      exact rev_step hF he ha (revIdx (k.val + m))
  simpa using hp.regular hF table_convex.1.2.2.1

theorem fwd_regular_at {F : Gauge 2} (hF : SmoothNorm F) (he : MatchesSquare F)
    {a : Param} (ha : a ∈ square) (i : Idx) :
    RegularOrbit F Ω 9 (state F i a) := by
  have hp : Polygon F Ω 9 (fun m => state F ((step ^ m) i) a) := by
    refine ⟨by norm_num, ?_, ?_, ?_⟩
    · have h9 : (step ^ 9) i = i := by fin_cases i <;> decide
      rw [h9, pow_zero, Equiv.Perm.coe_one, id_eq]
    · intro m hm0 hm9 heq
      change pos ((step ^ m) i) a = pos ((step ^ 0) i) a at heq
      rw [pow_zero, Equiv.Perm.coe_one, id_eq] at heq
      have hne : (step ^ m) i ≠ i := by
        interval_cases m <;> fin_cases i <;> decide
      exact disjoint_left.mp (disjoint_patches hne)
        (pos_mem ha ((step ^ m) i)) (heq ▸ pos_mem ha i)
    · intro m _
      rw [pow_succ']
      exact step_state hF he ha ((step ^ m) i)
  simpa using hp.regular hF table_convex.1.2.2.1

theorem rev_state_out {F : Gauge 2} (hF : SmoothNorm F) (he : MatchesSquare F)
    {a : Param} (ha : a ∈ square) (i : Idx) :
    revState F i a ∈ outgoing F Ω :=
  (rev_step hF he ha i).1

theorem rev_state_mom {F : Gauge 2} (hF : SmoothNorm F) (he : MatchesSquare F)
    {a : Param} (ha : a ∈ square) (i : Idx) :
    momentum F (revState F i a).2 = -mom (step.symm i) a := by
  change momentum F (-(state F (step.symm i) a).2) = _
  rw [momentum_neg hF (unit_ne_zero (state_out hF he ha (step.symm i)).2.1),
    state_mom hF he ha (step.symm i)]

theorem rev_state_diff {F : Gauge 2} (hF : SmoothNorm F) {a : Param} (ha : a ∈ square) (i : Idx) :
    ContDiffAt ℝ ∞ (revState F i) a :=
  (pos_smooth ha i).prodMk ((state_diff hF ha (step.symm i)).snd.neg)

theorem rev_injective_deriv {F : Gauge 2} (hF : SmoothNorm F) (he : MatchesSquare F)
    {a : Param} (ha : a ∈ square) :
    Injective (fderiv ℝ (revState F 0) a) := by
  have hd := ((rev_state_diff hF ha 0).differentiableAt (by simp)).hasFDerivAt
  have hg : (momentum F ∘ (fun t => (revState F 0 t).2)) =ᶠ[𝓝 a] fun t => -mom (step.symm 0) t := by
    filter_upwards [sq_open.mem_nhds ha] with t ht
    exact rev_state_mom hF he ht 0
  have hunit := (rev_state_out hF he ha 0).2.1
  have hdm := ((hF.momentum_diff (unit_ne_zero hunit)).hasFDerivAt.comp a hd.snd)
  have hp : (fun t => (revState F 0 t).1) = base 0 := by
    funext t; simp [revState, pos, point]
  apply (LinearMap.ker_eq_bot (f := (fderiv ℝ (revState F 0) a).toLinearMap)).mp
  apply LinearMap.ker_eq_bot'.mpr
  intro d hz
  change fderiv ℝ (revState F 0) a d = 0 at hz
  have hv : fderiv ℝ (fun t => -mom (step.symm 0) t) a d = 0 := by
    rw [← hg.fderiv_eq, hdm.fderiv, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply, hz, map_zero, map_zero]
  have hneg : fderiv ℝ (fun t => -mom (step.symm 0) t) a d =
      -fderiv ℝ (mom (step.symm 0)) a d := by
    have hms : HasFDerivAt (fun t => -mom (step.symm 0) t) (-fderiv ℝ (mom (step.symm 0)) a) a :=
      ((mom_smooth (step.symm 0)).differentiable (by simp) a).hasFDerivAt.neg
    rw [hms.fderiv]
    rfl
  rw [hneg, neg_eq_zero, dmom] at hv
  have hm : M (step.symm 0) (slot (step.symm 0) a) ≠ 0 := fun h =>
    MJ_ne (step.symm 0) ((sq_slot ha (step.symm 0)).le.trans (by norm_num)) (by rw [h, zero_apply])
  have hslot : slot (step.symm 0) d = 0 := (smul_eq_zero.mp hv).resolve_right hm
  have hz2 : d.2 = 0 := by
    simpa [slot, step] using hslot
  have hx : fderiv ℝ (base 0) a d = 0 := by
    rw [← hp, hd.fst.fderiv, ContinuousLinearMap.comp_apply, hz, map_zero]
  rw [dbase₀, hz2, zero_add] at hx
  exact Prod.ext ((smul_eq_zero.mp hx).resolve_right (switch_fast ha)) hz2

theorem rev_family {F : Gauge 2} (hF : SmoothNorm F) (he : MatchesSquare F) :
    Family F Ω 9 (revBranch F 0) := by
  refine ⟨⟨_, 0, sq_zero, rfl⟩, ?_, ?_⟩
  · let W := interior {s | s ∈ outgoing F Ω → s ∈ revBranch F 0}
    refine ⟨W, isOpen_interior, Subset.antisymm ?_ (fun _ h => (interior_subset h.1) h.2)⟩
    rintro _ ⟨a, ha, rfl⟩
    have hd : Module.finrank ℝ Param = 2 * (2 - 1) := by simp [Param]
    obtain ⟨U, hu, hm, hs⟩ := section_lift (by decide) hF table_convex.1.2.2.1 hd
      ((rev_state_diff hF ha 0).of_le (by simp)) (rev_injective_deriv hF he ha)
      ((sq_open.eventually_mem ha).mono fun _ h => rev_state_out hF he h 0)
      (p := fun s => s ∈ revBranch F 0)
      ((sq_open.eventually_mem ha).mono fun t h => ⟨t, h, rfl⟩)
    exact ⟨mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset (hu.mem_nhds hm)
      (fun t ht ho => hs t ⟨ht, ho⟩)), rev_state_out hF he ha 0⟩
  · rintro _ ⟨a, ha, rfl⟩
    exact rev_regular hF he ha

theorem rev_image_eq {F : Gauge 2} (hF : SmoothNorm F) (he : MatchesSquare F) (k : Fin 9) :
    (billiard F Ω)^[k.val] '' revBranch F 0 = revBranch F (revIdx k.val) := by
  ext s
  constructor
  · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
    exact ⟨a, ha, (rev_iter hF he ha k.val).symm⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨revState F 0 a, ⟨a, ha, rfl⟩, rev_iter hF he ha k.val⟩

/-- Linear reflection `(s, μ) ↦ (s, -μ)` preserves 2D Lebesgue measure. -/
def flipMap : Param ≃ₗ[ℝ] Param :=
  LinearEquiv.ofLinearMap
    { toFun := fun p => (p.1, -p.2)
      map_add' := fun p q => by ext <;> simp [add_comm]
      map_smul' := fun c p => by ext <;> simp }
    { toFun := fun p => (p.1, -p.2)
      map_add' := fun p q => by ext <;> simp [add_comm]
      map_smul' := fun c p => by ext <;> simp }
    (by ext <;> simp)
    (by ext <;> simp)

theorem flipMap_det : LinearMap.det flipMap.toLinearMap = -1 := by
  let B := Module.Basis.finTwoProd ℝ
  rw [← LinearMap.det_toMatrix B, Matrix.det_fin_two]
  have h0 : B 0 = (1, 0) := by ext <;> simp [B, Module.Basis.finTwoProd]
  have h1 : B 1 = (0, 1) := by ext <;> simp [B, Module.Basis.finTwoProd]
  have hf0 : flipMap (1, 0) = (1, 0) := by ext <;> simp [flipMap]
  have hf1 : flipMap (0, 1) = (0, -1) := by ext <;> simp [flipMap]
  simp only [LinearMap.toMatrix_apply, LinearEquiv.coe_toLinearMap, h0, h1, hf0, hf1]
  simp [B, Module.Basis.finTwoProd]

theorem coords_revBranch {F : Gauge 2} (hF : SmoothNorm F) (he : MatchesSquare F) (i : Idx) :
    coords F (revBranch F i) = flipMap '' coords F (branch F i) := by
  rw [coords_branch hF he i]
  ext p
  constructor
  · rintro ⟨hs, v, ⟨a, ha, hst⟩, hm⟩
    have hpos : γ p.1 = pos i a := (congrArg Prod.fst hst).symm
    have hs_eq : p.1 = chartS i a := by
      apply arcLength.2.2.2.1.injOn hs (chartS_spec ha i).1
      rw [hpos, (chartS_spec ha i).2]
    have hv_eq : v = (revState F i a).2 := (congrArg Prod.snd hst).symm
    have hcr := chart_reflect ha (step.symm i)
    rw [Equiv.apply_symm_apply] at hcr
    have hmom : mom (step.symm i) a (deriv γ (chartS i a)) =
        mom i a (deriv γ (chartS i a)) := congrArg Prod.snd hcr
    refine ⟨chartPair i i a, ⟨a, ha, rfl⟩, ?_⟩
    apply Prod.ext
    · exact hs_eq.symm
    · change -((chartPair i i a).2) = p.2
      rw [hm, hv_eq, rev_state_mom hF he ha i, neg_apply, hs_eq, hmom]
      rfl
  · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
    refine ⟨(chartS_spec ha i).1, (revState F i a).2, ?_, ?_⟩
    · refine ⟨a, ha, ?_⟩
      exact Prod.ext (chartS_spec ha i).2.symm rfl
    · have hcr := chart_reflect ha (step.symm i)
      rw [Equiv.apply_symm_apply] at hcr
      have hmom : mom (step.symm i) a (deriv γ (chartS i a)) =
          mom i a (deriv γ (chartS i a)) := congrArg Prod.snd hcr
      change -(chartPair i i a).2 = momentum F (revState F i a).2 (deriv γ (chartS i a))
      rw [rev_state_mom hF he ha i, neg_apply, hmom]
      rfl

theorem rev_inward {F : Gauge 2} (hF : SmoothNorm F) (he : MatchesSquare F)
    {a : Param} (ha : a ∈ square) (i : Idx) :
    normal 0.1 i (pos i a) (revState F i a).2 < 0 := by
  obtain ⟨-, -, g, hg, hneg⟩ := rev_state_out hF he ha i
  have hdef := patch_def (pos_mem ha i)
  have hd_eq : fderiv ℝ (level 0.1 i) (pos i a) = normal 0.1 i (pos i a) :=
    (level_deriv δ_box i (pos i a)).fderiv
  have hle : fderiv ℝ (level 0.1 i) (pos i a) (revState F i a).2 ≤ 0 :=
    hdef.nonpos (hg.enters hneg)
  have hne : fderiv ℝ (level 0.1 i) (pos i a) (revState F i a).2 ≠ 0 := by
    intro h0
    have hin : fderiv ℝ (level 0.1 i) (pos i a) (state F i a).2 < 0 := by
      rw [hd_eq]; exact inward hF ha i
    exact hneg.ne (hdef.tangent hg hin h0)
  rw [← hd_eq]
  exact lt_of_le_of_ne hle hne

theorem coords_fwd_rev_disjoint {F : Gauge 2} (hF : SmoothNorm F) (he : MatchesSquare F)
    (i j : Idx) : Disjoint (coords F (branch F i)) (coords F (revBranch F j)) := by
  rw [disjoint_left]
  rintro p ⟨hs1, v1, ⟨a1, ha1, h1⟩, hm1⟩ ⟨_, v2, ⟨a2, ha2, h2⟩, hm2⟩
  have hp1 : γ p.1 = pos i a1 := (congrArg Prod.fst h1).symm
  have hp2 : γ p.1 = pos j a2 := (congrArg Prod.fst h2).symm
  have hij : i = j := by
    by_contra hne
    exact disjoint_left.mp (disjoint_patches hne) (hp1 ▸ pos_mem ha1 i) (hp2 ▸ pos_mem ha2 j)
  subst hij
  have hs_eq : p.1 = chartS i a1 :=
    arcLength.2.2.2.1.injOn hs1 (chartS_spec ha1 i).1 (hp1.trans (chartS_spec ha1 i).2.symm)
  have hpos_eq : pos i a1 = pos i a2 := hp1.symm.trans hp2
  have hv1_unit : F v1 = 1 := by
    have := (state_out hF he ha1 i).2.1
    rwa [congrArg Prod.snd h1] at this
  have hv2_unit : F v2 = 1 := by
    have := (rev_state_out hF he ha2 i).2.1
    rwa [congrArg Prod.snd h2] at this
  have hn1 : normal 0.1 i (pos i a1) v1 < 0 := by
    have := inward hF ha1 i
    rwa [congrArg Prod.snd h1] at this
  have hn2 : normal 0.1 i (pos i a1) v2 < 0 := by
    have := rev_inward hF he ha2 i
    rw [← hpos_eq, congrArg Prod.snd h2] at this
    exact this
  have hv_eq : v1 = v2 := tangential_unique hF hv1_unit hv2_unit hn1 hn2
    (γ_unit (chartS i a1)) (tangent_at ha1 i) (by rw [← hs_eq, ← hm1, ← hm2])
  have hst_eq : state F i a1 = revState F i a2 := by
    rw [h1, h2, hv_eq]
  have hb1 : billiard F Ω (state F i a1) = state F (step i) a1 :=
    (step_state hF he ha1 i).map_eq hF table_convex.1.2.2.1
  have hb2 : billiard F Ω (revState F i a2) = revState F (step.symm i) a2 :=
    rev_billiard hF he ha2 i
  have hnext : pos (step i) a1 = pos (step.symm i) a2 := by
    have h := congrArg (fun s => (billiard F Ω s).1) hst_eq
    rw [hb1, hb2] at h
    exact h
  have hstep_ne : step i ≠ step.symm i := by
    fin_cases i <;> decide
  exact disjoint_left.mp (disjoint_patches hstep_ne) (pos_mem ha1 (step i))
    (hnext ▸ pos_mem ha2 (step.symm i))

theorem branches_fwd_rev_disjoint {F : Gauge 2} (hF : SmoothNorm F) (he : MatchesSquare F)
    (i j : Idx) : Disjoint (branch F i) (revBranch F j) := by
  rw [disjoint_left]
  rintro s ⟨a1, ha1, rfl⟩ hs2
  let p : Param := (chartS i a1, momentum F (state F i a1).2 (deriv γ (chartS i a1)))
  have hst : (γ p.1, (state F i a1).2) = state F i a1 :=
    Prod.ext (chartS_spec ha1 i).2 rfl
  have hp1 : p ∈ coords F (branch F i) :=
    ⟨(chartS_spec ha1 i).1, (state F i a1).2, ⟨a1, ha1, hst.symm⟩, rfl⟩
  have hp2 : p ∈ coords F (revBranch F j) :=
    ⟨(chartS_spec ha1 i).1, (state F i a1).2, hst.symm ▸ hs2, rfl⟩
  exact disjoint_left.mp (coords_fwd_rev_disjoint hF he i j) hp1 hp2

theorem rev_branches_disjoint {F : Gauge 2} :
    Pairwise (fun i j : Idx => Disjoint (revBranch F i) (revBranch F j)) := by
  intro i j hij
  rw [disjoint_left]
  rintro _ ⟨a, ha, rfl⟩ ⟨d, hd, h⟩
  have hf : pos j d = pos i a := congrArg Prod.fst h
  exact disjoint_left.mp (disjoint_patches hij) (pos_mem ha i) (hf ▸ pos_mem hd j)

theorem area_revBranch {F : Gauge 2} (hF : SmoothNorm F) (he : MatchesSquare F) (i : Idx) :
    ConvexDraft.area F γ perimeterL (revBranch F i) = 4 * ConvexDraft.a * (1 / 50 : ℝ) ^ 2 := by
  change volume.real (coords F (revBranch F i)) = _
  rw [coords_revBranch hF he i]
  have hvol : volume (flipMap '' coords F (branch F i)) = volume (coords F (branch F i)) := by
    rw [Measure.volume_eq_prod]
    have h := Measure.addHaar_image_linearMap (volume.prod volume) flipMap.toLinearMap
      (coords F (branch F i))
    rw [flipMap_det, abs_neg, abs_one, ENNReal.ofReal_one, one_mul] at h
    exact h
  rw [measureReal_def, hvol, ← measureReal_def]
  exact area_branch hF he i

theorem theorem_2i : V4.Theorem2i := by
  obtain ⟨F, hF, hc, he⟩ := realization
  refine ⟨F, hF, Ω, table_convex, branch F 0, revBranch F 0,
    nonagon hF he, square_realized hF he, rev_family hF he, γ, perimeterL, arcLength, ?_⟩
  dsimp only
  let B : Fin 9 → Set (State 2) := fun i => (billiard F Ω)^[i.val] '' branch F 0
  let R : Fin 9 → Set (State 2) := fun i => (billiard F Ω)^[i.val] '' revBranch F 0
  let all18 : Bool × Fin 9 → Set (State 2) := fun p => if p.1 then R p.2 else B p.2
  have himgB (i : Idx) : B i = branch F i := image_eq hF he i
  have himgR (k : Idx) : R k = revBranch F (revIdx k.val) := rev_image_eq hF he k
  have hpair : Pairwise (fun p q : Bool × Fin 9 => Disjoint (all18 p) (all18 q)) := by
    rintro ⟨b1, i⟩ ⟨b2, j⟩ hne
    cases b1 <;> cases b2
    · have hij : i ≠ j := fun h => hne (by rw [h])
      change Disjoint (B i) (B j)
      rw [himgB i, himgB j]
      exact branches_disjoint hij
    · change Disjoint (B i) (R j)
      rw [himgB i, himgR j]
      exact branches_fwd_rev_disjoint hF he i (revIdx j.val)
    · change Disjoint (R i) (B j)
      rw [himgR i, himgB j]
      exact (branches_fwd_rev_disjoint hF he j (revIdx i.val)).symm
    · have hij : i ≠ j := fun h => hne (by rw [h])
      change Disjoint (R i) (R j)
      rw [himgR i, himgR j]
      exact rev_branches_disjoint (fun h => hij (revIdx_inj h))
  have hreg18 : ∀ s ∈ ⋃ p : Bool × Fin 9, all18 p, RegularOrbit F Ω 9 s := by
    rintro s hs
    obtain ⟨⟨b, i⟩, hs⟩ := mem_iUnion.mp hs
    cases b
    · change s ∈ B i at hs
      rw [himgB i] at hs
      obtain ⟨a, ha, rfl⟩ := hs
      exact fwd_regular_at hF he ha i
    · change s ∈ R i at hs
      rw [himgR i] at hs
      obtain ⟨a, ha, rfl⟩ := hs
      exact rev_regular_at hF he ha i
  have hbr := area_branch hF he 0
  have htot := total_bounds hF hc he
  have hpos : 0 < ConvexDraft.area F γ perimeterL (outgoing F Ω) := by
    linarith [a_bound, htot.1]
  have hcoords_all18 : coords F (⋃ p : Bool × Fin 9, all18 p) =
      ⋃ p : Bool × Fin 9, coords F (all18 p) := by
    ext x
    simp only [coords, mem_ofPred_eq, mem_iUnion]
    constructor
    · rintro ⟨hx, v, ⟨p, hp⟩, hm⟩
      exact ⟨p, hx, v, hp, hm⟩
    · rintro ⟨p, hx, v, hp, hm⟩
      exact ⟨hx, v, ⟨p, hp⟩, hm⟩
  have hcoords_disj : Pairwise (fun p q : Bool × Fin 9 =>
      Disjoint (coords F (all18 p)) (coords F (all18 q))) := by
    rintro ⟨b1, i⟩ ⟨b2, j⟩ hne
    cases b1 <;> cases b2
    · have hij : i ≠ j := fun h => hne (by rw [h])
      change Disjoint (coords F (B i)) (coords F (B j))
      rw [himgB i, himgB j]
      exact coords_disjoint hij
    · change Disjoint (coords F (B i)) (coords F (R j))
      rw [himgB i, himgR j]
      exact coords_fwd_rev_disjoint hF he i (revIdx j.val)
    · change Disjoint (coords F (R i)) (coords F (B j))
      rw [himgR i, himgB j]
      exact (coords_fwd_rev_disjoint hF he j (revIdx i.val)).symm
    · have hij : i ≠ j := fun h => hne (by rw [h])
      change Disjoint (coords F (R i)) (coords F (R j))
      rw [himgR i, himgR j, coords_revBranch hF he, coords_revBranch hF he]
      exact Set.disjoint_image_of_injective flipMap.injective
        (coords_disjoint (fun h => hij (revIdx_inj h)))
  have hmeas (p : Bool × Fin 9) : MeasurableSet (coords F (all18 p)) := by
    rcases p with ⟨b, i⟩
    cases b
    · change MeasurableSet (coords F (B i))
      rw [himgB i, coords_branch hF he]
      exact (image_open i).measurableSet
    · change MeasurableSet (coords F (R i))
      rw [himgR i, coords_revBranch hF he, coords_branch hF he]
      exact (flipMap.toContinuousLinearEquiv.isOpenMap _ (image_open _)).measurableSet
  have hfin (p : Bool × Fin 9) : volume (coords F (all18 p)) ≠ ⊤ := by
    have hsub : coords F (all18 p) ⊆ coords F (outgoing F Ω) := by
      rintro q ⟨hs, v, hv, hm⟩
      have hreg : RegularOrbit F Ω 9 (γ q.1, v) := hreg18 _ (mem_iUnion.mpr ⟨p, hv⟩)
      obtain ⟨_, hu, _⟩ := hreg.2.2.2 0 hreg.1
      exact ⟨hs, v, hu.1, hm⟩
    exact ne_top_of_le_ne_top rect_volume_ne_top (measure_mono (hsub.trans (coords_outgoing_subset hF hc)))
  have harea18 : ConvexDraft.area F γ perimeterL (⋃ p : Bool × Fin 9, all18 p) =
      18 * (4 * ConvexDraft.a * (1 / 50 : ℝ) ^ 2) := by
    change volume.real (coords F (⋃ p : Bool × Fin 9, all18 p)) = _
    rw [hcoords_all18, measureReal_iUnion_fintype hcoords_disj hmeas hfin]
    have hterm (p : Bool × Fin 9) :
        volume.real (coords F (all18 p)) = 4 * ConvexDraft.a * (1 / 50 : ℝ) ^ 2 := by
      rcases p with ⟨b, i⟩
      cases b
      · change volume.real (coords F (B i)) = _
        rw [himgB i]
        exact area_branch hF he i
      · change volume.real (coords F (R i)) = _
        rw [himgR i]
        exact area_revBranch hF he (revIdx i.val)
    simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
      Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul]
    norm_num
  have hunionB : (⋃ i : Fin 9, B i) = ⋃ i : Idx, branch F i := by
    simp_rw [himgB]
  refine ⟨hpair, hreg18, hpos, hbr, ?_, ?_, ?_, ?_⟩
  · rw [hbr]; exact a_bound
  · rw [hbr, lt_div_iff₀ hpos]
    linarith [a_lower, htot.2]
  · rw [hunionB, area_union hF hc he, lt_div_iff₀ hpos]
    linarith [a_lower, htot.2]
  · rw [harea18, lt_div_iff₀ hpos]
    linarith [a_lower, htot.2]

end NonagonRev

theorem theorem_2i : Theorem2i := NonagonRev.theorem_2i

end MinkowskiBilliard.V4
