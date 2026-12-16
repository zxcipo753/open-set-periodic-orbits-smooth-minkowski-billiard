module

public import MinkowskiBilliardLean.V3.ShortPeriods
public import Mathlib.Analysis.Analytic.Uniqueness

/-! The local tangency obstruction, the two hemisphere exclusions, and the
analytic continuation argument at grazing incidence. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
namespace MinkowskiBilliard.V3

/-- A differentiable root cannot persist along an arc transverse to the
target hypersurface at a tangent hit. This applies to complex arcs as well. -/
theorem tangent_root_impossible {𝕜 E : Type} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {g : E → 𝕜} {X : 𝕜 → E} {t : 𝕜 → 𝕜} {v w : E} {a : 𝕜}
    {L : E →L[𝕜] 𝕜} (hg : HasFDerivAt g L (X 0 + t 0 • v))
    (hx : HasDerivAt X w 0) (ht : HasDerivAt t a 0)
    (htan : L v = 0) (htrans : L w ≠ 0)
    (hroot : ∀ᶠ u in 𝓝 0, g (X u + t u • v) = 0) : False := by
  have he := (hg.comp_hasDerivAt 0 (hx.add (ht.smul_const v))).unique
    ((hasDerivAt_const (0 : 𝕜) (0 : 𝕜)).congr_of_eventuallyEq hroot)
  exact htrans (by simpa [htan] using he)

variable {d q : ℕ} {F : Gauge d} {Ω : Set (V d)} {s : State d}

/-- The dual normals, given by the flight velocities, cannot all point
into one open hemisphere. -/
theorem velocities_not_hemispherical (hs : RegularOrbit F Ω q s) (w : V d) :
    ¬ ∀ i < q, 0 < inner ℝ w ((billiard F Ω)^[i] s).2 := by
  intro hp
  let f := fun i : ℕ => inner ℝ w ((billiard F Ω)^[i] s).1
  have h : 0 < ∑ i ∈ Finset.range q, (f (i+1) - f i) := by
    apply Finset.sum_pos _ ⟨0, Finset.mem_range.mpr hs.1⟩
    intro i hi
    obtain ⟨ht, he⟩ := chord_time hs (Finset.mem_range.mp hi)
    unfold f
    rw [← inner_sub_right, ← chord, he, real_inner_smul_right]
    exact mul_pos ht (hp i (Finset.mem_range.mp hi))
  rw [Finset.sum_range_sub, show f q = f 0 by unfold f; rw [hs.2.1, iterate_zero_apply],
    sub_self] at h
  exact lt_irrefl _ h

/-- The jumps normal to the successive table contacts telescope as well. -/
theorem jumps_not_hemispherical (hs : RegularOrbit F Ω q s) (w : V d) :
    ¬ ∀ i < q, 0 < (momentum F ((billiard F Ω)^[i] s).2 -
      momentum F ((billiard F Ω)^[i+1] s).2) w := by
  intro hp
  let f := fun i : ℕ => momentum F ((billiard F Ω)^[i] s).2 w
  have h : 0 < ∑ i ∈ Finset.range q, (f i - f (i+1)) :=
    Finset.sum_pos (fun i hi => hp i (Finset.mem_range.mp hi))
      ⟨0, Finset.mem_range.mpr hs.1⟩
  rw [Finset.sum_range_sub', show f q = f 0 by unfold f; rw [hs.2.1, iterate_zero_apply],
    sub_self] at h
  exact lt_irrefl _ h

/-- The position return along any analytic path of positive flights cannot
be locally the identity if all flight directions have the same nonzero
limit at the grazing end of the path. No lower bound on flight times is needed. -/
theorem analytic_grazing (hq : 0 < q) {X v : ℕ → ℝ → V d} {w : V d} (hw : w ≠ 0)
    (ha : AnalyticOnNhd ℝ (X q) (Ioi 0)) (ha₀ : AnalyticOnNhd ℝ (X 0) (Ioi 0))
    (hflight : ∀ i < q, ∀ t : ℝ, 0 < t → ∃ r : ℝ, 0 < r ∧
      X (i+1) t - X i t = r • v i t)
    (hv : ∀ i < q, Tendsto (v i) (𝓝[>] 0) (𝓝 w)) {b : ℝ} (hb : 0 < b)
    (hret : X q =ᶠ[𝓝 b] X 0) : False := by
  have hall := ha.eqOn_of_preconnected_of_eventuallyEq ha₀ isPreconnected_Ioi hb hret
  have hp : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ i ∈ Finset.range q, 0 < inner ℝ w (v i t) := by
    apply (eventually_all_finset _).mpr
    intro i hi
    have hpos : 0 < inner ℝ w w := by rw [real_inner_self_eq_norm_sq]; exact sq_pos_of_pos (norm_pos_iff.mpr hw)
    exact (tendsto_const_nhds.inner (hv i (Finset.mem_range.mp hi))).eventually
      (lt_mem_nhds hpos)
  obtain ⟨t, ht, ht'⟩ := (hp.and self_mem_nhdsWithin).exists
  let f := fun i => inner ℝ w (X i t)
  have h : 0 < ∑ i ∈ Finset.range q, (f (i+1) - f i) := by
    apply Finset.sum_pos _ ⟨0, Finset.mem_range.mpr hq⟩
    intro i hi
    obtain ⟨r, hr, he⟩ := hflight i (Finset.mem_range.mp hi) t ht'
    unfold f
    rw [← inner_sub_right, he, real_inner_smul_right]
    exact mul_pos hr (ht i hi)
  rw [Finset.sum_range_sub, show f q = f 0 by unfold f; rw [hall ht'], sub_self] at h
  exact lt_irrefl _ h

namespace Ellipsoid
open scoped ContDiff

variable (A : V d →L[ℝ] V d)

/-- The quadratic equation is ⟪A x, x⟫ = 1. The chord parameter uses
the actual velocity, with arbitrary positive speed. -/
def time (x v : V d) : ℝ := -2 * inner ℝ (A x) v / inner ℝ (A v) v

def hit (x v : V d) := x + time A x v • v

def step (s : State d) : State d :=
  let y := hit A s.1 s.2
  (y, s.2 - (2 * inner ℝ (A y) s.2 / inner ℝ (A y) (A y)) • A y)

def inward (s : State d) : Prop :=
  inner ℝ (A s.1) s.1 = 1 ∧ inner ℝ (A s.1) s.2 < 0

variable {A} (hp : ∀ v, v ≠ 0 → 0 < inner ℝ (A v) v)
  (hs : ∀ x y, inner ℝ (A x) y = inner ℝ (A y) x)

include hp in
theorem time_pos {s : State d} (h : inward A s) : 0 < time A s.1 s.2 := by
  have hv : s.2 ≠ 0 := fun he => by simpa [he] using h.2
  exact div_pos (mul_pos_of_neg_of_neg (by norm_num) h.2) (hp _ hv)

namespace WithMetric

/-- The dual quadratic form changes the reflected direction by a multiple
of B applied to the wall normal. This allows different position and momentum
ellipsoids without choosing a square root of a matrix. -/
def step (A B : V d →L[ℝ] V d) (s : State d) : State d :=
  let y := hit A s.1 s.2
  (y, s.2 - (2 * inner ℝ (A y) s.2 / inner ℝ (A y) (B (A y))) • B (A y))

variable {B : V d →L[ℝ] V d} (hB : ∀ v, v ≠ 0 → 0 < inner ℝ v (B v))

include hp hs hB in
theorem step_inward {s : State d} (h : inward A s) : inward A (step A B s) := by
  obtain ⟨x, v⟩ := s
  obtain ⟨hx, hv⟩ := h
  change inner ℝ (A x) x = 1 at hx
  change inner ℝ (A x) v < 0 at hv
  have hv0 : v ≠ 0 := fun he => by simp [he] at hv
  have hd := (hp v hv0).ne'
  let y := hit A x v
  have hy : inner ℝ (A y) y = 1 := by
    unfold y hit
    rw [map_add, map_smul, inner_add_left, real_inner_smul_left, inner_add_right,
      inner_add_right, real_inner_smul_right, real_inner_smul_right, hx, hs v x]
    unfold time
    field_simp
    ring
  have hj : inner ℝ (A y) v = -inner ℝ (A x) v := by
    unfold y hit
    rw [map_add, map_smul, inner_add_left, real_inner_smul_left]
    unfold time
    field_simp
    ring
  have hn : A y ≠ 0 := by intro e; simp [e] at hy
  refine ⟨hy, ?_⟩
  change inner ℝ (A y) (v - (2 * inner ℝ (A y) v / inner ℝ (A y) (B (A y))) • B (A y)) < 0
  rw [inner_sub_right, real_inner_smul_right, div_mul_cancel₀ _
    (hB _ hn).ne', hj]
  linarith

include hp hB in
theorem step_regular {s : State d} (hv : s.2 ≠ 0) (hn : A (hit A s.1 s.2) ≠ 0) :
    ContDiffAt ℝ ω (step A B) s := by
  have hd := (hp _ hv).ne'
  have hy : ContDiffAt ℝ ω (fun a : State d => hit A a.1 a.2) s := by
    have h₁ : ContDiffAt ℝ ω (fun p : State d => A p.1) s :=
      A.contDiff.contDiffAt.comp s contDiffAt_fst
    have h₂ : ContDiffAt ℝ ω (fun p : State d => A p.2) s :=
      A.contDiff.contDiffAt.comp s contDiffAt_snd
    exact contDiffAt_fst.add (((contDiffAt_const.mul (h₁.inner ℝ contDiffAt_snd)).div
      (h₂.inner ℝ contDiffAt_snd) hd).smul contDiffAt_snd)
  have hy' : ContDiffAt ℝ ω (fun a : State d => A (hit A a.1 a.2)) s :=
    A.contDiff.contDiffAt.comp s hy
  have hyB : ContDiffAt ℝ ω (fun a : State d => B (A (hit A a.1 a.2))) s :=
    B.contDiff.contDiffAt.comp s hy'
  have hn' := (hB _ hn).ne'
  unfold step
  dsimp only
  exact hy.prodMk (contDiffAt_snd.sub
    (((contDiffAt_const.mul (hy'.inner ℝ contDiffAt_snd)).div (hy'.inner ℝ hyB) hn').smul hyB))

include hp hs hB in
theorem step_analytic {s : State d} (h : inward A s) :
    ContDiffAt ℝ ω (step A B) s := by
  have hv : s.2 ≠ 0 := fun he => by simpa [he] using h.2
  have hn : A (hit A s.1 s.2) ≠ 0 := by
    have hy : inner ℝ (A (hit A s.1 s.2)) (hit A s.1 s.2) = 1 := (step_inward hp hs hB h).1
    intro he
    simp [he] at hy
  exact step_regular hp hB hv hn

include hp hs hB in
theorem no_local_return {x v w : V d} (h : inward A (x, v)) (hw : w ≠ 0)
    (ht : inner ℝ (A x) w = 0) (hq : 0 < q) :
    ¬ ∀ᶠ u in 𝓝 v, ((step A B)^[q] (x, u)).1 = x := by
  intro hr
  let z : ℝ → State d := fun t => (x, (1-t) • w + t • v)
  have hz (t : ℝ) : ContDiffAt ℝ ω z t := by unfold z; fun_prop
  have h0 : z 0 = (x, w) := by simp [z]
  have h1 : z 1 = (x, v) := by simp [z]
  have hi (t : ℝ) (ht' : 0 < t) : inward A (z t) := by
    refine ⟨h.1, ?_⟩
    simp only [z, inner_add_right, real_inner_smul_right, ht, mul_zero, zero_add]
    exact mul_neg_of_pos_of_neg ht' h.2
  let S := fun i : ℕ => (step A B)^[i] ∘ z
  have hreg (i : ℕ) (t : ℝ) (ht' : 0 < t) : inward A (S i t) ∧ ContDiffAt ℝ ω (S i) t := by
    induction i with
    | zero => exact ⟨hi t ht', hz t⟩
    | succ i ih =>
      have he : S (i+1) = step A B ∘ S i := by ext1 u; exact iterate_succ_apply' _ _ _
      rw [he]
      exact ⟨step_inward hp hs hB ih.1, (step_analytic hp hs hB ih.1).comp t ih.2⟩
  have hfix : step A B (x, w) = (x, w) := by simp [step, hit, time, ht]
  have hcont : ContinuousAt (step A B) (x, w) := by
    have hx : inner ℝ (A x) x = 1 := h.1
    have hn : A x ≠ 0 := fun he => by simp [he] at hx
    exact (step_regular (s := (x,w)) hp hB hw (by simpa [hit, time, ht] using hn)).continuousAt
  have hlim (i : ℕ) : Tendsto (S i) (𝓝 0) (𝓝 (x, w)) := by
    induction i with
    | zero => exact h0 ▸ (hz 0).continuousAt.tendsto
    | succ i ih =>
      have he : S (i+1) = step A B ∘ S i := by ext1 u; exact iterate_succ_apply' _ _ _
      rw [he]
      exact (hcont.tendsto.comp ih).mono_right (by rw [hfix])
  apply analytic_grazing (X := fun i t => (S i t).1) (v := fun i t => (S i t).2)
    hq hw (fun t h' => (hreg q t h').2.fst.analyticAt)
    (fun t h' => (hreg 0 t h').2.fst.analyticAt) _ _ one_pos
  · have he := (hz 1).continuousAt.snd.tendsto
    rw [h1] at he
    exact he.eventually hr
  · intro i _ t ht'
    refine ⟨_, time_pos hp (hreg i t ht').1, ?_⟩
    have he : S (i+1) t = step A B (S i t) := iterate_succ_apply' _ _ _
    rw [he]
    exact add_sub_cancel_left _ _
  · intro i _
    exact (continuous_snd.continuousAt.tendsto.comp (hlim i)).mono_left nhdsWithin_le_nhds

theorem step_scale (s : State d) {a : ℝ} (ha : a ≠ 0) :
    step A B (s.1, a • s.2) = ((step A B s).1, a • (step A B s).2) := by
  have ht : time A s.1 (a • s.2) * a = time A s.1 s.2 := by
    unfold time
    rw [map_smul, real_inner_smul_left, real_inner_smul_right, real_inner_smul_right]
    by_cases h : inner ℝ (A s.2) s.2 = 0
    · simp [h]
    field_simp
  have hy : hit A s.1 (a • s.2) = hit A s.1 s.2 := by unfold hit; rw [smul_smul, ht]
  simp only [step, hy, real_inner_smul_right, smul_sub, smul_smul]
  congr 3
  ring

theorem position_scale (s : State d) {a : ℝ} (ha : a ≠ 0) (q : ℕ) :
    ((step A B)^[q] (s.1, a • s.2)).1 = ((step A B)^[q] s).1 := by
  suffices (step A B)^[q] (s.1, a • s.2) =
      (((step A B)^[q] s).1, a • ((step A B)^[q] s).2) by rw [this]
  induction q with
  | zero => rfl
  | succ q ih =>
    rw [iterate_succ_apply', ih, iterate_succ_apply']
    exact step_scale _ ha

include hp hs hB in
/-- In dimension at least two, the explicit ellipsoid map cannot close
on all normalized velocities of a relatively open family. -/
theorem no_family (o : V d) (hd : 2 ≤ d) (hF : SmoothNorm F) {U : Set (State d)}
    (hu : Family F Ω q U) (hi : ∀ s ∈ U, inward A (s.1-o,s.2))
    (hret : ∀ s ∈ U, ((step A B)^[q] (s.1-o,s.2)).1 = s.1-o) : False := by
  obtain ⟨hne, ⟨W, hw, rfl⟩, hreg⟩ := hu
  obtain ⟨⟨x, v⟩, hmem⟩ := hne
  have hv : F v = 1 := hmem.2.2.1
  have h := hi _ hmem
  have hx : inner ℝ (A (x-o)) (x-o) = 1 := h.1
  have hn : A (x-o) ≠ 0 := fun he => by simp [he] at hx
  let n := ‖A (x-o)‖⁻¹ • A (x-o)
  have hn' : ‖n‖ = 1 := by simp [n, norm_smul, hn, -map_sub]
  let w := tangEmb hd n hn' 1
  have hw' : w ≠ 0 := by
    intro he
    have h1 := tangProj_tangEmb hd n hn' 1
    rw [show tangEmb hd n hn' 1 = 0 from he, map_zero] at h1
    exact zero_ne_one (congrFun h1 ⟨0, by omega⟩ : (0 : ℝ) = 1)
  have ht : inner ℝ (A (x-o)) w = 0 := by
    have he : inner ℝ (‖A (x-o)‖⁻¹ • A (x-o)) w = 0 := inner_n_tangEmb hd n hn' 1
    rw [real_inner_smul_left] at he
    exact (mul_eq_zero.mp he).resolve_left (inv_ne_zero (norm_ne_zero_iff.mpr hn))
  apply no_local_return hp hs hB h hw' ht (hreg _ hmem).1
  obtain ⟨g, hg, hin⟩ := hmem.2.2.2
  have hc := (hF.unit_smooth (unit_ne_zero hv)).continuousAt
  have he : normalized F v = v := by simp [normalized, hv]
  have hW : ∀ᶠ u in 𝓝 v, (x, normalized F u) ∈ W :=
    (continuousAt_const.prodMk hc) (hw.mem_nhds (by simpa only [he] using hmem.1))
  have hneg : ∀ᶠ u in 𝓝 v, fderiv ℝ g x (normalized F u) < 0 :=
    ((fderiv ℝ g x).continuous.continuousAt.comp hc).eventually
      (gt_mem_nhds (by rw [Function.comp_apply, he]; exact hin))
  filter_upwards [hW, hneg, isOpen_ne.mem_nhds (unit_ne_zero hv)] with u hu hgu hnu
  have hh := hret (x, normalized F u) ⟨hu, hmem.2.1, hF.unit hnu, g, hg, hgu⟩
  exact (position_scale (A := A) (B := B) (x-o, u) (inv_ne_zero (hF.pos hnu).ne') q).symm.trans hh

end WithMetric

private theorem id_pos (v : V d) (hv : v ≠ 0) :
    0 < inner ℝ v (ContinuousLinearMap.id ℝ (V d) v) :=
  real_inner_self_pos.mpr hv

include hp hs in
theorem step_inward {s : State d} (h : inward A s) : inward A (step A s) :=
  WithMetric.step_inward hp hs id_pos h

include hp in
theorem step_regular {s : State d} (hv : s.2 ≠ 0) (hn : A (hit A s.1 s.2) ≠ 0) :
    ContDiffAt ℝ ω (step A) s :=
  WithMetric.step_regular hp id_pos hv hn

include hp hs in
theorem step_analytic {s : State d} (h : inward A s) :
    ContDiffAt ℝ ω (step A) s :=
  WithMetric.step_analytic hp hs id_pos h

include hp hs in
theorem no_local_return {x v w : V d} (h : inward A (x, v)) (hw : w ≠ 0)
    (ht : inner ℝ (A x) w = 0) (hq : 0 < q) :
    ¬ ∀ᶠ u in 𝓝 v, ((step A)^[q] (x, u)).1 = x :=
  WithMetric.no_local_return hp hs id_pos h hw ht hq

theorem step_scale (s : State d) {a : ℝ} (ha : a ≠ 0) :
    step A (s.1, a • s.2) = ((step A s).1, a • (step A s).2) :=
  WithMetric.step_scale (B := ContinuousLinearMap.id ℝ _) s ha

theorem position_scale (s : State d) {a : ℝ} (ha : a ≠ 0) (q : ℕ) :
    ((step A)^[q] (s.1, a • s.2)).1 = ((step A)^[q] s).1 :=
  WithMetric.position_scale (B := ContinuousLinearMap.id ℝ _) s ha q

include hp hs in
/-- In dimension at least two, the explicit ellipsoid map cannot close
on all normalized velocities of a relatively open family. -/
theorem no_family (hd : 2 ≤ d) (hF : SmoothNorm F) {U : Set (State d)}
    (hu : Family F Ω q U) (hi : ∀ s ∈ U, inward A s)
    (hret : ∀ s ∈ U, ((step A)^[q] s).1 = s.1) : False :=
  WithMetric.no_family hp hs id_pos 0 hd hF hu (by simpa using hi) (by simp only [sub_zero]; exact hret)

end Ellipsoid
end MinkowskiBilliard.V3
