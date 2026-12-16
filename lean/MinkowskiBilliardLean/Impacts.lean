module

public import MinkowskiBilliardLean.Duality
public import Mathlib.Analysis.Convex.Topology

/-! First collisions, independence of defining function and unique reflection. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff
namespace MinkowskiBilliard

variable {d : ℕ} {F : Gauge d} {Ω : Set (V d)} {x y z v w u : V d}
  {g f : V d → ℝ}

theorem Defining.ray (hg : Defining Ω x g) (v : V d) :
    Tendsto (fun t : ℝ => g (x + t • v) / t) (𝓝[>] 0) (𝓝 (fderiv ℝ g x v)) ∧
    ∀ᶠ t : ℝ in 𝓝[>] 0, x + t • v ∈ Ω ↔ g (x + t • v) < 0 := by
  have hd := hg.2.2.self_of_nhds.1.differentiableAt (by simp)
  have h : Tendsto (fun t : ℝ => x + t • v) (𝓝[>] 0) (𝓝 x) := by
    simpa using (line_hasDerivAt x v 0).continuousAt.continuousWithinAt (s := Ioi 0)
      |>.tendsto
  exact ⟨by simpa [hg.1] using ray_limit hd v, h.eventually (hg.2.2.mono fun _ hy => hy.2)⟩

theorem Defining.enters (hg : Defining Ω x g) (hin : fderiv ℝ g x v < 0) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, x + t • v ∈ Ω := by
  obtain ⟨hl, h⟩ := hg.ray v
  filter_upwards [h, hl.eventually (gt_mem_nhds hin), self_mem_nhdsWithin] with t he hs ht
  apply he.mpr
  simpa using (div_lt_iff₀ (show 0 < t from ht)).mp hs

theorem Defining.nonpos (hg : Defining Ω x g) (h : ∀ᶠ t : ℝ in 𝓝[>] 0, x + t • v ∈ Ω) :
    fderiv ℝ g x v ≤ 0 := by
  obtain ⟨hl, he⟩ := hg.ray v
  apply le_of_tendsto hl
  filter_upwards [h, he, self_mem_nhdsWithin] with t ht hi hp
  exact div_nonpos_of_nonpos_of_nonneg (hi.mp ht).le (le_of_lt (show 0 < t from hp))

theorem Defining.tangent (hg : Defining Ω x g) (hf : Defining Ω x f)
    (hin : fderiv ℝ g x w < 0) (ht : fderiv ℝ g x v = 0) :
    fderiv ℝ f x v = 0 := by
  have aux : ∀ a : V d, fderiv ℝ g x a = 0 → fderiv ℝ f x a ≤ 0 := by
    intro a ha
    have h : Tendsto (fun t : ℝ => a + t • w) (𝓝[>] 0) (𝓝 a) := by
      simpa using (line_hasDerivAt a w 0).continuousAt.continuousWithinAt (s := Ioi 0)
        |>.tendsto
    apply le_of_tendsto ((fderiv ℝ f x).continuous.continuousAt.tendsto.comp h)
    filter_upwards [self_mem_nhdsWithin] with t ht'
    apply hf.nonpos
    apply hg.enters
    simpa [map_add, ha, map_smul] using mul_neg_of_pos_of_neg (show 0 < t from ht') hin
  exact le_antisymm (aux v ht) (by simpa using aux (-v) (by simp [ht]))

theorem Reflects.unique (hF : SmoothNorm F) (hw : F w = 1) (hu : F u = 1)
    (h₁ : Reflects F Ω x v w) (h₂ : Reflects F Ω x v u) : w = u := by
  by_contra hne
  obtain ⟨g, hg, -, hwg, htw⟩ := h₁
  obtain ⟨f, hf, -, huf, htu⟩ := h₂
  have hug := hg.nonpos (hf.enters huf)
  let T := (fderiv ℝ g x w) • u - (fderiv ℝ g x u) • w
  have ht : fderiv ℝ g x T = 0 := by simp [T, mul_comm]
  have he := (htw T ht).symm.trans (htu T (hg.tangent hf hwg ht))
  simp only [T, map_sub, map_smul, smul_eq_mul, hF.euler (unit_ne_zero hw),
    hF.euler (unit_ne_zero hu), hw, hu] at he
  have h1 := mul_neg_of_neg_of_pos hwg (sub_pos.mpr (hF.strict_support hw hu hne))
  have h2 := mul_nonpos_of_nonpos_of_nonneg hug
    (sub_nonneg.mpr (hF.strict_support hu hw (Ne.symm hne)).le)
  linarith

theorem FirstFlight.unique (ho : IsOpen Ω) (hy : FirstFlight Ω x v y)
    (hz : FirstFlight Ω x v z) : y = z := by
  obtain ⟨hby, t, ht, rfl, h₁⟩ := hy
  obtain ⟨hbz, s, hs, rfl, h₂⟩ := hz
  rcases lt_trichotomy t s with h|rfl|h
  · exact (hby.2 (ho.interior_eq.symm ▸ h₂ t ⟨ht, h⟩)).elim
  · rfl
  · exact (hbz.2 (ho.interior_eq.symm ▸ h₁ s ⟨hs, h⟩)).elim

theorem Step.unique (hF : SmoothNorm F) (ho : IsOpen Ω) {a b c : State d}
    (hb : Step F Ω a b) (hc : Step F Ω a c) : b = c := by
  have e := hb.2.1.unique ho hc.2.1
  exact Prod.ext e (Reflects.unique hF hb.2.2.1 hc.2.2.1 hb.2.2.2 (e.symm ▸ hc.2.2.2))

/-- For a convex table, the initial strict sign and a second boundary
point suffice for the entire open chord to lie in the table. -/
theorem convex_firstFlight (ho : IsOpen Ω) (hc : Convex ℝ Ω) (hg : Defining Ω x g)
    (hv : fderiv ℝ g x v < 0) {t : ℝ} (ht : 0 < t) (hy : x + t • v ∈ frontier Ω) :
    FirstFlight Ω x v (x + t • v) := by
  refine ⟨hy, t, ht, rfl, fun s hs => ?_⟩
  obtain ⟨r, hr, hr'⟩ := ((hg.enters hv).and (eventually_mem_set.mpr
    (Ioo_mem_nhdsGT hs.1))).exists
  have hrt : 0 < t - r := by linarith [hr'.2, hs.2]
  have hi : x + r • v ∈ interior Ω := by rwa [ho.interior_eq]
  apply interior_subset
  apply hc.openSegment_interior_closure_subset_interior hi hy.1
  refine ⟨(t-s)/(t-r), (s-r)/(t-r), div_pos (by linarith [hs.2]) hrt,
    div_pos (by linarith [hr'.2]) hrt, ?_, ?_⟩
  · field_simp
    ring
  · rw [smul_add, smul_add, smul_smul, smul_smul, add_add_add_comm, ← add_smul, ← add_smul]
    rw [show (t-s)/(t-r)+(s-r)/(t-r) = 1 by field_simp; ring,
      show (t-s)/(t-r)*r+(s-r)/(t-r)*t = s by field_simp; ring, one_smul]

end MinkowskiBilliard
