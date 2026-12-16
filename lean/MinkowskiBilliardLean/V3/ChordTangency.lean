module

public import MinkowskiBilliardLean.V3.Ellipsoid
public import Mathlib.Analysis.Meromorphic.Order
public import Mathlib.FieldTheory.Normal.Basic

/-! Splitting and the transverse arc obstruction for the chord polynomial. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
namespace MinkowskiBilliard.V3.Chord

/-- No monicity assumption on the line equation is needed. -/
theorem splits_of_one_root {K E : Type*} [Field K] [Field E] [Algebra K E] [n : Normal K E]
    {p : Polynomial K} (hp : Irreducible p) {x : E} (hx : Polynomial.aeval x p = 0) :
    (p.map (algebraMap K E)).Splits := by
  have h := n.splits x
  apply h.of_dvd
  · exact Polynomial.map_ne_zero (minpoly.ne_zero (Algebra.IsIntegral.isIntegral x))
  rw [← minpoly.eq_of_irreducible hp hx,Polynomial.map_mul]
  exact dvd_mul_right _ _

variable {𝕜 E : Type} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {ι : Type*} [Fintype ι] {t : ι → 𝕜 → 𝕜} {a : 𝕜}

/-- A vanishing product selects a branch with a removable singularity.
Other branches may have poles. -/
theorem select_branch (ht : ∀ i, MeromorphicAt (t i) 0)
    (hp : Tendsto (fun z => ∏ i, (a - t i z)) (𝓝[≠] 0) (𝓝 0)) :
    ∃ i, ∃ f : 𝕜 → 𝕜, AnalyticAt 𝕜 f 0 ∧ f 0 = a ∧ t i =ᶠ[𝓝[≠] 0] f := by
  let u := fun i z => a - t i z
  have hm (i : ι) (_ : i ∈ Finset.univ) : MeromorphicAt (u i) 0 :=
    (MeromorphicAt.const a 0).fun_sub (ht i)
  have h := (tendsto_zero_iff_meromorphicOrderAt_pos (MeromorphicAt.fun_prod hm)).mp hp
  rw [meromorphicOrderAt_fun_prod hm] at h
  obtain ⟨i,hi⟩ : ∃ i, 0 < meromorphicOrderAt (u i) 0 := by
    by_contra! hn
    exact h.not_ge (Finset.sum_nonpos fun i _ => hn i)
  obtain ⟨g,hg,he⟩ := (hm i (Finset.mem_univ _)).meromorphicOrderAt_nonneg_iff.mp hi.le
  have hz : g 0 = 0 := tendsto_nhds_unique hg.continuousAt.continuousWithinAt.tendsto
    ((tendsto_zero_of_meromorphicOrderAt_pos hi).congr' he)
  refine ⟨i,fun z => a - g z,analyticAt_const.fun_sub hg,by simp [hz],?_⟩
  filter_upwards [he] with z h
  rw [← h]
  exact (sub_sub_cancel _ _).symm

/-- A splitting on a punctured arc already contradicts a tangent hit
transverse to the source arc. The coefficient may absorb a removed zero root. -/
theorem no_split_on_arc {X : 𝕜 → E} {v w : E} {g : E → 𝕜} {L : E →L[𝕜] 𝕜}
    (hx : HasDerivAt X w 0) (hg : HasFDerivAt g L (X 0 + a • v))
    (hz : g (X 0 + a • v) = 0) (htan : L v = 0) (htrans : L w ≠ 0)
    (ht : ∀ i, MeromorphicAt (t i) 0) {c : 𝕜 → 𝕜} (hc : c a ≠ 0)
    (hs : ∀ᶠ z in 𝓝[≠] 0, ∀ r : 𝕜, g (X z + r • v) = c r * ∏ i, (r - t i z)) :
    False := by
  have hp : Tendsto (fun z => ∏ i, (a - t i z)) (𝓝[≠] 0) (𝓝 0) := by
    have hlim : Tendsto (fun z => g (X z + a • v) / c a) (𝓝[≠] 0) (𝓝 0) := by
      have h := hg.continuousAt.tendsto.comp
        (hx.continuousAt.tendsto.add_const (a • v))
      exact (h.div_const (c a) |>.mono_left nhdsWithin_le_nhds).mono_right (by rw [hz,zero_div])
    apply hlim.congr'
    filter_upwards [hs] with z h
    rw [h a,mul_div_cancel_left₀ _ hc]
  obtain ⟨i,f,hf,he,hagree⟩ := select_branch ht hp
  have hroot : ∀ᶠ z in 𝓝[≠] 0, g (X z + f z • v) = 0 := by
    filter_upwards [hs,hagree] with z h h'
    rw [h,Finset.prod_eq_zero (Finset.mem_univ i) (sub_eq_zero.mpr h'.symm),mul_zero]
  have hd : HasFDerivAt g L (X 0 + f 0 • v) := by rwa [he]
  have ht' := hf.differentiableAt.hasDerivAt
  have hcont := (hd.comp_hasDerivAt 0 (hx.add (ht'.smul_const v))).continuousAt
  exact tangent_root_impossible hd hx ht' htan htrans
    ((hcont.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE continuousAt_const).mp hroot)

end MinkowskiBilliard.V3.Chord
