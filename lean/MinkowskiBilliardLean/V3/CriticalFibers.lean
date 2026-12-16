module

public import MinkowskiBilliardLean.V3.NormalizeGraph
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.Deriv.Prod

/-! Vanishing of horizontal jets at almost every horizontal critical point. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function MeasureTheory
open scoped ContDiff
namespace MinkowskiBilliard.V3.Planar.Projective

abbrev Plane := ℝ × ℝ

theorem isolated_null {s : Set ℝ} (h : ∀ x ∈ s, ∀ᶠ y in 𝓝[≠] x, y ∉ s) : volume s = 0 := by
  have hl : IsLindelof s := isLindelof_iff_lindelofSpace.mpr inferInstance
  apply Set.Countable.measure_zero (hl.countable_of_isDiscrete _)
  apply isDiscrete_iff_forall_mem_exists_isOpen.mpr
  intro x hx
  obtain ⟨U,hU,ho,hu⟩ := mem_nhds_iff.mp (eventually_nhdsWithin_iff.mp (h x hx))
  exact ⟨U,ho,Subset.antisymm (fun y hy => by
    by_contra hn; exact hU hy.1 hn hy.2) (singleton_subset_iff.mpr ⟨hu,hx⟩)⟩

variable {D : Set Plane} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Plane → E} {a : Plane}

def dx (f : Plane → E) (a : Plane) := fderiv ℝ f a (1,0)
def dy (f : Plane → E) (a : Plane) := fderiv ℝ f a (0,1)

theorem dx_smooth (h : ContDiffAt ℝ ∞ f a) : ContDiffAt ℝ ∞ (dx f) a :=
  (h.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const

theorem dy_smooth (h : ContDiffAt ℝ ∞ f a) : ContDiffAt ℝ ∞ (dy f) a :=
  (h.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const

theorem dx_dy (h : ContDiffAt ℝ ∞ f a) : dx (dy f) a = dy (dx f) a := by
  have hd := (h.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  unfold dx dy
  rw [fderiv_clm_apply hd (differentiableAt_const _), fderiv_clm_apply hd (differentiableAt_const _)]
  simpa using h.isSymmSndFDerivAt (by simp) (1,0) (0,1)

theorem has_dx (h : ContDiffAt ℝ ∞ f a) :
    HasDerivAt (fun t => f (t,a.2)) (dx f a) a.1 :=
  (h.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt a.1
    ((hasDerivAt_id' _).prodMk (hasDerivAt_const _ a.2))

theorem has_dy (h : ContDiffAt ℝ ∞ f a) :
    HasDerivAt (fun t => f (a.1,t)) (dy f a) a.2 :=
  (h.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt a.2
    ((hasDerivAt_const _ a.1).prodMk (hasDerivAt_id' _))

theorem measurable_zero (hD : IsOpen D) (hf : ∀ a ∈ D, ContDiffAt ℝ ∞ f a) :
    MeasurableSet {a ∈ D | f a = 0} := by
  have ho : IsOpen {a ∈ D | f a ≠ 0} := by
    apply isOpen_iff_mem_nhds.mpr
    rintro a ⟨ha,hn⟩
    exact Eventually.and (hD.mem_nhds ha) ((hf a ha).continuousAt.eventually_ne hn)
  convert hD.measurableSet.diff ho.measurableSet using 1
  ext
  simp only [mem_ofPred_eq,Set.mem_sdiff]
  tauto

theorem null_dx (hD : IsOpen D) (hf : ∀ a ∈ D, ContDiffAt ℝ ∞ f a) :
    volume {a ∈ D | f a = 0 ∧ dx f a ≠ 0} = 0 := by
  have hm : MeasurableSet {a ∈ D | f a = 0 ∧ dx f a ≠ 0} := by
    convert (measurable_zero hD hf).diff (measurable_zero hD (fun a ha => dx_smooth (hf a ha))) using 1
    ext
    simp only [mem_ofPred_eq,Set.mem_sdiff]
    tauto
  rw [Measure.volume_eq_prod,Measure.prod_apply_symm hm]
  refine (lintegral_congr_ae ?_).trans lintegral_zero_fun
  refine Eventually.of_forall fun y => isolated_null ?_
  rintro x ⟨ha,-,hn⟩
  by_contra hh
  have hz : ∃ᶠ t in 𝓝[≠] x, f (t,y) = 0 := (not_eventually.mp hh).mono fun t ht =>
    (not_not.mp ht).2.1
  exact hn ((has_dx (hf (x,y) ha)).deriv.symm.trans (deriv_zero_of_frequently_const hz))

theorem null_dy (hD : IsOpen D) (hf : ∀ a ∈ D, ContDiffAt ℝ ∞ f a) :
    volume {a ∈ D | f a = 0 ∧ dy f a ≠ 0} = 0 := by
  have hm : MeasurableSet {a ∈ D | f a = 0 ∧ dy f a ≠ 0} := by
    convert (measurable_zero hD hf).diff (measurable_zero hD (fun a ha => dy_smooth (hf a ha))) using 1
    ext
    simp only [mem_ofPred_eq,Set.mem_sdiff]
    tauto
  rw [Measure.volume_eq_prod,Measure.prod_apply hm]
  refine (lintegral_congr_ae ?_).trans lintegral_zero_fun
  refine Eventually.of_forall fun x => isolated_null ?_
  rintro y ⟨ha,-,hn⟩
  by_contra hh
  have hz : ∃ᶠ t in 𝓝[≠] y, f (x,t) = 0 := (not_eventually.mp hh).mono fun t ht =>
    (not_not.mp ht).2.1
  exact hn ((has_dy (hf (x,y) ha)).deriv.symm.trans (deriv_zero_of_frequently_const hz))

def Frozen (f : Plane → E) (a : Plane) := ∀ n : ℕ, dx^[n] (dx f) a = 0

theorem repeated_smooth (h : ContDiffAt ℝ ∞ f a) (n : ℕ) : ContDiffAt ℝ ∞ (dx^[n] f) a := by
  induction n with
  | zero => exact h
  | succ n ih => rw [iterate_succ_apply']; exact dx_smooth ih

theorem measurable_frozen (hD : IsOpen D) (hf : ∀ a ∈ D, ContDiffAt ℝ ∞ f a) :
    MeasurableSet {a ∈ D | Frozen f a} := by
  have he : {a ∈ D | Frozen f a} = ⋂ n : ℕ, {a ∈ D | dx^[n] (dx f) a = 0} := by
    ext; simp [Frozen,forall_and]
  rw [he]
  exact MeasurableSet.iInter fun n =>
    measurable_zero hD (fun a ha => repeated_smooth (dx_smooth (hf a ha)) n)

theorem null_unfrozen (hD : IsOpen D) (hf : ∀ a ∈ D, ContDiffAt ℝ ∞ f a) :
    volume {a ∈ D | dx f a = 0 ∧ ¬ Frozen f a} = 0 := by
  apply measure_mono_null _ (measure_iUnion_null fun n : ℕ =>
    null_dx hD (fun a ha => repeated_smooth (dx_smooth (hf a ha)) n))
  rintro a ⟨ha,hz,hn⟩
  by_contra hh
  apply hn
  intro n
  induction n with
  | zero => exact hz
  | succ n ih =>
    rw [iterate_succ_apply']
    by_contra h
    exact hh (mem_iUnion.mpr ⟨n,ha,ih,h⟩)

theorem critical_null (hD : IsOpen D) (hf : ∀ a ∈ D, ContDiffAt ℝ ∞ f a)
    (h : ∀ a ∈ D, Frozen f a → Frozen (dy f) a → ∀ᶠ y in 𝓝[≠] a.2,
      (a.1,y) ∈ D → Frozen f (a.1,y) → ¬ Frozen (dy f) (a.1,y)) :
    volume {a ∈ D | dx f a = 0} = 0 := by
  have hy := fun a ha => dy_smooth (hf a ha)
  have hz : volume ({a ∈ D | Frozen f a} ∩ {a ∈ D | Frozen (dy f) a}) = 0 := by
    rw [Measure.volume_eq_prod,Measure.prod_apply
      ((measurable_frozen hD hf).inter (measurable_frozen hD hy))]
    refine (lintegral_congr_ae ?_).trans lintegral_zero_fun
    refine Eventually.of_forall fun x => isolated_null ?_
    rintro y ⟨⟨ha,h₁⟩,-,h₂⟩
    filter_upwards [h (x,y) ha h₁ h₂] with z hh
    exact fun he => hh he.1.1 he.1.2 he.2.2
  refine measure_mono_null ?_ (measure_union_null hz (measure_union_null (null_unfrozen hD hf)
    (measure_union_null (null_dy hD fun a ha => dx_smooth (hf a ha)) (null_unfrozen hD hy))))
  rintro a ⟨ha,h₀⟩
  by_cases h₁ : Frozen f a
  · by_cases h₂ : Frozen (dy f) a
    · exact Or.inl ⟨⟨ha,h₁⟩,ha,h₂⟩
    by_cases h₃ : dy (dx f) a = 0
    · exact Or.inr (Or.inr (Or.inr ⟨ha,(dx_dy (hf a ha)).trans h₃,h₂⟩))
    exact Or.inr (Or.inr (Or.inl ⟨ha,h₀,h₃⟩))
  exact Or.inr (Or.inl ⟨ha,h₀,h₁⟩)

theorem horizontal_derivatives (hf : ∀ᶠ b in 𝓝 a, ContDiffAt ℝ ∞ f b) (n : ℕ) :
    iteratedDeriv n (fun t => f (t,a.2)) =ᶠ[𝓝 a.1] fun t => dx^[n] f (t,a.2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have ht : Tendsto (fun t => (t,a.2)) (𝓝 a.1) (𝓝 a) :=
      (continuousAt_id.prodMk_nhds continuousAt_const)
    filter_upwards [eventually_eventually_nhds.mpr ih, ht.eventually hf] with t he h
    rw [iteratedDeriv_succ,Filter.EventuallyEq.deriv_eq he,iterate_succ_apply']
    exact (has_dx (repeated_smooth h n)).deriv

theorem Frozen.vanish (h : Frozen f a) (hf : ∀ᶠ b in 𝓝 a, ContDiffAt ℝ ∞ f b) (r : ℕ) :
    VanishThrough (fun t => f (t,a.2) - f a) a.1 r := by
  intro n _
  cases n with
  | zero => exact (iteratedFDeriv_zero_eq_zero_iff _ _).mpr (sub_self _)
  | succ n =>
    have hs : ContDiffAt ℝ ∞ (fun t => f (t,a.2)) a.1 :=
      hf.self_of_nhds.comp a.1 (contDiffAt_id.prodMk contDiffAt_const)
    rw [iteratedFDeriv_eq_equiv_comp,comp_apply,iteratedDeriv_fun_sub (hs.of_le (by simp))
      contDiffAt_const,(horizontal_derivatives hf _).eq_of_nhds,iterate_succ_apply,
      h,iteratedDeriv_const]
    simp

end MinkowskiBilliard.V3.Planar.Projective
