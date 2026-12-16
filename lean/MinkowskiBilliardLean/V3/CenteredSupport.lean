module

public import MinkowskiBilliardLean.V3.ReturnTransport
public import MinkowskiBilliardLean.V3.ConvexMotion

/-! Support of a centrally symmetric table in arbitrary linear coordinates. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff
namespace MinkowskiBilliard.V3.Polar

variable {d : ℕ} {Ω : Set (V d)} {o x v : V d} {g : V d → ℝ}
  {A : V d ≃L[ℝ] V d}

/-- Pull back a covector written in Euclidean coordinates. -/
def pull (A : V d ≃L[ℝ] V d) : V d ≃L[ℝ] (V d →L[ℝ] ℝ) :=
  (InnerProductSpace.toDual ℝ (V d)).toContinuousLinearEquiv.trans
    (A.symm.arrowCongr (ContinuousLinearEquiv.refl ℝ ℝ))

theorem pull_apply (v x : V d) : pull A v x = inner ℝ v (A x) := rfl

def height (Ω : Set (V d)) (o : V d) (A : V d ≃L[ℝ] V d) :=
  support ((fun x => A (x-o)) '' Ω)

theorem max_exists (hΩ : Domain Ω) (L : V d →L[ℝ] ℝ) :
    ∃ x ∈ closure Ω, ∀ y ∈ closure Ω, L y ≤ L x := by
  obtain ⟨x,hx,hm⟩ := hΩ.1.1.isCompact_closure.exists_isMaxOn
    hΩ.1.2.1.nonempty.closure L.continuous.continuousOn
  exact ⟨x,hx,fun _ hy => hm hy⟩

theorem height_eq (hΩ : Domain Ω) (hx : x ∈ closure Ω)
    (hm : ∀ y ∈ closure Ω, pull A v y ≤ pull A v x) :
    height Ω o A v = pull A v (x-o) := by
  have hc : Continuous (fun y => A (y-o)) := by fun_prop
  apply IsGreatest.csSup_eq
  refine ⟨⟨A (x-o),image_closure_subset_closure_image hc ⟨x,hx,rfl⟩,rfl⟩,?_⟩
  rintro _ ⟨z,hz,rfl⟩
  obtain ⟨y,hy,rfl⟩ := closure_minimal (image_mono (subset_closure (s := Ω)))
    (hΩ.1.1.isCompact_closure.image hc).isClosed hz
  change pull A v (y-o) ≤ _
  rw [map_sub,map_sub]
  exact sub_le_sub_right (hm y hy) _

theorem height_ge (hΩ : Domain Ω) (hx : x ∈ closure Ω) :
    pull A v (x-o) ≤ height Ω o A v := by
  obtain ⟨y,hy,hm⟩ := max_exists hΩ (pull A v)
  rw [height_eq hΩ hy hm,map_sub,map_sub]
  exact sub_le_sub_right (hm x hx) _

theorem normal_max (hΩ : Domain Ω) (hx : x ∈ frontier Ω) (hg : Defining Ω x g)
    {L : V d →L[ℝ] ℝ} {t : ℝ} (ht : 0 < t) (he : L = t • fderiv ℝ g x) :
    ∀ y ∈ closure Ω, L y ≤ L x := by
  have hs : Ω ⊆ {y | L y ≤ L x} := by
    intro y hy
    have hn : fderiv ℝ g x (y-x) ≤ 0 := by
      apply hg.nonpos
      filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < 1 by norm_num)] with r hr
      apply interior_subset
      apply hΩ.2.openSegment_closure_interior_subset_interior hx.1
        (show y ∈ interior Ω by rwa [hΩ.1.2.2.1.interior_eq])
      rw [openSegment_eq_image']
      exact ⟨r,hr,rfl⟩
    change L y ≤ L x
    rw [← sub_nonpos, ← map_sub, he, smul_apply, smul_eq_mul]
    exact mul_nonpos_of_nonneg_of_nonpos ht.le hn
  exact fun _ hy => closure_minimal hs (isClosed_le L.continuous continuous_const) hy

theorem max_normal (hg : Defining Ω x g) {L : V d →L[ℝ] ℝ} (hl : L ≠ 0)
    (hm : ∀ y ∈ closure Ω, L y ≤ L x) :
    ∃ t : ℝ, 0 < t ∧ L = t • fderiv ℝ g x := by
  let D := fderiv ℝ g x
  obtain ⟨u,hu⟩ : ∃ u, D u = -1 :=
    LinearMap.surjective_iff_ne_zero.mpr (show D.toLinearMap ≠ 0 from
      fun h => hg.2.1 (ContinuousLinearMap.ext fun v => DFunLike.congr_fun h v)) (-1)
  have aux (w : V d) (hw : D w < 0) : L w ≤ 0 := by
    obtain ⟨r,hr,hp⟩ := ((hg.enters hw).and self_mem_nhdsWithin).exists
    have he := hm _ (subset_closure hr)
    rw [map_add,map_smul,smul_eq_mul,add_le_iff_nonpos_right] at he
    exact nonpos_of_mul_nonpos_right he (show 0 < r from hp)
  have ker (w : V d) (hw : D w = 0) : L w ≤ 0 := by
    have hc : Tendsto (fun r : ℝ => w + r • u) (𝓝[>] 0) (𝓝 w) := by
      simpa using (line_hasDerivAt w u 0).continuousAt.continuousWithinAt (s := Ioi 0) |>.tendsto
    apply le_of_tendsto (L.continuous.continuousAt.tendsto.comp hc)
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact aux _ (by simp [map_add,hw,hu,show 0 < r from hr])
  have he : L = (-L u) • D := by
    apply ContinuousLinearMap.ext
    intro y
    have hk : D (y + D y • u) = 0 := by simp [hu]
    have h := le_antisymm (ker _ hk) (by
      have hh := ker (-(y + D y • u)) (by rw [map_neg,hk,neg_zero])
      rwa [map_neg,neg_nonpos] at hh)
    rw [map_add,map_smul,smul_eq_mul] at h
    rw [smul_apply,smul_eq_mul]
    linarith
  refine ⟨-L u,lt_of_le_of_ne (neg_nonneg.mpr (aux _ (by rw [hu]; norm_num))) ?_,he⟩
  intro hz
  exact hl (by rw [he,← hz,zero_smul])

theorem max_frontier {L : V d →L[ℝ] ℝ} (hl : L ≠ 0) (hx : x ∈ closure Ω)
    (hm : ∀ y ∈ closure Ω, L y ≤ L x) : x ∈ frontier Ω := by
  refine ⟨hx,fun hi => hl ((?_ : IsLocalMax L x).hasFDerivAt_eq_zero L.hasFDerivAt)⟩
  filter_upwards [mem_interior_iff_mem_nhds.mp hi] with y hy
  exact hm y (subset_closure hy)


theorem center_mem (hΩ : Domain Ω) (ho : SymmetricAt Ω o) : o ∈ Ω := by
  obtain ⟨y,hy⟩ := hΩ.1.2.1.nonempty
  have h := hΩ.2 hy ((ho y).mp hy) (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  rwa [← smul_add,show y+(o+(o-y)) = (2:ℝ) • o by rw [two_smul]; abel,
    smul_smul,show (1:ℝ)/2*2 = 1 by norm_num,one_smul] at h

theorem height_pos_of_mem (hΩ : Domain Ω) (h : o ∈ Ω) (hv : v ≠ 0) :
    0 < height Ω o A v := by
  have hl : pull A v ≠ 0 := (map_ne_zero_iff _ (pull A).injective).mpr hv
  have hn : o ∉ frontier Ω := fun hh => hh.2 (by rwa [hΩ.1.2.2.1.interior_eq])
  by_contra! he
  apply hn (max_frontier hl (subset_closure h) ?_)
  intro y hy
  have he' := (height_ge hΩ hy).trans he
  rwa [map_sub,sub_nonpos] at he'

theorem height_pos (hΩ : Domain Ω) (ho : SymmetricAt Ω o) (hv : v ≠ 0) :
    0 < height Ω o A v := height_pos_of_mem hΩ (center_mem hΩ ho) hv

theorem height_smul (hΩ : Domain Ω) (ho : SymmetricAt Ω o) (a : ℝ) (v : V d) :
    height Ω o A (a • v) = ‖a‖ * height Ω o A v := by
  have href (y : V d) (hy : y ∈ closure Ω) : o + (o-y) ∈ closure Ω :=
    closure_minimal (s := Ω) (t := (fun z => o+(o-z)) ⁻¹' closure Ω)
      (fun z hz => subset_closure ((ho z).mp hz))
      (isClosed_closure.preimage (by fun_prop)) hy
  obtain ⟨x,hx,hm⟩ := max_exists hΩ (pull A v)
  rw [height_eq hΩ hx hm,Real.norm_eq_abs]
  rcases le_total 0 a with ha|ha
  · rw [height_eq hΩ hx, map_smul, smul_apply, smul_eq_mul,abs_of_nonneg ha]
    intro y hy
    rw [map_smul,smul_apply,smul_apply,smul_eq_mul,smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (hm y hy) ha
  rw [height_eq hΩ (href x hx),map_smul,smul_apply,smul_eq_mul,abs_of_nonpos ha,
    add_sub_cancel_left,← neg_sub, map_neg, mul_neg,neg_mul]
  intro y hy
  rw [map_smul,smul_apply,smul_apply,smul_eq_mul,smul_eq_mul]
  apply mul_le_mul_of_nonpos_left _ ha
  have hh := hm _ (href y hy)
  simp only [map_add,map_sub] at hh ⊢
  linarith

theorem height_gauge (hΩ : Domain Ω) (ho : SymmetricAt Ω o) (A : V d ≃L[ℝ] V d) :
    ∃ G : Gauge d, (G : V d → ℝ) = height Ω o A := by
  refine ⟨Seminorm.of (height Ω o A) ?_ (height_smul hΩ ho),rfl⟩
  intro v w
  obtain ⟨x,hx,hm⟩ := max_exists hΩ (pull A (v+w))
  rw [height_eq hΩ hx hm,map_add,add_apply]
  exact add_le_add (height_ge hΩ hx) (height_ge hΩ hx)

/-- Differentiability forces each supporting point to equal the differential. -/
theorem height_deriv (hΩ : Domain Ω) (hx : x ∈ closure Ω)
    (he : height Ω o A v = pull A v (x-o)) (hd : DifferentiableAt ℝ (height Ω o A) v) :
    fderiv ℝ (height Ω o A) v = innerSL ℝ (A (x-o)) := by
  let L : V d →L[ℝ] ℝ := innerSL ℝ (A (x-o))
  have eq (y : V d) : L y = pull A y (x-o) := real_inner_comm y (A (x-o))
  have hm : IsLocalMin (fun y => height Ω o A y - L y) v := by
    apply Eventually.of_forall
    intro y
    dsimp only
    rw [he,eq,eq,sub_self,sub_nonneg]
    exact height_ge hΩ hx
  exact sub_eq_zero.mp (hm.hasFDerivAt_eq_zero (hd.hasFDerivAt.sub L.hasFDerivAt))

end MinkowskiBilliard.V3.Polar
