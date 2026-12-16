module

public import MinkowskiBilliardLean.V3.ReturnHessian

/-! Transversality makes the mixed perimeter block invertible. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff
namespace MinkowskiBilliard.V3.Triangle

variable {d : ℕ} {Ω : Set (V d)} {F : Gauge d}
  {a b c : State d} {v w x : V d} {r : ℕ}

theorem radial_kernel (hF : SmoothNorm F) (hv : v ≠ 0)
    (hw : fderiv ℝ (momentum F) v w = 0) : ∃ t : ℝ, w = t • v := by
  have hr : fderiv ℝ (momentum F) v v = 0 := by
    have he : (fun t : ℝ => momentum F (t • v)) =ᶠ[𝓝 1] fun _ => momentum F v := by
      filter_upwards [lt_mem_nhds (show (0:ℝ) < 1 by norm_num)] with t ht
      exact hF.homogeneous hv ht
    have hd := (hF.momentum_diff (show (1:ℝ) • v ≠ 0 by rwa [one_smul])).hasFDerivAt
    have hh := hd.comp_hasDerivAt (f := fun t : ℝ => t • v) (1:ℝ) ((hasDerivAt_id' (1:ℝ)).smul_const v)
    simpa using hh.unique ((hasDerivAt_const _ _).congr_of_eventuallyEq he)
  let t := momentum F v w / F v
  let u := w - t • v
  have hu : fderiv ℝ F v u = 0 := by
    change momentum F v (w - t • v) = 0
    rw [map_sub,map_smul,smul_eq_mul,hF.euler hv,div_mul_cancel₀ _ (hF.pos hv).ne',sub_self]
  have hd : hessianDiag F v u = 0 := by
    have h : fderiv ℝ (momentum F) v u = 0 := by
      simp only [u,map_sub,map_smul,hr,hw,smul_zero,sub_self]
    exact DFunLike.congr_fun h u
  refine ⟨t,sub_eq_zero.mp ?_⟩
  by_contra hn
  have h := (hF.2.2 v hv).2 u hn
  rw [energy_hessian (hF.2.2 v hv).1,hd,hu] at h
  norm_num at h

theorem Wall.transverse (A : Wall Ω x) (hΩ : Domain Ω) {g : V d → ℝ}
    (hg : Defining Ω x g) (hv : fderiv ℝ g x v ≠ 0) {u : U d} {t : ℝ}
    (he : fderiv ℝ A.pt 0 u = t • v) : u = 0 ∧ t = 0 := by
  have ht := A.tangent hΩ A.smooth (show Defining Ω (A.pt 0) g by rwa [A.base]) u
  rw [A.base,he,map_smul,smul_eq_mul] at ht
  have ht' := (mul_eq_zero.mp ht).resolve_right hv
  exact ⟨A.rank (by rw [he,ht',zero_smul,map_zero]),ht'⟩

theorem Wall.span (A : Wall Ω x) (hd : 2 ≤ d) (hΩ : Domain Ω) {g : V d → ℝ}
    (hg : Defining Ω x g) (hv : fderiv ℝ g x v ≠ 0) (w : V d) :
    ∃ u : U d, ∃ t : ℝ, w = fderiv ℝ A.pt 0 u + t • v := by
  let L := (fderiv ℝ A.pt 0).coprod ((ContinuousLinearMap.id ℝ ℝ).smulRight v)
  have hi : L.IsInvertible := by
    apply Caps.invertible
    · simp [U,V,Module.finrank_prod]; omega
    intro y hy
    change fderiv ℝ A.pt 0 y.1 + y.2 • v = 0 at hy
    have hh := A.transverse hΩ hg hv (show fderiv ℝ A.pt 0 y.1 = (-y.2) • v by
      rw [neg_smul]; exact eq_neg_of_add_eq_zero_left hy)
    exact Prod.ext hh.1 (neg_eq_zero.mp hh.2)
  obtain ⟨y,hy⟩ := hi.surjective w
  exact ⟨y.1,y.2,hy.symm⟩

theorem edge_nondegenerate (hd : 2 ≤ d) (hΩ : Domain Ω) (hF : SmoothNorm F)
    (h : Step F Ω b c) (B : Wall Ω b.1) (C : Wall Ω c.1)
    {u : U d} (hu : ∀ y, fderiv ℝ (momentum F) (c.1-b.1) (fderiv ℝ C.pt 0 u)
      (fderiv ℝ B.pt 0 y) = 0) : u = 0 := by
  obtain ⟨g,hg,hout⟩ := h.1.2.2
  obtain ⟨f,hf,hin,-,-⟩ := h.2.2.2
  obtain ⟨t,ht,he,-⟩ := h.2.1.2
  have ho : fderiv ℝ g b.1 (c.1-b.1) ≠ 0 := by
    rw [he,add_sub_cancel_left,map_smul,smul_eq_mul]
    exact mul_ne_zero ht.ne' hout.ne
  have hi : fderiv ℝ f c.1 (c.1-b.1) ≠ 0 := by
    rw [show c.1 - b.1 = t • b.2 by rw [he,add_sub_cancel_left]]
    rw [map_smul,smul_eq_mul]
    exact mul_ne_zero ht.ne' hin.ne'
  have hk : fderiv ℝ (momentum F) (c.1-b.1) (fderiv ℝ C.pt 0 u) = 0 := by
    apply ContinuousLinearMap.ext
    intro z
    obtain ⟨y,s,hy⟩ := B.span hd hΩ hg ho z
    rw [hy,map_add,hu,map_smul,Assembly.momentum_radial hF (chord_ne h),smul_zero,add_zero]
    rfl
  obtain ⟨s,hs⟩ := radial_kernel hF (chord_ne h) hk
  exact (C.transverse hΩ hf hi hs).1


theorem mixed_formula (hF : SmoothNorm F) (ha : Step F Ω a b) (hb : Step F Ω b c)
    (hc : Step F Ω c a) (A : Wall Ω a.1) (B : Wall Ω b.1) (C : Wall Ω c.1) (u y : U d) :
    fderiv ℝ (fderiv ℝ (length F A B C)) 0 (last d u) (middle d y) =
      -(fderiv ℝ (momentum F) (c.1-b.1) (fderiv ℝ C.pt 0 u) (fderiv ℝ B.pt 0 y)) := by
  have h1 := A.smooth.self_of_nhds.1
  have h2 := B.smooth.self_of_nhds.1
  have h3 := C.smooth.self_of_nhds.1
  have h12 : B.pt 0 - A.pt 0 ≠ 0 := by rw [A.base,B.base]; exact chord_ne ha
  have h23 : C.pt 0 - B.pt 0 ≠ 0 := by rw [B.base,C.base]; exact chord_ne hb
  have h31 : A.pt 0 - C.pt 0 ≠ 0 := by rw [C.base,A.base]; exact chord_ne hc
  let L := length F A B C
  let W := fderiv ℝ B.pt 0 y
  let D := fun z => C.pt z - B.pt 0
  have he : (fun z => fderiv ℝ L (last d z) (middle d y)) =ᶠ[𝓝 0]
      fun z => momentum F (B.pt 0 - A.pt 0) W - momentum F (D z) W := by
    filter_upwards [C.smooth,(h3.continuousAt.sub continuousAt_const).eventually_ne h23,
      (continuousAt_const.sub h3.continuousAt).eventually_ne h31] with z hz hv hw
    change fderiv ℝ (length F A B C) (0,0,z) (0,y,0) = _
    rw [length_deriv hF h1 h2 hz.1 h12 hv hw]
    simp only [combine,add_apply,ContinuousLinearMap.comp_apply]
    change force A 0 _ _ 0 + (force B 0 _ _ y + force C z _ _ 0) = _
    rw [map_zero,map_zero,add_zero,zero_add]
    rfl
  have hL : ContDiffAt ℝ ∞ (fderiv ℝ L) (last d 0) := by
    rw [map_zero]; exact (length_smooth hF ha hb hc A B C).fderiv_right (by simp)
  have dl := ((hL.differentiableAt (by simp)).hasFDerivAt.comp (f := ⇑(last d)) 0
    (last d).hasFDerivAt).clm_apply (hasFDerivAt_const (middle d y) 0)
  have dr := (((hF.momentum_diff h23).hasFDerivAt.comp (f := D) 0
    ((h3.differentiableAt (by simp)).hasFDerivAt.sub_const (B.pt 0))).clm_apply
      (hasFDerivAt_const W 0)).const_sub (momentum F (B.pt 0 - A.pt 0) W)
  have h := DFunLike.congr_fun (dl.unique (dr.congr_of_eventuallyEq he)) u
  simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.flip_apply,add_apply,zero_apply,
    map_zero,zero_add,neg_apply,B.base,C.base] at h
  exact h

theorem mixed_invertible (hd : 2 ≤ d) (hΩ : Domain Ω) (hF : SmoothNorm F)
    (ha : Step F Ω a b) (hb : Step F Ω b c) (hc : Step F Ω c a)
    (A : Wall Ω a.1) (B : Wall Ω b.1) (C : Wall Ω c.1) :
    (block (length F A B C) (middle d) (last d) 0).IsInvertible := by
  apply Caps.invertible _ rfl
  intro u hu
  have hh : (fderiv ℝ (fderiv ℝ (length F A B C)) 0 (last d u)).comp (middle d) = 0 := by
    apply (identify d).injective
    rw [map_zero]
    exact hu
  apply edge_nondegenerate hd hΩ hF hb B C
  intro y
  have e := DFunLike.congr_fun hh y
  rw [ContinuousLinearMap.comp_apply,mixed_formula hF ha hb hc,zero_apply,neg_eq_zero] at e
  exact e

/-- The Schur identity for the actual perimeter, through one order less
than the return defect, with no graph or block hypotheses. -/
theorem schur_of_return (hd : 2 ≤ d) (hF : SmoothNorm F) (hΩ : Domain Ω)
    (hs : a ∈ triangles F Ω) (hn : ¬ OrderLE F Ω a (r+1))
    (ha : Step F Ω a b) (hb : Step F Ω b c) (hc : Step F Ω c a)
    (A : Wall Ω a.1) (B : Wall Ω b.1) (C : Wall Ω c.1) :
    let L := length F A B C
    ∃ Z : Two d → U d, Z 0 = 0 ∧ ContDiffAt ℝ ∞ Z 0 ∧
      VanishThrough (fderiv ℝ L ∘ graph Z) 0 (r+1) ∧
      VanishThrough (fun y => L (graph Z y) - L 0) 0 (r+2) ∧
      VanishThrough (schur L ∘ graph Z) 0 r := by
  obtain ⟨Z,hz,hs',hv⟩ := stationary_graph hd hF hΩ hs hn ha hb hc A B C
  have hl := length_smooth hF ha hb hc A B C
  exact ⟨Z,hz,hs',hv,restricted_length hl hz hs' hv,schur_on_graph hl hz hs' hv
    (mixed_invertible hd hΩ hF ha hb hc A B C)⟩

end MinkowskiBilliard.V3.Triangle
