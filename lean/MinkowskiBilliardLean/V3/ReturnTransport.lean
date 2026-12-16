module

public import MinkowskiBilliardLean.V3.ReturnJets

/-! Transport of a finite order bound under a smooth change of collision variables. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff
namespace MinkowskiBilliard.V3

section Composition
variable {E H K : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup H] [NormedSpace ℝ H] [NormedAddCommGroup K] [NormedSpace ℝ K]

theorem VanishThrough.postcomp {x : E} {r : ℕ} {f g : E → H} {T : H → K}
    (hf : ContDiffAt ℝ ∞ f x) (hg : ContDiffAt ℝ ∞ g x) (ht : ContDiffAt ℝ ∞ T (g x))
    (h : VanishThrough (fun y => f y - g y) x r) :
    VanishThrough (fun y => T (f y) - T (g y)) x r := by
  induction r generalizing K with
  | zero =>
    intro j hj
    obtain rfl : j = 0 := by omega
    exact (iteratedFDeriv_zero_eq_zero_iff _ x).mpr
      (sub_eq_zero.mpr (congrArg T (sub_eq_zero.mp h.zero_apply)))
  | succ r ih =>
    have he : f x = g x := sub_eq_zero.mp h.zero_apply
    apply VanishThrough.of_fderiv (by rw [he, sub_self])
    have ht' : ContDiffAt ℝ ∞ T (f x) := by rwa [he]
    have hdt : ContDiffAt ℝ ∞ (fderiv ℝ T) (g x) := ht.fderiv_right (by simp)
    have hdt' : ContDiffAt ℝ ∞ (fderiv ℝ T) (f x) := by rwa [he]
    have hdf : ContDiffAt ℝ ∞ (fderiv ℝ f) x := hf.fderiv_right (by simp)
    have hdg : ContDiffAt ℝ ∞ (fderiv ℝ g) x := hg.fderiv_right (by simp)
    have hf' := (hf.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).eventually (by simp)
    have hg' := (hg.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).eventually (by simp)
    have hv : VanishThrough (fun y => fderiv ℝ f y - fderiv ℝ g y) x r := by
      apply h.to_fderiv.congr
      filter_upwards [hf', hg'] with y hy hz
      exact ((hy.differentiableAt one_ne_zero).hasFDerivAt.sub
        (hz.differentiableAt one_ne_zero).hasFDerivAt).fderiv
    have hleft := VanishThrough.bilinear_left (ContinuousLinearMap.compL ℝ E H K)
      ((hdt'.comp x hf).sub (hdt.comp x hg)) hdf (ih hdt (h.mono (Nat.le_succ r)))
    have hright := VanishThrough.bilinear_right (ContinuousLinearMap.compL ℝ E H K)
      (hdt.comp x hg) (hdf.sub hdg) hv
    have hsum := hleft.add (((hdt'.comp x hf).sub (hdt.comp x hg)).clm_comp hdf)
      ((hdt.comp x hg).clm_comp (hdf.sub hdg)) hright
    apply hsum.congr
    filter_upwards [hf', hg', hf.continuousAt.eventually
      ((ht'.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).eventually (by simp)),
      hg.continuousAt.eventually ((ht.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).eventually (by simp))]
      with y hy hz hy' hz'
    have h1 := (hy'.differentiableAt one_ne_zero).hasFDerivAt.comp y
      (hy.differentiableAt one_ne_zero).hasFDerivAt
    have h2 := (hz'.differentiableAt one_ne_zero).hasFDerivAt.comp y
      (hz.differentiableAt one_ne_zero).hasFDerivAt
    refine Eq.trans ?_ (h1.sub h2).fderiv.symm
    apply ContinuousLinearMap.ext
    intro v
    simp only [ContinuousLinearMap.comp_apply, add_apply,
      sub_apply, Function.comp_apply, map_sub]
    abel

end Composition

variable {d : ℕ} {F G : Gauge d} {Ω Λ : Set (V d)} {s : State d}

/-- A single local lift intertwining the two returns suffices. There is no
need to compare their derivatives away from the outgoing section. -/
theorem orderLE_of_intertwining (hd : 2 ≤ d) (hF : SmoothNorm F) (hΩ : Domain Ω)
    (hs : s ∈ triangles F Ω) {r : ℕ} {D D' : Set (Parameters d)}
    {φ ψ : Parameters d → State d} {x : Parameters d}
    (hc : Chart F Ω D φ) (hx : x ∈ D) (he : φ x = s)
    (hc' : Chart G Λ D' ψ) (hx' : x ∈ D')
    {T : State d → State d} (ht : ContDiffAt ℝ ∞ T s)
    (hφ : ψ =ᶠ[𝓝 x] T ∘ φ)
    (hret : ∀ᶠ y in 𝓝 x, (billiard G Λ)^[3] (ψ y) = T ((billiard F Ω)^[3] (φ y)))
    (ho : OrderLE G Λ (ψ x) r) : OrderLE F Ω s r := by
  apply orderLE_of_one_chart hd hF hΩ hs hc hx he
  intro hv
  have hsm := defect_smooth_at hF hΩ hs hc hx he
  have hφsm := (hc.2.2 x hx).1
  have hfst : ContDiffAt ℝ ∞ (fun y => (billiard F Ω)^[3] (φ y)) x := by
    simpa only [defect, sub_add_cancel] using hsm.add hφsm
  have hzero := VanishThrough.postcomp hfst hφsm (show ContDiffAt ℝ ∞ T (φ x) by rwa [he]) hv
  have hvan : VanishThrough (defect G Λ ψ) x r := by
    apply hzero.congr
    filter_upwards [hret, hφ] with y hy hy'
    unfold defect
    rw [hy]
    exact congrArg (_ - ·) hy'.symm
  obtain ⟨j, _, hj, hne⟩ := (ho D' ψ hc' x hx' rfl).2
  exact hne (hvan j hj)

/-- Transfer the uniform obstruction when the centered support is a smooth
norm and the position-momentum exchange supplies a local return map in charts. -/
theorem dualUniform_of_transport (hd : 2 ≤ d) {ε : ℝ} (hu : Uniform d ε)
    (hex : ∀ Ω : Set (V d), Domain Ω → Positive Ω → ∀ o, SymmetricAt Ω o →
      ∀ A : V d ≃L[ℝ] V d, ∀ F : Gauge d, SmoothNorm F → ∀ s ∈ triangles F Ω,
      ∃ G : Gauge d, (G : V d → ℝ) = support ((fun x => A (x-o)) '' Ω) ∧ SmoothNorm G ∧
      ∃ Λ, Domain Λ ∧ ∃ D D' φ ψ x, Chart F Ω D φ ∧ x ∈ D ∧ φ x = s ∧
        Chart G Λ D' ψ ∧ x ∈ D' ∧ ψ x ∈ triangles G Λ ∧
        ∃ T : State d → State d, ContDiffAt ℝ ∞ T s ∧ ψ =ᶠ[𝓝 x] T ∘ φ ∧
          ∀ᶠ y in 𝓝 x, (billiard G Λ)^[3] (ψ y) = T ((billiard F Ω)^[3] (φ y))) :
    DualUniform d ε := by
  intro Ω hΩ hp o ho A hc F hF
  apply obstruction_of_orderLE hd hF hΩ
  intro s hs
  obtain ⟨G, hg, hG, Λ, hΛ, D, D', φ, ψ, x, h, hx, he, h', hx', hs', T, ht, hφ, hr⟩ :=
    hex Ω hΩ hp o ho A F hF s hs
  have hc' : Circular.Close (controlOrder d) ε G := by rw [hg]; exact hc
  exact orderLE_of_intertwining hd hF hΩ hs h hx he h' hx' ht hφ hr
    ((hu G hG hc' Λ hΛ).2.1 _ hs')

/-- Once uniformity is available, the lower-order equalities in just one
chart suffice for the sharpness examples. -/
theorem sharp_of_lower_jets (hd : 2 ≤ d) {δ : ℝ} (hδ : 0 < δ) (hu : Uniform d δ)
    (h : ∀ k : ℕ, ∀ ε : ℝ, 0 < ε → ∃ G : Gauge d, SmoothNorm G ∧ Circular.Close k ε G ∧
      ∃ T, Domain T ∧ Positive T ∧ ∃ t ∈ triangles G T, ∃ D φ x, Chart G T D φ ∧
        x ∈ D ∧ φ x = t ∧ VanishThrough (defect G T φ) x (returnOrder d - 1)) :
    Sharp d := by
  apply sharp_of_one_chart hd
  intro k ε hε
  obtain ⟨G, hg, hc, T, ht, hp, t, hs, D, φ, x, hC, hx, he, hv⟩ :=
    h (max k (controlOrder d)) (min ε δ) (lt_min hε hδ)
  have hclose : Circular.Close (controlOrder d) δ G :=
    fun y hy j hj => (lt_min_iff.mp (hc y hy j (hj.trans (le_max_right _ _)))).2
  refine ⟨G, hg, fun y hy j hj => (lt_min_iff.mp (hc y hy j (hj.trans (le_max_left _ _)))).1,
    T, ht, hp, t, hs, D, φ, x, hC, hx, he, hv, ?_⟩
  obtain ⟨j, _, hj, hn⟩ := ((hu G hg hclose T ht).2.1 t hs D φ hC x hx he).2
  rcases lt_or_eq_of_le hj with hl | heq
  · exact (hn (hv j (by omega))).elim
  exact heq ▸ hn

end MinkowskiBilliard.V3
