module

public import MinkowskiBilliardLean.V3.PerimeterJets

/-! Intrinsic first and second order agreement and sharpness tests in wall coordinates. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff
namespace MinkowskiBilliard.V3.Triangle

variable {d : ℕ} {Ω : Set (V d)} {F : Gauge d} {a b c : State d}

section Orbit
variable (hd : 2 ≤ d) (hF : SmoothNorm F) (hΩ : Domain Ω)
    (ha : Step F Ω a b) (hb : Step F Ω b c) (hc : Step F Ω c a)
    (A : Wall Ω a.1) (B : Wall Ω b.1) (C : Wall Ω c.1)

include hF hΩ ha hb hc

theorem length_stationary : fderiv ℝ (length F A B C) 0 = 0 := by
  have hu : B.pt 0 - A.pt 0 ≠ 0 := by rw [A.base,B.base]; exact chord_ne ha
  have hv : C.pt 0 - B.pt 0 ≠ 0 := by rw [B.base,C.base]; exact chord_ne hb
  have hw : A.pt 0 - C.pt 0 ≠ 0 := by rw [C.base,A.base]; exact chord_ne hc
  change fderiv ℝ (length F A B C) (0,0,0) = 0
  rw [length_deriv hF A.smooth.self_of_nhds.1 B.smooth.self_of_nhds.1
    C.smooth.self_of_nhds.1 hu hv hw,A.base,B.base,C.base,chord_momentum hF ha,
    chord_momentum hF hb,chord_momentum hF hc,force_zero hΩ ha B.base B.smooth,
    force_zero hΩ hb C.base C.smooth,force_zero hΩ hc A.base A.smooth]
  simp [combine]

include hd

theorem middle_exists : ∃ Z, MiddleGraph (length F A B C) Z := by
  obtain ⟨Z,h0,hs,he⟩ := reflected_hit hF hΩ ha hb hc A B C
  refine ⟨Z,length_smooth hF ha hb hc A B C,length_stationary hF hΩ ha hb hc A B C,h0,hs,
    mixed_invertible hd hΩ hF ha hb hc A B C,?_⟩
  apply VanishThrough.congr (f := fun _ => 0) (by intro j _; simp)
  exact he.mono fun _ hy => hy.1.symm

theorem first_agreement (hs : a ∈ triangles F Ω) :
    (¬ OrderLE F Ω a 1) ↔ MaxKernel (length F A B C) := by
  rw [stationary_iff hd hF hΩ hs ha hb hc A B C]
  constructor
  · rintro ⟨Z,h⟩ x y
    have hZ : ContDiffAt ℝ ∞ Z 0 := h.smooth.snd.snd
    have hL : ContDiffAt ℝ ∞ (fderiv ℝ (length F A B C)) (graph Z 0) := by
      rw [h.base]; exact (length_smooth hF ha hb hc A B C).fderiv_right (by simp)
    have he := (hasFDerivAt_fst (𝕜 := ℝ) (p := (0 : Two d))).prodMk
      (hasFDerivAt_snd.prodMk (hZ.differentiableAt (by simp)).hasFDerivAt)
    have hh := DFunLike.congr_fun h.grad.to_fderiv.zero_apply (x,y)
    rw [fderiv_comp _ (hL.differentiableAt (by simp)) (h.smooth.differentiableAt (by simp)),
      h.base,show fderiv ℝ (graph Z) 0 = _ from he.fderiv] at hh
    exact ⟨fderiv ℝ Z 0 (x,y),hh⟩
  intro hk
  obtain ⟨Z,h⟩ := middle_exists hd hF hΩ ha hb hc A B C
  exact ⟨Z,graph_base h.base,graph_smooth h.regular,h.first_iff.mpr hk⟩

theorem second_agreement (hs : a ∈ triangles F Ω) :
    (¬ OrderLE F Ω a 2) ↔ MaxKernel (length F A B C) ∧ CubicZero (length F A B C) := by
  rw [stationary_iff hd hF hΩ hs ha hb hc A B C]
  constructor
  · rintro ⟨Z,h⟩
    have hl := length_smooth hF ha hb hc A B C
    have hsm : ContDiffAt ℝ ∞ (fderiv ℝ (length F A B C)) (graph Z 0) := by
      rw [h.base]; exact hl.fderiv_right (by simp)
    have hm : MiddleGraph (length F A B C) Z :=
      ⟨hl,length_stationary hF hΩ ha hb hc A B C,congrArg (fun p => p.2.2) h.base,
        h.smooth.snd.snd,mixed_invertible hd hΩ hF ha hb hc A B C,
        h.grad.clm_comp (row (middle d)) (hsm.comp 0 h.smooth)⟩
    exact hm.second_iff.mp h.grad
  intro hk
  obtain ⟨Z,h⟩ := middle_exists hd hF hΩ ha hb hc A B C
  exact ⟨Z,graph_base h.base,graph_smooth h.regular,h.second_iff.mpr hk⟩

end Orbit

theorem sharp_of_perimeter (hd : 2 ≤ d) {δ : ℝ} (hδ : 0 < δ) (hu : Uniform d δ)
    (h : ∀ k : ℕ, ∀ ε : ℝ, 0 < ε → ∃ G : Gauge d, SmoothNorm G ∧ Circular.Close k ε G ∧
      ∃ T, Domain T ∧ Positive T ∧ ∃ a ∈ triangles G T, ∃ b c,
        Step G T a b ∧ Step G T b c ∧ Step G T c a ∧
        ∃ (A : Wall T a.1) (B : Wall T b.1) (C : Wall T c.1),
          MaxKernel (length G A B C) ∧ (d = 2 → CubicZero (length G A B C))) :
    Sharp d := by
  apply sharp_of_lower_jets hd hδ hu
  intro k ε hε
  obtain ⟨G,hG,hg,T,hT,hp,a,hs,b,c,ha,hb,hc,A,B,C,hk,ht⟩ := h k ε hε
  obtain ⟨D,φ,hφ,x,hx,he⟩ := hasCharts_of_table hd hG hT.1 a ha.1
  refine ⟨G,hG,hg,T,hT,hp,a,hs,D,φ,x,hφ,hx,he,?_⟩
  apply vanishing_lift hd hG hT hs _ (hφ.2.2 _ hx).1 he
    ((hφ.1.eventually_mem hx).mono fun _ hy => hφ.2.1 hy)
  unfold returnOrder
  split
  · exact (second_agreement hd hG hT ha hb hc A B C hs).mpr ⟨hk,ht (by assumption)⟩
  exact (first_agreement hd hG hT ha hb hc A B C hs).mpr hk

end MinkowskiBilliard.V3.Triangle
