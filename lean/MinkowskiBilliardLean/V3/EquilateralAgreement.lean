module

public import MinkowskiBilliardLean.V3.EquilateralKernel

/-! Maximal nullity and first-order agreement in all dimensions. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff RealInnerProductSpace
namespace MinkowskiBilliard.V3.Triangle.Equilateral

variable {d : ℕ} {a b c : V d} {F : Gauge d} {Ω : Set (V d)}

theorem Frame.tangent (h : Frame a b c) (ht : Ω = table a b c)
    (A : Wall Ω a) (x : U d) : ⟪a,fderiv ℝ A.pt 0 x⟫ = 0 := by
  subst Ω
  have e := A.tangent (table_positive a b c).1 A.smooth
    (show Defining (table a b c) (A.pt 0) (localLevel (perp a b c) a) by
      rw [A.base]; exact h.defining) x
  rw [A.base,at_center _ h.zero] at e
  linarith

theorem Frame.realize (h : Frame a b c) (hd : 2 ≤ d) (ht : Ω = table a b c)
    (A : Wall Ω a) (v : V d) (hv : ⟪a,v⟫ = 0) :
    ∃ x, fderiv ℝ A.pt 0 x = v := by
  subst Ω
  obtain ⟨x,r,e⟩ := A.span hd (table_positive a b c).1 h.defining h.outward.ne v
  have hz := congrArg (fderiv ℝ (localLevel (perp a b c) a) a) e
  rw [map_add,map_smul,smul_eq_mul,at_center _ h.zero,hv,at_center _ h.zero,
    h.tangent rfl] at hz
  have hr := (mul_eq_zero.mp (show r * fderiv ℝ (localLevel (perp a b c) a) a
    (ray a b) = 0 by linarith)).resolve_right h.outward.ne
  exact ⟨x,by simpa [hr] using e.symm⟩

variable (A : Wall (table a b c) a) (B : Wall (table a b c) b) (C : Wall (table a b c) c)

theorem Frame.kernel (h : Frame a b c) (hF : SmoothNorm F) (he : (F : V d → ℝ) = norm)
    (x y z : U d) (hz : fderiv ℝ C.pt 0 z =
      closeVelocity a b (fderiv ℝ A.pt 0 x) (fderiv ℝ B.pt 0 y)) :
    second (length F A B C) (x,y,z) = 0 := by
  let X := fun t : Three d => A.pt t.1
  let Y := fun t : Three d => B.pt t.2.1
  let Z := fun t : Three d => C.pt t.2.2
  have hx : ContDiffAt ℝ ∞ X 0 :=
    A.smooth.self_of_nhds.1.comp (f := Prod.fst) 0 contDiffAt_fst
  have hy : ContDiffAt ℝ ∞ Y 0 :=
    B.smooth.self_of_nhds.1.comp (f := fun t : Three d => t.2.1) 0 contDiffAt_snd.fst
  have hw : ContDiffAt ℝ ∞ Z 0 :=
    C.smooth.self_of_nhds.1.comp (f := fun t : Three d => t.2.2) 0 contDiffAt_snd.snd
  refine h.vanish hF he hx hy hw A.base B.base C.base ?_ ?_ ?_ _ ?_
  · filter_upwards [continuousAt_fst.eventually A.smooth] with t ht
    exact ht.2
  · filter_upwards [continuousAt_snd.fst.eventually B.smooth] with t ht
    exact ht.2
  · filter_upwards [continuousAt_snd.snd.eventually C.smooth] with t ht
    exact ht.2
  have dx := (A.smooth.self_of_nhds.1.differentiableAt (by simp)).hasFDerivAt.comp
    (f := Prod.fst) (0 : Three d) hasFDerivAt_fst
  have dy := (B.smooth.self_of_nhds.1.differentiableAt (by simp)).hasFDerivAt.comp
    (f := fun t : Three d => t.2.1) 0 hasFDerivAt_snd.fst
  have dz := (C.smooth.self_of_nhds.1.differentiableAt (by simp)).hasFDerivAt.comp
    (f := fun t : Three d => t.2.2) 0 hasFDerivAt_snd.snd
  rw [show fderiv ℝ X 0 = _ from dx.fderiv,show fderiv ℝ Y 0 = _ from dy.fderiv,
    show fderiv ℝ Z 0 = _ from dz.fderiv]
  exact hz

theorem Frame.maximal (h : Frame a b c) (hd : 2 ≤ d)
    (hF : SmoothNorm F) (he : (F : V d → ℝ) = norm) :
    MaxKernel (length F A B C) := by
  intro x y
  have hx := h.tangent rfl A x
  have hy := h.rot.tangent (table_rot a b c).symm B y
  obtain ⟨z,hz⟩ := h.rot.rot.realize hd ((table_rot b c a).trans (table_rot a b c)).symm C _
    (h.closing hx hy).1
  exact ⟨z,h.kernel A B C hF he x y z hz⟩

end MinkowskiBilliard.V3.Triangle.Equilateral
