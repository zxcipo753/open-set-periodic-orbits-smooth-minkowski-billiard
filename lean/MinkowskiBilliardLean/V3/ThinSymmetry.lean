module

public import MinkowskiBilliardLean.V3.ThinArc
public import MinkowskiBilliardLean.V3.ReflectedArc

/-! The two moving contacts reflect exactly at the fixed tip. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff RealInnerProductSpace
namespace MinkowskiBilliard.V3.Triangle.Isosceles



namespace Arc
variable {S : Scene} (P : Charts S)

def incoming (s t : ℝ) := b - move s 1 t
def outgoingRay (s t : ℝ) := move s (-1) t - b

theorem in0 (s : ℝ) : incoming s 0 = v s := by rw [incoming,startA,ab]
theorem out0 (s : ℝ) : outgoingRay s 0 = w s := by rw [outgoingRay,startC,bc]

theorem moment {F : Gauge 2} {q : E} {l : ℝ} (hF : SmoothNorm F)
    (hf : ∀ᶠ y in 𝓝 q, F y^2 = quad l y) (hu : 0 < F q) (t : E) (ht : X t = 0) :
    F q * momentum F q t = Y q * Y t := by
  have hn : q ≠ 0 := by intro e;rw [e,map_zero] at hu;exact lt_irrefl _ hu
  have h := (hF.diff hn).hasFDerivAt
  have hx := X.hasFDerivAt (x := q)
  have hy := Y.hasFDerivAt (x := q)
  have he := DFunLike.congr_fun ((h.mul h).unique
    ((((hx.mul hx).const_smul l).add (hy.mul hy)).congr_of_eventuallyEq (by
      filter_upwards [hf] with y h'
      change F y * F y = l * (X y * X y) + Y y * Y y
      simpa only [pow_two,quad] using h'))) t
  simp only [add_apply,smul_apply,smul_eq_mul,ht,mul_zero,add_zero,zero_add] at he
  unfold momentum
  linarith

theorem ray_data (S : Scene) : ∀ᶠ t in 𝓝 0,
    (∀ᶠ y in 𝓝 (incoming S.s t), S.F y^2 = quad (k S.s) y) ∧
    (∀ᶠ y in 𝓝 (outgoingRay S.s t), S.F y^2 = quad (k S.s) y) ∧
    0 < S.F (incoming S.s t) ∧ S.F (incoming S.s t) = S.F (outgoingRay S.s t) ∧
    S.F (incoming S.s t)^2 = k S.s*(1-x t)^2 + (u S.s t)^2 := by
  have hi : Continuous (incoming S.s) := continuous_const.sub (smooth _ _).continuous
  have ho : Continuous (outgoingRay S.s) := (smooth _ _).continuous.sub continuous_const
  have hi' := hi.tendsto 0
  have ho' := ho.tendsto 0
  rw [in0] at hi'
  rw [out0] at ho'
  have hn : v S.s ≠ 0 := by intro h;have he := S.fit.unitV;rw [h,map_zero] at he;norm_num at he
  have hh := (S.smooth.diff hn).continuousAt.tendsto.comp hi'
  rw [S.fit.unitV] at hh
  filter_upwards [hi'.eventually (eventually_eventually_nhds.mpr S.fit.1),
    ho'.eventually (eventually_eventually_nhds.mpr S.fit.2.1),hh.eventually (lt_mem_nhds one_pos)]
    with t ha hb hp
  have he : S.F (incoming S.s t)^2 = k S.s*(1-x t)^2 + (u S.s t)^2 := by
    rw [ha.self_of_nhds]
    simp only [quad,incoming,move,b,map_sub,px,py]
    ring
  refine ⟨ha,hb,hp,?_,he⟩
  have he' : S.F (incoming S.s t)^2 = S.F (outgoingRay S.s t)^2 := by
    rw [he,hb.self_of_nhds]
    simp only [quad,outgoingRay,move,b,map_sub,px,py]
    ring
  nlinarith [apply_nonneg S.F (incoming S.s t),apply_nonneg S.F (outgoingRay S.s t)]

theorem reflects : ∀ᶠ t in 𝓝 0, turn S.F P.A P.B P.C (path3 P t) = 0 := by
  have hh := (pathS P).continuousAt.tendsto
  rw [path0] at hh
  filter_upwards [hh.eventually (turn_formula S.smooth S.abStep S.bcStep S.caStep P.A P.B P.C),
    path_eq P,ray_data S] with t h₀ h₁ h₂
  obtain ⟨hi,ho,hp,he,-⟩ := h₂
  erw [h₀,h₁.1,h₁.2.1,h₁.2.2]
  suffices h : force P.B 0 (momentum S.F (incoming S.s t)) (momentum S.F (outgoingRay S.s t)) = 0 by
    exact (congrArg (identify 2) h).trans (map_zero _)
  apply ContinuousLinearMap.ext
  intro q
  have hx := P.B.tangent S.dom P.B.smooth (show Defining S.Ω (P.B.pt 0) (tip S.s) by
    rw [P.B.base];exact S.hb) q
  rw [P.B.base,tipD] at hx
  apply sub_eq_zero.mpr
  apply mul_left_cancel₀ hp.ne'
  erw [moment S.smooth hi hp _ hx,he,moment S.smooth ho (he ▸ hp) _ hx]
  simp [incoming,outgoingRay,move,b]

end Arc

end MinkowskiBilliard.V3.Triangle.Isosceles
