module

public import MinkowskiBilliardLean.V3.ThinPerimeter
public import MinkowskiBilliardLean.V3.ThirdPolarization
public import MinkowskiBilliardLean.V3.SpatialUniform

/-! Planar examples with maximal Hessian kernel and zero restricted third differential. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff RealInnerProductSpace
namespace MinkowskiBilliard.V3.Triangle.Isosceles



namespace Charts
variable {S : Scene} (P : Charts S)

theorem criterion (q : Three 2) :
    second P.cost q q = 2 * (factor S.s * P.test q ^ 2) ∧
    (P.test q = 0 → second (fderiv ℝ P.cost) q q q = 0) := by
  obtain ⟨l,m,n,h,h'⟩ := P.eval q
  obtain ⟨hd,ht⟩ := on_line P.smooth q
  exact ⟨hd.symm.trans h.two,fun he => ht.symm.trans (h.three.trans (by rw [h' he,mul_zero]))⟩

theorem kernel (q : Three 2) : second P.cost q = 0 ↔ P.test q = 0 := by
  constructor
  · intro h
    have hq := (P.criterion q).1
    have hp : 0 < factor S.s := div_pos S.small.hp (by linarith [S.small.1])
    rw [h,zero_apply] at hq
    exact sq_eq_zero_iff.mp ((mul_eq_zero.mp
      ((mul_eq_zero.mp hq.symm).resolve_left (by norm_num))).resolve_left hp.ne')
  intro hq
  apply ContinuousLinearMap.ext
  intro u
  have ha : P.test (q+u) = P.test q + P.test u := by
    simp only [test,linear,α,β,γ,speed,Prod.fst_add,Prod.snd_add,map_add];ring
  have h := (P.criterion (q+u)).1
  simp only [ha,hq,zero_add,map_add,add_apply,(P.criterion q).1,(P.criterion u).1] at h
  have hs : second P.cost u q = second P.cost q u := P.smooth.isSymmSndFDerivAt (by simp) u q
  rw [zero_apply]
  linarith

theorem realizeC (t : ℝ) : ∃ u, X (speed P.C u) = t := by
  let v₀ := pt t ((1-S.s)*t)
  obtain ⟨u,r,hu⟩ := P.C.span (by decide) S.dom S.hc S.outC.ne v₀
  have ht : fderiv ℝ (side S.s (-1)) (c S.s) v₀ = 0 := by
    rw [sideD (leftC _) (normalC _)]
    simp only [v₀,px,py,neg_one_mul,neg_div,mul_div_cancel_left₀ _ S.small.sp.ne',add_neg_cancel,mul_zero]
  have hp := P.C.tangent S.dom P.C.smooth (show Defining S.Ω (P.C.pt 0) (side S.s (-1)) by
    rw [P.C.base];exact S.hc) u
  rw [P.C.base] at hp
  rw [hu,map_add,hp,zero_add,map_smul,smul_eq_mul] at ht
  rw [(mul_eq_zero.mp ht).resolve_right S.outC.ne,zero_smul,add_zero] at hu
  exact ⟨u,by rw [speed,← hu]; rfl⟩

theorem maximal : MaxKernel P.cost := by
  intro x y
  obtain ⟨u,hu⟩ := P.realizeC (X (speed P.A x) + 2*ratio S.s*Y (speed P.B y))
  refine ⟨u,(P.kernel _).mpr ?_⟩
  change X (speed P.A x) - X (speed P.C u) + 2*ratio S.s*Y (speed P.B y) = 0
  rw [hu]; ring

theorem cubic : CubicZero P.cost :=
  polarize P.smooth (fun q hq => (P.criterion q).2 ((P.kernel q).mp hq))

end Charts

theorem examples : PlanarExamples := by
  intro n ε hε
  obtain ⟨S,h⟩ := scene_exists n hε
  obtain ⟨A⟩ := wall_exists (by decide) S.dom S.frontA
  obtain ⟨B⟩ := wall_exists (by decide) S.dom S.frontB
  obtain ⟨C⟩ := wall_exists (by decide) S.dom S.frontC
  let P : Charts S := ⟨A,B,C⟩
  exact ⟨S.F,S.smooth,h,S.Ω,S.dom,S.pos,S.A,S.triangle,S.B,S.C,S.abStep,S.bcStep,S.caStep,
    A,B,C,P.maximal,P.cubic⟩

theorem final_iff : Theorem3 ↔ ∃ ε : ℝ, 0 < ε ∧ Uniform 2 ε := by
  refine ⟨fun h => (h 2 (by decide)).1,?_⟩
  rintro ⟨ε,he,hu⟩
  apply rigidity_iff.mpr
  refine ⟨?_,examples⟩
  intro d hd
  rcases hd.eq_or_lt with rfl|hd
  · exact ⟨ε,he,hu,dualUniform_of_uniform (by decide) hu⟩
  exact Tilt.spatial hd

theorem equivalent : Theorem3 ↔ Corollary1 :=
  ⟨corollary_1_of_theorem_3,fun h => rigidity_iff.mpr ⟨h,examples⟩⟩

end MinkowskiBilliard.V3.Triangle.Isosceles
