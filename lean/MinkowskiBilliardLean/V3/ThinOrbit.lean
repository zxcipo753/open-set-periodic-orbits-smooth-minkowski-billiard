module

public import MinkowskiBilliardLean.V3.ThinContacts
public import MinkowskiBilliardLean.V3.ThinMomentum

/-! Actual first flights and reflections for the three prescribed wall germs. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff RealInnerProductSpace
namespace MinkowskiBilliard.V3.Triangle.Isosceles



structure Scene where
  s : ℝ
  small : Small s
  F : Gauge 2
  smooth : SmoothNorm F
  fit : Fits F s
  Ω : Set E
  dom : Domain Ω
  pos : Positive Ω
  ha : Defining Ω (a s) (side s 1)
  hb : Defining Ω b (tip s)
  hc : Defining Ω (c s) (side s (-1))

theorem scene_exists (n : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∃ S : Scene, Circular.Close n ε S.F := by
  obtain ⟨s,hs,F,hF,hcl,hfit⟩ := select n he
  obtain ⟨Ω,hd,hp,ha,hb,hc⟩ := table hs
  exact ⟨⟨s,hs,F,hF,hfit,Ω,hd,hp,ha,hb,hc⟩,hcl⟩

namespace Scene
variable (S : Scene)

def A : State 2 := (a S.s,v S.s)
def B : State 2 := (b,w S.s)
def C : State 2 := (c S.s,z)

theorem outA : fderiv ℝ (side S.s 1) (a S.s) (v S.s) < 0 := by
  rw [sideD (leftA _) (normalA _),v,px,py,one_mul]
  linarith [(fraction S.small).1]

theorem outB : fderiv ℝ (tip S.s) b (w S.s) < 0 := by
  rw [tipD,w,px];norm_num

theorem outC : fderiv ℝ (side S.s (-1)) (c S.s) z < 0 := by
  rw [sideD (leftC _) (normalC _),z,px,py]
  have h := S.small.sp
  field_simp
  linarith

theorem frontA : a S.s ∈ frontier S.Ω := frontier_of_defining S.ha S.outA
theorem frontB : b ∈ frontier S.Ω := frontier_of_defining S.hb S.outB
theorem frontC : c S.s ∈ frontier S.Ω := frontier_of_defining S.hc S.outC

theorem first {x y u : E} {g : E → ℝ} (hg : Defining S.Ω x g)
    (hd : fderiv ℝ g x u < 0) (hy : y ∈ frontier S.Ω) {t : ℝ} (ht : 0 < t)
    (he : y - x = t • u) : FirstFlight S.Ω x u y := by
  have h : y = x + t • u := by rw [← he,add_sub_cancel]
  exact h.symm ▸ convex_firstFlight S.dom.1.2.2.1 S.dom.2 hg hd ht (h ▸ hy)

theorem abStep : Step S.F S.Ω S.A S.B := by
  refine ⟨⟨S.frontA,S.fit.unitV,_,S.ha,S.outA⟩,
    S.first S.ha S.outA S.frontB one_pos (by rw [one_smul];exact ab S.s),S.fit.unitW,
    _,S.hb,?_,S.outB,?_⟩
  · change 0 < fderiv ℝ (tip S.s) b (v S.s)
    rw [tipD,v,px];norm_num
  intro t ht
  change fderiv ℝ (tip S.s) b t = 0 at ht
  rw [tipD] at ht
  change momentum S.F (v S.s) t = momentum S.F (w S.s) t
  rw [S.fit.momV S.smooth,S.fit.momW S.smooth,ht,mul_zero,mul_zero]

theorem bcStep : Step S.F S.Ω S.B S.C := by
  refine ⟨⟨S.frontB,S.fit.unitW,_,S.hb,S.outB⟩,
    S.first S.hb S.outB S.frontC one_pos (by rw [one_smul];exact bc S.s),S.fit.unitZ,
    _,S.hc,?_,S.outC,?_⟩
  · change 0 < fderiv ℝ (side S.s (-1)) (c S.s) (w S.s)
    rw [sideD (leftC _) (normalC _),w,px,py,neg_one_mul,neg_div]
    linarith [(fraction S.small).1]
  intro t ht
  change fderiv ℝ (side S.s (-1)) (c S.s) t = 0 at ht
  rw [sideD (leftC _) (normalC _)] at ht
  change momentum S.F (w S.s) t = momentum S.F z t
  rw [S.fit.momW S.smooth,S.fit.momZ S.smooth,k]
  have h := S.small.sp
  field_simp at ht
  linear_combination (1+S.s)/2 * ht

theorem caStep : Step S.F S.Ω S.C S.A := by
  refine ⟨⟨S.frontC,S.fit.unitZ,_,S.hc,S.outC⟩,
    S.first S.hc S.outC S.frontA (by linarith [S.small.1] : 0 < 2*S.s) (ca S.s),
    S.fit.unitV,_,S.ha,?_,S.outA,?_⟩
  · change 0 < fderiv ℝ (side S.s 1) (a S.s) z
    rw [sideD (leftA _) (normalA _),z,px,py]
    have h := S.small.sp
    field_simp
    linarith
  intro t ht
  change fderiv ℝ (side S.s 1) (a S.s) t = 0 at ht
  rw [sideD (leftA _) (normalA _)] at ht
  change momentum S.F z t = momentum S.F (v S.s) t
  rw [S.fit.momV S.smooth,S.fit.momZ S.smooth,k]
  have h := S.small.sp
  field_simp at ht
  linear_combination (1+S.s)/2 * ht

theorem triangle : S.A ∈ triangles S.F S.Ω := by
  let seq : ℕ → State 2 := fun i => if i = 1 then S.B else if i = 2 then S.C else S.A
  have hp : Polygon S.F S.Ω 3 seq := by
    refine ⟨by decide,rfl,?_,?_⟩
    · intro i hi hj
      interval_cases i
      · intro e
        have h := congrArg X (show b = a S.s from e)
        norm_num [b,a] at h
      intro e
      have h := congrArg Y (show c S.s = a S.s from e)
      rw [c,a,py,py] at h
      linarith [S.small.1]
    intro i hi
    interval_cases i
    · exact S.abStep
    · exact S.bcStep
    exact S.caStep
  exact hp.regular S.smooth S.dom.1.2.2.1

end Scene

end MinkowskiBilliard.V3.Triangle.Isosceles
