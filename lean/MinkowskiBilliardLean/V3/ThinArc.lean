module

public import MinkowskiBilliardLean.V3.PlanarExamples

/-! A rational parametrization of both matching quadratic caps. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff RealInnerProductSpace
namespace MinkowskiBilliard.V3.Triangle.Isosceles



namespace Arc
def x (t : ℝ) := 8*t/(4+t^2)
def n (t : ℝ) := 8*t^2/(4+t^2)
def u (s t : ℝ) := s+(1-s)*(x t-n t)
def move (s i t : ℝ) := pt (-1/2 + x t) (-i*u s t)

theorem identity (t : ℝ) : -2*n t + (x t)^2 + 1/4*(n t)^2 = 0 := by
  unfold n x
  field_simp
  ring

theorem smoothX : ContDiff ℝ ∞ x := by unfold x; fun_prop (disch := intro t; positivity)
theorem smoothU (s : ℝ) : ContDiff ℝ ∞ (u s) := by
  have hx := smoothX
  have hn : ContDiff ℝ ∞ n := by unfold n; fun_prop (disch := intro t; positivity)
  unfold u
  fun_prop

theorem smooth (s i : ℝ) : ContDiff ℝ ∞ (move s i) := by
  have h : move s i = fun t => (-1/2+x t) • pt 1 0 + (-i*u s t) • pt 0 1 := by
    funext t
    apply coords <;> simp [move]
  rw [h]
  exact ((contDiff_const.add smoothX).smul contDiff_const).add
    ((contDiff_const.mul (smoothU s)).smul contDiff_const)

theorem startA (s : ℝ) : move s 1 0 = a s := by simp [move,a,u,x,n]
theorem startC (s : ℝ) : move s (-1) 0 = c s := by simp [move,c,u,x,n]

theorem on_cap {s i : ℝ} (hs : Small s) (hi : i^2 = 1) (t : ℝ) :
    side s i (move s i t) = 0 := by
  have hl : left (move s i t) = x t := by rw [left,move,px];ring
  have hn : normal s i (move s i t) = n t := by
    rw [normal,hl,move,py,← mul_assoc,mul_neg,← pow_two,hi,neg_one_mul,u]
    have ht := hs.sp
    field_simp
    ring
  rw [side,hn,hl,one_mul]
  exact identity t

variable {S : Scene} (P : Charts S)

def path3 (t : ℝ) : Three 2 :=
  (P.A.coord (move S.s 1 t),0,P.C.coord (move S.s (-1) t))

theorem pathS : ContDiffAt ℝ ∞ (path3 P) 0 :=
  (P.A.proj.comp (smooth _ _)).contDiffAt.prodMk
    (contDiffAt_const.prodMk (P.C.proj.comp (smooth _ _)).contDiffAt)

theorem path0 : path3 P 0 = 0 := by simp [path3,startA,startC,P.A.zero,P.C.zero]

theorem path_eq : ∀ᶠ t in 𝓝 0,
    P.A.pt (path3 P t).1 = move S.s 1 t ∧ P.B.pt (path3 P t).2.1 = b ∧
      P.C.pt (path3 P t).2.2 = move S.s (-1) t := by
  have ha := (smooth S.s 1).continuous.tendsto 0
  have hc := (smooth S.s (-1)).continuous.tendsto 0
  rw [startA] at ha
  rw [startC] at hc
  filter_upwards [ha.eventually P.A.right,hc.eventually P.C.right,
    ha.eventually (Defining.frontier_iff S.ha),hc.eventually (Defining.frontier_iff S.hc)]
    with t h₁ h₂ h₃ h₄
  exact ⟨h₁ (h₃.mpr (on_cap S.small (by norm_num) t)),P.B.base,
    h₂ (h₄.mpr (on_cap S.small (by norm_num) t))⟩

end Arc

end MinkowskiBilliard.V3.Triangle.Isosceles
