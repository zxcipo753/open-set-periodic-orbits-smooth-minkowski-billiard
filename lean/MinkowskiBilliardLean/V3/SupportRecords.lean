module

public import MinkowskiBilliardLean.V3.ScalarReconstruction
public import MinkowskiBilliardLean.V3.TableSupports
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-! From graph derivatives to angular support derivatives at the three normals. -/

@[expose] public section
noncomputable section
open Filter Topology Function Real Set
open scoped ContDiff
namespace MinkowskiBilliard.V3.Planar

def angle (b neg : Bool) (s : ℝ) : ℝ :=
  (if b then -Real.arctan s else π/2 + Real.arctan s) + if neg then π else 0

theorem angle_analytic (b neg : Bool) : ContDiff ℝ ω (angle b neg) := by
  unfold angle
  cases b
  · exact (contDiff_const.add Real.contDiff_arctan).add contDiff_const
  exact Real.contDiff_arctan.neg.add contDiff_const

theorem angle_ne (b neg : Bool) (s : ℝ) : deriv (angle b neg) s ≠ 0 := by
  cases b
  · rw [show deriv (angle false neg) s = 1 / (1+s^2) from
      (((Real.hasDerivAt_arctan s).const_add (π/2)).add_const (if neg then π else 0)).deriv]
    positivity
  rw [show deriv (angle true neg) s = -(1 / (1+s^2)) from
    ((Real.hasDerivAt_arctan s).neg.add_const (if neg then π else 0)).deriv]
  exact neg_ne_zero.mpr (by positivity)

theorem angle_direction (b neg : Bool) (s : ℝ) :
    direction (angle b neg s) =
      ((if neg then -1 else 1) * Real.cos (Real.arctan s)) •
        (basisVec (!b) - s • basisVec b) := by
  ext i
  cases b <;> cases neg <;> fin_cases i <;>
    simp [angle,direction,basisVec,Real.cos_add,Real.sin_add,Real.sin_arctan,Real.cos_arctan] <;> ring

def normalAngle (b neg : Bool) (g : ℝ → ℝ) := angle b neg ∘ deriv g

structure Record (k : Bool) (b : Axis) (σ : Fin 3 → Bool) where
  sheet : Sheet b
  H : P → ℝ
  smooth : ContDiff ℝ ∞ (H ∘ direction)
  curved : ∀ j, iteratedDeriv 2 (sheet.f (j,k)) 0 ≠ 0
  separate : Separate fun j => normalAngle (b (j,k)) (σ j) (sheet.f (j,k)) 0
  support : ∀ j, ∀ᶠ y in 𝓝 0, let i := (j,k)
    let v := direction (normalAngle (b i) (σ j) (sheet.f i) y)
    H v = inner ℝ v (arc (sheet.X i) (b i) (sheet.f i) y)

namespace Record
variable {k : Bool} {b : Axis} {σ : Fin 3 → Bool}

def data (r : Record k b σ) := r.sheet.data
def Θ (r : Record k b σ) (j : Fin 3) := normalAngle (b (j,k)) (σ j) (r.sheet.f (j,k))
def angles (r : Record k b σ) (j : Fin 3) := r.Θ j 0

variable (a : Record k b σ)

theorem graphs (i : Idx) : Reconstruct data a (fun r => r.sheet.f i) :=
  ⟨fun r => r.sheet.stat.graph i,fun n =>
    Formula.pullback (x := a) sheet (a.sheet.analytic_jet i n)⟩

theorem coord (i : Idx) : Reconstruct data a
    (fun r => arc (r.sheet.X i) (b i) (r.sheet.f i)) := by
  have hx : Formula data a (fun r => r.sheet.X i) :=
    Formula.pullback (x := a) sheet (a.sheet.centers.eval i)
  have hg := (Reconstruct.const hx).pair
    ((Reconstruct.fixed (p := id) contDiffAt_id).pair (a.graphs i))
  exact hg.analytic (T := fun p => p.1 +
    (p.2.1 • basisVec (b i) + p.2.2 • basisVec (!(b i)))) (by fun_prop)

theorem normal (j : Fin 3) : Reconstruct data a (fun r => r.Θ j) :=
  (a.graphs (j,k)).derivs.analytic (angle_analytic _ _)

theorem normal_ne (j : Fin 3) : deriv (a.Θ j) 0 ≠ 0 := by
  have hd := a.sheet.stat.slope_smooth (j,k)
  have ha := (angle_analytic (b (j,k)) (σ j)).differentiable (by simp)
    (deriv (a.sheet.f (j,k)) 0)
  rw [Θ,normalAngle,deriv_comp 0 ha (hd.differentiableAt (by simp))]
  apply mul_ne_zero (angle_ne _ _ _)
  simpa only [iteratedDeriv_succ,iteratedDeriv_zero] using a.curved j

theorem outputs : Formula data a (fun r => jetValues r.H r.angles) := by
  apply Formula.pi
  intro j
  have hn := a.normal j
  have hd : ContDiff ℝ ω direction := by
    apply contDiff_euclidean.mpr
    intro i
    fin_cases i
    · exact contDiff_cos
    exact contDiff_sin
  have h := ((hn.analytic hd).pair (a.coord (j,k))).analytic
    (T := fun p => inner ℝ p.1 p.2) (contDiff_fst.inner ℝ contDiff_snd)
  have he (r : Record k b σ) : (r.H ∘ direction) ∘ r.Θ j =ᶠ[𝓝 0]
      fun y => inner ℝ (direction (r.Θ j y)) (arc (r.sheet.X (j,k)) (b (j,k)) (r.sheet.f (j,k)) y) :=
    r.support j
  have hc : Reconstruct data a (fun r => (r.H ∘ direction) ∘ r.Θ j) :=
    ⟨fun r => r.smooth.contDiffAt.comp _ (hn.smooth r),
      fun n => (h.jets n).congr fun r => ((he r).iteratedDeriv_eq n).symm⟩
  exact Formula.pi fun m => hn.cancel (w := fun r : Record k b σ => r.H ∘ direction)
    (fun r => r.smooth.contDiffAt) hc (fun r => r.normal_ne j) m.val

end Record
end MinkowskiBilliard.V3.Planar
