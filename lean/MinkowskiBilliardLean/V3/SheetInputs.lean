module

public import MinkowskiBilliardLean.V3.FormulaChain

/-! The 36 input coordinates and analytic dependence of the stationary rows. -/

@[expose] public section
noncomputable section
open Filter Topology Function
open scoped ContDiff
namespace MinkowskiBilliard.V3.Planar

theorem param_jets {E H K : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup H] [NormedSpace ℝ H] [NormedAddCommGroup K] [NormedSpace ℝ K]
    {T : E → H → K} (ht : ContDiff ℝ ω (uncurry T)) (n : ℕ) :
    ContDiff ℝ ω (fun p : E × H => iteratedFDeriv ℝ n (T p.1) p.2) := by
  induction n with
  | zero =>
    exact (continuousMultilinearCurryFin0 ℝ H K).symm.toContinuousLinearEquiv.contDiff.comp ht
  | succ n ih =>
    let g := fun p : E × H => iteratedFDeriv ℝ n (T p.1)
    have hh : ContDiff ℝ ω (uncurry g) :=
      ih.comp (contDiff_fst.fst.prodMk contDiff_snd)
    have hd := hh.fderiv (n := ω) contDiff_snd (by simp)
    exact (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n+1) => H) K).symm.toContinuousLinearEquiv.contDiff.comp hd

structure Sheet (b : Axis) where
  X : Idx → P
  f : Arcs
  u : Surface
  zero : ∀ i, f i 0 = 0
  stat : StationarySheet (rows X b) f u

namespace Sheet

def slot : (Idx × (Fin 2 ⊕ Fin 4)) ≃ Fin 36 :=
  Fintype.equivOfCardEq (by simp [Idx])

variable {b : Axis}

def data (t : Sheet b) : Inputs := fun j =>
  let p := slot.symm j
  Sum.elim (fun k => t.X p.1 k) (fun k => iteratedDeriv (k.val+1) (t.f p.1) 0) p.2

def U (t : Sheet b) (i : Idx) {m : ℕ} (v : Fin m → P) := iteratedFDeriv ℝ m (t.u i) 0 v
def D (t : Sheet b) (i : Idx) (m : ℕ) := iteratedDeriv m (t.f i) 0
def C (t : Sheet b) := contact t.f t.u
def J (t : Sheet b) := jac (rows t.X b) t.f t.u

variable (a : Sheet b)

theorem centers : Formula data a X := by
  let T := fun z : Inputs => fun i : Idx => (WithLp.toLp 2 fun k => z (slot (i,Sum.inl k)) : P)
  have ht : ContDiffAt ℝ ω T (data a) := by
    apply contDiffAt_pi.mpr
    intro i
    apply contDiffAt_euclidean.mpr
    intro k
    exact (contDiff_apply ℝ (fun _ : Fin 36 => ℝ) (slot (i,Sum.inl k))).contDiffAt
  apply (Formula.input.comp ht).congr
  intro t
  funext i
  ext k
  change data t (slot (i,Sum.inl k)) = _
  simp [data]

theorem input_jet (i : Idx) (m : ℕ) (hm : m ≤ 4) : Formula data a (fun t => t.D i m) := by
  cases m with
  | zero => exact (Formula.const 0).congr fun t => by simp [D,t.zero]
  | succ m =>
    apply (Formula.input.eval (slot (i,Sum.inr ⟨m,by omega⟩))).congr
    intro t
    simp [data,D]

theorem first (i : Idx) : Formula data a (fun t => deriv (t.f i) 0) := by
  simpa [D] using a.input_jet i 1 (by decide)

theorem origin : Formula data a (fun t => t.C 0) := by
  apply Formula.pi
  rintro ⟨i,j⟩
  fin_cases j
  · exact (Formula.const 0).congr fun t => (t.stat.base i).symm
  · apply (Formula.const 0).congr
    intro t
    change 0 = t.f i (t.u i 0)
    rw [t.stat.base,t.zero]
  apply (a.first i).congr
  intro t
  change _ = deriv (t.f i) (t.u i 0)
  rw [t.stat.base]

theorem analytic_rows (b : Axis) :
    ContDiff ℝ ω (uncurry (fun X => rows X b)) := by
  unfold rows point velocity uncurry
  apply contDiff_pi.mpr
  intro i
  apply ContDiff.mul contDiff_const
  apply ContDiff.inner <;> fun_prop

theorem coefficients (n : ℕ) :
    Formula data a (fun t => iteratedFDeriv ℝ n (rows t.X b) (t.C 0)) :=
  (a.centers.pair a.origin).comp (param_jets (analytic_rows b) n).contDiffAt

theorem jacobian : Formula data a J := by
  apply Formula.clm
  intro v
  exact ((a.coefficients 1).multi (v := fun _ _ => v) (fun _ => Formula.const _)).congr
    fun t => iteratedFDeriv_one_apply _

theorem tangents (r : Six) : Formula data a (fun t => tangent t.f r) := by
  apply Formula.pi
  rintro ⟨i,j⟩
  fin_cases j
  · exact Formula.const (r i)
  · exact (a.first i).mul (Formula.const _)
  exact (a.input_jet i 2 (by decide)).mul (Formula.const _)

theorem normals (i : Idx) : Formula data a (fun t => normalCoeff t.X b i) :=
  a.centers.comp (T := fun X => normalCoeff X b i)
    (contDiffAt_const.mul (contDiffAt_const.inner ℝ (by fun_prop)))

theorem normal_ne (i : Idx) : normalCoeff a.X b i ≠ 0 := by
  obtain ⟨c,hc,he⟩ := a.stat.normal
  have h := he (fun _ => 1) i
  rw [rows_slopes a.stat.toRegularSurface a.zero,mul_one,mul_one] at h
  exact h.trans_ne (hc i)

end Sheet
end MinkowskiBilliard.V3.Planar
