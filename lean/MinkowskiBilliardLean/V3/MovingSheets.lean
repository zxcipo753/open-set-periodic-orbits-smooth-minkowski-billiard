module

public import Mathlib.Analysis.Calculus.Deriv.Prod
public import MinkowskiBilliardLean.V3.AnalyticODE
public import MinkowskiBilliardLean.V3.SheetReconstruction

/-! The local analytic vector field for moving the six fourth jets along a line. -/

@[expose] public section
noncomputable section
open Filter Topology Function
open scoped ContDiff
namespace MinkowskiBilliard.V3.Planar

def recenter (g : ℝ → ℝ) (x : ℝ) (t : ℝ) := -g x + g (x + t)

theorem recenter_jet (g : ℝ → ℝ) (x : ℝ) (m : ℕ) :
    iteratedDeriv (m+1) (recenter g x) 0 = iteratedDeriv (m+1) g x := by
  unfold recenter
  rw [iteratedDeriv_const_add (by omega),iteratedDeriv_comp_const_add]
  simp

theorem jet_smooth {g : ℝ → ℝ} {x : ℝ} (hg : ContDiffAt ℝ ∞ g x) (m : ℕ) :
    ContDiffAt ℝ ∞ (iteratedDeriv m g) x := by
  induction m with
  | zero => simpa using hg
  | succ m ih =>
    rw [iteratedDeriv_succ]
    exact (ih.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const

namespace Sheet
variable {b : Axis}

def motion (v : P) (a : Sheet b) : Inputs := fun j =>
  let i := (slot.symm j).1
  let r := rate a.u i v
  Sum.elim (fun k => (r • dir b a.f i) k)
    (fun k => iteratedDeriv (k.val+1+1) (a.f i) 0 * r) (slot.symm j).2

theorem field (a : Sheet b) (v : P) : Formula data a (motion v) := by
  apply Formula.pi
  intro j
  obtain ⟨⟨i,k⟩,rfl⟩ := slot.surjective j
  have hr := a.initial.speed (by decide) i v
  simp only [motion,Equiv.symm_apply_apply]
  cases k with
  | inl k =>
    have hd : Formula data a (fun t => dir b t.f i) :=
      (Formula.const _).add ((a.first i).smul (Formula.const _))
    exact (hr.smul hd).comp (T := (EuclideanSpace.proj k : P →L[ℝ] ℝ))
      (ContinuousLinearMap.contDiff _).contDiffAt
  | inr k => exact (a.analytic_jet i _).mul hr

def track (X : Idx → P) (b : Axis) (f : Arcs) (r : Idx → ℝ → ℝ) (t : ℝ) : Inputs :=
  fun j =>
    let i := (slot.symm j).1
    Sum.elim (fun k => arc (X i) (b i) (f i) (r i t) k)
      (fun k => iteratedDeriv (k.val+1) (f i) (r i t)) (slot.symm j).2

variable {X : Idx → P} {f : Arcs} {r : Idx → ℝ → ℝ} {v : P} {t : ℝ}

structure Moving (X : Idx → P) (f : Arcs) (r : Idx → ℝ → ℝ)
    (v : P) (t : ℝ) (a : Sheet b) : Prop where
  center : ∀ i, a.X i = arc (X i) (b i) (f i) (r i t)
  graph : ∀ i, a.f i = recenter (f i) (r i t)
  smooth : ∀ i, ContDiffAt ℝ ∞ (f i) (r i t)
  speed : ∀ i, HasDerivAt (r i) (rate a.u i v) t

variable {a : Sheet b}

theorem Moving.value (h : Moving X f r v t a) : a.data = track X b f r t := by
  funext j
  obtain ⟨⟨i,k⟩,rfl⟩ := slot.surjective j
  cases k <;> simp [track,data,h.center,h.graph,recenter_jet]

theorem Moving.derivative (h : Moving X f r v t a) :
    HasDerivAt (track X b f r) (motion v a) t := by
  apply hasDerivAt_pi.mpr
  intro j
  obtain ⟨⟨i,k⟩,rfl⟩ := slot.surjective j
  simp only [motion,track,Equiv.symm_apply_apply]
  cases k with
  | inl k =>
    have he : deriv (a.f i) 0 = deriv (f i) (r i t) := by
      rw [h.graph]
      simpa using recenter_jet (f i) (r i t) 0
    simp only [Sum.elim_inl,dir,he]
    exact (EuclideanSpace.proj k : P →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t
      ((arc_deriv (X i) (b i) (h.smooth i)).scomp t (h.speed i))
  | inr k =>
    simp only [Sum.elim_inr,h.graph,recenter_jet,iteratedDeriv_succ (n := k.val+1)]
    exact ((jet_smooth (h.smooth i) (k.val+1)).differentiableAt (by simp)).hasDerivAt.comp t
      (h.speed i)

theorem analytic_track (h : ∀ᶠ t in 𝓝 0, ∃ a : Sheet b, Moving X f r v t a) :
    AnalyticAt ℝ (track X b f r) 0 := by
  obtain ⟨a,ha⟩ := h.self_of_nhds
  obtain ⟨K,hK,he⟩ := a.field v
  rw [ha.value] at hK he
  apply AnalyticODE.solution hK.analyticAt
  filter_upwards [h,ha.derivative.continuousAt.eventually he] with t ht he'
  obtain ⟨q,hq⟩ := ht
  rw [he' q hq.value]
  exact hq.derivative

theorem analytic_graph (h : ∀ᶠ t in 𝓝 0, ∃ a : Sheet b, Moving X f r v t a)
    (i : Idx) (hr : r i 0 = 0) (hn : deriv (r i) 0 ≠ 0) : AnalyticAt ℝ (f i) 0 := by
  have ha := analytic_track h
  have hp (k : Fin 2) : AnalyticAt ℝ
      (fun t => arc (X i) (b i) (f i) (r i t) k - X i k) 0 := by
    let L : Inputs →L[ℝ] ℝ := ContinuousLinearMap.proj (slot (i,Sum.inl k))
    apply (((L.analyticAt _).comp ha).sub (analyticAt_const (v := X i k))).congr
    exact Eventually.of_forall fun t => by simp [L,track]
  have hu (k : Bool) : AnalyticAt ℝ
      (fun t => param (X i) k (arc (X i) (b i) (f i) (r i t))) 0 := by
    cases k
    · exact hp 0
    exact hp 1
  have hy : AnalyticAt ℝ (r i) 0 :=
    (hu (b i)).congr (Eventually.of_forall fun _ => (arc_axes _ _ _ _).1)
  have hg : AnalyticAt ℝ (f i ∘ r i) 0 :=
    (hu (!(b i))).congr (Eventually.of_forall fun _ => (arc_axes _ _ _ _).2)
  simpa only [hr] using (analyticAt_comp_iff_of_deriv_ne_zero hy hn).mp hg

end Sheet
end MinkowskiBilliard.V3.Planar
