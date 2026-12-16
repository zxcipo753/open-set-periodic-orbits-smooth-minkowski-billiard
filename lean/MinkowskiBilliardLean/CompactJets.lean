module

public import MinkowskiBilliardLean.FamilyMomentum

/-! Uniform control of every fixed finite list of native iterated Fréchet derivatives on compact sets. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff
namespace MinkowskiBilliard

namespace Circular

open Real


section Tube

variable {A B : Type} [TopologicalSpace A] [TopologicalSpace B] {a : A} {K : Set B}
  {R : A × B → Prop}

theorem compact_uniform (hk : IsCompact K)
    (h : ∀ b ∈ K, ∀ᶠ z in 𝓝 (a,b), R z) :
    ∀ᶠ p in 𝓝 a, ∀ b ∈ K, R (p,b) := by
  let S := {z | R z}
  have he : ({a} : Set A) ×ˢ K ⊆ interior S := by
    rintro ⟨x,y⟩ ⟨rfl : x = a,hy⟩
    exact mem_interior_iff_mem_nhds.mpr (h y hy)
  obtain ⟨W,T,ho,-,hw,ht,hs⟩ := generalized_tube_lemma isCompact_singleton hk isOpen_interior he
  filter_upwards [ho.mem_nhds (hw (mem_singleton a))] with p hp
  intro y hy
  exact interior_subset (s := S) (hs (show (p,y) ∈ W ×ˢ T from ⟨hp,ht hy⟩))

end Tube

variable {P X Y : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {h : P → X → Y} {z : P × X}

theorem smooth_jets (hs : ContDiffAt ℝ ∞ (uncurry h) z) (k : ℕ) :
    ContDiffAt ℝ ∞ (fun y : P × X => iteratedFDeriv ℝ k (h y.1) y.2) z := by
  induction k with
  | zero => exact (continuousMultilinearCurryFin0 ℝ X Y).symm.toContinuousLinearEquiv.contDiff.contDiffAt.comp _ hs
  | succ k ih =>
    have hd := partial_smooth (h := fun p => iteratedFDeriv ℝ k (h p)) (z := z) ih
    exact (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k+1) => X) Y).symm.toContinuousLinearEquiv.contDiff.contDiffAt.comp _ hd

theorem compact_jets {K : Set X} (hk : IsCompact K) (hs : ∀ x ∈ K, ContDiffAt ℝ ∞ (uncurry h) (0,x))
    (k : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ p in 𝓝 0, ∀ x ∈ K,
      dist (iteratedFDeriv ℝ k (h p) x) (iteratedFDeriv ℝ k (h 0) x) < ε := by
  let R := fun z : P × X =>
    dist (iteratedFDeriv ℝ k (h z.1) z.2) (iteratedFDeriv ℝ k (h 0) z.2) < ε
  apply compact_uniform (a := (0:P)) (R := R) hk
  intro x hx
  have hd := (smooth_jets (hs x hx) k).continuousAt
  have hc : ContinuousAt (fun y : P × X => iteratedFDeriv ℝ k (h 0) y.2) (0,x) :=
    ((slice_diff (hs x hx)).continuousAt_iteratedFDeriv (k := k) (by simp)).comp continuousAt_snd
  exact (hd.dist hc).eventually (gt_mem_nhds (by simpa using he : dist
    (iteratedFDeriv ℝ k (h 0) x) (iteratedFDeriv ℝ k (h 0) x) < ε))

variable {d : ℕ}

def Close (k : ℕ) (ε : ℝ) (g : V d → ℝ) : Prop :=
  ∀ x ∈ Metric.sphere (0:V d) 1, ∀ j ≤ k,
    dist (iteratedFDeriv ℝ j g x) (iteratedFDeriv ℝ j (fun y : V d => ‖y‖) x) < ε

theorem eventually_close {g : P → V d → ℝ} (h₀ : g 0 = fun x => ‖x‖)
    (hs : ∀ x, x ≠ 0 → ContDiffAt ℝ ∞ (uncurry g) (0,x)) (k : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ p in 𝓝 0, Close k ε (g p) := by
  have hh (j : Fin (k+1)) := compact_jets (h := g) (isCompact_sphere (0:V d) 1)
    (fun x hx => hs x (by intro e; simp [e] at hx)) j.val he
  filter_upwards [eventually_all.mpr hh] with p hp
  intro x hx j hj
  rw [← h₀]
  exact hp ⟨j,Nat.lt_succ_of_le hj⟩ x hx

end Circular
end MinkowskiBilliard
