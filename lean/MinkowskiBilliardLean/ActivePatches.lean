module

public import MinkowskiBilliardLean.DualRealization
public import MinkowskiBilliardLean.PatchAssembly

/-! Active tuples, standard basis columns and normal equations for arbitrary labelled dual patches. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff
namespace MinkowskiBilliard

namespace Assembly

variable {d : ℕ} {F : Gauge d} {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

open Caps

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
  {σ : Equiv.Perm I} {label : I × K → J}
  {q : I → (K → ℝ) → V d →L[ℝ] ℝ} {N : I → (K → ℝ) → V d} {u : I → V d}
  {Q : I → (J → ℝ) → V d} {g : I → V d → ℝ} {B : I → Submodule ℝ (V d)}


def select (label : I × K → J) (i : I) : (J → ℝ) →L[ℝ] (K → ℝ) :=
  ContinuousLinearMap.pi (fun k => ContinuousLinearMap.proj (label (i,k)))

def pull (label : I × K → J) (q : I → (K → ℝ) → V d →L[ℝ] ℝ) (i : I) :=
  q i ∘ select label i

def columns (label : I × K → J) (q : I → (K → ℝ) → V d →L[ℝ] ℝ) (i : I) (k : K)
    (a : J → ℝ) := fderiv ℝ (q i) (select label i a) ((Pi.basisFun ℝ K) k)

def directions (label : I × K → J) (N : I → (K → ℝ) → V d) (i : I) :=
  N i ∘ select label i

omit [Fintype I] [Fintype J] [Fintype K] in
theorem select_limit (label : I × K → J) (i : I) :
    Tendsto (select label i) (𝓝 0) (𝓝 0) := by
  simpa only [map_zero] using (select label i).continuous.tendsto 0

omit [Fintype I] in
theorem select_deriv (label : I × K → J) {i : I} {a : J → ℝ}
    (ha : DifferentiableAt ℝ (q i) (select label i a)) (b : J → ℝ) :
    fderiv ℝ (pull label q i) a b = ∑ k, b (label (i,k)) • columns label q i k a := by
  have he := (Pi.basisFun ℝ K).sum_repr (select label i b)
  have hd := ha.hasFDerivAt.comp a (select label i).hasFDerivAt
  rw [pull,hd.fderiv,ContinuousLinearMap.comp_apply,← he,map_sum]
  exact Finset.sum_congr rfl fun k _ => map_smul _ _ _

theorem active_system (label : I × K → J) (h : ∀ i, Dual (u i) (q i))
    (hn : ∀ i, Normal (u i) (q i) (N i)) :
    PatchSystem label (pull label q) (columns label q) (directions label N) := by
  have hs (i : I) := (select_limit label i).eventually (h i).smooth
  have hv (i : I) := (select_limit label i).eventually (hn i).near
  constructor
  · intro i
    have hi : (fderiv ℝ (q i) 0).toLinearMap.ker = ⊥ := by
      apply LinearMap.ker_eq_bot'.mpr
      intro y hy
      change fderiv ℝ (q i) 0 y = 0 at hy
      by_contra he
      have hh := (h i).positive (hn i) he
      rw [hy,zero_apply] at hh
      exact lt_irrefl _ hh
    simp only [columns,map_zero]
    exact (Pi.basisFun ℝ K).linearIndependent.map' _ hi
  · intro i
    exact (((hv i).self_of_nhds.1.of_le (by simp : (1:ℕ∞ω) ≤ ∞)).comp 0
      (select label i).contDiff.contDiffAt)
  · apply eventually_all.mpr
    intro i
    filter_upwards [hs i] with a ha
    refine ⟨(ha.differentiableAt (by simp)).comp a (select label i).differentiableAt,fun k => ?_⟩
    exact ((ha.fderiv_right (by simp : (∞:ℕ∞ω)+1 ≤ ∞)).comp a
      (select label i).contDiff.contDiffAt).clm_apply contDiffAt_const
  · exact (eventually_all.mpr hs).mono fun _ ha i =>
      select_deriv label ((ha i).differentiableAt (by simp))
  · apply eventually_all.mpr
    intro i
    filter_upwards [hv i] with a ha
    intro y
    rw [directions,comp_apply,← ha.2.2]
    refine ⟨fun hh z => ?_,fun hh k => hh _⟩
    rw [← (Pi.basisFun ℝ K).sum_repr z,map_sum,sum_apply]
    exact Finset.sum_eq_zero fun k _ => by rw [map_smul,smul_apply,show
      fderiv ℝ (q i) _ ((Pi.basisFun ℝ K) k) y = 0 from hh k,smul_zero]

omit [Fintype I] [Fintype J] [Fintype K] in
theorem active_retains (label : I × K → J) (hr : ∀ i, momentum F ∘ N i =ᶠ[𝓝 0] q i) :
    Retains F (directions label N) (pull label q) :=
  fun i => (select_limit label i).eventually (hr i)

end Assembly
end MinkowskiBilliard
