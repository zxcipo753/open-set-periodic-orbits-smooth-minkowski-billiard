module

public import MinkowskiBilliardLean.V3.AngularJets

/-! Interpolation of angular jets on a countable open cover of separated triples. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff
namespace MinkowskiBilliard.V3.Planar

theorem Variation.jets {f : P → ℝ} (hf : Variation f) :
    Differentiable ℝ (jetValues f) :=
  differentiable_pi.mpr fun i => differentiable_pi.mpr fun j =>
    (hf.angular.differentiable_iteratedDeriv j.val (by exact_mod_cast WithTop.coe_lt_top j.val)).comp
      (differentiable_apply i)

abbrev Entry := Fin 3 × Fin 13

structure BasisFamily where
  fn : Entry → P → ℝ
  regular : ∀ i, Variation (fn i)

namespace BasisFamily

def coord (p : Entry) : JetList →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj p.2 : (Fin 13 → ℝ) →L[ℝ] ℝ).comp
    (ContinuousLinearMap.proj p.1 : JetList →L[ℝ] (Fin 13 → ℝ))

def matrix (b : BasisFamily) (θ : Fin 3 → ℝ) : JetList →L[ℝ] JetList :=
  ∑ p, (coord p).smulRight (jetValues (b.fn p) θ)

theorem matrix_apply (b : BasisFamily) (θ : Fin 3 → ℝ) (c : JetList) (i j) :
    b.matrix θ c i j = ∑ p, c p.1 p.2 * jetValues (b.fn p) θ i j := by
  simp [matrix,Finset.sum_apply,coord]

theorem matrix_diff (b : BasisFamily) : Differentiable ℝ b.matrix := by
  unfold matrix
  exact Differentiable.fun_sum fun p _ =>
    ((ContinuousLinearMap.smulRightL ℝ JetList JetList (coord p)).differentiable).comp
      (b.regular p).jets

def patch (b : BasisFamily) := {θ | (b.matrix θ).IsInvertible}

theorem patch_open (b : BasisFamily) : IsOpen b.patch :=
  isOpen_iff_mem_nhds.mpr fun _ h =>
    b.matrix_diff.continuous.continuousAt.eventually
      (ContinuousLinearMap.IsInvertible.eventually_nhds h)

theorem exists_basis {θ : Fin 3 → ℝ} (h : Separate θ) :
    ∃ b : BasisFamily, θ ∈ b.patch := by
  choose f hf hj using basis_power h
  let b : BasisFamily := ⟨fun p => f p.1 p.2,fun p => hf p.1 p.2⟩
  refine ⟨b,Caps.invertible _ rfl fun c hc => ?_⟩
  funext i j
  have he := congrFun (congrFun hc i) j
  rw [matrix_apply,Finset.sum_eq_single (i,j)] at he
  · have hn : (j.val.factorial : ℝ) ≠ 0 := by positivity
    simpa [b,hj,hn] using he
  · rintro ⟨k,l⟩ _ hne
    have hh : ¬ (k = i ∧ l = j) := fun h' => hne (Prod.ext h'.1 h'.2)
    simp [b,hj,hh]
  · simp

theorem countable_cover :
    ∃ b : ℕ → BasisFamily, ∀ θ, Separate θ → ∃ n, θ ∈ (b n).patch := by
  let : Nonempty BasisFamily :=
    ⟨⟨fun _ _ => 0,fun _ => ⟨fun _ _ => (mul_zero _).symm,fun _ _ => contDiffAt_const⟩⟩⟩
  have hl : IsLindelof {θ | Separate θ} := isLindelof_iff_lindelofSpace.mpr inferInstance
  obtain ⟨b,hb⟩ := hl.indexed_countable_subcover patch patch_open
    (fun _ h => mem_iUnion.mpr (exists_basis h))
  exact ⟨b,fun _ h => mem_iUnion.mp (hb h)⟩

end BasisFamily
end MinkowskiBilliard.V3.Planar
