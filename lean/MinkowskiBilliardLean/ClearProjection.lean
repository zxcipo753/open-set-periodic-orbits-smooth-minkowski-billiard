module

public import MinkowskiBilliardLean.ContactShear

/-! A generic parallel projection separates every vertex from the rest of a finite polygon in dimension at least three. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff
namespace MinkowskiBilliard

namespace Shear

variable {d : ℕ} {w q : V d} {g : V d → ℝ}

theorem avoid_subspaces {I : Type} [Finite I] [Nonempty I]
    (M : I → Submodule ℝ (V d)) (h : ∀ i, M i ≠ ⊤) :
    ∃ w : V d, ‖w‖ = 1 ∧ ∀ i, w ∉ M i := by
  have hd (i : I) : Dense (M i : Set (V d))ᶜ := by
    rw [dense_iff_closure_eq,closure_compl]
    have he : interior (M i : Set (V d)) = ∅ :=
      eq_empty_of_forall_notMem fun v hv => h i ((M i).eq_top_of_nonempty_interior' ⟨v,hv⟩)
    rw [he,compl_empty]
  obtain ⟨v,hv⟩ := (dense_iInter_of_isOpen
    (fun i => (M i).closed_of_finiteDimensional.isOpen_compl) hd).nonempty
  have hn (i : I) : v ∉ M i := mem_iInter.mp hv i
  obtain ⟨i⟩ := ‹Nonempty I›
  have he : v ≠ 0 := by intro e; exact hn i (e.symm ▸ (M i).zero_mem)
  have hp := (norm_pos_iff.mpr he).ne'
  refine ⟨‖v‖⁻¹ • v,?_,fun j h' => hn j (((M j).smul_mem_iff (inv_ne_zero hp)).mp h')⟩
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),inv_mul_cancel₀ hp]

theorem span_pair_proper (hd : 3 ≤ d) (a b : V d) : Submodule.span ℝ ({a,b} : Set (V d)) ≠ ⊤ := by
  have ht := finrank_span_le_ncard (R := ℝ) ({a,b} : Set (V d)) (by simp)
  intro he
  rw [he,finrank_top,finrank_euclideanSpace_fin] at ht
  by_cases ha : a = b
  · simp [ha] at ht; omega
  · rw [Set.ncard_pair ha] at ht; omega

variable {I : Type}

def skeleton (σ : Equiv.Perm I) (Q : I → V d) := ⋃ i, segment ℝ (Q i) (Q (σ i))

theorem skeleton_compact [Finite I] (σ : Equiv.Perm I) (Q : I → V d) : IsCompact (skeleton σ Q) := by
  apply isCompact_iUnion
  intro i
  rw [segment_eq_image']
  exact isCompact_Icc.image (by fun_prop)

theorem vertex_mem (σ : Equiv.Perm I) (Q : I → V d) (i : I) : Q i ∈ skeleton σ Q :=
  mem_iUnion.mpr ⟨i,left_mem_segment ℝ _ _⟩

theorem projection [Finite I] [Nonempty I] (hd : 3 ≤ d) (σ : Equiv.Perm I) (Q : I → V d)
    (L : I → V d →L[ℝ] ℝ) (hn : ∀ i, L i ≠ 0) :
    ∃ w : V d, ‖w‖ = 1 ∧ (∀ i, L i w ≠ 0) ∧
      ∀ i x, x ∈ skeleton σ Q → base w x = base w (Q i) → x = Q i := by
  let M : I ⊕ (I × I) → Submodule ℝ (V d)
    | .inl i => LinearMap.ker (L i).toLinearMap
    | .inr (i,j) => Submodule.span ℝ {Q j - Q i, Q (σ j) - Q j}
  have hm (k) : M k ≠ ⊤ := by
    rcases k with i|⟨i,j⟩
    · intro h
      have he : (L i).toLinearMap = 0 := LinearMap.ker_eq_top.mp h
      exact hn i (ContinuousLinearMap.ext fun x => DFunLike.congr_fun he x)
    · exact span_pair_proper hd _ _
  obtain ⟨w,hw,h⟩ := avoid_subspaces M hm
  refine ⟨w,hw,fun i hi => h (.inl i) hi,?_⟩
  intro i x hx he
  obtain ⟨j,hj⟩ := mem_iUnion.mp hx
  rw [segment_eq_image'] at hj
  obtain ⟨t,_,ht⟩ := hj
  let u := height w x - height w (Q i)
  have hu : u • w = x - Q i := by
    rw [base_apply,base_apply] at he
    unfold u
    rw [sub_smul]
    calc
      _ = (x - height w x • w) - (Q i - height w (Q i) • w) +
            (height w x • w - height w (Q i) • w) := by rw [he,sub_self,zero_add]
      _ = _ := by module
  by_cases hz : u = 0
  · rw [hz,zero_smul] at hu
    exact sub_eq_zero.mp hu.symm
  exfalso
  apply h (.inr (i,j))
  apply ((M (.inr (i,j))).smul_mem_iff hz).mp
  rw [hu]
  apply Submodule.mem_span_pair.mpr
  dsimp only at ht
  exact ⟨1,t,by rw [one_smul,← ht]; module⟩

end Shear
end MinkowskiBilliard
