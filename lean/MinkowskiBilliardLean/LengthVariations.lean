module

public import MinkowskiBilliardLean.SplitLists

/-! Linear displacement changes at fixed marked totals, including the two-dimensional auxiliary correction. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff
namespace MinkowskiBilliard

namespace Lengths
open Finset

variable {d : ℕ} {I : Type} [Fintype I] [DecidableEq I] {σ : Equiv.Perm I}

variable {B : Type} {A : B → Finset I} {i j : I} {S T : Finset I} {v : I → V d}
  {x y : I → ℝ}


def drift (v : I → V d) (S : Finset I) : (I → ℝ) →ₗ[ℝ] V d where
  toFun x := ∑ k ∈ S, x k • v k
  map_add' x y := by simp only [Pi.add_apply,add_smul,Finset.sum_add_distrib]
  map_smul' t x := by simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,smul_sum,smul_smul]

def total (S : Finset I) : (I → ℝ) →ₗ[ℝ] ℝ where
  toFun x := ∑ k ∈ S, x k
  map_add' x y := by simp only [Pi.add_apply,Finset.sum_add_distrib]
  map_smul' t x := by simp only [Pi.smul_apply,RingHom.id_apply,smul_sum]

def allowed (A : B → Finset I) : Submodule ℝ (I → ℝ) where
  carrier := {x | ∀ b, total (A b) x = 0}
  zero_mem' _ := map_zero _
  add_mem' {x y} hx hy b := by rw [map_add,hx b,hy b,add_zero]
  smul_mem' t x hx b := by rw [map_smul,hx b,smul_zero]

def Within (S : Finset I) (x : I → ℝ) := ∀ k, k ∉ S → x k = 0

def Flexible (v : I → V d) (S : Finset I) : Prop :=
  ∀ w : V d, ∃ x, Within S x ∧ total S x = 0 ∧ drift v S x = w

def Reserve (v : I → V d) (A : B → Finset I) (S : Finset I) : Prop :=
  ∀ w : V d, ∃ x ∈ allowed A, Within S x ∧ drift v Finset.univ x = w

omit [Fintype I] [DecidableEq I] in
theorem Within.mono (hx : Within S x) (hst : S ⊆ T) : Within T x :=
  fun k hk => hx k (mt (@hst k) hk)

omit [DecidableEq I] in
theorem Within.drift (hx : Within S x) (hst : S ⊆ T) :
    drift v T x = drift v Finset.univ x := by
  refine (sum_subset hst ?_).symm.trans (sum_subset (subset_univ S) ?_) <;>
    intro k _ hk <;> rw [hx k hk,zero_smul]

omit [Fintype I] [DecidableEq I] in
theorem Within.allowed (hd : DisjointLists A) {b : B} (hx : Within (A b) x)
    (ht : total (A b) x = 0) : x ∈ allowed A := by
  intro c
  by_cases he : c = b
  · rw [he]; exact ht
  exact Finset.sum_eq_zero fun k hk => hx k (fun hz => he (hd hk hz))

omit [DecidableEq I] in
theorem Flexible.reserve (hd : DisjointLists A) {b : B}
    (hf : Flexible v (A b)) (hb : A b ⊆ S) : Reserve v A S := by
  intro w
  obtain ⟨x,hx,ht,he⟩ := hf w
  exact ⟨x,Within.allowed hd hx ht,hx.mono hb,(hx.drift (Finset.Subset.refl _)).symm.trans he⟩

omit [Fintype I] in
theorem total_single (S : Finset I) (k : I) (a : ℝ) :
    total S (Pi.single k a) = if k ∈ S then a else 0 := by
  simp [total,Pi.single_apply]

omit [Fintype I] in
theorem drift_single (v : I → V d) (S : Finset I) (k : I) (a : ℝ) :
    drift v S (Pi.single k a) = if k ∈ S then a • v k else 0 := by
  simp [drift,Pi.single_apply,ite_smul]

omit [Fintype I] in
theorem aux_allowed (hi : Auxiliary A i) (a : ℝ) : Pi.single i a ∈ allowed A := by
  intro b
  rw [total_single,ite_eq_right (hi b)]

omit [Fintype I] in
theorem move_one (hd : DisjointLists A) (hf : ∀ b, Flexible v (A b)) (hi : i ∈ S) :
    ∃ x ∈ allowed A, drift v S x = v i := by
  by_cases ha : Auxiliary A i
  · exact ⟨Pi.single i 1,aux_allowed ha _,by rw [drift_single,ite_eq_left hi,one_smul]⟩
  unfold Auxiliary at ha
  push Not at ha
  obtain ⟨b,hb⟩ := ha
  by_cases hs : A b ⊆ S
  · obtain ⟨x,hx,ht,he⟩ := hf b (v i)
    refine ⟨x,Within.allowed hd hx ht,?_⟩
    have h : drift v (A b) x = drift v S x :=
      sum_subset hs fun k _ hk => by rw [hx k hk,zero_smul]
    exact h.symm.trans he
  obtain ⟨k,hk,hn⟩ := Finset.not_subset.mp hs
  refine ⟨Pi.single i 1 - Pi.single k 1,?_,?_⟩
  · intro c
    have eq : i ∈ A c ↔ k ∈ A c := ⟨fun h => hd hb h ▸ hk,fun h => hd hk h ▸ hb⟩
    simp only [map_sub,total_single,eq,sub_self]
  · rw [map_sub,drift_single,drift_single,ite_eq_left hi,ite_eq_right hn,sub_zero,one_smul]

theorem reserve_aux (hd : d = 2) (hi : i ∈ S) (hj : j ∈ S)
    (ha : Auxiliary A i) (hb : Auxiliary A j) (hl : LinearIndependent ℝ ![v i,v j]) :
    Reserve v A S := by
  intro w
  have hh := hl.span_eq_top_of_card_eq_finrank (by simp [V,hd])
  have hspan : w ∈ Submodule.span ℝ {v i,v j} := by
    have ee : Set.range ![v i,v j] = {v i,v j} := by
      ext u
      simp [or_comm]
    rw [← ee,hh]; exact Submodule.mem_top
  obtain ⟨a,b,he⟩ := Submodule.mem_span_pair.mp hspan
  refine ⟨Pi.single i a + Pi.single j b,(allowed A).add_mem (aux_allowed ha a) (aux_allowed hb b),?_,?_⟩
  · intro k hk
    simp [show k ≠ i from fun h => hk (h ▸ hi),show k ≠ j from fun h => hk (h ▸ hj)]
  · rw [map_add,drift_single,drift_single,ite_eq_left (Finset.mem_univ _),ite_eq_left (Finset.mem_univ _),he]

end Lengths
end MinkowskiBilliard
