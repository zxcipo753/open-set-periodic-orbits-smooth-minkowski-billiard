module

public import MinkowskiBilliardLean.AvoidIncidences

/-! Positive lengths within one marked list with a prescribed total, starting from an interior simplex. -/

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


/-- The columns of the augmented simplex span. The barycentric vector
is extended by zero to the other edges. -/
structure Centered (v : I → V d) (S T : Finset I) (x : I → ℝ) : Prop where
  sub : T ⊆ S
  span : Submodule.span ℝ (Set.range (fun k : T => (v k.val,(1:ℝ)))) = ⊤
  supp : Within T x
  pos : ∀ i ∈ T, 0 < x i
  one : total T x = 1
  zero : drift v T x = 0

omit [Fintype I] [DecidableEq I] in
theorem Within.sum (hx : Within S x) (hs : S ⊆ T) :
    total T x = total S x := (Finset.sum_subset hs fun k _ hk => hx k hk).symm

omit [Fintype I] [DecidableEq I] in
theorem Within.push (hx : Within S x) (hs : S ⊆ T) :
    Lengths.drift v T x = Lengths.drift v S x :=
  (Finset.sum_subset hs (f := fun k => x k • v k) (fun k _ hk => by rw [hx k hk,zero_smul])).symm

omit [Fintype I] in
theorem Centered.solve (h : Centered v S T x) (w : V d) (a : ℝ) :
    ∃ y, Within T y ∧ total S y = a ∧ drift v S y = w := by
  have hm : (w,a) ∈ Submodule.span ℝ (Set.range (fun k : T => (v k.val,(1:ℝ)))) := by
    rw [h.span]; exact Submodule.mem_top
  obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hm
  let y := fun i => if hi : i ∈ T then c ⟨i,hi⟩ else 0
  have hy : Within T y := fun i hi => dite_eq_right hi
  refine ⟨y,hy,?_,?_⟩
  · rw [hy.sum h.sub]
    change ∑ k ∈ T, y k = a
    rw [← Finset.sum_attach]
    simpa [y,Prod.snd_sum] using! congrArg Prod.snd hc
  · rw [hy.push h.sub]
    change ∑ k ∈ T, y k • v k = w
    rw [← Finset.sum_attach]
    simpa [y,Prod.fst_sum] using! congrArg Prod.fst hc

omit [Fintype I] in
theorem Centered.flexible (h : Centered v S T x) : Flexible v S := by
  intro w
  obtain ⟨y,hy,ht,he⟩ := h.solve w 0
  exact ⟨y,hy.mono h.sub,ht,he⟩

theorem Centered.positive (h : Centered v S T x) {L : ℝ} (hl : 0 < L) :
    ∃ y, Within S y ∧ total S y = L ∧ drift v S y = 0 ∧
      ∀ i ∈ S, L*x i/2 < y i ∧ 0 < y i := by
  let u : I → ℝ := fun k => if k ∈ S then 1 else 0
  obtain ⟨z,hz,ht,he⟩ := h.solve (drift v S u) (total S u)
  let Y := fun t : ℝ => L • x + t • (u-z)
  have hp : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ i, i ∈ S → L*x i/2 < Y t i ∧ 0 < Y t i := by
    apply eventually_all.mpr
    intro i
    by_cases hs : i ∈ S
    · by_cases hi : i ∈ T
      · have hv := mul_pos hl (h.pos i hi)
        have hc : ContinuousAt (fun t => Y t i) 0 := by unfold Y; fun_prop
        have hy : L*x i/2 < Y 0 i := by simp [Y]; linarith
        filter_upwards [(hc.eventually (lt_mem_nhds hy)).filter_mono nhdsWithin_le_nhds] with t ht'
        exact fun _ => ⟨ht',lt_trans (by linarith) ht'⟩
      filter_upwards [self_mem_nhdsWithin] with t ht'
      have h₀ : 0 < t := ht'
      simp [Y,u,hs,h.supp i hi,hz i hi,h₀]
    exact Eventually.of_forall fun _ h' => False.elim (hs h')
  obtain ⟨t,ht'⟩ := hp.exists
  refine ⟨Y t,?_,?_,?_,ht'⟩
  · intro i hi
    simp [Y,u,hi,h.supp i (mt (@h.sub i) hi),hz i (mt (@h.sub i) hi)]
  · rw [show Y t = L • x + t • (u-z) from rfl,map_add,map_smul,map_smul,map_sub,ht,
      sub_self,smul_zero,add_zero,h.supp.sum h.sub,h.one,smul_eq_mul,mul_one]
  · rw [show Y t = L • x + t • (u-z) from rfl,map_add,map_smul,map_smul,map_sub,he,
      sub_self,smul_zero,add_zero,h.supp.push h.sub,h.zero,smul_zero]

end Lengths
end MinkowskiBilliard
