module

public import MinkowskiBilliardLean.ProperIncidences

/-! Simultaneous avoidance of finitely many forbidden incidence subspaces, with arbitrary strict constraints. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff
namespace MinkowskiBilliard

namespace Lengths
open Finset

variable {d : ℕ} {I : Type} [Fintype I] [DecidableEq I] {σ : Equiv.Perm I}

theorem avoid {E R : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Fintype R] (H : Submodule ℝ E) (K : R → Submodule ℝ E)
    (hp : ∀ r, ∃ z ∈ H, z ∉ K r) {U : Set E} {x : E} (hop : IsOpen U) (hx : x ∈ U) :
    ∃ y ∈ U, y - x ∈ H ∧ ∀ r, y ∉ K r := by
  classical
  have aux (T : Finset R) : ∃ y ∈ U, y - x ∈ H ∧ ∀ r ∈ T, y ∉ K r := by
    induction T using Finset.induction_on with
    | empty => exact ⟨x,hx,by simp,by simp⟩
    | @insert r T _ ih =>
      obtain ⟨y,hy,hh,he⟩ := ih
      by_cases ha : y ∈ K r
      · obtain ⟨z,hz,hn⟩ := hp r
        let f := fun t : ℝ => y + t • z
        have hf : ContinuousAt f 0 := by unfold f; fun_prop
        have h₀ : f 0 = y := by simp [f]
        have hu : ∀ᶠ t in 𝓝 (0:ℝ), f t ∈ U := hf.eventually (hop.mem_nhds (h₀.symm ▸ hy))
        have ht : ∀ᶠ t in 𝓝 (0:ℝ), ∀ k ∈ T, f t ∉ K k := by
          apply eventually_all.mpr
          intro k
          by_cases hk : k ∈ T
          · refine Eventually.mono ?_ (fun _ h _ => h)
            exact hf.eventually ((K k).closed_of_finiteDimensional.isOpen_compl.mem_nhds
              (show f 0 ∉ K k by rw [h₀]; exact he k hk))
          exact Eventually.of_forall fun _ e => False.elim (hk e)
        obtain ⟨t,⟨hu',ht'⟩,ht₀⟩ :=
          (((hu.and ht).filter_mono nhdsWithin_le_nhds).and
            (self_mem_nhdsWithin (s := Set.Ioi (0:ℝ)) (a := 0))).exists
        refine ⟨f t,hu',?_,?_⟩
        · rw [show f t - x = (y-x)+t • z by unfold f; abel]
          exact H.add_mem hh (H.smul_mem t hz)
        · rw [Finset.forall_mem_insert]
          refine ⟨?_,ht'⟩
          intro hm
          exact hn (((K r).smul_mem_iff (ne_of_gt ht₀)).mp (((K r).add_mem_iff_right ha).mp hm))
      exact ⟨y,hy,hh,by rw [Finset.forall_mem_insert]; exact ⟨ha,he⟩⟩
  obtain ⟨y,hy,hh,he⟩ := aux Finset.univ
  exact ⟨y,hy,hh,fun r => he r (Finset.mem_univ r)⟩

variable {B : Type} {A : B → Finset I} {i j : I} {S T : Finset I} {v : I → V d}
  {x y : I → ℝ}


def Clear (σ : Equiv.Perm I) (v Q : I → V d) : Prop :=
  ∀ i j, i ≠ j → i ≠ σ j → Q i - Q j ∉ Submodule.span ℝ {v j}

structure Reference (σ : Equiv.Perm I) (v Q : I → V d) (x : I → ℝ) : Prop where
  pos : ∀ i, 0 < x i
  chord : ∀ i, Q (σ i) - Q i = x i • v i
  clear : Clear σ v Q

variable [Fintype B] [Nonempty I]

theorem Lists.adjust (h : Lists σ v A) (hz : drift v Finset.univ x = 0)
    (hp : ∀ i, 0 < x i) {U : Set (I → ℝ)} (ho : IsOpen U) (hu : x ∈ U) :
    ∃ y ∈ U, (∀ b, total (A b) y = total (A b) x) ∧
      ∃ Q, Reference σ v Q y := by
  let R := {r : I × I // r.1 ≠ r.2 ∧ r.1 ≠ σ r.2}
  choose T hs he using fun r : R => h.cycle.cut (d := d) r.property.1
  let W : Set (I → ℝ) := {u | ∀ i, 0 < u i}
  have hw : IsOpen W := by
    rw [show W = ⋂ i, {u : I → ℝ | 0 < u i} by ext; simp [W]]
    exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (continuous_apply i)
  obtain ⟨y,⟨hy,hpos⟩,hh,hfree⟩ := avoid (changes A v) (fun r : R => bad v r.val.2 (T r))
    (fun r => h.proper (hs r) r.property.2) (ho.inter hw) (show x ∈ U ∩ W from ⟨hu,hp⟩)
  have hy' : drift v Finset.univ (y-x) = 0 := hh.2
  rw [map_sub,hz,sub_zero] at hy'
  obtain ⟨Q,hQ⟩ := h.cycle.primitive (Classical.arbitrary I) (fun i => y i • v i) hy'
  refine ⟨y,hy,fun b => sub_eq_zero.mp ?_,Q,hpos,hQ,?_⟩
  · rw [← map_sub]
    exact hh.1 b
  · intro i j hij hn
    let r : R := ⟨(i,j),hij,hn⟩
    have e : drift v (T r) y = Q i - Q j := by
      simpa only [hQ] using! he r Q
    rw [← e]
    exact hfree r

end Lengths
end MinkowskiBilliard
