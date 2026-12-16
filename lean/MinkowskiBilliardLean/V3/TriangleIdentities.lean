module

public import MinkowskiBilliardLean.V3.PlanarGerms

/-! Schur elimination for jets of stationary triples, the limiting derivative tests,
and the six highest-order terms in the planar signed action. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff
namespace MinkowskiBilliard.V3

section Elimination
variable {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]

/-- Eliminate the third contact variation C from the A and B Hessian rows
with the second contact held fixed. The result holds through the same order
as the two row equations, including when the mixed block varies. -/
theorem schur_jet {x : E} {r : ℕ} {AA AC BA BC C : E → H →L[ℝ] H}
    (haa : ContDiffAt ℝ ∞ AA x) (hac : ContDiffAt ℝ ∞ AC x)
    (hba : ContDiffAt ℝ ∞ BA x) (hbc : ContDiffAt ℝ ∞ BC x)
    (hc : ContDiffAt ℝ ∞ C x) (hi : (BC x).IsInvertible)
    (ha : VanishThrough (fun y => AA y + (AC y).comp (C y)) x r)
    (hb : VanishThrough (fun y => BA y + (BC y).comp (C y)) x r) :
    VanishThrough (fun y => AA y - (AC y).comp ((BC y).inverse.comp (BA y))) x r := by
  have hinv : ContDiffAt ℝ ∞ (fun y => (BC y).inverse) x :=
    hi.contDiffAt_map_inverse.comp x hbc
  have hb' := VanishThrough.bilinear_right (ContinuousLinearMap.compL ℝ H H H)
    (hac.clm_comp hinv) (hba.add (hbc.clm_comp hc)) hb
  have h := ha.sub (haa.add (hac.clm_comp hc))
    ((hac.clm_comp hinv).clm_comp (hba.add (hbc.clm_comp hc))) hb'
  apply h.congr
  filter_upwards [hbc.continuousAt.eventually hi.eventually_nhds] with y hy
  apply ContinuousLinearMap.ext
  intro v
  change AA y v + AC y (C y v) - AC y ((BC y).inverse (BA y v + BC y (C y v))) =
    AA y v - AC y ((BC y).inverse (BA y v))
  rw [map_add, hy.inverse_apply_eq.mpr (rfl : BC y (C y v) = _), map_add]
  abel

end Elimination

namespace Planar

/-- Independence of the six tensor powers for n ≥ 5. To isolate a coefficient
evaluate on a tuple with one slot in each of the other five kernels. -/
theorem six_powers {n : ℕ} (hn : 5 ≤ n) {L : Idx → P →L[ℝ] ℝ}
    (hsep : Pairwise fun i j => ∃ v, L j v = 0 ∧ L i v ≠ 0)
    {a : Idx → ℝ}
    (hz : ∀ v : Fin n → P, ∑ i, a i * ∏ k, L i (v k) = 0) :
    ∀ i, a i = 0 := by
  classical
  intro i
  let J := {j : Idx // j ≠ i}
  have hcard : Fintype.card J ≤ Fintype.card (Fin n) := by
    have hl := Fintype.card_subtype_lt (p := fun j => j ≠ i) (x := i) (by simp)
    change Fintype.card J < Fintype.card Idx at hl
    rw [show Fintype.card Idx = 6 by simp [Idx]] at hl
    rw [Fintype.card_fin]
    omega
  have : Nonempty J := ⟨⟨(i.1, !i.2), by intro e; simpa using congrArg Prod.snd e⟩⟩
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hcard
  choose u hu hv using fun j : J => hsep (Ne.symm j.property)
  let v := fun k => u (invFun e k)
  have h := hz v
  rw [Fintype.sum_eq_single i] at h
  · exact (mul_eq_zero.mp h).resolve_right (Finset.prod_ne_zero_iff.mpr (fun k _ => hv _))
  intro j hj
  let b : J := ⟨j, hj⟩
  have h0 : L j (v (e b)) = 0 := by
    unfold v
    rw [leftInverse_invFun e.injective b]
    exact hu b
  rw [Finset.prod_eq_zero (Finset.mem_univ (e b)) h0, mul_zero]

/-- In the differentiated action, the lower-order terms cancel for equal jets.
The remaining tensor identity determines all six highest graph derivatives. -/
theorem determines_of_action {Good : (Idx → P) → Axis → Arcs → Prop}
    (h : ∀ X b f g, Good X b f → Good X b g → ∀ k ≥ 4, SameJet f g k →
      ∃ (L : Idx → P →L[ℝ] ℝ) (c : Idx → ℝ),
        (Pairwise fun i j => ∃ v, L j v = 0 ∧ L i v ≠ 0) ∧ (∀ i, c i ≠ 0) ∧
        ∀ v : Fin (k+1) → P,
          ∑ i, c i * (iteratedDeriv (k+1) (f i) 0 - iteratedDeriv (k+1) (g i) 0) *
            ∏ j, L i (v j) = 0) : Determines Good := by
  apply determines_of_succ
  intro X b f g hf hg k hk he i
  obtain ⟨L, c, hw, hc, hz⟩ := h X b f g hf hg k hk he
  exact sub_eq_zero.mp ((mul_eq_zero.mp (six_powers (by omega) hw hz i)).resolve_left (hc i))

end Planar
end MinkowskiBilliard.V3
