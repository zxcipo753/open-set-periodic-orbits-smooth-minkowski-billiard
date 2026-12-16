module

public import MinkowskiBilliardLean.V3.SheetRecurrence

/-! Analytic local reconstruction of the six graphs to arbitrary finite order. -/

@[expose] public section
noncomputable section
open Filter Topology Function
open scoped ContDiff
namespace MinkowskiBilliard.V3.Planar.Sheet

variable {b : Axis} {n : ℕ}

def test (t : Sheet b) (V : Idx → Fin (n+1) → P) : Six →L[ℝ] Six :=
  LinearMap.toContinuousLinearMap
    { toFun := fun r i => ∑ j, normalCoeff t.X b j * r j * t.weight (V i) j
      map_add' := by
        intro r s
        funext i
        simp [mul_add,add_mul,Finset.sum_add_distrib]
      map_smul' := by
        intro c r
        funext i
        simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring }

theorem tests (a : Sheet b) (hn : 4 ≤ n) :
    ∃ V : Idx → Fin (n+1) → P, ∀ r, a.test V r = 0 → r = 0 := by
  classical
  have h (i : Idx) : ∃ v : Fin (n+1) → P, a.weight v i ≠ 0 ∧
      ∀ j, j ≠ i → a.weight v j = 0 := by
    let I := {j : Idx // j ≠ i}
    have hi : Fintype.card I ≤ Fintype.card (Fin (n+1)) := by
      have hl := Fintype.card_subtype_lt (p := fun j => j ≠ i) (x := i) (by simp)
      change Fintype.card I < Fintype.card Idx at hl
      rw [show Fintype.card Idx = 6 by simp [Idx]] at hl
      rw [Fintype.card_fin]
      omega
    have : Nonempty I := ⟨⟨(i.1,!i.2),by intro e; simpa using congrArg Prod.snd e⟩⟩
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hi
    choose u hu hv using fun j : I => a.stat.separate (Ne.symm j.property)
    let v := fun k => u (invFun e k)
    refine ⟨v,Finset.prod_ne_zero_iff.mpr (fun _ _ => hv _),?_⟩
    intro j hj
    let l : I := ⟨j,hj⟩
    apply Finset.prod_eq_zero (Finset.mem_univ (e l))
    unfold v
    rw [leftInverse_invFun e.injective l]
    exact hu l
  choose V hV he using h
  refine ⟨V,fun r hr => ?_⟩
  funext i
  have hv : ∑ j, normalCoeff a.X b j * r j * a.weight (V i) j = 0 := congrFun hr i
  rw [Fintype.sum_eq_single i (fun j hj => by rw [he i j hj,mul_zero])] at hv
  exact (mul_eq_zero.mp ((mul_eq_zero.mp hv).resolve_right (hV i))).resolve_left (a.normal_ne i)

theorem initial (a : Sheet b) : Known a 2 := by
  have hd (t : Sheet b) (v : P) : t.J (tangent t.f (fun i => rate t.u i v)) = 0 := by
    have h : fderiv ℝ (rows t.X b ∘ contact t.f t.u) 0 v = 0 := by
      rw [← iteratedFDeriv_one_apply (fun _ => v),t.stat.flat,zero_apply]
    rw [fderiv_comp _ (t.stat.rows.differentiableAt (by simp))
      (t.stat.regular.differentiableAt (by simp)),ContinuousLinearMap.comp_apply,
      contact_deriv t.stat.toRegularSurface] at h
    exact h
  have hs (v : Fin 1 → P) : Formula data a (fun t => t.part v) := by
    apply a.recover_param
    apply (Formula.const 0).congr
    intro t
    rw [show t.part v = fun i => rate t.u i (v 0) from funext fun _ => iteratedFDeriv_one_apply v]
    exact (hd t _).symm
  refine ⟨fun i m hm => a.input_jet i m (by omega),?_,?_⟩
  · intro i m hm v
    interval_cases m
    · apply (Formula.const 0).congr
      intro t
      rw [U,iteratedFDeriv_zero_apply,t.stat.base]
    exact (hs v).eval i
  intro m hm v
  interval_cases m
  · exact a.origin.congr fun _ => (iteratedFDeriv_zero_apply _).symm
  apply Formula.pi
  rintro ⟨i,j⟩
  have hu : Formula data a (fun t => rate t.u i (v 0)) :=
    ((hs v).eval i).congr fun _ => iteratedFDeriv_one_apply _
  simp_rw [iteratedFDeriv_one_apply,C,fun t : Sheet b => contact_deriv t.stat.toRegularSurface]
  fin_cases j
  · exact hu
  · exact (a.first i).mul hu
  exact (a.input_jet i 2 (by decide)).mul hu

namespace Known
variable {a : Sheet b} (h : Known a n)
include h

theorem recover_graph (hn : 1 < n) :
    Formula data a (fun t => fun i => t.D i (n+1)) := by
  by_cases h4 : n < 4
  · exact Formula.pi fun i => a.input_jet i _ h4
  obtain ⟨V,hV⟩ := a.tests (le_of_not_gt h4)
  have ht : Formula data a (fun t => t.test V) := by
    apply Formula.clm
    intro r
    apply Formula.pi
    intro i
    change Formula _ _ (fun t : Sheet b => ∑ j, normalCoeff t.X b j * r j * t.weight (V i) j)
    apply Formula.sum
    intro j
    exact ((a.normals j).mul (Formula.const _)).mul (h.weights hn _ j)
  apply Formula.solve ht hV
  apply Formula.pi
  intro i
  let v := fun j : Fin n => V i j.succ
  have hr : Formula data a (fun t => ∑ j, rate t.u j (V i 0) * t.J (t.principal v) j) :=
    Formula.sum fun j => (h.speed hn j _).mul ((h.leading hn v).eval j)
  apply hr.congr
  intro t
  change _ = ∑ j, normalCoeff t.X b j * t.D j (n+1) * t.weight (V i) j
  have hk := t.stat.kernel (t.part v) (V i 0)
  simp only [principal,map_add,Pi.add_apply,mul_add,Finset.sum_add_distrib]
  rw [show ∑ j, rate t.u j (V i 0) * t.J (tangent t.f (t.part v)) j = 0 from hk,zero_add]
  apply Finset.sum_congr rfl
  intro j _
  rw [J,rows_slopes t.stat.toRegularSurface t.zero,top,weight,weight,Fin.prod_univ_succ (n := n)]
  unfold v
  ring

theorem next (hn : 1 < n) : Known a (n+1) := by
  have ht (v : Fin n → P) : Formula data a (fun t => slopes (t.top v)) := by
    apply Formula.pi
    rintro ⟨i,j⟩
    fin_cases j
    · exact Formula.const 0
    · exact Formula.const 0
    exact ((h.recover_graph hn).eval i).mul (h.weights hn v i)
  have hu (v : Fin n → P) : Formula data a (fun t => t.part v) := by
    apply a.recover_param
    apply ((h.leading hn v).sub (a.jacobian.applyL (ht v))).congr
    intro t
    rw [principal,map_add,add_sub_cancel_right]
  constructor
  · intro i m hm
    rcases hm.eq_or_lt with rfl|hl
    · exact (h.recover_graph hn).eval i
    exact h.graph i m (Nat.le_of_lt_succ hl)
  · intro i m hm v
    rcases (Nat.le_of_lt_succ hm).eq_or_lt with rfl|hl
    · exact (hu v).eval i
    exact h.param i m hl v
  intro m hm v
  rcases (Nat.le_of_lt_succ hm).eq_or_lt with rfl|hl
  · have hf : Formula data a (fun t => tangent t.f (t.part v)) := by
      apply Formula.pi
      rintro ⟨i,j⟩
      fin_cases j
      · exact (hu v).eval i
      · exact (a.first i).mul ((hu v).eval i)
      exact (a.input_jet i 2 (by decide)).mul ((hu v).eval i)
    exact ((h.lower_terms hn v).add (hf.add (ht v))).congr fun _ => sub_add_cancel _ _
  exact h.contacts m hl v

end Known

theorem reconstruct (a : Sheet b) (n : ℕ) : Known a (n+2) := by
  induction n with
  | zero => exact a.initial
  | succ n ih => exact ih.next (by omega)

theorem analytic_jet (a : Sheet b) (i : Idx) (n : ℕ) :
    Formula data a (fun t => iteratedDeriv n (t.f i) 0) :=
  (a.reconstruct n).graph i n (by omega)

end MinkowskiBilliard.V3.Planar.Sheet
