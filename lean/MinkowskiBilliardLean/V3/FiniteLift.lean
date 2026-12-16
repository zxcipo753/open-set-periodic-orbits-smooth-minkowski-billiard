module

public import MinkowskiBilliardLean.V3.PolynomialLift

/-! Simultaneous specialization of finitely many algebraic coordinates. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff
namespace MinkowskiBilliard.V3.Chord
open MvPolynomial

variable {α σ ι : Type} {U : Set α} {Z : α → σ → ℂ} {x : σ → ℂ}

theorem Specializes.substitute {τ : Type} (h : Specializes U Z x)
    {W : α → τ → ℂ} {y : τ → ℂ} (T : τ → MvPolynomial σ ℂ)
    (hw : ∀ s ∈ U, ∀ i, eval (Z s) (T i) = W s i)
    (hy : ∀ i, eval x (T i) = y i) : Specializes U W y := by
  intro p hp
  have he := h (aeval T p) (fun s hs => by
    rw [substitute_eval,funext (hw s hs)]
    exact hp s hs)
  rwa [substitute_eval,funext hy] at he

def unpack (p : MvPolynomial (Option σ) ℂ) : Over σ := optionEquivLeft ℂ σ p

theorem unpack_eval (p : MvPolynomial (Option σ) ℂ) (x : σ → ℂ) (b : ℂ) :
    ((unpack p).map (eval x)).eval b = eval (Option.elim · b x) p := by
  rw [unpack,← optionEquivLeft_elim_eval]

theorem Specializes.adjoin_one (h : Specializes U Z x) {w : α → ℂ} {f : Over σ}
    (hf : ∀ s ∈ U, (f.map (eval (Z s))).eval (w s) = 0)
    (hn : eval x f.leadingCoeff ≠ 0) :
    ∃ b : ℂ, (f.map (eval x)).eval b = 0 ∧
      Specializes U (fun s i => Option.elim i (w s) (Z s)) (Option.elim · b x) := by
  obtain ⟨b,hb⟩ := h.lift hf hn
  refine ⟨b,hb _ hf,fun p hp => ?_⟩
  rw [← unpack_eval]
  apply hb
  intro s hs
  rw [unpack_eval]
  exact hp s hs

theorem extend_over (f : Over σ) (ι : Type) (x : σ → ℂ) (y : ι → ℂ) :
    (f.map (rename (Sum.inl : σ → σ ⊕ ι)).toRingHom).map (eval (Sum.elim x y)) =
      f.map (eval x) := by
  ext1 n
  simp only [Polynomial.coeff_map,AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,eval_rename]
  rfl

theorem Specializes.adjoin_many [Finite ι] (h : Specializes U Z x)
    {W : α → ι → ℂ} {f : ι → Over σ}
    (hf : ∀ i, ∀ s ∈ U, ((f i).map (eval (Z s))).eval (W s i) = 0)
    (hn : ∀ i, eval x (f i).leadingCoeff ≠ 0) :
    ∃ b : ι → ℂ, (∀ i, ((f i).map (eval x)).eval (b i) = 0) ∧
      Specializes U (fun s => Sum.elim (Z s) (W s)) (Sum.elim x b) := by
  classical
  let R := fun (I : Set ι) (s : α) j => if j ∈ I then W s j else 0
  suffices ∀ I : Set ι, I.Finite → ∃ b : ι → ℂ,
      (∀ i ∈ I, ((f i).map (eval x)).eval (b i) = 0) ∧
      Specializes U (fun s => Sum.elim (Z s) (R I s)) (Sum.elim x b) by
    simpa [R] using this univ (finite_univ)
  intro I hi
  induction I,hi using Set.Finite.induction_on with
  | empty =>
    refine ⟨0,by simp,h.substitute (Sum.elim X (fun _ => 0)) ?_ ?_⟩
    · rintro s _ (j|j) <;> simp [R]
    rintro (j|j) <;> simp
  | @insert i I hi _ ih =>
    obtain ⟨b,hb,hs⟩ := ih
    let F := (f i).map (rename (Sum.inl : σ → σ ⊕ ι)).toRingHom
    have ht : ∀ s ∈ U, (F.map (eval (Sum.elim (Z s) (R I s)))).eval (W s i) = 0 := by
      intro s hu
      rw [show F = _ from rfl,extend_over]
      exact hf i _ hu
    have hd : F.natDegree = (f i).natDegree :=
      Polynomial.natDegree_map_eq_of_injective
        (rename_injective _ (Sum.inl_injective (β := ι))) _
    have hm : eval (Sum.elim x b) F.leadingCoeff ≠ 0 := by
      rw [Polynomial.leadingCoeff,hd,← Polynomial.coeff_map]
      unfold F
      rw [extend_over,Polynomial.coeff_map]
      exact hn i
    obtain ⟨c,hc,hk⟩ := hs.adjoin_one (w := fun s => W s i) ht hm
    unfold F at hc
    rw [extend_over] at hc
    let T : σ ⊕ ι → MvPolynomial (Option (σ ⊕ ι)) ℂ :=
      Sum.elim (fun j => X (some (.inl j))) (fun j =>
        if j = i then X none else X (some (.inr j)))
    refine ⟨update b i c,?_,hk.substitute T ?_ ?_⟩
    · intro j hj
      by_cases e : j = i
      · simpa [e] using hc
      rw [update_of_ne e]
      exact hb j ((mem_insert_iff.mp hj).resolve_left e)
    · rintro s _ (j|j)
      · simp [T]
      by_cases e : j = i <;> simp [T,e,R]
    rintro (j|j)
    · simp [T]
    by_cases e : j = i <;> simp [T,e]

end MinkowskiBilliard.V3.Chord
