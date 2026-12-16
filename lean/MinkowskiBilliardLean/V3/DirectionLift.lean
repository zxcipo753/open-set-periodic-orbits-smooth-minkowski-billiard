module

public import MinkowskiBilliardLean.V3.DirectionRelations

/-! Specialization of parameters over a fixed direction, using a single exceptional polynomial independent of the source. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff
namespace MinkowskiBilliard.V3.Chord
open MvPolynomial

variable {d : ℕ} {α σ τ ι : Type} {U : Set α} {Z : α → σ → ℂ} {x : σ → ℂ}

theorem Specializes.rational (h : Specializes U Z x)
    {S : Set (σ → ℂ)} (hs : MapsTo Z U S) (hx : x ∈ S)
    {W : (σ → ℂ) → τ → ℂ} (hw : ∀ j, QuotientOn S id (fun z => W z j)) :
    Specializes U (fun s => W (Z s)) (W x) := by
  intro p hp
  obtain ⟨a,b,he⟩ := quotient_eval (w := W) hw p
  dsimp only [id_eq] at he
  rw [(he x hx).2,h a,zero_div]
  intro s hu
  exact (div_eq_zero_iff.mp (((he _ (hs hu)).2).symm.trans (hp s hu))).resolve_right
    (he _ (hs hu)).1

def diff (z : Vars d → ℂ) (j : Fin d) := z (false,j) - z (true,j)

theorem Specializes.with_direction {Z : α → Vars d → ℂ} {x : Vars d → ℂ}
    (h : Specializes U Z x) {i : Fin d} (hi : ∀ s ∈ U, diff (Z s) i ≠ 0)
    (hx : diff x i ≠ 0) :
    Specializes U (fun s => Sum.elim (Z s) (normalize i (diff (Z s))))
      (Sum.elim x (normalize i (diff x))) := by
  refine h.rational (S := {z | diff z i ≠ 0}) (fun _ hs => hi _ hs) hx
    (W := fun z => Sum.elim z (normalize i (diff z))) ?_
  rintro (j|j)
  · exact ⟨X j,1,fun _ _ => by simp⟩
  exact ⟨X (false,j.val) - X (true,j.val),X (false,i) - X (true,i),fun z hz => by
    simpa [normalize,diff] using (show diff z i ≠ 0 from hz)⟩

theorem specialize_over (f : Over τ) (x : σ → ℂ) (y : τ → ℂ) :
    (f.map (rename (Sum.inr : τ → σ ⊕ τ)).toRingHom).map (eval (Sum.elim x y)) =
      f.map (eval y) := by
  ext1 n
  simp only [Polynomial.coeff_map,AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,eval_rename]
  rfl

def choices (f : ι → Over τ) (y : τ → ℂ) :=
  {b : ι → ℂ | ∀ i, ((f i).map (eval y)).eval (b i) = 0}

theorem choices_finite [Finite ι] {f : ι → Over τ} {y : τ → ℂ}
    (hn : ∀ i, eval y (f i).leadingCoeff ≠ 0) : (choices f y).Finite := by
  classical
  let A := fun i => (((f i).map (eval y)).roots.toFinset : Set ℂ)
  refine (Set.Finite.pi' (fun i => (show (A i).Finite from Finset.finite_toSet _))).subset ?_
  intro b hb i
  have he : (f i).map (eval y) ≠ 0 := by
    intro e
    apply hn i
    rw [Polynomial.leadingCoeff,← Polynomial.coeff_map,e,Polynomial.coeff_zero]
  exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots he).mpr (hb i))

theorem Specializes.direction_lift [Finite ι]
    {D : α → τ → ℂ} {y : τ → ℂ}
    (hz : Specializes U (fun s => Sum.elim (Z s) (D s)) (Sum.elim x y))
    {W : α → ι → ℂ} {f : ι → Over τ}
    (hf : ∀ i, ∀ s ∈ U, ((f i).map (eval (D s))).eval (W s i) = 0)
    (hn : ∀ i, eval y (f i).leadingCoeff ≠ 0) :
    ∃ b ∈ choices f y, Specializes U (fun s => Sum.elim (Z s) (W s)) (Sum.elim x b) := by
  let F := fun i => (f i).map (rename (Sum.inr : τ → σ ⊕ τ)).toRingHom
  have ht (i) (s) (hs : s ∈ U) :
      ((F i).map (eval (Sum.elim (Z s) (D s)))).eval (W s i) = 0 := by
    unfold F
    rw [specialize_over]
    exact hf i s hs
  have hm (i) : eval (Sum.elim x y) (F i).leadingCoeff ≠ 0 := by
    have hd : (F i).natDegree = (f i).natDegree :=
      Polynomial.natDegree_map_eq_of_injective
        (rename_injective _ (Sum.inr_injective (α := σ))) _
    rw [Polynomial.leadingCoeff,hd,← Polynomial.coeff_map]
    unfold F
    rw [specialize_over,Polynomial.coeff_map]
    exact hn i
  obtain ⟨b,hb,hk⟩ := hz.adjoin_many ht hm
  refine ⟨b,fun i => ?_,hk.substitute
    (Sum.elim (fun j => X (.inl (.inl j))) (fun j => X (.inr j))) ?_ ?_⟩
  · simpa only [F,specialize_over] using hb i
  · rintro s _ (j|j) <;> simp
  rintro (j|j) <;> simp

end MinkowskiBilliard.V3.Chord
