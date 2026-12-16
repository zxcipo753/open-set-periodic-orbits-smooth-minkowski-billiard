module

public import MinkowskiBilliardLean.V3.DegreeEscape

/-! The three irreducible equations can be taken at simultaneous
regular real points, even after excluding any proper polynomial locus
of the original phase product. -/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace MinkowskiBilliard.V3.Chord
open MvPolynomial

variable {d : ℕ} {Ω D A B : Set (V d)} {F : Gauge d} {U : Set (State d)}
    {X W Y : State d → V d} {p r g : MvPolynomial (Fin d) ℂ}

theorem partial_degree {i : Fin d} (hi : pderiv i p ≠ 0) :
    (pderiv i p).totalDegree < p.totalDegree := by
  have h : (MvPolynomial.X i * pderiv i p).totalDegree ≤ p.totalDegree := by
    have e := congrArg (fun t => MvPolynomial.X i * pderiv i t) p.as_sum
    have he : MvPolynomial.X i * pderiv i p = MvPolynomial.X i * pderiv i
        (∑ m ∈ p.support, monomial m (p.coeff m)) := e
    rw [he,map_sum,Finset.mul_sum]
    apply totalDegree_finsetSum_le
    intro m hm
    rw [X_mul_pderiv_monomial]
    exact (totalDegree_smul_le _ _).trans ((totalDegree_monomial_le _ _).trans (le_totalDegree hm))
  rw [totalDegree_mul_of_isDomain (X_ne_zero i) hi,totalDegree_X] at h
  omega

theorem nonzero_partial (hp : p ≠ 0) {x : Fin d → ℂ} (hx : eval x p = 0) :
    ∃ i, pderiv i p ≠ 0 := by
  by_contra! hn
  have he (y : Fin d → ℂ) : fderiv ℂ (fun z => eval z p) y = 0 := by
    apply ContinuousLinearMap.ext
    intro v
    have e : v = ∑ i, v i • Pi.single i (1:ℂ) := by
      ext j
      simp [Finset.sum_apply,Pi.single_apply]
    rw [e,map_sum]
    simp [map_smul,eval_partial,hn]
  apply hp
  apply MvPolynomial.funext
  intro y
  rw [map_zero,← hx]
  exact isOpen_univ.is_const_of_fderiv_eq_zero isPreconnected_univ
    ((eval_smooth p).differentiable (by simp) |>.differentiableOn)
    (fun z _ => he z) (mem_univ y) (mem_univ x)

theorem Equation.regular (h : Equation (X '' U) p) (hn : U.Nonempty) :
    ∃ i, ∃ s ∈ U, eval (complexPoint (X s)) (pderiv i p) ≠ 0 := by
  obtain ⟨s,hs⟩ := hn
  obtain ⟨i,hi⟩ := nonzero_partial h.1.ne_zero ((h.2 p).mpr (dvd_refl _) _ (mem_image_of_mem X hs))
  refine ⟨i,?_⟩
  by_contra! he
  apply (partial_degree hi).not_ge
  apply totalDegree_le_of_dvd_of_isDomain _ hi
  apply (h.2 _).mp
  rintro _ ⟨t,ht,rfl⟩
  exact he t ht

def RealRegular (p : MvPolynomial (Fin d) ℂ) (x : V d) :=
  ∃ i, eval (complexPoint x) (pderiv i p) ≠ 0

def initial (F : Gauge d) (s : State d) : Vars d → ℂ := fun i => coord (phase F s) i

theorem restrict_polynomial (hx : Vector U (phase F) X) (p : MvPolynomial (Fin d) ℂ) :
    ∃ a : MvPolynomial (Vars d) ℂ, ∀ s ∈ U,
      eval (initial F s) a ≠ 0 ↔ eval (complexPoint (X s)) p ≠ 0 := by
  obtain ⟨a,b,h⟩ := quotient_eval (z := initial F) (w := fun s => complexPoint (X s))
    (U := U) (fun i => (hx i).complexify) p
  refine ⟨a,fun s hs => ?_⟩
  obtain ⟨hb,he⟩ := h s hs
  dsimp only at he
  rw [he,ne_eq,ne_eq,div_eq_zero_iff,or_iff_left hb]

theorem add_regular (ha : algebraicPatch A) (hb : algebraicPatch B)
    (hbox : phase F '' U = A ×ˢ B) (hx : Vector U (phase F) X)
    (h : Equation (X '' U) p) {q : MvPolynomial (Vars d) ℂ}
    (hq : ∃ s ∈ U, eval (initial F s) q ≠ 0) :
    ∃ a : MvPolynomial (Vars d) ℂ, (∃ s ∈ U, eval (initial F s) a ≠ 0) ∧
      ∀ s ∈ U, eval (initial F s) a ≠ 0 →
        eval (initial F s) q ≠ 0 ∧ RealRegular p (X s) := by
  obtain ⟨i,t,ht,hi⟩ := h.regular ⟨_,hq.choose_spec.1⟩
  obtain ⟨b,he⟩ := restrict_polynomial hx (pderiv i p)
  obtain ⟨s,hs,h₁,h₂⟩ := phase_prime ha hb hbox q b hq ⟨t,ht,(he t ht).mpr hi⟩
  refine ⟨q*b,⟨s,hs,by rw [map_mul]; exact mul_ne_zero h₁ h₂⟩,fun u hu hn => ?_⟩
  rw [map_mul] at hn
  exact ⟨left_ne_zero_of_mul hn,i,(he u hu).mp (right_ne_zero_of_mul hn)⟩

theorem Incidence.simultaneous (h : Incidence F U Ω D X W Y)
    (ha : algebraicPatch A) (hb : algebraicPatch B) (hbox : phase F '' U = A ×ˢ B)
    (hx : Equation (X '' U) p) (hw : Equation (W '' U) r) (hy : Equation (Y '' U) g)
    {q : MvPolynomial (Vars d) ℂ} (hq : ∃ s ∈ U, eval (initial F s) q ≠ 0) :
    ∃ s ∈ U, eval (initial F s) q ≠ 0 ∧ RealRegular p (X s) ∧
      RealRegular r (W s) ∧ RealRegular g (Y s) := by
  obtain ⟨a,ha',ea⟩ := add_regular ha hb hbox (pair_iff.mp h.forward).1 hx hq
  obtain ⟨b,hb',eb⟩ := add_regular ha hb hbox (pair_iff.mp h.forward).2 hw ha'
  obtain ⟨_,⟨s,hs,hn⟩,ec⟩ := add_regular ha hb hbox (h.endpoint.transfer h.forward) hy hb'
  obtain ⟨h₁,h₂⟩ := ec s hs hn
  obtain ⟨h₃,h₄⟩ := eb s hs h₁
  obtain ⟨h₅,h₆⟩ := ea s hs h₃
  exact ⟨s,hs,h₅,h₆,h₄,h₂⟩

end MinkowskiBilliard.V3.Chord
