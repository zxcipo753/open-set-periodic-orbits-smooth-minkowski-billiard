module

public import MinkowskiBilliardLean.V3.ParameterChoices

/-! Keeping a denominator nonzero modulo the source equation by specializing an extra reciprocal at a fixed real base point. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff
namespace MinkowskiBilliard.V3.Chord
open MvPolynomial

variable {d : ℕ} {Ω D A : Set (V d)} {F : Gauge d}
  {U : Set (State d)} {X W Y : State d → V d} {s : State d} {i : Fin d}
  {p r g : MvPolynomial (Fin d) ℂ}

abbrev DataVars (d : ℕ) := Vars d ⊕ Option (Fin d)

def unbundle (b : Option (Fin d) → ℂ) (j : Fin d) := b (some j)

def anchored (q : MvPolynomial (Fin d) ℂ) (w : V d) (j : Option (Fin d)) :=
  Option.elim j (eval (complexPoint w) q)⁻¹ (complexPoint w)

def parameterVar (j : Fin d) : MvPolynomial (DataVars d) ℂ := MvPolynomial.X (.inr (some j))

def pairedVar (j : Vars d) : MvPolynomial (DataVars d) ℂ :=
  if j.1 then parameterVar j.2 else MvPolynomial.X (.inl (false,j.2))

theorem bundle_eval (x y : Fin d → ℂ) (b : Option (Fin d) → ℂ)
    (q : MvPolynomial (Vars d) ℂ) :
    eval (Sum.elim (join x y) b) (aeval pairedVar q) = eval (join x (unbundle b)) q := by
  rw [substitute_eval]
  congr 2
  funext j
  rcases j with ⟨_|_,j⟩ <;> simp [pairedVar,parameterVar,join,unbundle]

theorem candidate_eq {x y : Fin d → ℂ} {b : Option (Fin d) → ℂ}
    {q : MvPolynomial (Fin d) ℂ} {P Q : MvPolynomial (Vars d) ℂ}
    (hh : Specializes U (fun a => Sum.elim (ends X Y a) (anchored q (W a)))
      (Sum.elim (join x y) b))
    (hn : ∀ a ∈ U, eval (complexPoint (W a)) q ≠ 0)
    (he : ∀ a ∈ U, complexPoint (Y a) i * eval (join (complexPoint (X a)) (complexPoint (W a))) Q =
      eval (join (complexPoint (X a)) (complexPoint (W a))) P) :
    eval (unbundle b) q ≠ 0 ∧
      y i * eval (join x (unbundle b)) Q = eval (join x (unbundle b)) P := by
  have h₁ := hh (aeval parameterVar q * MvPolynomial.X (.inr none) - 1) (by
    intro a ha
    rw [map_sub,map_mul,map_one,eval_X,substitute_eval]
    simp only [parameterVar,eval_X,Sum.elim_inr,anchored,Option.elim_some,Option.elim_none]
    exact sub_eq_zero.mpr (mul_inv_cancel₀ (hn _ ha)))
  rw [map_sub,map_mul,map_one,eval_X,substitute_eval,sub_eq_zero] at h₁
  simp only [parameterVar,eval_X,Sum.elim_inr] at h₁
  have h₂ := hh (MvPolynomial.X (.inl (true,i)) * aeval pairedVar Q - aeval pairedVar P) (by
    intro a ha
    unfold ends
    rw [map_sub,map_mul,eval_X,bundle_eval,bundle_eval,sub_eq_zero]
    exact he a ha)
  rw [map_sub,map_mul,eval_X,bundle_eval,bundle_eval,sub_eq_zero] at h₂
  exact ⟨left_ne_zero_of_mul (h₁.symm ▸ one_ne_zero),h₂⟩

theorem Incidence.branches (h : Incidence F U Ω D X W Y) (hd : 2 ≤ d)
    (hu : U.Nonempty) (hp : Equation (X '' U) p)
    (hw : Equation (W '' U) r) (hg : Equation (Y '' U) g) :
    ∃ e : MvPolynomial (Fin d) ℂ, e ≠ 0 ∧ ∀ v, eval v e ≠ 0 → Branches p g v := by
  obtain ⟨j,s,hs,hj⟩ := hw.regular hu
  obtain ⟨P,Q,hq⟩ := (h.endpoint j).complexify
  have ej : (fun s i => (coord (pair X W s) i : ℂ)) = ends X W := by
    funext a i
    rcases i with ⟨_|_,i⟩ <;> rfl
  rw [ej] at hq
  let x₀ := complexPoint (X s)
  let q := atLeft Q x₀
  have hn : eval (complexPoint (W s)) q ≠ 0 := by
    rw [show q = atLeft Q x₀ from rfl,eval_left]
    exact (hq s hs).1
  let A := {w : V d | eval (complexPoint w) (pderiv j r) ≠ 0 ∧ eval (complexPoint w) q ≠ 0}
  have ha : A ∈ 𝓝 (W s) :=
    inter_mem (((eval_smooth (pderiv j r)).continuous.comp (toComplex d).continuous
      ).continuousAt.eventually_ne hj)
      (((eval_smooth q).continuous.comp (toComplex d).continuous).continuousAt.eventually_ne hn)
  have hT : ∀ k, QuotientOn (W '' U ∩ A) complexPoint (fun w => anchored q w k) := by
    rintro (_|k)
    · exact ⟨1,q,fun w hw => ⟨hw.2.2,by simp [anchored]⟩⟩
    exact ⟨MvPolynomial.X k,1,fun _ _ => by simp [anchored]⟩
  obtain ⟨e,he,hv⟩ := h.choices hd hs ha hp hw hg (fun _ hu => hu.1) hT
  refine ⟨e,he,fun v hv' => ?_⟩
  obtain ⟨hvj,I,hI,hb⟩ := hv v hv'
  let J := unbundle '' I ∩ {w | eval w q ≠ 0}
  refine ⟨J,fun w => atRight P w - MvPolynomial.X j * atRight Q w,
    fun w => C (v j) * atRight Q w,(hI.image unbundle).inter_of_left _,?_,?_⟩
  · intro w hw' hdiv
    have hz := (hp.2 _).mpr hdiv _ (mem_image_of_mem X hs)
    rw [map_mul,eval_C,eval_right,← eval_left] at hz
    exact mul_ne_zero hvj hw'.2 hz
  intro x hx t ht hy
  obtain ⟨b,hbi,hb'⟩ := hb x hx t ht hy
  obtain ⟨h₁,h₂⟩ := candidate_eq (P := P) (Q := Q) (i := j) hb'
    (fun _ hu => hu.2.2) (fun a hu => (eq_div_iff (hq a hu.1).1).mp (hq a hu.1).2)
  refine ⟨unbundle b,⟨mem_image_of_mem _ hbi,h₁⟩,?_⟩
  rw [map_mul,eval_C,eval_right,map_sub,map_mul,eval_X,eval_right,eval_right,← h₂,
    Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

end MinkowskiBilliard.V3.Chord
