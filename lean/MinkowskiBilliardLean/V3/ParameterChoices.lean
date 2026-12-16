module

public import MinkowskiBilliardLean.V3.DirectionLift

/-! For a fixed direction outside a proper polynomial locus, a finite list of parameters works simultaneously for every pair of distinct complex endpoints in that direction. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff
namespace MinkowskiBilliard.V3.Chord
open MvPolynomial

variable {d : ℕ} {Ω D A : Set (V d)} {F : Gauge d}
  {U : Set (State d)} {X W Y : State d → V d} {s : State d} {i : Fin d}
  {p r g : MvPolynomial (Fin d) ℂ}

theorem normalize_chord {v x : Fin d → ℂ} {t : ℂ} (ht : t ≠ 0) (hi : v i ≠ 0) :
    diff (join x (x+t • v)) i ≠ 0 ∧ normalize i (diff (join x (x+t • v))) = normalize i v := by
  have e (j : Fin d) : diff (join x (x+t • v)) j = -t * v j := by
    simp only [diff,join,Bool.false_eq_true,ite_false,ite_true,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring
  refine ⟨by rw [e]; exact mul_ne_zero (neg_ne_zero.mpr ht) hi,?_⟩
  ext j
  rw [normalize,normalize,e,e,mul_div_mul_left _ _ (neg_ne_zero.mpr ht)]

theorem Incidence.choices (h : Incidence F U Ω D X W Y) (hd : 2 ≤ d)
    (hs : s ∈ U) (ha : A ∈ 𝓝 (W s)) (hp : Equation (X '' U) p)
    (hw : Equation (W '' U) r) (hg : Equation (Y '' U) g)
    (hi : ∀ w ∈ A, eval (complexPoint w) (pderiv i r) ≠ 0)
    {ι : Type} [Fintype ι] {T : V d → ι → ℂ}
    (hT : ∀ j, QuotientOn (W '' U ∩ A) complexPoint (fun w => T w j)) :
    ∃ e : MvPolynomial (Fin d) ℂ, e ≠ 0 ∧ ∀ v, eval v e ≠ 0 →
      v i ≠ 0 ∧ ∃ I : Set (ι → ℂ), I.Finite ∧
      ∀ x, eval x p = 0 → ∀ t : ℂ, t ≠ 0 → eval (x+t • v) g = 0 → ∃ b ∈ I,
        Specializes {a ∈ U | W a ∈ A}
          (fun a => Sum.elim (ends X Y a) (T (W a))) (Sum.elim (join x (x+t • v)) b) := by
  let B := W '' U ∩ A
  have hb : B.Nonempty := ⟨W s,mem_image_of_mem _ hs,mem_of_mem_nhds ha⟩
  have ho : ∀ᶠ w in 𝓝 (W s), w ∈ frontier D → w ∈ B := by
    filter_upwards [(h.covers s hs).2,ha] with w hu ha' hf
    obtain ⟨z,hz,rfl⟩ := hu hf
    exact ⟨mem_image_of_mem _ hz.1,ha'⟩
  obtain ⟨k,hk⟩ := rich_projection h.other.1 (h.hit.parameter s hs) ho
  have he : ∀ w ∈ B, eval (complexPoint w) r = 0 := fun _ hu => hw.vanish hu.1
  have hb' := projected_prime hk hw.1 he
  choose f hn hf using fun j => direction_relation hb hb' hw.1.ne_zero he
    (fun w hu => hi w hu.2) (hT j)
  have hprod : (∏ j, (f j).leadingCoeff) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun j _ => Polynomial.leadingCoeff_ne_zero.mpr (hn j))
  obtain ⟨e,he',hgood⟩ := normal_exception hprod
  refine ⟨e,he',fun v hv => ?_⟩
  obtain ⟨hv',hp'⟩ := hgood v hv
  rw [map_prod,Finset.prod_ne_zero_iff] at hp'
  have hn' := fun j => hp' j (Finset.mem_univ j)
  refine ⟨hv',_,choices_finite hn',fun x hx t ht hy => ?_⟩
  have hz := h.dense_ends hs ha hp hg hx hy
  have eq (a) (hu : a ∈ {a ∈ U | W a ∈ A}) :
      diff (ends X Y a) i ≠ 0 ∧
      normalize i (diff (ends X Y a)) = Chord.ratios r i (W a) := by
    obtain ⟨h₁,h₂⟩ := h.ratios hd hw hu.1 (hi _ hu.2)
    have eq' (j : Fin d) : diff (ends X Y a) j = ((X a - Y a) j : ℂ) := by
      simp [diff,ends,join,complexPoint]
    exact ⟨by rw [eq']; exact Complex.ofReal_ne_zero.mpr h₁,
      funext fun j => by rw [normalize,eq',eq']; exact h₂ _⟩
  obtain ⟨h₁,h₂⟩ := normalize_chord (x := x) ht hv'
  have hz' := hz.with_direction (fun a hu => (eq a hu).1) h₁
  rw [h₂] at hz'
  apply Specializes.direction_lift hz' _ hn'
  intro j a hu
  rw [(eq a hu).2]
  exact hf j _ ⟨mem_image_of_mem W hu.1,hu.2⟩

end MinkowskiBilliard.V3.Chord
