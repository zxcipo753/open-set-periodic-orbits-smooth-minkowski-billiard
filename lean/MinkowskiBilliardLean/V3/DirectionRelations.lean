module

public import MinkowskiBilliardLean.V3.NormalRatios

/-! Polynomial relations over the normalized direction for rational functions of the normal parameter. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff
namespace MinkowskiBilliard.V3.Chord
open MvPolynomial

variable {d : ℕ} {A : Set (V d)} {p : MvPolynomial (Fin d) ℂ} {i : Fin d}

def ratios (p : MvPolynomial (Fin d) ℂ) (i : Fin d) (w : V d) (j : Rest i) :=
  eval (complexPoint w) (pderiv j.val p) / eval (complexPoint w) (pderiv i p)

theorem direction_relation (hn : A.Nonempty) (ha : PrimeImage A complexPoint)
    (hp : p ≠ 0) (he : ∀ w ∈ A, eval (complexPoint w) p = 0)
    (hi : ∀ w ∈ A, eval (complexPoint w) (pderiv i p) ≠ 0)
    {u : V d → ℂ} (hu : QuotientOn A complexPoint u) :
    ∃ q : Over (Rest i), q ≠ 0 ∧
      ∀ w ∈ A, (q.map (eval (ratios p i w))).eval (u w) = 0 := by
  let Z := fun w : A => complexPoint w.val
  let T := fun (w : A) (j : Fin d) => if j = i then u w.val else
    eval (Z w) (pderiv j p) / eval (Z w) (pderiv i p)
  have : Nonempty A := hn.to_subtype
  have hz : PrimeImage univ Z := by
    rintro a b ⟨w,_,hw⟩ ⟨v,_,hv⟩
    obtain ⟨z,hz,h₁,h₂⟩ := ha a b ⟨w,w.property,hw⟩ ⟨v,v.property,hv⟩
    exact ⟨⟨z,hz⟩,trivial,h₁,h₂⟩
  have ht (j : Fin d) : QuotientOn univ Z (fun w => T w j) := by
    by_cases h : j = i
    · obtain ⟨a,b,hb⟩ := hu
      exact ⟨a,b,fun w _ => by simpa only [T,ite_eq_left h] using hb w w.property⟩
    exact ⟨pderiv j p,pderiv i p,fun w _ => ⟨hi w w.property,by simp [T,h]⟩⟩
  obtain ⟨r,hr,hr'⟩ := dependent_image hz hp (fun w => he w w.property) ht
  refine ⟨isolate i r,by simpa using hr,fun w hw => ?_⟩
  let a : A := ⟨w,hw⟩
  have h₁ : T a i = u w := by simp [T,a]
  have h₂ : dropCoord i (T a) = ratios p i w := by
    ext j
    simp [dropCoord,T,j.property,Z,ratios,a]
  have e := eval_isolate i (T a) r
  rwa [h₁,h₂,hr'] at e

def normalize (i : Fin d) (v : Fin d → ℂ) (j : Rest i) := v j / v i

theorem normal_exception {q : MvPolynomial (Rest i) ℂ} (hq : q ≠ 0) :
    ∃ r : MvPolynomial (Fin d) ℂ, r ≠ 0 ∧ ∀ v, eval v r ≠ 0 →
      v i ≠ 0 ∧ eval (normalize i v) q ≠ 0 := by
  let S := {v : Fin d → ℂ | v i ≠ 0}
  have hs (j : Rest i) : QuotientOn S id (fun v => normalize i v j) :=
    ⟨X j,X i,fun v hv => by simpa [normalize] using (show v i ≠ 0 from hv)⟩
  obtain ⟨a,b,h⟩ := quotient_eval (w := normalize i) hs q
  dsimp only [id_eq] at h
  have hn : a ≠ 0 := by
    intro e
    apply hq
    apply MvPolynomial.funext
    intro u
    let v := fun j => if h : j = i then (1:ℂ) else u ⟨j,h⟩
    have hu : normalize i v = u := by ext j; simp [normalize,v,j.2]
    have hv : v ∈ S := by simp [S,v]
    rw [← hu,(h v hv).2,e,map_zero,zero_div,map_zero]
  refine ⟨X i*a,mul_ne_zero (X_ne_zero i) hn,fun v hv => ?_⟩
  rw [map_mul,eval_X] at hv
  have hi := left_ne_zero_of_mul hv
  rw [(h v hi).2]
  exact ⟨hi,div_ne_zero (right_ne_zero_of_mul hv) (h v hi).1⟩

end MinkowskiBilliard.V3.Chord
