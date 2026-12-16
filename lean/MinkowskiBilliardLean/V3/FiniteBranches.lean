module

public import MinkowskiBilliardLean.V3.BranchAvoidance

/-! A finite cover by rational candidates is already impossible. No factorization or multiplicity identity is needed. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff
namespace MinkowskiBilliard.V3.Chord
open MvPolynomial

variable {d : ℕ} {p g : MvPolynomial (Fin d) ℂ} {x v : Fin d → ℂ}
  {a : ℂ} {ι : Type}

theorem common_avoidance (hp : Irreducible p) {I : Set ι} (hi : I.Finite)
    {Q : ι → MvPolynomial (Fin d) ℂ} (hq : ∀ i ∈ I, ¬ p ∣ Q i) :
    ∃ q, ¬ p ∣ q ∧ ∀ z, eval z q ≠ 0 → ∀ i ∈ I, eval z (Q i) ≠ 0 := by
  induction I,hi using Set.Finite.induction_on with
  | empty => exact ⟨1,fun h => hp.not_isUnit (isUnit_of_dvd_one h),by simp⟩
  | @insert i I hi _ ih =>
    obtain ⟨q,hn,he⟩ := ih fun j hj => hq j (mem_insert_of_mem i hj)
    refine ⟨Q i*q,fun h => (hp.prime.dvd_or_dvd h).elim (hq i (mem_insert i _)) hn,?_⟩
    intro z hz j hj
    rw [map_mul] at hz
    rcases hj with rfl | hj
    · exact left_ne_zero_of_mul hz
    exact he z (right_ne_zero_of_mul hz) j hj

theorem nearby_parameter (hg : eval (x+a • v) g = 0) (hv : eval v (topForm g) ≠ 0)
    (hn : v ≠ 0) {S : Set ℂ} (hs : S ∈ 𝓝 a) :
    ∀ᶠ z in 𝓝 x, ∃ t ∈ S, eval (z+t • v) g = 0 := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hn
  change v i ≠ 0 at hi
  let f := fun b : (Fin d → ℂ) × (Fin d → ℂ) => (b.2 i - b.1 i) / v i
  have hc : Continuous f := by unfold f; fun_prop
  have he (z : Fin d → ℂ) (t : ℂ) : f (z,z+t • v) = t := by
    simp [f,mul_div_cancel_right₀ _ hi]
  have hm := hc.continuousAt (x := (x,x+a • v)) |>.preimage_mem_nhds
    (show S ∈ 𝓝 (f (x,x+a • v)) by rwa [he])
  rw [nhds_prod_eq] at hm
  obtain ⟨A,ha,B,hb,hab⟩ := Filter.mem_prod_iff.mp hm
  have ht : Tendsto (fun z => z+a • v) (𝓝 x) (𝓝 (x+a • v)) :=
    tendsto_id.add_const _
  filter_upwards [ha,ht.eventually (roots_near hg hv hb)] with z hz h
  obtain ⟨b,hb',hb''⟩ := h
  rw [add_assoc,← add_smul] at hb' hb''
  refine ⟨a+b,?_,hb''⟩
  rw [← he z (a+b)]
  exact hab (show (z,z+(a+b) • v) ∈ A ×ˢ B from ⟨hz,hb'⟩)

def Branches (p g : MvPolynomial (Fin d) ℂ) (v : Fin d → ℂ) :=
  ∃ (I : Set (Fin d → ℂ)) (P Q : (Fin d → ℂ) → MvPolynomial (Fin d) ℂ),
    I.Finite ∧ (∀ i ∈ I, ¬ p ∣ Q i) ∧
      ∀ z, eval z p = 0 → ∀ t : ℂ, t ≠ 0 → eval (z+t • v) g = 0 →
        ∃ i ∈ I, t * eval z (Q i) = eval z (P i)

theorem no_branches (hp : Irreducible p) (hx : eval x p = 0)
    (ht : fderiv ℂ (valueAt p) x v ≠ 0) (ha : a ≠ 0)
    (hc : CurvedContact (valueAt g) (x+a • v) v) (hv : eval v (topForm g) ≠ 0) :
    ¬ Branches p g v := by
  rintro ⟨I,P,Q,hi,hq,hs⟩
  obtain ⟨q,hn,he⟩ := common_avoidance hp hi hq
  obtain ⟨X,h0,hX,hL,hu⟩ := transverse_arc (eval_analytic p x) hx ht hc.regular hc.tangent
    (eval_analytic q x) (avoiding_polynomial hp hx ht hn)
  let b := fun i t => eval (X t) (P i) / eval (X t) (Q i)
  have hm (i) : MeromorphicAt (b i) 0 :=
    ((eval_analytic (P i) _).comp hX).meromorphicAt.div
      ((eval_analytic (Q i) _).comp hX).meromorphicAt
  have hall : ∀ᶠ u in 𝓝[≠] (0:ℂ) ×ˢ 𝓝 a, ∀ i ∈ I, u.2 = b i u.1 →
      eval (X u.1 + u.2 • v) g ≠ 0 := by
    apply hi.eventually_all.mpr
    intro i _
    exact avoid_branch hX (eval_analytic g _) (by rwa [h0]) (by rwa [h0]) (hm i)
  obtain ⟨A,hA,B,hB,hAB⟩ := Filter.mem_prod_iff.mp hall
  have hx' : Tendsto X (𝓝[≠] 0) (𝓝 x) :=
    hX.continuousAt.continuousWithinAt.tendsto.mono_right (by rw [h0])
  have hne : v ≠ 0 := by intro e; exact ht (by rw [e,map_zero])
  have hk := nearby_parameter hc.zero hv hne (inter_mem hB (eventually_ne_nhds ha))
  obtain ⟨s,⟨hs₀,hs₁⟩,hA',t,⟨ht₀,ht₁⟩,hz⟩ := (hu.and
    ((eventually_mem_set.mpr hA).and (hx'.eventually hk))).exists
  obtain ⟨i,hi',hi''⟩ := hs _ hs₀ t ht₁ hz
  exact hAB (show (s,t) ∈ A ×ˢ B from ⟨hA',ht₀⟩) i hi'
    ((eq_div_iff (he _ hs₁ _ hi')).mpr hi'') hz

end MinkowskiBilliard.V3.Chord
