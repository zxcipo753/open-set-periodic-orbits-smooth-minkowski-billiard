module

public import MinkowskiBilliardLean.V3.ProjectionResultant
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-! Polynomial identities on a smooth patch extend to the irreducible
hypersurface, even after extending the coefficient field. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff
namespace MinkowskiBilliard.V3.Chord
open MvPolynomial

variable {σ : Type} [Fintype σ] [DecidableEq σ]
  {K : Type} [RCLike K]
  {L : Type} [Field L]

theorem project_near {E : Type} [NormedAddCommGroup E] [NormedSpace K E]
    [FiniteDimensional K E] [CompleteSpace E]
    {f : E → K} {x v : E} (hf : ContDiffAt K ∞ f x)
    (hx : f x = 0) (hv : fderiv K f x v ≠ 0) {W : Set E} (hw : W ∈ 𝓝 x) :
    ∀ᶠ y in 𝓝 x, ∃ t : K, y + t • v ∈ W ∧ f (y + t • v) = 0 := by
  let p := fun u : E × K => u.1 + u.2 • v
  let F := fun u : E × K => (u.1,f (p u))
  have hp : p (x,0) = x := by simp [p]
  have hs : ContDiffAt K ∞ p (x,0) := contDiffAt_fst.add (contDiffAt_snd.smul contDiffAt_const)
  have hf' : ContDiffAt K ∞ f (p (x,0)) := by rwa [hp]
  have hh : ContDiffAt K ∞ F (x,0) := contDiffAt_fst.prodMk (hf'.comp _ hs)
  have hi : Injective (fderiv K F (x,0)) := by
    change Injective (fderiv K F (x,0)).toLinearMap
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro u hu
    change fderiv K F (x,0) u = 0 at hu
    have dp := (hasFDerivAt_fst (𝕜 := K) (p := (x,(0:K)))).add (hasFDerivAt_snd.smul_const v)
    have df := hasFDerivAt_fst.prodMk
      ((hf'.differentiableAt (by simp)).hasFDerivAt.comp (f := p) (x,0) dp)
    rw [show fderiv K F (x,0) = _ from df.fderiv] at hu
    have h₁ : u.1 = 0 := congrArg Prod.fst hu
    have h₂ : fderiv K f (p (x,0)) (u.1 + u.2 • v) = 0 := congrArg Prod.snd hu
    rw [hp,h₁,zero_add,map_smul,smul_eq_mul] at h₂
    exact Prod.ext h₁ ((mul_eq_zero.mp h₂).resolve_right hv)
  have hsur : Surjective (fderiv K F (x,0)) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := (fderiv K F (x,0)).toLinearMap) rfl).mp hi
  have him : F '' (p ⁻¹' W) ∈ 𝓝 (F (x,0)) := by
    rw [← (hh.hasStrictFDerivAt (by simp)).map_nhds_eq_of_surj
      (LinearMap.range_eq_top.mpr hsur)]
    exact image_mem_map (hs.continuousAt.preimage_mem_nhds (hp.symm ▸ hw))
  have hlim : Tendsto (fun y => (y,(0:K))) (𝓝 x) (𝓝 (F (x,0))) := by
    rw [show F (x,0) = (x,0) by simp [F,hp,hx]]
    exact tendsto_id.prodMk_nhds tendsto_const_nhds
  filter_upwards [hlim.eventually him] with y hy
  obtain ⟨⟨z,t⟩,hz,e⟩ := hy
  have h : z = y := congrArg Prod.fst e
  subst z
  exact ⟨t,hz,congrArg Prod.snd e⟩

omit [DecidableEq σ] in
theorem eval_smooth (p : MvPolynomial σ K) :
    ContDiff K ∞ (fun x => eval x p) := by
  induction p using MvPolynomial.induction_on with
  | C r => simpa using (contDiff_const (𝕜 := K) (n := ∞) (E := σ → K) (c := r))
  | add _ _ h k => simpa only [map_add] using h.add k
  | mul_X _ i h =>
    simp only [map_mul,eval_X]
    exact h.mul (ContinuousLinearMap.proj i : (σ → K) →L[K] K).contDiff

theorem eval_partial (p : MvPolynomial σ K) (x : σ → K) (i : σ) :
    fderiv K (fun y => eval y p) x (Pi.single i 1) = eval x (pderiv i p) := by
  induction p using MvPolynomial.induction_on with
  | C r => simp
  | add p q h k =>
    simp only [map_add]
    rw [fderiv_fun_add ((eval_smooth p).differentiable (by simp) x)
      ((eval_smooth q).differentiable (by simp) x),add_apply,h,k]
  | mul_X p j h =>
    simp only [map_mul,eval_X,Derivation.leibniz,pderiv_X,smul_eq_mul,map_add]
    have hd := ((eval_smooth p).differentiable (by simp) x).hasFDerivAt.mul
      (ContinuousLinearMap.proj j : (σ → K) →L[K] K).hasFDerivAt
    rw [show fderiv K (fun y => eval y p * y j) x = _ from hd.fderiv]
    by_cases e : j = i
    · subst j
      simp [h]
    simp [e,h]

theorem dense_box (ι : K →+* L) {x : σ → K} {i : σ} {r : MvPolynomial (Rest i) L}
    (hr : r ≠ 0) : ∃ᶠ y in 𝓝 x, eval (dropCoord i (ι ∘ y)) r ≠ 0 := by
  intro hn
  obtain ⟨δ,hδ,h⟩ := Metric.mem_nhds_iff.mp hn
  rw [ball_pi x hδ] at h
  apply hr
  apply MvPolynomial.funext_set (fun j : Rest i => ι '' Metric.ball (x j) δ)
    (fun j => (infinite_of_mem_nhds _ (Metric.ball_mem_nhds _ hδ)).image ι.injective.injOn)
  intro z hz
  choose v hv he using (fun j => hz j (mem_univ _))
  let y := fun j => if e : j = i then x j else v ⟨j,e⟩
  have hy : y ∈ Set.pi univ (fun j => Metric.ball (x j) δ) := by
    intro j _
    unfold y
    split
    · exact Metric.mem_ball_self hδ
    · exact hv _
  have e : dropCoord i (ι ∘ y) = z := by
    ext j
    simp [dropCoord,y,j.2,he]
  rw [map_zero,← e]
  exact not_ne_iff.mp (h hy)


omit [Fintype σ] in
theorem drop_shift (ι : K →+* L) (i : σ) (x : σ → K) (t : K) :
    dropCoord i (ι ∘ (x + t • Pi.single i 1)) = dropCoord i (ι ∘ x) := by
  ext j
  simp [dropCoord,j.2]

theorem patch_dvd (ι : K →+* L) {p : MvPolynomial σ K} {q : MvPolynomial σ L}
    (hp : Irreducible (MvPolynomial.map ι p)) {x : σ → K} (hx : eval x p = 0)
    {i : σ} (hi : eval x (pderiv i p) ≠ 0)
    (hz : ∀ᶠ y in 𝓝 x, eval y p = 0 → eval (ι ∘ y) q = 0) :
    MvPolynomial.map ι p ∣ q := by
  let f := fun y => eval y p
  let v : σ → K := Pi.single i 1
  have hv : fderiv K f x v ≠ 0 := by
    unfold f v
    rwa [eval_partial]
  have hs : ContDiffAt K ∞ f x := (eval_smooth p).contDiffAt
  apply projection_dvd (i := i) hp
  · by_contra! hn
    have eq : (fun t : K => f (x+t • v)) =ᶠ[𝓝 0] fun _ => f x := by
      apply Eventually.of_forall
      intro t
      have he := hn _ _ (drop_shift ι i x t)
      rw [eval_map,eval_map,← eval₂_comp,← eval₂_comp] at he
      exact ι.injective he
    have hh : HasFDerivAt f (fderiv K f x) (x + (0:K) • v) := by
      rw [zero_smul,add_zero]
      exact (hs.differentiableAt (by simp)).hasFDerivAt
    have hl : HasDerivAt (fun t : K => x + t • v) v 0 := by
      simpa using ((hasDerivAt_id' (0:K)).smul_const v).const_add x
    have hconst : HasDerivAt (f ∘ fun t : K => x + t • v) 0 0 :=
      (hasDerivAt_const 0 (f x)).congr_of_eventuallyEq eq
    exact hv ((hh.comp_hasDerivAt 0 hl).unique hconst)
  intro r hr
  let W := {y : σ → K | eval y p = 0 → eval (ι ∘ y) q = 0}
  obtain ⟨y,hy,t,ht,he⟩ := ((dense_box ι hr).and_eventually
    (project_near hs hx hv (W := W) hz)).exists
  refine ⟨ι ∘ (y+t • v),?_,ht he,?_⟩
  · rw [eval_map,← eval₂_comp,show eval (y+t • v) p = 0 from he,map_zero]
  rwa [show dropCoord i (ι ∘ (y+t • v)) = _ from drop_shift ι i y t]

theorem algebraic_patch_ideal {d : ℕ} {A : Set (V d)} (ha : algebraicPatch A) :
    ∃ p : MvPolynomial (Fin d) ℂ, Irreducible p ∧
      ∀ q : MvPolynomial (Fin d) ℂ,
        (∀ x ∈ A, eval (fun i => (x i : ℂ)) q = 0) ↔ p ∣ q := by
  obtain ⟨⟨x,hx⟩,p,W,hw,hp,he,hr⟩ := ha
  let ι := algebraMap ℝ ℂ
  refine ⟨MvPolynomial.map ι p,hp,fun q => ⟨?_,?_⟩⟩
  · intro hq
    obtain ⟨i,hi⟩ := hr x hx
    rw [he] at hx
    apply patch_dvd ι hp (x := fun j => x j) hx.2 hi
    have ht : Tendsto (WithLp.toLp 2 : (Fin d → ℝ) → V d)
        (𝓝 (fun j => x j)) (𝓝 x) :=
      (PiLp.continuous_toLp 2 (fun _ : Fin d => ℝ)).tendsto _
    filter_upwards [ht.eventually (hw.eventually_mem hx.1)] with y hy hz
    exact hq (WithLp.toLp 2 y) (by rw [he]; exact ⟨hy,hz⟩)
  rintro ⟨r,rfl⟩ y hy
  rw [he] at hy
  have hz : eval (fun j => y j) p = 0 := hy.2
  change eval (ι ∘ fun j => y j) (MvPolynomial.map ι p * r) = 0
  rw [map_mul,eval_map,← eval₂_comp,hz,map_zero,zero_mul]

end MinkowskiBilliard.V3.Chord
