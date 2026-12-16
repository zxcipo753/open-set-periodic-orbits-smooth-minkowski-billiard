module

public import MinkowskiBilliardLean.V3.ResidualMotion

/-! Persistent tangency on both walls forces a whole line in the source. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff
namespace MinkowskiBilliard.V3.Chord
open MvPolynomial

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {f g : E → ℂ} {x v : E}

def rayJet (f : E → ℂ) : ℕ → E × E → ℂ
  | 0 => fun z => f z.1
  | n+1 => fun z => fderiv ℂ (rayJet f n) z (z.2,0)

variable [CompleteSpace E]

theorem rayJet_analytic (hf : ∀ z, AnalyticAt ℂ f z) (n : ℕ) (z : E × E) :
    AnalyticAt ℂ (rayJet f n) z := by
  induction n with
  | zero => exact (hf z.1).comp analyticAt_fst
  | succ n ih =>
    exact (ih.fderiv.contDiffAt.clm_apply
      (analyticAt_snd.prod analyticAt_const).contDiffAt).analyticAt

theorem rayJet_eq (hf : ∀ z, AnalyticAt ℂ f z) (n : ℕ) (x v : E) (t : ℂ) :
    iteratedDeriv n (fun s : ℂ => f (x+s • v)) t = rayJet f n (x+t • v,v) := by
  induction n generalizing t with
  | zero => rw [iteratedDeriv_zero]; rfl
  | succ n ih =>
    rw [iteratedDeriv_succ,funext ih]
    have h : HasDerivAt (fun s : ℂ => (x+s • v,v)) (v,0) t := by
      have hd : HasDerivAt (fun s : ℂ => x+s • v) v t := by
        simpa using! (((hasDerivAt_id' t).smul_const v).const_add x)
      exact hd.prodMk (hasDerivAt_const t v)
    exact ((rayJet_analytic hf n _).differentiableAt.hasFDerivAt.comp_hasDerivAt t h).deriv

theorem line_of_rayJet (hf : ∀ z, AnalyticAt ℂ f z) (h : ∀ n, rayJet f n (x,v) = 0) :
    ∀ t : ℂ, f (x+t • v) = 0 := by
  let l := fun t : ℂ => f (x+t • v)
  have ha : AnalyticOnNhd ℂ l univ := fun t _ =>
    (hf _).comp (f := fun s : ℂ => x+s • v)
      (analyticAt_const.fun_add (analyticAt_id.fun_smul analyticAt_const))
  have he : analyticOrderAt l 0 = ⊤ := by
    by_contra hn
    obtain ⟨n,hn⟩ := ENat.ne_top_iff_exists.mp hn
    have hd := (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero
      (n := n+1) (ha 0 trivial)).mpr (by
        intro i _
        unfold l
        rw [rayJet_eq hf,zero_smul,add_zero,h])
    rw [← hn] at hd
    exact (Nat.not_succ_le_self n) (by exact_mod_cast hd)
  exact fun t => ha.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
    (mem_univ 0) (analyticOrderAt_eq_top.mp he) (mem_univ t)

variable [FiniteDimensional ℂ E]

theorem line_of_persistent (hf : ∀ z, AnalyticAt ℂ f z) (hg : ∀ z, AnalyticAt ℂ g z)
    {S : Set E} (ho : IsOpen S)
    (hp : ∀ z w, Residual f g (z,w) → w ∈ S → fderiv ℂ f z w = 0)
    (hr : Residual f g (x,v)) (hs : v ∈ S) : ∀ t : ℂ, f (x+t • v) = 0 := by
  apply line_of_rayJet hf
  intro n
  induction n generalizing x v with
  | zero => exact hr.1
  | succ n ih =>
    obtain ⟨P,h0,hd,he⟩ := residual_motion hf hg hr (hp x v hr hs)
    have ha : AnalyticAt ℂ (rayJet f n) (P 0) := rayJet_analytic hf n _
    have hh : rayJet f n ∘ P =ᶠ[𝓝 0] fun _ => 0 := by
      filter_upwards [he,hd.continuousAt.snd.eventually (ho.eventually_mem
        (show (P 0).2 ∈ S by rwa [h0]))] with t ht ht'
      exact ih ht ht'
    have eq := (ha.differentiableAt.hasFDerivAt.comp_hasDerivAt 0 hd).unique
      ((hasDerivAt_const _ _).congr_of_eventuallyEq hh)
    rw [h0] at eq
    exact eq

end MinkowskiBilliard.V3.Chord
