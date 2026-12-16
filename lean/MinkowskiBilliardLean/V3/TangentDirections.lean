module

public import MinkowskiBilliardLean.V3.ResidualRoot

/-! Curved contacts project to an open set of complex directions. Their base points can be kept in any given neighborhood. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff
namespace MinkowskiBilliard.V3.Chord
open MvPolynomial

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  [FiniteDimensional ℂ E] {f : E → ℂ} {y v : E}

theorem CurvedContact.directions (h : CurvedContact f y v) (hf : AnalyticAt ℂ f y)
    {A : Set E} (ha : A ∈ 𝓝 y) :
    ∀ᶠ w in 𝓝 v, ∃ z ∈ A, CurvedContact f z w := by
  obtain ⟨Y,hy,hs,hd,he⟩ := wall_curve hf h.zero h.regular h.tangent
  let H := fun b : E × ℂ => fderiv ℂ f (Y b.2) b.1
  have hF : AnalyticAt ℂ (fderiv ℂ f) (Y 0) := by rw [hy]; exact hf.fderiv
  have hY : AnalyticAt ℂ (fun b : E × ℂ => Y b.2) (v,0) :=
    hs.comp (f := Prod.snd) (x := (v,(0:ℂ))) analyticAt_snd
  have hH : AnalyticAt ℂ H (v,0) :=
    ((hF.comp (f := fun b : E × ℂ => Y b.2) (x := (v,0)) hY).contDiffAt.clm_apply
      contDiffAt_fst).analyticAt
  have dy := hd.hasFDerivAt.comp (f := Prod.snd) (v,(0:ℂ)) hasFDerivAt_snd
  have dh := (hF.differentiableAt.hasFDerivAt.comp (f := fun b : E × ℂ => Y b.2)
    (v,0) dy).clm_apply hasFDerivAt_fst
  have ht : fderiv ℂ H (v,0) (0,1) ≠ 0 := by
    rw [show fderiv ℂ H (v,0) = _ from dh.fderiv]
    change fderiv ℂ f (Y 0) 0 + fderiv ℂ (fderiv ℂ f) (Y 0) ((1:ℂ) • v) v ≠ 0
    rw [hy,map_zero,zero_add,one_smul]
    exact h.bend
  obtain ⟨T,h0,hT,hk⟩ := implicit_scalar hH (by simpa only [H,hy] using h.tangent) ht
  have hl : Tendsto T (𝓝 v) (𝓝 0) := hT.continuousAt.tendsto.mono_right (by rw [h0])
  have hp : Tendsto (Y ∘ T) (𝓝 v) (𝓝 y) :=
    (hs.continuousAt.tendsto.comp hl).mono_right (by rw [hy])
  filter_upwards [hl.eventually he,hk,hp.eventually (eventually_mem_set.mpr ha),
    (hp.prodMk_nhds tendsto_id).eventually (h.near hf)] with w hw hk' ha' hn
  exact ⟨_,ha',hn hw hk'.1⟩

variable {d : ℕ} {p g r : MvPolynomial (Fin d) ℂ} {z w : Fin d → ℂ}

theorem poly_frequent (hr : r ≠ 0) (v : Fin d → ℂ) :
    ∃ᶠ u in 𝓝 v, eval u r ≠ 0 := by
  intro h
  obtain ⟨δ,hδ,hb⟩ := Metric.mem_nhds_iff.mp h
  rw [ball_pi v hδ] at hb
  apply hr
  apply MvPolynomial.funext_set (fun j => Metric.ball (v j) δ)
    (fun _ => infinite_of_mem_nhds _ (Metric.ball_mem_nhds _ hδ))
  intro u hu
  rw [map_zero]
  exact not_ne_iff.mp (hb hu)

theorem tangent_intersection (hp : Irreducible p) (hd : 0 < p.totalDegree)
    (hc : CurvedContact (valueAt g) z w)
    (he : eval z p ≠ 0 ∨ (p = g ∧ 2 < p.totalDegree)) (hr : r ≠ 0) :
    ∃ x v b, eval v r ≠ 0 ∧ b ≠ (0:ℂ) ∧ eval x p = 0 ∧ fderiv ℂ (valueAt p) x v ≠ 0 ∧
      CurvedContact (valueAt g) (x + b • v) v := by
  let A := {y | eval y p ≠ 0 ∨ (p = g ∧ 2 < p.totalDegree)}
  have ha : A ∈ 𝓝 z := by
    rcases he with he|he
    · exact ((eval_smooth p).continuous.continuousAt.eventually_ne he).mono
        fun _ h => Or.inl h
    exact Eventually.of_forall fun _ => Or.inr he
  obtain ⟨v,hv,y,hy,hy'⟩ := ((poly_frequent (mul_ne_zero hr (top_nonzero hp.ne_zero)) w
    ).and_eventually (hc.directions (eval_analytic g z) ha)).exists
  rw [map_mul] at hv
  have ht := right_ne_zero_of_mul hv
  obtain ⟨t,hn,h₀⟩ := residual_root (y := y) hd ht (by
    rcases hy with h|⟨e,h⟩
    · exact Or.inl h
    exact Or.inr ⟨h,by rw [e]; exact hy'.bend⟩)
  exact transverse_residual hp h₀ hy' hn rfl (S := {u | eval u r ≠ 0})
    ((eval_smooth r).continuous.continuousAt.eventually_ne (left_ne_zero_of_mul hv)) ht

end MinkowskiBilliard.V3.Chord
