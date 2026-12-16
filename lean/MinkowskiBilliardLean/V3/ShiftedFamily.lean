module

public import MinkowskiBilliardLean.V3.WallProjection
public import MinkowskiBilliardLean.V3.FirstInverse

/-! Any cut through a periodic family gives a relatively open family.
In particular a rational coordinate image here is not an arbitrary
thin subset of the next wall. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff
namespace MinkowskiBilliard.V3.Chord

variable {d q i : ℕ} {F : Gauge d} {Ω : Set (V d)} {s : State d} {U : Set (State d)}

theorem shifted_regular (h : RegularOrbit F Ω q s) (i : ℕ) :
    RegularOrbit F Ω q ((billiard F Ω)^[i] s) := by
  refine ⟨h.1,h.2.1.apply_iterate i,
    (minimalPeriod_apply_iterate (mk_mem_periodicPts h.1 h.2.1) i).trans h.2.2.1,?_⟩
  intro j _
  rw [← iterate_add_apply,← h.2.1.iterate_mod_apply (j+i)]
  exact h.2.2.2 _ (Nat.mod_lt _ h.1)

theorem range_near {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E] {f g : E → E} {x : E}
    (hf : ContDiffAt ℝ ∞ f x) (hg : ContDiffAt ℝ ∞ g (f x))
    (he : ∀ᶠ y in 𝓝 x, g (f y) = y) {A : Set E} (ha : A ∈ 𝓝 x) :
    f '' A ∈ 𝓝 (f x) := by
  have hi : Injective (fderiv ℝ f x) := by
    have e : g ∘ f =ᶠ[𝓝 x] id := he
    have hh := ((hg.differentiableAt (by simp)).hasFDerivAt.comp x
      (hf.differentiableAt (by simp)).hasFDerivAt).unique
        ((hasFDerivAt_id x).congr_of_eventuallyEq e)
    intro a b hab
    have h (v) : fderiv ℝ g (f x) (fderiv ℝ f x v) = v :=
      DFunLike.congr_fun hh v
    exact (h a).symm.trans ((congrArg _ hab).trans (h b))
  have hsur : Surjective (fderiv ℝ f x) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := (fderiv ℝ f x).toLinearMap) rfl).mp hi
  rw [← (hf.hasStrictFDerivAt (by simp)).map_nhds_eq_of_surj
    (LinearMap.range_eq_top.mpr hsur)]
  exact image_mem_map ha

theorem shift_open (hd : 2 ≤ d) (hF : SmoothNorm F) (hΩ : Domain Ω)
    (hu : Family F Ω q U) (hs : s ∈ U) (hi : i ≤ q) :
    ∀ᶠ z in 𝓝 ((billiard F Ω)^[i] s), z ∈ outgoing F Ω → z ∈ (billiard F Ω)^[i] '' U := by
  let b := billiard F Ω
  let t := b^[i] s
  have hreg := hu.2.2 _ hs
  have ht : RegularOrbit F Ω q t := shifted_regular hreg i
  obtain ⟨D,P,W,L,hD,h0,hP,hc,_,hW,hsW,_,hl,hlp,_⟩ :=
    exists_homeomorphic_chart hd hF hΩ.1 (RegularOrbit.mem_outgoing hreg)
  obtain ⟨D',P',W',L',_,h0',hP',hc',_,hW',htW',_,hl',hlp',hr'⟩ :=
    exists_homeomorphic_chart hd hF hΩ.1 (RegularOrbit.mem_outgoing ht)
  obtain ⟨B,hB,hb,hb'⟩ := iterate_billiard_smooth_near hF hΩ hreg i hi
  obtain ⟨C,hC,hct,hc''⟩ := iterate_billiard_smooth_near hF hΩ ht (q-i) (Nat.sub_le _ _)
  have he (z) (hz : z ∈ U) : b^[q-i] (b^[i] z) = z := by
    rw [← iterate_add_apply,Nat.sub_add_cancel hi]
    exact (hu.2.2 _ hz).2.1
  have hct' : C t = s := hct.trans (he s hs)
  let f := L' ∘ B ∘ P
  let g := L ∘ C ∘ P'
  have hf0 : f 0 = 0 := by
    simp only [f,comp_apply,hP,hb]
    exact (congrArg L' hP'.symm).trans (hlp' _ h0')
  have hp : ContDiffAt ℝ ∞ P 0 := (hc.2.2 _ h0).1
  have hpb : ContDiffAt ℝ ∞ (B ∘ P) 0 :=
    (show ContDiffAt ℝ ∞ B (P 0) by rw [hP]; exact hB.self_of_nhds).comp 0 hp
  have ee : (B ∘ P) 0 = t := by rw [comp_apply,hP]; exact hb
  have hf : ContDiffAt ℝ ∞ f 0 := (hl' _ (ee.symm ▸ htW')).comp _ hpb
  have hg : ContDiffAt ℝ ∞ g (f 0) := by
    rw [hf0]
    have hpc : ContDiffAt ℝ ∞ (C ∘ P') 0 :=
      (show ContDiffAt ℝ ∞ C (P' 0) by rw [hP']; exact hC.self_of_nhds).comp 0 (hc'.2.2 _ h0').1
    exact (hl _ (by rw [comp_apply,hP',hct']; exact hsW)).comp _ hpc
  obtain ⟨O,ho,hu'⟩ := hu.2.1
  have hp0 : Tendsto P (𝓝 0) (𝓝 s) := hp.continuousAt.tendsto.mono_right (by rw [hP])
  have ht0 : Tendsto (B ∘ P) (𝓝 0) (𝓝 t) := hpb.continuousAt.tendsto.mono_right (by rw [ee])
  have near : ∀ᶠ x in 𝓝 0, g (f x) = x ∧ P' (f x) ∈ b^[i] '' U := by
    have hso : s ∈ O := (show s ∈ O ∩ outgoing F Ω by rwa [← hu']).1
    filter_upwards [hD.mem_nhds h0,hp0.eventually (ho.eventually_mem hso),
      hp0.eventually hb',ht0.eventually (hW'.eventually_mem htW'),ht0.eventually hc'']
      with x hx hxo h₁ h₂ h₃
    have hm := hc.2.1 hx
    have hxU : P x ∈ U := by rw [hu']; exact ⟨hxo,hm⟩
    obtain ⟨h₄,h₅⟩ := h₁ hm
    have h₆ : B (P x) ∈ outgoing F Ω := h₄ ▸ h₅
    have e₁ : P' (f x) = B (P x) := (hr' _ ⟨h₂,h₆⟩).1
    have e₂ : C (B (P x)) = P x :=
      (h₃ h₆).1.symm.trans (by rw [comp_apply,← h₄]; exact he _ hxU)
    exact ⟨by unfold g; rw [comp_apply,comp_apply,e₁,e₂,hlp _ hx],P x,hxU,h₄.trans e₁.symm⟩
  have ha := range_near hf hg (near.mono fun _ h => h.1)
    (A := {x | P' (f x) ∈ b^[i] '' U}) (near.mono fun _ h => h.2)
  have eq : L' t = f 0 := by rw [hf0,← hP']; exact hlp' _ h0'
  rw [← eq] at ha
  filter_upwards [hW'.mem_nhds htW',(hl' _ htW').continuousAt.preimage_mem_nhds ha]
    with z hz hz' hzo
  obtain ⟨x,hx,he'⟩ := hz'
  rw [← (hr' _ ⟨hz,hzo⟩).1,← he']
  exact hx

end MinkowskiBilliard.V3.Chord
