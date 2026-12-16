module

public import MinkowskiBilliardLean.V3.ShiftedFamily

/-! Relative openness in position and momentum coordinates at every
step of a periodic family. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff
namespace MinkowskiBilliard.V3.Chord

variable {d i q : ℕ} {F H : Gauge d} {Ω : Set (V d)} {v : V d}
    {s : State d} {U : Set (State d)}

def radial (F : Gauge d) (v : V d) := F v • momVector F v

theorem mom_smooth (hF : SmoothNorm F) (hv : v ≠ 0) :
    ContDiffAt ℝ ∞ (momVector F) v :=
  (InnerProductSpace.toDual ℝ (V d)).symm.contDiff.contDiffAt.comp
    (f := momentum F) _ ((hF.2.2 _ hv).1.fderiv_right (by simp))

theorem radial_smooth (hF : SmoothNorm F) (hv : v ≠ 0) :
    ContDiffAt ℝ ∞ (radial F) v := (hF.2.2 _ hv).1.smul (mom_smooth hF hv)

theorem radial_pair (hF : SmoothNorm F) (hH : SmoothNorm H) (he : Dual F H)
    (hv : v ≠ 0) : H (radial F v) = F v ∧ radial H (radial F v) = v := by
  obtain ⟨h₁,h₂⟩ := he _ (hF.unit hv)
  have heq : momVector F (normalized F v) = momVector F v := by
    unfold momVector; rw [hF.momentum_unit hv]
  rw [heq] at h₁ h₂
  have hh : H (radial F v) = F v := by
    rw [radial,map_smul_eq_mul,Real.norm_eq_abs,abs_of_pos (hF.pos hv),h₁,mul_one]
  refine ⟨hh,?_⟩
  rw [radial,hh,momVector,radial,hH.homogeneous (unit_ne_zero h₁) (hF.pos hv),h₂]
  have e : (InnerProductSpace.toDual ℝ (V d)).symm (innerSL ℝ (normalized F v)) =
      normalized F v := (InnerProductSpace.toDual ℝ (V d)).symm_apply_apply _
  rw [e,normalized,smul_smul,mul_inv_cancel₀ (hF.pos hv).ne',one_smul]

theorem momentum_inverse (hF : SmoothNorm F) (hH : SmoothNorm H) (he : Dual F H)
    (hv : F v = 1) : momVector H (momVector F v) = v ∧
    ∀ᶠ w in 𝓝 (momVector F v), H w = 1 → F (momVector H w) = 1 ∧
      momVector F (momVector H w) = w := by
  have hv' := unit_ne_zero hv
  have hf := radial_smooth hF hv'
  have hr : radial F v = momVector F v := by rw [radial,hv,one_smul]
  have hh : H (radial F v) = 1 := hr.symm ▸ (he v hv).1
  have hg := radial_smooth hH (unit_ne_zero hh)
  have ha : ∀ᶠ u in 𝓝 v, u ≠ 0 := eventually_ne_nhds hv'
  have hm := range_near hf hg (ha.mono fun _ h => (radial_pair hF hH he h).2)
    (A := {u | u ≠ 0}) ha
  rw [← hr]
  constructor
  · simpa only [radial, hv,one_smul,(he v hv).1] using (radial_pair hF hH he hv').2
  filter_upwards [hm] with w hw hw'
  obtain ⟨u,hu,rfl⟩ := hw
  obtain ⟨e₁,e₂⟩ := radial_pair hF hH he hu
  have e : momVector H (radial F u) = u := by rwa [radial,hw',one_smul] at e₂
  rw [e]
  have h : F u = 1 := e₁.symm.trans hw'
  exact ⟨h,by rw [radial,h,one_smul]⟩

theorem outgoing_near (hs : s ∈ outgoing F Ω) :
    ∀ᶠ z in 𝓝 s, z.1 ∈ frontier Ω → F z.2 = 1 → z ∈ outgoing F Ω := by
  obtain ⟨g,hg,hin⟩ := hs.2.2
  have hc := (hg.2.2.self_of_nhds.1.fderiv_right (m := ∞) (by simp)).continuousAt
  have hsign : ContinuousAt (fun z : State d => fderiv ℝ g z.1 z.2) s :=
    (hc.comp continuousAt_fst).clm_apply continuousAt_snd
  filter_upwards [continuousAt_fst.eventually (Defining.frontier_iff hg),
    continuousAt_fst.eventually (eventually_eventually_nhds.mpr hg.2.2),
    continuousAt_fst.eventually (hc.eventually_ne hg.2.1),hsign.eventually (gt_mem_nhds hin)]
    with z hz h₁ h₂ h₃ hx hv
  exact ⟨hx,hv,g,⟨hz.mp hx,h₂,h₁⟩,h₃⟩

theorem phase_open (hd : 2 ≤ d) (hF : SmoothNorm F) (hH : SmoothNorm H) (he : Dual F H)
    (hΩ : Domain Ω) (hu : Family F Ω q U) (hs : s ∈ U) (hi : i ≤ q) :
    ∀ᶠ z in 𝓝 (pair (pos F Ω i) (mom F Ω i) s),
      z.1 ∈ frontier Ω → z.2 ∈ frontier (Polar.ball H) →
      z ∈ pair (pos F Ω i) (mom F Ω i) '' U := by
  let t := (billiard F Ω)^[i] s
  have ht : t ∈ outgoing F Ω := RegularOrbit.mem_outgoing (shifted_regular (hu.2.2 _ hs) i)
  obtain ⟨h₁,h₂⟩ := momentum_inverse hF hH he ht.2.1
  let G := fun z : State d => (z.1,momVector H z.2)
  have hg : Tendsto G (𝓝 (phase F t)) (𝓝 t) := by
    have hh : ContinuousAt (momVector H) (phase F t).2 :=
      (mom_smooth hH (unit_ne_zero (he _ ht.2.1).1)).continuousAt
    have hc : ContinuousAt G (phase F t) :=
      continuousAt_fst.prodMk (hh.comp (f := Prod.snd) (x := phase F t) continuousAt_snd)
    exact hc.tendsto.mono_right (by simp [G,phase,h₁])
  change ∀ᶠ z in 𝓝 (phase F t), _
  filter_upwards [hg.eventually (shift_open hd hF hΩ hu hs hi),
    hg.eventually (outgoing_near ht),continuousAt_snd.eventually h₂] with z hz ho hm hx hw
  obtain ⟨h₃,h₄⟩ := hm ((Polar.ball_frontier hH).mp hw)
  obtain ⟨r,hr,he'⟩ := hz (ho hx h₃)
  refine ⟨r,hr,?_⟩
  change phase F ((billiard F Ω)^[i] r) = z
  rw [he']
  exact Prod.ext rfl h₄

end MinkowskiBilliard.V3.Chord
