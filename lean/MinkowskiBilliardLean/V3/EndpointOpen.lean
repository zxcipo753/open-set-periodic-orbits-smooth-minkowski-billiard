module

public import MinkowskiBilliardLean.V3.FiniteLift
public import MinkowskiBilliardLean.V3.SupportCurvature

/-! With the source fixed, varying the parameter on a curved wall reaches a relative neighborhood of the target. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff
namespace MinkowskiBilliard.V3.Chord
open MvPolynomial

open scoped RealInnerProductSpace
variable {d : ℕ} {Ω D A : Set (V d)} {x y w : V d}
  {X W Y : State d → V d} {U : Set (State d)} {s : State d} {F : Gauge d}

theorem normal_near (hd : Positive D) (hw : w ∈ frontier D)
    (h : Directed D w (x-y)) (hne : x ≠ y) (ha : A ∈ 𝓝 w) :
    ∀ᶠ z in 𝓝 y, ∃ w' ∈ A, w' ∈ frontier D ∧ Directed D w' (x-z) := by
  obtain ⟨g,hg,hp⟩ := hd w hw
  let I := ContinuousLinearEquiv.refl ℝ (V d)
  let v := (Polar.pull I).symm (fderiv ℝ g w)
  have ev : Polar.pull I v = fderiv ℝ g w := (Polar.pull I).apply_symm_apply _
  have hv : Directed D w v := ⟨g,hg,1,one_ne_zero,by rw [one_smul]; exact ev⟩
  obtain ⟨a,ea⟩ := hv.parallel h
  have hn : a ≠ 0 := by intro e; rw [e,zero_smul] at ea; exact hne (sub_eq_zero.mp ea)
  obtain ⟨B,T,hB,hT,hk⟩ := Polar.normal_inverse hg hp one_pos
    (show Polar.pull I v = (1:ℝ) • fderiv ℝ g w by rwa [one_smul])
  let N := fun z => a⁻¹ • (x-z)
  have en : N y = v := by unfold N; rw [ea,inv_smul_smul₀ hn]
  have hl : Tendsto N (𝓝 y) (𝓝 v) := (show Continuous N by unfold N; fun_prop).continuousAt.tendsto.mono_right
    (show 𝓝 (N y) ≤ 𝓝 v by rw [en])
  have ht : Tendsto (B ∘ N) (𝓝 y) (𝓝 w) :=
    (hk.self_of_nhds.1.continuousAt.tendsto.comp hl).mono_right (by rw [hB])
  filter_upwards [hl.eventually hk,ht.eventually (eventually_mem_set.mpr ha),
    ht.eventually (Defining.frontier_iff hg),ht.eventually hg.near_zero,
    hl.eventually (hk.self_of_nhds.2.1.continuousAt.eventually_ne (show T v ≠ 0 by simp [hT]))]
    with z hz hm hz' hg' ht'
  refine ⟨B (N z),hm,hz'.mpr hz.2.2.1,_,hg' hz.2.2.1,a*T (N z),mul_ne_zero hn ht',?_⟩
  have he : innerSL ℝ (N z) = T (N z) • fderiv ℝ g (B (N z)) := hz.2.2.2
  rw [mul_smul,← he,← map_smul]
  unfold N
  rw [smul_inv_smul₀ hn]

theorem Incidence.open_target (h : Incidence F U Ω D X W Y)
    (hs : s ∈ U) (ha : A ∈ 𝓝 (W s)) :
    ∀ᶠ y in 𝓝 (Y s), y ∈ frontier Ω → ∃ t ∈ U, W t ∈ A ∧ X t = X s ∧ Y t = y := by
  let B := {w | w ∈ A ∧ (w ∈ frontier D → w ∈ W '' fiber U X (X s))}
  have hb : B ∈ 𝓝 (W s) := inter_mem ha (h.covers s hs).2
  filter_upwards [normal_near h.otherCurved (h.hit.parameter s hs)
    (h.hit.direction s hs) (h.hit.distinct s hs) hb,eventually_ne_nhds (h.hit.distinct s hs).symm]
    with y hy hn hf
  obtain ⟨w,⟨hw,hc⟩,hw',hd⟩ := hy
  obtain ⟨t,⟨ht,he⟩,rfl⟩ := hc hw'
  obtain ⟨a,ea⟩ := hd.parallel (h.hit.direction t ht)
  rw [he] at ea
  exact ⟨t,ht,hw,he,line_unique h.base h.curved (h.hit.source s hs) hf (h.hit.target t ht)
    hn.symm (he ▸ h.hit.distinct t ht) ea⟩

end MinkowskiBilliard.V3.Chord
