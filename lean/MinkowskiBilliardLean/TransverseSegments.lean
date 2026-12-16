module

public import MinkowskiBilliardLean.LocalInterpolation

/-! Stability of an unobstructed open chord with transverse endpoints, without a convexity hypothesis. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff
namespace MinkowskiBilliard

variable {d : ℕ} {x y : V d} {g h : V d → ℝ} {Ω : Set (V d)}

def chordPoint (p : V d × V d) (t : ℝ) := p.1 + t • (p.2 - p.1)

theorem strict_entry (hg : ContDiffAt ℝ ∞ g x) (hn : fderiv ℝ g x (y-x) < 0) :
    ∀ᶠ z : (V d × V d) × ℝ in 𝓝 ((x,y),0), 0 < z.2 → g z.1.1 = 0 →
      g (chordPoint z.1 z.2) < 0 := by
  let A := fderiv ℝ g x
  obtain ⟨ε,hε,he⟩ : ∃ ε : ℝ, 0 < ε ∧ A (y-x) + ε*‖y-x‖ < 0 := by
    have hlim : ContinuousAt (fun a : ℝ => A (y-x) + a*‖y-x‖) 0 := by fun_prop
    have hu : ∀ᶠ a in 𝓝[>] (0:ℝ), A (y-x) + a*‖y-x‖ < 0 :=
      mem_nhdsWithin_of_mem_nhds (hlim.eventually (gt_mem_nhds (by simpa using hn)))
    exact ((show ∀ᶠ a in 𝓝[>] (0:ℝ), 0 < a from self_mem_nhdsWithin).and hu).exists
  let F := fun z : (V d × V d) × ℝ => (chordPoint z.1 z.2,z.1.1)
  have hf : Tendsto F (𝓝 ((x,y),0)) (𝓝 (x,x)) := by
    simpa [F,chordPoint] using (show Continuous F by unfold F chordPoint; fun_prop).continuousAt
      (x := ((x,y),0)) |>.tendsto
  let D := fun z : (V d × V d) × ℝ => A (z.1.2 - z.1.1) + ε*‖z.1.2-z.1.1‖
  have hd : ContinuousAt D ((x,y),0) := by unfold D; fun_prop
  filter_upwards [hf.eventually ((hg.hasStrictFDerivAt (by simp)).isLittleO.bound hε),
    hd.eventually (gt_mem_nhds he)] with z h₁ h₂
  intro ht hz
  change A (z.1.2-z.1.1) + ε*‖z.1.2-z.1.1‖ < 0 at h₂
  have hc : chordPoint z.1 z.2 - z.1.1 = z.2 • (z.1.2-z.1.1) := add_sub_cancel_left _ _
  simp only [F,hz,hc,sub_zero,map_smul,smul_eq_mul,norm_smul,Real.norm_eq_abs,abs_of_pos ht] at h₁
  have hh := mul_neg_of_pos_of_neg ht h₂
  unfold A at hh
  linarith [(abs_le.mp h₁).2]

theorem segment_entry (hg : ContDiffAt ℝ ∞ g x) (hz : g x = 0)
    (hn : fderiv ℝ g x (y-x) < 0) :
    ∀ᶠ u in 𝓝 x, u ∈ segment ℝ x y → u ≠ x → g u < 0 := by
  have hne : y-x ≠ 0 := by intro e; rw [e,map_zero] at hn; exact lt_irrefl _ hn
  let t := fun u => ‖u-x‖ / ‖y-x‖
  have ht : Tendsto (fun u => ((x,y),t u)) (𝓝 x) (𝓝 ((x,y),0)) := by
    have hh : Continuous t := by unfold t; fun_prop
    exact tendsto_const_nhds.prodMk_nhds (by simpa [t] using hh.continuousAt (x := x) |>.tendsto)
  filter_upwards [ht.eventually (strict_entry hg hn)] with u hu
  rw [segment_eq_image']
  rintro ⟨a,ha,rfl⟩ hux
  have hpos : 0 < a := lt_of_le_of_ne ha.1 fun e => hux (by simp [← e])
  have he : t (x + a • (y-x)) = a := by
    simp [t,norm_smul,Real.norm_eq_abs,abs_of_pos hpos,
      mul_div_cancel_right₀ _ (norm_ne_zero_iff.mpr hne)]
  dsimp only at hu
  rw [he] at hu
  exact hu hpos hz

theorem stable_chord (ho : IsOpen Ω)
    (hx : Defining Ω x g) (hy : Defining Ω y h)
    (hn : fderiv ℝ g x (y-x) < 0) (hm : fderiv ℝ h y (x-y) < 0)
    (hseg : openSegment ℝ x y ⊆ Ω) :
    ∀ᶠ p in 𝓝 (x,y), g p.1 = 0 → h p.2 = 0 → openSegment ℝ p.1 p.2 ⊆ Ω := by
  let P := fun (p : V d × V d) (t : ℝ) =>
    g p.1 = 0 → h p.2 = 0 → t ∈ Ioo (0:ℝ) 1 → chordPoint p t ∈ Ω
  let F := fun z : (V d × V d) × ℝ => chordPoint z.1 z.2
  have hc : Continuous F := by unfold F chordPoint; fun_prop
  have hu : ∀ᶠ p in 𝓝 (x,y), ∀ t ∈ Icc (0:ℝ) 1, P p t := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro t ht
    have hf := hc.continuousAt (x := ((x,y),t))
    rcases ht.1.eq_or_lt with h₀|h₀
    · subst t
      have hl : Tendsto F (𝓝 ((x,y),0)) (𝓝 x) := by simpa [F,chordPoint] using hf.tendsto
      filter_upwards [strict_entry hx.2.2.self_of_nhds.1 hn,hl.eventually hx.2.2] with z hz he
      intro h₁ _ ht'
      exact he.2.mpr (hz ht'.1 h₁)
    rcases ht.2.eq_or_lt with h₁|h₁
    · subst t
      have hl : Tendsto F (𝓝 ((x,y),1)) (𝓝 y) := by simpa [F,chordPoint] using hf.tendsto
      let G := fun z : (V d × V d) × ℝ => (z.1.swap,1-z.2)
      have hd : Tendsto G (𝓝 ((x,y),1)) (𝓝 ((y,x),0)) := by
        simpa [G] using (show Continuous G by unfold G; fun_prop).continuousAt
          (x := ((x,y),1)) |>.tendsto
      filter_upwards [hd.eventually (strict_entry hy.2.2.self_of_nhds.1 hm),hl.eventually hy.2.2]
        with z hz he
      intro _ h₂ ht'
      apply he.2.mpr
      have hq : F z = chordPoint (G z).1 (G z).2 := by
        simp only [F,G,chordPoint,Prod.fst_swap,Prod.snd_swap]
        module
      rw [hq]
      exact hz (sub_pos.mpr ht'.2) h₂
    have hmem : F ((x,y),t) ∈ Ω :=
      hseg (by rw [openSegment_eq_image']; exact ⟨t,⟨h₀,h₁⟩,rfl⟩)
    exact (hf.eventually (ho.mem_nhds hmem)).mono fun _ hz _ _ _ => hz
  filter_upwards [hu] with p hp
  intro h₁ h₂ u hu'
  rw [openSegment_eq_image'] at hu'
  obtain ⟨t,ht,rfl⟩ := hu'
  exact hp t ⟨ht.1.le,ht.2.le⟩ h₁ h₂ ht

end MinkowskiBilliard
