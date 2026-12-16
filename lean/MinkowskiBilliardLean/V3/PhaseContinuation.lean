module

public import MinkowskiBilliardLean.V3.PhaseOpen
public import MinkowskiBilliardLean.V3.ChordSlice

/-! Continuation of polynomial identities from a single relative
neighborhood on the initial phase product to the whole family. -/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace MinkowskiBilliard.V3.Chord
open MvPolynomial

variable {d q : ℕ} {A B Ω : Set (V d)} {U : Set (State d)}
    {F : Gauge d} {Y : State d → V d} {s : State d}

theorem patch_continue (ha : algebraicPatch A) {x : V d} (hx : x ∈ A)
    {p : MvPolynomial (Fin d) ℂ}
    (h : ∀ᶠ y in 𝓝 x, y ∈ A → eval (complexPoint y) p = 0) :
    ∀ y ∈ A, eval (complexPoint y) p = 0 := by
  obtain ⟨_,g,W,hw,hg,he,hr⟩ := ha
  obtain ⟨i,hi⟩ := hr x hx
  rw [he] at hx
  let j := algebraMap ℝ ℂ
  have hd : MvPolynomial.map j g ∣ p := by
    apply patch_dvd j hg (x := fun k => x k) hx.2 hi
    have ht : Tendsto (WithLp.toLp 2 : (Fin d → ℝ) → V d)
        (𝓝 (fun k => x k)) (𝓝 x) :=
      (PiLp.continuous_toLp 2 (fun _ : Fin d => ℝ)).tendsto _
    filter_upwards [ht.eventually h,ht.eventually (hw.eventually_mem hx.1)] with y hy hy' hz
    exact hy (by rw [he]; exact ⟨hy',hz⟩)
  obtain ⟨r,rfl⟩ := hd
  intro y hy
  rw [he] at hy
  have hz : eval (fun k => y k) g = 0 := hy.2
  change eval (j ∘ fun k => y k) (MvPolynomial.map j g * r) = 0
  rw [map_mul,eval_map,← eval₂_comp,hz,map_zero,zero_mul]

theorem product_continue (ha : algebraicPatch A) (hb : algebraicPatch B)
    {x y : V d} (hx : x ∈ A) (hy : y ∈ B) {p : MvPolynomial (Vars d) ℂ}
    (h : ∀ᶠ t in 𝓝 (x,y), t ∈ A ×ˢ B → eval (twoPoints t.1 t.2) p = 0) :
    ∀ a ∈ A, ∀ b ∈ B, eval (twoPoints a b) p = 0 := by
  have h' : ∀ᶠ b in 𝓝 y, ∀ᶠ a in 𝓝 x, (a,b) ∈ A ×ˢ B → eval (twoPoints a b) p = 0 := by
    obtain ⟨ε,hε,he⟩ := Metric.eventually_nhds_iff.mp h
    filter_upwards [Metric.ball_mem_nhds y hε] with b hb'
    filter_upwards [Metric.ball_mem_nhds x hε] with a ha'
    exact he (show dist (a,b) (x,y) < ε by rw [Prod.dist_eq]; exact max_lt ha' hb')
  intro a hA
  obtain ⟨r,hr⟩ := specialize_right p a
  intro b₀ hb₀
  rw [← hr]
  refine patch_continue hb hy ?_ b₀ hb₀
  filter_upwards [h'] with b hbr hB
  obtain ⟨l,hl⟩ := specialize_left p b
  rw [hr,← hl]
  refine patch_continue ha hx ?_ _ hA
  filter_upwards [hbr] with c hc hC
  rw [hl]
  exact hc ⟨hC,hB⟩

theorem phase_continue (ha : algebraicPatch A) (hb : algebraicPatch B)
    (hbox : phase F '' U = A ×ˢ B) (hs : s ∈ U)
    (hv : Vector U (phase F) Y) {p : MvPolynomial (Fin d) ℂ}
    (h : ∀ᶠ t in 𝓝 (Y s), t ∈ Y '' U → eval (complexPoint t) p = 0) :
    ∀ y ∈ Y '' U, eval (complexPoint y) p = 0 := by
  have he (u) (hu : u ∈ U) : phase F u ∈ A ×ˢ B := hbox ▸ mem_image_of_mem _ hu
  choose l m hfm using (fun i => hv i)
  let G := fun z : State d => WithLp.toLp 2
    (fun i => eval (coord z) (l i) / eval (coord z) (m i))
  have eg (u) (hu : u ∈ U) : G (phase F u) = Y u := by
    ext i
    exact (hfm i u hu).2.symm
  have hc : Continuous (coord (d := d)) := by
    apply continuous_pi
    rintro ⟨_|_,i⟩
    · exact (PiLp.continuous_apply _ _ i).comp continuous_fst
    exact (PiLp.continuous_apply _ _ i).comp continuous_snd
  have hg : ContinuousAt G (phase F s) := by
    apply (PiLp.continuous_toLp 2 (fun _ : Fin d => ℝ)).continuousAt.comp
    apply continuousAt_pi.mpr
    intro i
    exact (((eval_smooth (l i)).continuous.comp hc).continuousAt).div
      (((eval_smooth (m i)).continuous.comp hc).continuousAt) (hfm i s hs).1
  have hw (i) : QuotientOn U (fun u j => (coord (phase F u) j : ℂ))
      (fun u => complexPoint (Y u) i) := (hv i).complexify
  obtain ⟨a,b,hq⟩ := quotient_eval (w := fun u => complexPoint (Y u)) hw p
  have hh : ∀ᶠ t in 𝓝 (phase F s), t ∈ A ×ˢ B → eval (twoPoints t.1 t.2) a = 0 := by
    rw [← eg s hs] at h
    filter_upwards [hg.eventually h] with z hz hz'
    rw [← hbox] at hz'
    obtain ⟨u,hu,rfl⟩ := hz'
    rw [eg u hu] at hz
    have hz0 := hz (mem_image_of_mem _ hu)
    obtain ⟨hn,eq⟩ := hq u hu
    exact (div_eq_zero_iff.mp (eq.symm.trans hz0)).resolve_right hn
  rintro _ ⟨u,hu,rfl⟩
  have h₀ := product_continue ha hb (he s hs).1 (he s hs).2 hh _ (he u hu).1 _ (he u hu).2
  exact (hq u hu).2.trans (by rw [show eval (fun i => (coord (phase F u) i : ℂ)) a = 0 from h₀,zero_div])

end MinkowskiBilliard.V3.Chord
