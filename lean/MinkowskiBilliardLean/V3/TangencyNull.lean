module

public import MinkowskiBilliardLean.V3.FrozenTangency

/-! A nonzero tangent field of the reflection form has a null critical locus. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function MeasureTheory
open scoped ContDiff
namespace MinkowskiBilliard.V3.Planar.Projective

variable {X Y : ℝ → P} {a : ℝ} {Ω : Set P}

theorem target_punctured {L M : P →L[ℝ] ℝ} (hi : ∀ v, L v = 0 → M v = 0 → v = 0)
    (ht : Table Ω) (hp : Positive Ω)
    (hy : ∀ᶠ t in 𝓝 a, Y t ∈ frontier Ω)
    (hs : ContDiffAt ℝ ∞ Y a) (hn : deriv Y a ≠ 0)
    (o : P) {g : ℝ → ℝ} {b c d : ℝ} (hg : Normalized g b c d) :
    ∀ᶠ t in 𝓝[≠] a, ∀ z B r u : ℝ, z ≠ 0 →
      ∃ m ≤ 5, iteratedDeriv m (field g (L (Y t-o)) (M (Y t-o)) z B r u) 0 ≠ 0 := by
  obtain ⟨k,f,hf⟩ := graph_exists ht hy.self_of_nhds
  let p := param (Y a) k ∘ Y
  have hp0 : p a = 0 := by simp [p,param]
  have hv : Tendsto p (𝓝 a) (𝓝 0) :=
    ((param_smooth _ _).continuous.continuousAt.comp hs.continuousAt).tendsto.mono_right
      (by rw [comp_apply,show param (Y a) k (Y a) = 0 from hp0])
  have he : ∀ᶠ t in 𝓝 a, arc (Y a) k f (p t) = Y t := by
    filter_upwards [hy,hs.continuousAt.eventually hf.localArc] with t h h'
    exact (h' h).atPoint
  have hn' : ∀ᶠ t in 𝓝[≠] a, p t ≠ 0 := by
    by_contra h
    apply hn
    apply deriv_zero_of_frequently_const (c := Y a)
    have hh : ∃ᶠ t in 𝓝[≠] a, p t = 0 := h
    exact (hh.and_eventually (he.filter_mono nhdsWithin_le_nhds)).mono fun t ht => by
      rw [← ht.2,ht.1]; simp [arc,hf.2.1]
  have hpt : Tendsto p (𝓝[≠] a) (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hv.mono_left nhdsWithin_le_nhds,hn'⟩
  filter_upwards [hpt.eventually (curved_target hi hp hf o hg),he.filter_mono nhdsWithin_le_nhds]
    with t h h'
  simpa only [xy,h'] using h

variable {D : Set Plane} {f : Plane → Record}

structure Tangency (Ω : Set P) (X Y : ℝ → P) (f : Plane → Record) (a : Plane) : Prop where
  source : X a.1 ∈ frontier Ω
  target : Y a.2 ∈ frontier Ω
  xs : ContDiffAt ℝ ∞ X a.1
  ys : ContDiffAt ℝ ∞ Y a.2
  xn : deriv X a.1 ≠ 0
  yn : deriv Y a.2 ≠ 0
  smooth : ContDiffAt ℝ ∞ f a
  nonzero : vector (Y a.2-X a.1) (deriv Y a.2) (f a) (dy f a) ≠ 0
  tangent : ∃ k : ℝ, k • deriv X a.1 = vector (Y a.2-X a.1) (deriv Y a.2) (f a) (dy f a)

theorem tangent_null (ht : Table Ω) (hp : Positive Ω) (hD : IsOpen D)
    (h : ∀ a ∈ D, Tangency Ω X Y f a) :
    volume {a ∈ D | dx f a = 0} = 0 := by
  apply critical_null hD (fun a ha => (h a ha).smooth)
  intro a ha _ _
  have hv : ∀ᶠ y in 𝓝 a.2, (a.1,y) ∈ D :=
    (continuousAt_const.prodMk_nhds continuousAt_id).eventually (hD.mem_nhds ha)
  have hx : ∀ᶠ t in 𝓝 a.1, (t,a.2) ∈ D :=
    (continuousAt_id.prodMk_nhds continuousAt_const).eventually (hD.mem_nhds ha)
  obtain ⟨k,q,hq⟩ := graph_exists ht (h a ha).source
  obtain ⟨L,M,g,b,c,d,hi,hg,hg',he⟩ := normalize_arc hp hq
  have he' : ∀ᶠ t in 𝓝 a.1, M (X t - X a.1) = g (L (X t - X a.1)) := by
    filter_upwards [hx,(h a ha).xs.continuousAt.eventually he] with t hd he
    exact he (h _ hd).source
  have hf := target_punctured hi ht hp (Y := Y) (hv.mono fun _ hd => (h _ hd).target)
    (h a ha).ys (h a ha).yn (X a.1) hg
  filter_upwards [hf] with y hy hd hz hz'
  have hs : ∀ᶠ p in 𝓝 (a.1,y), ContDiffAt ℝ ∞ f p :=
    (eventually_mem_set.mpr (hD.mem_nhds hd)).mono fun _ hm => (h _ hm).smooth
  have ht' : ∀ᶠ t in 𝓝 a.1, (t,y) ∈ D :=
    (continuousAt_id.prodMk_nhds continuousAt_const).eventually (hD.mem_nhds hd)
  obtain ⟨z,B,r,u,hn,heq⟩ := field_of_frozen hi hg hs hz hz'
    (X := X) (hx.mono fun _ hm => ⟨(h _ hm).xs,(h _ hm).xn⟩)
    hg' he' (h _ hd).nonzero (ht'.mono fun _ hm => (h _ hm).tangent)
  obtain ⟨m,hm,hm'⟩ := hy z B r u hn
  exact hm' (heq m hm)

end MinkowskiBilliard.V3.Planar.Projective
