module

public import MinkowskiBilliardLean.V3.ReflectionJet

@[expose] public section
noncomputable section
open Set Filter Topology Function Real
open scoped ContDiff RealInnerProductSpace
namespace MinkowskiBilliard.V3.Triangle.Regular.Edge

open Tilt

variable {E F G H : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup H] [NormedSpace ℝ H]

def At (x : E) := along ×ˢ 𝓝 x

def Lim (f : ℕ → E → F) (g : E → F) (x : E) :=
  Tendsto (fun p : ℕ × E => f p.1 p.2) (At x) (𝓝 (g x))

structure One (f : ℕ → E → F) (g : E → F) (x : E) : Prop where
  smooth : ∀ᶠ p in At x, DifferentiableAt ℝ (f p.1) p.2
  base : DifferentiableAt ℝ g x
  near : ∀ᶠ t in 𝓝 x, DifferentiableAt ℝ g t
  val : Lim f g x
  slope : Lim (fun i => fderiv ℝ (f i)) (fderiv ℝ g) x

structure TwoD (f : ℕ → E → F) (g : E → F) (x : E)  : Prop extends One f g x where
  next : One (fun i => fderiv ℝ (f i)) (fderiv ℝ g) x

variable {f : ℕ → E → F} {g : E → F} {x : E}
  {u : ℕ → E → G} {v : E → G} {w : ℕ → F → G} {z : F → G}

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
theorem Lim.map (h : Lim f g x) :
    Tendsto (fun p : ℕ × E => (p.1,f p.1 p.2)) (At x) (At (g x)) :=
  tendsto_fst.prodMk h

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
theorem Lim.onSeq (h : Lim f g x) {q : ℕ → E} (hq : Tendsto q along (𝓝 x)) :
    Tendsto (fun i => f i (q i)) along (𝓝 (g x)) :=
  Tendsto.comp h (tendsto_id.prodMk hq)

theorem One.comp (a : One w z (g x)) (b : One f g x) :
    One (fun i t => w i (f i t)) (fun t => z (g t)) x := by
  have hs := b.val.map.eventually a.smooth
  refine ⟨?_,a.base.comp x b.base,?_,Tendsto.comp a.val b.val.map,?_⟩
  · filter_upwards [hs,b.smooth] with p hp hq using hp.comp _ hq
  · filter_upwards [b.base.continuousAt.eventually a.near,b.near] with t h k using h.comp _ k
  have hc : Continuous (fun p : (F →L[ℝ] G) × (E →L[ℝ] F) => p.1.comp p.2) :=
    continuous_fst.clm_comp continuous_snd
  unfold Lim
  erw [(a.base.hasFDerivAt.comp x b.base.hasFDerivAt).fderiv]
  apply ((hc.tendsto _).comp ((Tendsto.comp a.slope b.val.map).prodMk_nhds b.slope)).congr'
  filter_upwards [hs,b.smooth] with p hp hq
  exact (hp.hasFDerivAt.comp _ hq.hasFDerivAt).fderiv.symm

theorem One.pair (a : One f g x) (b : One u v x) :
    One (fun i t => (f i t,u i t)) (fun t => (g t,v t)) x := by
  refine ⟨?_,a.base.prodMk b.base,?_,Tendsto.prodMk_nhds a.val b.val,?_⟩
  · filter_upwards [a.smooth,b.smooth] with p hp hq using hp.prodMk hq
  · filter_upwards [a.near,b.near] with t h k using h.prodMk k
  have hc : Continuous (fun p : (E →L[ℝ] F) × (E →L[ℝ] G) => p.1.prod p.2) :=
    (ContinuousLinearMap.prodL (𝕜 := ℝ) (E := E) (F := F) (G := G) ℝ).continuous
  unfold Lim
  rw [(a.base.hasFDerivAt.prodMk b.base.hasFDerivAt).fderiv]
  apply ((hc.tendsto _).comp (Tendsto.prodMk_nhds a.slope b.slope)).congr'
  filter_upwards [a.smooth,b.smooth] with p hp hq
  exact (hp.hasFDerivAt.prodMk hq.hasFDerivAt).fderiv.symm

theorem One.fixed (h : ContDiffAt ℝ 1 g x) : One (fun _ => g) g x := by
  refine ⟨?_,h.differentiableAt one_ne_zero,(h.eventually (by simp)).mono fun _ k => k.differentiableAt one_ne_zero,h.continuousAt.tendsto.comp tendsto_snd,
    (h.continuousAt_fderiv one_ne_zero).tendsto.comp tendsto_snd⟩
  filter_upwards [(tendsto_snd (f := along)).eventually (h.eventually (by simp))] with p hp
  exact hp.differentiableAt one_ne_zero

theorem One.change (a : One f g x) {f' : ℕ → E → F} {g' : E → F}
    (hf : ∀ᶠ p in At x, f p.1 p.2 = f' p.1 p.2) (hg : g =ᶠ[𝓝 x] g') :
    One f' g' x := by
  obtain ⟨s,hs,t,ht,he⟩ := mem_prod_iff.mp hf
  have hh : ∀ᶠ p in At x, f p.1 =ᶠ[𝓝 p.2] f' p.1 := by
    filter_upwards [tendsto_fst.eventually hs,tendsto_snd.eventually (eventually_eventually_nhds.mpr ht)]
      with p hp hq
    filter_upwards [hq] with y hy using he (show (p.1,y) ∈ s ×ˢ t from ⟨hp,hy⟩)
  refine ⟨?_,a.base.congr_of_eventuallyEq hg.symm,?_,?_,?_⟩
  · filter_upwards [hh,a.smooth] with p h k using k.congr_of_eventuallyEq h.symm
  · filter_upwards [a.near,eventually_eventually_nhds.mpr hg] with t h k using h.congr_of_eventuallyEq (EventuallyEq.symm k)
  · unfold Lim; rw [← hg.eq_of_nhds]; exact Tendsto.congr' hf a.val
  unfold Lim; rw [← hg.fderiv_eq]
  exact Tendsto.congr' (hh.mono fun _ h => h.fderiv_eq) a.slope

theorem TwoD.comp (a : TwoD w z (g x)) (b : TwoD f g x) :
    TwoD (fun i t => w i (f i t)) (fun t => z (g t)) x := by
  refine ⟨a.toOne.comp b.toOne,?_⟩
  have hp : ContDiff ℝ 1 (fun p : (F →L[ℝ] G) × (E →L[ℝ] F) => p.1.comp p.2) :=
    contDiff_fst.clm_comp contDiff_snd
  apply ((One.fixed hp.contDiffAt).comp ((a.next.comp b.toOne).pair b.next)).change
  · filter_upwards [b.val.map.eventually a.smooth,b.smooth] with p h k
    exact (h.hasFDerivAt.comp _ k.hasFDerivAt).fderiv.symm
  filter_upwards [b.base.continuousAt.eventually a.near,b.near] with t h k
  exact (h.hasFDerivAt.comp _ k.hasFDerivAt).fderiv.symm

theorem TwoD.pair (a : TwoD f g x) (b : TwoD u v x) :
    TwoD (fun i t => (f i t,u i t)) (fun t => (g t,v t)) x := by
  refine ⟨a.toOne.pair b.toOne,?_⟩
  apply ((One.fixed (ContinuousLinearMap.prodL (𝕜 := ℝ) (E := E) (F := F) (G := G) ℝ).contDiff.contDiffAt).comp
    (a.next.pair b.next)).change
  · filter_upwards [a.smooth,b.smooth] with p h k
    exact (h.hasFDerivAt.prodMk k.hasFDerivAt).fderiv.symm
  filter_upwards [a.near,b.near] with t h k
  exact (h.hasFDerivAt.prodMk k.hasFDerivAt).fderiv.symm

theorem TwoD.fixed (h : ContDiffAt ℝ 2 g x) : TwoD (fun _ => g) g x :=
  ⟨One.fixed (h.of_le (by norm_num)),One.fixed (h.fderiv_right (by norm_num))⟩
end MinkowskiBilliard.V3.Triangle.Regular.Edge
