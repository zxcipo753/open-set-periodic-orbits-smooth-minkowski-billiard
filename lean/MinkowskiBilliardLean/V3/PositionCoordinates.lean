module

public import MinkowskiBilliardLean.V3.FlightTangency

/-! Local coordinates given by two successive impacts on a planar table. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function MeasureTheory
open scoped ContDiff
namespace MinkowskiBilliard.V3.Planar.Projective

abbrev Coord := Parameters 2

variable {Ω : Set P} {F : Gauge 2} {A B p q : Coord → P} {x : Coord}

theorem image_null {D : Set Plane} {R : Plane → Coord}
    (hd : ∀ a ∈ D, ContDiffAt ℝ ∞ R a) (hz : volume D = 0) : volume (R '' D) = 0 := by
  let f := fun a : Coord => R (a 0,a 1)
  have hn := (volume_preserving_finTwoArrow ℝ).preimage_null hz
  have hf : DifferentiableOn ℝ f (MeasurableEquiv.finTwoArrow ⁻¹' D) := by
    intro a ha
    exact ((hd (a 0,a 1) ha).differentiableAt (by simp) |>.comp a
      ((differentiableAt_apply 0 a).prodMk (differentiableAt_apply 1 a))).differentiableWithinAt
  refine measure_mono_null ?_ (addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume hf hn)
  rintro _ ⟨a,ha,rfl⟩
  exact ⟨![a.1,a.2],ha,rfl⟩

theorem local_inverse {T : Coord → Plane} (ht : T x = 0)
    (hs : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ T y)
    (hi : ∀ v, fderiv ℝ T x v = 0 → v = 0) :
    ∃ R : Plane → Coord, R 0 = x ∧ (∀ᶠ y in 𝓝 x, R (T y) = y) ∧
      ∀ᶠ a in 𝓝 0, ContDiffAt ℝ ∞ R a ∧ T (R a) = a := by
  let S := fun z => T (x+z)
  have h0 : S 0 = 0 := by simp [S,ht]
  have ht' : Tendsto (fun z => x+z) (𝓝 0) (𝓝 x) :=
    (continuous_const.add continuous_id |>.tendsto 0).mono_right (by simp)
  have hs' : ∀ᶠ z in 𝓝 0, ContDiffAt ℝ ∞ S z :=
    (ht'.eventually hs).mono fun z h => h.comp z (contDiffAt_const.add contDiffAt_id)
  have hi' (v) (hv : fderiv ℝ S 0 v = 0) : v = 0 := by
    have hd : ContDiffAt ℝ ∞ T (x+0) := by rw [add_zero]; exact hs.self_of_nhds
    have he := ((hd.differentiableAt (by simp)).hasFDerivAt.comp (f := fun y => x+y)
      0 ((hasFDerivAt_id _).const_add x)).fderiv
    apply hi
    change fderiv ℝ (T ∘ fun y => x+y) 0 v = 0 at hv
    rw [he,ContinuousLinearMap.comp_apply,ContinuousLinearMap.id_apply,add_zero] at hv
    exact hv
  obtain ⟨R,hr,hl,he⟩ := Caps.inverse_germ h0 hs' (by simp [Coord,Parameters,Plane,Module.finrank_prod]) hi'
  refine ⟨fun a => x+R a,by simp [hr],?_,he.mono fun _ h => ⟨contDiffAt_const.add h.1,h.2⟩⟩
  have hsub : Tendsto (fun y => y-x) (𝓝 x) (𝓝 0) :=
    (continuous_id.sub continuous_const |>.tendsto x).mono_right (by simp)
  filter_upwards [hsub.eventually hl] with y hy
  simpa [S] using congrArg (fun z => x+z) hy

theorem param_regular {k : Bool} {f : ℝ → ℝ} (h : GraphAt (frontier Ω) (A x) k f)
    (ha : ContDiffAt ℝ ∞ A x) (hm : ∀ᶠ y in 𝓝 x, A y ∈ frontier Ω)
    (v : Coord) (hv : fderiv ℝ (param (A x) k ∘ A) x v = 0) :
    fderiv ℝ A x v = 0 := by
  let g := param (A x) k ∘ A
  have hs : ContDiffAt ℝ ∞ (arc (A x) k f) (g x) := by
    rw [show g x = 0 by simp [g,param]]; exact arc_smooth h
  have he : A =ᶠ[𝓝 x] arc (A x) k f ∘ g := by
    filter_upwards [hm,ha.continuousAt.eventually h.localArc] with y hy hy'
    exact (hy' hy).atPoint.symm
  have hd := (param_smooth (A x) k).contDiffAt.comp x ha
  rw [he.fderiv_eq,fderiv_comp _ (hs.differentiableAt (by simp)) (hd.differentiableAt (by simp)),
    ContinuousLinearMap.comp_apply]
  exact (congrArg (fderiv ℝ (arc (A x) k f) (g x)) hv).trans (map_zero _)

theorem regular_arc {k : Bool} {f : ℝ → ℝ} {o : P} (h : GraphAt (frontier Ω) o k f) :
    ∀ᶠ t in 𝓝 0, ContDiffAt ℝ ∞ (arc o k f) t ∧ deriv (arc o k f) t ≠ 0 := by
  filter_upwards [h.2.2.1] with t ht
  refine ⟨contDiffAt_const.add ((contDiffAt_id.smul contDiffAt_const).add
    (ht.smul contDiffAt_const)),?_⟩
  rw [(arc_deriv o k ht).deriv]
  intro hz
  have h1 : axisMap k (velocity k (deriv f t)) = 1 := by cases k <;> simp [axisMap,velocity,basisVec]
  rw [hz,map_zero] at h1
  exact zero_ne_one h1

structure Observed (F : Gauge 2) (Ω : Set P) (A B p q : Coord → P) (x : Coord) : Prop where
  first : ContDiffAt ℝ ∞ A x
  second : ContDiffAt ℝ ∞ B x
  after : ContDiffAt ℝ ∞ p x
  before : ContDiffAt ℝ ∞ q x
  steps : ∃ i j k, Step F Ω i j ∧ Step F Ω j k ∧ A x = j.1 ∧ B x = k.1 ∧
    p x = momVector F j.2 ∧ q x = momVector F i.2

theorem Observed.mem (h : Observed F Ω A B p q x) :
    A x ∈ frontier Ω ∧ B x ∈ frontier Ω := by
  obtain ⟨i,j,k,-,hj,ha,hb,-⟩ := h.steps
  rw [ha,hb]; exact ⟨hj.1.1,hj.2.1.1⟩

theorem two_positions (ht : Table Ω) (h : ∀ᶠ y in 𝓝 x, Observed F Ω A B p q y)
    (hi : ∀ v, fderiv ℝ A x v = 0 → fderiv ℝ B x v = 0 → v = 0) :
    ∃ (X Y : ℝ → P) (R : Plane → Coord) (T : Coord → Plane),
      T x = 0 ∧ ContinuousAt T x ∧ (∀ᶠ y in 𝓝 x, R (T y) = y) ∧
      ∀ᶠ a in 𝓝 0, ContDiffAt ℝ ∞ R a ∧ Observed F Ω A B p q (R a) ∧
        B (R a) = Y a.2 ∧ TwoSteps F Ω X Y (p ∘ R) (q ∘ R) a := by
  obtain ⟨k,f,hf⟩ := graph_exists ht h.self_of_nhds.mem.1
  obtain ⟨l,g,hg⟩ := graph_exists ht h.self_of_nhds.mem.2
  let T := fun y => (param (A x) k (A y),param (B x) l (B y))
  have h₀ : T x = 0 := by simp [T,param]
  have hs : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ T y := h.mono fun y hy =>
    ((param_smooth _ _).contDiffAt.comp y hy.first).prodMk ((param_smooth _ _).contDiffAt.comp y hy.second)
  have hi' (v) (hv : fderiv ℝ T x v = 0) : v = 0 := by
    have hd := (hs.self_of_nhds.differentiableAt (by simp)).hasFDerivAt
    apply hi
    · apply param_regular hf h.self_of_nhds.first (h.mono fun _ hy => hy.mem.1)
      exact (DFunLike.congr_fun hd.fst.fderiv v).trans (congrArg Prod.fst hv)
    apply param_regular hg h.self_of_nhds.second (h.mono fun _ hy => hy.mem.2)
    exact (DFunLike.congr_fun hd.snd.fderiv v).trans (congrArg Prod.snd hv)
  obtain ⟨R,hr,hl,he⟩ := local_inverse h₀ hs hi'
  have hR : Tendsto R (𝓝 0) (𝓝 x) :=
    he.self_of_nhds.1.continuousAt.tendsto.mono_right (by rw [hr])
  refine ⟨arc (A x) k f,arc (B x) l g,R,T,h₀,hs.self_of_nhds.continuousAt,hl,?_⟩
  filter_upwards [he,hR.eventually h,hR.eventually
    (h.self_of_nhds.first.continuousAt.eventually hf.localArc),hR.eventually
    (h.self_of_nhds.second.continuousAt.eventually hg.localArc),
    (continuous_fst.tendsto (0:Plane)).eventually (regular_arc hf),
    (continuous_snd.tendsto (0:Plane)).eventually (regular_arc hg)] with a ha hm h₁ h₂ hx hy
  have hx' := (h₁ hm.mem.1).atPoint
  have hy' := (h₂ hm.mem.2).atPoint
  rw [show param (A x) k (A (R a)) = a.1 from congrArg Prod.fst ha.2] at hx'
  rw [show param (B x) l (B (R a)) = a.2 from congrArg Prod.snd ha.2] at hy'
  refine ⟨ha.1,hm,hy'.symm,hx.1,hy.1,hx.2,hy.2,hm.after.comp a ha.1,hm.before.comp a ha.1,?_⟩
  rw [hx',hy']
  exact hm.steps

def Separated (B q : Coord → P) (y : Coord) :=
  ∃ v, fderiv ℝ B y v = 0 ∧ fderiv ℝ q y v ≠ 0

theorem separated_local (hF : SmoothNorm F) (ht : Table Ω) (hp : Positive Ω)
    (h : ∀ᶠ y in 𝓝 x, Observed F Ω A B p q y)
    (hi : ∀ v, fderiv ℝ A x v = 0 → fderiv ℝ B x v = 0 → v = 0) :
    ∃ N : Set Coord, volume N = 0 ∧ ∀ᶠ y in 𝓝 x, ¬ Separated B q y → y ∈ N := by
  obtain ⟨X,Y,R,T,h₀,hc,hl,he⟩ := two_positions ht h hi
  obtain ⟨D,hD,ho,hd⟩ := mem_nhds_iff.mp he
  have hh (a) (ha : a ∈ D) := (show ContDiffAt ℝ ∞ R a ∧ Observed F Ω A B p q (R a) ∧
      B (R a) = Y a.2 ∧ TwoSteps F Ω X Y (p ∘ R) (q ∘ R) a from hD ha)
  have hn := two_steps_null hF ht hp ho (fun a ha => (hh a ha).2.2.2)
  refine ⟨_,image_null (fun a ha => (hh a ha.1).1) hn,?_⟩
  have hv : ∀ᶠ y in 𝓝 x, T y ∈ D := hc.eventually (ho.mem_nhds (h₀.symm ▸ hd))
  filter_upwards [hl,hv] with y hl' hy hn'
  refine ⟨T y,⟨hy,?_⟩,hl'⟩
  let a := T y
  have ha := hh a hy
  have hB : dx (B ∘ R) a = 0 := by
    have he' : (fun t => B (R (t,a.2))) =ᶠ[𝓝 a.1] fun _ => Y a.2 := by
      have ht' : ∀ᶠ t in 𝓝 a.1, (t,a.2) ∈ D :=
        (continuousAt_id.prodMk_nhds continuousAt_const).eventually (ho.mem_nhds hy)
      exact ht'.mono fun _ ht => (hh _ ht).2.2.1
    exact (has_dx (ha.2.1.second.comp a ha.1)).unique
      ((hasDerivAt_const _ _).congr_of_eventuallyEq he')
  unfold dx at hB ⊢
  rw [fderiv_comp _ (ha.2.1.second.differentiableAt (by simp)) (ha.1.differentiableAt (by simp)),
    ContinuousLinearMap.comp_apply,show R a = y from hl'] at hB
  rw [fderiv_comp _ (ha.2.1.before.differentiableAt (by simp)) (ha.1.differentiableAt (by simp)),
    ContinuousLinearMap.comp_apply,hl']
  exact not_not.mp fun hn => hn' ⟨_,hB,hn⟩

end MinkowskiBilliard.V3.Planar.Projective
