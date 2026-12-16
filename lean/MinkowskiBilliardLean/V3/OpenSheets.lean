module

public import MinkowskiBilliardLean.V3.IndependentTriangles
public import MinkowskiBilliardLean.V3.MovingSheets

/-! Recenter a free collision chart and all its contact graphs on an open family. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff
namespace MinkowskiBilliard.V3.Planar

variable {F : Gauge 2} {Ω : Set P} {s : State 2} {b : Axis} {f : Arcs} {S : P → State 2}

theorem param_diff (a x y : P) (k : Bool) :
    param x k y = param a k y - param a k x := by
  rw [param,param,param,← map_sub,sub_sub_sub_cancel_right]

theorem GraphAt.recenter_near {A : Set P} {x : P} {k : Bool} {g : ℝ → ℝ}
    (h : GraphAt A x k g) :
    ∀ᶠ y in 𝓝 x, y ∈ A → GraphAt A y k (recenter g (param x k y)) := by
  have ht : Tendsto (param x k) (𝓝 x) (𝓝 0) :=
    ((param_smooth _ _).continuous.tendsto x).mono_right (by simp [param])
  filter_upwards [eventually_eventually_nhds.mpr h.2.2.2,
    ht.eventually (eventually_eventually_nhds.mpr h.2.2.1)] with y hy hs ha
  refine ⟨ha,by simp [recenter],?_,?_⟩
  · have ht' : Tendsto (fun t => param x k y + t) (𝓝 0) (𝓝 (param x k y)) :=
      (continuous_const.add continuous_id |>.tendsto 0).mono_right (by simp)
    filter_upwards [ht'.eventually hs] with t hh
    exact contDiffAt_const.add (hh.comp t (contDiffAt_const.add contDiffAt_id))
  have he := hy.self_of_nhds.mp ha
  filter_upwards [hy] with z hz
  simp only [← axis_apply] at he hz ⊢
  change param x (!k) y = g (param x k y) at he
  change z ∈ A ↔ param y (!k) z = recenter g (param x k y) (param y k z)
  change z ∈ A ↔ param x (!k) z = g (param x k z) at hz
  rw [hz,param_diff x y z k,param_diff x y z (!k),he,recenter,add_sub_cancel,
    sub_eq_add_neg,add_comm (-(g _)),add_left_inj]

def SeparateRates (u : Surface) (x : P) :=
  Pairwise fun i j => ∃ v, fderiv ℝ (u j) x v = 0 ∧ fderiv ℝ (u i) x v ≠ 0

theorem SeparateRates.near {u : Surface} (h : SeparateRates u 0)
    (hu : ∀ i, ContDiffAt ℝ ∞ (u i) 0) : ∀ᶠ x in 𝓝 0, SeparateRates u x := by
  unfold SeparateRates Pairwise
  apply eventually_all.mpr
  intro i
  apply eventually_all.mpr
  intro j
  by_cases hij : i = j
  · exact Eventually.of_forall fun _ hn => (hn hij).elim
  obtain ⟨v,hv,hv'⟩ := h hij
  obtain ⟨w,hw,hw'⟩ := h (Ne.symm hij)
  let V := fun x => fderiv ℝ (u j) x w • v - fderiv ℝ (u j) x v • w
  have hc (k : Idx) := (hu k).continuousAt_fderiv (by simp)
  have hh : ContinuousAt (fun x => fderiv ℝ (u i) x (V x)) 0 :=
    (hc i).clm_apply (((hc j).clm_apply continuousAt_const).smul continuousAt_const |>.sub
      (((hc j).clm_apply continuousAt_const).smul continuousAt_const))
  have hn : fderiv ℝ (u i) 0 (V 0) ≠ 0 := by
    simp only [V,hv,zero_smul,sub_zero,map_smul,smul_eq_mul]
    exact mul_ne_zero hw' hv'
  filter_upwards [hh.eventually (eventually_ne_nhds hn)] with x hx _
  exact ⟨V x,by simp [V,mul_comm],hx⟩

def translated (S : P → State 2) (x y : P) := S (x+y)

theorem shifted_parameters (F : Gauge 2) (Ω : Set P) (s : State 2) (b : Axis)
    (S : P → State 2) (x y : P) (i : Idx) :
    parameters F Ω (S x) b (translated S x) i y =
      parameters F Ω s b S i (x+y) - parameters F Ω s b S i x := by
  unfold parameters
  split
  · simp only [← axis_apply,map_add,add_sub_cancel_left]
  exact param_diff _ _ _ _

theorem shifted_rate (F : Gauge 2) (Ω : Set P) (s : State 2) (b : Axis)
    (S : P → State 2) (x : P) (i : Idx) (hd : DifferentiableAt ℝ (parameters F Ω s b S i) x) :
    rate (parameters F Ω (S x) b (translated S x)) i =
      fderiv ℝ (parameters F Ω s b S i) x := by
  let u := parameters F Ω s b S i
  have hh : HasFDerivAt u (fderiv ℝ u x) (x+0) := by rw [add_zero]; exact hd.hasFDerivAt
  have he := (hh.comp (f := fun y => x+y) 0 ((hasFDerivAt_id _).const_add x)).sub_const (u x)
  exact (he.congr_of_eventuallyEq (Eventually.of_forall
    fun y => shifted_parameters F Ω s b S x y i)).fderiv

structure OpenSheet (F : Gauge 2) (Ω : Set P) (s : State 2) (b : Axis)
    (f : Arcs) (S : P → State 2) : Prop extends FlatChart F Ω s b S where
  graphs : LocalGraphs F Ω s b f
  sep : SeparateRates (parameters F Ω s b S) 0
  family : ∀ᶠ y in 𝓝 0, S y ∈ triangles F Ω

namespace OpenSheet
variable (h : OpenSheet F Ω s b f S)
include h

theorem independent (hf : FlatReturn F Ω s) : Independent F Ω s := by
  intro c g hg
  obtain ⟨T,h0,hd,hr,hv⟩ := free_chart h.norm h.domain h.tri hg hf
  have ht : FlatChart F Ω s c T := ⟨h.norm,h.domain,h.tri,h0,hd,hr,hv⟩
  refine ⟨T,ht,?_⟩
  have ht' : FlatChart F Ω (S 0) c T := by rwa [h.base]
  have hg' : LocalGraphs F Ω (S 0) c g := by rwa [h.base]
  obtain ⟨L,hL⟩ := FlatChart.transfer h.smooth (h.read.mono fun _ hh => hh.1) hg' ht'
  rw [h.base] at hL
  intro i j hij
  obtain ⟨v,hv,hv'⟩ := h.sep hij
  exact ⟨L v,(hL _ _).mpr ((h.rate_zero h.graphs j v).mp hv),
    mt (hL _ _).mp (mt (h.rate_zero h.graphs i v).mpr hv')⟩

theorem near_graphs :
    ∀ᶠ x in 𝓝 0, LocalGraphs F Ω (S x) b
      (fun i => recenter (f i) (parameters F Ω s b S i x)) := by
  unfold LocalGraphs
  apply eventually_all.mpr
  intro i
  have ht : Tendsto (fun y => atContact F Ω (S y) i) (𝓝 0) (𝓝 (atContact F Ω s i)) :=
    (h.smooth_contact i).continuousAt.tendsto.mono_right (by rw [h.base])
  filter_upwards [ht.eventually (h.graphs i).recenter_near,h.param_near i,h.family] with x hx he ht'
  rw [he]
  exact hx (phasePoint_mem h.norm (regular_step ht' i.1.isLt).1 _)

omit h in
theorem read_shift {x : P} (hr : ∀ᶠ z in 𝓝 x, S z ∈ outgoing F Ω ∧
    readPair (atContact F Ω s) b F (S z) = z) :
    ∀ᶠ y in 𝓝 0, translated S x y ∈ outgoing F Ω ∧
      readPair (atContact F Ω (S x)) b F (translated S x y) = y := by
  have ht : Tendsto (fun y => x+y) (𝓝 0) (𝓝 x) :=
    (continuous_const.add continuous_id |>.tendsto 0).mono_right (by simp)
  filter_upwards [ht.eventually hr] with y hh
  refine ⟨hh.1,?_⟩
  have he : readPair (atContact F Ω (S x)) b F (translated S x y) =
      readPair (atContact F Ω s) b F (S (x+y)) - readPair (atContact F Ω s) b F (S x) := by
    ext i
    fin_cases i
    · exact param_diff _ _ _ _
    exact param_diff _ _ _ _
  rw [he,hh.2,hr.self_of_nhds.2,add_sub_cancel_left]

theorem nearby :
    ∀ᶠ x in 𝓝 0, OpenSheet F Ω (S x) b
      (fun i => recenter (f i) (parameters F Ω s b S i x)) (translated S x) ∧
      ∀ i, DifferentiableAt ℝ (parameters F Ω s b S i) x := by
  let u := parameters F Ω s b S
  have hu := (h.regular h.graphs).smooth
  have hd : ∀ᶠ x in 𝓝 0, ∀ i, DifferentiableAt ℝ (u i) x :=
    eventually_all.mpr fun i =>
      (((hu i).of_le (show (1 : ℕ∞ω) ≤ ∞ by simp)).eventually (by simp)).mono
        fun _ hh => hh.differentiableAt (by simp)
  have hc : ∀ᶠ x in 𝓝 0, ContinuousAt S x :=
    ((h.smooth.of_le (show (0 : ℕ∞ω) ≤ ∞ by simp)).eventually (by simp)).mono
      fun _ hh => hh.continuousAt
  filter_upwards [h.near_graphs,eventually_eventually_nhds.mpr h.read,
    eventually_eventually_nhds.mpr h.family,h.sep.near hu,hd,hc] with x hg hr ht hs hd' hc'
  have hm : Tendsto (fun y => x+y) (𝓝 0) (𝓝 x) :=
    (continuous_const.add continuous_id |>.tendsto 0).mono_right (by simp)
  have ha : Tendsto (translated S x) (𝓝 0) (𝓝 (S x)) := hc'.tendsto.comp hm
  have hf : ∀ᶠ y in 𝓝 0, translated S x y ∈ triangles F Ω := hm.eventually ht
  have hr' := read_shift hr
  have hs' : ContDiffAt ℝ ∞ (translated S x) 0 := by
    obtain ⟨W,hw,he⟩ := read_inverse h.norm hr.self_of_nhds.1 hg
    apply hw.congr_of_eventuallyEq
    filter_upwards [hr',ha.eventually he] with y hy hy'
    have hh := hy' hy.1
    rwa [hy.2,eq_comm] at hh
  have hv (n) : VanishThrough (fun y => (billiard F Ω)^[3] (translated S x y) -
      translated S x y) 0 n := by
    have hz : (fun y => (billiard F Ω)^[3] (translated S x y) - translated S x y) =ᶠ[𝓝 0]
        fun _ => 0 := hf.mono fun _ hy => sub_eq_zero.mpr hy.2.1
    intro j _
    rw [iteratedFDeriv_eq_of_eventuallyEq hz]
    simp
  refine ⟨⟨⟨h.norm,h.domain,ht.self_of_nhds,by simp [translated],hs',hr',hv⟩,hg,?_,hf⟩,hd'⟩
  intro i j hij
  change ∃ v, rate _ j v = 0 ∧ rate _ i v ≠ 0
  rw [shifted_rate _ _ s _ _ _ j (hd' j),shifted_rate _ _ s _ _ _ i (hd' i)]
  exact hs hij

end OpenSheet
end MinkowskiBilliard.V3.Planar
