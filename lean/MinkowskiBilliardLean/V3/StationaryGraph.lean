module

public import MinkowskiBilliardLean.V3.ImpactCoordinates

/-! A return jet forces the full perimeter gradient to vanish along a
graph over the first two boundary coordinates. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff
namespace MinkowskiBilliard.V3.Triangle

variable {d : ℕ} {Ω : Set (V d)} {F : Gauge d}
  {a b c : State d} {r : ℕ} {i j k : V d}

def length (F : Gauge d) (A : Wall Ω i) (B : Wall Ω j) (C : Wall Ω k)
    (q : Three d) : ℝ :=
  F (B.pt q.2.1 - A.pt q.1) + F (C.pt q.2.2 - B.pt q.2.1) + F (A.pt q.1 - C.pt q.2.2)

def graph (Z : Two d → U d) (y : Two d) : Three d := (y.1,y.2,Z y)

def combine (L M N : U d →L[ℝ] ℝ) : Three d →L[ℝ] ℝ :=
  L.comp (ContinuousLinearMap.fst ℝ _ _) +
    (M.comp (ContinuousLinearMap.fst ℝ _ _) +
      N.comp (ContinuousLinearMap.snd ℝ _ _)).comp (ContinuousLinearMap.snd ℝ _ _)

def force (X : Wall Ω i) (y : U d) (L M : V d →L[ℝ] ℝ) : U d →L[ℝ] ℝ :=
  (L-M).comp (fderiv ℝ X.pt y)

theorem force_zero (hΩ : Domain Ω) (h : Step F Ω a b) {X : Wall Ω i} {y : U d}
    (he : X.pt y = b.1)
    (hs : ∀ᶠ z in 𝓝 y, ContDiffAt ℝ ∞ X.pt z ∧ X.pt z ∈ frontier Ω) :
    force X y (momentum F a.2) (momentum F b.2) = 0 := by
  obtain ⟨g,hg,-,-,hT⟩ := h.2.2.2
  apply ContinuousLinearMap.ext
  intro w
  apply sub_eq_zero.mpr
  apply hT
  rw [← he]
  exact X.tangent hΩ hs (he.symm ▸ hg) w

theorem length_deriv (hF : SmoothNorm F) {A : Wall Ω i} {B : Wall Ω j} {C : Wall Ω k}
    {x y z : U d} (ha : ContDiffAt ℝ ∞ A.pt x) (hb : ContDiffAt ℝ ∞ B.pt y)
    (hc : ContDiffAt ℝ ∞ C.pt z) (hu : B.pt y - A.pt x ≠ 0)
    (hv : C.pt z - B.pt y ≠ 0) (hw : A.pt x - C.pt z ≠ 0) :
    let u := momentum F (B.pt y - A.pt x)
    let v := momentum F (C.pt z - B.pt y)
    let w := momentum F (A.pt x - C.pt z)
    fderiv ℝ (length F A B C) (x,y,z) =
      combine (force A x w u) (force B y u v) (force C z v w) := by
  let q : Three d := (x,y,z)
  have h1 := (ha.differentiableAt (by simp)).hasFDerivAt.comp (f := Prod.fst) q hasFDerivAt_fst
  have h2 := (hb.differentiableAt (by simp)).hasFDerivAt.comp (f := fun t : Three d => t.2.1) q
    hasFDerivAt_snd.fst
  have h3 := (hc.differentiableAt (by simp)).hasFDerivAt.comp (f := fun t : Three d => t.2.2) q
    hasFDerivAt_snd.snd
  have h12 := (hF.diff hu).hasFDerivAt.comp (f := fun t : Three d => B.pt t.2.1 - A.pt t.1)
    q (h2.sub h1)
  have h23 := (hF.diff hv).hasFDerivAt.comp (f := fun t : Three d => C.pt t.2.2 - B.pt t.2.1)
    q (h3.sub h2)
  have h31 := (hF.diff hw).hasFDerivAt.comp (f := fun t : Three d => A.pt t.1 - C.pt t.2.2)
    q (h1.sub h3)
  rw [show fderiv ℝ (length F A B C) (x,y,z) = _ from ((h12.add h23).add h31).fderiv]
  apply ContinuousLinearMap.ext
  intro t
  simp only [force,combine,momentum,add_apply,sub_apply,ContinuousLinearMap.comp_apply,map_sub]
  abel

def residual (F : Gauge d) (A : Wall Ω i) (B : Wall Ω j) (C : Wall Ω k)
    (Z : Two d → U d) (s : Two d × State d) : Three d →L[ℝ] ℝ :=
  let y := s.1
  let q := s.2
  let u := momentum F (B.pt y.2 - A.pt y.1)
  let v := momentum F (C.pt (Z y) - B.pt y.2)
  let w := momentum F (q.1 - C.pt (Z y))
  combine (force A (A.coord q.1) w (momentum F q.2)) (force B y.2 u v) (force C (Z y) v w)

theorem residual_smooth (hF : SmoothNorm F) (ha : Step F Ω a b) (hb : Step F Ω b c)
    (hc : Step F Ω c a) (A : Wall Ω a.1) (B : Wall Ω b.1) (C : Wall Ω c.1)
    {Z : Two d → U d} (hz : Z 0 = 0) (hs : ContDiffAt ℝ ∞ Z 0) :
    ContDiffAt ℝ ∞ (residual F A B C Z) (0,a) := by
  let q : Two d × State d := (0,a)
  have ha' := A.smooth.self_of_nhds.1
  have hb' := B.smooth.self_of_nhds.1
  have hc' : ContDiffAt ℝ ∞ C.pt (Z 0) := by rw [hz]; exact C.smooth.self_of_nhds.1
  have hx := ha'.comp (f := fun t : Two d × State d => t.1.1) q contDiffAt_fst.fst
  have hy := hb'.comp (f := fun t : Two d × State d => t.1.2) q contDiffAt_fst.snd
  have ht := hs.comp (f := Prod.fst) q contDiffAt_fst
  have hz' := hc'.comp (f := Z ∘ Prod.fst) q ht
  have hr : ContDiffAt ℝ ∞ (fun t : Two d × State d => A.coord t.2.1) q :=
    A.proj.contDiffAt.comp q contDiffAt_snd.fst
  have hda : ContDiffAt ℝ ∞ (fderiv ℝ A.pt) (A.coord a.1) := by
    rw [A.zero]; exact ha'.fderiv_right (by simp)
  have hdb : ContDiffAt ℝ ∞ (fderiv ℝ B.pt) 0 := hb'.fderiv_right (by simp)
  have hdc : ContDiffAt ℝ ∞ (fderiv ℝ C.pt) (Z 0) := hc'.fderiv_right (by simp)
  have hm {u : V d} (h : u ≠ 0) : ContDiffAt ℝ ∞ (momentum F) u :=
    (hF.2.2 _ h).1.fderiv_right (by simp)
  have hu := (hm (show B.pt 0 - A.pt 0 ≠ 0 by rw [A.base,B.base]; exact chord_ne ha)).comp
    (f := fun t : Two d × State d => B.pt t.1.2 - A.pt t.1.1) q (hy.sub hx)
  have hv := (hm (show C.pt (Z 0) - B.pt 0 ≠ 0 by rw [hz,C.base,B.base]; exact chord_ne hb)).comp
    (f := fun t : Two d × State d => C.pt (Z t.1) - B.pt t.1.2) q (hz'.sub hy)
  have hw := (hm (show a.1 - C.pt (Z 0) ≠ 0 by rw [hz,C.base]; exact chord_ne hc)).comp
    (f := fun t : Two d × State d => t.2.1 - C.pt (Z t.1)) q (contDiffAt_snd.fst.sub hz')
  have ho := (hm (unit_ne_zero ha.1.2.1)).comp (f := fun t : Two d × State d => t.2.2)
    q contDiffAt_snd.snd
  have h1 := (hw.sub ho).clm_comp (hda.comp (f := fun t : Two d × State d => A.coord t.2.1) q hr)
  have h2 := (hu.sub hv).clm_comp (hdb.comp (f := fun t : Two d × State d => t.1.2) q contDiffAt_fst.snd)
  have h3 := (hv.sub hw).clm_comp (hdc.comp (f := Z ∘ Prod.fst) q ht)
  exact (h1.clm_comp contDiffAt_const).add
    (((h2.clm_comp contDiffAt_const).add (h3.clm_comp contDiffAt_const)).clm_comp contDiffAt_const)

theorem stationary_graph (hd : 2 ≤ d) (hF : SmoothNorm F) (hΩ : Domain Ω)
    (hs : a ∈ triangles F Ω) (hn : ¬ OrderLE F Ω a r)
    (ha : Step F Ω a b) (hb : Step F Ω b c) (hc : Step F Ω c a)
    (A : Wall Ω a.1) (B : Wall Ω b.1) (C : Wall Ω c.1) :
    ∃ Z : Two d → U d, Z 0 = 0 ∧ ContDiffAt ℝ ∞ Z 0 ∧
      VanishThrough (fderiv ℝ (length F A B C) ∘ graph Z) 0 r := by
  obtain ⟨s⟩ := flights_exist hd hF hΩ hs hn ha hb hc A B
  let Z := fun y => C.coord (s.third y).1
  have hz : Z 0 = 0 := by simp only [Z,s.third_zero,C.zero]
  have hZ : ContDiffAt ℝ ∞ Z 0 := C.proj.contDiffAt.comp 0 s.smooth₃.fst
  refine ⟨Z,hz,hZ,?_⟩
  have hshot := (shot_near hF hΩ ha A B).1
  have hvan : VanishThrough (fun y => (y,s.last y) - (y,shot F A B y)) 0 r := by
    apply (s.vanish.clm_comp (ContinuousLinearMap.inr ℝ (Two d) (State d))
      (s.smooth₄.sub hshot)).congr
    exact Eventually.of_forall fun y => Prod.ext (sub_self y).symm rfl
  have hsm : ContDiffAt ℝ ∞ (residual F A B C Z) (0,shot F A B 0) := by
    rw [shot_at ha]
    exact residual_smooth hF ha hb hc A B C hz hZ
  have hv := VanishThrough.postcomp (contDiffAt_id.prodMk s.smooth₄)
    (contDiffAt_id.prodMk hshot) hsm hvan
  apply hv.neg.congr
  have ht : Tendsto Z (𝓝 0) (𝓝 0) := hZ.continuousAt.tendsto.mono_right (by rw [hz])
  have ht' : Tendsto (fun y => (s.third y).1) (𝓝 0) (𝓝 c.1) :=
    s.smooth₃.fst.continuousAt.tendsto.mono_right (by rw [s.third_zero])
  have hl : Tendsto (fun y => (s.last y).1) (𝓝 0) (𝓝 a.1) :=
    s.smooth₄.fst.continuousAt.tendsto.mono_right (by rw [s.last_zero])
  have hal : Tendsto (fun y => A.coord (s.last y).1) (𝓝 0) (𝓝 0) :=
    (A.proj.continuous.tendsto a.1 |>.mono_right (by rw [A.zero])).comp hl
  have hw : ∀ᶠ y in 𝓝 (0:Two d), A.pt y.1 - C.pt (Z y) ≠ 0 := by
    have hcont : ContinuousAt (fun y : Two d => A.pt y.1 - C.pt (Z y)) 0 :=
      (A.smooth.self_of_nhds.1.continuousAt.comp (f := Prod.fst) continuousAt_fst).sub
        (ContinuousAt.comp (f := Z) (by rw [hz]; exact C.smooth.self_of_nhds.1.continuousAt)
          hZ.continuousAt)
    exact hcont.eventually_ne (by simp only [Prod.fst_zero,hz,A.base,C.base]; exact chord_ne hc)
  filter_upwards [s.near,ht'.eventually C.right,hl.eventually A.right,
    continuousAt_fst.eventually A.smooth,continuousAt_snd.eventually
      (eventually_eventually_nhds.mpr B.smooth), ht.eventually (eventually_eventually_nhds.mpr C.smooth),
    hal.eventually (eventually_eventually_nhds.mpr A.smooth),hw]
    with y h hC hA h1 h2 h3 h4 hnw
  obtain ⟨hxy,ey,hyz,hzt⟩ := h
  have ez : C.pt (Z y) = (s.third y).1 := hC hyz.2.1.1
  have et := hA hzt.2.1.1
  have eu : momentum F (B.pt y.2 - A.pt y.1) = momentum F (shot F A B y).2 := by
    rw [← ey]
    exact chord_momentum hF hxy
  have ev : momentum F (C.pt (Z y) - B.pt y.2) = momentum F (s.second y).2 := by
    rw [ez,← ey]
    exact chord_momentum hF hyz
  have ew : momentum F ((s.last y).1 - C.pt (Z y)) = momentum F (s.third y).2 := by
    rw [ez]
    exact chord_momentum hF hzt
  have hu : B.pt y.2 - A.pt y.1 ≠ 0 := by rw [← ey]; exact chord_ne hxy
  have hv' : C.pt (Z y) - B.pt y.2 ≠ 0 := by rw [ez,← ey]; exact chord_ne hyz
  have hzero : residual F A B C Z (y,s.last y) = 0 := by
    simp only [residual,eu,ev,ew,force_zero hΩ hzt et h4,force_zero hΩ hxy ey.symm h2,
      force_zero hΩ hyz ez h3,combine,ContinuousLinearMap.zero_comp,add_zero]
  change -(residual F A B C Z (y,s.last y) - residual F A B C Z (y,shot F A B y)) =
    fderiv ℝ (length F A B C) (y.1,y.2,Z y)
  rw [hzero,zero_sub,neg_neg,length_deriv hF h1.1 h2.self_of_nhds.1 h3.self_of_nhds.1 hu hv' hnw]
  simp only [residual,eu,show (shot F A B y).1 = A.pt y.1 from rfl,A.left]


theorem length_smooth (hF : SmoothNorm F) (ha : Step F Ω a b) (hb : Step F Ω b c)
    (hc : Step F Ω c a) (A : Wall Ω a.1) (B : Wall Ω b.1) (C : Wall Ω c.1) :
    ContDiffAt ℝ ∞ (length F A B C) 0 := by
  have h1 := A.smooth.self_of_nhds.1.comp (f := Prod.fst) (0:Three d) contDiffAt_fst
  have h2 := B.smooth.self_of_nhds.1.comp (f := fun q : Three d => q.2.1) (0:Three d)
    contDiffAt_snd.fst
  have h3 := C.smooth.self_of_nhds.1.comp (f := fun q : Three d => q.2.2) (0:Three d)
    contDiffAt_snd.snd
  have h12 := (hF.2.2 _ (show B.pt 0 - A.pt 0 ≠ 0 by rw [B.base,A.base]; exact chord_ne ha)).1
  have h23 := (hF.2.2 _ (show C.pt 0 - B.pt 0 ≠ 0 by rw [C.base,B.base]; exact chord_ne hb)).1
  have h31 := (hF.2.2 _ (show A.pt 0 - C.pt 0 ≠ 0 by rw [A.base,C.base]; exact chord_ne hc)).1
  exact ((h12.comp (f := fun q : Three d => B.pt q.2.1 - A.pt q.1) 0 (h2.sub h1)).add
    (h23.comp (f := fun q : Three d => C.pt q.2.2 - B.pt q.2.1) 0 (h3.sub h2))).add
    (h31.comp (f := fun q : Three d => A.pt q.1 - C.pt q.2.2) 0 (h1.sub h3))

theorem restricted_length {L : Three d → ℝ} {Z : Two d → U d}
    (hl : ContDiffAt ℝ ∞ L 0) (hz : Z 0 = 0) (hs : ContDiffAt ℝ ∞ Z 0)
    (hv : VanishThrough (fderiv ℝ L ∘ graph Z) 0 r) :
    VanishThrough (fun y => L (graph Z y) - L 0) 0 (r+1) := by
  have he : graph Z 0 = 0 := Prod.ext rfl (Prod.ext rfl hz)
  have hg : ContDiffAt ℝ ∞ (graph Z) 0 :=
    contDiffAt_fst.prodMk (contDiffAt_snd.prodMk hs)
  have hL : ContDiffAt ℝ ∞ L (graph Z 0) := by rwa [he]
  apply VanishThrough.of_fderiv (by rw [he,sub_self])
  have hm : ContDiffAt ℝ ∞ (fderiv ℝ L) (graph Z 0) := hL.fderiv_right (by simp)
  apply (VanishThrough.bilinear_left (ContinuousLinearMap.compL ℝ (Two d) (Three d) ℝ)
    (hm.comp 0 hg) (hg.fderiv_right (by simp)) hv).congr
  filter_upwards [(hg.of_le (by simp : (1:ℕ∞ω) ≤ ∞)).eventually (by simp),
    hg.continuousAt.eventually ((hL.of_le (by simp : (1:ℕ∞ω) ≤ ∞)).eventually (by simp))]
    with y hy hy'
  exact (((hy'.differentiableAt one_ne_zero).hasFDerivAt.comp y
    (hy.differentiableAt one_ne_zero).hasFDerivAt).sub_const (L 0)).fderiv.symm

end MinkowskiBilliard.V3.Triangle
