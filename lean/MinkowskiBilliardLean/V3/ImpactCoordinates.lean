module

public import MinkowskiBilliardLean.V3.DualReturn

/-! Local boundary coordinates and a lift of the two-contact parametrization. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff
namespace MinkowskiBilliard.V3.Triangle

abbrev U (d : ℕ) := Fin (d-1) → ℝ
abbrev Two (d : ℕ) := U d × U d
abbrev Three (d : ℕ) := U d × U d × U d

variable {d : ℕ} {Ω : Set (V d)} {F : Gauge d}
  {a b c : State d} {r : ℕ}

structure Wall (Ω : Set (V d)) (a : V d) where
  pt : U d → V d
  coord : V d → U d
  base : pt 0 = a
  smooth : ∀ᶠ y in 𝓝 0, ContDiffAt ℝ ∞ pt y ∧ pt y ∈ frontier Ω
  proj : ContDiff ℝ ∞ coord
  left : ∀ y, coord (pt y) = y
  right : ∀ᶠ x in 𝓝 a, x ∈ frontier Ω → pt (coord x) = x

theorem wall_exists (hd : 2 ≤ d) (hΩ : Domain Ω) {x : V d} (hx : x ∈ frontier Ω) :
    Nonempty (Wall Ω x) := by
  obtain ⟨g,hg⟩ := hΩ.1.2.2.2 x hx
  obtain ⟨n,hn,h,-,hz,-,hs,hr⟩ := boundary_chart hd hg
  let X := fun y => x + tangEmb hd n hn y + h y • n
  let P := fun y => tangProj hd n hn (y-x)
  refine ⟨⟨X,P,by simp [X,hz],?_,(tangProj hd n hn).contDiff.comp
    (contDiff_id.sub contDiff_const),?_,?_⟩⟩
  · filter_upwards [hs] with y hy
    exact ⟨(contDiffAt_const.add (tangEmb hd n hn).contDiff.contDiffAt).add
      (hy.1.smul contDiffAt_const),hy.2⟩
  · intro y
    simp only [P,X,add_assoc,add_sub_cancel_left,map_add,map_smul,tangProj_n,
      smul_zero,add_zero,tangProj_tangEmb]
  filter_upwards [hr] with y hy hf
  dsimp only [X,P]
  rw [← hy.mp hf,add_assoc,tangEmb_tangProj_add,add_sub_cancel]

theorem Wall.zero {x : V d} (A : Wall Ω x) : A.coord x = 0 := by
  exact (congrArg A.coord A.base.symm).trans (A.left 0)

theorem Wall.rank {x : V d} (A : Wall Ω x) : Injective (fderiv ℝ A.pt 0) := by
  have he := (A.proj.differentiable (by simp) (A.pt 0)).hasFDerivAt.comp 0
    (A.smooth.self_of_nhds.1.differentiableAt (by simp)).hasFDerivAt
  have h := he.unique ((hasFDerivAt_id _).congr_of_eventuallyEq (Eventually.of_forall A.left))
  intro y z hy
  have e := congrArg (fderiv ℝ A.coord (A.pt 0)) hy
  rw [← ContinuousLinearMap.comp_apply,← ContinuousLinearMap.comp_apply,h] at e
  exact e

theorem Wall.tangent {x : V d} (A : Wall Ω x) (hΩ : Domain Ω)
    {y : U d} (hs : ∀ᶠ u in 𝓝 y, ContDiffAt ℝ ∞ A.pt u ∧ A.pt u ∈ frontier Ω)
    {g : V d → ℝ} (hg : Defining Ω (A.pt y) g) (u : U d) :
    fderiv ℝ g (A.pt y) (fderiv ℝ A.pt y u) = 0 := by
  have hd := hs.self_of_nhds.1.differentiableAt (by simp)
  have he : g ∘ A.pt =ᶠ[𝓝 y] fun _ => 0 := by
    filter_upwards [hs,hd.continuousAt.eventually (hg.frontier_zero hΩ.1.2.2.1)] with z hz h
    exact h hz.2
  exact DFunLike.congr_fun (((hg.2.2.self_of_nhds.1.differentiableAt (by simp)).hasFDerivAt.comp
    y hd.hasFDerivAt).unique ((hasFDerivAt_const _ _).congr_of_eventuallyEq he)) u

theorem chord_ne (h : Step F Ω a b) : b.1 - a.1 ≠ 0 := by
  obtain ⟨t,ht,he,-⟩ := h.2.1.2
  rw [he,add_sub_cancel_left]
  exact smul_ne_zero ht.ne' (unit_ne_zero h.1.2.1)

theorem chord_momentum (hF : SmoothNorm F) (h : Step F Ω a b) :
    momentum F (b.1 - a.1) = momentum F a.2 := by
  obtain ⟨t,ht,he,-⟩ := h.2.1.2
  rw [he,add_sub_cancel_left,hF.homogeneous (unit_ne_zero h.1.2.1) ht]

def shot (F : Gauge d) {u v : V d} (A : Wall Ω u) (B : Wall Ω v) (y : Two d) : State d :=
  (A.pt y.1,normalized F (B.pt y.2 - A.pt y.1))

theorem shot_at (h : Step F Ω a b) (A : Wall Ω a.1) (B : Wall Ω b.1) :
    shot F A B 0 = a := by
  obtain ⟨t,ht,he,-⟩ := h.2.1.2
  simp only [shot,Prod.fst_zero,Prod.snd_zero,A.base,B.base,normalized,he,
    add_sub_cancel_left,map_smul_eq_mul,Real.norm_eq_abs,abs_of_pos ht,h.1.2.1,mul_one,
    inv_smul_smul₀ ht.ne',Prod.mk.eta]

theorem shot_near (hF : SmoothNorm F) (hΩ : Domain Ω) (h : Step F Ω a b)
    (A : Wall Ω a.1) (B : Wall Ω b.1) :
    ContDiffAt ℝ ∞ (shot F A B) 0 ∧
      ∀ᶠ y in 𝓝 0, shot F A B y ∈ outgoing F Ω ∧
        FirstFlight Ω (A.pt y.1) (shot F A B y).2 (B.pt y.2) := by
  let L := fun y : Two d => B.pt y.2 - A.pt y.1
  have hn : L 0 ≠ 0 := by simpa [L,A.base,B.base] using chord_ne h
  have ha := A.smooth.self_of_nhds.1.comp (f := Prod.fst) (0:Two d) contDiffAt_fst
  have hb := B.smooth.self_of_nhds.1.comp (f := Prod.snd) (0:Two d) contDiffAt_snd
  have hl : ContDiffAt ℝ ∞ L 0 := hb.sub ha
  have hs : ContDiffAt ℝ ∞ (shot F A B) 0 :=
    ha.prodMk ((hF.unit_smooth hn).comp (f := L) 0 hl)
  obtain ⟨g,hg,hneg⟩ := h.1.2.2
  have hg' : Defining Ω (shot F A B 0).1 g := by rwa [shot_at h]
  have hc := (hg'.2.2.self_of_nhds.1.fderiv_right (by simp : (1:ℕ∞ω)+1 ≤ ∞)).continuousAt
  have ht := (hc.comp (f := fun y => (shot F A B y).1) hs.fst.continuousAt).clm_apply hs.snd.continuousAt
  have hg0 : fderiv ℝ g (shot F A B 0).1 (shot F A B 0).2 < 0 := by rwa [shot_at h]
  refine ⟨hs,?_⟩
  filter_upwards [hl.continuousAt.eventually_ne hn,ht.eventually (gt_mem_nhds hg0),
    hs.fst.continuousAt.eventually hg'.near_zero,
    hs.fst.continuousAt.eventually (hg'.frontier_zero hΩ.1.2.2.1),
    continuousAt_fst.eventually A.smooth,continuousAt_snd.eventually B.smooth]
    with y hy hv hd hz hx hb'
  have hy' := hd (hz hx.2)
  refine ⟨⟨hx.2,hF.unit hy,g,hy',hv⟩,?_⟩
  obtain ⟨t,ht',he⟩ := hF.flight_time hy zero_lt_one
    (show B.pt y.2 - A.pt y.1 = (1:ℝ) • L y by rw [one_smul])
  have hf : A.pt y.1 + t • (shot F A B y).2 ∈ frontier Ω := he ▸ hb'.2
  exact he.symm ▸ convex_firstFlight hΩ.1.2.2.1 hΩ.2 hy' hv ht' hf


theorem vanishing_lift (hd : 2 ≤ d) (hF : SmoothNorm F) (hΩ : Domain Ω)
    (hs : a ∈ triangles F Ω) (hn : ¬ OrderLE F Ω a r)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {φ : E → State d} {x : E}
    (hφ : ContDiffAt ℝ ∞ φ x) (hx : φ x = a) (ho : ∀ᶠ y in 𝓝 x, φ y ∈ outgoing F Ω) :
    VanishThrough (fun y => (billiard F Ω)^[3] (φ y) - φ y) x r := by
  obtain ⟨D,f,W,P,-,h0,he,hC,-,hw,ha,-,hp,hl,hr⟩ :=
    exists_homeomorphic_chart hd hF hΩ.1 (RegularOrbit.mem_outgoing hs)
  have hv : VanishThrough (defect F Ω f) 0 r :=
    not_not.mp fun h => hn (orderLE_of_one_chart hd hF hΩ hs hC h0 he h)
  have ht : Tendsto φ (𝓝 x) (𝓝 a) := hφ.continuousAt.tendsto.mono_right (by rw [hx])
  have ep : (P ∘ φ) x = 0 := by rw [comp_apply,hx,← he,hl _ h0]
  have hsm := defect_smooth_at hF hΩ hs hC h0 he
  have hcomp := VanishThrough.comp (τ := P ∘ φ) (x := x) (r := r) (f := defect F Ω f)
    (by rwa [ep]) ((show ContDiffAt ℝ ∞ P (φ x) by rw [hx]; exact hp _ ha).comp x hφ)
    (by rwa [ep])
  apply hcomp.congr
  filter_upwards [ho,ht.eventually (hw.mem_nhds ha)] with y hy hy'
  simp only [comp_apply,defect,(hr _ ⟨hy',hy⟩).1]

/-- Three actual reflected flights and the defect of their endpoint. -/
structure Flights (F : Gauge d) (Ω : Set (V d)) (a b c : State d)
    (A : Wall Ω a.1) (B : Wall Ω b.1) (r : ℕ) where
  second : Two d → State d
  third : Two d → State d
  last : Two d → State d
  second_zero : second 0 = b
  third_zero : third 0 = c
  last_zero : last 0 = a
  smooth₂ : ContDiffAt ℝ ∞ second 0
  smooth₃ : ContDiffAt ℝ ∞ third 0
  smooth₄ : ContDiffAt ℝ ∞ last 0
  near : ∀ᶠ y in 𝓝 0, Step F Ω (shot F A B y) (second y) ∧
    (second y).1 = B.pt y.2 ∧ Step F Ω (second y) (third y) ∧ Step F Ω (third y) (last y)
  vanish : VanishThrough (fun y => last y - shot F A B y) 0 r

theorem flights_exist (hd : 2 ≤ d) (hF : SmoothNorm F) (hΩ : Domain Ω)
    (hs : a ∈ triangles F Ω) (hn : ¬ OrderLE F Ω a r)
    (ha : Step F Ω a b) (hb : Step F Ω b c) (hc : Step F Ω c a)
    (A : Wall Ω a.1) (B : Wall Ω b.1) : Nonempty (Flights F Ω a b c A B r) := by
  obtain ⟨f,hf,ef,rf⟩ := step_smooth_near hF hΩ ha
  obtain ⟨g,hg,eg,rg⟩ := step_smooth_near hF hΩ hb
  obtain ⟨k,hk,ek,rk⟩ := step_smooth_near hF hΩ hc
  obtain ⟨hu,ru⟩ := shot_near hF hΩ ha A B
  let u := shot F A B
  let v := f ∘ u
  let w := g ∘ v
  let z := k ∘ w
  have eu : u 0 = a := shot_at ha A B
  have ev : v 0 = b := (congrArg f eu).trans ef
  have ew : w 0 = c := (congrArg g ev).trans eg
  have ez : z 0 = a := (congrArg k ew).trans ek
  have hv : ContDiffAt ℝ ∞ v 0 :=
    (show ContDiffAt ℝ ∞ f (u 0) by rw [eu]; exact hf.self_of_nhds).comp 0 hu
  have hw : ContDiffAt ℝ ∞ w 0 :=
    (show ContDiffAt ℝ ∞ g (v 0) by rw [ev]; exact hg.self_of_nhds).comp 0 hv
  have hz : ContDiffAt ℝ ∞ z 0 :=
    (show ContDiffAt ℝ ∞ k (w 0) by rw [ew]; exact hk.self_of_nhds).comp 0 hw
  have tu : Tendsto u (𝓝 0) (𝓝 a) := hu.continuousAt.tendsto.mono_right (by rw [shot_at ha])
  have tv : Tendsto v (𝓝 0) (𝓝 b) := hv.continuousAt.tendsto.mono_right (by rw [ev])
  have tw : Tendsto w (𝓝 0) (𝓝 c) := hw.continuousAt.tendsto.mono_right (by rw [ew])
  have hnear : ∀ᶠ y in 𝓝 0, Step F Ω (u y) (v y) ∧ (v y).1 = B.pt y.2 ∧
      Step F Ω (v y) (w y) ∧ Step F Ω (w y) (z y) := by
    filter_upwards [ru,tu.eventually rf,tv.eventually rg,tw.eventually rk]
      with y hy h1 h2 h3
    have h := (h1 hy.1).1
    have h' := (h2 h.out).1
    exact ⟨h,h.2.1.unique hΩ.1.2.2.1 hy.2,h',(h3 h'.out).1⟩
  refine ⟨⟨v,w,z,ev,ew,ez,hv,hw,hz,hnear,?_⟩⟩
  apply (vanishing_lift hd hF hΩ hs hn hu eu (ru.mono fun _ h => h.1)).congr
  filter_upwards [hnear] with y hy
  change billiard F Ω (billiard F Ω (billiard F Ω (u y))) - u y = z y - u y
  have ho := hΩ.1.2.2.1
  rw [hy.1.map_eq hF ho,hy.2.2.1.map_eq hF ho,hy.2.2.2.map_eq hF ho]

end MinkowskiBilliard.V3.Triangle
