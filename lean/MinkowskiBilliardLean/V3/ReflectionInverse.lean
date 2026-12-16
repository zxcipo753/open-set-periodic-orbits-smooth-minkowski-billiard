module

public import MinkowskiBilliardLean.V3.MixedBlock

/-! Local recovery of a reflected ray from the middle row of the perimeter gradient. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff
namespace MinkowskiBilliard.V3.Triangle

variable {d r : ℕ} {Ω : Set (V d)} {F : Gauge d} {a b c : State d} {i j k : V d}

def turn (F : Gauge d) (A : Wall Ω i) (B : Wall Ω j) (C : Wall Ω k) (p : Three d) : U d :=
  row (middle d) (fderiv ℝ (length F A B C) p)

def record (F : Gauge d) (A : Wall Ω i) (B : Wall Ω j) (C : Wall Ω k) (p : Three d) : Three d :=
  (p.1,p.2.1,turn F A B C p)

theorem turn_formula (hF : SmoothNorm F) (ha : Step F Ω a b) (hb : Step F Ω b c)
    (hc : Step F Ω c a) (A : Wall Ω a.1) (B : Wall Ω b.1) (C : Wall Ω c.1) :
    ∀ᶠ p in 𝓝 (0 : Three d), turn F A B C p =
      identify d (force B p.2.1 (momentum F (B.pt p.2.1 - A.pt p.1))
        (momentum F (C.pt p.2.2 - B.pt p.2.1))) := by
  let X := fun p : Three d => A.pt p.1
  let Y := fun p : Three d => B.pt p.2.1
  let Z := fun p : Three d => C.pt p.2.2
  have hx : ContinuousAt X 0 := A.smooth.self_of_nhds.1.continuousAt.comp (f := @Prod.fst (U d) (Two d)) continuousAt_fst
  have hy : ContinuousAt Y 0 := B.smooth.self_of_nhds.1.continuousAt.comp (f := fun p : Three d => p.2.1) continuousAt_snd.fst
  have hz : ContinuousAt Z 0 := C.smooth.self_of_nhds.1.continuousAt.comp (f := fun p : Three d => p.2.2) continuousAt_snd.snd
  have hu : Y 0 - X 0 ≠ 0 := by simpa [X,Y,A.base,B.base] using chord_ne ha
  have hv : Z 0 - Y 0 ≠ 0 := by simpa [Y,Z,B.base,C.base] using chord_ne hb
  have hw : X 0 - Z 0 ≠ 0 := by simpa [Z,X,C.base,A.base] using chord_ne hc
  filter_upwards [continuousAt_fst.eventually A.smooth,continuousAt_snd.fst.eventually B.smooth,
    continuousAt_snd.snd.eventually C.smooth,(hy.sub hx).eventually_ne hu,
    (hz.sub hy).eventually_ne hv,(hx.sub hz).eventually_ne hw] with p h₁ h₂ h₃ h₄ h₅ h₆
  rw [turn,length_deriv hF h₁.1 h₂.1 h₃.1 h₄ h₅ h₆]
  apply congrArg (identify d)
  apply ContinuousLinearMap.ext
  intro v
  simp [combine,middle]

theorem record_inverse (hd : 2 ≤ d) (hF : SmoothNorm F) (hΩ : Domain Ω)
    (ha : Step F Ω a b) (hb : Step F Ω b c) (hc : Step F Ω c a)
    (A : Wall Ω a.1) (B : Wall Ω b.1) (C : Wall Ω c.1) :
    ∃ R : Three d → Three d, ContDiffAt ℝ ∞ R (record F A B C 0) ∧
      ∀ᶠ p in 𝓝 0, R (record F A B C p) = p := by
  let T := record F A B C
  have hl : ContDiffAt ℝ ∞ (fderiv ℝ (length F A B C)) 0 :=
    (length_smooth hF ha hb hc A B C).fderiv_right (by simp)
  have ht : ContDiffAt ℝ ∞ T 0 := contDiffAt_fst.prodMk
    (contDiffAt_snd.fst.prodMk ((row (middle d)).contDiff.contDiffAt.comp _ hl))
  have hi : (fderiv ℝ T 0).IsInvertible := by
    apply Caps.invertible _ rfl
    rintro ⟨x,y,z⟩ h
    have hh := (hasFDerivAt_fst (𝕜 := ℝ) (p := (0 : Three d))).prodMk
      (hasFDerivAt_snd.fst.prodMk ((row (middle d)).hasFDerivAt.comp 0
        (hl.differentiableAt (by simp)).hasFDerivAt))
    rw [show fderiv ℝ T 0 = _ from hh.fderiv] at h
    have hx : x = 0 := congrArg Prod.fst h
    have hy : y = 0 := congrArg (fun p => p.2.1) h
    subst x y
    have hz : block (length F A B C) (middle d) (last d) 0 z = 0 :=
      congrArg (fun p => p.2.2) h
    have he := (mixed_invertible hd hΩ hF ha hb hc A B C).injective
      (hz.trans (map_zero _).symm)
    subst z
    rfl
  obtain ⟨e,he⟩ := hi
  have hh : HasFDerivAt T e.toContinuousLinearMap 0 := by
    rw [he]; exact (ht.differentiableAt (by simp)).hasFDerivAt
  have hs := ht.hasStrictFDerivAt' hh (by simp)
  exact ⟨hs.localInverse T e 0,ht.to_localInverse hh (by simp),hs.eventually_left_inverse⟩

theorem shot_flight (h : Step F Ω a b) (A : Wall Ω i) (B : Wall Ω j)
    {x y : U d} (hx : A.pt x = a.1) (hy : B.pt y = b.1) :
    shot F A B (x,y) = a := by
  obtain ⟨t,ht,he,-⟩ := h.2.1.2
  simp only [shot,hx,hy,normalized,he,add_sub_cancel_left,map_smul_eq_mul,Real.norm_eq_abs,
    abs_of_pos ht,h.1.2.1,mul_one,inv_smul_smul₀ ht.ne',Prod.mk.eta]

theorem reflected_hit (hF : SmoothNorm F) (hΩ : Domain Ω)
    (ha : Step F Ω a b) (hb : Step F Ω b c) (hc : Step F Ω c a)
    (A : Wall Ω a.1) (B : Wall Ω b.1) (C : Wall Ω c.1) :
    ∃ Z : Two d → U d, Z 0 = 0 ∧ ContDiffAt ℝ ∞ Z 0 ∧
      ∀ᶠ p in 𝓝 (0 : Two d), turn F A B C (p.1,p.2,Z p) = 0 ∧
        shot F B C (p.2,Z p) = billiard F Ω (shot F A B p) := by
  obtain ⟨G,hs,hg,he⟩ := step_smooth_near hF hΩ ha
  obtain ⟨H,hs',hh,he'⟩ := step_smooth_near hF hΩ hb
  obtain ⟨hu,ho⟩ := shot_near hF hΩ ha A B
  let u := shot F A B
  let v := G ∘ u
  let w := H ∘ v
  let Z := C.coord ∘ Prod.fst ∘ w
  have tu : Tendsto u (𝓝 0) (𝓝 a) :=
    hu.continuousAt.tendsto.mono_right (by rw [shot_at ha])
  have tv : Tendsto v (𝓝 0) (𝓝 b) :=
    (hs.self_of_nhds.continuousAt.tendsto.comp tu).mono_right (by rw [hg])
  have tw : Tendsto w (𝓝 0) (𝓝 c) :=
    (hs'.self_of_nhds.continuousAt.tendsto.comp tv).mono_right (by rw [hh])
  have tz : Tendsto Z (𝓝 0) (𝓝 0) :=
    ((C.proj.continuous.tendsto c.1).comp (continuousAt_fst.tendsto.comp tw)).mono_right (by rw [C.zero])
  have tt : Tendsto (graph Z) (𝓝 0) (𝓝 0) :=
    continuousAt_fst.tendsto.prodMk_nhds (continuousAt_snd.tendsto.prodMk_nhds tz)
  have eu : u 0 = a := shot_at ha A B
  have ev : v 0 = b := by rw [show v 0 = G (u 0) from rfl,eu,hg]
  have ew : w 0 = c := by rw [show w 0 = H (v 0) from rfl,ev,hh]
  have hv : ContDiffAt ℝ ∞ v 0 := (show ContDiffAt ℝ ∞ G (u 0) by
    rw [eu]; exact hs.self_of_nhds).comp 0 hu
  have hw : ContDiffAt ℝ ∞ w 0 := (show ContDiffAt ℝ ∞ H (v 0) by
    rw [ev]; exact hs'.self_of_nhds).comp 0 hv
  refine ⟨Z,by simp only [Z,comp_apply,ew,C.zero],C.proj.contDiffAt.comp 0 hw.fst,?_⟩
  filter_upwards [ho,tu.eventually he,tv.eventually he',(continuousAt_fst.tendsto.comp tw).eventually C.right,
    tt.eventually (turn_formula hF ha hb hc A B C),
    continuousAt_snd.eventually (eventually_eventually_nhds.mpr B.smooth)]
    with p hp h₁ h₂ h₃ h₄ h₅
  have h : Step F Ω (u p) (v p) := (h₁ hp.1).1
  have h' : Step F Ω (v p) (w p) := (h₂ h.out).1
  have hy : B.pt p.2 = (v p).1 := hp.2.unique hΩ.1.2.2.1 h.2.1
  have hz : C.pt (Z p) = (w p).1 := h₃ h'.2.1.1
  refine ⟨?_,(shot_flight h' B C hy hz).trans (h₁ hp.1).2.symm⟩
  simp only [graph] at h₄
  rw [h₄,hy,hz,show A.pt p.1 = (u p).1 from rfl,chord_momentum hF h,chord_momentum hF h',
    force_zero hΩ h hy h₅,map_zero]

theorem reflection_solver (hd : 2 ≤ d) (hF : SmoothNorm F) (hΩ : Domain Ω)
    (ha : Step F Ω a b) (hb : Step F Ω b c) (hc : Step F Ω c a)
    (A : Wall Ω a.1) (B : Wall Ω b.1) (C : Wall Ω c.1) :
    ∃ K : Three d → State d, ContDiffAt ℝ ∞ K 0 ∧
      ∀ᶠ p in 𝓝 (0 : Three d), K (record F A B C p) = shot F B C p.2 ∧
        K (p.1,p.2.1,0) = billiard F Ω (shot F A B (p.1,p.2.1)) := by
  obtain ⟨R,hr,he⟩ := record_inverse hd hF hΩ ha hb hc A B C
  obtain ⟨Z,hz0,hzs,ht⟩ := reflected_hit hF hΩ ha hb hc A B C
  have ht0 := ht.self_of_nhds.1
  have hz : Tendsto Z (𝓝 0) (𝓝 0) := hzs.continuousAt.tendsto.mono_right (by rw [hz0])
  rw [hz0] at ht0
  have h0 : record F A B C 0 = 0 := Prod.ext rfl (Prod.ext rfl ht0)
  have hr0 := he.self_of_nhds
  rw [h0] at hr hr0
  refine ⟨fun p => shot F B C (R p).2,?_,?_⟩
  · have hs : ContDiffAt ℝ ∞ (shot F B C) (R 0).2 := by
      rw [hr0]; exact (shot_near hF hΩ hb B C).1
    exact hs.comp (f := fun p => (R p).2) 0 hr.snd
  have tg : Tendsto (graph Z) (𝓝 0) (𝓝 0) :=
    continuousAt_fst.tendsto.prodMk_nhds (continuousAt_snd.tendsto.prodMk_nhds hz)
  have tp : Tendsto (fun p : Three d => (p.1,p.2.1)) (𝓝 0) (𝓝 0) :=
    continuousAt_fst.tendsto.prodMk_nhds continuousAt_snd.fst.tendsto
  filter_upwards [he,tp.eventually ht,tp.eventually (tg.eventually he)] with p hp hh hh'
  refine ⟨by rw [hp],?_⟩
  simp only [graph,record,hh.1] at hh'
  rw [hh']
  exact hh.2

end MinkowskiBilliard.V3.Triangle
