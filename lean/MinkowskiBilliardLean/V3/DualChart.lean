module

public import MinkowskiBilliardLean.V3.DualStep

/-! Immersion of the transformed section, using the original transverse flight. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff
namespace MinkowskiBilliard.V3.Polar

variable {d : ℕ} {Ω : Set (V d)} {F G H : Gauge d}
  {A : V d ≃L[ℝ] V d} {o v : V d} {a b : State d}

theorem loc_smooth (A : V d ≃L[ℝ] V d) (hf : SmoothNorm F) (hv : F v = 1) :
    ContDiffAt ℝ ∞ (loc A F) v :=
  (pull A).symm.contDiff.contDiffAt.comp v
    ((hf.2.2 _ (unit_ne_zero hv)).1.fderiv_right (by simp))

theorem exchange_smooth (A : V d ≃L[ℝ] V d) (hf : SmoothNorm F) (hg : SmoothNorm G)
    {B : State d → State d} (hs : Step F Ω a (B a)) (hb : ContDiffAt ℝ ∞ B a) :
    ContDiffAt ℝ ∞ (fun y => exchange A F G y (B y)) a := by
  have ha := (loc_smooth A hf hs.1.2.1).comp (f := Prod.snd) a contDiffAt_snd
  have hc := (loc_smooth A hf hs.2.2.1).comp (f := fun y => (B y).2) a hb.snd
  exact ha.neg.prodMk ((hg.unit_smooth (jump_ne A hf hs)).comp (f := fun y => jump A F y (B y)) a (ha.sub hc))

def recover (A : V d ≃L[ℝ] V d) (o : V d) (G H : Gauge d) (s : State d) : State d :=
  (A.symm (momVector G s.2) + o, -A.symm (momVector H s.1))

theorem recover_smooth (hG : SmoothNorm G) (hH : SmoothNorm H)
    (hv : G a.2 = 1) (hx : H a.1 = 1) : ContDiffAt ℝ ∞ (recover A o G H) a := by
  have hm {N : Gauge d} (hN : SmoothNorm N) {u : V d} (hu : N u = 1) :
      ContDiffAt ℝ ∞ (fun z => A.symm (momVector N z)) u :=
    A.symm.contDiff.contDiffAt.comp u
      (loc_smooth (ContinuousLinearEquiv.refl ℝ _) hN hu)
  exact ((hm hG hv |>.comp (f := Prod.snd) a contDiffAt_snd).add contDiffAt_const).prodMk
    ((hm hH hx |>.comp (f := Prod.fst) a contDiffAt_fst).neg)

theorem Pair.recover_eq (p : Pair Ω o A F G H) (h : Step F Ω a b) :
    recover A o G H (exchange A F G a b) = (b.1,a.2) := by
  have eq (y : V d) : (InnerProductSpace.toDual ℝ (V d)).symm (innerSL ℝ y) = y :=
    (InnerProductSpace.toDual ℝ (V d)).symm_apply_apply y
  simp only [recover,exchange,momVector,p.next h,(p.contact h.1.2.1).2,eq,
    ContinuousLinearEquiv.symm_apply_apply,map_neg,neg_neg,sub_add_cancel]

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {X Y W : E → V d} {x u : E}

/-- Fixing the next contact and the direction to first order fixes the
departure point, by transversality at the departure wall. -/
theorem departure_kernel (hF : SmoothNorm F) (hΩ : Domain Ω)
    (hx : DifferentiableAt ℝ X x) (hy : DifferentiableAt ℝ Y x) (hw : DifferentiableAt ℝ W x)
    (hs : ∀ᶠ y in 𝓝 x, (X y,W y) ∈ outgoing F Ω ∧ FirstFlight Ω (X y) (W y) (Y y))
    (dy : fderiv ℝ Y x u = 0) (dw : fderiv ℝ W x u = 0) : fderiv ℝ X x u = 0 := by
  let R := fun y => F (Y y - X y)
  have he : ∀ᶠ y in 𝓝 x, 0 < R y ∧ Y y = X y + R y • W y := by
    filter_upwards [hs] with y h
    obtain ⟨r,hr,eq,-⟩ := h.2.2
    have hunit : F (W y) = 1 := h.1.2.1
    have er : R y = r := by
      change F (Y y - X y) = r
      rw [eq,add_sub_cancel_left,
        map_smul_eq_mul,Real.norm_eq_abs,abs_of_pos hr,hunit,mul_one]
    rwa [er,and_iff_right hr]
  have hn : Y x - X x ≠ 0 := by
    intro e
    have h : 0 < F (Y x - X x) := he.self_of_nhds.1
    rw [e,map_zero] at h
    exact lt_irrefl _ h
  have dr : DifferentiableAt ℝ R x :=
    (hF.diff hn).comp (f := fun z => Y z - X z) x (hy.sub hx)
  have dh := (hx.hasFDerivAt.add (dr.hasFDerivAt.smul hw.hasFDerivAt)).congr_of_eventuallyEq
    (show Y =ᶠ[𝓝 x] _ from he.mono fun _ h => h.2)
  have de := DFunLike.congr_fun dh.fderiv u
  simp only [dy,add_apply,smul_apply,dw,smul_zero,zero_add,
    ContinuousLinearMap.smulRight_apply] at de
  obtain ⟨g,hg,hin⟩ := hs.self_of_nhds.1.2.2
  have hz : g ∘ X =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [hs,hx.continuousAt.eventually (hg.frontier_zero hΩ.1.2.2.1)] with y h h'
    exact h' h.1.1
  have dt : fderiv ℝ g (X x) (fderiv ℝ X x u) = 0 :=
    DFunLike.congr_fun (((hg.2.2.self_of_nhds.1.differentiableAt (by simp)).hasFDerivAt.comp
      x hx.hasFDerivAt).unique ((hasFDerivAt_const _ _).congr_of_eventuallyEq hz)) u
  have hh := congrArg (fderiv ℝ g (X x)) de
  rw [map_add,dt,zero_add,map_smul,smul_eq_mul,map_zero] at hh
  have hzero : fderiv ℝ R x u = 0 := (mul_eq_zero.mp hh.symm).resolve_right hin.ne
  rw [hzero,zero_smul,add_zero] at de
  exact de.symm

end

theorem Pair.chart_rank (p : Pair Ω o A F G H)
    {D : Set (Parameters d)} {φ ψ : Parameters d → State d} {x : Parameters d}
    (hc : Chart F Ω D φ) (hx : x ∈ D) (hψ : DifferentiableAt ℝ ψ x)
    {B : Parameters d → State d} (hb : DifferentiableAt ℝ B x)
    (hs : ∀ᶠ y in 𝓝 x, Step F Ω (φ y) (B y) ∧ ψ y = exchange A F G (φ y) (B y)) :
    Injective (fderiv ℝ ψ x) := by
  have hφ := (hc.2.2 x hx).1.differentiableAt (by simp)
  have hr : recover A o G H ∘ ψ =ᶠ[𝓝 x] fun y => ((B y).1,(φ y).2) := by
    filter_upwards [hs] with y h
    rw [comp_apply,h.2,p.recover_eq h.1]
  have hout : ψ x ∈ outgoing G (ball H) := by
    rw [hs.self_of_nhds.2]
    exact p.out hs.self_of_nhds.1
  have hd := (recover_smooth (A := A) (o := o) p.dual p.polar hout.2.1
    ((ball_frontier p.polar).mp hout.1)).differentiableAt (by simp)
  have dh := (hd.hasFDerivAt.comp x hψ.hasFDerivAt).unique
    ((hb.hasFDerivAt.fst.prodMk hφ.hasFDerivAt.snd).congr_of_eventuallyEq hr)
  change Injective (fderiv ℝ ψ x).toLinearMap
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro u hu
  change fderiv ℝ ψ x u = 0 at hu
  have he := DFunLike.congr_fun dh u
  rw [ContinuousLinearMap.comp_apply,hu,map_zero] at he
  have dy : fderiv ℝ (fun y => (B y).1) x u = 0 := by
    rw [hb.hasFDerivAt.fst.fderiv]
    exact congrArg Prod.fst he.symm
  have dw : fderiv ℝ (fun y => (φ y).2) x u = 0 := by
    rw [hφ.hasFDerivAt.snd.fderiv]
    exact congrArg Prod.snd he.symm
  have dx := departure_kernel p.orig p.domain hφ.fst hb.fst hφ.snd
    (hs.mono fun _ h => ⟨h.1.1,h.1.2.1⟩) dy dw
  rw [hφ.hasFDerivAt.fst.fderiv] at dx
  rw [hφ.hasFDerivAt.snd.fderiv] at dw
  apply (hc.2.2 x hx).2
  rw [map_zero]
  exact Prod.ext dx dw

end MinkowskiBilliard.V3.Polar
