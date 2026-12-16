module

public import MinkowskiBilliardLean.V3.TangencyNull

/-! The two flight equations supply the projective tangency identity. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function MeasureTheory
open scoped ContDiff
namespace MinkowskiBilliard.V3.Planar.Projective

variable {X Y : ℝ → P} {Ω : Set P} {p q : Plane → P} {a : Plane}

def action (X Y : ℝ → P) (p q : Plane → P) (a : Plane) : Record :=
  (inner ℝ (p a-q a) (Y a.2-X a.1),q a)

structure Flight (Ω : Set P) (X Y : ℝ → P) (p q : Plane → P) (a : Plane) : Prop where
  source : X a.1 ∈ frontier Ω
  target : Y a.2 ∈ frontier Ω
  xs : ContDiffAt ℝ ∞ X a.1
  ys : ContDiffAt ℝ ∞ Y a.2
  xn : deriv X a.1 ≠ 0
  yn : deriv Y a.2 ≠ 0
  ps : ContDiffAt ℝ ∞ p a
  qs : ContDiffAt ℝ ∞ q a
  jump : inner ℝ (p a-q a) (Y a.2-X a.1) ≠ 0
  transverse : ∃ N : P →L[ℝ] ℝ, N (deriv Y a.2) = 0 ∧ N (Y a.2-X a.1) ≠ 0
  reflection : inner ℝ (p a-q a) (deriv X a.1) = 0
  chordX : inner ℝ (dx p a) (Y a.2-X a.1) = 0
  chordY : inner ℝ (dy p a) (Y a.2-X a.1) = 0

namespace Flight

variable (h : Flight Ω X Y p q a)
include h

theorem smooth : ContDiffAt ℝ ∞ (action X Y p q) a :=
  ((h.ps.sub h.qs).inner ℝ ((h.ys.comp a contDiffAt_snd).sub
    (h.xs.comp a contDiffAt_fst))).prodMk h.qs

theorem critical (hq : dx q a = 0) : dx (action X Y p q) a = 0 := by
  have hh := (((has_dx h.ps).fun_sub (has_dx h.qs)).inner ℝ
    ((h.xs.differentiableAt (by simp)).hasDerivAt.const_sub (Y a.2))).prodMk (has_dx h.qs)
  have he := (has_dx h.smooth).unique hh
  rw [he,hq,sub_zero,inner_neg_right,h.reflection,h.chordX,neg_zero,zero_add]
  rfl

theorem coefficient : (dy (action X Y p q) a).1 +
    inner ℝ (dy (action X Y p q) a).2 (Y a.2-X a.1) =
      inner ℝ (p a-q a) (deriv Y a.2) := by
  have hh := (((has_dy h.ps).fun_sub (has_dy h.qs)).inner ℝ
    ((h.ys.differentiableAt (by simp)).hasDerivAt.sub_const (X a.1))).prodMk (has_dy h.qs)
  have he := (has_dy h.smooth).unique hh
  rw [he]
  dsimp only
  rw [inner_sub_left,inner_sub_left,h.chordY]
  abel

theorem tangency : Tangency Ω X Y (action X Y p q) a := by
  refine ⟨h.source,h.target,h.xs,h.ys,h.xn,h.yn,h.smooth,?_,?_⟩
  · obtain ⟨N,hN,hN'⟩ := h.transverse
    rw [vector,h.coefficient]
    intro he
    have hn := congrArg N he
    rw [map_sub,map_smul,map_smul,hN,smul_zero,zero_sub,map_zero,neg_eq_zero,
      smul_eq_mul] at hn
    rw [(mul_eq_zero.mp hn).resolve_right hN',zero_smul,sub_zero] at he
    exact smul_ne_zero h.jump h.yn he
  have hn : innerSL ℝ (p a-q a) ≠ 0 := fun e =>
    h.jump (DFunLike.congr_fun e (Y a.2-X a.1))
  apply tangent_multiple hn h.xn h.reflection
  rw [vector,h.coefficient,innerSL_apply_apply,inner_sub_right,inner_smul_right,inner_smul_right]
  exact sub_eq_zero.mpr (mul_comm _ _)

end Flight

theorem flight_null {D : Set Plane} (ht : Table Ω) (hp : Positive Ω) (hD : IsOpen D)
    (h : ∀ a ∈ D, Flight Ω X Y p q a) :
    volume {a ∈ D | dx q a = 0} = 0 := by
  refine measure_mono_null ?_ (tangent_null ht hp hD (fun a ha => (h a ha).tangency))
  exact fun a ha => ⟨ha.1,(h a ha.1).critical ha.2⟩

theorem boundary_tangent {Z : ℝ → P} {t : ℝ} {v : P} {g : P → ℝ}
    (hz : HasDerivAt Z v t) (hm : ∀ᶠ s in 𝓝 t, Z s ∈ frontier Ω)
    (hg : Defining Ω (Z t) g) : fderiv ℝ g (Z t) v = 0 := by
  have he : g ∘ Z =ᶠ[𝓝 t] fun _ => 0 := by
    filter_upwards [hm,hz.continuousAt.eventually (Defining.frontier_iff hg)] with s h h'
    exact h'.mp h
  exact ((hg.2.2.self_of_nhds.1.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt
    t hz).unique ((hasDerivAt_const _ _).congr_of_eventuallyEq he)

variable {F : Gauge 2}

theorem dual_tangent {Z : ℝ → P} {t : ℝ} {v w : P}
    (hF : SmoothNorm F) (hz : HasDerivAt Z v t) (hm : ∀ᶠ s in 𝓝 t, Z s ∈ frontier (dualBody F))
    (he : Z t = momVector F w) (hw : F w = 1) : inner ℝ v w = 0 := by
  obtain ⟨H,hH,hb,hp⟩ := Polar.dual_frontier le_rfl hF
  rw [hb] at hm
  have hu := (Polar.ball_frontier hH).mp hm.self_of_nhds
  have h := boundary_tangent hz hm (Polar.level_defining hH hu)
  rw [Polar.level_deriv hH (unit_ne_zero hu),he,(hp w hw).2,innerSL_apply_apply] at h
  rwa [real_inner_comm]

structure TwoSteps (F : Gauge 2) (Ω : Set P) (X Y : ℝ → P) (p q : Plane → P) (a : Plane)
    : Prop where
  xs : ContDiffAt ℝ ∞ X a.1
  ys : ContDiffAt ℝ ∞ Y a.2
  xn : deriv X a.1 ≠ 0
  yn : deriv Y a.2 ≠ 0
  ps : ContDiffAt ℝ ∞ p a
  qs : ContDiffAt ℝ ∞ q a
  steps : ∃ i j k, Step F Ω i j ∧ Step F Ω j k ∧ X a.1 = j.1 ∧ Y a.2 = k.1 ∧
    p a = momVector F j.2 ∧ q a = momVector F i.2

theorem TwoSteps.flight (hF : SmoothNorm F) (h : ∀ᶠ b in 𝓝 a, TwoSteps F Ω X Y p q b) :
    Flight Ω X Y p q a := by
  have h₀ := h.self_of_nhds
  have hm : ∀ᶠ b in 𝓝 a, X b.1 ∈ frontier Ω ∧ Y b.2 ∈ frontier Ω ∧
      p b ∈ frontier (dualBody F) := by
    filter_upwards [h] with b hb
    obtain ⟨i,j,k,-,hj,hx,hy,he,-⟩ := hb.steps
    rw [hx,hy,he]
    exact ⟨hj.1.1,hj.2.1.1,phasePoint_mem hF hj.1 true⟩
  have hx := (continuousAt_id.prodMk_nhds continuousAt_const :
    Tendsto (fun t => (t,a.2)) (𝓝 a.1) (𝓝 a)).eventually hm
  have hy := (continuousAt_const.prodMk_nhds continuousAt_id :
    Tendsto (fun t => (a.1,t)) (𝓝 a.2) (𝓝 a)).eventually hm
  obtain ⟨i,j,k,hi,hj,hX,hY,hp,hq⟩ := h₀.steps
  obtain ⟨r,hr,he,-⟩ := hj.2.1.2
  have hc : Y a.2 - X a.1 = r • j.2 := by rw [hX,hY,he,add_sub_cancel_left]
  refine ⟨hm.self_of_nhds.1,hm.self_of_nhds.2.1,h₀.xs,h₀.ys,h₀.xn,h₀.yn,h₀.ps,h₀.qs,?_,?_,?_,?_,?_⟩
  · have ht : inner ℝ (momVector F i.2 - momVector F j.2) j.2 < 0 :=
      (Polar.jump_signs (ContinuousLinearEquiv.refl ℝ _) hF hi).2
    rw [hp,hq,hc,inner_smul_right,← neg_sub (momVector F i.2),inner_neg_left]
    exact mul_ne_zero hr.ne' (neg_ne_zero.mpr ht.ne)
  · obtain ⟨g,hg,hg',-⟩ := hj.2.2.2
    rw [← hY] at hg hg'
    refine ⟨fderiv ℝ g (Y a.2),boundary_tangent
      (h₀.ys.differentiableAt (by simp)).hasDerivAt (hy.mono fun _ b => b.2.1) hg,?_⟩
    rw [hc,map_smul,smul_eq_mul]
    exact mul_ne_zero hr.ne' hg'.ne'
  · obtain ⟨g,hg,-,-,hh⟩ := hi.2.2.2
    rw [← hX] at hg hh
    rw [hp,hq,inner_sub_left,mom_apply,mom_apply,hh _ (boundary_tangent
      (h₀.xs.differentiableAt (by simp)).hasDerivAt (hx.mono fun _ b => b.1) hg),sub_self]
  · rw [hc,inner_smul_right,dual_tangent hF (has_dx h₀.ps) (hx.mono fun _ b => b.2.2)
      hp hj.1.2.1,mul_zero]
  rw [hc,inner_smul_right,dual_tangent hF (has_dy h₀.ps) (hy.mono fun _ b => b.2.2)
    hp hj.1.2.1,mul_zero]

theorem two_steps_null {D : Set Plane} (hF : SmoothNorm F) (ht : Table Ω) (hp : Positive Ω)
    (hD : IsOpen D) (h : ∀ a ∈ D, TwoSteps F Ω X Y p q a) :
    volume {a ∈ D | dx q a = 0} = 0 :=
  flight_null ht hp hD (fun _ ha => TwoSteps.flight hF
    ((eventually_mem_set.mpr (hD.mem_nhds ha)).mono h))

end MinkowskiBilliard.V3.Planar.Projective
