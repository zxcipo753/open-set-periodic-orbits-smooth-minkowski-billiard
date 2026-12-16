module

public import MinkowskiBilliardLean.V3.PolarBall

/-! A position-momentum exchange with the negative sign on the new position. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff
namespace MinkowskiBilliard.V3.Polar

variable {d : ℕ} {Ω : Set (V d)} {F G H : Gauge d}
  {A : V d ≃L[ℝ] V d} {o v : V d} {a b c : State d}

structure Pair (Ω : Set (V d)) (o : V d) (A : V d ≃L[ℝ] V d)
    (F G H : Gauge d) : Prop where
  dim : 2 ≤ d
  domain : Domain Ω
  orig : SmoothNorm F
  dual : SmoothNorm G
  polar : SmoothNorm H
  support_eq : (G : V d → ℝ) = height Ω o A
  ball_eq : (H : V d → ℝ) = height (ball F) 0 A

def jump (A : V d ≃L[ℝ] V d) (F : Gauge d) (a b : State d) :=
  loc A F a.2 - loc A F b.2

def exchange (A : V d ≃L[ℝ] V d) (F G : Gauge d) (a b : State d) : State d :=
  (-loc A F a.2,normalized G (jump A F a b))

theorem jump_signs (A : V d ≃L[ℝ] V d) (hF : SmoothNorm F) (h : Step F Ω a b) :
    0 < pull A (jump A F a b) a.2 ∧ pull A (jump A F a b) b.2 < 0 := by
  have hv := h.1.2.1
  have hw := h.2.2.1
  obtain ⟨g,-,hin,hout,-⟩ := h.2.2.2
  have hn : a.2 ≠ b.2 := fun e => by rw [e] at hin; exact hin.not_ge hout.le
  rw [jump,map_sub,loc,loc,ContinuousLinearEquiv.apply_symm_apply,
    ContinuousLinearEquiv.apply_symm_apply,sub_apply,sub_apply,hF.euler (unit_ne_zero hv),
    hF.euler (unit_ne_zero hw),hv,hw]
  exact ⟨sub_pos.mpr (hF.strict_support hw hv hn.symm),
    sub_neg.mpr (hF.strict_support hv hw hn)⟩

theorem jump_ne (A : V d ≃L[ℝ] V d) (hF : SmoothNorm F) (h : Step F Ω a b) :
    jump A F a b ≠ 0 := by
  have hh := (jump_signs A hF h).1
  intro e
  rw [e,map_zero,zero_apply] at hh
  exact lt_irrefl _ hh

theorem jump_normal (A : V d ≃L[ℝ] V d) (hF : SmoothNorm F) (h : Step F Ω a b) :
    ∃ g, Defining Ω b.1 g ∧ ∃ t : ℝ, 0 < t ∧ pull A (jump A F a b) = t • fderiv ℝ g b.1 := by
  have hs := (jump_signs A hF h).1
  obtain ⟨g,hg,hin,-,ht⟩ := h.2.2.2
  let D := fderiv ℝ g b.1
  let L := pull A (jump A F a b)
  refine ⟨g,hg,L a.2 / D a.2,div_pos hs hin,?_⟩
  apply ContinuousLinearMap.ext
  intro w
  have hk : D (w - (D w / D a.2) • a.2) = 0 := by
    rw [map_sub,map_smul,smul_eq_mul,div_mul_cancel₀ _ hin.ne',sub_self]
  have he : L (w - (D w / D a.2) • a.2) = 0 := by
    dsimp only [L,jump,loc]
    rw [map_sub (pull A),ContinuousLinearEquiv.apply_symm_apply,
      ContinuousLinearEquiv.apply_symm_apply,sub_apply,ht _ hk,sub_self]
  rw [map_sub,map_smul,smul_eq_mul,sub_eq_zero] at he
  change L w = _
  rw [he,smul_apply,smul_eq_mul]
  change D w / D a.2 * L a.2 = L a.2 / D a.2 * D w
  ring

namespace Pair

variable (p : Pair Ω o A F G H)
include p

theorem table : Domain (ball H) := ball_domain p.dim p.polar

theorem contact (hv : F v = 1) :
    H (-loc A F v) = 1 ∧ momentum H (-loc A F v) = innerSL ℝ (-(A v)) := by
  have hh := dual_contact p.dim p.orig p.polar p.ball_eq hv
  refine ⟨(p.polar.2.1 _).trans hh.1,?_⟩
  have hu : H (-loc A F v) = 1 := (p.polar.2.1 _).trans hh.1
  have hd := (p.polar.diff (unit_ne_zero hu)).hasFDerivAt.comp
    (f := fun y => -y) (loc A F v) (hasFDerivAt_id _).neg
  have he := (hd.congr_of_eventuallyEq (show ⇑H =ᶠ[𝓝 (loc A F v)] _ from
    Eventually.of_forall fun y => (p.polar.2.1 y).symm)).unique
      (p.polar.diff (unit_ne_zero hh.1)).hasFDerivAt
  apply ContinuousLinearMap.ext
  intro w
  have h : momentum H (-loc A F v) (-w) = momentum H (loc A F v) w := DFunLike.congr_fun he w
  rw [map_neg,hh.2] at h
  rw [map_neg,neg_apply,← h,neg_neg]

theorem next (h : Step F Ω a b) :
    momentum G (normalized G (jump A F a b)) = innerSL ℝ (A (b.1-o)) := by
  have hn := jump_ne A p.orig h
  obtain ⟨g,hg,t,ht,he⟩ := jump_normal A p.orig h
  have hx := h.2.1.1
  have hm := normal_max p.domain hx hg ht he
  have hd := p.dual.diff hn
  rw [p.support_eq] at hd
  rw [p.dual.momentum_unit hn,momentum,p.support_eq]
  exact height_deriv p.domain hx.1 (height_eq p.domain hx.1 hm) hd

theorem signs (h : Step F Ω a b) :
    fderiv ℝ (level H) (-loc A F a.2) (normalized G (jump A F a b)) < 0 ∧
    0 < fderiv ℝ (level H) (-loc A F b.2) (normalized G (jump A F a b)) := by
  have ha := p.contact h.1.2.1
  have hb := p.contact h.2.2.1
  have hp := inv_pos.mpr (p.dual.pos (jump_ne A p.orig h))
  rw [level_deriv p.polar (unit_ne_zero ha.1),level_deriv p.polar (unit_ne_zero hb.1),
    ha.2,hb.2,normalized,map_smul,map_smul,smul_eq_mul,smul_eq_mul,
    innerSL_apply_apply,innerSL_apply_apply,inner_neg_left,inner_neg_left,
    real_inner_comm,real_inner_comm (jump A F a b) (A b.2),← pull_apply,← pull_apply]
  obtain ⟨hu,hv⟩ := jump_signs A p.orig h
  exact ⟨mul_neg_of_pos_of_neg hp (neg_neg_of_pos hu),mul_pos hp (neg_pos.mpr hv)⟩

theorem out (h : Step F Ω a b) : exchange A F G a b ∈ outgoing G (ball H) := by
  have ha := (p.contact h.1.2.1).1
  exact ⟨(ball_frontier p.polar).mpr ha,p.dual.unit (jump_ne A p.orig h),
    _,level_defining p.polar ha,(p.signs h).1⟩

theorem step (h : Step F Ω a b) (k : Step F Ω b c) :
    Step G (ball H) (exchange A F G a b) (exchange A F G b c) := by
  have ha := (p.contact h.1.2.1).1
  have hb := p.contact h.2.2.1
  refine ⟨p.out h,?_,(p.out k).2.1,level H,level_defining p.polar hb.1,
    (p.signs h).2,(p.signs k).1,?_⟩
  · obtain ⟨r,hr,he⟩ := p.dual.flight_time (jump_ne A p.orig h) zero_lt_one
      (show -loc A F b.2 - -loc A F a.2 = (1:ℝ) • jump A F a b by
        rw [one_smul,jump]; abel)
    change FirstFlight (ball H) (-loc A F a.2) (normalized G (jump A F a b)) (-loc A F b.2)
    rw [he]
    exact convex_firstFlight p.table.1.2.2.1 p.table.2 (level_defining p.polar ha)
      (p.signs h).1 hr (he ▸ (ball_frontier p.polar).mpr hb.1)
  intro w hw
  change fderiv ℝ (level H) (-loc A F b.2) w = 0 at hw
  rw [level_deriv p.polar (unit_ne_zero hb.1),hb.2,map_neg,neg_apply,neg_eq_zero] at hw
  change momentum G (normalized G (jump A F a b)) w =
    momentum G (normalized G (jump A F b c)) w
  obtain ⟨r,-,he,-⟩ := k.2.1.2
  rw [p.next h,p.next k,he,add_sub_right_comm,map_add,map_smul,map_add,map_smul,
    add_apply,smul_apply,hw,smul_zero,add_zero]

theorem distinct (h : Step F Ω a b) :
    -loc A F a.2 ≠ -loc A F b.2 :=
  fun he => jump_ne A p.orig h (sub_eq_zero.mpr (neg_injective he))

end Pair
end MinkowskiBilliard.V3.Polar
