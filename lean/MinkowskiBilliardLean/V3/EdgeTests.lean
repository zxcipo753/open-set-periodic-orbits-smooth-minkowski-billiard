module

public import MinkowskiBilliardLean.V3.EdgeChain

@[expose] public section
noncomputable section
open Set Filter Topology Function Real
open scoped ContDiff RealInnerProductSpace
namespace MinkowskiBilliard.V3.Triangle.Regular.Edge

open Tilt

def cx := ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)
def cz := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
def cy := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))

namespace Orbit
variable (o : Orbit)
theorem linear (L : Ang →L[ℝ] ℝ) :
    J2 o.c0 (fun t => L (o.g t)) (L o.dir) (o.α * L ez + o.β * L ey) := by
  have hn := (o.sm.of_le (by simp : (1:ℕ∞ω) ≤ ∞)).eventually (by simp)
  refine ⟨?_,L.hasFDerivAt.comp_hasDerivAt _ o.dg,?_⟩
  · filter_upwards [hn] with t ht using L.differentiableAt.comp _ (ht.differentiableAt one_ne_zero)
  have h := L.hasFDerivAt.comp_hasDerivAt 0 o.ddg
  rw [o.decomp,map_add,map_add,map_smul,map_smul,map_smul,
    smul_eq_mul,smul_eq_mul,smul_eq_mul] at h
  apply h.congr_of_eventuallyEq
  filter_upwards [hn] with t ht using
    (L.hasFDerivAt.comp_hasDerivAt _ (ht.differentiableAt one_ne_zero).hasDerivAt).deriv

theorem sineS : J2 o.c0 (fun t => S (o.g t)) (ds (o.g 0) o.dir) (dds (o.g 0) o.dir o.α) := by
  have h := (o.linear (cx-cz)).sin
  rw [show (cx-cz) ez = -1 by norm_num [cx,cz,ez],show (cx-cz) ey = 0 by norm_num [cx,cz,ey],
    mul_zero,add_zero,mul_neg_one,mul_neg,← sub_eq_add_neg] at h
  exact h

theorem sineU : J2 o.c0 (fun t => Uc (o.g t)) (du (o.g 0) o.dir)
    (ddu (o.g 0) o.dir + cos (Y (o.g 0)-X (o.g 0))*o.β) := by
  have h := (o.linear (cy-cx)).sin
  rw [show (cy-cx) ez = 0 by norm_num [cx,cy,ez],show (cy-cx) ey = 1 by norm_num [cx,cy,ey],
    mul_zero,zero_add,mul_one] at h
  exact h

theorem coreY (h : Good (o.m.core o.k) (o.g 0)) : D1 (o.m.core o.k) (o.g 0) ey = 0 := by
  have hh := h.1.self_of_nhds
  have hd := ((show DifferentiableAt ℝ (o.m.core o.k) (straight (o.g 0) ey 0) by
    rwa [straight0]).hasFDerivAt.comp_hasDerivAt 0 (straightD _ _))
  rw [straight0] at hd
  apply hd.unique
  apply (hasDerivAt_const _ (o.m.core o.k (o.g 0))).congr_of_eventuallyEq
  filter_upwards with t
  simp [straight,ey,line,Model.core,Model.nx,Model.nz,Model.n0,Model.N,Model.px,Model.pz,X,Z]

set_option maxHeartbeats 600000 in
theorem tests (hm : Good (o.m.core o.k) (o.g 0)) (he : Good o.m.err (o.g 0)) :
    Tests (o.m.core o.k) o.m.err (o.g 0) o.dir o.α o.accel := by
  have h := (o.sineU.mul (o.chain hm)).add (o.sineS.mul (o.chain he))
  obtain ⟨a,b⟩ := h.zeros o.stationary.1 o.stationary.2
  have hk : o.m.core o.k (o.g 0) = -(S (o.g 0)/Uc (o.g 0))*o.m.err (o.g 0) := by
    have h₀ := o.stationary.2.zero_apply
    unfold expression at h₀
    apply mul_left_cancel₀ o.nonU
    rw [← mul_assoc,mul_neg,mul_div_cancel₀ _ o.nonU]
    linarith
  rw [hk] at a b
  rw [o.coreY hm] at b
  constructor
  · linear_combination a
  unfold accel
  linear_combination b
end Orbit
end MinkowskiBilliard.V3.Triangle.Regular.Edge
