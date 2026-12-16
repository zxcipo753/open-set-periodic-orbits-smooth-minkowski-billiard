module

public import MinkowskiBilliardLean.V3.EdgeOrbit

@[expose] public section
noncomputable section
open Set Filter Topology Function Real
open scoped ContDiff RealInnerProductSpace
namespace MinkowskiBilliard.V3.Triangle.Regular.Edge

open Tilt

namespace Orbit
variable (o : Orbit)

theorem ratioBounds : 0 < o.r0 ∧ o.r0 ≤ o.d0 ∧ o.d0 ≤ 1 := by
  exact ⟨div_pos o.p.y.pos o.p.x.pos,div_le_div_of_nonneg_right o.ord.1 o.p.x.pos.le,
    (div_le_one o.p.x.pos).mpr o.ord.2⟩

theorem normed : ray o.m.e o.s = o.r0 • ray o.m.e o.t + o.d0 • ray o.m.e 0 := by
  have h := o.closed.self_of_nhds
  rw [o.zero] at h
  rw [t,r0,d0,div_eq_inv_mul,div_eq_inv_mul,mul_smul,mul_smul,← smul_add,← h,
    inv_smul_smul₀ o.p.x.pos.ne']
  rfl

theorem shape : 1 = o.r0^2 + o.d0^2 + 2*o.r0*o.d0*cos o.t ∧
    cos o.s = o.d0 + o.r0*cos o.t := by
  have h := congrArg (fun v => ⟪v,v⟫) o.normed
  have k := congrArg (fun v => ⟪v,ray o.m.e 0⟫) o.normed
  simp only [inner_add_right,inner_add_left,real_inner_smul_left,real_inner_smul_right,
    rayDot o.m.unit,sub_self,cos_zero,zero_sub,cos_neg,sub_zero] at h k
  constructor <;> linarith

theorem lower : -(1/2) ≤ cos o.t := by
  obtain ⟨a,b,c⟩ := o.ratioBounds
  apply le_of_mul_le_mul_left _ (mul_pos a (a.trans_le b))
  nlinarith [o.shape.1,mul_le_mul_of_nonneg_left b a.le]

theorem xPos : 0 < cos o.s := by
  obtain ⟨a,b,-⟩ := o.ratioBounds
  nlinarith [o.shape.2,mul_le_mul_of_nonneg_left o.lower a.le]

theorem ct : cos o.t = ⟪o.p.z.dir 0,o.p.y.dir 0⟫ := by
  have hh := rayDot o.p.z.unit o.t 0
  rw [ray0,show ray (o.p.z.dir 0) o.t = _ from o.rays.self_of_nhds.2.2,sub_zero,
    real_inner_comm] at hh
  exact hh.symm

theorem tBound : |o.t| < π := by
  apply lt_of_le_of_ne o.at'
  intro he
  change |o.t| = π at he
  have hh := cos_abs o.t
  rw [he,cos_pi] at hh
  linarith [o.lower]

theorem nt : o.t ≠ 0 := by
  intro h
  have he : ray (o.p.z.dir 0) o.t = o.p.y.dir 0 := o.rays.self_of_nhds.2.2
  rw [h,ray0] at he
  apply nzC o.p
  rw [C,jump_base o.p.norm,he,sub_self]

theorem sinT : sin o.t ≠ 0 :=
  fun h => o.nt ((sin_eq_zero_iff_of_lt_of_lt (abs_lt.mp o.tBound).1 (abs_lt.mp o.tBound).2).mp h)

theorem sinS : sin o.s = o.r0*sin o.t ∧ sin (o.t-o.s) = o.d0*sin o.t := by
  have h := o.sine.self_of_nhds
  simp only [S,Tn,Uc,o.zero,sub_zero] at h
  unfold r0 d0 s t
  have hx := o.p.x.pos
  constructor <;> field_simp <;> nlinarith [h.1,h.2]

theorem ns : sin o.s ≠ 0 := o.sinS.1.trans_ne (mul_ne_zero o.ratioBounds.1.ne' o.sinT)
theorem nu : sin (o.t-o.s) ≠ 0 :=
  o.sinS.2.trans_ne (mul_ne_zero (o.ratioBounds.1.trans_le o.ratioBounds.2.1).ne' o.sinT)

theorem narrow {δ : ℝ} (hn : Narrow o.p δ) : 1-cos o.s ≤ δ := by
  have hs := o.shape
  obtain ⟨a,b,c⟩ := o.ratioBounds
  rcases hn with hn|hn
  · change o.r0 < δ at hn
    have h := o.sinS.1
    have hq : sin o.s ^ 2 ≤ o.r0^2 := by
      rw [h,mul_pow]
      exact mul_le_of_le_one_right (sq_nonneg _) (sin_sq_le_one _)
    nlinarith [sin_sq_add_cos_sq o.s,o.xPos]
  rw [← o.ct] at hn
  have htri : 1 ≤ o.r0 + o.d0 := by
    nlinarith [hs.1,mul_le_mul_of_nonneg_left (cos_le_one o.t) (mul_pos a (a.trans_le b)).le]
  nlinarith [hs.2,mul_le_mul_of_nonneg_right (b.trans c) (sub_nonneg.mpr (cos_le_one o.t))]
end Orbit
end MinkowskiBilliard.V3.Triangle.Regular.Edge
