module

public import MinkowskiBilliardLean.V3.TiltSystem

/-! Exact side and velocity identities, valid before taking any limits. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff RealInnerProductSpace
namespace MinkowskiBilliard.V3.Triangle.Tilt

variable {d : ℕ}

namespace Motion
variable {m : Motion d} {ε : ℝ}

theorem bounds (h : m.Valid ε) :
    m.R ∈ Icc (0:ℝ) 1 ∧ m.S ∈ Icc (0:ℝ) 1 ∧ m.R ≤ m.S :=
  ⟨⟨(div_pos m.z.pos m.y.pos).le,(div_le_one m.y.pos).mpr (h.ordered.1.trans h.ordered.2)⟩,
   ⟨(div_pos m.x.pos m.y.pos).le,(div_le_one m.y.pos).mpr h.ordered.2⟩,
   div_le_div_of_nonneg_right h.ordered.1 m.y.pos.le⟩

theorem normalize_sum {x y z : V d} {l n k : ℝ} (hn : 0 < n)
    (h : l • x + n • y + k • z = 0) : y = -((l / n) • x + (k / n) • z) := by
  have he : n • y = -(l • x + k • z) :=
    eq_neg_of_add_eq_zero_left (by rw [← add_assoc,add_comm (n • y),h])
  have hh := congrArg (n⁻¹ • ·) he
  rw [inv_smul_smul₀ hn.ne',smul_neg,smul_add,smul_smul,smul_smul,
    ← div_eq_inv_mul,← div_eq_inv_mul] at hh
  exact hh

theorem balance (h : m.Valid ε) : m.Y = -(m.S • m.X + m.R • m.Z) := by
  apply normalize_sum m.y.pos
  rw [X,Y,Z,m.x.expand,m.y.expand,m.z.expand,h.closed]

theorem rates (h : m.Valid ε) :
    m.y.spin + m.y.rate • m.Y =
      -(m.S • (m.x.spin + m.x.rate • m.X) + m.R • (m.z.spin + m.z.rate • m.Z)) := by
  apply normalize_sum m.y.pos
  apply ((m.x.edgeD.add m.y.edgeD).add m.z.edgeD).unique
  apply (hasDerivAt_const _ (0 : V d)).congr_of_eventuallyEq
  exact Eventually.of_forall h.closed

theorem shape (h : m.Valid ε) :
    -(1/2) ≤ ⟪m.X,m.Z⟫ ∧ ⟪m.X,m.Y⟫ ≤ 0 ∧ ⟪m.Y,m.Z⟫ ≤ 0 := by
  have hx : ⟪m.X,m.X⟫ = 1 := by rw [real_inner_self_eq_norm_sq,X,m.x.unit,one_pow]
  have hy : ⟪m.Y,m.Y⟫ = 1 := by rw [real_inner_self_eq_norm_sq,Y,m.y.unit,one_pow]
  have hz : ⟪m.Z,m.Z⟫ = 1 := by rw [real_inner_self_eq_norm_sq,Z,m.z.unit,one_pow]
  obtain ⟨hr,hs,-⟩ := bounds h
  have hr' : 0 < m.R := div_pos m.z.pos m.y.pos
  have hs' : 0 < m.S := div_pos m.x.pos m.y.pos
  simp only [balance h,inner_neg_left,inner_neg_right,inner_add_left,inner_add_right,
    real_inner_smul_left,real_inner_smul_right,hx,hz] at hy
  rw [real_inner_comm m.X m.Z] at hy
  refine ⟨?_,?_,?_⟩
  · apply le_of_mul_le_mul_right _ (mul_pos hr' hs')
    nlinarith [mul_nonneg (sub_nonneg.mpr hr.2) (sub_nonneg.mpr hs.2),hr.1,hs.1,hr.2,hs.2]
  · rw [balance h,inner_neg_right,inner_add_right,real_inner_smul_right,real_inner_smul_right,hx]
    apply le_of_mul_le_mul_right _ hs'
    nlinarith [hr.2,hr.1,sq_nonneg m.S]
  rw [balance h,inner_neg_left,inner_add_left,real_inner_smul_left,real_inner_smul_left,hz]
  apply le_of_mul_le_mul_right _ hr'
  nlinarith [hs.2,hs.1,sq_nonneg m.R]

end Motion

end MinkowskiBilliard.V3.Triangle.Tilt
