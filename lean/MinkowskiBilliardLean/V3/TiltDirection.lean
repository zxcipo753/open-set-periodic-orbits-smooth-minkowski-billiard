module

public import MinkowskiBilliardLean.V3.FixedReflection

/-! Construct the desired outgoing tilt using transversality at the next actual hit. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff
namespace MinkowskiBilliard.V3.Triangle


variable {d r : ℕ} {Ω : Set (V d)} {F : Gauge d} {a b c : State d}
  {A : Wall Ω a.1} {B : Wall Ω b.1} {C : Wall Ω c.1} {Z : Two d → U d}

open scoped RealInnerProductSpace
variable {G : Gauge d}

theorem normalize_rate (hG : SmoothNorm G) (he : (G : V d → ℝ) = norm)
    {x v : V d} (hx : x ≠ 0) (hv : ⟪normalized G x,v⟫ = 0) (s : ℝ) :
    fderiv ℝ (normalized G) x (G x • v + s • x) = v := by
  have hp := hG.pos hx
  have ht : momentum G x v = 0 := by
    rw [← hG.momentum_unit hx,round_unit he (show ‖normalized G x‖ = 1 by
      rw [← he]; exact hG.unit hx),hv]
  have hh := ((hasDerivAt_inv hp.ne').comp_hasFDerivAt x (hG.diff hx).hasFDerivAt).smul (hasFDerivAt_id (𝕜 := ℝ) x)
  rw [show fderiv ℝ (normalized G) x = _ from hh.fderiv]
  simp only [add_apply,smul_apply,ContinuousLinearMap.smulRight_apply,ContinuousLinearMap.id_apply,
    smul_eq_mul]
  change (G x)⁻¹ • (G x • v + s • x) + (-(G x ^ 2)⁻¹ *
    momentum G x (G x • v + s • x)) • x = _
  rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,ht,hG.euler hx,mul_zero,zero_add,smul_add,inv_smul_smul₀ hp.ne',smul_smul,add_assoc,
    ← add_smul,show (G x)⁻¹ * s + -(G x ^ 2)⁻¹ * (s * G x) = 0 by field_simp; ring,
    zero_smul,add_zero]

theorem outgoing_tilt (hd : 2 ≤ d) (hΩ : Domain Ω) (ha : Step F Ω a b)
    (B : Wall Ω b.1) (hG : SmoothNorm G) (he : (G : V d → ℝ) = norm)
    (v : V d) (hv : ⟪normalized G (b.1-a.1),v⟫ = 0) :
    ∃ u : U d, fderiv ℝ (fun y => normalized G (B.pt y - a.1)) 0 u = v := by
  obtain ⟨g,hg,hin,-,-⟩ := ha.2.2.2
  obtain ⟨t,ht,heq,-⟩ := ha.2.1.2
  have hn : fderiv ℝ g b.1 (b.1-a.1) ≠ 0 := by
    rw [show b.1 - a.1 = t • a.2 by rw [heq,add_sub_cancel_left],map_smul,smul_eq_mul]
    exact mul_ne_zero ht.ne' hin.ne'
  obtain ⟨u,s,hu⟩ := B.span hd hΩ hg hn (G (b.1-a.1) • v)
  have hu' : fderiv ℝ B.pt 0 u = G (b.1-a.1) • v + (-s) • (b.1-a.1) := by
    rw [neg_smul,← sub_eq_add_neg,hu,add_sub_cancel_right]
  have hne : B.pt 0 - a.1 ≠ 0 := by rw [B.base]; exact chord_ne ha
  have hb := ((hG.unit_smooth hne).differentiableAt (by simp)).hasFDerivAt.comp
    (f := fun y => B.pt y - a.1) 0
    ((B.smooth.self_of_nhds.1.differentiableAt (by simp)).hasFDerivAt.sub_const a.1)
  refine ⟨u,(DFunLike.congr_fun hb.fderiv u).trans ?_⟩
  rw [ContinuousLinearMap.comp_apply,B.base,hu']
  exact normalize_rate hG he (chord_ne ha) hv _

end MinkowskiBilliard.V3.Triangle
