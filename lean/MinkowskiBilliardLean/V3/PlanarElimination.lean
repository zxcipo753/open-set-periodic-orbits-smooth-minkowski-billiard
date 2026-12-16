module

public import MinkowskiBilliardLean.V3.ChordVariation

/-! Eliminate the unknown graph velocity using the transverse scalar mixed entry. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff
namespace MinkowskiBilliard.V3.Triangle


variable {r : ℕ} {Ω : Set (V 2)} {F : Gauge 2} {a b c : State 2}
  {A : Wall Ω a.1} {B : Wall Ω b.1} {C : Wall Ω c.1} {Z : Two 2 → U 2}

theorem plane_line (w : U 2) : w = w 0 • (1 : U 2) := by
  funext i
  rw [Pi.smul_apply,Pi.one_apply,smul_eq_mul,mul_one]
  exact congrArg w (show i = 0 by omega)

theorem mixed_scalar_ne (hF : SmoothNorm F) (hΩ : Domain Ω) (hb : Step F Ω b c)
    (B : Wall Ω b.1) (C : Wall Ω c.1) :
    H F (c.1-b.1) (tangentField C 1 0) (tangentField B 1 0) ≠ 0 := by
  intro he
  have h : (1 : U 2) = 0 := by
    apply edge_nondegenerate (by decide) hΩ hF hb B C
    intro y
    rw [plane_line y,map_smul,map_smul]
    change y 0 • H F (c.1-b.1) (tangentField C 1 0) (tangentField B 1 0) = 0
    rw [he,smul_zero]
  exact one_ne_zero (congrFun h 0 : (1 : ℝ) = 0)

theorem scalar_jet {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K G N Q W P M s : E → ℝ}
    (hk : ContDiffAt ℝ ∞ K 0) (hg : ContDiffAt ℝ ∞ G 0)
    (hn : ContDiffAt ℝ ∞ N 0) (hq : ContDiffAt ℝ ∞ Q 0) (hw : ContDiffAt ℝ ∞ W 0)
    (hn₀ : N 0 ≠ 0) (hq₀ : Q 0 ≠ 0)
    (hk' : VanishThrough (fun y => K y - K 0) 0 r) (hg' : VanishThrough G 0 r)
    (he : ∀ᶠ y in 𝓝 0, K y = (M y - s y * W y) / N y ∧ G y = -(P y + s y * Q y)) :
    let R := fun y => (M y + W y * P y / Q y) / N y
    ContDiffAt ℝ ∞ R 0 ∧ VanishThrough (fun y => R y - R 0) 0 r := by
  let D := fun y => W y / (Q y * N y)
  have hd : ContDiffAt ℝ ∞ D 0 := hw.div (hq.mul hn) (mul_ne_zero hq₀ hn₀)
  let R := fun y => (M y + W y * P y / Q y) / N y
  have heq : R =ᶠ[𝓝 0] fun y => K y - G y * D y := by
    filter_upwards [he,hn.continuousAt.eventually_ne hn₀,hq.continuousAt.eventually_ne hq₀]
      with y hy hy₁ hy₂
    rw [hy.1,hy.2]
    unfold R D
    field_simp
    ring
  refine ⟨(hk.sub (hg.mul hd)).congr_of_eventuallyEq heq,?_⟩
  apply (hk'.sub (hk.sub contDiffAt_const) (hg.mul hd)
    (hg'.bilinear_left (ContinuousLinearMap.mul ℝ ℝ) hg hd)).congr
  filter_upwards [heq] with y hy
  change K y - K 0 - G y * D y = R y - R 0
  rw [hy,heq.eq_of_nhds,hg'.zero_apply]
  ring

theorem length_product {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {L R : E → ℝ} (hl : ContDiffAt ℝ ∞ L 0) (hr : ContDiffAt ℝ ∞ R 0)
    (hv : VanishThrough (fun y => L y - L 0) 0 r)
    (hw : VanishThrough (fun y => R y - R 0) 0 r) :
    VanishThrough (fun y => L y * R y - L 0 * R 0) 0 r := by
  have h₁ := hv.bilinear_left (ContinuousLinearMap.mul ℝ ℝ) (hl.sub contDiffAt_const) hr
  have h₂ := hw.bilinear_left (ContinuousLinearMap.mul ℝ ℝ) (hr.sub contDiffAt_const)
    (contDiffAt_const (c := L 0))
  apply (h₁.add ((hl.sub contDiffAt_const).mul hr) ((hr.sub contDiffAt_const).mul contDiffAt_const) h₂).congr
  filter_upwards with y
  change (L y - L 0) * R y + (R y - R 0) * L 0 = _
  ring

end MinkowskiBilliard.V3.Triangle
