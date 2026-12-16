module

public import MinkowskiBilliardLean.V3.PlaneBoundary

/-! The moving-contact projection identities through first derivative. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff RealInnerProductSpace
namespace MinkowskiBilliard.V3.Triangle.Regular



open Tilt
variable (p : Track 2)

theorem moving_tangent {q : Plane} {Ω : Set Plane} (W : Wall Ω q) {γ : ℝ → U 2}
    {J : ℝ → Co} (hs : ContDiffAt ℝ ∞ γ 0) (h0 : γ 0 = 0)
    (hj : DifferentiableAt ℝ J 0)
    (h : ∀ w, Flat (fun s => J s (tangentField W w (γ s)))) :
    Flat (fun t => J t (deriv (W.pt ∘ γ) t)) := by
  have hw : ContDiffAt ℝ ∞ W.pt (γ 0) := by rw [h0];exact W.smooth.self_of_nhds.1
  have hl := (hw.fderiv_right (by simp)).comp 0 hs
  have hd : ContDiffAt ℝ ∞ (deriv γ) 0 :=
    (hs.fderiv_right (by simp)).clm_apply (contDiffAt_const (c := (1:ℝ)))
  apply (varying_tangent hj (hl.differentiableAt (by simp)) (hd.differentiableAt (by simp)) h).congr
  have hc := hs.continuousAt.tendsto
  rw [h0] at hc
  filter_upwards [hc.eventually W.smooth,(hs.of_le (by simp : (1:ℕ∞ω) ≤ ∞)).eventually
    (by simp)] with y hy hy'
  rw [((hy.1.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt y
    (hy'.differentiableAt (by simp)).hasDerivAt).deriv]
  rfl

theorem first_flat : Flat (fun t => B p t (deriv p.x.edge t)) := by
  apply (moving_tangent p.B p.diff p.base (jumpD p.norm p.x p.y).differentiableAt p.flatB).congr
  filter_upwards [((p.wallB.comp 0 p.diff).of_le (by simp : (1:ℕ∞ω) ≤ ∞)).eventually
    (by simp)] with t ht
  rw [show deriv p.x.edge t = _ from
    ((ht.differentiableAt (by simp)).hasDerivAt.sub_const p.a.1).deriv]
  rfl

theorem last_flat : Flat (fun t => C p t (deriv p.z.edge t)) := by
  have h := moving_tangent p.C p.diffδ p.zero (jumpD p.norm p.y p.z).differentiableAt p.flatC
  apply (h.mul (differentiableAt_const (-1:ℝ))).congr
  filter_upwards [((p.wallC.comp 0 p.diffδ).of_le (by simp : (1:ℕ∞ω) ≤ ∞)).eventually
    (by simp)] with t ht
  rw [show deriv p.z.edge t = _ from
    ((ht.differentiableAt (by simp)).hasDerivAt.const_sub p.a.1).deriv,map_neg,neg_one_mul]
  rfl

theorem sideD (x : Side 2) : DifferentiableAt ℝ (deriv x.edge) 0 :=
  by
    have h : ContDiffAt ℝ ∞ (deriv x.edge) 0 :=
      (x.smooth.fderiv_right (by simp)).clm_apply (contDiffAt_const (c := (1:ℝ)))
    exact h.differentiableAt (by simp)

def sweep (x : Side 2) (t : ℝ) := ⟪R (x.dir t),deriv x.edge t⟫

theorem sweep_near (x : Side 2) : ∀ᶠ t in 𝓝 0,
    sweep x t = x.len t * ⟪R (x.dir t),deriv x.dir t⟫ := by
  have h : ContDiffAt ℝ ∞ x.len 0 := x.smooth.norm ℝ x.nz
  have hd : ContDiffAt ℝ ∞ x.dir 0 := (h.inv x.pos.ne').smul x.smooth
  have e : x.edge =ᶠ[𝓝 0] fun t => x.len t • x.dir t := by
    filter_upwards [h.continuousAt.eventually_ne x.pos.ne'] with t ht
    exact (smul_inv_smul₀ ht (x.edge t)).symm
  filter_upwards [e.deriv,(h.of_le (by simp : (1:ℕ∞ω) ≤ ∞)).eventually (by simp),
    (hd.of_le (by simp : (1:ℕ∞ω) ≤ ∞)).eventually (by simp)] with t he hl hd'
  erw [sweep,he,((hl.differentiableAt (by simp)).hasDerivAt.smul
    (hd'.differentiableAt (by simp)).hasDerivAt).deriv,inner_add_right,
    real_inner_smul_right,real_inner_smul_right,real_inner_comm (x.dir t) (R (x.dir t)),
    ortho,mul_zero]
  simp

end MinkowskiBilliard.V3.Triangle.Regular
