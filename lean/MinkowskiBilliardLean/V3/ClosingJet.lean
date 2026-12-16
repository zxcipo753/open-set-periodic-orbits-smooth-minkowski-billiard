module

public import MinkowskiBilliardLean.V3.MovingRays

/-! The exact first jet of the shortest-side angular equation, including the acceleration term. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff RealInnerProductSpace
namespace MinkowskiBilliard.V3.Triangle.Regular



open Tilt
variable {f g u v : ℝ → ℝ}

theorem Same.plus (h : Same f g) (k : Same u v) :
    Same (fun t => f t + u t) (fun t => g t + v t) := by
  refine ⟨h.left.add k.left,h.right.add k.right,congrArg₂ (· + ·) h.val k.val,?_⟩
  rw [(h.left.hasDerivAt.fun_add k.left.hasDerivAt).deriv,
    (h.right.hasDerivAt.fun_add k.right.hasDerivAt).deriv,h.rate,k.rate]

theorem divide (h : Same (fun t => f t * u t) g)
    (hu : DifferentiableAt ℝ u 0) (hn : u 0 ≠ 0) : Same f (fun t => g t / u t) := by
  apply (h.times (hu.inv hn)).congr
  · filter_upwards [hu.continuousAt.eventually_ne hn] with t ht
    change f t = (u t)⁻¹ * (f t * u t)
    field_simp
  exact Eventually.of_forall fun _ => div_eq_inv_mul _ _

def velocityAngle (x : Side 2) (t : ℝ) := ⟪R (x.dir t),deriv x.dir t⟫
variable (p : Track 2)

theorem closing_jet (hb : B p 0 (p.x.dir 0) ≠ 0) (hc : C p 0 (p.z.dir 0) ≠ 0) :
    Same (fun t => -(p.y.len t * velocityAngle p.y t))
      (fun t => p.x.len t * velocityAngle p.x t * B p t (p.y.dir t) / B p t (p.x.dir t) +
        p.z.len t * velocityAngle p.z t * C p t (p.y.dir t) / C p t (p.z.dir t)) := by
  have db : DifferentiableAt ℝ (B p) 0 := (jumpD p.norm p.x p.y).differentiableAt
  have dc : DifferentiableAt ℝ (C p) 0 := (jumpD p.norm p.y p.z).differentiableAt
  have hx := p.x.dirD.differentiableAt
  have hy := p.y.dirD.differentiableAt
  have hz := p.z.dirD.differentiableAt
  have h₁ := det_rate db hy hx (sideD p.x) (first_flat p)
  have h₂ := det_rate dc hy hz (sideD p.z) (last_flat p)
  have h₃ := divide (f := fun t => ⟪R (p.y.dir t),deriv p.x.edge t⟫) h₁ (db.clm_apply hx) hb
  have h₄ := divide (f := fun t => ⟪R (p.y.dir t),deriv p.z.edge t⟫) h₂ (dc.clm_apply hz) hc
  apply (h₃.plus h₄).congr
  · filter_upwards [sweep_near p.y,
      (p.x.smooth.of_le (by simp : (1:ℕ∞ω) ≤ ∞)).eventually (by simp),
      (p.y.smooth.of_le (by simp : (1:ℕ∞ω) ≤ ∞)).eventually (by simp),
      (p.z.smooth.of_le (by simp : (1:ℕ∞ω) ≤ ∞)).eventually (by simp)] with t ht ha hb' hc'
    have hd := (((ha.differentiableAt (by simp)).hasDerivAt.add
      (hb'.differentiableAt (by simp)).hasDerivAt).add (hc'.differentiableAt (by simp)).hasDerivAt).unique
      ((hasDerivAt_const t (0:Plane)).congr_of_eventuallyEq (Eventually.of_forall p.closed))
    have hh := congrArg (fun w => ⟪R (p.y.dir t),w⟫) hd
    simp only [inner_add_right,inner_zero_right] at hh
    rw [velocityAngle,← ht,sweep]
    linarith
  filter_upwards [sweep_near p.x,sweep_near p.z] with t hx' hz'
  rw [velocityAngle,velocityAngle,← hx',← hz']
  rfl

end MinkowskiBilliard.V3.Triangle.Regular
