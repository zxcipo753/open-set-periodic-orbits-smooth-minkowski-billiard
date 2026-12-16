module

public import MinkowskiBilliardLean.V3.EdgeAnnulus
public import MinkowskiBilliardLean.V3.EdgeAverage

@[expose] public section
noncomputable section
open Set Filter Topology Function Real
open scoped ContDiff RealInnerProductSpace
namespace MinkowskiBilliard.V3.Triangle.Regular.Edge

open Tilt

namespace Data
variable (d : Data)
theorem rayLimit (x : ℝ) : TwoD (fun i => ray (d.e i)) (ray d.e0) x := by
  have hc : ContDiff ℝ 2 (fun p : Plane × ℝ => ray p.1 p.2) := by unfold ray;fun_prop
  exact TwoD.comp (g := fun t => (d.e0,t)) (x := x) (TwoD.fixed hc.contDiffAt)
    ((TwoD.const d.frame).pair (TwoD.fixed contDiffAt_id))

set_option maxHeartbeats 900000 in
theorem radius (x : ℝ) : TwoD (fun i => rho (d.f i) (d.e i)) (rho d.G d.e0) x := by
  have h := d.rayLimit x
  have k := (TwoD.fixed (g := R) R.contDiff.contDiffAt).comp h
  have l := TwoD.comp (g := ray d.e0) (x := x) (d.Hess (rayNe d.base x)) h
  exact (l.eval k).eval k

theorem projection {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → ℝ} {x : E} (h : ContDiff ℝ 2 f) (k : ContDiff ℝ 2 g) :
    TwoD (fun i t => proj (d.f i) (d.e i) (f t) (g t))
      (fun t => proj d.G d.e0 (f t) (g t)) x := by
  have l := TwoD.comp (g := ray d.e0) (x := f x) (d.mom (rayNe d.base _)) (d.rayLimit _)
  exact (l.comp (TwoD.fixed h.contDiffAt)).eval
    ((d.rayLimit (g x)).comp (TwoD.fixed k.contDiffAt))

theorem weights (p : (ℝ × ℝ) × ℝ) :
    TwoD (fun i => weight (rho (d.f i) (d.e i))) (weight (rho d.G d.e0)) p := by
  let g : (ℝ × ℝ) × ℝ → ℝ := fun u => u.1.1 + u.2 * (u.1.2-u.1.1)
  have h : ContDiff ℝ 2 g := by unfold g;fun_prop
  have hs := sinc_smooth
  exact (TwoD.fixed (g := fun u : (ℝ × ℝ) × ℝ => u.2 * sinc (u.2 * (u.1.2-u.1.1)))
    (x := p) (by
      apply ContDiffAt.of_le (n := (∞:ℕ∞ω)) _ (by simp)
      fun_prop)).mul (TwoD.comp (g := g) (x := p) (d.radius _) (TwoD.fixed h.contDiffAt))

theorem moments (p : ℝ × ℝ) :
    TwoD (fun i => moment (rho (d.f i) (d.e i))) (moment (rho d.G d.e0)) p :=
  avgTwo (fun i => weightSmooth (rhoSmooth (d.good i) (d.unit i)))
    (weightSmooth (rhoSmooth d.smooth d.base)) (fun u => d.weights (p,u))
end Data

end MinkowskiBilliard.V3.Triangle.Regular.Edge
