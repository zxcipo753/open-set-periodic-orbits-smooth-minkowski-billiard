module

public import MinkowskiBilliardLean.V3.EdgeSlope

@[expose] public section
noncomputable section
open Set Filter Topology Function Real
open scoped ContDiff RealInnerProductSpace
namespace MinkowskiBilliard.V3.Triangle.Regular.Edge

open Tilt

def axis (a b c : ℝ) : Ang := (a,b,c)
def line (v : Ang) (t : ℝ) := t • v

theorem lineD (v : Ang) : HasDerivAt (line v) v 0 := by
  simpa using! (hasDerivAt_id' (0:ℝ)).smul_const v
@[simp] theorem line0 (v : Ang) : line v 0 = 0 := zero_smul _ _
theorem lineT (a : ℝ) : Tang (fun t => t*a) 0 a :=
  ⟨zero_mul _,by simpa using! (hasDerivAt_id' (0:ℝ)).mul_const a⟩

theorem evalLine {f : Ang → ℝ} {v : Ang} {a b : ℝ} (hd : DifferentiableAt ℝ f 0)
    (h : Tang (fun t => f (line v t)) a b) : fderiv ℝ f 0 v = b := by
  have he : DifferentiableAt ℝ f (line v 0) := by rwa [line0]
  have hh := (he.hasFDerivAt.comp_hasDerivAt 0 (lineD v)).unique h.rate
  rwa [line0] at hh

namespace Model
variable (m : Model)

theorem fp : m.f0 ≠ 0 := by
  rw [f0,P,proj,ray0,m.ok.euler (norm_ne_zero_iff.mp (m.unit.trans_ne one_ne_zero))]
  exact fun h => (norm_ne_zero_iff.mp (m.unit.trans_ne one_ne_zero)) ((m.ok.1 _).mp h)

set_option maxHeartbeats 800000 in
theorem mixLine (hr : m.L 0 ≠ 0) (a b c : ℝ) :
    Tang (fun t => m.mix (line (a,b,c) t)) (4*m.f0^2*m.L 0)
      (4*m.f0^2*m.j0*(a+b-c+(c-b)/3) + 4*m.f0*m.L 0*m.l0*(2*a+b-c)) := by
  have x := lineT a
  have z := lineT b
  have y := lineT c
  have h := ((((m.radTang x).mul (m.sumTang x z x)).mul
    ((m.radTang z).mul (m.sumTang x z z))).div (m.radTang y) hr).mul
      ((m.sumTang x y x).div (m.sumTang x y y) (mul_ne_zero (by norm_num) m.fp))
  have hf := m.fp
  apply (h.mul ((m.avgTang z y).div (m.avgTang y z) (div_ne_zero hr (by norm_num)))).eq
  all_goals field_simp; ring

set_option maxHeartbeats 800000 in
theorem errLine (hr : m.L 0 ≠ 0) (a b c : ℝ) :
    Tang (fun t => m.err (line (a,b,c) t)) 0 (m.eta*(2*c+b-3*a)) := by
  have x := lineT a
  have z := lineT b
  have y := lineT c
  have hx := m.sumTang x z x
  have hz := m.sumTang x z z
  have hp := ((m.radTang x).mul hx).mul hx
  have hq := ((m.radTang z).mul hz).mul hz
  have ht := m.tailTang y z
  have h := ((((y.diff x).sin.mul ht).mul hp).add ((m.sumTang x y y).mul hq)).sub
    ((hx.add ((x.diff z).sin.mul ht)).mul (m.mixLine hr a b c))
  exact h.eq (by ring) (by unfold eta;ring)

theorem err0 (hr : m.L 0 ≠ 0) : m.err 0 = 0 := by
  simpa only [line0] using (m.errLine hr 0 0 0).val

theorem errRate (hr : m.L 0 ≠ 0) (hd : DifferentiableAt ℝ m.err 0) (v : Ang) :
    fderiv ℝ m.err 0 v = m.eta*(2*Y v+Z v-3*X v) :=
  evalLine hd (m.errLine hr _ _ _)

theorem coreRate (k : ℝ) (hd : DifferentiableAt ℝ (m.core k) 0) (v : ℝ) :
    fderiv ℝ (m.core k) 0 (1,-1,v) = 0 := by
  have x := lineT 1
  have z := lineT (-1)
  have hx := m.sumTang x z x
  have hz := m.sumTang x z z
  have ht := m.sumTang x z (Tang.const 0)
  have hp := ((m.radTang x).mul hx).mul hx
  have hq := ((m.radTang z).mul hz).mul hz
  have h := ((hx.mul hp).add (hz.mul hq)).sub ((Tang.const k).mul ((ht.mul ht).mul ht))
  exact evalLine hd (h.eq rfl (by ring))
end Model

end MinkowskiBilliard.V3.Triangle.Regular.Edge
