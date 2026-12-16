module

public import MinkowskiBilliardLean.V3.EdgeProfile

@[expose] public section
noncomputable section
open Set Filter Topology Function Real
open scoped ContDiff RealInnerProductSpace
namespace MinkowskiBilliard.V3.Triangle.Regular.Edge

open Tilt

def Good (f : Ang → ℝ) (q : Ang) :=
  (∀ᶠ y in 𝓝 q, DifferentiableAt ℝ f y) ∧ DifferentiableAt ℝ (fderiv ℝ f) q

theorem TwoD.good {f : ℕ → Ang → ℝ} {g : Ang → ℝ} {x : Ang} {q : ℕ → Ang}
    (h : TwoD f g x) (hq : Tendsto q along (𝓝 x)) :
    ∀ᶠ i in along, Good (f i) (q i) := by
  obtain ⟨s,hs,t,ht,he⟩ := mem_prod_iff.mp h.smooth
  filter_upwards [hs,hq.eventually (eventually_eventually_nhds.mpr ht),
    (tendsto_id.prodMk hq).eventually h.next.smooth] with i hi hh hd
  refine ⟨?_,hd⟩
  filter_upwards [hh] with y hy using he (show (i,y) ∈ s ×ˢ t from ⟨hi,hy⟩)

structure J2 (c : ℝ) (f : ℝ → ℝ) (v a : ℝ) : Prop where
  near : ∀ᶠ t in 𝓝 0, DifferentiableAt ℝ f t
  rate : HasDerivAt f v 0
  acc : HasDerivAt (deriv f) (a+c*v) 0

namespace J2
variable {c v w a b : ℝ} {f g : ℝ → ℝ}
theorem mul (h : J2 c f v a) (k : J2 c g w b) :
    J2 c (fun t => f t*g t) (v*g 0+f 0*w) (a*g 0+2*v*w+f 0*b) := by
  refine ⟨?_,h.rate.fun_mul k.rate,?_⟩
  · filter_upwards [h.near,k.near] with t ht kt using ht.mul kt
  have hd := (h.acc.fun_mul k.rate).fun_add (h.rate.fun_mul k.acc)
  rw [h.rate.deriv,k.rate.deriv] at hd
  convert hd.congr_of_eventuallyEq (f₁ := deriv (fun t => f t*g t)) _ using 1
  · ring
  filter_upwards [h.near,k.near] with t ht kt using (ht.hasDerivAt.fun_mul kt.hasDerivAt).deriv

theorem add (h : J2 c f v a) (k : J2 c g w b) :
    J2 c (fun t => f t+g t) (v+w) (a+b) := by
  refine ⟨?_,h.rate.fun_add k.rate,?_⟩
  · filter_upwards [h.near,k.near] with t ht kt using ht.add kt
  rw [show a+b+c*(v+w) = (a+c*v)+(b+c*w) by ring]
  apply (h.acc.fun_add k.acc).congr_of_eventuallyEq
  filter_upwards [h.near,k.near] with t ht kt using (ht.hasDerivAt.fun_add kt.hasDerivAt).deriv

theorem sin (h : J2 c f v a) : J2 c (fun t => Real.sin (f t)) (cos (f 0)*v)
    (-Real.sin (f 0)*v^2+cos (f 0)*a) := by
  refine ⟨?_,h.rate.sin,?_⟩
  · filter_upwards [h.near] with t ht using ht.hasDerivAt.sin.differentiableAt
  have hd := h.rate.cos.fun_mul h.acc
  rw [h.rate.deriv] at hd
  rw [show -Real.sin (f 0)*v^2+cos (f 0)*a+c*(cos (f 0)*v) =
    -Real.sin (f 0)*v*v+cos (f 0)*(a+c*v) by ring]
  apply hd.congr_of_eventuallyEq
  filter_upwards [h.near] with t ht using ht.hasDerivAt.sin.deriv

theorem zeros (h : J2 c f v a) (hs : ContDiffAt ℝ ∞ f 0) (hv : VanishThrough f 0 2) :
    v = 0 ∧ a = 0 := by
  have hh : VanishThrough (fun t => f t-f 0) 0 2 := by simpa [hv.zero_apply]
  obtain ⟨h₁,h₂⟩ := two_derivatives hs hh
  rw [h.rate.deriv] at h₁
  rw [h.acc.deriv,h₁,mul_zero,add_zero] at h₂
  exact ⟨h₁,h₂⟩
end J2

namespace Orbit
variable (o : Orbit)
def c0 := X (deriv (deriv o.g) 0)
def α := Z (deriv (deriv o.g) 0) - o.c0*o.w
def β := Y (deriv (deriv o.g) 0) - o.c0*o.v
def accel := S (o.g 0)*o.β
def dir := vel o.w o.v

theorem dg : HasDerivAt o.g o.dir 0 := by rw [dir,← o.speed];exact (o.sm.differentiableAt (by simp)).hasDerivAt
theorem dgS : ContDiffAt ℝ ∞ (deriv o.g) 0 :=
  (o.sm.fderiv_right (by simp)).clm_apply (contDiffAt_const (c := (1:ℝ)))
theorem ddg : HasDerivAt (deriv o.g) (deriv (deriv o.g) 0) 0 :=
  (o.dgS.differentiableAt (by simp)).hasDerivAt

theorem decomp : deriv (deriv o.g) 0 = o.α • ez + o.β • ey + o.c0 • o.dir := by
  ext <;> simp [α,β,c0,dir,vel,X,Y,Z,ez,ey]

theorem chain {f : Ang → ℝ} (hf : Good f (o.g 0)) :
    J2 o.c0 (fun t => f (o.g t)) (D1 f (o.g 0) o.dir)
      (Bend f (o.g 0) o.dir o.α + o.β * D1 f (o.g 0) ey) := by
  have hn := o.sm.continuousAt.eventually hf.1
  have hm := (o.sm.of_le (by simp : (1:ℕ∞ω) ≤ ∞)).eventually (by simp)
  refine ⟨?_,hf.1.self_of_nhds.hasFDerivAt.comp_hasDerivAt _ o.dg,?_⟩
  · filter_upwards [hn,hm] with t h k using h.comp t (k.differentiableAt one_ne_zero)
  have h := (hf.2.hasFDerivAt.comp_hasDerivAt 0 o.dg).clm_apply o.ddg
  rw [comp_apply,o.speed,o.decomp,map_add,map_add,map_smul,map_smul,map_smul,
    smul_eq_mul,smul_eq_mul,smul_eq_mul] at h
  have he : deriv (fun t => f (o.g t)) =ᶠ[𝓝 0] fun t => fderiv ℝ f (o.g t) (deriv o.g t) := by
    filter_upwards [hn,hm] with t ht kt
    exact (ht.hasFDerivAt.comp_hasDerivAt _ (kt.differentiableAt one_ne_zero).hasDerivAt).deriv
  convert h.congr_of_eventuallyEq he using 1
  unfold Bend D1 D2 dir
  ring
end Orbit
end MinkowskiBilliard.V3.Triangle.Regular.Edge
