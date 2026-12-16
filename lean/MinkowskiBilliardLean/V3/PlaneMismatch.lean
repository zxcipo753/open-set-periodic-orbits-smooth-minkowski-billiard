module

public import MinkowskiBilliardLean.V3.PlaneLaw
public import MinkowskiBilliardLean.V3.PlaneProjection

/-! The two first variations of the same normalized curvature disagree for a regular limit. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff RealInnerProductSpace
namespace MinkowskiBilliard.V3.Triangle.Regular



open Tilt
set_option maxHeartbeats 800000 in
theorem incompatible {a b g m l n o u v : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hg : 0 < g) (hm : m ≠ 0) (hp : a*l+b*n+o = 0)
    (hu : u = a*(l-o)) (hv : v = b*(n-o))
    (he : (a+b-1)*(a+b+1) = 2*a*b*g)
    (hd : (u+v)*(a+b+1)+(a+b-1)*(u+v) = (2*u*b+2*a*v)*g+2*a*b*(-2*m))
    (hk : (u+v)*g^2-2*(a+b-1)*g*m = (l+n-o+(-m)/g)*((a+b-1)*g^2)) : False := by
  subst u v
  have hL : 0 < a+b+1 := by positivity
  have hW : 0 < a+b-1 := pos_of_mul_pos_left (he.symm ▸ (by positivity : 0 < 2*a*b*g)) hL.le
  have hs : a*(l-o)+b*(n-o) = -o*(a+b+1) := by linear_combination hp
  have h₁ : (a*(l-o)+b*(n-o))*g = (l+n-o)*(a+b-1)*g - 2*(a+b-1)*m := by
    apply mul_right_cancel₀ hL.ne'
    linear_combination g*hd - (a+b-1)*g*hs - ((l+n-2*o)*g-2*m)*he
  rw [add_mul (l+n-o),show -m/g*((a+b-1)*g^2) = -m*(a+b-1)*g by field_simp] at hk
  have h₂ : (a*(l-o)+b*(n-o))*g = (l+n-o)*(a+b-1)*g + (a+b-1)*m := by
    apply mul_right_cancel₀ hg.ne'
    linear_combination hk
  exact mul_ne_zero hW.ne' hm (by linarith)


namespace Run
variable (f : Run)

set_option maxHeartbeats 800000 in
include f in
theorem impossible : False := by
  obtain ⟨l,n,o,v,hl,hn,ho,hy,hp⟩ := f.lengths
  have ha := ratio (x := fun i => (f.p i).x) (y := fun i => (f.p i).y) f.la hl ho
  have hb := ratio (x := fun i => (f.p i).z) (y := fun i => (f.p i).y) f.lb hn ho
  obtain ⟨he,hd⟩ := f.cosine ha hb
  choose u hu using fun i => realize (f.p i)
  choose μ hm using fun i => n_rate (f.p i)
  have hx := f.radius (u := fun i => (f.p i).x) f.hx f.lx f.lx'
  have hz := f.radius (u := fun i => (f.p i).z) f.hz f.lz f.lz'
  have ht := f.transfer_limit hu hy
  have H : Jet (fun i => curvature (f.p i) (u i)) ((f.a+f.b-1)*f.g^2)
      ((f.a*(l-o)+f.b*(n-o))*f.g^2-2*(f.a+f.b-1)*f.g*f.m) := by
    convert ((hb.mul ((hx.mul f.ax_jet).mul f.ax_jet)).add
      (ha.mul ((hz.mul f.az_jet).mul f.az_jet))).add ((hz.mul ht).mul f.az_jet) using 1
    · rfl
    · ring
    ring
  have hk := lim_eq H.rate ((((hl.add hn).sub ho).add (f.mu hm)).mul H.val)
    (fun i => curvature_rate (f.p i) (u i) (hu i) (hm i))
  exact incompatible f.ha f.hb f.gp f.mn hp rfl rfl he hd hk

end Run

end MinkowskiBilliard.V3.Triangle.Regular
