module

public import MinkowskiBilliardLean.V3.PlaneRun
public import MinkowskiBilliardLean.V3.PlaneResponse

/-! The angular speeds at the fixed contact have opposite limits. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff RealInnerProductSpace
namespace MinkowskiBilliard.V3.Triangle.Regular



open Tilt

theorem spin_eq (x : Side 2) : x.spin = ⟪R (x.dir 0),x.spin⟫ • R (x.dir 0) := by
  have h := split_unit x.unit x.spin
  rw [x.orth,zero_smul,zero_add] at h
  exact h

theorem spin_relation (p : Track 2) (hx : p.x.spin = R (p.x.dir 0)) :
    ⟪R (p.z.dir 0),p.z.spin⟫ * (rad p.F p.z 0 * az p 0) = rad p.F p.x 0 * ax p 0 := by
  obtain ⟨μ,hμ⟩ := n_rate p
  rw [N,(jumpD p.norm p.z p.x).deriv] at hμ
  have h := DFunLike.congr_fun hμ (T p)
  rw [sub_apply,smul_apply,smul_eq_mul,show jump p.F p.z p.x 0 (T p) = 0 from rot_zero _,
    mul_zero,matrix p.norm p.z.unit,matrix p.norm p.x.unit,hx,real_inner_self_eq_norm_sq,
    unitR p.x.unit,one_pow,mul_one,T,rot_dot,rot_dot] at h
  unfold rad az ax
  linarith

namespace Run
variable (f : Run)

theorem lz' : Tendsto (fun i => (f.p i).z.spin) along (𝓝 (-R f.z)) := by
  have hz := (f.value (u := fun i => (f.p i).z) f.hz f.lz).2.mul f.nz
  have hx := (f.value (u := fun i => (f.p i).x) f.hx f.lx).2.mul f.nx
  rw [one_mul] at hx hz
  have hh := (hx.div hz f.gp.ne').smul ((R.continuous.tendsto _).comp f.lz)
  rw [neg_div,div_self f.gp.ne',neg_one_smul] at hh
  apply hh.congr'
  filter_upwards [hz.eventually (eventually_ne_nhds f.gp.ne')] with i hi
  change (rad (f.p i).F (f.p i).x 0 * ax (f.p i) 0 /
    (rad (f.p i).F (f.p i).z 0 * az (f.p i) 0)) • R _ = _
  rw [← spin_relation (f.p i) (f.spin i),mul_div_cancel_right₀ _ hi]
  exact (spin_eq _).symm

theorem momentum_jet {u : ℕ → Side 2} {x v : Plane} (hx : ‖x‖ = 1)
    (h : Tendsto (fun i => (u i).dir 0) along (𝓝 x))
    (hd : Tendsto (fun i => (u i).spin) along (𝓝 v)) :
    Jet (fun i t => momentum (f.p i).F ((u i).edge t)) (innerSL ℝ x) (innerSL ℝ v) := by
  have hv : ⟪x,v⟫ = 0 := lim_eq (h.inner hd) tendsto_const_nhds (fun i => (u i).orth)
  have hh := app (f.jets (fun i => (u i).unit) hx h).2.1 hd
  rw [round_tangent f.smooth f.round hx hv] at hh
  exact Jet.mk' (fun i => (u i).momentumD (f.p i).norm) (f.value (u := u) hx h).1 hh

theorem jump_jet : Jet (fun i => N (f.p i)) (innerSL ℝ f.z - innerSL ℝ f.x)
    (innerSL ℝ (-R f.z) - innerSL ℝ (R f.x)) :=
  (f.momentum_jet (u := fun i => (f.p i).z) f.hz f.lz f.lz').sub
    (f.momentum_jet (u := fun i => (f.p i).x) f.hx f.lx f.lx')

theorem mu {μ : ℕ → ℝ} (hm : ∀ i, deriv (N (f.p i)) 0 = μ i • N (f.p i) 0) :
    Tendsto μ along (𝓝 ((-f.m)/f.g)) := by
  have hh := app f.jump_jet.rate f.lz
  rw [sub_apply,innerSL_apply_apply,innerSL_apply_apply,inner_neg_left,
    real_inner_comm f.z (R f.z),ortho,neg_zero,zero_sub] at hh
  apply (hh.div f.nz f.gp.ne').congr'
  filter_upwards [f.nz.eventually (eventually_ne_nhds f.gp.ne')] with i hi
  change deriv (N (f.p i)) 0 ((f.p i).z.dir 0) / az (f.p i) 0 = _
  rw [hm,smul_apply,smul_eq_mul]
  exact mul_div_cancel_right₀ _ hi

end Run

end MinkowskiBilliard.V3.Triangle.Regular
