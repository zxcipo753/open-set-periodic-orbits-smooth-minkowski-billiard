module

public import MinkowskiBilliardLean.V3.PlaneLimits
public import MinkowskiBilliardLean.V3.PlaneSchur

/-! Normalized limits with nondegenerate directions and side ratios. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff RealInnerProductSpace
namespace MinkowskiBilliard.V3.Triangle.Regular



open Tilt
structure Run where
  p : ℕ → Track 2
  ε : ℕ → ℝ
  small : Tendsto ε along (𝓝 0)
  close : ∀ i, Circular.Close 3 (ε i) (p i).F
  spin : ∀ i, (p i).x.spin = R ((p i).x.dir 0)
  G : Gauge 2
  smooth : SmoothNorm G
  round : (G : Plane → ℝ) = norm
  x : Plane
  y : Plane
  z : Plane
  a : ℝ
  b : ℝ
  hx : ‖x‖ = 1
  hy : ‖y‖ = 1
  hz : ‖z‖ = 1
  ha : 0 < a
  hb : 0 < b
  lx : Tendsto (fun i => (p i).x.dir 0) along (𝓝 x)
  ly : Tendsto (fun i => (p i).y.dir 0) along (𝓝 y)
  lz : Tendsto (fun i => (p i).z.dir 0) along (𝓝 z)
  la : Tendsto (fun i => (p i).x.len 0 / (p i).y.len 0) along (𝓝 a)
  lb : Tendsto (fun i => (p i).z.len 0 / (p i).y.len 0) along (𝓝 b)
  xy : ⟪x,y⟫ < 1
  yz : ⟪y,z⟫ < 1
  xz : ⟪x,z⟫ < 1
  zx : -1 < ⟪x,z⟫

namespace Run
variable (f : Run)
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 800000 in
theorem jets {u : ℕ → Plane} {x : Plane} (hu : ∀ i, ‖u i‖ = 1) (hx : ‖x‖ = 1)
    (h : Tendsto u along (𝓝 x)) :
    Tendsto (fun i => momentum (f.p i).F (u i)) along (𝓝 (momentum f.G x)) ∧
    Tendsto (fun i => H (f.p i).F (u i)) along (𝓝 (H f.G x)) ∧
    ∀ {w : ℕ → Plane} {v : Plane}, Tendsto w along (𝓝 v) →
      Tendsto (fun i => fderiv ℝ (H (f.p i).F) (u i) (w i)) along
        (𝓝 (fderiv ℝ (H f.G) x v)) := by
  have hn : x ≠ 0 := norm_ne_zero_iff.mp (by rw [hx];norm_num)
  have hp := (f.smooth.momentum_diff hn).continuousAt.tendsto.comp h
  have hh := H_smooth f.smooth hn
  refine ⟨approx hp f.small 1 ?_,approx (hh.continuousAt.tendsto.comp h) f.small 1 ?_,
    ?_⟩
  · intro i; rw [one_mul]
    exact (unit_error f.round (by decide) (f.close i) (hu i)).1
  · intro i; rw [one_mul]
    exact (unit_error f.round (by decide) (f.close i) (hu i)).2
  intro w v hw
  apply derivative_limit hh h hw f.small (fun i => H (f.p i).F)
  intro i
  have ht := f.close i (u i) (by simpa using hu i) 3 le_rfl
  rw [← f.round,jet_distance,jet_distance] at ht
  exact ht


def g := 1 - ⟪f.x,f.z⟫
def m := ⟪R f.x,f.z⟫
theorem gp : 0 < f.g := sub_pos.mpr f.xz

theorem mn : f.m ≠ 0 := by
  intro e
  have h := split_unit f.hx f.z
  rw [show ⟪R f.x,f.z⟫ = 0 from e,zero_smul,add_zero] at h
  have hh := congrArg norm h
  rw [f.hz,norm_smul,f.hx,Real.norm_eq_abs,mul_one] at hh
  linarith [abs_lt.mpr ⟨f.zx,f.xz⟩]

theorem value {u : ℕ → Side 2} {x : Plane} (hx : ‖x‖ = 1)
    (h : Tendsto (fun i => (u i).dir 0) along (𝓝 x)) :
    Tendsto (fun i => momentum (f.p i).F ((u i).edge 0)) along (𝓝 (innerSL ℝ x)) ∧
    Tendsto (fun i => rad (f.p i).F (u i) 0) along (𝓝 1) := by
  have ht := f.jets (fun i => (u i).unit) hx h
  have hp : momentum f.G x = innerSL ℝ x := ContinuousLinearMap.ext (round_unit f.round hx)
  have hr := (R.continuous.tendsto x).comp h
  have hh := app (app ht.2.1 hr) hr
  rw [round_tangent f.smooth f.round hx (ortho x),innerSL_apply_apply,real_inner_self_eq_norm_sq,
    unitR hx,one_pow] at hh
  refine ⟨?_,hh⟩
  rw [← hp]
  exact ht.1.congr' (Eventually.of_forall fun i => ((u i).momentum_eq (f.p i).norm).eq_of_nhds.symm)

theorem ln : Tendsto (fun i => N (f.p i) 0) along (𝓝 (innerSL ℝ f.z - innerSL ℝ f.x)) :=
  (f.value (u := fun i => (f.p i).z) f.hz f.lz).1.sub (f.value (u := fun i => (f.p i).x) f.hx f.lx).1

theorem lx' : Tendsto (fun i => (f.p i).x.spin) along (𝓝 (R f.x)) :=
  ((R.continuous.tendsto _).comp f.lx).congr' (Eventually.of_forall fun i => (f.spin i).symm)

theorem nx : Tendsto (fun i => ax (f.p i) 0) along (𝓝 (-f.g)) := by
  have h := app f.ln f.lx
  rw [sub_apply,innerSL_apply_apply,innerSL_apply_apply,real_inner_self_eq_norm_sq,
    f.hx,one_pow,real_inner_comm f.x f.z,← neg_sub] at h
  exact h

theorem nz : Tendsto (fun i => az (f.p i) 0) along (𝓝 f.g) := by
  have h := app f.ln f.lz
  rw [sub_apply,innerSL_apply_apply,innerSL_apply_apply,real_inner_self_eq_norm_sq,f.hz,one_pow] at h
  exact h

end Run

end MinkowskiBilliard.V3.Triangle.Regular
