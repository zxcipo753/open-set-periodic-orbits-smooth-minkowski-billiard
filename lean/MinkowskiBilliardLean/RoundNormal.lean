module

public import MinkowskiBilliardLean.ParametricPolar

/-! The central spherical patch has the expected Gauss map and support, with nonsingular affine normal coordinates. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff
namespace MinkowskiBilliard

namespace Circular

open Real

variable {m : ℕ} {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {v : E m} {q : P → U m → E m}

open Shear

theorem sphere_tangent {w : U m → E m} {u : U m} (hs : DifferentiableAt ℝ w u)
    (hsph : ∀ᶠ y in 𝓝 u, ‖w y‖ = 1) (a : U m) : inner ℝ (w u) (fderiv ℝ w u a) = 0 := by
  have he : (fun x => ‖w x‖^2) =ᶠ[𝓝 u] fun _ => (1:ℝ) :=
    hsph.mono fun _ h => by simp only [h,one_pow]
  have hh := DFunLike.congr_fun (hs.hasFDerivAt.norm_sq.unique
    ((hasFDerivAt_const (1:ℝ) u).congr_of_eventuallyEq he)) a
  simp only [smul_apply,ContinuousLinearMap.comp_apply,innerSL_apply_apply,zero_apply] at hh
  simpa using hh

theorem Deform.base_near (h : Deform v q) :
    ∀ᶠ u in 𝓝 (0:U m), ContDiffAt ℝ ∞ (q 0) u ∧
      ContDiffAt ℝ ∞ (normal v (q 0)) u ∧ 0 < height v (q 0 u) ∧
      q 0 u = height v (q 0 u) • normal v (q 0) u := by
  have ht : Tendsto (fun u => ((0:P),u)) (𝓝 (0:U m)) (𝓝 0) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  have hc : ContinuousAt (fun u => height v (q 0 u)) 0 :=
    (height v).continuous.continuousAt.comp (slice_diff (p := 0) (x := 0) h.smooth.self_of_nhds).continuousAt
  filter_upwards [ht.eventually h.near,eventually_eventually_nhds.mpr h.sphere,
    hc.eventually (lt_mem_nhds (show 0 < height v (q 0 0) by rw [h.center,unit_height h.unit]; norm_num))]
    with u hu hs hp
  have hd := slice_diff (p := 0) (x := u) hu.1
  refine ⟨hd,slice_diff (h := fun p => normal v (q p)) hu.2.2,hp,?_⟩
  obtain ⟨a,ha⟩ := (normal_unique hu.2.1 (q 0 u)).mp (fun z => by
    have hi := hd.differentiableAt (by simp)
    change fderiv ℝ (form (q 0)) u z (q 0 u) = 0
    rw [form_deriv hi,innerSL_apply_apply,real_inner_comm]
    exact sphere_tangent hi hs z)
  have he : height v (q 0 u) = a := by
    rw [ha,map_smul,(normal_eq hu.2.1).2,smul_eq_mul,mul_one]
  rw [he]
  exact ha

theorem Deform.normal_zero (h : Deform v q) : normal v (q 0) 0 = v := by
  have he := h.base_near.self_of_nhds.2.2.2
  rw [h.center,unit_height h.unit,one_smul] at he
  exact he.symm

theorem Deform.round_support (h : Deform v q) :
    ∀ᶠ u in 𝓝 (0:U m), form (q 0) u (normal v (q 0) u) = ‖normal v (q 0) u‖ := by
  filter_upwards [h.sphere,h.base_near] with u hs hu
  have he : normal v (q 0) u = (height v (q 0 u))⁻¹ • q 0 u :=
    (inv_smul_eq_iff₀ hu.2.2.1.ne').mpr hu.2.2.2 |>.symm
  rw [he,form,innerSL_apply_apply,inner_smul_right,real_inner_self_eq_norm_sq,norm_smul,hs,
    Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hu.2.2.1),one_pow]

theorem Deform.normal_deriv (h : Deform v q) :
    fderiv ℝ (normal v (q 0)) 0 = fderiv ℝ (q 0) 0 := by
  obtain ⟨hq,hn,-⟩ := h.base_near.self_of_nhds
  have hd := hq.differentiableAt (by simp)
  have hh := (height v).hasFDerivAt.comp _ hd.hasFDerivAt
  have hz : (height v).comp (fderiv ℝ (q 0) 0) = 0 := by
    ext a
    have he := sphere_tangent hd h.sphere a
    rw [h.center] at he
    exact he
  have he := (hh.smul (hn.differentiableAt (by simp)).hasFDerivAt).congr_of_eventuallyEq
    (show q 0 =ᶠ[𝓝 0] (height v ∘ q 0) • normal v (q 0) from h.base_near.mono fun _ hu => hu.2.2.2)
  rw [he.fderiv,hz,comp_apply,h.center,unit_height h.unit]
  simp

theorem Deform.base_rank (h : Deform v q) (u : U m) (r : ℝ)
    (he : fderiv ℝ (normal v (q 0)) 0 u + r • v = 0) : u = 0 ∧ r = 0 := by
  have hd := h.base_near.self_of_nhds.1.differentiableAt (by simp)
  have hh := sphere_tangent hd h.sphere u
  rw [h.center] at hh
  rw [h.normal_deriv] at he
  have hr := congrArg (height v) he
  rw [map_add,map_smul,unit_height h.unit,smul_eq_mul,mul_one,map_zero,
    show height v (fderiv ℝ (q 0) 0 u) = 0 from hh,zero_add] at hr
  refine ⟨polar_rank h.invertible u ?_,hr⟩
  rw [hr,zero_smul,add_zero] at he
  rw [form_deriv hd,he,map_zero]

end Circular
end MinkowskiBilliard
