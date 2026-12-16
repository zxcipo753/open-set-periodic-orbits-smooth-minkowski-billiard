module

public import MinkowskiBilliardLean.CoordinatePlane

/-! The spherical parametrizations at every circle center are smooth immersed charts with the specified oriented transverse coordinate. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff
namespace MinkowskiBilliard

namespace Circular

open Real

variable {m : ℕ}


open Shear
variable {a : Pair}

def transverse (i : K m) (b : Bool) (a : Pair) : U m →L[ℝ] E m :=
  (sgn b • (ContinuousLinearMap.proj i : U m →L[ℝ] ℝ)).smulRight (plane i (rot a)) + off i

def chart (i : K m) (b : Bool) (a : Pair) (u : U m) :=
  radial u • plane i a + transverse i b a u

theorem transverse_apply (i : K m) (b : Bool) (a : Pair) (u : U m) :
    transverse i b a u = (sgn b*u i) • plane i (rot a) + off i u := rfl

@[simp] theorem chart_zero (i : K m) (b : Bool) (a : Pair) :
    chart i b a 0 = plane i a := by simp [chart]

theorem chart_smooth (i : K m) (b : Bool) (a : Pair) :
    ∀ᶠ u in 𝓝 (0:U m), ContDiffAt ℝ ∞ (chart i b a) u := by
  filter_upwards [radial_near] with u hu
  exact (hu.1.smul contDiffAt_const).add (transverse i b a).contDiff.contDiffAt

theorem chart_deriv (i : K m) (b : Bool) (a : Pair) (u : U m) :
    fderiv ℝ (chart i b a) 0 u = fderiv ℝ radial 0 u • plane i a + transverse i b a u := by
  have hd := ((radial_near (m := m)).self_of_nhds.1.differentiableAt (by simp)).hasFDerivAt
  exact DFunLike.congr_fun (((hd.smul_const (plane i a)).add (transverse i b a).hasFDerivAt).fderiv) u

@[simp] theorem perp (i : K m) (b : Bool) (a : Pair) (u : U m) :
    inner ℝ (plane i a) (transverse i b a u) = 0 := by
  rw [transverse_apply,inner_add_right,inner_smul_right,plane_plane,dot_rot,plane_off,mul_zero,zero_add]

theorem transverse_sq (i : K m) (b : Bool) (ha : UnitPair a) (u : U m) :
    inner ℝ (transverse i b a u) (transverse i b a u) = norm2 u := by
  simp only [transverse_apply,inner_add_left,inner_add_right,real_inner_smul_left,
    inner_smul_right,plane_plane,ha.rotated.self,plane_off,off_plane,off_self,split_norm i u]
  linear_combination (u i)^2 * sign_sq b

theorem chart_inner (i : K m) (b : Bool) (ha : UnitPair a) (u : U m) :
    inner ℝ (plane i a) (chart i b a u) = radial u := by
  rw [chart,inner_add_right,inner_smul_right,plane_plane,ha.self,perp,mul_one,add_zero]

theorem chart_norm (i : K m) (b : Bool) (ha : UnitPair a) :
    ∀ᶠ u in 𝓝 (0:U m), ‖chart i b a u‖ = 1 := by
  filter_upwards [radial_near] with u hu
  have he : inner ℝ (chart i b a u) (chart i b a u) = 1 := by
    have hp : inner ℝ (transverse i b a u) (plane i a) = 0 := by rw [real_inner_comm,perp]
    simp only [chart,inner_add_left,inner_add_right,real_inner_smul_left,inner_smul_right,
      plane_plane,ha.self,perp,hp,transverse_sq i b ha]
    linarith [hu.2.2]
  rw [real_inner_self_eq_norm_sq] at he
  nlinarith [norm_nonneg (chart i b a u)]

theorem transverse_ker (i : K m) (b : Bool) (ha : UnitPair a)
    {u : U m} (h : transverse i b a u = 0) : u = 0 := by
  have he := (transverse_sq i b ha u).symm
  rw [h,inner_zero_left] at he
  ext j
  have hl : (u j)^2 ≤ norm2 u := Finset.single_le_sum (f := fun k => (u k)^2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
  exact (sq_eq_zero_iff.mp (le_antisymm (hl.trans_eq he) (sq_nonneg _)))

theorem chart_full (i : K m) (b : Bool) (ha : UnitPair a) (y : E m)
    (hv : height (plane i a) y = 0)
    (ht : ∀ u, inner ℝ (fderiv ℝ (chart i b a) 0 u) y = 0) : y = 0 := by
  change inner ℝ (plane i a) y = 0 at hv
  let L : (ℝ × U m) →L[ℝ] E m :=
    (ContinuousLinearMap.fst ℝ ℝ (U m)).smulRight (plane i a) +
    (transverse i b a).comp (ContinuousLinearMap.snd ℝ ℝ (U m))
  have hi : L.IsInvertible := by
    apply Caps.invertible _ (by simp [E,V,U,K,Module.finrank_prod,add_comm])
    rintro ⟨t,u⟩ he
    change t • plane i a + transverse i b a u = 0 at he
    have hh := congrArg (fun z => inner ℝ (plane i a) z) he
    simp only [inner_add_right,inner_smul_right,plane_plane,ha.self,perp,inner_zero_right,
      mul_one,add_zero] at hh
    subst t
    rw [zero_smul,zero_add] at he
    exact Prod.ext rfl (transverse_ker i b ha he)
  obtain ⟨⟨t,u⟩,he⟩ := hi.surjective y
  change t • plane i a + transverse i b a u = y at he
  have hh := ht u
  rw [chart_deriv,inner_add_left,real_inner_smul_left,hv,mul_zero,zero_add] at hh
  refine inner_self_eq_zero.mp (show inner ℝ y y = 0 from ?_)
  conv_lhs => lhs; rw [← he]
  rw [inner_add_left,real_inner_smul_left,hv,hh,mul_zero,zero_add]

theorem chart_deform {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {q : P → U m → E m} (i : K m) (b : Bool) (ha : UnitPair a)
    (hs : ∀ᶠ z in 𝓝 0, ContDiffAt ℝ ∞ (uncurry q) z) (he : q 0 =ᶠ[𝓝 0] chart i b a) :
    Deform (plane i a) q := by
  refine ⟨hs,he.eq_of_nhds.trans (chart_zero _ _ _),?_,?_⟩
  · filter_upwards [he,chart_norm i b ha] with u hu hv
    rw [hu,hv]
  rw [he.fderiv_eq]
  exact chart_full i b ha

end Circular
end MinkowskiBilliard
