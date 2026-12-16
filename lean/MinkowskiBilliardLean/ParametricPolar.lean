module

public import MinkowskiBilliardLean.ExactSchedule
public import MinkowskiBilliardLean.CycleData

/-! Partial derivatives, momentum normals and immersion for a smooth family of spherical patch deformations. -/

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

section Partial

variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] {h : P → X → Y}

theorem slice_diff {p : P} {x : X} (hs : ContDiffAt ℝ ∞ (uncurry h) (p,x)) :
    ContDiffAt ℝ ∞ (h p) x := hs.comp x (contDiffAt_const.prodMk contDiffAt_id)

theorem partial_smooth {z : P × X} (hs : ContDiffAt ℝ ∞ (uncurry h) z) :
    ContDiffAt ℝ ∞ (fun w : P × X => fderiv ℝ (h w.1) w.2) z := by
  have hi : ContDiffAt ℝ ∞ (uncurry (fun w : P × X => h w.1)) (z,z.2) :=
    hs.comp (z,z.2) (f := fun w : (P × X) × X => (w.1.1,w.2)) (by fun_prop)
  exact hi.fderiv contDiffAt_snd (by simp)

omit [NormedSpace ℝ P] [NormedSpace ℝ X] in
theorem slices {R : P × X → Prop} {p : P} {x : X}
    (hR : ∀ᶠ z in 𝓝 (p,x), R z) : ∀ᶠ t in 𝓝 p, ∀ᶠ y in 𝓝 x, R (t,y) := by
  have ht : Tendsto (fun t => (t,x)) (𝓝 p) (𝓝 (p,x)) := tendsto_id.prodMk_nhds tendsto_const_nhds
  filter_upwards [ht.eventually (eventually_eventually_nhds.mpr hR)] with t h
  exact (show Tendsto (fun y => (t,y)) (𝓝 x) (𝓝 (t,x))
    from tendsto_const_nhds.prodMk_nhds tendsto_id).eventually h

end Partial

def form (w : U m → E m) (u : U m) := innerSL ℝ (w u)

theorem form_deriv {w : U m → E m} {u : U m} (hs : DifferentiableAt ℝ w u) (a : U m) :
    fderiv ℝ (form w) u a = innerSL ℝ (fderiv ℝ w u a) := by
  exact DFunLike.congr_fun (((innerSL ℝ (E := E m)).hasFDerivAt.comp u hs.hasFDerivAt).fderiv) a

def polar (v : E m) (w : U m → E m) (u : U m) :=
  Caps.system v (form w) u

def normal (v : E m) (w : U m → E m) (u : U m) := (polar v w u).inverse (0,1)

structure Deform (v : E m) (q : P → U m → E m) : Prop where
  smooth : ∀ᶠ z in 𝓝 (0:P × U m), ContDiffAt ℝ ∞ (uncurry q) z
  center : q 0 0 = v
  sphere : ∀ᶠ u in 𝓝 0, ‖q 0 u‖ = 1
  full : ∀ y : E m, height v y = 0 → (∀ a, inner ℝ (fderiv ℝ (q 0) 0 a) y = 0) → y = 0

theorem Deform.unit (h : Deform v q) : ‖v‖ = 1 := h.center ▸ h.sphere.self_of_nhds

theorem polar_smooth {z : P × U m} (v : E m) (hs : ContDiffAt ℝ ∞ (uncurry q) z) :
    ContDiffAt ℝ ∞ (fun y : P × U m => polar v (q y.1) y.2) z := by
  have hh : ContDiffAt ℝ ∞ (uncurry (fun p => form (q p))) z :=
    (innerSL ℝ (E := E m)).contDiff.contDiffAt.comp _ hs
  have hd := partial_smooth hh
  rw [← contDiffWithinAt_univ,contDiffWithinAt_clm_apply]
  intro x
  rw [contDiffWithinAt_univ]
  have he : ContDiffAt ℝ ∞ (fun y : P × U m => (fderiv ℝ (form (q y.1)) y.2).flip x) z := by
    rw [← contDiffWithinAt_univ,contDiffWithinAt_clm_apply]
    intro a
    rw [contDiffWithinAt_univ]
    exact (hd.clm_apply contDiffAt_const).clm_apply contDiffAt_const
  exact he.prodMk contDiffAt_const

theorem Deform.invertible (h : Deform v q) : (polar v (q 0) 0).IsInvertible := by
  apply Caps.invertible
  · rw [finrank_euclideanSpace_fin,Module.finrank_prod,Caps.dual_dim,Module.finrank_self]
    simp [U,K]
  intro y hy
  apply h.full y (congrArg Prod.snd hy)
  intro a
  have hd := (slice_diff (p := 0) (x := 0) h.smooth.self_of_nhds).differentiableAt (by simp)
  rw [← innerSL_apply_apply,← form_deriv hd]
  exact DFunLike.congr_fun (show (fderiv ℝ (form (q 0)) 0).flip y = 0 from congrArg Prod.fst hy) a

theorem Deform.near (h : Deform v q) :
    ∀ᶠ z in 𝓝 (0:P × U m), ContDiffAt ℝ ∞ (uncurry q) z ∧
      (polar v (q z.1) z.2).IsInvertible ∧
      ContDiffAt ℝ ∞ (fun y : P × U m => normal v (q y.1) y.2) z := by
  filter_upwards [h.smooth,(polar_smooth v h.smooth.self_of_nhds).continuousAt.eventually
    h.invertible.eventually_nhds] with z hz hi
  exact ⟨hz,hi,(hi.contDiffAt_map_inverse.comp z (polar_smooth v hz)).clm_apply contDiffAt_const⟩

variable {w : U m → E m} {u : U m}

theorem polar_eq (v : E m) (w : U m → E m) (u : U m) (y : E m) (c : ℝ) :
    polar v w u y = (0,c) ↔ (∀ a, fderiv ℝ (form w) u a y = 0) ∧ height v y = c := by
  rw [polar,Caps.system,ContinuousLinearMap.prod_apply,Prod.mk.injEq]
  exact and_congr_left' ⟨fun hh a => DFunLike.congr_fun hh a,fun hh => ContinuousLinearMap.ext hh⟩

theorem normal_eq (hi : (polar v w u).IsInvertible) :
    (∀ a, fderiv ℝ (form w) u a (normal v w u) = 0) ∧ height v (normal v w u) = 1 :=
  (polar_eq _ _ _ _ _).mp (hi.inverse_apply_eq.mp rfl).symm

theorem normal_unique (hi : (polar v w u).IsInvertible) (y : E m) :
    (∀ a, fderiv ℝ (form w) u a y = 0) ↔ ∃ t : ℝ, y = t • normal v w u := by
  constructor
  · intro h
    refine ⟨height v y,hi.injective ?_⟩
    rw [(polar_eq _ _ _ _ _).mpr ⟨h,rfl⟩,map_smul,(polar_eq _ _ _ _ _).mpr (normal_eq hi),
      Prod.smul_mk,smul_zero,smul_eq_mul,mul_one]
  rintro ⟨t,rfl⟩ a
  rw [map_smul,(normal_eq hi).1 a,smul_zero]

theorem polar_rank (hi : (polar v w u).IsInvertible) (a : U m)
    (ha : fderiv ℝ (form w) u a = 0) : a = 0 := by
  ext j
  obtain ⟨y,hy⟩ := hi.surjective (ContinuousLinearMap.proj j,0)
  have hh : (fderiv ℝ (form w) u).flip y = ContinuousLinearMap.proj j := congrArg Prod.fst hy
  have he := DFunLike.congr_fun hh a
  rw [ContinuousLinearMap.flip_apply,ha,zero_apply] at he
  exact he.symm

end Circular
end MinkowskiBilliard
