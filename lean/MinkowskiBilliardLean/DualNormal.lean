module

public import MinkowskiBilliardLean.LocalInversion
public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension

/-! The smooth projective Gauss map of a strictly curved immersed covector patch. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff
namespace MinkowskiBilliard

namespace Caps
open Real Smoothing

variable {d : ℕ} {x v : V d} {f g : V d → ℝ}

open Shear

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  {p : P → V d →L[ℝ] ℝ} {n : P → V d}


structure Dual (v : V d) (p : P → V d →L[ℝ] ℝ) : Prop where
  dim : d = Module.finrank ℝ P + 1
  unit : ‖v‖ = 1
  smooth : ∀ᶠ a in 𝓝 0, ContDiffAt ℝ ∞ p a
  center : p 0 = height v
  tangent : ∀ u, fderiv ℝ p 0 u v = 0
  full : ∀ y, height v y = 0 → (∀ u, fderiv ℝ p 0 u y = 0) → y = 0
  curve : ∀ u, u ≠ 0 → fderiv ℝ (fderiv ℝ p) 0 u u v < 0

structure Normal (v : V d) (p : P → V d →L[ℝ] ℝ) (n : P → V d) : Prop where
  zero : n 0 = v
  near : ∀ᶠ a in 𝓝 0, ContDiffAt ℝ ∞ n a ∧ height v (n a) = 1 ∧
    ∀ y, (∀ u, fderiv ℝ p a u y = 0) ↔ ∃ t : ℝ, y = t • n a

def system (v : V d) (p : P → V d →L[ℝ] ℝ) (a : P) :
    V d →L[ℝ] (P →L[ℝ] ℝ) × ℝ :=
  (fderiv ℝ p a).flip.prod (height v)

theorem system_smooth (v : V d) {a : P} (h : ContDiffAt ℝ ∞ p a) :
    ContDiffAt ℝ ∞ (system v p) a := by
  rw [← contDiffWithinAt_univ,contDiffWithinAt_clm_apply]
  intro x
  rw [contDiffWithinAt_univ]
  have hd : ContDiffAt ℝ ∞ (fderiv ℝ p) a := h.fderiv_right (by simp)
  have he : ContDiffAt ℝ ∞ (fun u => (fderiv ℝ p u).flip x) a := by
    rw [← contDiffWithinAt_univ,contDiffWithinAt_clm_apply]
    intro z
    rw [contDiffWithinAt_univ]
    exact (hd.clm_apply contDiffAt_const).clm_apply contDiffAt_const
  exact he.prodMk contDiffAt_const

theorem Dual.normal (h : Dual v p) : ∃ n, Normal v p n := by
  have hv : (system v p 0).IsInvertible := by
    apply invertible
    · rw [finrank_euclideanSpace_fin,Module.finrank_prod,dual_dim,Module.finrank_self,h.dim]
    · intro y hy
      exact h.full y (congrArg Prod.snd hy) (fun u => DFunLike.congr_fun
        (show (fderiv ℝ p 0).flip y = 0 from congrArg Prod.fst hy) u)
  let n := fun a => (system v p a).inverse (0,1)
  have he (a : P) (y : V d) (c : ℝ) :
      system v p a y = (0,c) ↔ (∀ u, fderiv ℝ p a u y = 0) ∧ height v y = c := by
    rw [system,ContinuousLinearMap.prod_apply,Prod.mk.injEq]
    exact and_congr_left' ⟨fun hh u => DFunLike.congr_fun hh u,
      fun hh => ContinuousLinearMap.ext hh⟩
  refine ⟨n,hv.inverse_apply_eq.mpr ((he 0 v 1).mpr ⟨h.tangent,unit_height h.unit⟩).symm,?_⟩
  filter_upwards [h.smooth,(system_smooth v h.smooth.self_of_nhds).continuousAt.eventually
    hv.eventually_nhds] with a ha hi
  have hs : system v p a (n a) = (0,1) := (hi.inverse_apply_eq.mp rfl).symm
  have hh := (he _ _ _).mp hs
  refine ⟨((hi.contDiffAt_map_inverse.comp a (system_smooth v ha)).clm_apply contDiffAt_const),
    hh.2,fun y => ⟨fun hy => ⟨height v y,?_⟩,?_⟩⟩
  · have hy' := (he a y (height v y)).mpr ⟨hy,rfl⟩
    refine (hi.inverse_apply_eq.mpr hy'.symm).symm.trans (hi.inverse_apply_eq.mpr ?_)
    rw [map_smul,hs,Prod.smul_mk,smul_zero,smul_eq_mul,mul_one]
  · rintro ⟨t,rfl⟩ u
    rw [map_smul,hh.1 u,smul_zero]

omit [FiniteDimensional ℝ P] in
theorem Normal.annihilates (hn : Normal v p n) (u : P) :
    ∀ᶠ a in 𝓝 0, fderiv ℝ p a u (n a) = 0 :=
  hn.near.mono fun a ha => (ha.2.2 (n a)).mpr ⟨1,(one_smul ℝ _).symm⟩ u

omit [FiniteDimensional ℝ P] in
theorem Dual.positive (h : Dual v p) (hn : Normal v p n) {u : P} (hu : u ≠ 0) :
    0 < fderiv ℝ p 0 u (fderiv ℝ n 0 u) := by
  have hd := (h.smooth.self_of_nhds.fderiv_right (by simp : (1:ℕ∞ω)+1 ≤ ∞)).differentiableAt
    one_ne_zero
  have hc := (hn.near.self_of_nhds.1.differentiableAt (by simp)).hasFDerivAt
  have hh := (hd.hasFDerivAt.clm_apply (hasFDerivAt_const u 0)).clm_apply hc
  have eq := DFunLike.congr_fun (hh.unique ((hasFDerivAt_const (0:ℝ) 0).congr_of_eventuallyEq
    (hn.annihilates u))) u
  simp only [add_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.flip_apply,
    zero_apply,map_zero,zero_add,hn.zero] at eq
  linarith [h.curve u hu]

end Caps
end MinkowskiBilliard
