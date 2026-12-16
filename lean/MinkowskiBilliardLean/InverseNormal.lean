module

public import MinkowskiBilliardLean.DualNormal

/-! Inverse normal coordinates and the full Hessian of the affine support chart. -/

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


structure Inverse (v : V d) (n : P → V d) (A : V d → P) : Prop where
  zero : A 0 = 0
  left : ∀ᶠ a in 𝓝 0, A (n a - v) = a
  right : ∀ᶠ y in 𝓝 0, ContDiffAt ℝ ∞ A y ∧ n (A y) = v + base v y

theorem Dual.coordinates (h : Dual v p) (hn : Normal v p n) :
    ∃ A, Inverse v n A := by
  let Y := fun r : P × ℝ => n r.1 - v + r.2 • v
  have h₀ : Y 0 = 0 := by simp [Y,hn.zero]
  have hs : ∀ᶠ r in 𝓝 (0:P × ℝ), ContDiffAt ℝ ∞ Y r := by
    filter_upwards [continuousAt_fst.eventually hn.near] with r hr
    exact ((hr.1.comp r contDiffAt_fst).sub contDiffAt_const).add
      (contDiffAt_snd.smul contDiffAt_const)
  have hd : Module.finrank ℝ (P × ℝ) = Module.finrank ℝ (V d) := by
    rw [finrank_euclideanSpace_fin,Module.finrank_prod,Module.finrank_self,h.dim]
  have hi (r : P × ℝ) (hr : fderiv ℝ Y 0 r = 0) : r = 0 := by
    have dn := (hn.near.self_of_nhds.1.differentiableAt (by simp)).hasFDerivAt
    have he : fderiv ℝ Y 0 r = fderiv ℝ n 0 r.1 + r.2 • v := by
      have hh := ((dn.comp (f := Prod.fst) (0:P × ℝ) hasFDerivAt_fst).sub_const v).add
        (hasFDerivAt_snd.smul_const v)
      exact DFunLike.congr_fun hh.fderiv r
    rw [he] at hr
    have h₁ : r.1 = 0 := by
      by_contra hu
      have e := congrArg (fderiv ℝ p 0 r.1) hr
      rw [map_add,map_smul,h.tangent,smul_zero,add_zero,map_zero] at e
      exact (h.positive hn hu).ne' e
    rw [h₁,map_zero,zero_add] at hr
    exact Prod.ext h₁ ((smul_eq_zero.mp hr).resolve_right (norm_ne_zero_iff.mp
      (h.unit.trans_ne one_ne_zero)))
  obtain ⟨ψ,hψ,hl,hr⟩ := inverse_germ h₀ hs hd hi
  let A := fun y => (ψ y).1
  have ha : A 0 = 0 := by simp [A,hψ]
  have hc : Tendsto A (𝓝 0) (𝓝 0) := ha ▸ hr.self_of_nhds.1.fst.continuousAt.tendsto
  refine ⟨A,ha,?_,?_⟩
  · have ht : Tendsto (fun a => (a,(0:ℝ))) (𝓝 (0:P)) (𝓝 0) :=
      tendsto_id.prodMk_nhds tendsto_const_nhds
    filter_upwards [ht.eventually hl] with a he
    simpa [Y,A] using congrArg Prod.fst he
  filter_upwards [hr,hc.eventually hn.near] with y hy ha'
  refine ⟨hy.1.fst,?_⟩
  have he : n (A y) - v + (ψ y).2 • v = y := hy.2
  have he' := congrArg (height v) he
  rw [map_add,map_sub,ha'.2.1,unit_height h.unit,map_smul,unit_height h.unit,smul_eq_mul,
    mul_one,sub_self,zero_add] at he'
  rw [he'] at he
  rw [base_apply,← eq_sub_of_add_eq he]
  abel

variable {A : V d → P}

omit [FiniteDimensional ℝ P] in
theorem Inverse.limit (ha : Inverse v n A) : Tendsto A (𝓝 0) (𝓝 0) := by
  simpa only [ha.zero] using ha.right.self_of_nhds.1.continuousAt.tendsto

omit [FiniteDimensional ℝ P] in
theorem Inverse.deriv (ha : Inverse v n A) (hn : Normal v p n) (z : V d) :
    fderiv ℝ n 0 (fderiv ℝ A 0 z) = base v z := by
  have hd : HasFDerivAt n (fderiv ℝ n 0) (A 0) := by
    rw [ha.zero]
    exact (hn.near.self_of_nhds.1.differentiableAt (by simp)).hasFDerivAt
  have hh := hd.comp 0 (ha.right.self_of_nhds.1.differentiableAt (by simp)).hasFDerivAt
  exact DFunLike.congr_fun (hh.unique (((base v).hasFDerivAt.const_add v).congr_of_eventuallyEq
    (ha.right.mono fun _ hy => hy.2))) z

end Caps
end MinkowskiBilliard
