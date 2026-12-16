module

public import MinkowskiBilliardLean.RoundNormal

/-! Local inversion preserving external parameters and its application to the Gauss map of the entire family. -/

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

variable [FiniteDimensional ℝ P]

theorem fiber_inverse {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y]
    {g : P → X → Y} (hg : g 0 0 = 0)
    (hs : ∀ᶠ z in 𝓝 (0:P × X), ContDiffAt ℝ ∞ (uncurry g) z)
    (hd : Module.finrank ℝ X = Module.finrank ℝ Y)
    (hi : ∀ x, fderiv ℝ (g 0) 0 x = 0 → x = 0) :
    ∃ A : P → Y → X, A 0 0 = 0 ∧
      (∀ᶠ z in 𝓝 (0:P × X), A z.1 (g z.1 z.2) = z.2) ∧
      ∀ᶠ z in 𝓝 (0:P × Y), ContDiffAt ℝ ∞ (uncurry A) z ∧ g z.1 (A z.1 z.2) = z.2 := by
  let H := fun z : P × X => (z.1,uncurry g z)
  have hz : H 0 = 0 := Prod.ext rfl hg
  have ht : ∀ᶠ z in 𝓝 0, ContDiffAt ℝ ∞ H z := hs.mono fun _ h => contDiffAt_fst.prodMk h
  have he (z : P × X) (h : fderiv ℝ H 0 z = 0) : z = 0 := by
    have h₁ := (ht.self_of_nhds.differentiableAt (by simp)).hasFDerivAt
    have h₂ : z.1 = 0 := by
      have hh := (h₁.fst.unique hasFDerivAt_fst)
      have eq := DFunLike.congr_fun hh z
      rw [ContinuousLinearMap.comp_apply,h,map_zero] at eq
      exact eq.symm
    refine Prod.ext h₂ (hi _ ?_)
    have hh := (h₁.snd.comp (0:X) (hasFDerivAt_prodMk_right (0:P) (0:X))).fderiv
    change fderiv ℝ (g 0) 0 = _ at hh
    rw [hh,ContinuousLinearMap.comp_apply,
      show (ContinuousLinearMap.inr ℝ P X) z.2 = z from Prod.ext h₂.symm rfl,
      ContinuousLinearMap.comp_apply,h,map_zero]
  obtain ⟨A,h₀,hl,hr⟩ := Caps.inverse_germ hz ht
    (by rw [Module.finrank_prod,Module.finrank_prod,hd]) he
  refine ⟨fun p y => (A (p,y)).2,congrArg Prod.snd h₀,?_,?_⟩
  · exact hl.mono fun _ h => congrArg Prod.snd h
  filter_upwards [hr] with z h
  have h₁ : (A z).1 = z.1 := congrArg Prod.fst h.2
  have h₂ : g (A z).1 (A z).2 = z.2 := congrArg Prod.snd h.2
  rw [h₁] at h₂
  exact ⟨h.1.snd,h₂⟩

structure Coordinates (v : E m) (q : P → U m → E m) (A : P → E m → U m) : Prop where
  zero : A 0 0 = 0
  left : ∀ᶠ z in 𝓝 (0:P × U m), A z.1 (normal v (q z.1) z.2 - v) = z.2
  right : ∀ᶠ z in 𝓝 (0:P × E m), ContDiffAt ℝ ∞ (uncurry A) z ∧
    normal v (q z.1) (A z.1 z.2) = v + base v z.2

theorem Deform.coordinates (h : Deform v q) : ∃ A, Coordinates v q A := by
  let Y := fun (p : P) (r : U m × ℝ) => normal v (q p) r.1 - v + r.2 • v
  have h₀ : Y 0 0 = 0 := by simp [Y,h.normal_zero]
  have hs : ∀ᶠ z in 𝓝 (0:P × U m × ℝ), ContDiffAt ℝ ∞ (uncurry Y) z := by
    let L := fun z : P × U m × ℝ => (z.1,z.2.1)
    have hl : ContDiff ℝ ∞ L := by unfold L; fun_prop
    have ht : Tendsto L (𝓝 0) (𝓝 0) := hl.continuous.tendsto _
    filter_upwards [ht.eventually h.near] with z hz
    exact ((hz.2.2.comp z hl.contDiffAt).sub contDiffAt_const).add
      ((show ContDiffAt ℝ ∞ (fun x : P × U m × ℝ => x.2.2) z by fun_prop).smul contDiffAt_const)
  have hd : Module.finrank ℝ (U m × ℝ) = Module.finrank ℝ (E m) := by
    rw [finrank_euclideanSpace_fin,Module.finrank_prod,Module.finrank_self]; simp [U,K]
  have hi (r : U m × ℝ) (hr : fderiv ℝ (Y 0) 0 r = 0) : r = 0 := by
    have dn := (h.base_near.self_of_nhds.2.1.differentiableAt (by simp)).hasFDerivAt
    have hh := ((dn.comp (f := Prod.fst) (0:U m × ℝ) hasFDerivAt_fst).sub_const v).add
      (hasFDerivAt_snd.smul_const v)
    exact Prod.ext_iff.mpr (h.base_rank r.1 r.2 ((DFunLike.congr_fun hh.fderiv r).symm.trans hr))
  obtain ⟨ψ,hψ,hl,hr⟩ := fiber_inverse h₀ hs hd hi
  let A := fun p y => (ψ p y).1
  have ha : A 0 0 = 0 := by simp [A,hψ]
  have ht : Tendsto (fun z : P × E m => (z.1,A z.1 z.2)) (𝓝 0) (𝓝 0) := by
    have hc : ContinuousAt (uncurry A) 0 := hr.self_of_nhds.1.fst.continuousAt
    exact continuousAt_fst.tendsto.prodMk_nhds (show Tendsto (uncurry A) (𝓝 0) (𝓝 0) by
      simpa only [uncurry,Prod.fst_zero,Prod.snd_zero,ha] using hc.tendsto)
  refine ⟨A,ha,?_,?_⟩
  · have hh : Tendsto (fun z : P × U m => (z.1,z.2,(0:ℝ))) (𝓝 0) (𝓝 0) :=
      continuousAt_fst.tendsto.prodMk_nhds (continuousAt_snd.tendsto.prodMk_nhds tendsto_const_nhds)
    filter_upwards [hh.eventually hl] with z he
    simpa [Y,A] using congrArg Prod.fst he
  filter_upwards [hr,ht.eventually h.near] with z hz hu
  refine ⟨hz.1.fst,?_⟩
  have he : normal v (q z.1) (A z.1 z.2) - v + (ψ z.1 z.2).2 • v = z.2 := hz.2
  have he' := congrArg (height v) he
  rw [map_add,map_sub,(normal_eq hu.2.1).2,unit_height h.unit,map_smul,unit_height h.unit,
    smul_eq_mul,mul_one,sub_self,zero_add] at he'
  rw [he'] at he
  rw [base_apply]
  exact by linear_combination (norm := module) he

end Circular
end MinkowskiBilliard
