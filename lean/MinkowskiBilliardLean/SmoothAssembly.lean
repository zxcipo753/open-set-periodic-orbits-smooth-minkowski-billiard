module

public import MinkowskiBilliardLean.RetainedChanges
public import MinkowskiBilliardLean.ChoiceLengths
public import MinkowskiBilliardLean.CycleSubdivision

/-! Passing from the actual normals of the charts to a full collision family, without a central radial alignment assumption. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff
namespace MinkowskiBilliard

namespace Circular

open Real

open Caps Shear Assembly

variable {m : ℕ} {F : Gauge (m+1)} {v : E m} {w n : U m → E m} {g : U m → U m}

abbrev J (m : ℕ) := K m × Bool
abbrev Param (m : ℕ) := J m → ℝ
abbrev Cov (m : ℕ) := E m →L[ℝ] ℝ

def Built (F : Gauge (m+1)) (q : ℕ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (_ : Nonempty I) (σ : Equiv.Perm I)
    (label : I × K m → J m) (p : I → Param m → Cov m) (M : I → K m → Param m → Cov m)
    (v Q : I → Param m → E m) (B : I → Submodule ℝ (E m)) (g : I → E m → ℝ),
    Fintype.card I = q ∧ Construction σ label p M v Q B g ∧ Retains F v p

theorem Built.planar {G : Gauge 2} {n : ℕ} (h : Built (m := 1) G (16*n+25))
    (hg : SmoothNorm G) : Planar n G := by
  obtain ⟨I,fi,hi,σ,label,p,M,v,Q,B,g,he,hc,hr⟩ := h
  unfold Planar
  rw [← he]
  exact hc.planar hg hr

theorem Built.higher {q : ℕ} (h : Built F q) (hf : SmoothNorm F) (hm : 2 ≤ m) : Higher F := by
  obtain ⟨I,fi,hi,σ,label,p,M,v,Q,B,g,-,hc,hr⟩ := h
  obtain ⟨Ω,ht,hb,ho⟩ := hc.high hf hr (Nat.succ_le_succ hm)
  exact ⟨Ω,ht,hb,_,ho⟩

variable {I : Type} [Fintype I] {w n : I → U m → E m}

theorem immersed_system (label : I × K m → J m) (h : ∀ i, Immersed (w i) (n i)) :
    PatchSystem label (pull label (form ∘ w)) (columns label (form ∘ w)) (directions label n) := by
  let q := form ∘ w
  have hs (i : I) := (select_limit label i).eventually (h i).smooth
  have hv (i : I) := (select_limit label i).eventually (h i).near
  constructor
  · intro i
    have hi : (fderiv ℝ (q i) 0).toLinearMap.ker = ⊥ := by
      apply LinearMap.ker_eq_bot'.mpr
      exact (h i).rank
    simp only [columns,map_zero]
    exact (Pi.basisFun ℝ (K m)).linearIndependent.map' _ hi
  · intro i
    exact (((hv i).self_of_nhds.1.of_le (by simp : (1:ℕ∞ω) ≤ ∞)).comp 0
      (select label i).contDiff.contDiffAt)
  · apply eventually_all.mpr
    intro i
    filter_upwards [hs i] with a ha
    refine ⟨(ha.differentiableAt (by simp)).comp a (select label i).differentiableAt,fun k => ?_⟩
    exact ((ha.fderiv_right (by simp : (∞:ℕ∞ω)+1 ≤ ∞)).comp a
      (select label i).contDiff.contDiffAt).clm_apply contDiffAt_const
  · exact (eventually_all.mpr hs).mono fun _ ha i =>
      select_deriv label ((ha i).differentiableAt (by simp))
  · apply eventually_all.mpr
    intro i
    filter_upwards [hv i] with a ha
    intro y
    rw [directions,comp_apply,← ha.2]
    refine ⟨fun hh z => ?_,fun hh k => hh _⟩
    rw [← (Pi.basisFun ℝ (K m)).sum_repr z,map_sum,sum_apply]
    exact Finset.sum_eq_zero fun k _ => by rw [map_smul,smul_apply,show
      fderiv ℝ (form (w i)) _ ((Pi.basisFun ℝ (K m)) k) y = 0 from hh k,smul_zero]


theorem assembled [Nonempty I] {σ : Equiv.Perm I} {label : I × K m → J m}
    {v : I → E m} {Q : I → Param m → E m} {B : I → Submodule ℝ (E m)} {g : I → E m → ℝ}
    (hl : Labels σ label) (hc : Lengths.Cyclic σ)
    (hw : ∀ i, Realized F (w i) (v i)) (ho : OnWalls σ (pull label (form ∘ w)) Q B g)
    (hd : (∑ i, Module.finrank ℝ (B i)) + Fintype.card (J m) = Fintype.card I * m)
    (he : ∀ i, ∃ t : ℝ, 0 < t ∧ Q (σ i) 0 - Q i 0 = t • v i)
    (ha : ∃ c, ∀ᶠ x in 𝓝 (0:Param m), action σ (fun i => pull label (form ∘ w) i x)
      (fun i => Q i x) = c) : Built F (Fintype.card I) := by
  choose n hn hi hr using hw
  refine ⟨I,inferInstance,inferInstance,σ,label,_,_,_,Q,B,g,rfl,
    ⟨hl,hc,immersed_system label hi,ho,by simp [J,K,mul_comm],by simpa only [K,Fintype.card_fin] using hd,
      ?_,ha⟩,active_retains label hr⟩
  intro i
  simpa only [directions,comp_apply,map_zero,hn] using he i

end Circular
end MinkowskiBilliard
