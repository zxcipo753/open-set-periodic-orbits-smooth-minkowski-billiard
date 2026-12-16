module

public import MinkowskiBilliardLean.WallTangency

/-! The shared labels and the wall identities force transport of the columns and their vanishing at switches. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff
namespace MinkowskiBilliard

namespace Assembly

variable {d : ℕ} {F : Gauge d} {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
  {σ : Equiv.Perm I} {label : I × K → J}
  {p : I → (J → ℝ) → V d →L[ℝ] ℝ} {M : I → K → (J → ℝ) → V d →L[ℝ] ℝ}
  {v Q : I → (J → ℝ) → V d} {g : I → V d → ℝ}
  {B : I → Submodule ℝ (V d)}

structure Labels (σ : Equiv.Perm I) (label : I × K → J) : Prop where
  used : Surjective label
  fixed : ∀ i j k l, label (i,k) = label (j,l) → k = l
  change : ∀ k, ∃ i, label (σ.symm i,k) ≠ label (i,k)

structure PatchSystem (label : I × K → J) (p : I → (J → ℝ) → V d →L[ℝ] ℝ)
    (M : I → K → (J → ℝ) → V d →L[ℝ] ℝ) (v : I → (J → ℝ) → V d) : Prop where
  rank : ∀ i, LinearIndependent ℝ (fun k => M i k 0)
  regular : ∀ i, ContDiffAt ℝ 1 (v i) 0
  smooth : ∀ᶠ a in 𝓝 (0:J → ℝ), ∀ i,
    DifferentiableAt ℝ (p i) a ∧ ∀ k, ContDiffAt ℝ ∞ (M i k) a
  columns : ∀ᶠ a in 𝓝 (0:J → ℝ), ∀ i (u : J → ℝ),
    fderiv ℝ (p i) a u = ∑ k, u (label (i,k)) • M i k a
  normal : ∀ᶠ a in 𝓝 (0:J → ℝ), ∀ i y, (∀ k, M i k a y = 0) ↔ ∃ t : ℝ, y = t • v i a

theorem OnWalls.transfer (h : OnWalls σ p Q B g) (hp : PatchSystem label p M v)
    (i : I) (u : J → ℝ) (z : B i) :
    fderiv ℝ (p (σ.symm i)) 0 u z.val = fderiv ℝ (p i) 0 u z.val := by
  have he : (fun a => p (σ.symm i) a z.val) =ᶠ[𝓝 0] (fun a => p i a z.val) :=
    h.first.mono fun _ ha => (ha i).1 z
  have hd (j : I) := (hp.smooth.self_of_nhds j).1.hasFDerivAt.clm_apply
    (hasFDerivAt_const z.val (0:J → ℝ))
  have hh := DFunLike.congr_fun ((hd (σ.symm i)).unique ((hd i).congr_of_eventuallyEq he)) u
  simpa only [add_apply,ContinuousLinearMap.comp_apply,zero_apply,map_zero,zero_add,
    ContinuousLinearMap.flip_apply] using hh

theorem OnWalls.switches (h : OnWalls σ p Q B g) (hp : PatchSystem label p M v)
    (hl : Labels σ label) (i : I) (k : K) (z : B i) :
    M (σ.symm i) k 0 z.val = M i k 0 z.val ∧
    (label (σ.symm i,k) ≠ label (i,k) → M i k 0 z.val = 0) := by
  classical
  have hd (j l : I) : fderiv ℝ (p j) 0 (Pi.single (label (l,k)) 1) =
      if label (j,k) = label (l,k) then M j k 0 else 0 := by
    rw [hp.columns.self_of_nhds,Finset.sum_eq_single k]
    · simp only [Pi.single_apply,ite_smul,one_smul,zero_smul]
    · intro r _ hr
      rw [Pi.single_eq_of_ne (mt (hl.fixed j l r k) hr),zero_smul]
    · simp
  have h₁ := h.transfer hp i (Pi.single (label (i,k)) 1) z
  have h₂ := h.transfer hp i (Pi.single (label (σ.symm i,k)) 1) z
  rw [hd,hd,ite_eq_left rfl] at h₁ h₂
  by_cases e : label (σ.symm i,k) = label (i,k)
  · exact ⟨by rwa [ite_eq_left e] at h₁,fun he => False.elim (he e)⟩
  rw [ite_eq_right e,zero_apply] at h₁
  rw [ite_eq_right (Ne.symm e),zero_apply] at h₂
  exact ⟨h₂.trans h₁,fun _ => h₁.symm⟩

theorem OnWalls.close (h : OnWalls σ p Q B g) (hp : PatchSystem label p M v)
    (hl : Labels σ label) (cyc : σ.IsCycleOn (↑(Finset.univ : Finset I)))
    (dim : (∑ i, Module.finrank ℝ (B i)) + Fintype.card J = Fintype.card I * Fintype.card K)
    (center : ∀ i, ∃ t : ℝ, 0 < t ∧ Q (σ i) 0 - Q i 0 = t • v i 0)
    {C : ℝ} (constant : ∀ᶠ a in 𝓝 (0:J → ℝ), action σ (fun i => p i a) (fun i => Q i a) = C) :
    ∃ f : (J → ℝ) → (i : I) → B i, f 0 = 0 ∧ ∀ᶠ a in 𝓝 (0:J → ℝ), ContDiffAt ℝ ∞ f a ∧
      ∀ i, ∃ t : ℝ, 0 < t ∧
        (Q (σ i) a + (f a (σ i)).val) - (Q i a + (f a i).val) = t • v i a := by
  classical
  let n := fun i => fderiv ℝ (g i) (Q i 0)
  have cross (i : I) : n i (v i 0) < 0 := by
    obtain ⟨t,ht,he⟩ := center i
    have hc := h.contact.out i
    rw [he,map_smul,smul_eq_mul] at hc
    exact neg_of_mul_neg_right hc ht.le
  have hm (z : (i : I) → B i) (i : I) (k : K) :
      M (σ.symm i) k 0 (offset B i z) = M i k 0 (offset B i z) :=
    (h.switches hp hl i k (z i)).1
  have hs (k : K) : ∃ i, ∀ z : (i : I) → B i, M i k 0 (offset B i z) = 0 := by
    obtain ⟨i,hi⟩ := hl.change k
    exact ⟨i,fun z => (h.switches hp hl i k (z i)).2 hi⟩
  have hd : Module.finrank ℝ ((i : I) → B i) + Fintype.card J =
      Fintype.card I * Fintype.card K := by rw [Module.finrank_pi_fintype]; exact dim
  have hg' := position_equations (Z := (i : I) → B i) (P := J → ℝ) (E := V d) σ cyc label hl.used (fun j => Pi.single j (1:ℝ)) hd
    p M Q v (offset B) n C (offset_faithful (B := B)) hm hs (fun i z => h.tangent i (z i)) cross center
    (fun i => (hp.regular i).continuousAt) hp.normal
    ((hp.smooth.and h.along).mono fun _ ha i => ⟨(ha.1 i).1,(ha.2 i).1,(ha.1 i).2⟩)
    (by
      filter_upwards [hp.columns] with a ha
      intro i j
      simp only [ha,Pi.single_apply,ite_smul,one_smul,zero_smul])
    (h.first.mono fun _ ha i z => (ha i).1 (z i))
    (h.first.mono fun _ ha j i => (ha i).2 (Pi.single j 1)) constant
  obtain ⟨f,h₀,hf⟩ := hg'
  exact ⟨f,h₀,hf.mono fun a ha => ⟨ha.1,(ha.2 (f a)).mpr rfl⟩⟩

end Assembly
end MinkowskiBilliard
