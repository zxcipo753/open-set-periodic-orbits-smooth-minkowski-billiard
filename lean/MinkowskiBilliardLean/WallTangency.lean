module

public import MinkowskiBilliardLean.CycleFamily
public import MinkowskiBilliardLean.Positions

/-! Recover parameter rank and all tangencies from the wall germs and the derivatives of the active patches. -/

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

omit [Fintype I] in
theorem detects_of_columns (used : Surjective label)
    (hm : ∀ i, momentum F ∘ v i =ᶠ[𝓝 0] p i)
    (hd : ∀ i (u : J → ℝ), fderiv ℝ (p i) 0 u = ∑ k, u (label (i,k)) • M i k 0)
    (hi : ∀ i, LinearIndependent ℝ (fun k => M i k 0)) : Detects F v := by
  intro u hu
  funext j
  obtain ⟨⟨i,k⟩,rfl⟩ := used j
  have he := hu i
  rw [(hm i).fderiv_eq,hd] at he
  exact Fintype.linearIndependent_iff.mp (hi i) _ he k

def offset (B : I → Submodule ℝ (V d)) (i : I) :
    ((j : I) → B j) →L[ℝ] V d :=
  (B i).subtypeL.comp (ContinuousLinearMap.proj i)

omit [Fintype I] in
theorem offset_faithful (z : (j : I) → B j) (hz : ∀ i, offset B i z = 0) : z = 0 :=
  funext fun i => Subtype.ext (hz i)

theorem plane_tangent {E : Submodule ℝ (V d)} {x : V d} {f : V d → ℝ}
    (hf : ContDiffAt ℝ ∞ f x) (hz : ∀ z : E, f (x + z.val) = 0) (z : E) :
    fderiv ℝ f x z.val = 0 := by
  have hx : HasFDerivAt (fun y : E => x + y.val) E.subtypeL 0 :=
    E.subtypeL.hasFDerivAt.const_add x
  have hh := hf.differentiableAt (by simp)
  have h₁ : HasFDerivAt (fun y : E => f (x + y.val)) ((fderiv ℝ f x).comp E.subtypeL) 0 := by
    have he : x + (0:E).val = x := by simp
    exact (show HasFDerivAt f (fderiv ℝ f x) ((fun y : E => x + y.val) 0) by
      change HasFDerivAt f _ (x + (0:E).val)
      rw [he]
      exact hh.hasFDerivAt).comp (f := fun y : E => x + y.val) 0 hx
  exact DFunLike.congr_fun (h₁.unique ((hasFDerivAt_const (0:ℝ) (0:E)).congr_of_eventuallyEq
    (Eventually.of_forall hz))) z

theorem locus_tangent {x : P → V d} {f : V d → ℝ} {a : P}
    (hx : ContDiffAt ℝ ∞ x a) (hf : ContDiffAt ℝ ∞ f (x a))
    (hz : ∀ᶠ b in 𝓝 a, f (x b) = 0) (u : P) : fderiv ℝ f (x a) (fderiv ℝ x a u) = 0 :=
  DFunLike.congr_fun (((hf.differentiableAt (by simp)).hasFDerivAt.comp a
    (hx.differentiableAt (by simp)).hasFDerivAt).unique
    ((hasFDerivAt_const (0:ℝ) a).congr_of_eventuallyEq hz)) u

structure OnWalls (σ : Equiv.Perm I) (p : I → (J → ℝ) → V d →L[ℝ] ℝ)
    (Q : I → (J → ℝ) → V d) (B : I → Submodule ℝ (V d)) (g : I → V d → ℝ) : Prop where
  contact : ContactData σ (fun i => Q i 0) g
  along : ∀ᶠ a in 𝓝 (0:J → ℝ), ∀ i, ContDiffAt ℝ ∞ (Q i) a ∧ ∀ z : B i,
    g i (Q i a + z.val) = 0 ∧ ∃ c : ℝ, p (σ.symm i) a - p i a =
      c • fderiv ℝ (g i) (Q i a + z.val)

omit [Fintype I] in
theorem OnWalls.tangent (h : OnWalls σ p Q B g) (i : I) (z : B i) :
    fderiv ℝ (g i) (Q i 0) z.val = 0 :=
  plane_tangent (h.contact.smooth i).self_of_nhds
    (fun y => ((h.along.self_of_nhds i).2 y).1) z

theorem OnWalls.first (h : OnWalls σ p Q B g) :
    ∀ᶠ a in 𝓝 (0:J → ℝ), ∀ i, (∀ z : B i, p (σ.symm i) a z.val = p i a z.val) ∧
      ∀ u, p (σ.symm i) a (fderiv ℝ (Q i) a u) = p i a (fderiv ℝ (Q i) a u) := by
  apply eventually_all.mpr
  intro i
  filter_upwards [h.along,eventually_eventually_nhds.mpr h.along,
    (h.along.self_of_nhds i).1.continuousAt.eventually (h.contact.smooth i)] with a ha hb hg
  obtain ⟨-,c,hc⟩ := (ha i).2 0
  rw [Submodule.coe_zero,add_zero] at hc
  have eq (y : V d) (hy : fderiv ℝ (g i) (Q i a) y = 0) : p (σ.symm i) a y = p i a y := by
    apply sub_eq_zero.mp
    rw [← sub_apply,hc,smul_apply,hy,smul_zero]
  refine ⟨fun z => eq _ (plane_tangent hg (fun y => ((ha i).2 y).1) z),?_⟩
  intro u
  apply eq
  apply locus_tangent (ha i).1 hg _ u
  filter_upwards [hb] with b h'
  simpa using ((h' i).2 0).1

end Assembly
end MinkowskiBilliard
