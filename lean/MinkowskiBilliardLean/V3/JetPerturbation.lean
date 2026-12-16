module

public import MinkowskiBilliardLean.V3.JetInterpolation

/-! Simultaneous control of angular derivatives under finite-dimensional perturbations. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function Real
open scoped ContDiff
namespace MinkowskiBilliard.V3.Planar

theorem angular_period (f : P → ℝ) (j : ℕ) :
    Periodic (iteratedDeriv j (f ∘ direction)) (2*π) := by
  have he : (fun t => (f ∘ direction) (t+2*π)) = f ∘ direction := by
    funext t
    simp [direction]
  intro t
  exact congrFun ((iteratedDeriv_comp_add_const j (f ∘ direction) (2*π)).symm.trans
    (congrArg (iteratedDeriv j) he)) t

theorem eventually_near {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G : E → P → ℝ} (hs : ∀ x, x ≠ 0 → ContDiffAt ℝ ∞ (uncurry G) (0,x))
    (k : ℕ) {ε : ℝ} (he : 0 < ε) : ∀ᶠ c in 𝓝 0, Near (G 0) (G c) k ε := by
  let g := fun c => G c ∘ direction
  have hh (t : ℝ) : ContDiffAt ℝ ∞ (uncurry g) (0,t) :=
    (hs _ (direction_ne t)).comp (f := fun z : E × ℝ => (z.1,direction z.2)) (0,t)
      (contDiffAt_fst.prodMk (direction_smooth.contDiffAt.comp _ contDiffAt_snd))
  have hd (j : Fin (k+1)) := Circular.compact_jets (h := g)
    (isCompact_Icc (a := 0) (b := 0+2*π)) (fun t _ => hh t) j.val he
  filter_upwards [eventually_all.mpr hd] with c hc
  intro t j hj
  obtain ⟨y,hy,heq⟩ := ((angular_period (G 0) j).sub (angular_period (G c) j)).exists_mem_Ico
    (by positivity) t 0
  simp only [Pi.sub_apply] at heq
  have h := hc ⟨j,Nat.lt_succ_of_le hj⟩ y (Ico_subset_Icc_self hy)
  rw [dist_comm,dist_eq_norm] at h
  rw [heq,iteratedDeriv_eq_iteratedFDeriv,iteratedDeriv_eq_iteratedFDeriv,
    ← sub_apply,← Real.norm_eq_abs]
  exact lt_of_le_of_lt (by simpa using
    (iteratedFDeriv ℝ j (g 0) y - iteratedFDeriv ℝ j (g c) y).le_opNorm (fun _ => 1)) h

namespace BasisFamily

def perturb (b : BasisFamily) (f : P → ℝ) (c : JetList) (x : P) :=
  f x + ∑ p, c p.1 p.2 * b.fn p x

variable (b : BasisFamily) {f : P → ℝ}

@[simp] theorem perturb_zero : b.perturb f 0 = f := by
  funext x
  simp [perturb]

theorem perturb_hom (hf : Homogeneous f) (c : JetList) : Homogeneous (b.perturb f c) := by
  intro a x
  simp only [perturb,hf a x,fun p => (b.regular p).hom a x,mul_add,Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro p _
  ring

theorem perturb_smooth (hf : ∀ x, x ≠ 0 → ContDiffAt ℝ ∞ f x)
    (c : JetList) (x : P) (hx : x ≠ 0) :
    ContDiffAt ℝ ∞ (uncurry (b.perturb f)) (c,x) := by
  exact ((hf x hx).comp (c,x) contDiffAt_snd).add
    (ContDiffAt.sum (f := fun p (z : JetList × P) => coord p z.1 * b.fn p z.2)
      fun p _ => ((coord p).contDiff.contDiffAt.comp _ contDiffAt_fst).mul
        (((b.regular p).smooth x hx).comp _ contDiffAt_snd))

theorem perturb_jets (hf : ContDiff ℝ ∞ (f ∘ direction)) (c : JetList) (θ : Fin 3 → ℝ) :
    jetValues (b.perturb f c) θ = jetValues f θ + b.matrix θ c := by
  funext i j
  let g := fun p t => c p.1 p.2 * (b.fn p ∘ direction) t
  have hs (p : Entry) : ContDiffAt ℝ (j.val : ℕ∞ω) (b.fn p ∘ direction) (θ i) :=
    (b.regular p).angular.contDiffAt.of_le (by simp)
  have hg (p : Entry) (_ : p ∈ Finset.univ) : ContDiffAt ℝ (j.val : ℕ∞ω) (g p) (θ i) :=
    contDiffAt_const.mul (hs p)
  rw [Pi.add_apply,Pi.add_apply,matrix_apply]
  change iteratedDeriv j.val (fun t => (f ∘ direction) t + ∑ p, g p t) (θ i) = _
  rw [iteratedDeriv_fun_add (hf.contDiffAt.of_le (by simp)) (ContDiffAt.sum hg),
    iteratedDeriv_fun_sum hg]
  congr 1
  exact Finset.sum_congr rfl fun p _ => iteratedDeriv_const_mul _ (hs p)

end BasisFamily
end MinkowskiBilliard.V3.Planar
