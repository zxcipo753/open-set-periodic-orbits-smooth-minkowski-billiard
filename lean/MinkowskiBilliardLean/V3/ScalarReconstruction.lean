module

public import MinkowskiBilliardLean.V3.SheetReconstruction
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno

/-! Recovery of jets under changes of one scalar variable. -/

@[expose] public section
noncomputable section
open Filter Topology Function
open scoped ContDiff
namespace MinkowskiBilliard.V3.Planar

variable {A : Type} {z : A → Inputs} {a : A} {E H : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup H] [NormedSpace ℝ H]

theorem Formula.pullback {B : Type} {f : A → E} (p : B → A) {x : B}
    (hf : Formula z (p x) f) : Formula (z ∘ p) x (f ∘ p) := by
  obtain ⟨F,hF,he⟩ := hf
  exact ⟨F,hF,he.mono fun _ h t ht => h (p t) ht⟩

structure Reconstruct (z : A → Inputs) (a : A) (f : A → ℝ → E) : Prop where
  smooth : ∀ t, ContDiffAt ℝ ∞ (f t) 0
  jets : ∀ n, Formula z a (fun t => iteratedDeriv n (f t) 0)

namespace Reconstruct
variable {f : A → ℝ → E} {g : A → ℝ → H}

theorem zero (hf : Reconstruct z a f) : Formula z a (fun t => f t 0) := by
  simpa using hf.jets 0

theorem const {p : A → E} (hp : Formula z a p) : Reconstruct z a (fun t _ => p t) := by
  refine ⟨fun _ => contDiffAt_const,fun n => ?_⟩
  cases n
  · simpa using hp
  simp only [iteratedDeriv_eq_iteratedFDeriv,iteratedFDeriv_const_of_ne (Nat.succ_ne_zero _)]
  exact Formula.const _

theorem fixed {p : ℝ → E} (hp : ContDiffAt ℝ ∞ p 0) : Reconstruct z a (fun _ => p) :=
  ⟨fun _ => hp,fun _ => Formula.const _⟩

theorem pair (hf : Reconstruct z a f) (hg : Reconstruct z a g) :
    Reconstruct z a (fun t y => (f t y,g t y)) := by
  refine ⟨fun t => (hf.smooth t).prodMk (hg.smooth t),fun n => ?_⟩
  apply ((hf.jets n).pair (hg.jets n)).congr
  intro t
  have h := (hf.smooth t).prodMk (hg.smooth t)
  apply Prod.ext
  · simp only [iteratedDeriv_eq_iteratedFDeriv]
    have he := (ContinuousLinearMap.fst ℝ E H).iteratedFDeriv_comp_left h (i := n) (by simp)
    exact DFunLike.congr_fun he (fun _ => 1)
  simp only [iteratedDeriv_eq_iteratedFDeriv]
  have he := (ContinuousLinearMap.snd ℝ E H).iteratedFDeriv_comp_left h (i := n) (by simp)
  exact DFunLike.congr_fun he (fun _ => 1)

theorem analytic {T : E → H} (hf : Reconstruct z a f) (ht : ContDiff ℝ ω T) :
    Reconstruct z a (fun t => T ∘ f t) := by
  have hT : ContDiff ℝ ∞ T := ht.of_le (by simp)
  refine ⟨fun t => hT.contDiffAt.comp _ (hf.smooth t),fun n => ?_⟩
  simp_rw [fun t => iteratedDeriv_vcomp_eq_sum_orderedFinpartition
    (i := n) (hT.contDiffAt (x := f t 0)) (hf.smooth t) (by simp)]
  apply Formula.sum
  intro c
  apply (hf.zero.comp (ht.iteratedFDeriv_right (m := ω) (i := c.length)
    (by simp)).contDiffAt).multi
  exact fun i => hf.jets _

theorem derivs {u : A → ℝ → ℝ} (hu : Reconstruct z a u) :
    Reconstruct z a (fun t => deriv (u t)) := by
  refine ⟨fun t => ((hu.smooth t).fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const,
    fun n => ?_⟩
  simp_rw [← iteratedDeriv_succ']
  exact hu.jets _

theorem cancel {u w : A → ℝ → ℝ} (hu : Reconstruct z a u)
    (hw : ∀ t, ContDiffAt ℝ ∞ (w t) (u t 0))
    (hc : Reconstruct z a (fun t => w t ∘ u t)) (hn : ∀ t, deriv (u t) 0 ≠ 0) (n : ℕ) :
    Formula z a (fun t => iteratedDeriv n (w t) (u t 0)) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    let d := OrderedFinpartition.atomic n
    let R := fun t (c : OrderedFinpartition n) =>
      (∏ j, iteratedDeriv (c.partSize j) (u t) 0) * iteratedDeriv c.length (w t) (u t 0)
    have hr : Formula z a (fun t => ∑ c : OrderedFinpartition n,
        if c = d then (0:ℝ) else R t c) := by
      apply Formula.sum
      intro c
      by_cases he : c = d
      · simp only [he,↓reduceIte]; exact Formula.const _
      simp only [he,↓reduceIte]
      exact (Formula.prod (F := fun t j => iteratedDeriv (c.partSize j) (u t) 0)
        fun _ => hu.jets _).mul (ih c.length (lt_of_le_of_ne c.length_le (mt (Jets.maximal c) he)))
    have hp : Formula z a (fun t => deriv (u t) 0 ^ n) :=
      hu.derivs.zero.comp (T := fun y => y ^ n) (by fun_prop)
    have hd := ((hc.jets n).sub hr).pair hp
    apply (hd.comp (T := fun x => x.1 / x.2) (contDiffAt_fst.div contDiffAt_snd
      (pow_ne_zero _ (hn a)))).congr
    intro t
    have he : iteratedDeriv n (w t ∘ u t) 0 = ∑ c, R t c :=
      iteratedDeriv_scomp_eq_sum_orderedFinpartition (hw t) (hu.smooth t) (by simp)
    have hz : ∑ c : OrderedFinpartition n, (if c = d then (0:ℝ) else R t c) =
        ∑ c ∈ Finset.univ.erase d, R t c := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ d),ite_eq_left rfl,zero_add]
      exact Finset.sum_congr rfl fun _ h => ite_eq_right (Finset.mem_erase.mp h).1
    dsimp only
    rw [he,hz,← Finset.add_sum_erase _ _ (Finset.mem_univ d),add_sub_cancel_right]
    change ((∏ _ : Fin n, iteratedDeriv 1 (u t) 0) * iteratedDeriv n (w t) (u t 0)) /
      deriv (u t) 0 ^ n = _
    simp [mul_div_cancel_left₀,hn]

end Reconstruct
end MinkowskiBilliard.V3.Planar
