module

public import MinkowskiBilliardLean.V3.EdgeStable
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Calculus.ParametricIntegral

@[expose] public section
noncomputable section
open Set Filter Topology Function Real
open scoped ContDiff RealInnerProductSpace
namespace MinkowskiBilliard.V3.Triangle.Regular.Edge

open Tilt

variable {E F G H : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup H] [NormedSpace ℝ H]

theorem sinc_smooth : ContDiff ℝ ∞ sinc := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases h : x = 0
  · subst x
    rw [sinc_eq_dslope]
    obtain ⟨p,hp⟩ := analyticAt_sin (x := 0)
    exact (show AnalyticAt ℝ (dslope sin 0) 0 from
      ⟨_,hp.has_fpower_series_dslope_fslope⟩).contDiffAt
  apply (contDiff_sin.contDiffAt.div contDiffAt_id h).congr_of_eventuallyEq
  filter_upwards [eventually_ne_nhds h] with t ht using sinc_of_ne_zero ht

theorem sinc_rate : HasDerivAt sinc 0 0 := by
  have h := (sinc_smooth.differentiable (by simp) 0).hasDerivAt
  have h' := h
  rw [← neg_zero] at h'
  have k := h'.comp 0 (hasDerivAt_id' (0:ℝ)).neg
  have he : (sinc ∘ fun x => -x) = sinc := funext sinc_neg
  change HasDerivAt (sinc ∘ fun x => -x) (deriv sinc (-0) * -1) 0 at k
  rw [he,neg_zero] at k
  rwa [show deriv sinc 0 = 0 by linarith [h.unique k]] at h

namespace TwoD
variable {x : E} {f u : ℕ → E → F} {g v : E → F}

theorem const {c : ℕ → F} {a : F} (h : Tendsto c along (𝓝 a)) :
    TwoD (fun i _ => c i) (fun _ => a) x := by
  have k : One (fun i (_ : E) => c i) (fun _ => a) x :=
    ⟨Eventually.of_forall fun _ => differentiableAt_const _,
      differentiableAt_const _,Eventually.of_forall fun _ => differentiableAt_const _,
      h.comp tendsto_fst,by simpa [Lim] using (tendsto_const_nhds (x := (0 : E →L[ℝ] F)) (f := At x))⟩
  refine ⟨k,?_⟩
  apply fixedZero.change
  · filter_upwards with p; simp
  filter_upwards with t; simp
where
  fixedZero : One (fun _ _ => (0 : E →L[ℝ] F)) (fun _ => 0) x :=
    One.fixed contDiffAt_const

theorem add (a : TwoD f g x) (b : TwoD u v x) :
    TwoD (fun i t => f i t + u i t) (fun t => g t + v t) x :=
  (fixed (g := fun p : F × F => p.1 + p.2) (by fun_prop)).comp (a.pair b)

theorem sub (a : TwoD f g x) (b : TwoD u v x) :
    TwoD (fun i t => f i t - u i t) (fun t => g t - v t) x :=
  (fixed (g := fun p : F × F => p.1 - p.2) (by fun_prop)).comp (a.pair b)

theorem eval {L : ℕ → E → F →L[ℝ] G} {M : E → F →L[ℝ] G}
    (a : TwoD L M x) (b : TwoD f g x) :
    TwoD (fun i t => L i t (f i t)) (fun t => M t (g t)) x :=
  (fixed (g := fun p : (F →L[ℝ] G) × F => p.1 p.2) (by fun_prop)).comp (a.pair b)

variable {j k : ℕ → E → ℝ} {a b : E → ℝ}
theorem mul (h : TwoD j a x) (l : TwoD k b x) :
    TwoD (fun i t => j i t * k i t) (fun t => a t * b t) x :=
  (fixed (g := fun p : ℝ × ℝ => p.1 * p.2) (by fun_prop)).comp (h.pair l)

theorem div (h : TwoD j a x) (l : TwoD k b x) (hn : b x ≠ 0) :
    TwoD (fun i t => j i t / k i t) (fun t => a t / b t) x :=
  comp (g := fun t => (a t,b t)) (x := x) (fixed (g := fun p : ℝ × ℝ => p.1 / p.2)
    (contDiffAt_fst.div contDiffAt_snd (show (a x,b x).2 ≠ 0 from hn))) (h.pair l)

theorem sin (h : TwoD j a x) :
    TwoD (fun i t => Real.sin (j i t)) (fun t => Real.sin (a t)) x :=
  (fixed contDiff_sin.contDiffAt).comp h

theorem cos (h : TwoD j a x) :
    TwoD (fun i t => Real.cos (j i t)) (fun t => Real.cos (a t)) x :=
  (fixed contDiff_cos.contDiffAt).comp h

theorem sinc (h : TwoD j a x) :
    TwoD (fun i t => Real.sinc (j i t)) (fun t => Real.sinc (a t)) x :=
  (fixed ((sinc_smooth.of_le (by simp : (2:ℕ∞ω) ≤ ∞)).contDiffAt)).comp h

end TwoD
end MinkowskiBilliard.V3.Triangle.Regular.Edge
