module

public import MinkowskiBilliardLean.V3.PlaneJets

/-! Calculus of simultaneous limits of values and first derivatives at the marked parameter. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff RealInnerProductSpace
namespace MinkowskiBilliard.V3.Triangle.Regular



open Tilt
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

structure Jet (f : ℕ → ℝ → E) (a b : E) : Prop where
  smooth : ∀ i, DifferentiableAt ℝ (f i) 0
  val : Tendsto (fun i => f i 0) along (𝓝 a)
  rate : Tendsto (fun i => deriv (f i) 0) along (𝓝 b)

namespace Jet
variable {f g : ℕ → ℝ → E} {a b c d : E}

theorem mk' {r : ℕ → E} (h : ∀ i, HasDerivAt (f i) (r i) 0)
    (hv : Tendsto (fun i => f i 0) along (𝓝 a)) (hr : Tendsto r along (𝓝 b)) :
    Jet f a b :=
  ⟨fun i => (h i).differentiableAt,hv,hr.congr' (Eventually.of_forall fun i => (h i).deriv.symm)⟩

theorem add (h : Jet f a b) (k : Jet g c d) : Jet (fun i t => f i t + g i t) (a+c) (b+d) :=
  mk' (fun i => (h.smooth i).hasDerivAt.add (k.smooth i).hasDerivAt) (h.val.add k.val)
    (h.rate.add k.rate)

theorem sub (h : Jet f a b) (k : Jet g c d) : Jet (fun i t => f i t - g i t) (a-c) (b-d) :=
  mk' (fun i => (h.smooth i).hasDerivAt.sub (k.smooth i).hasDerivAt) (h.val.sub k.val)
    (h.rate.sub k.rate)

theorem eval {L : ℕ → ℝ → E →L[ℝ] F} {A B : E →L[ℝ] F}
    (H : Jet L A B) (h : Jet f a b) : Jet (fun i t => L i t (f i t)) (A a) (B a + A b) :=
  mk' (fun i => (H.smooth i).hasDerivAt.clm_apply (h.smooth i).hasDerivAt)
    (app H.val h.val) ((app H.rate h.val).add (app H.val h.rate))

theorem const {u : ℕ → E} (hu : Tendsto u along (𝓝 a)) : Jet (fun i _ => u i) a 0 :=
  mk' (fun _ => hasDerivAt_const _ _) hu tendsto_const_nhds

theorem linear (h : Jet f a b) (L : E →L[ℝ] F) : Jet (fun i t => L (f i t)) (L a) (L b) :=
  mk' (fun i => L.hasFDerivAt.comp_hasDerivAt 0 (h.smooth i).hasDerivAt)
    ((L.continuous.tendsto _).comp h.val) ((L.continuous.tendsto _).comp h.rate)

variable {x y : ℕ → ℝ → ℝ} {u v w r : ℝ}

theorem mul (h : Jet x u v) (k : Jet y w r) :
    Jet (fun i t => x i t * y i t) (u*w) (v*w+u*r) :=
  mk' (fun i => (h.smooth i).hasDerivAt.fun_mul (k.smooth i).hasDerivAt)
    (h.val.mul k.val) ((h.rate.mul k.val).add (h.val.mul k.rate))

theorem transfer (h : Jet x u v) (he : ∀ i, Same (x i) (y i)) : Jet y u v :=
  ⟨fun i => (he i).right,h.val.congr' (Eventually.of_forall fun i => (he i).val),
    h.rate.congr' (Eventually.of_forall fun i => (he i).rate)⟩

theorem cancel (k : Jet y w r) (hw : w ≠ 0) (h : Jet (fun i t => x i t * y i t) (u*w) (v*w+u*r))
    (hs : ∀ i, DifferentiableAt ℝ (x i) 0) : Jet x u v := by
  have hx : Tendsto (fun i => x i 0) along (𝓝 u) := by
    have H := h.val.div k.val hw
    rw [mul_div_cancel_right₀ _ hw] at H
    apply H.congr'
    filter_upwards [k.val.eventually (eventually_ne_nhds hw)] with i hi
    exact mul_div_cancel_right₀ _ hi
  refine ⟨hs,hx,?_⟩
  have H := (h.rate.sub (hx.mul k.rate)).div k.val hw
  rw [add_sub_cancel_right,mul_div_cancel_right₀ _ hw] at H
  apply H.congr'
  filter_upwards [k.val.eventually (eventually_ne_nhds hw)] with i hi
  rw [Pi.div_apply,((hs i).hasDerivAt.fun_mul (k.smooth i).hasDerivAt).deriv,add_sub_cancel_right,
    mul_div_cancel_right₀ _ hi]

end Jet

end MinkowskiBilliard.V3.Triangle.Regular
