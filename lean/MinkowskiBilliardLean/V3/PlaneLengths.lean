module

public import MinkowskiBilliardLean.V3.PlaneRadii

/-! Side rates from the moving wall conditions, with the middle side used as length unit. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff RealInnerProductSpace
namespace MinkowskiBilliard.V3.Triangle.Regular



open Tilt

theorem length_limit {u : ℕ → Side 2} {x v : Plane} {p : ℕ → Co} {P : Co}
    (hp : Tendsto p along (𝓝 P)) (hx : Tendsto (fun i => (u i).dir 0) along (𝓝 x))
    (hv : Tendsto (fun i => (u i).spin) along (𝓝 v)) (hn : P x ≠ 0)
    (hh : ∀ i, p i (deriv (u i).edge 0) = 0) :
    ∃ l, Tendsto (fun i => (u i).rate) along (𝓝 l) ∧ P (v+l • x) = 0 := by
  have h := app hp hx
  refine ⟨-P v / P x,?_,?_⟩
  · apply ((app hp hv).neg.div h hn).congr'
    filter_upwards [h.eventually (eventually_ne_nhds hn)] with i hi
    have he := hh i
    rw [(u i).edgeD.deriv,map_smul,smul_eq_mul] at he
    have hh' := (mul_eq_zero.mp he).resolve_left (u i).pos.ne'
    rw [map_add,map_smul,smul_eq_mul] at hh'
    exact (div_eq_iff hi).mpr (by linarith)
  rw [map_add,map_smul,smul_eq_mul,div_mul_cancel₀ _ hn,add_neg_cancel]

theorem close_rate (p : Track 2) :
    p.y.spin + p.y.rate • p.y.dir 0 =
      -((p.x.len 0 / p.y.len 0) • (p.x.spin + p.x.rate • p.x.dir 0) +
        (p.z.len 0 / p.y.len 0) • (p.z.spin + p.z.rate • p.z.dir 0)) := by
  apply Motion.normalize_sum p.y.pos
  apply ((p.x.edgeD.add p.y.edgeD).add p.z.edgeD).unique
  apply (hasDerivAt_const _ (0 : Plane)).congr_of_eventuallyEq
  exact Eventually.of_forall p.closed

namespace Run
variable (f : Run)

theorem lengths :
    ∃ l n o : ℝ, ∃ v : Plane,
      Tendsto (fun i => (f.p i).x.rate) along (𝓝 l) ∧
      Tendsto (fun i => (f.p i).z.rate) along (𝓝 n) ∧
      Tendsto (fun i => (f.p i).y.rate) along (𝓝 o) ∧
      Tendsto (fun i => (f.p i).y.spin) along (𝓝 v) ∧ f.a*l + f.b*n + o = 0 := by
  have hx := (f.value (u := fun i => (f.p i).x) f.hx f.lx).1
  have hy := (f.value (u := fun i => (f.p i).y) f.hy f.ly).1
  have hz := (f.value (u := fun i => (f.p i).z) f.hz f.lz).1
  obtain ⟨l,hl,he⟩ := length_limit (u := fun i => (f.p i).x) (hx.sub hy) f.lx f.lx'
    (by rw [sub_apply,innerSL_apply_apply,innerSL_apply_apply,real_inner_self_eq_norm_sq,
      f.hx,one_pow,real_inner_comm f.x f.y];linarith [f.xy]) (fun i => (f.p i).hitB)
  obtain ⟨n,hn,hg⟩ := length_limit (u := fun i => (f.p i).z) (hy.sub hz) f.lz f.lz'
    (by rw [sub_apply,innerSL_apply_apply,innerSL_apply_apply,real_inner_self_eq_norm_sq,
      f.hz,one_pow];linarith [f.yz]) (fun i => (f.p i).hitC)
  rw [sub_apply,innerSL_apply_apply,innerSL_apply_apply,
    inner_add_right,ortho,real_inner_smul_right,real_inner_self_eq_norm_sq,
    f.hx,one_pow,mul_one,zero_add] at he
  rw [sub_apply,innerSL_apply_apply,innerSL_apply_apply,inner_add_right f.z,
    inner_neg_right,ortho,neg_zero,real_inner_smul_right,real_inner_self_eq_norm_sq,
    f.hz,one_pow,mul_one,zero_add] at hg
  have h := ((f.la.smul (f.lx'.add (hl.smul f.lx))).add
    (f.lb.smul (f.lz'.add (hn.smul f.lz)))).neg.congr'
      (Eventually.of_forall fun i => (close_rate (f.p i)).symm)
  have ho := f.ly.inner (𝕜 := ℝ) h
  rw [inner_neg_right,inner_add_right,real_inner_smul_right,real_inner_smul_right,
    ← sub_eq_zero.mp he,sub_eq_zero.mp hg] at ho
  have ho' : Tendsto (fun i => (f.p i).y.rate) along (𝓝 (-(f.a*l+f.b*n))) := by
    apply ho.congr'
    filter_upwards with i
    rw [inner_add_right,(f.p i).y.orth,real_inner_smul_right,real_inner_self_eq_norm_sq,
      (f.p i).y.unit,one_pow,mul_one,zero_add]
  have hv := (h.sub (ho'.smul f.ly)).congr'
    (Eventually.of_forall fun i => add_sub_cancel_right (f.p i).y.spin
      ((f.p i).y.rate • (f.p i).y.dir 0))
  exact ⟨_,_,_,_,hl,hn,ho',hv,add_neg_cancel _⟩

theorem ratio {x y : ℕ → Side 2} {l m a : ℝ}
    (h : Tendsto (fun i => (x i).len 0 / (y i).len 0) along (𝓝 a))
    (hl : Tendsto (fun i => (x i).rate) along (𝓝 l))
    (hm : Tendsto (fun i => (y i).rate) along (𝓝 m)) :
    Jet (fun i t => (x i).len t / (y i).len t) a (a*(l-m)) :=
  Jet.mk' (fun i => (x i).ratioD (y i)) h (h.mul (hl.sub hm))

end Run

end MinkowskiBilliard.V3.Triangle.Regular
