module

public import MinkowskiBilliardLean.V3.EdgeCircular

@[expose] public section
noncomputable section
open Set Filter Topology Function Real
open scoped ContDiff RealInnerProductSpace
namespace MinkowskiBilliard.V3.Triangle.Regular.Edge

open Tilt

structure Batch where
  o : ℕ → Orbit
  eps : ℕ → ℝ
  small : Tendsto eps along (𝓝 0)
  near : ∀ i, Circular.Close 4 (eps i) (o i).p.F
  G : Gauge 2
  smooth : SmoothNorm G
  round : (G : Plane → ℝ) = Norm.norm
  e : Plane
  unit : ‖e‖ = 1
  frame : Tendsto (fun i => (o i).p.z.dir 0) along (𝓝 e)
  a : ℝ
  b : ℝ
  r : ℝ
  ls : Tendsto (fun i => (o i).s) along (𝓝 0)
  lt : Tendsto (fun i => (o i).t) along (𝓝 a)
  angle : |a| < π
  good : 0 < 1+cos a
  lw : Tendsto (fun i => (o i).w) along (𝓝 (-1))
  lv : Tendsto (fun i => (o i).v) along (𝓝 b)
  frac : Tendsto (fun i => (o i).s/(o i).t) along (𝓝 r)
  bound : r ≤ 1/2

namespace Batch
variable (p : Batch)
def D : Data := ⟨fun i => (p.o i).p.F,fun i => (p.o i).p.norm,p.eps,p.small,p.near,
  p.G,p.smooth,p.round,fun i => (p.o i).p.z.dir 0,p.e,fun i => (p.o i).p.z.unit,p.unit,p.frame⟩
def Q (i : ℕ) := (p.o i).g 0
def q := pt 0 p.a
def Vv (i : ℕ) := (p.o i).dir
def v := vel (-1) p.b

theorem lq : Tendsto p.Q along (𝓝 p.q) :=
  (p.ls.prodMk_nhds (tendsto_const_nhds.prodMk_nhds p.lt)).congr'
    (Eventually.of_forall fun i => (p.o i).base.symm)

theorem lvel : Tendsto p.Vv along (𝓝 p.v) :=
  tendsto_const_nhds.prodMk_nhds (p.lw.prodMk_nhds p.lv)

theorem ang : |Y p.q-Z p.q| < π := by simpa [q,pt,Y,Z] using p.angle
theorem byy : 0 < 1+cos (X p.q-Y p.q) := by simpa [q,pt,X,Y] using p.good
theorem far (h : p.a ≠ 0) : p.r = 0 := by
  have he := p.ls.div p.lt h
  rw [zero_div] at he
  exact tendsto_nhds_unique p.frac he

theorem lf : Tendsto (fun i => (p.o i).m.fz (p.Q i)) along (𝓝 2) := by
  have h := p.D.lfz.val.onSeq p.lq
  rw [p.D.fzCircle,show X p.q = 0 from rfl,show Z p.q = 0 from rfl] at h
  norm_num at h
  exact h

theorem diff (H : Model → Ang → ℝ)
    (h : TwoD (fun i => H (p.D.m i)) (H p.D.c) p.q) :
    Tendsto (fun i => D1 (H (p.o i).m) (p.Q i) (p.Vv i)) along
      (𝓝 (D1 (H p.D.c) p.q p.v)) := app (h.slope.onSeq p.lq) p.lvel

theorem alpha : Tendsto (fun i => (p.o i).α) along (𝓝 0) := by
  have h := ((p.diff Model.fx p.D.lfx).add (p.lw.mul (p.diff Model.fz p.D.lfz))).neg.div
    p.lf (by norm_num)
  have hf := p.D.flatF (q := p.q) rfl rfl
  simp only [D1,hf.1,hf.2,zero_apply,mul_zero,add_zero,neg_zero,zero_div] at h
  apply h.congr'
  filter_upwards [p.D.lfx.good p.lq,p.D.lfz.good p.lq,p.lf.eventually
    (eventually_ne_nhds (by norm_num : (2:ℝ) ≠ 0))] with i hx hz hn
  exact (div_eq_iff hn).mpr ((p.o i).diffX hx.1.self_of_nhds hz.1.self_of_nhds).symm

theorem slow : Tendsto (fun i => ((p.o i).w+1)/(p.o i).t) along (𝓝 0) := by
  by_cases ha : p.a = 0
  · have ht := p.lt
    rw [ha] at ht
    have hv : Tendsto (fun i => ((p.o i).t)⁻¹ • p.Q i) along (𝓝 (p.r,0,1)) := by
      apply (p.frac.prodMk_nhds ((tendsto_const_nhds (x := (0:ℝ))).prodMk_nhds
        (tendsto_const_nhds (x := (1:ℝ))))).congr'
      filter_upwards with i
      simp [Q,(p.o i).base,pt,Prod.smul_mk,div_eq_inv_mul,(p.o i).nt]
    have h := First ((p.D.lfz (q := 0)).sub p.D.lfx).toOne ht
      (Eventually.of_forall fun i => (p.o i).nt) hv
    have he : (fun t => p.D.c.fz t - p.D.c.fx t) = fun _ => 0 := by
      funext t;rw [p.D.fxCircle,p.D.fzCircle,sub_self]
    rw [he] at h
    have hh := h.div p.lf (by norm_num)
    simp only [fderiv_fun_const,Pi.zero_apply,zero_apply,zero_div] at hh
    apply hh.congr'
    filter_upwards [p.lf.eventually (eventually_ne_nhds (by norm_num : (2:ℝ) ≠ 0))] with i hn
    have h0 : (p.D.m i).fz 0 = (p.D.m i).fx 0 := rfl
    rw [Pi.div_apply,h0,sub_self,sub_zero,smul_eq_mul]
    change ((p.o i).t)⁻¹ * ((p.o i).m.fz (p.Q i) - (p.o i).m.fx (p.Q i)) /
      (p.o i).m.fz (p.Q i) = _
    have hk : (p.o i).w * (p.o i).m.fz (p.Q i) = -(p.o i).m.fx (p.Q i) := (p.o i).lawX
    rw [sub_eq_add_neg,← hk,div_eq_iff hn,div_eq_inv_mul]
    ring
  have h := (p.lw.add (tendsto_const_nhds (x := (1:ℝ)))).div p.lt ha
  rw [neg_add_cancel,zero_div] at h
  exact h
end Batch

end MinkowskiBilliard.V3.Triangle.Regular.Edge
