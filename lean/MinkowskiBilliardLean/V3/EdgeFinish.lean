module

public import MinkowskiBilliardLean.V3.EdgeBatch

@[expose] public section
noncomputable section
open Set Filter Topology Function Real
open scoped ContDiff RealInnerProductSpace
namespace MinkowskiBilliard.V3.Triangle.Regular.Edge

open Tilt

open Tilt
namespace Batch
variable (p : Batch)

def face (k : ℕ → ℝ) (hk : Tendsto k along (𝓝 2)) : Face :=
  ⟨p.D,fun i => (p.o i).s,fun i => (p.o i).t,p.a,p.r,p.ls,p.lt,p.angle,p.good,
    fun i => (p.o i).nt,fun i => (p.o i).ns,fun i => (p.o i).nu,p.frac,p.bound,
    k,hk,fun i => (p.o i).w,fun i => (p.o i).v,p.b,p.lw,p.lv,p.slow⟩

theorem lk : Tendsto (fun i => (p.o i).k) along (𝓝 2) := by
  let f := p.face (fun _ => 2) tendsto_const_nhds
  have hn : Tendsto (fun i => (p.o i).m.n0 (p.Q i)) along (𝓝 2) := by
    have h := p.D.ln0.val.onSeq p.lq
    norm_num [Model.n0,Model.N,p.D.pEq,q,pt,X,Z] at h
    exact h
  have he := (p.D.lerr p.ang p.byy).val.onSeq p.lq
  rw [(p.D.flatErr p.ang p.byy).eq_of_nhds] at he
  have hm := (p.D.lcore (k := fun _ => 2) tendsto_const_nhds).val.onSeq p.lq
  rw [p.D.coreEq,show basic p.q = 0 by norm_num [basic,q,pt,X,Z]] at hm
  have h := ((hm.add (f.height.mul he)).div (hn.pow 3) (by norm_num)).add
    (tendsto_const_nhds (x := (2:ℝ)))
  rw [mul_zero,add_zero,zero_div,zero_add] at h
  apply h.congr'
  filter_upwards [hn.eventually (eventually_ne_nhds (by norm_num : (2:ℝ) ≠ 0))] with i hi
  have hh : f.Ht i = S (p.Q i)/Uc (p.Q i) := by
    rw [S,Q,(p.o i).zero,sub_zero];rfl
  rw [Pi.div_apply,hh]
  change ((p.o i).m.core 2 (p.Q i) + _ * (p.o i).m.err (p.Q i)) /
    ((p.o i).m.n0 (p.Q i))^3 + 2 = _
  have hk : (p.o i).m.ratio (p.Q i) = (p.o i).k * ((p.o i).m.n0 (p.Q i))^3 := (p.o i).key
  unfold Model.ratio at hk
  rw [← eq_sub_iff_add_eq,div_eq_iff (pow_ne_zero 3 hi),Model.core]
  linear_combination hk

theorem velocity (hr : p.r ≠ 0) : p.b = 1 := by
  have ha : p.a = 0 := by by_contra h;exact hr (p.far h)
  let f := p.face (fun _ => 2) tendsto_const_nhds
  have hu : Tendsto (fun i => sin ((p.o i).t-(p.o i).s)/(p.o i).t) along (𝓝 (1-p.r)) := by
    have h := f.uScale
    rw [Face.l,show f.a = 0 from ha,sinc_zero,mul_one] at h
    exact h
  have ht : Tendsto (fun i => sin (p.o i).t/(p.o i).t) along (𝓝 1) := by
    have h := (continuous_sinc.tendsto _).comp p.lt
    rw [ha,sinc_zero] at h
    exact h.congr' (Eventually.of_forall fun i => sinc_of_ne_zero (p.o i).nt)
  have hq : p.q = 0 := by rw [q,ha];rfl
  have hb : p.D.c.byy p.q = p.D.c.bx p.q := by rw [hq];rfl
  have hj : p.D.c.jy p.q = p.D.c.jz p.q := by rw [hq];rfl
  have nb := (p.D.byPos p.byy).ne'
  have nj := (p.D.jyPos p.ang).ne'
  have lb := (p.D.lby.val.onSeq p.lq).div (p.D.lbx.val.onSeq p.lq) (hb ▸ nb)
  have lj := (p.D.ljy.val.onSeq p.lq).div (p.D.ljz.val.onSeq p.lq) (hj ▸ nj)
  rw [← hb,div_self nb] at lb
  rw [← hj,div_self nj] at lj
  have h := (ht.mul lb).add (p.lw.mul (hu.mul lj))
  have he : p.b*p.r = 1*1 + -1*((1-p.r)*1) := by
    apply tendsto_nhds_unique (p.lv.mul f.sinScale)
    apply h.congr'
    filter_upwards with i
    have hk := (p.o i).lawY
    simp only [Model.fl,Model.fr,S,Tn,Uc,(p.o i).zero,sub_zero] at hk
    change sin (p.o i).t / (p.o i).t * ((p.o i).m.byy ((p.o i).g 0) /
      (p.o i).m.bx ((p.o i).g 0)) + (p.o i).w * (sin ((p.o i).t-(p.o i).s)/(p.o i).t *
      ((p.o i).m.jy ((p.o i).g 0)/(p.o i).m.jz ((p.o i).g 0))) =
      (p.o i).v * (sin (p.o i).s/(p.o i).t)
    unfold Orbit.s Orbit.t
    linear_combination -1 / Y ((p.o i).g 0) * hk
  exact mul_right_cancel₀ hr (show p.b*p.r = 1*p.r by linarith)

def limitA := cos p.a*(p.b-(-1)) + (-1)*(cos p.a*(p.b-1)) - p.b*2

theorem acc : Tendsto (fun i => (p.o i).accel) along (𝓝 p.limitA) := by
  have hl := p.D.lfL p.byy
  have hr := p.D.lfR p.ang
  have hd : Tendsto (fun i => ds (p.Q i) (p.Vv i)) along (𝓝 2) := by
    have h := ((continuous_cos.tendsto _).comp p.ls).mul
      ((tendsto_const_nhds (x := (1:ℝ))).sub p.lw)
    norm_num at h
    apply h.congr'
    filter_upwards with i
    rw [ds,Q,(p.o i).zero,sub_zero];rfl
  have h1 : D1 p.D.c.fl p.q p.v = cos p.a*(p.b-(-1)) := by
    rw [D1,(p.D.flCircle p.byy).fderiv_eq]
    change fderiv ℝ (fun t => sin (cy t-cz t)) p.q p.v = _
    rw [derivSine,show cz p.q = 0 from rfl,sub_zero];rfl
  have h2 : D1 p.D.c.fr p.q p.v = cos p.a*(p.b-1) := by
    rw [D1,(p.D.frCircle p.ang).fderiv_eq]
    change fderiv ℝ (fun t => sin (cy t-cx t)) p.q p.v = _
    rw [derivSine,show cx p.q = 0 from rfl,sub_zero];rfl
  have h := (((p.diff Model.fl hl).add (p.alpha.mul (hr.val.onSeq p.lq))).add
    (p.lw.mul (p.diff Model.fr hr))).sub (p.lv.mul hd)
  rw [h1,h2,zero_mul,add_zero] at h
  apply h.congr'
  filter_upwards [hl.good p.lq,hr.good p.lq] with i hL hR
  exact ((p.o i).diffY hL.1.self_of_nhds hR.1.self_of_nhds).symm

theorem impossible (p : Batch) : False := by
  let f := p.face (fun i => (p.o i).k) p.lk
  apply f.impossible
  refine ⟨fun i => (p.o i).α,fun i => (p.o i).accel,p.limitA,p.alpha,p.acc,?_,?_⟩
  · intro hr
    have ha : p.a = 0 := by by_contra h;exact hr (p.far h)
    exact ⟨p.velocity hr,by norm_num [limitA,ha,p.velocity hr]⟩
  filter_upwards [(p.D.lcore p.lk).good p.lq,(p.D.lerr p.ang p.byy).good p.lq] with i hm he
  change Tests ((p.o i).m.core (p.o i).k) (p.o i).m.err (pt (p.o i).s (p.o i).t)
    (p.o i).dir (p.o i).α (p.o i).accel
  rw [← (p.o i).base]
  exact (p.o i).tests hm he
end Batch

end MinkowskiBilliard.V3.Triangle.Regular.Edge
