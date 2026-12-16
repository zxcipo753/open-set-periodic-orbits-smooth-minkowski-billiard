module

public import MinkowskiBilliardLean.V3.TiltVelocity

/-! A rank-one completion of the mixed Hessian yields a continuous ambient inverse. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff RealInnerProductSpace
namespace MinkowskiBilliard.V3.Triangle.Tilt

variable {d : ℕ}

def augment (Y : Mat d) (p q : Cov d) : Mat d :=
  Y + q.smulRight p

theorem augment_apply (Y : Mat d) (p q : Cov d) (u : V d) :
    augment Y p q u = Y u + q u • p := rfl

theorem add_rank {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {Y : ℕ → E →L[ℝ] G} {p : ℕ → G} {q : ℕ → E →L[ℝ] ℝ}
    {B : E →L[ℝ] G} {P : G} {Q : E →L[ℝ] ℝ}
    (hy : Tendsto Y along (𝓝 B)) (hp : Tendsto p along (𝓝 P)) (hq : Tendsto q along (𝓝 Q)) :
    Tendsto (fun i => Y i + (q i).smulRight (p i)) along (𝓝 (B + Q.smulRight P)) := by
  let M := ContinuousLinearMap.smulRightL ℝ E G
  exact hy.add (app ((M.continuous.tendsto Q).comp hq) hp)

theorem limit_augment {Y : ℕ → Mat d} {p q : ℕ → Cov d} {B : Mat d} {P Q : Cov d}
    (hy : Tendsto Y along (𝓝 B)) (hp : Tendsto p along (𝓝 P)) (hq : Tendsto q along (𝓝 Q)) :
    Tendsto (fun i => augment (Y i) (p i) (q i)) along (𝓝 (augment B P Q)) := by
  exact add_rank hy hp hq

theorem limit_inverse {Y : ℕ → Mat d} {B : Mat d} (hy : Tendsto Y along (𝓝 B))
    (hi : B.IsInvertible) {u : ℕ → V d} {v : ℕ → Cov d} {w : Cov d}
    (hv : Tendsto v along (𝓝 w)) (h : ∀ i, Y i (u i) = v i) :
    Tendsto u along (𝓝 (B.inverse w)) := by
  apply (app ((show ContDiffAt ℝ ∞ ContinuousLinearMap.inverse B from hi.contDiffAt_map_inverse).continuousAt.tendsto.comp hy) hv).congr'
  filter_upwards [hy.eventually hi.eventually_nhds] with i hi'
  exact hi'.inverse_apply_eq.mpr (h i).symm

namespace Family
variable (f : Family d)

theorem stable : (augment (H f.G f.y) f.p f.q).IsInvertible := by
  apply Caps.invertible _ Caps.dual_dim.symm
  intro u hu
  rw [augment_apply] at hu
  have he := DFunLike.congr_fun hu f.y
  have hn : f.y ≠ 0 := norm_ne_zero_iff.mp (by rw [f.hy];norm_num)
  rw [add_apply,smul_apply,smul_eq_mul,H,Assembly.momentum_radial f.smooth hn,zero_add,zero_apply] at he
  have hq := (mul_eq_zero.mp he).resolve_right f.py
  rw [hq,zero_smul,add_zero] at hu
  obtain ⟨t,ht⟩ := radial_kernel f.smooth hn hu
  rw [ht,map_smul,smul_eq_mul] at hq
  rw [ht,(mul_eq_zero.mp hq).resolve_right f.qy,zero_smul]

theorem solve {u : ℕ → V d} {a t : ℕ → ℝ} {b : ℕ → Cov d} {t₀ : ℝ} {b₀ : Cov d}
    (hb : Tendsto b along (𝓝 b₀)) (ht : Tendsto t along (𝓝 t₀))
    (h : ∀ i, (f.m i).B (u i) = b i + a i • (f.m i).P)
    (hq : ∀ i, (f.m i).Q (u i) = t i) :
    ∃ w c, Tendsto u along (𝓝 w) ∧ Tendsto a along (𝓝 c) ∧
      H f.G f.y w = b₀ + c • f.p ∧ f.q w = t₀ := by
  have ha : Tendsto a along (𝓝 (-b₀ f.y / f.p f.y)) := by
    have hp := app f.lp f.ly
    apply ((app hb f.ly).neg.div hp f.py).congr'
    filter_upwards [hp.eventually (eventually_ne_nhds f.py)] with i hi
    have he := DFunLike.congr_fun (h i) (f.m i).Y
    have hz : (f.m i).B (u i) (f.m i).Y = 0 :=
      Assembly.momentum_radial (f.valid i).smooth (f.m i).y.dn _
    rw [hz,add_apply,smul_apply,smul_eq_mul] at he
    exact (div_eq_iff hi).mpr (by linarith)
  have hr := hb.add (ha.smul f.lp)
  have hu := limit_inverse (u := u) (limit_augment f.lb f.lp f.lq) f.stable
    (hr.add (ht.smul f.lp)) (fun i => by rw [augment_apply,h i,hq i])
  exact ⟨_,_,hu,ha,lim_eq (app f.lb hu) hr h,lim_eq (app f.lq hu) ht hq⟩

theorem lu : Tendsto (fun i => (f.m i).U) along (𝓝 f.v) ∧
    Tendsto (fun i => (f.m i).a) along (𝓝 0) := by
  obtain ⟨w,c,hw,hc,he,hq⟩ := f.solve (u := fun i => (f.m i).U) (a := fun i => (f.m i).a)
    (app f.la f.ltangent) (tendsto_const_nhds (x := (0:ℝ)))
    (fun i => by rw [← sub_eq_iff_eq_add', (f.valid i).block]) (fun i => (f.valid i).tangent)
  have hn : f.y ≠ 0 := norm_ne_zero_iff.mp (by rw [f.hy]; norm_num)
  rw [round_tangent f.smooth f.round f.hx f.xv] at he
  have hh := DFunLike.congr_fun he f.y
  rw [H,Assembly.momentum_radial f.smooth hn,add_apply,smul_apply,smul_eq_mul,innerSL_apply_apply,
    real_inner_comm,f.yv,zero_add] at hh
  have hc' := (mul_eq_zero.mp hh.symm).resolve_right f.py
  have hw' : w = f.v := by
    apply f.stable.injective
    rw [augment_apply,augment_apply,he,hc',zero_smul,add_zero,hq,zero_smul,add_zero,
      round_tangent f.smooth f.round f.hy f.yv,f.qe,f.yv,f.zv,sub_self,zero_smul,add_zero]
  rw [hw'] at hw
  rw [hc'] at hc
  exact ⟨hw,hc⟩

end Family

end MinkowskiBilliard.V3.Triangle.Tilt
