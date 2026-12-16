module

public import MinkowskiBilliardLean.V3.TiltInverse

/-! Limit of the differentiated transfer and the corresponding ambient curvature entries. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff RealInnerProductSpace
namespace MinkowskiBilliard.V3.Triangle.Tilt

variable {d : ℕ}

namespace Family
variable (f : Family d)

theorem da : Tendsto (fun i => (f.m i).A' (f.m i).T) along (𝓝 (-momentum f.G f.x)) := by
  have h := app ((f.jets (fun i => (f.m i).x.unit) f.hx f.lx).2.2 f.spinX) f.ltangent
  rw [round_rate f.smooth f.round f.hx f.hv f.xv] at h
  exact h

theorem db : Tendsto (fun i => (f.m i).B' (f.m i).U) along (𝓝 ((f.s+f.r) • momentum f.G f.y)) := by
  have h := app ((f.jets (fun i => (f.m i).y.unit) f.hy f.ly).2.2 f.spinY) f.lu.1
  rw [map_smul,smul_apply,round_rate f.smooth f.round f.hy f.hv f.yv,neg_smul,smul_neg,neg_neg] at h
  exact h

theorem dc {u : ℕ → V d} (hu : Tendsto u along (𝓝 f.v)) :
    Tendsto (fun i => (f.m i).C' (u i)) along (𝓝 (-momentum f.G f.z)) := by
  have h := app ((f.jets (fun i => (f.m i).z.unit) f.hz f.lz).2.2 f.spinZ) hu
  rw [round_rate f.smooth f.round f.hz f.hv f.zv] at h
  exact h

theorem solve_rate :
    ∃ w : V d, ∃ b : ℝ, Tendsto (fun i => (f.m i).U') along (𝓝 w) ∧
      H f.G f.y w = -momentum f.G f.x - (f.s+f.r) • momentum f.G f.y + b • f.p ∧
      f.q w = f.s + f.r + 1 := by
  have hp := (app f.la f.spinX).sub (app f.lb f.spinY)
  have hq := (app ((app f.lb f.spinY).sub (app f.lc f.spinZ)) f.lu.1).neg
  rw [map_smul,round_tangent f.smooth f.round f.hy f.yv,round_tangent f.smooth f.round f.hz f.zv,
    sub_apply,smul_apply,smul_eq_mul,innerSL_apply_apply,real_inner_self_eq_norm_sq,f.hv,one_pow,mul_one,
    show -(-(f.s + f.r) - 1) = f.s + f.r + 1 by ring] at hq
  have hb := (f.da.sub f.db).add (f.lu.2.smul hp)
  rw [zero_smul,add_zero] at hb
  obtain ⟨w,b,hw,-,he,hq'⟩ := f.solve (u := fun i => (f.m i).U') (a := fun i => (f.m i).b)
    hb hq (fun i => by
      have h := (f.valid i).block'
      change _ = (f.m i).A' (f.m i).T - (f.m i).B' (f.m i).U +
        (f.m i).a • (f.m i).P' + (f.m i).b • (f.m i).P
      rw [add_assoc,← h]; abel) (fun i => eq_neg_of_add_eq_zero_right (f.valid i).tangent')
  exact ⟨w,b,hw,he,hq'⟩

theorem lk : Tendsto (fun i => (f.m i).K) along (𝓝 ((f.r+f.s+1) • innerSL ℝ f.v)) := by
  have h := ((f.lr.smul (app f.la f.ltangent)).add (f.ls.smul (app f.lc f.ltangent))).add
    (app f.lc f.lu.1)
  rw [round_tangent f.smooth f.round f.hx f.xv,round_tangent f.smooth f.round f.hz f.zv,
    ← add_smul] at h
  rw [add_smul (f.r+f.s),one_smul]
  exact h

def finalForm (w : V d) := f.r • (-momentum f.G f.x) + f.s • (-momentum f.G f.z) +
  (-momentum f.G f.z + H f.G f.z w)

theorem lk' {w : V d} (hw : Tendsto (fun i => (f.m i).U') along (𝓝 w)) :
    Tendsto (fun i => (f.m i).K') along (𝓝 (f.finalForm w)) := by
  have h₁ := (f.lr.smul f.da).add ((f.lr.mul (f.rateZ.sub f.rateY)).smul (app f.la f.ltangent))
  have h₂ := (f.ls.smul (f.dc f.ltangent)).add ((f.ls.mul (f.rateX.sub f.rateY)).smul (app f.lc f.ltangent))
  rw [sub_zero,mul_zero,zero_smul,add_zero] at h₁ h₂
  exact (h₁.add h₂).add ((f.dc f.lu.1).add (app f.lc hw))

theorem cross_zero {w : V d} (hw : Tendsto (fun i => (f.m i).U') along (𝓝 w)) :
    f.finalForm w (f.x+f.z) = 0 := by
  have h := lim_eq ((app f.lk f.ltangent).mul (app (f.lk' hw) f.lw))
    ((app f.lk f.lw).mul (app (f.lk' hw) f.ltangent)) (fun i => by
      change (f.m i).K (f.m i).T * (f.m i).K' (f.m i).W =
        (f.m i).K (f.m i).W * (f.m i).K' (f.m i).T
      rw [(f.valid i).cross,(f.valid i).diag];ring)
  rw [smul_apply,smul_eq_mul,innerSL_apply_apply,real_inner_self_eq_norm_sq,f.hv,one_pow,mul_one,
    smul_apply,smul_eq_mul,innerSL_apply_apply,real_inner_comm,inner_add_left,f.xv,f.zv,
    add_zero,mul_zero,zero_mul] at h
  exact (mul_eq_zero.mp h).resolve_left (by linarith [f.hr.1,f.hs.1])

end Family

end MinkowskiBilliard.V3.Triangle.Tilt
