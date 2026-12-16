module

public import MinkowskiBilliardLean.V3.TiltFamily

/-! Relative length rates vanish, and all three directions rotate together in the limit. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff RealInnerProductSpace
namespace MinkowskiBilliard.V3.Triangle.Tilt

variable {d : ℕ}

theorem vanishing_rate {p : ℕ → Cov d} {x v : ℕ → V d} {r : ℕ → ℝ}
    {P : Cov d} {X V₀ : V d}
    (hp : Tendsto p along (𝓝 P)) (hx : Tendsto x along (𝓝 X)) (hv : Tendsto v along (𝓝 V₀))
    (hn : P X ≠ 0) (hz : P V₀ = 0) (h : ∀ i, p i (v i + r i • x i) = 0) :
    Tendsto r along (𝓝 0) := by
  have h₁ := app hp hx
  have h₂ := (app hp hv).neg.div h₁ hn
  rw [hz,neg_zero,zero_div] at h₂
  apply h₂.congr'
  filter_upwards [h₁.eventually (eventually_ne_nhds hn)] with i hi
  have hh := h i
  rw [map_add,map_smul,smul_eq_mul] at hh
  exact (div_eq_iff hi).mpr (by linarith)

namespace Family
variable (f : Family d)

theorem pe (w : V d) : f.p w = ⟪f.x,w⟫ - ⟪f.y,w⟫ := by
  rw [p,sub_apply,round_unit f.round f.hx,round_unit f.round f.hy]

theorem qe (w : V d) : f.q w = ⟪f.y,w⟫ - ⟪f.z,w⟫ := by
  rw [q,sub_apply,round_unit f.round f.hy,round_unit f.round f.hz]

theorem py : f.p f.y ≠ 0 := by
  rw [f.pe,real_inner_self_eq_norm_sq,f.hy]; linarith [f.xy]

theorem qy : f.q f.y ≠ 0 := by
  rw [f.qe,real_inner_self_eq_norm_sq,f.hy,real_inner_comm f.y f.z]; linarith [f.yz]

theorem spinX : Tendsto (fun i => (f.m i).x.spin) along (𝓝 f.v) :=
  f.lv.congr' (Eventually.of_forall fun i => (f.valid i).tilt.1.symm)

theorem spinZ : Tendsto (fun i => (f.m i).z.spin) along (𝓝 f.v) :=
  approx f.lv f.small 11 (fun i => (f.valid i).tilt.2)

theorem rateX : Tendsto (fun i => (f.m i).x.rate) along (𝓝 0) := by
  apply vanishing_rate f.lp f.lx f.spinX _ _ (fun i => (f.valid i).hitB)
  · rw [f.pe,real_inner_self_eq_norm_sq,f.hx,real_inner_comm f.x f.y]; linarith [f.xy]
  rw [f.pe,f.xv,f.yv,sub_self]

theorem rateZ : Tendsto (fun i => (f.m i).z.rate) along (𝓝 0) := by
  apply vanishing_rate f.lq f.lz f.spinZ _ _ (fun i => (f.valid i).hitC)
  · rw [f.qe,real_inner_self_eq_norm_sq,f.hz]; linarith [f.yz]
  rw [f.qe,f.yv,f.zv,sub_self]

theorem totalY : Tendsto (fun i => (f.m i).y.spin + (f.m i).y.rate • (f.m i).Y)
    along (𝓝 ((-(f.s+f.r)) • f.v)) := by
  have h := ((f.ls.smul (f.spinX.add (f.rateX.smul f.lx))).add
    (f.lr.smul (f.spinZ.add (f.rateZ.smul f.lz)))).neg
  rw [zero_smul,zero_smul,add_zero,← add_smul,← neg_smul] at h
  exact h.congr' (Eventually.of_forall fun i => (Motion.rates (f.valid i)).symm)

theorem rateY : Tendsto (fun i => (f.m i).y.rate) along (𝓝 0) := by
  have h := f.ly.inner (𝕜 := ℝ) f.totalY
  rw [real_inner_smul_right,f.yv,mul_zero] at h
  apply h.congr'
  filter_upwards with i
  rw [inner_add_right,Motion.Y,(f.m i).y.orth,real_inner_smul_right,real_inner_self_eq_norm_sq,
    (f.m i).y.unit,one_pow,mul_one,zero_add]

theorem spinY : Tendsto (fun i => (f.m i).y.spin) along (𝓝 ((-(f.s+f.r)) • f.v)) := by
  have h := f.totalY.sub (f.rateY.smul f.ly)
  rw [zero_smul,sub_zero] at h
  exact h.congr' (Eventually.of_forall fun _ => add_sub_cancel_right _ _)

end Family

end MinkowskiBilliard.V3.Triangle.Tilt
