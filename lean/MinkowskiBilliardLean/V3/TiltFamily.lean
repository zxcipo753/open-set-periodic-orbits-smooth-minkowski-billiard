module

public import MinkowskiBilliardLean.V3.TiltConvergence

/-! Compactness of the directions and limiting side geometry. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff RealInnerProductSpace
namespace MinkowskiBilliard.V3.Triangle.Tilt

variable {d : ℕ}

theorem take_limit (m : ℕ → Motion d) {ε : ℕ → ℝ}
    (he : Tendsto ε along (𝓝 0)) (h : ∀ i, (m i).Valid (ε i)) : Nonempty (Family d) := by
  obtain ⟨G,hG,hg⟩ := Equilateral.round_exists d
  obtain ⟨x,hx,lx⟩ := unit_limit (fun i => (m i).X) (fun i => (m i).x.unit)
  obtain ⟨y,hy,ly⟩ := unit_limit (fun i => (m i).Y) (fun i => (m i).y.unit)
  obtain ⟨z,hz,lz⟩ := unit_limit (fun i => (m i).Z) (fun i => (m i).z.unit)
  obtain ⟨v,hv,lv⟩ := unit_limit (fun i => (m i).v) (fun i => (h i).unit)
  obtain ⟨r,hr,lr⟩ := compact_limit isCompact_Icc (fun i => (m i).R)
    (fun i => (Motion.bounds (h i)).1)
  obtain ⟨s,hs,ls⟩ := compact_limit isCompact_Icc (fun i => (m i).S)
    (fun i => (Motion.bounds (h i)).2.1)
  exact ⟨m,ε,he,h,G,hG,hg,x,y,z,v,r,s,hx,hy,hz,hv,hr,hs,lx,ly,lz,lv,lr,ls⟩

namespace Family
variable (f : Family d)

theorem xz : -(1/2) ≤ ⟪f.x,f.z⟫ := le_of_tendsto_of_tendsto
  tendsto_const_nhds (f.lx.inner f.lz) (Eventually.of_forall fun i => (Motion.shape (f.valid i)).1)

theorem xy : ⟪f.x,f.y⟫ ≤ 0 := le_of_tendsto_of_tendsto
  (f.lx.inner f.ly) tendsto_const_nhds (Eventually.of_forall fun i => (Motion.shape (f.valid i)).2.1)

theorem yz : ⟪f.y,f.z⟫ ≤ 0 := le_of_tendsto_of_tendsto
  (f.ly.inner f.lz) tendsto_const_nhds (Eventually.of_forall fun i => (Motion.shape (f.valid i)).2.2)

theorem rs : f.r ≤ f.s := le_of_tendsto_of_tendsto f.lr f.ls
  (Eventually.of_forall fun i => (Motion.bounds (f.valid i)).2.2)

theorem balance : f.y = -(f.s • f.x + f.r • f.z) :=
  lim_eq f.ly ((f.ls.smul f.lx).add (f.lr.smul f.lz)).neg (fun i => Motion.balance (f.valid i))

theorem xv : ⟪f.x,f.v⟫ = 0 :=
  lim_eq (f.lx.inner f.lv) tendsto_const_nhds (fun i => (f.valid i).perp.1)

theorem zv : ⟪f.z,f.v⟫ = 0 :=
  lim_eq (f.lz.inner f.lv) tendsto_const_nhds (fun i => (f.valid i).perp.2)

theorem yv : ⟪f.y,f.v⟫ = 0 := by
  rw [f.balance,inner_neg_left,inner_add_left,real_inner_smul_left,real_inner_smul_left,
    f.xv,f.zv,mul_zero,mul_zero,add_zero,neg_zero]

def p := momentum f.G f.x - momentum f.G f.y
def q := momentum f.G f.y - momentum f.G f.z

theorem lp : Tendsto (fun i => (f.m i).P) along (𝓝 f.p) :=
  (f.jets (fun i => (f.m i).x.unit) f.hx f.lx).1.sub
    (f.jets (fun i => (f.m i).y.unit) f.hy f.ly).1

theorem lq : Tendsto (fun i => (f.m i).Q) along (𝓝 f.q) :=
  (f.jets (fun i => (f.m i).y.unit) f.hy f.ly).1.sub
    (f.jets (fun i => (f.m i).z.unit) f.hz f.lz).1

theorem la : Tendsto (fun i => (f.m i).A) along (𝓝 (H f.G f.x)) :=
  (f.jets (fun i => (f.m i).x.unit) f.hx f.lx).2.1

theorem lb : Tendsto (fun i => (f.m i).B) along (𝓝 (H f.G f.y)) :=
  (f.jets (fun i => (f.m i).y.unit) f.hy f.ly).2.1

theorem lc : Tendsto (fun i => (f.m i).C) along (𝓝 (H f.G f.z)) :=
  (f.jets (fun i => (f.m i).z.unit) f.hz f.lz).2.1

theorem ltangent : Tendsto (fun i => (f.m i).T) along (𝓝 f.v) :=
  approx f.lv f.small 8 (fun i => (f.valid i).first)

theorem lw : Tendsto (fun i => (f.m i).W) along (𝓝 (f.x + f.z)) :=
  approx (f.lx.add f.lz) f.small 16 (fun i => (f.valid i).second)

end Family

end MinkowskiBilliard.V3.Triangle.Tilt
