module

public import MinkowskiBilliardLean.V3.PlaneRadii

/-! Limits of both normal projection ratios, without differentiating any chosen wall frame. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff RealInnerProductSpace
namespace MinkowskiBilliard.V3.Triangle.Regular



open Tilt

namespace Run
variable (f : Run)

theorem projections {u w : ℕ → Side 2} {x y v t : Plane}
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (h : Tendsto (fun i => (u i).dir 0) along (𝓝 x))
    (k : Tendsto (fun i => (w i).dir 0) along (𝓝 y))
    (hd : Tendsto (fun i => (u i).spin) along (𝓝 v))
    (kd : Tendsto (fun i => (w i).spin) along (𝓝 t)) :
    ∃ l, Jet (fun i s => jump (f.p i).F (u i) (w i) s ((u i).dir s)) (1-⟪x,y⟫) l ∧
      Jet (fun i s => jump (f.p i).F (u i) (w i) s ((w i).dir s)) (-(1-⟪x,y⟫)) (-l) := by
  have hv : ⟪x,v⟫ = 0 := lim_eq (h.inner hd) tendsto_const_nhds (fun i => (u i).orth)
  have ht : ⟪y,t⟫ = 0 := lim_eq (k.inner kd) tendsto_const_nhds (fun i => (w i).orth)
  have hp := (f.momentum_jet (u := u) hx h hd).sub (f.momentum_jet (u := w) hy k kd)
  have ha := hp.eval (sphereJet (u := u) h hd)
  have hb := hp.eval (sphereJet (u := w) k kd)
  simp only [sub_apply,innerSL_apply_apply,real_inner_self_eq_norm_sq,hx,hy,one_pow] at ha hb
  rw [real_inner_comm x y,real_inner_comm x v,hv] at ha
  rw [real_inner_comm y t,ht,real_inner_comm y v,real_inner_comm t x,← neg_sub,
    show ⟪y,v⟫ - 0 + (⟪t,x⟫ - 0) = -(0-⟪t,x⟫+(0-⟪y,v⟫)) by ring] at hb
  exact ⟨_,ha,hb⟩

theorem transfer_limit {u : ℕ → U 2} (hu : ∀ i, tangentField (f.p i).A (u i) 0 = T (f.p i))
    {v : Plane} (hy : Tendsto (fun i => (f.p i).y.spin) along (𝓝 v)) :
    Jet (fun i => entry (f.p i) (u i)) (-f.g) f.m := by
  obtain ⟨l,hx,hy'⟩ := f.projections (u := fun i => (f.p i).x) (w := fun i => (f.p i).y)
    f.hx f.hy f.lx f.ly f.lx' hy
  obtain ⟨m,hz,hz'⟩ := f.projections (u := fun i => (f.p i).y) (w := fun i => (f.p i).z)
    f.hy f.hz f.ly f.lz hy f.lz'
  have hr := f.radius (u := fun i => (f.p i).y) f.hy f.ly hy
  have hs := f.radius (u := fun i => (f.p i).x) f.hx f.lx f.lx'
  have ha := ((hr.mul hy').mul hz)
  have hb := (((hs.mul f.ax_jet).mul hx).mul hz').transfer
    (fun i => (eliminate (f.p i) (u i) (hu i)).symm)
  apply Jet.cancel ha (by exact mul_ne_zero (mul_ne_zero one_ne_zero
    (neg_ne_zero.mpr (sub_pos.mpr f.xy).ne')) (sub_pos.mpr f.yz).ne')
  · convert hb using 1
    · rfl
    · ring
    ring
  intro i
  exact (R.differentiableAt.comp 0 (f.p i).z.dirD.differentiableAt).inner ℝ ((f.p i).diffD _)

end Run

end MinkowskiBilliard.V3.Triangle.Regular
