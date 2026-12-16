module

public import MinkowskiBilliardLean.V3.EdgeModel

@[expose] public section
noncomputable section
open Set Filter Topology Function Real
open scoped ContDiff RealInnerProductSpace
namespace MinkowskiBilliard.V3.Triangle.Regular.Edge

open Tilt

theorem dX : ContDiff ℝ 2 X := contDiff_fst
theorem dY : ContDiff ℝ 2 Y := contDiff_snd.comp contDiff_snd
theorem dZ : ContDiff ℝ 2 Z := contDiff_fst.comp contDiff_snd

namespace Data
def m (d : Data) (i : ℕ) : Model := ⟨d.f i,d.e i,d.good i,d.unit i⟩
def c (d : Data) : Model := ⟨d.G,d.e0,d.smooth,d.base⟩

variable (d : Data) {q : Ang}
theorem lnx : TwoD (fun i => (d.m i).nx) d.c.nx q :=
  (d.projection dX dX).add (d.projection dZ dX)
theorem lnz : TwoD (fun i => (d.m i).nz) d.c.nz q :=
  (d.projection dX dZ).add (d.projection dZ dZ)
theorem ln0 : TwoD (fun i => (d.m i).n0) d.c.n0 q :=
  (d.projection dX (contDiff_const (c := (0:ℝ)))).add (d.projection dZ contDiff_const)
theorem lbx : TwoD (fun i => (d.m i).bx) d.c.bx q :=
  (d.projection dX dX).add (d.projection dY dX)
theorem lby : TwoD (fun i => (d.m i).byy) d.c.byy q :=
  (d.projection dX dY).add (d.projection dY dY)
theorem ljy : TwoD (fun i => (d.m i).jy) d.c.jy q :=
  TwoD.comp (g := fun t => (Y t,Z t)) (x := q) (d.moments _) (TwoD.fixed (dY.prodMk dZ).contDiffAt)
theorem ljz : TwoD (fun i => (d.m i).jz) d.c.jz q :=
  TwoD.comp (g := fun t => (Z t,Y t)) (x := q) (d.moments _) (TwoD.fixed (dZ.prodMk dY).contDiffAt)
theorem lr {a : Ang → ℝ} (h : ContDiff ℝ 2 a) :
    TwoD (fun i t => (d.m i).L (a t)) (fun t => d.c.L (a t)) q :=
  TwoD.comp (g := a) (x := q) (d.radius _) (TwoD.fixed h.contDiffAt)
theorem lpx : TwoD (fun i => (d.m i).px) d.c.px q :=
  ((d.lr dX).mul d.lnx).mul d.lnx
theorem lpz : TwoD (fun i => (d.m i).pz) d.c.pz q :=
  ((d.lr dZ).mul d.lnz).mul d.lnz
theorem lcore {k : ℕ → ℝ} (hk : Tendsto k along (𝓝 2)) :
    TwoD (fun i => (d.m i).core (k i)) (d.c.core 2) q :=
  ((d.lnx.mul d.lpx).add (d.lnz.mul d.lpz)).sub
    ((TwoD.const hk).mul ((d.ln0.mul d.ln0).mul d.ln0))

theorem rEq : d.c.L = fun _ => 1 := funext (roundRho d.smooth d.round d.base)
theorem pEq (x y : ℝ) : d.c.P x y = cos (x-y) := roundProj d.round d.base x y

theorem jyPos (h : |Y q-Z q| < π) : 0 < d.c.jy q := by
  rw [Model.jy,d.rEq];exact momentPos h

theorem byPos (hb : 0 < 1+cos (X q-Y q)) : 0 < d.c.byy q := by
  rw [Model.byy,Model.B,d.pEq,d.pEq,sub_self,cos_zero,add_comm];exact hb

theorem ltail (h : |Y q-Z q| < π) :
    TwoD (fun i => (d.m i).tail) d.c.tail q := by
  have a := TwoD.fixed (x := q) (dY.sub dZ).contDiffAt
  exact (a.mul d.ljy).div a.sinc (sinc_pos h).ne'

theorem lmix (h : |Y q-Z q| < π) (hb : 0 < 1+cos (X q-Y q)) :
    TwoD (fun i => (d.m i).mix) d.c.mix q := by
  have hn : d.c.L (Y q) ≠ 0 := by rw [d.rEq];exact one_ne_zero
  exact (((((d.lr dX).mul d.lnx).mul ((d.lr dZ).mul d.lnz)).div (d.lr dY) hn).mul
    (d.lbx.div d.lby (d.byPos hb).ne')).mul (d.ljz.div d.ljy (d.jyPos h).ne')

theorem lerr (h : |Y q-Z q| < π) (hb : 0 < 1+cos (X q-Y q)) :
    TwoD (fun i => (d.m i).err) d.c.err q := by
  have a := d.ltail h
  have b := TwoD.fixed (x := q) ((dY.sub dX).sin).contDiffAt
  have c := TwoD.fixed (x := q) ((dX.sub dZ).sin).contDiffAt
  exact (((b.mul a).mul d.lpx).add (d.lby.mul d.lpz)).sub
    ((d.lnx.add (c.mul a)).mul (d.lmix h hb))
end Data

end MinkowskiBilliard.V3.Triangle.Regular.Edge
