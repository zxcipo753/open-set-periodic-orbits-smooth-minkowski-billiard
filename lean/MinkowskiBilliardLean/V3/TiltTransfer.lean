module

public import MinkowskiBilliardLean.V3.TiltTrack

/-! Rescale the intrinsic transfer by the ratio of the first two side lengths. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff RealInnerProductSpace
namespace MinkowskiBilliard.V3.Triangle.Tilt

variable {d : ℕ}

namespace Track

variable (p : Track d)

def block (s : ℝ) := transverseBlock p.F p.B p.C (p.γ s) (p.δ s)

theorem invertible : (p.block 0).IsInvertible := by
  rw [block,p.zero,p.base]
  exact transverse_inverse p.hd p.dom p.norm p.bc p.B p.C

theorem block_smooth : ContDiffAt ℝ ∞ p.block 0 := by
  have hτ : ContDiffAt ℝ ∞ (fun s : U d => ((0 : U d),s)) 0 := contDiffAt_const.prodMk contDiffAt_id
  have hu : ContDiffAt ℝ ∞ p.Z 0 := p.stat.smooth.snd.snd
  have h : ContDiffAt ℝ ∞ (fun y => transverseBlock p.F p.B p.C y (p.Z (0,y))) (p.γ 0) := by
    rw [p.base]
    exact transverse_smooth p.norm p.bc p.B p.C
      (congrArg (fun q : Three d => q.2.2) p.stat.base) (hu.comp 0 hτ)
  exact h.comp 0 p.diff

def move (u : U d) (s : ℝ) := transfer p.F p.A p.B p.C p.Z u (p.γ s)

def D (u : U d) (s : ℝ) :=
  (p.x.len s / p.y.len s) • tangentField p.C (p.move u s) (p.δ s)

variable (u : U d)

theorem move_smooth : ContDiffAt ℝ ∞ (p.move u) 0 := by
  have h : ContDiffAt ℝ ∞ (incomingBlock p.F p.A p.B u) (p.γ 0) := by
    rw [p.base]; exact incoming_smooth p.norm p.ab p.A p.B u
  exact (p.invertible.contDiffAt_map_inverse.comp 0 p.block_smooth).clm_apply (h.comp 0 p.diff)

theorem diffCL : DifferentiableAt ℝ (fun t => fderiv ℝ p.C.pt (p.δ t)) 0 :=
  ((show ContDiffAt ℝ ∞ (fderiv ℝ p.C.pt) (p.δ 0) from
    p.wallC.fderiv_right (by simp)).comp 0 p.diffδ).differentiableAt (by simp)

theorem diffD : DifferentiableAt ℝ (p.D u) 0 :=
  (p.x.ratioD p.y).differentiableAt.smul
    (p.diffCL.clm_apply ((p.move_smooth u).differentiableAt (by simp)))

theorem flatD : Flat (fun t => jump p.F p.y p.z t (p.D u t)) := by
  have h := varying_tangent (jumpD p.norm p.y p.z).differentiableAt p.diffCL
    ((p.move_smooth u).differentiableAt (by simp)) p.flatC
  apply (h.mul (p.x.ratioD p.y).differentiableAt).congr
  filter_upwards with t
  rw [D,map_smul,smul_eq_mul]
  rfl

theorem flatM (w : U d) :
    Flat (fun t => mixed p.F p.x p.y (tangentField p.A u 0) (p.D u) t (p.L w t)) := by
  apply (show Flat (fun _ => 0) from ⟨rfl,hasDerivAt_const _ _⟩).congr
  filter_upwards [p.block_smooth.continuousAt.eventually p.invertible.eventually_nhds,
    p.y.lenD.continuousAt.eventually_ne p.y.pos.ne',p.y.matrix_eq p.norm,p.x.matrix_eq p.norm]
    with t ht hy h₁ h₂
  have he : H p.F (p.y.edge t) (tangentField p.C (p.move u t) (p.δ t)) (p.L w t) =
      H p.F (p.x.edge t) (tangentField p.A u 0) (p.L w t) := by
    have h : p.block t (p.move u t) = incomingBlock p.F p.A p.B u (p.γ t) :=
      (ht.inverse_apply_eq.mp rfl).symm
    exact DFunLike.congr_fun h w
  simp only [mixed,D,h₁,h₂,sub_apply,smul_apply,map_smul,smul_eq_mul,he]
  field_simp
  ring

def scale (s : ℝ) := p.x.len s * p.z.len s / p.y.len s

theorem scale_eq (w : U d) :
    (fun t => form p.F p.x p.y p.z (tangentField p.A u 0) (p.D u) t (tangentField p.A w 0))
      =ᶠ[𝓝 0] tiltEntry p.F p.A p.B p.C p.Z p.γ p.scale u w := by
  filter_upwards [p.x.matrix_eq p.norm,p.z.matrix_eq p.norm] with t hx hz
  simp only [form,D,hx,hz,add_apply,smul_apply,map_smul,smul_eq_mul]
  change _ = p.x.len t * p.z.len t / p.y.len t *
    (H p.F (p.z.edge t) (tangentField p.A u 0 + tangentField p.C (p.move u t) (p.δ t)) +
     H p.F (p.x.edge t) (tangentField p.A u 0)) (tangentField p.A w 0)
  rw [map_add,add_apply,add_apply]
  ring

end Track

end MinkowskiBilliard.V3.Triangle.Tilt
