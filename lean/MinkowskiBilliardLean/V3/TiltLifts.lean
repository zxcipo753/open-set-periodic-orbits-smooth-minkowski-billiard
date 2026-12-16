module

public import MinkowskiBilliardLean.V3.TiltTrack

/-! The actual wall velocities and fixed tangent lifts for the moving triangle. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff RealInnerProductSpace
namespace MinkowskiBilliard.V3.Triangle.Tilt

variable {d : ℕ}

namespace Track

variable (p : Track d)

theorem hitB : jump p.F p.x p.y 0 (deriv p.x.edge 0) = 0 := by
  have h := ((p.wallB.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt 0
    (p.diff.differentiableAt (by simp)).hasDerivAt).sub_const p.a.1
  rw [show deriv p.x.edge 0 = _ from h.deriv]
  exact (p.flatB _).1

theorem hitC : jump p.F p.y p.z 0 (deriv p.z.edge 0) = 0 := by
  have h := ((p.wallC.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt 0
    (p.diffδ.differentiableAt (by simp)).hasDerivAt).const_sub p.a.1
  rw [show deriv p.z.edge 0 = _ from h.deriv,map_neg,neg_eq_zero]
  exact (p.flatC _).1

theorem spanB :
    ∀ z, ∃ w, ∃ t : ℝ, z = p.L w 0 + t • p.a.2 := by
  obtain ⟨g,hg,hin,-,-⟩ := p.ab.2.2.2
  simp only [L,tangentField,p.base]
  exact p.B.span p.hd p.dom hg hin.ne'

theorem nonzeroB : jump p.F p.x p.y 0 p.a.2 ≠ 0 := by
  rw [jump,p.baseX,p.baseY,chord_momentum p.norm p.ab,chord_momentum p.norm p.bc]
  have hs := (Polar.jump_signs (ContinuousLinearEquiv.refl ℝ _) p.norm p.ab).1
  rw [Polar.jump,map_sub,Polar.loc,Polar.loc,ContinuousLinearEquiv.apply_symm_apply,
    ContinuousLinearEquiv.apply_symm_apply] at hs
  exact hs.ne'

theorem impulseA :
    impulse p.F p.A p.B p.C (graph p.Z) 0 =
      momentum p.F (p.z.dir 0) - momentum p.F (p.x.dir 0) := by
  rw [← jump_base p.norm,jump,p.baseX,p.baseZ,chord_momentum p.norm p.ab,
    chord_momentum p.norm p.ca,p.stat.impulse_base p.norm p.ab p.ca]

theorem lift {ε : ℝ} (hcl : Circular.Close 3 ε p.F) (hε : 0 ≤ ε) (he : ε ≤ 1/32)
    (w : V d) (hw : ⟪p.z.dir 0 - p.x.dir 0,w⟫ = 0) :
    ∃ u, ‖tangentField p.A u 0 - w‖ ≤ 8*ε*‖w‖ := by
  obtain ⟨G,hG,hg⟩ := Equilateral.round_exists d
  have hp := incoming_positive p.norm p.ab p.ca p.stat
  have hn : p.z.dir 0 ≠ p.x.dir 0 := by
    intro e
    rw [p.impulseA,e,sub_self,zero_apply] at hp
    exact lt_irrefl _ hp
  obtain ⟨v,hv,hb⟩ := lift_bound p.norm hG hg hcl hε he p.x.unit p.z.unit hn w hw
  obtain ⟨g,hg',hin,-,-⟩ := p.ca.2.2.2
  obtain ⟨u,t,hu⟩ := p.A.span p.hd p.dom hg' hin.ne' v
  have ht : impulse p.F p.A p.B p.C (graph p.Z) 0 (fderiv ℝ p.A.pt 0 u) = 0 :=
    (p.stat.tangent_jet p.norm p.ab p.bc p.ca u).zero_apply
  rw [← p.impulseA,hu,map_add,ht,zero_add,map_smul,smul_eq_mul] at hv
  rw [(mul_eq_zero.mp hv).resolve_right hp.ne',zero_smul,add_zero] at hu
  rw [hu] at hb
  exact ⟨u,hb⟩

end Track

end MinkowskiBilliard.V3.Triangle.Tilt
