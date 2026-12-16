module

public import MinkowskiBilliardLean.V3.TiltLifts
public import MinkowskiBilliardLean.V3.TiltTransfer

/-! Realization of the normalized ambient equations from an actual ordered stationary graph. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff RealInnerProductSpace
namespace MinkowskiBilliard.V3.Triangle.Tilt

variable {d : ℕ}

namespace Track

variable (p : Track d)

theorem rate :
    ∃ k : ℝ, ∀ u w, deriv (fun t => form p.F p.x p.y p.z (tangentField p.A u 0)
      (p.D u) t (tangentField p.A w 0)) 0 =
      k * form p.F p.x p.y p.z (tangentField p.A u 0) (p.D u) 0 (tangentField p.A w 0) := by
  have hs : DifferentiableAt ℝ p.scale 0 :=
    (p.x.lenD.differentiableAt.mul p.z.lenD.differentiableAt).div
      p.y.lenD.differentiableAt p.y.pos.ne'
  have hn : p.scale 0 ≠ 0 :=
    div_ne_zero (mul_ne_zero p.x.pos.ne' p.z.pos.ne') p.y.pos.ne'
  obtain ⟨k,hk⟩ := tilt_rate p.hd p.dom p.norm p.ab p.bc p.ca p.stat p.diff p.base hs hn
  refine ⟨k,fun u w => ?_⟩
  exact (p.scale_eq u w).deriv_eq.trans ((hk u w).trans
    (congrArg (k * ·) (p.scale_eq u w).eq_of_nhds.symm))

theorem motion {ε : ℝ} (hcl : Circular.Close 3 ε p.F) (hε : 0 ≤ ε) (he : ε ≤ 1/32)
    (ho : p.z.len 0 ≤ p.x.len 0 ∧ p.x.len 0 ≤ p.y.len 0)
    (v : V d) (hv : ‖v‖ = 1) (hx : ⟪p.x.dir 0,v⟫ = 0) (hz : ⟪p.z.dir 0,v⟫ = 0)
    (ht : p.x.spin = v) (ht' : ‖p.z.spin - v‖ ≤ 11*ε) :
    ∃ n : Motion d, n.Valid ε := by
  obtain ⟨u,hu⟩ := p.lift hcl hε he v (by rw [inner_sub_left,hx,hz,sub_zero])
  rw [hv,mul_one] at hu
  obtain ⟨w,hw⟩ := p.lift hcl hε he (p.x.dir 0 + p.z.dir 0) (by
    rw [inner_sub_left,inner_add_right,inner_add_right,real_inner_comm (p.z.dir 0) (p.x.dir 0),
      real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,p.x.unit,p.z.unit]; ring)
  have h₂ : ‖p.x.dir 0 + p.z.dir 0‖ ≤ 2 := (norm_add_le _ _).trans (by
    rw [p.x.unit,p.z.unit];norm_num)
  obtain ⟨k,hk⟩ := p.rate
  let m : Motion d := ⟨p.F,p.x,p.y,p.z,v,tangentField p.A u 0,tangentField p.A w 0,p.D u,k,0,0⟩
  apply realize m p.norm hcl ho p.closed hv ⟨hx,hz⟩ ⟨ht,ht'⟩ hu
    (hw.trans (by nlinarith)) p.hitB p.hitC (p.diffD u) (p.flatD u) p.L p.diffL p.a.2
    p.nonzeroB p.spanB p.flatB (p.flatM u)
  intro t h
  rcases (show t = m.T ∨ t = m.W from h) with rfl|rfl
  · exact hk u u
  exact hk u w

end Track

variable {Ω : Set (V d)} {F : Gauge d} {a b c : State d}
  {A : Wall Ω a.1} {B : Wall Ω b.1} {C : Wall Ω c.1} {Z : Two d → U d}

theorem from_graph {ε : ℝ} (hd : 3 ≤ d) (hΩ : Domain Ω) (hF : SmoothNorm F)
    (ha : Step F Ω a b) (hb : Step F Ω b c) (hc : Step F Ω c a)
    (ho : ‖a.1 - c.1‖ ≤ ‖b.1 - a.1‖) (ho' : ‖b.1 - a.1‖ ≤ ‖c.1 - b.1‖)
    (h : Stationary F A B C (graph Z) 0 2) (hcl : Circular.Close 3 ε F)
    (hε : 0 ≤ ε) (he : ε ≤ 1/32) : ∃ n : Motion d, n.Valid ε := by
  have hd' : 2 ≤ d := by omega
  obtain ⟨G,hG,hg⟩ := Equilateral.round_exists d
  obtain ⟨v,hv,hx,hz⟩ := normal_exists hd (b.1-a.1) (a.1-c.1)
  obtain ⟨u,hu,hw⟩ := graph_tilt (r := 1) hd' hΩ hF ha hb hc h (by decide) hcl hε he hG hg v hx hz
  let γ : ℝ → U d := fun s => s • u
  have hγ : ContDiffAt ℝ ∞ γ 0 := contDiffAt_id.smul contDiffAt_const
  have h0 : γ 0 = 0 := zero_smul _ _
  let p : Track d := ⟨Ω,F,a,b,c,A,B,C,Z,γ,hd',hΩ,hF,ha,hb,hc,h,hγ,h0⟩
  have hdγ : HasDerivAt γ u 0 := by simpa using! (hasDerivAt_id' (0:ℝ)).smul_const u
  have hdir (l : Side d) (f : U d → V d) (hs : ContDiffAt ℝ ∞ f 0)
      (hf : l.edge = f ∘ γ) : l.spin = fderiv ℝ (fun y => normalized G (f y)) 0 u := by
    have hn : f 0 ≠ 0 := by simpa only [hf,comp_apply,h0] using l.nz
    have hs' := ((hG.unit_smooth hn).comp 0 hs).differentiableAt (by simp)
    have he' := hs'.hasFDerivAt
    rw [← h0] at he'
    have he'' := he'.comp_hasDerivAt 0 hdγ
    rw [h0] at he''
    apply l.dirD.unique
    convert he'' using 1
    ext t
    simp only [Side.dir,Side.len,hf,comp_apply,normalized,hg]
    rfl
  apply p.motion hcl hε he _ v hv
  · rw [Side.dir,p.baseX,real_inner_smul_left,hx,mul_zero]
  · rw [Side.dir,p.baseZ,real_inner_smul_left,hz,mul_zero]
  · exact (hdir p.x (fun y => B.pt y - a.1) (B.smooth.self_of_nhds.1.sub contDiffAt_const) rfl).trans hu
  · have hτ : ContDiffAt ℝ ∞ (fun s : U d => ((0 : U d),s)) 0 := contDiffAt_const.prodMk contDiffAt_id
    have hu' : ContDiffAt ℝ ∞ Z 0 := h.smooth.snd.snd
    have hs : ContDiffAt ℝ ∞ C.pt (Z (0,0)) := by
      rw [show Z (0,0) = 0 from congrArg (fun q : Three d => q.2.2) h.base]
      exact C.smooth.self_of_nhds.1
    rw [hdir p.z (fun y => a.1 - C.pt (Z (0,y))) (contDiffAt_const.sub
      (hs.comp (f := fun y : U d => Z (0,y)) 0 (hu'.comp 0 hτ))) rfl]
    rw [hv,mul_one] at hw
    exact hw
  simp only [Side.len,p.baseX,p.baseY,p.baseZ]
  exact ⟨ho,ho'⟩

end MinkowskiBilliard.V3.Triangle.Tilt
