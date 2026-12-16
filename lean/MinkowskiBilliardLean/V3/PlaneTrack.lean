module

public import MinkowskiBilliardLean.V3.PlaneMismatch

/-! A unit angular variation of the outgoing edge for every stationary triangle. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff RealInnerProductSpace
namespace MinkowskiBilliard.V3.Triangle.Regular



open Tilt
variable {Ω : Set Plane} {F : Gauge 2} {a b c : State 2}
  {A : Wall Ω a.1} {B : Wall Ω b.1} {C : Wall Ω c.1} {Z : Two 2 → U 2}

theorem track_of_graph (hΩ : Domain Ω) (hF : SmoothNorm F)
    (ha : Step F Ω a b) (hb : Step F Ω b c) (hc : Step F Ω c a)
    (h : Stationary F A B C (graph Z) 0 2) :
    ∃ p : Track 2, p.F = F ∧ p.Ω = Ω ∧ p.x.edge 0 = b.1-a.1 ∧ p.y.edge 0 = c.1-b.1 ∧
      p.z.edge 0 = a.1-c.1 ∧ p.x.spin = R (p.x.dir 0) ∧
      ∀ r, Stationary F A B C (graph Z) 0 r →
        Stationary p.F p.A p.B p.C (graph p.Z) 0 r := by
  have hd' : 2 ≤ 2 := le_rfl
  obtain ⟨G,hG,hg⟩ := Equilateral.round_exists 2
  obtain ⟨u,hu⟩ := outgoing_tilt hd' hΩ ha B hG hg _ (ortho _)
  let γ : ℝ → U 2 := fun s => s • u
  have hγ : ContDiffAt ℝ ∞ γ 0 := contDiffAt_id.smul contDiffAt_const
  have h0 : γ 0 = 0 := zero_smul _ _
  let p : Track 2 := ⟨Ω,F,a,b,c,A,B,C,Z,γ,hd',hΩ,hF,ha,hb,hc,h,hγ,h0⟩
  have hdγ : HasDerivAt γ u 0 := by simpa using! (hasDerivAt_id' (0:ℝ)).smul_const u
  have hdir (l : Side 2) (f : U 2 → V 2) (hs : ContDiffAt ℝ ∞ f 0)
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
  refine ⟨p,rfl,rfl,p.baseX,p.baseY,p.baseZ,?_,fun _ hs => hs⟩
  rw [hdir p.x (fun y => B.pt y - a.1) (B.smooth.self_of_nhds.1.sub contDiffAt_const) rfl,hu]
  rw [Side.dir,Side.len,p.baseX,normalized,hg]

theorem positive (p : Track 2) : 0 < gap p 0 := by
  have hn : p.x.dir 0 ≠ p.z.dir 0 := by
    intro e
    have h := n_pos p
    rw [N,jump_base p.norm,e,sub_self,zero_apply] at h
    exact lt_irrefl _ h
  have hp := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hn))
  rw [norm_sub_sq_real,p.x.unit,p.z.unit] at hp
  unfold gap
  linarith

end MinkowskiBilliard.V3.Triangle.Regular
