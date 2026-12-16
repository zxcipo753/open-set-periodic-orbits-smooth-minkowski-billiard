module

public import MinkowskiBilliardLean.V3.EdgeFormula

@[expose] public section
noncomputable section
open Set Filter Topology Function Real
open scoped ContDiff RealInnerProductSpace
namespace MinkowskiBilliard.V3.Triangle.Regular.Edge

open Tilt

variable (p : Track 2)
theorem lawCongr (ht : Third p) (hr : rad p.F p.y 0 ≠ 0)
    (hb : B p 0 (p.y.dir 0) ≠ 0) (hc : C p 0 (p.y.dir 0) ≠ 0) :
    ∃ k : ℝ, Congr (law p) (fun t => k * (nn p t)^3) := by
  have hA (x : Side 2) := transport (direction_smooth x)
    (show ContDiffAt ℝ ∞ (ref p) 0 from contDiffAt_const)
    (show ContDiffAt ℝ ∞ (ta p) 0 from contDiffAt_const) (jumpS p.norm p.z p.x)
    (vanishA p) (aaN p) (nnN p)
  have hB := transport (direction_smooth p.x) (direction_smooth p.y) (tbS p)
    (jumpS p.norm p.x p.y) (vanishB p) (transverse p).1 hb
  have hC := transport (direction_smooth p.z) (direction_smooth p.y) (tcS p)
    (jumpS p.norm p.y p.z) (vanishC p) (transverse p).2 hc
  obtain ⟨d,hd,he⟩ := incoming p
  have h := ((formCongr p hr (hA p.x) (hA p.z) hB hC).eq (actualFormula p hd he hr)
    (normFormula p)).symm
  obtain ⟨hs,hv⟩ := scaled_jet p.norm p.dom p.ab p.bc p.ca ht
  let g := scaledRatio p.F p.A p.B p.C p.Z p.c.2
  change ContDiffAt ℝ ∞ g 0 at hs
  change VanishThrough (fun y => g y - g 0) 0 2 at hv
  rw [← p.base] at hs
  have hh : Congr (scaleK p) (fun _ => g 0) := by
    refine ⟨hs.comp 0 p.diff,contDiffAt_const,?_⟩
    have h₀ : VanishThrough (fun y => g y - g 0) (p.γ 0) 2 := by rw [p.base];exact hv
    exact h₀.comp (hs.sub contDiffAt_const) p.diff
  refine ⟨g 0 * (d / aa p ^ 2),h.trans ?_⟩
  exact (hh.mul (Congr.same contDiffAt_const)).mul (Congr.same ((nnS p).pow 3))

def Safe := rad p.F p.y 0 ≠ 0 ∧ B p 0 (p.y.dir 0) ≠ 0 ∧ C p 0 (p.y.dir 0) ≠ 0 ∧
    B p 0 (p.x.dir 0) ≠ 0 ∧ C p 0 (p.z.dir 0) ≠ 0
theorem safe {ε : ℝ} (h : Circular.Close 4 ε p.F) (he : 0 ≤ ε) (he' : ε ≤ 1/32) : Safe p := by
  have ha := rad_error (by decide : 2 ≤ 4) h p.y
  have hb : B p 0 ≠ 0 := by
    intro hh;apply p.nonzeroB;change B p 0 _ = 0;rw [hh,zero_apply]
  have H := projection_pair p.norm (by decide : 2 ≤ 4) h he he'
  obtain ⟨b,c,-⟩ := H p.x p.y hb
  obtain ⟨d,e,-⟩ := H p.y p.z (nzC p)
  exact ⟨by linarith [abs_le.mp ha],(neg_pos.mp c).ne,d.ne',b.ne',(neg_pos.mp e).ne⟩

end MinkowskiBilliard.V3.Triangle.Regular.Edge
