module

public import MinkowskiBilliardLean.V3.TiltEquations

/-! Three side paths from a stationary graph with fixed first vertex. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff RealInnerProductSpace
namespace MinkowskiBilliard.V3.Triangle.Tilt

variable {d : ℕ}

structure Track (d : ℕ) where
  Ω : Set (V d)
  F : Gauge d
  a : State d
  b : State d
  c : State d
  A : Wall Ω a.1
  B : Wall Ω b.1
  C : Wall Ω c.1
  Z : Two d → U d
  γ : ℝ → U d
  hd : 2 ≤ d
  dom : Domain Ω
  norm : SmoothNorm F
  ab : Step F Ω a b
  bc : Step F Ω b c
  ca : Step F Ω c a
  stat : Stationary F A B C (graph Z) 0 2
  diff : ContDiffAt ℝ ∞ γ 0
  base : γ 0 = 0

namespace Track

variable (p : Track d)

def δ (s : ℝ) := p.Z (0,p.γ s)

theorem zero : p.δ 0 = 0 := by
  rw [δ,p.base]
  exact congrArg (fun q : Three d => q.2.2) p.stat.base

theorem diffδ : ContDiffAt ℝ ∞ p.δ 0 := by
  have hs : ContDiffAt ℝ ∞ p.Z (0,p.γ 0) := by rw [p.base]; exact p.stat.smooth.snd.snd
  exact hs.comp (f := fun t => (0,p.γ t)) 0 (contDiffAt_const.prodMk p.diff)

theorem wallB : ContDiffAt ℝ ∞ p.B.pt (p.γ 0) := by
  rw [p.base]; exact p.B.smooth.self_of_nhds.1

theorem wallC : ContDiffAt ℝ ∞ p.C.pt (p.δ 0) := by
  rw [p.zero]; exact p.C.smooth.self_of_nhds.1

def x : Side d where
  edge s := p.B.pt (p.γ s) - p.a.1
  smooth := (p.wallB.comp 0 p.diff).sub contDiffAt_const
  nz := by rw [p.base,p.B.base]; exact chord_ne p.ab

def y : Side d where
  edge s := p.C.pt (p.δ s) - p.B.pt (p.γ s)
  smooth := (p.wallC.comp 0 p.diffδ).sub (p.wallB.comp 0 p.diff)
  nz := by rw [p.zero,p.base,p.B.base,p.C.base]; exact chord_ne p.bc

def z : Side d where
  edge s := p.a.1 - p.C.pt (p.δ s)
  smooth := contDiffAt_const.sub (p.wallC.comp 0 p.diffδ)
  nz := by rw [p.zero,p.C.base]; exact chord_ne p.ca

theorem baseX : p.x.edge 0 = p.b.1 - p.a.1 := by simp only [x,p.base,p.B.base]
theorem baseY : p.y.edge 0 = p.c.1 - p.b.1 := by simp only [y,p.zero,p.base,p.B.base,p.C.base]
theorem baseZ : p.z.edge 0 = p.a.1 - p.c.1 := by simp only [z,p.zero,p.C.base]

theorem closed (s : ℝ) : p.x.edge s + p.y.edge s + p.z.edge s = 0 := by
  simp only [x,y,z]
  abel

def L (w : U d) (s : ℝ) := tangentField p.B w (p.γ s)

theorem diffL (w : U d) : DifferentiableAt ℝ (p.L w) 0 :=
  (((p.wallB.fderiv_right (by simp)).clm_apply (contDiffAt_const (c := w))).comp 0
    p.diff).differentiableAt (by simp)

theorem flatB (w : U d) : Flat (fun s => jump p.F p.x p.y s (p.L w s)) := by
  have h := p.stat.cycle p.norm p.ab p.bc p.ca
  let J := impulse p.F p.B p.C p.A (rotate d ∘ graph p.Z)
  have hs := h.impulse_smooth p.norm p.bc p.ab
  have ht := (tangentField_smooth p.B w).comp (f := @Prod.snd (U d) (U d)) 0 contDiffAt_snd
  have hf := hs.clm_apply ht
  have hτ : ContDiffAt ℝ ∞ (fun s : U d => ((0 : U d),s)) 0 := contDiffAt_const.prodMk contDiffAt_id
  have hv : VanishThrough (fun q => J q (tangentField p.B w q.2)) 0 1 :=
    (h.tangent_jet p.norm p.bc p.ca p.ab w).mono (by decide)
  have he := flat_line (hf.comp 0 hτ) (on_second hf hv) p.diff p.base
  apply he.congr
  filter_upwards with s
  change (momentum p.F (p.B.pt (p.γ s) - p.a.1) - _) _ =
    (momentum p.F (p.B.pt (p.γ s) - p.A.pt 0) - _) _
  rw [p.A.base]
  rfl

theorem flatC (w : U d) :
    Flat (fun s => jump p.F p.y p.z s (tangentField p.C w (p.δ s))) := by
  have h := (p.stat.cycle p.norm p.ab p.bc p.ca).cycle p.norm p.bc p.ca p.ab
  have hs := h.impulse_smooth p.norm p.ca p.bc
  have hτ : ContDiffAt ℝ ∞ (fun s : U d => ((0 : U d),s)) 0 := contDiffAt_const.prodMk contDiffAt_id
  have hu : ContDiffAt ℝ ∞ p.Z 0 := p.stat.smooth.snd.snd
  have hs' : ContDiffAt ℝ ∞ (tangentField p.C w) (p.Z (0,0)) := by
    rw [show p.Z (0,0) = 0 from congrArg (fun q : Three d => q.2.2) p.stat.base]
    exact tangentField_smooth p.C w
  have ht := hs'.comp (f := fun y : U d => p.Z (0,y)) 0 (hu.comp 0 hτ)
  have hf := (hs.comp 0 hτ).clm_apply ht
  have hv := (p.stat.fixed p.hd p.dom p.norm p.ab p.bc p.ca).last w
  apply (flat_line hf (hv.mono (by decide)) p.diff p.base).congr
  filter_upwards with s
  change (_ - momentum p.F (p.a.1 - p.C.pt (p.δ s))) _ =
    (_ - momentum p.F (p.A.pt 0 - p.C.pt (p.δ s))) _
  rw [p.A.base]
  rfl

end Track

end MinkowskiBilliard.V3.Triangle.Tilt
