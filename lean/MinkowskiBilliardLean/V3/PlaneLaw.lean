module

public import MinkowskiBilliardLean.V3.PlaneLengths

/-! The normalized law of cosines and its differentiated identity. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff RealInnerProductSpace
namespace MinkowskiBilliard.V3.Triangle.Regular



open Tilt

def A (p : Track 2) (t : ℝ) := p.x.len t / p.y.len t
def D (p : Track 2) (t : ℝ) := p.z.len t / p.y.len t
def gap (p : Track 2) (t : ℝ) := 1-⟪p.x.dir t,p.z.dir t⟫

theorem balance_near (p : Track 2) : ∀ᶠ t in 𝓝 0,
    (A p t + D p t - 1) * (A p t + D p t + 1) = 2 * A p t * D p t * gap p t := by
  filter_upwards [p.x.lenD.continuousAt.eventually_ne p.x.pos.ne',
    p.y.lenD.continuousAt.eventually_ne p.y.pos.ne',
    p.z.lenD.continuousAt.eventually_ne p.z.pos.ne',unit_near p.x,unit_near p.y,unit_near p.z]
    with t hx hy hz hx' hy' hz'
  have he : p.y.dir t = -(A p t • p.x.dir t + D p t • p.z.dir t) := by
    have hp : 0 < p.y.len t := lt_of_le_of_ne (norm_nonneg _) hy.symm
    apply Motion.normalize_sum hp
    rw [Side.dir,Side.dir,Side.dir,smul_inv_smul₀ hx,smul_inv_smul₀ hy,smul_inv_smul₀ hz,p.closed]
  have h : ⟪p.y.dir t,p.y.dir t⟫ = 1 := by rw [real_inner_self_eq_norm_sq,hy',one_pow]
  simp only [he,inner_neg_left,inner_neg_right,inner_add_left,inner_add_right,real_inner_smul_left,
    real_inner_smul_right,real_inner_self_eq_norm_sq,norm_smul,Real.norm_eq_abs,sq_abs,hx',hz',mul_one] at h
  rw [real_inner_comm (p.x.dir t) (p.z.dir t)] at h
  unfold gap
  linarith

theorem jet_same {f g : ℕ → ℝ → ℝ} {a b c d : ℝ}
    (hf : Jet f a b) (hg : Jet g c d) (h : ∀ i, f i =ᶠ[𝓝 0] g i) :
    a = c ∧ b = d := ⟨lim_eq hf.val hg.val (fun i => (h i).eq_of_nhds),
      lim_eq hf.rate hg.rate (fun i => (h i).deriv_eq)⟩

namespace Run
variable (f : Run)

theorem gapJet : Jet (fun i => gap (f.p i)) f.g (-2*f.m) := by
  have hx := (sphereJet (u := fun i => (f.p i).x) f.lx f.lx').linear (innerSL ℝ)
  have hz := sphereJet (u := fun i => (f.p i).z) f.lz f.lz'
  have h := (Jet.const (tendsto_const_nhds (x := (1:ℝ)))).sub (hx.eval hz)
  rw [innerSL_apply_apply,innerSL_apply_apply,innerSL_apply_apply,inner_neg_right,skew,
    neg_neg,show 0 - (⟪R f.x,f.z⟫ + ⟪R f.x,f.z⟫) = -2*f.m by unfold m;ring] at h
  exact h

theorem cosine {u v : ℝ}
    (ha : Jet (fun i => A (f.p i)) f.a u) (hb : Jet (fun i => D (f.p i)) f.b v) :
    (f.a+f.b-1)*(f.a+f.b+1) = 2*f.a*f.b*f.g ∧
      (u+v)*(f.a+f.b+1) + (f.a+f.b-1)*(u+v) =
        (2*u*f.b+2*f.a*v)*f.g + 2*f.a*f.b*(-2*f.m) := by
  have h₁ := Jet.const (tendsto_const_nhds (x := (1:ℝ)))
  have h₂ := Jet.const (tendsto_const_nhds (x := (2:ℝ)))
  have h := jet_same (((ha.add hb).sub h₁).mul ((ha.add hb).add h₁))
    (((h₂.mul ha).mul hb).mul f.gapJet) (fun i => balance_near (f.p i))
  simpa only [add_zero,sub_zero,zero_mul,zero_add] using h

end Run

end MinkowskiBilliard.V3.Triangle.Regular
