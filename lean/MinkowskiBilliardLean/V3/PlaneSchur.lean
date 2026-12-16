module

public import MinkowskiBilliardLean.V3.PlaneJets

/-! The normalized mixed entry expressed using momentum jumps and signed tangent projections. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff RealInnerProductSpace
namespace MinkowskiBilliard.V3.Triangle.Regular



open Tilt

variable (p : Track 2)

def N := jump p.F p.z p.x
def B := jump p.F p.x p.y
def C := jump p.F p.y p.z
def T := rot (N p 0)
def rad (F : Gauge 2) (x : Side 2) (t : ℝ) := r F (x.dir t)
def ax (t : ℝ) := N p 0 (p.x.dir t)
def az (t : ℝ) := N p 0 (p.z.dir t)
def entry (u : U 2) (t : ℝ) := ⟪R (p.z.dir t),p.D u t⟫

theorem unit_near (x : Side 2) : ∀ᶠ t in 𝓝 0, ‖x.dir t‖ = 1 := by
  filter_upwards [x.lenD.continuousAt.eventually_ne x.pos.ne'] with t ht
  rw [Side.dir,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (show 0 ≤ x.len t from norm_nonneg _))]
  exact inv_mul_cancel₀ ht

theorem radD {F : Gauge 2} (hf : SmoothNorm F) (x : Side 2) :
    DifferentiableAt ℝ (rad F x) 0 := by
  have hd := R.differentiableAt.comp 0 x.dirD.differentiableAt
  exact ((x.matrixD hf).differentiableAt.clm_apply hd).clm_apply hd

theorem mixed_entry (u : U 2) (hu : tangentField p.A u 0 = T p) :
    Same (fun t => rad p.F p.y t * ⟪R (p.y.dir t),p.D u t⟫ * B p t (p.y.dir t))
      (fun t => rad p.F p.x t * ax p t * B p t (p.x.dir t)) := by
  have hb : DifferentiableAt ℝ (B p) 0 := (jumpD p.norm p.x p.y).differentiableAt
  have hy := p.y.dirD.differentiableAt
  have hx := p.x.dirD.differentiableAt
  have hd := p.diffD u
  have hm : DifferentiableAt ℝ (mixed p.F p.x p.y (tangentField p.A u 0) (p.D u)) 0 :=
    ((p.y.matrixD p.norm).differentiableAt.clm_apply hd).sub
      ((p.x.matrixD p.norm).differentiableAt.clm_apply (differentiableAt_const _))
  have hh := annihilate hb hm p.L p.diffL p.nonzeroB p.spanB p.flatB (p.flatM u)
  apply Same.of_flat (((radD p.norm p.y).mul ((R.differentiableAt.comp 0 hy).inner ℝ hd)).mul
    (hb.clm_apply hy)) (((radD p.norm p.x).mul ((N p 0).differentiableAt.comp 0 hx)).mul
      (hb.clm_apply hx))
  apply hh.congr
  filter_upwards [unit_near p.x,unit_near p.y] with t hx' hy'
  rw [mixed,sub_apply,hu,matrix p.norm hy',matrix p.norm hx',rot_dot,rot_dot,T,rot_dot]
  rfl

theorem eliminate (u : U 2) (hu : tangentField p.A u 0 = T p) :
    Same (fun t => entry p u t * (rad p.F p.y t * B p t (p.y.dir t) * C p t (p.y.dir t)))
      (fun t => rad p.F p.x t * ax p t * B p t (p.x.dir t) * C p t (p.z.dir t)) := by
  have hb := (jumpD p.norm p.x p.y).differentiableAt
  have hc := (jumpD p.norm p.y p.z).differentiableAt
  have hy := p.y.dirD.differentiableAt
  have hz := p.z.dirD.differentiableAt
  have h := (det_rate hc hz hy (p.diffD u) (p.flatD u)).times
    ((radD p.norm p.y).mul (hb.clm_apply hy))
  have k := (mixed_entry p u hu).times (hc.clm_apply hz)
  refine (h.trans (k.congr ?_ (EventuallyEq.refl _ _))).congr ?_ ?_
  all_goals
    filter_upwards with t
    simp only [entry,B,C,Pi.mul_apply]
    ring

def curvature (u : U 2) (t : ℝ) :=
  p.z.len t / p.y.len t * (rad p.F p.x t * ax p t * ax p t) +
  p.x.len t / p.y.len t * (rad p.F p.z t * az p t * az p t) +
  rad p.F p.z t * entry p u t * az p t

theorem curvature_eq (u : U 2) (hu : tangentField p.A u 0 = T p) :
    curvature p u =ᶠ[𝓝 0] tiltEntry p.F p.A p.B p.C p.Z p.γ p.scale u u := by
  apply EventuallyEq.trans _ (p.scale_eq u u)
  filter_upwards [unit_near p.x,unit_near p.z] with t hx hz
  rw [form,hu,add_apply,add_apply,smul_apply,smul_apply,smul_eq_mul,smul_eq_mul,
    matrix p.norm hx,matrix p.norm hz,matrix p.norm hz,T,rot_dot,rot_dot]
  rfl

end MinkowskiBilliard.V3.Triangle.Regular
