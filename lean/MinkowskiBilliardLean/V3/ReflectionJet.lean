module

public import MinkowskiBilliardLean.V3.ClosingJet

/-! The fixed-contact angular equation holds through first derivative on the normalized path. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff RealInnerProductSpace
namespace MinkowskiBilliard.V3.Triangle.Regular



open Tilt
variable (p : Track 2)

theorem tangent_flat : Flat (deriv (fun t => N p t (T p))) := by
  obtain ⟨w,hw⟩ := realize p
  let f := fun y => impulse p.F p.A p.B p.C (graph p.Z) (0,y) (T p)
  have hs := p.stat.impulse_smooth p.norm p.ab p.ca
  have ht := (tangentField_smooth p.A w).comp (f := @Prod.fst (U 2) (U 2)) 0 contDiffAt_fst
  have hf : ContDiffAt ℝ ∞ f 0 := (hs.comp (f := fun y : U 2 => (0,y)) 0
    (contDiffAt_const.prodMk contDiffAt_id)).clm_apply contDiffAt_const
  have hv : VanishThrough f 0 2 := by
    unfold f
    rw [← hw]
    exact on_second (hs.clm_apply ht) (p.stat.tangent_jet p.norm p.ab p.bc p.ca w)
  rw [← p.base] at hf hv
  have hg : ContDiffAt ℝ ∞ (deriv (f ∘ p.γ)) 0 :=
    ((hf.comp 0 p.diff).fderiv_right (by simp)).clm_apply (contDiffAt_const (c := (1:ℝ)))
  have hh : VanishThrough (deriv (f ∘ p.γ)) 0 1 :=
    (hv.comp hf p.diff).to_fderiv.clm_comp (ContinuousLinearMap.apply ℝ ℝ (1:ℝ))
      ((hf.comp 0 p.diff).fderiv_right (by simp))
  rw [show (fun t => N p t (T p)) = f ∘ p.γ by funext t;rw [n_eq];rfl]
  have hd := (hg.differentiableAt (by simp)).hasDerivAt
  rw [show deriv (deriv (f ∘ p.γ)) 0 = 0 from DFunLike.congr_fun hh.to_fderiv.zero_apply 1] at hd
  exact ⟨hh.zero_apply,hd⟩

theorem direction_smooth (x : Side 2) : ContDiffAt ℝ ∞ x.dir 0 := by
  have h : ContDiffAt ℝ ∞ x.len 0 := x.smooth.norm ℝ x.nz
  exact (h.inv x.pos.ne').smul x.smooth

theorem da (x : Side 2) : DifferentiableAt ℝ (velocityAngle x) 0 := by
  have h : ContDiffAt ℝ ∞ (deriv x.dir) 0 :=
    ((direction_smooth x).fderiv_right (by simp)).clm_apply (contDiffAt_const (c := (1:ℝ)))
  exact (R.differentiableAt.comp 0 x.dirD.differentiableAt).inner ℝ (h.differentiableAt (by simp))

theorem impulse_ray (x : Side 2) :
    ∀ᶠ t in 𝓝 0, HasDerivAt (fun s => momentum p.F (x.dir s) (T p))
      (rad p.F x t * velocityAngle x t * N p 0 (x.dir t)) t := by
  filter_upwards [unit_near x,((direction_smooth x).of_le
    (by simp : (1:ℕ∞ω) ≤ ∞)).eventually (by simp)] with t ht hd
  have hn : x.dir t ≠ 0 := norm_ne_zero_iff.mp (by rw [ht];norm_num)
  have hh := ((p.norm.momentum_diff hn).hasFDerivAt.comp_hasDerivAt t
    (hd.differentiableAt (by simp)).hasDerivAt).clm_apply (hasDerivAt_const t (T p))
  rw [map_zero,add_zero,show fderiv ℝ (momentum p.F) (x.dir t) = H p.F (x.dir t) from rfl,
    matrix p.norm ht,T,rot_dot] at hh
  exact hh

theorem reflection_jet :
    Same (fun t => rad p.F p.z t * velocityAngle p.z t * az p t)
      (fun t => rad p.F p.x t * velocityAngle p.x t * ax p t) := by
  apply Same.of_flat (((radD p.norm p.z).mul (da p.z)).mul
    ((N p 0).differentiableAt.comp 0 p.z.dirD.differentiableAt))
    (((radD p.norm p.x).mul (da p.x)).mul
    ((N p 0).differentiableAt.comp 0 p.x.dirD.differentiableAt))
  apply (tangent_flat p).congr
  have he : (fun s => N p s (T p)) =ᶠ[𝓝 0] fun s =>
      momentum p.F (p.z.dir s) (T p) - momentum p.F (p.x.dir s) (T p) := by
    filter_upwards [p.z.momentum_eq p.norm,p.x.momentum_eq p.norm] with s hz hx
    rw [N,jump,sub_apply,hz,hx]
  filter_upwards [he.deriv,impulse_ray p p.z,impulse_ray p p.x] with t hh hz hx
  exact (hz.fun_sub hx).deriv.symm.trans hh.symm

end MinkowskiBilliard.V3.Triangle.Regular
