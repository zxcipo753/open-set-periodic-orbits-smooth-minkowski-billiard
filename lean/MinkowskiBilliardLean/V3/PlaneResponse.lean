module

public import MinkowskiBilliardLean.V3.PlaneSchur

/-! The curvature multiplier from the fixed-wall jump and the three length rates. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff RealInnerProductSpace
namespace MinkowskiBilliard.V3.Triangle.Regular



open Tilt

variable (p : Track 2)

theorem n_eq (t : ℝ) :
    N p t = impulse p.F p.A p.B p.C (graph p.Z) (0,p.γ t) := by
  change _ = momentum p.F (p.A.pt 0 - p.C.pt (p.δ t)) - momentum p.F (p.B.pt (p.γ t) - p.A.pt 0)
  rw [p.A.base]; rfl

theorem n_pos : 0 < N p 0 p.c.2 := by
  rw [n_eq,p.base]
  exact incoming_positive p.norm p.ab p.ca p.stat

theorem realize : ∃ u, tangentField p.A u 0 = T p := by
  obtain ⟨g,hg,hin,-,-⟩ := p.ca.2.2.2
  obtain ⟨u,t,hu⟩ := p.A.span p.hd p.dom hg hin.ne' (T p)
  have ht : N p 0 (fderiv ℝ p.A.pt 0 u) = 0 := by
    rw [n_eq,p.base]
    exact (p.stat.tangent_jet p.norm p.ab p.bc p.ca u).zero_apply
  have he : N p 0 (T p) = 0 := rot_zero _
  rw [hu,map_add,ht,zero_add,map_smul,smul_eq_mul] at he
  rw [(mul_eq_zero.mp he).resolve_right (n_pos p).ne',zero_smul,add_zero] at hu
  exact ⟨u,hu.symm⟩

theorem n_rate : ∃ μ : ℝ, deriv (N p) 0 = μ • N p 0 := by
  obtain ⟨μ,hμ⟩ := fixed_jump_rate p.hd p.dom p.norm p.ab p.bc p.ca p.stat (deriv p.γ 0)
  let J := fun y => impulse p.F p.A p.B p.C (graph p.Z) (0,y)
  have hτ : ContDiffAt ℝ ∞ (fun y : U 2 => ((0:U 2),y)) 0 := contDiffAt_const.prodMk contDiffAt_id
  have hJ : ContDiffAt ℝ ∞ J (p.γ 0) := by
    rw [p.base]
    exact (p.stat.impulse_smooth p.norm p.ab p.ca).comp 0 hτ
  have h := ((hJ.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt 0
    (p.diff.differentiableAt (by simp)).hasDerivAt).deriv
  rw [p.base] at h
  refine ⟨μ,?_⟩
  rw [show N p = J ∘ p.γ from funext (n_eq p),h,comp_apply,p.base]
  exact hμ

theorem scale_rate :
    HasDerivAt p.scale (p.scale 0 * (p.x.rate + p.z.rate - p.y.rate)) 0 := by
  convert (p.x.lenD.fun_mul p.z.lenD).div p.y.lenD p.y.pos.ne' using 1
  · rfl
  have hp := p.y.pos
  unfold Track.scale
  field_simp

theorem curvature_rate (u : U 2) (hu : tangentField p.A u 0 = T p)
    {μ : ℝ} (hm : deriv (N p) 0 = μ • N p 0) :
    deriv (curvature p u) 0 =
      (p.x.rate + p.z.rate - p.y.rate + μ) * curvature p u 0 := by
  let J := fun y => impulse p.F p.A p.B p.C (graph p.Z) (0,y) p.c.2
  let f := fun y => ambientForm p.F p.A p.B p.C p.Z u u y / J y
  obtain ⟨hf,hv⟩ := ambient_jet p.hd p.dom p.norm p.ab p.bc p.ca p.stat u u
  have hf' : ContDiffAt ℝ ∞ f 0 := hf
  have hh := flat_line (hf'.sub (contDiffAt_const (c := f 0))) hv p.diff p.base
  have hd : DifferentiableAt ℝ (f ∘ p.γ) 0 :=
    ((show ContDiffAt ℝ ∞ f (p.γ 0) by rwa [p.base]).comp 0 p.diff).differentiableAt (by simp)
  have he : deriv (f ∘ p.γ) 0 = 0 := (hd.hasDerivAt.sub_const (f 0)).unique hh.2
  have hn : DifferentiableAt ℝ (N p) 0 := (jumpD p.norm p.z p.x).differentiableAt
  have hj := hn.hasDerivAt.clm_apply (hasDerivAt_const (0:ℝ) p.c.2)
  rw [hm,map_zero,add_zero,smul_apply,smul_eq_mul] at hj
  have h := ((scale_rate p).fun_mul hj).fun_mul hd.hasDerivAt
  have eq : curvature p u =ᶠ[𝓝 0] fun t => p.scale t * N p t p.c.2 * (f ∘ p.γ) t := by
    apply (curvature_eq p u hu).trans
    filter_upwards [hj.continuousAt.eventually_ne (n_pos p).ne'] with t ht
    change N p t p.c.2 ≠ 0 at ht
    have hj' : J (p.γ t) = N p t p.c.2 := by rw [n_eq]
    simp only [tiltEntry,comp_apply,f,hj']
    field_simp
  rw [eq.deriv_eq,h.deriv,eq.eq_of_nhds,he]
  ring

end MinkowskiBilliard.V3.Triangle.Regular
