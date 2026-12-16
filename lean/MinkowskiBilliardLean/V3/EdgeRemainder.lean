module

public import MinkowskiBilliardLean.V3.EdgeFace

@[expose] public section
noncomputable section
open Set Filter Topology Function Real
open scoped ContDiff RealInnerProductSpace
namespace MinkowskiBilliard.V3.Triangle.Regular.Edge

open Tilt

def lin : Ang →L[ℝ] ℝ :=
  (2:ℝ) • ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) +
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) -
      (3:ℝ) • (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ))

theorem linEq (v : Ang) : lin v = 2*Y v+Z v-3*X v := rfl

namespace Face
variable (p : Face)
def rem (i : ℕ) (q : Ang) := p.E i q - p.η i * lin q

theorem smoothR : TwoD p.rem (fun _ => 0) p.q0 := by
  have h := p.smoothE.sub ((TwoD.const p.etaLim).mul (TwoD.fixed (g := lin) lin.contDiff.contDiffAt))
  simp only [zero_mul,sub_zero] at h
  have e := p.zeroE
  have e₁ := e.fderiv (𝕜 := ℝ)
  refine ⟨h.toOne.change (Eventually.of_forall fun _ => rfl) e,
    h.next.change (Eventually.of_forall fun _ => rfl) e₁⟩

theorem flatR (ha : p.a = 0) : ∀ᶠ i in along,
    p.rem i 0 = 0 ∧ fderiv ℝ (p.rem i) 0 = 0 := by
  have h := p.smoothE.smooth
  rw [p.corner ha] at h
  filter_upwards [p.radNZ,(tendsto_id.prodMk tendsto_const_nhds).eventually h] with i hi hd
  change DifferentiableAt ℝ (p.m i).err 0 at hd
  refine ⟨by simp [rem,E,(p.m i).err0 hi],?_⟩
  have he : fderiv ℝ (p.m i).err 0 = p.η i • lin :=
    ContinuousLinearMap.ext ((p.m i).errRate hi hd)
  exact ((hd.hasFDerivAt.sub (lin.hasFDerivAt.const_smul (p.η i))).fderiv).trans
    (sub_eq_zero.mpr he)

theorem valueR : Tendsto (fun i => p.rem i (p.q i) / (p.t i)^2) along (𝓝 0) := by
  by_cases ha : p.a = 0
  · have h := p.smoothR
    rw [p.corner ha] at h
    have ht := p.lt
    rw [ha] at ht
    apply (Second h (by simp) ht (Eventually.of_forall p.nt) p.scaledQ).congr'
    filter_upwards [p.flatR ha] with i hi
    rw [hi.1,hi.2,zero_apply,sub_zero,sub_zero,smul_eq_mul,div_eq_inv_mul]
  have h := (p.smoothR.val.onSeq p.qlim).div (p.lt.pow 2) (pow_ne_zero 2 ha)
  rwa [zero_div] at h

theorem gradR : Tendsto (fun i => (p.t i)⁻¹ • fderiv ℝ (p.rem i) (p.q i)) along (𝓝 0) := by
  by_cases ha : p.a = 0
  · have h := p.smoothR
    rw [p.corner ha] at h
    have ht := p.lt
    rw [ha] at ht
    have hi := First h.next ht (Eventually.of_forall p.nt) p.scaledQ
    simp at hi
    apply hi.congr'
    filter_upwards [p.flatR ha] with i hi
    rw [hi.2,sub_zero]
  have h := (p.lt.inv₀ ha).smul (p.smoothR.slope.onSeq p.qlim)
  simpa only [fderiv_fun_const,Pi.zero_apply,smul_zero] using h

theorem dM : Tendsto (fun i => fderiv ℝ (p.M i) (p.q i)) along (𝓝 0) := by
  have h := p.smoothM.slope.onSeq p.qlim
  rwa [p.zM] at h

theorem firstM : Tendsto (fun i => fderiv ℝ (p.M i) (p.q i) (p.Vv i) / p.t i)
    along (𝓝 (-24*p.tau)) := by
  by_cases ha : p.a = 0
  · have h := p.smoothM
    rw [p.corner ha] at h
    have ht := p.lt
    rw [ha] at ht
    have hi := app (First h.next ht (Eventually.of_forall p.nt) p.scaledQ) p.vlim
    rw [basicHess (show X 0 = 0 from rfl) (show Z 0 = 0 from rfl),
      show 24*(X (p.tau,0,1)*Z p.V0+Z (p.tau,0,1)*X p.V0) = -24*p.tau by
        unfold X Z V0 vel;dsimp;ring] at hi
    have hd := h.slope.onSeq tendsto_const_nhds
    rw [basicDiff rfl rfl] at hd
    have he := hi.add (p.slow.mul (app hd (tendsto_const_nhds (x := ez))))
    rw [zero_mul,add_zero] at he
    apply he.congr'
    filter_upwards [(tendsto_id.prodMk tendsto_const_nhds).eventually h.smooth] with i hs
    have hh : fderiv ℝ (p.M i) 0 (p.Vv i) =
        (p.w i+1) * fderiv ℝ (p.M i) 0 ez := by
      rw [show p.Vv i = (1,-1,p.v i) + (p.w i+1) • ez by
        ext <;> simp [Vv,vel,ez,add_comm],map_add,map_smul,smul_eq_mul,
        show fderiv ℝ (p.M i) 0 (1,-1,p.v i) = 0 from
          (p.m i).coreRate (p.k i) hs _,zero_add]
    rw [smul_apply,smul_eq_mul,sub_apply,hh]
    simp only [div_eq_inv_mul];ring
  have h := (app p.dM p.vlim).div p.lt ha
  rw [p.far ha,mul_zero]
  rwa [zero_apply,zero_div] at h
end Face

end MinkowskiBilliard.V3.Triangle.Regular.Edge
