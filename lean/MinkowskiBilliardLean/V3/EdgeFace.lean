module

public import MinkowskiBilliardLean.V3.EdgeTaylor
public import MinkowskiBilliardLean.V3.EdgeHessian

@[expose] public section
noncomputable section
open Set Filter Topology Function Real
open scoped ContDiff RealInnerProductSpace
namespace MinkowskiBilliard.V3.Triangle.Regular.Edge

open Tilt

def pt (s t : ℝ) : Ang := (s,0,t)
def vel (w v : ℝ) : Ang := (1,w,v)
def ey : Ang := (0,0,1)
def ez : Ang := (0,1,0)

structure Face extends Data where
  s : ℕ → ℝ
  t : ℕ → ℝ
  a : ℝ
  tau : ℝ
  ls : Tendsto s along (𝓝 0)
  lt : Tendsto t along (𝓝 a)
  smallA : |a| < π
  goodA : 0 < 1 + cos a
  nt : ∀ i, t i ≠ 0
  ns : ∀ i, sin (s i) ≠ 0
  nu : ∀ i, sin (t i-s i) ≠ 0
  frac : Tendsto (fun i => s i / t i) along (𝓝 tau)
  bound : tau ≤ 1/2
  k : ℕ → ℝ
  lk : Tendsto k along (𝓝 2)
  w : ℕ → ℝ
  v : ℕ → ℝ
  b : ℝ
  lw : Tendsto w along (𝓝 (-1))
  lv : Tendsto v along (𝓝 b)
  slow : Tendsto (fun i => (w i+1)/t i) along (𝓝 0)

namespace Face
variable (p : Face)
def q (i : ℕ) := pt (p.s i) (p.t i)
def q0 := pt 0 p.a
def Vv (i : ℕ) := vel (p.w i) (p.v i)
def V0 := vel (-1) p.b
def M (i : ℕ) := (p.m i).core (p.k i)
def E (i : ℕ) := (p.m i).err
def η (i : ℕ) := (p.m i).eta
def Ht (i : ℕ) := sin (p.s i)/sin (p.t i-p.s i)
def l := (1-p.tau)*sinc p.a

theorem pos : 0 < p.l := mul_pos (by linarith [p.bound]) (sinc_pos p.smallA)

theorem qlim : Tendsto p.q along (𝓝 p.q0) :=
  p.ls.prodMk_nhds (tendsto_const_nhds.prodMk_nhds p.lt)
theorem vlim : Tendsto p.Vv along (𝓝 p.V0) :=
  tendsto_const_nhds.prodMk_nhds (p.lw.prodMk_nhds p.lv)

theorem far (ha : p.a ≠ 0) : p.tau = 0 := by
  have h := p.ls.div p.lt ha
  rw [zero_div] at h
  exact tendsto_nhds_unique p.frac h

theorem corner (ha : p.a = 0) : p.q0 = 0 := by rw [q0,ha];rfl
theorem scaledQ : Tendsto (fun i => (p.t i)⁻¹ • p.q i) along (𝓝 (p.tau,0,1)) := by
  apply (p.frac.prodMk_nhds ((tendsto_const_nhds (x := (0:ℝ))).prodMk_nhds
    (tendsto_const_nhds (x := (1:ℝ))))).congr'
  filter_upwards with i
  simp [q,pt,Prod.smul_mk,div_eq_inv_mul,p.nt i]

theorem sinScale : Tendsto (fun i => sin (p.s i)/p.t i) along (𝓝 p.tau) := by
  have h := (continuous_sinc.continuousAt.tendsto.comp p.ls).mul p.frac
  rw [sinc_zero,one_mul] at h
  apply h.congr'
  filter_upwards with i
  have hn : p.s i ≠ 0 := fun e => p.ns i (by rw [e,sin_zero])
  simp only [comp_apply,sinc_of_ne_zero hn]
  field_simp

theorem uScale : Tendsto (fun i => sin (p.t i-p.s i)/p.t i) along (𝓝 p.l) := by
  have h := ((tendsto_const_nhds (x := (1:ℝ))).sub p.frac).mul
    (continuous_sinc.continuousAt.tendsto.comp (p.lt.sub p.ls))
  rw [sub_zero] at h
  apply h.congr'
  filter_upwards with i
  have hn : p.t i-p.s i ≠ 0 := fun e => p.nu i (by rw [e,sin_zero])
  simp only [comp_apply,sinc_of_ne_zero hn]
  have ht := p.nt i
  field_simp

theorem height : Tendsto p.Ht along (𝓝 (p.tau/p.l)) := by
  apply (p.sinScale.div p.uScale p.pos.ne').congr'
  filter_upwards with i
  exact div_div_div_cancel_right₀ (p.nt i) _ _

theorem angleBound : |Y p.q0-Z p.q0| < π := by simpa [q0,pt,Y,Z] using p.smallA
theorem bBound : 0 < 1+cos (X p.q0-Y p.q0) := by simpa [q0,pt,X,Y] using p.goodA

theorem smoothM : TwoD p.M basic p.q0 := by
  rw [← p.toData.coreEq];exact p.toData.lcore p.lk
theorem smoothE : TwoD p.E p.c.err p.q0 := p.toData.lerr p.angleBound p.bBound
theorem zeroE : p.c.err =ᶠ[𝓝 p.q0] fun _ => 0 := p.toData.flatErr p.angleBound p.bBound
theorem zE : fderiv ℝ p.c.err p.q0 = 0 := by rw [p.zeroE.fderiv_eq];simp
theorem zzE : fderiv ℝ (fderiv ℝ p.c.err) p.q0 = 0 := by
  rw [p.zeroE.fderiv.fderiv_eq];simp
theorem zM : fderiv ℝ basic p.q0 = 0 := basicDiff rfl rfl

theorem radNZ : ∀ᶠ i in along, (p.m i).L 0 ≠ 0 := by
  have h := (p.toData.radius 0).val.onSeq tendsto_const_nhds
  rw [roundRho p.smooth p.round p.base] at h
  exact h.eventually (eventually_ne_nhds one_ne_zero)

theorem etaLim : Tendsto p.η along (𝓝 0) := by
  have h := p.toData.lerr (q := 0) (by simpa [Y,Z] using pi_pos)
    (by norm_num [X,Y])
  have he := p.toData.flatErr (q := 0) (by simpa [Y,Z] using pi_pos)
    (by norm_num [X,Y])
  have hd := h.slope.onSeq tendsto_const_nhds
  rw [he.fderiv_eq] at hd
  simp only [fderiv_fun_const] at hd
  have hl := app hd (tendsto_const_nhds (x := ez))
  change Tendsto _ _ (𝓝 (0:ℝ)) at hl
  apply hl.congr'
  filter_upwards [p.radNZ,(tendsto_id.prodMk (tendsto_const_nhds (x := (0:Ang)))).eventually
    h.smooth] with i hr hi
  rw [(p.m i).errRate hr hi]
  simp [Y,Z,X,ez,η]
end Face

end MinkowskiBilliard.V3.Triangle.Regular.Edge
