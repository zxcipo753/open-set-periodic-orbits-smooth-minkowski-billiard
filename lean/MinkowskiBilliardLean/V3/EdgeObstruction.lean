module

public import MinkowskiBilliardLean.V3.EdgeRescale

@[expose] public section
noncomputable section
open Set Filter Topology Function Real
open scoped ContDiff RealInnerProductSpace
namespace MinkowskiBilliard.V3.Triangle.Regular.Edge

open Tilt

def ds (q v : Ang) := cos (X q-Z q)*(X v-Z v)
def du (q v : Ang) := cos (Y q-X q)*(Y v-X v)
def dds (q v : Ang) (a : ℝ) := -S q*(X v-Z v)^2-cos (X q-Z q)*a
def ddu (q v : Ang) := -Uc q*(Y v-X v)^2

def Tests (M E : Ang → ℝ) (q v : Ang) (a A : ℝ) :=
  Uc q * D1 M q v + S q * D1 E q v + (ds q v-du q v*(S q/Uc q))*E q = 0 ∧
  Uc q * Bend M q v a + 2*du q v*D1 M q v + S q * Bend E q v a +
    2*ds q v*D1 E q v + (dds q v a - ddu q v*(S q/Uc q))*E q +
    A*(D1 E q ey - cos (Y q-X q)*(E q/Uc q)) = 0

structure Conditions (p : Face) : Prop where
  jets : ∃ a A : ℕ → ℝ, ∃ m : ℝ,
    Tendsto a along (𝓝 0) ∧ Tendsto A along (𝓝 m) ∧
    (p.tau ≠ 0 → p.b = 1 ∧ m = 0) ∧
    ∀ᶠ i in along, Tests (p.M i) (p.E i) (p.q i) (p.Vv i) (a i) (A i)

namespace Scale
variable (p : Scale)
def u1 := cos p.a*(p.b-1)
theorem dsl : Tendsto (fun i => ds (p.q i) (p.Vv i)) along (𝓝 2) := by
  have h := ((continuous_cos.tendsto _).comp p.ls).mul
    ((tendsto_const_nhds (x := (1:ℝ))).sub p.lw)
  norm_num at h
  simpa [ds,X,Z,Face.q,pt,Face.Vv,vel,comp_def] using h
theorem dul : Tendsto (fun i => du (p.q i) (p.Vv i)) along (𝓝 p.u1) := by
  have h := ((continuous_cos.tendsto _).comp (p.lt.sub p.ls)).mul
    (p.lv.sub (tendsto_const_nhds (x := (1:ℝ))))
  rw [sub_zero] at h
  exact h

theorem first {a A : ℕ → ℝ}
    (ht : ∀ᶠ i in along, Tests (p.M i) (p.E i) (p.q i) (p.Vv i) (a i) (A i)) :
    p.l*p.m1 + p.tau*p.k1 + (2-p.u1*(p.tau/p.l))*p.k0 = 0 := by
  have h := ((p.uScale.mul p.dmV).add (p.sinScale.mul p.deV)).add
    ((p.dsl.sub (p.dul.mul p.height)).mul p.valE)
  apply tendsto_nhds_unique h
  apply tendsto_const_nhds.congr'
  filter_upwards [ht] with i hi
  have ht' := p.nt i
  have hs := (p.sp i).ne'
  have he : sin (p.s i) = S (p.q i) := by simp [S,Face.q,X,Z,pt]
  have hu : sin (p.t i-p.s i) = Uc (p.q i) := rfl
  rw [Face.Ht,he,hu]
  linear_combination -1 / p.t i / p.size i * hi.1

theorem second {a A : ℕ → ℝ} {m : ℝ} (ha : Tendsto a along (𝓝 0)) (hb : Tendsto A along (𝓝 m))
    (ht : ∀ᶠ i in along, Tests (p.M i) (p.E i) (p.q i) (p.Vv i) (a i) (A i)) :
    p.l*p.d*(-48) + 2*p.u1*p.m1 + p.tau*p.d*0 + 2*2*p.k1 +
      (0-(-sin p.a*(p.b-1)^2)*(p.tau/p.l))*(p.k0*p.a) +
      m*(p.j*2-cos p.a*(p.k0/p.l)) = 0 := by
  have hd : Tendsto (fun i => dds (p.q i) (p.Vv i) (a i)) along (𝓝 0) := by
    have h := (((continuous_sin.tendsto _).comp p.ls).neg.mul
      (((tendsto_const_nhds (x := (1:ℝ))).sub p.lw).pow 2)).sub
        (((continuous_cos.tendsto _).comp p.ls).mul ha)
    simpa [dds,S,X,Z,Face.q,Face.Vv,pt,vel,comp_def] using h
  have hu := (((continuous_sin.tendsto _).comp (p.lt.sub p.ls)).neg.mul
    ((p.lv.sub (tendsto_const_nhds (x := (1:ℝ)))).pow 2))
  have hc := (continuous_cos.tendsto _).comp (p.lt.sub p.ls)
  rw [sub_zero] at hu hc
  have k := tendsto_const_nhds (x := (2:ℝ)) (f := along)
  have h := ((((((p.uScale.mul p.td).mul (p.bendM ha)).add ((k.mul p.dul).mul p.dmV)).add
    ((p.sinScale.mul p.td).mul (p.bendE ha))).add ((k.mul p.dsl).mul p.deV)).add
    ((hd.sub (hu.mul p.height)).mul (p.valE.mul p.lt))).add
    (hb.mul (p.deY.sub (hc.mul (p.valE.div p.uScale p.pos.ne'))))
  apply tendsto_nhds_unique h
  apply tendsto_const_nhds.congr'
  filter_upwards [ht] with i hi
  have ht' := p.nt i
  have he : sin (p.s i) = S (p.q i) := by simp [S,Face.q,X,Z,pt]
  have hu' : sin (p.t i-p.s i) = Uc (p.q i) := rfl
  have hk : -(sin ∘ fun i => p.t i-p.s i) i * (p.v i-1)^2 = ddu (p.q i) (p.Vv i) := rfl
  have hc' (x : ℝ) : x / p.t i * (p.t i / p.size i) = x / p.size i := by
    rw [← mul_div_assoc,div_mul_cancel₀ _ ht']
  rw [Pi.div_apply,Face.Ht,hk,he,hu',hc',hc']
  have hh (x : ℝ) : x / p.t i / p.size i * p.t i = x/p.size i := by field_simp
  have hh' (x : ℝ) : x / p.t i / p.size i / (Uc (p.q i)/p.t i) =
      x/Uc (p.q i)/p.size i := by rw [div_right_comm,div_div_div_cancel_right₀ ht']
  rw [hh,hh',show (cos ∘ fun i => p.t i-p.s i) i = cos (Y (p.q i)-X (p.q i)) from rfl]
  linear_combination -1 / p.size i * hi.2

theorem impossible (h : Conditions p.toFace) : False := by
  obtain ⟨a,A,m,ha,hb,hc,ht⟩ := h.jets
  have h1 := p.first ht
  have h2 := p.second ha hb ht
  have hl := p.pos
  have hn := p.nonzero
  unfold m1 k0 k1 at h1 h2
  by_cases hz : p.tau = 0
  · rw [hz] at h1 h2
    have hj : p.j = 0 := by norm_num at h1;linarith
    rw [hj] at h2
    have hd := (mul_eq_zero.mp (show p.l*p.d = 0 by
      simp only [zero_mul,mul_zero,zero_div,sub_zero,add_zero] at h2;linarith)).resolve_left hl.ne'
    simp [hd,hj] at hn
  obtain ⟨hv,hm⟩ := hc hz
  have ht' : p.a = 0 := by by_contra ha';exact hz (p.far ha')
  unfold Face.l u1 at h1 h2
  rw [hv,ht',sinc_zero] at h1 h2
  rw [hm] at h2
  simp only [sub_self,mul_zero,zero_mul,sub_zero,add_zero,mul_one] at h1 h2
  have hp : 0 < 1-p.tau := by linarith [p.bound]
  have hd : p.d = 0 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hp.ne')
    linear_combination (-1/24)*h1 + (2*p.tau-1)/48*h2
  rw [hd] at h2
  have hj : p.j = 0 := by linarith
  simp [hd,hj] at hn
end Scale

theorem Face.impossible (p : Face) (h : Conditions p) : False := by
  obtain ⟨r,hr⟩ := p.rescale
  exact r.impossible (hr.symm ▸ h)

end MinkowskiBilliard.V3.Triangle.Regular.Edge
