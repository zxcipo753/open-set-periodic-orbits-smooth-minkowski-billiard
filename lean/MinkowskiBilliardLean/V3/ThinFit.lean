module

public import MinkowskiBilliardLean.V3.ThinNorm

/-! The two prescribed quadratic germs are compatible with every fixed smoothness tolerance. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff RealInnerProductSpace
namespace MinkowskiBilliard.V3.Triangle.Isosceles



open Real
variable {s : ℝ}

theorem off {u : E} (hu : u ≠ 0) (hh : 4*Y u ^ 2 < ‖u‖^2) :
    ∀ᶠ x in 𝓝 u, cutoff x = 0 := by
  have h := (continuous_const.mul (Y.continuous.pow 2)).continuousAt.eventually_lt
    (continuous_norm.pow 2).continuousAt hh
  filter_upwards [h,eventually_ne_nhds hu] with x hx hn
  exact smoothTransition.zero_of_nonpos (sub_nonpos.mpr ((div_lt_one
    (pow_pos (norm_pos_iff.mpr hn) 2)).mpr hx).le)

theorem onZ : ∀ᶠ x in 𝓝 z, cutoff x = 1 := by
  have hz : 2*‖z‖^2 < 4*Y z ^ 2 := by rw [norm_sq,z,px,py];norm_num
  have hn : z ≠ 0 := fun e => by rw [e,norm_zero,map_zero] at hz;norm_num at hz
  have h := (continuous_const.mul (continuous_norm.pow 2)).continuousAt.eventually_lt
    (continuous_const.mul (Y.continuous.pow 2)).continuousAt hz
  filter_upwards [h,eventually_ne_nhds hn] with x hx hn'
  apply smoothTransition.one_of_one_le
  have hh := (lt_div_iff₀ (pow_pos (norm_pos_iff.mpr hn') 2)).mpr hx
  change 2 < 4*Y x ^ 2 / ‖x‖^2 at hh
  linarith

def param (s : ℝ) := (log (k s), log (Hs s))

theorem fits {F : Gauge 2} (h : Small s) (he : (F : E → ℝ) = gauge (param s)) :
    Fits F s := by
  have ha {u : E} (hu : (X u)^2 = 1) (hy : Y u = s) :
      ∀ᶠ x in 𝓝 u, F x ^ 2 = quad (k s) x := by
    have hn : u ≠ 0 := by intro e;rw [e,map_zero] at hu;norm_num at hu
    filter_upwards [off hn (by rw [norm_sq,hu,hy]; nlinarith [h.1,h.2])] with x hx
    rw [he,gauge,weight,hx,param]
    simp only [sub_zero,one_mul,zero_mul,add_zero,exp_log h.kp]
    exact sq_sqrt (nonnegative h.kp x)
  refine ⟨ha (by simp [v]) rfl,ha (by simp [w]) rfl,?_⟩
  filter_upwards [onZ] with x hx
  rw [he,gauge,weight,hx,param]
  simp only [sub_self,one_mul,zero_mul,zero_add,exp_log h.hp]
  exact sq_sqrt (nonnegative h.hp x)

theorem select (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ s, Small s ∧ ∃ F : Gauge 2, SmoothNorm F ∧ Circular.Close n ε F ∧ Fits F s := by
  have hc : ContinuousAt param 0 := by
    unfold param Hs k
    exact (ContinuousAt.log (by fun_prop) (by norm_num)).prodMk
      (ContinuousAt.log (by fun_prop (disch := norm_num)) (by norm_num))
  have ht : Tendsto param (𝓝[>] 0) (𝓝 0) := by
    have h : param 0 = 0 := by norm_num [param,k,Hs]
    exact (h ▸ hc.tendsto : Tendsto param (𝓝 0) (𝓝 0)).mono_left nhdsWithin_le_nhds
  obtain ⟨s,hs,F,hF,hc',he⟩ := ((show ∀ᶠ s in 𝓝[>] (0:ℝ), Small s from Ioo_mem_nhdsGT (by norm_num : (0:ℝ) < 1/8)).and
    (ht.eventually (eventual_norm n hε))).exists
  exact ⟨s,hs,F,hF,hc',fits hs he⟩

end MinkowskiBilliard.V3.Triangle.Isosceles
