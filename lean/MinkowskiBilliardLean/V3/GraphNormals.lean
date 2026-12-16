module

public import MinkowskiBilliardLean.V3.SixRows
public import MinkowskiBilliardLean.V3.DualReturn

/-! Tangent and normal vectors of the six planar contact graphs. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff
namespace MinkowskiBilliard.V3.Planar

variable {A : Set P} {x : P} {b : Bool} {f : ℝ → ℝ}

def arc (x : P) (b : Bool) (f : ℝ → ℝ) (t : ℝ) :=
  x + (t • basisVec b + f t • basisVec (!b))

def param (x : P) (b : Bool) (y : P) := axisMap b (y-x)

theorem arc_axes (x : P) (b : Bool) (f : ℝ → ℝ) (t : ℝ) :
    param x b (arc x b f t) = t ∧ param x (!b) (arc x b f t) = f t := by
  cases b <;> simp [param,arc,basisVec,axisMap]

theorem arc_deriv (x : P) (b : Bool) {t : ℝ} (hf : ContDiffAt ℝ ∞ f t) :
    HasDerivAt (arc x b f) (velocity b (deriv f t)) t := by
  simpa only [velocity,one_smul] using! (((hasDerivAt_id' t).smul_const (basisVec b)).add
    ((hf.differentiableAt (by simp)).hasDerivAt.smul_const (basisVec (!b)))).const_add x

theorem param_smooth (x : P) (b : Bool) : ContDiff ℝ ∞ (param x b) :=
  (axisMap b).contDiff.comp (contDiff_id.sub contDiff_const)

structure LocalArc (A : Set P) (x : P) (b : Bool) (f : ℝ → ℝ) (y : P) : Prop where
  smooth : ContDiffAt ℝ ∞ f (param x b y)
  atPoint : arc x b f (param x b y) = y
  inside : ∀ᶠ t in 𝓝 (param x b y), arc x b f t ∈ A

theorem GraphAt.localArc (h : GraphAt A x b f) :
    ∀ᶠ y in 𝓝 x, y ∈ A → LocalArc A x b f y := by
  have ht : Tendsto (param x b) (𝓝 x) (𝓝 0) :=
    ((param_smooth x b).continuous.tendsto x).mono_right (by simp [param])
  have ha : Tendsto (arc x b f) (𝓝 0) (𝓝 x) :=
    (arc_deriv x b h.2.2.1.self_of_nhds).continuousAt.tendsto.mono_right (by simp [arc,h.2.1])
  have hi : ∀ᶠ t in 𝓝 (0:ℝ), arc x b f t ∈ A := by
    filter_upwards [ha.eventually h.2.2.2] with t ht
    apply ht.mpr
    rw [← axis_apply,← axis_apply]
    change param x (!b) (arc x b f t) = f (param x b (arc x b f t))
    rw [(arc_axes x b f t).1,(arc_axes x b f t).2]
  filter_upwards [ht.eventually h.2.2.1,ht.eventually (eventually_eventually_nhds.mpr hi),
    h.2.2.2] with y hy hi' he hm
  refine ⟨hy,?_,hi'⟩
  have hh := he.mp hm
  rw [← axis_apply,← axis_apply] at hh
  exact sub_left_inj.mp (axes_ext b (arc_axes x b f (param x b y)).1
    ((arc_axes x b f (param x b y)).2.trans hh.symm))

theorem LocalArc.tangent {Ω : Set P} {y : P} {g : P → ℝ}
    (h : LocalArc (frontier Ω) x b f y) (hg : Defining Ω y g) :
    fderiv ℝ g y (velocity b (deriv f (param x b y))) = 0 := by
  have hd := arc_deriv x b h.smooth
  have ht := hd.continuousAt.tendsto.mono_right (show 𝓝 _ ≤ 𝓝 y by rw [h.atPoint])
  have hz : g ∘ arc x b f =ᶠ[𝓝 (param x b y)] fun _ => 0 := by
    filter_upwards [h.inside,ht.eventually (Defining.frontier_iff hg)] with t ha hh
    exact hh.mp ha
  have hs := hg.2.2.self_of_nhds.1
  rw [← h.atPoint] at hs
  have hh := ((hs.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt _ hd).unique
    ((hasDerivAt_const _ _).congr_of_eventuallyEq hz)
  rwa [h.atPoint] at hh

theorem dot_basis (b : Bool) (y : P) : inner ℝ (basisVec b) y = axisMap b y := by
  cases b <;> simp [basisVec,axisMap,PiLp.inner_apply,Fin.sum_univ_two]

theorem orthogonal_eq {y : P} {s : ℝ} (h : inner ℝ (velocity b s) y = 0) :
    y = axisMap (!b) y • (basisVec (!b) - s • basisVec b) := by
  rw [velocity,inner_add_left,real_inner_smul_left,dot_basis,dot_basis] at h
  apply axes_ext b
  · rw [map_smul,map_sub,map_smul]
    cases b <;> simp [axisMap,basisVec] at h ⊢ <;> linarith
  rw [map_smul,map_sub,map_smul]
  cases b <;> simp [axisMap,basisVec]

theorem orthogonal_ne {y : P} {s : ℝ} (h : inner ℝ (velocity b s) y = 0) (hy : y ≠ 0) :
    inner ℝ (basisVec (!b)) y ≠ 0 := by
  rw [dot_basis]
  exact fun e => hy (by rw [orthogonal_eq h,e,zero_smul])

theorem edge_ne_of_normals {z y : P} {s r : ℝ} {l : Bool}
    (h : inner ℝ (velocity b s) y = 0) (k : inner ℝ (velocity l r) z = 0)
    (hn : inner ℝ y z ≠ 0) : inner ℝ (velocity b s) (velocity l r) ≠ 0 := by
  intro e
  have hv : velocity l r ≠ 0 := by
    intro he
    have hh : axisMap l (velocity l r) = 1 := by cases l <;> simp [velocity,basisVec,axisMap]
    rw [he,map_zero] at hh
    exact zero_ne_one hh
  have hd := orthogonal_ne e hv
  rw [dot_basis] at hd
  rw [orthogonal_eq e,real_inner_smul_left] at k
  exact hn (by rw [orthogonal_eq h,real_inner_smul_left,(mul_eq_zero.mp k).resolve_left hd,mul_zero])

end MinkowskiBilliard.V3.Planar
