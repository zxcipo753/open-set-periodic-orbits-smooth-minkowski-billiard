module

public import MinkowskiBilliardLean.V3.EdgeIntegral

@[expose] public section
noncomputable section
open Set Filter Topology Function Real
open scoped ContDiff RealInnerProductSpace
namespace MinkowskiBilliard.V3.Triangle.Regular.Edge

open Tilt

structure Data where
  f : ℕ → Gauge 2
  good : ∀ i, SmoothNorm (f i)
  eps : ℕ → ℝ
  small : Tendsto eps along (𝓝 0)
  near : ∀ i, Circular.Close 4 (eps i) (f i)
  G : Gauge 2
  smooth : SmoothNorm G
  round : (G : Plane → ℝ) = Norm.norm
  e : ℕ → Plane
  e0 : Plane
  unit : ∀ i, ‖e i‖ = 1
  base : ‖e0‖ = 1
  frame : Tendsto e along (𝓝 e0)

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
def Scales (f : Plane → F) (k : ℕ) : Prop :=
  ∀ ⦃x : Plane⦄, x ≠ 0 → ∀ ⦃t : ℝ⦄, 0 < t → f x = t^k • f (t • x)

theorem Scales.step {f : Plane → F} {k : ℕ} (h : Scales f k)
    (hd : ∀ x, x ≠ 0 → DifferentiableAt ℝ f x) :
    Scales (fderiv ℝ f) (k+1) := by
  intro x hx t ht
  have he : f =ᶠ[𝓝 x] fun y => t^k • f (t • y) :=
    (eventually_ne_nhds hx).mono fun _ hy => h hy ht
  have hh := (((hd _ (smul_ne_zero ht.ne' hx)).hasFDerivAt.comp
    (f := fun y => t • y) x ((hasFDerivAt_id x).const_smul t)).const_smul (t^k))
  ext u
  rw [(hh.congr_of_eventuallyEq he).fderiv,pow_succ,mul_smul]
  change t^k • fderiv ℝ f (t • x) (t • u) = _
  rw [map_smul];rfl

set_option synthInstance.maxSize 131072
set_option maxHeartbeats 2400000

abbrev nc (A B : Type) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : NormedAddCommGroup (A →L[ℝ] B) := inferInstance
abbrev ns (A B : Type) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : NormedSpace ℝ (A →L[ℝ] B) := inferInstance
@[reducible] local instance : NormedAddCommGroup (Mat 2) := nc Plane Co
@[reducible] local instance : NormedSpace ℝ (Mat 2) := ns Plane Co

abbrev Tri := Plane →L[ℝ] Mat 2
@[reducible] local instance : NormedAddCommGroup Tri := nc Plane (Mat 2)
@[reducible] local instance : NormedSpace ℝ Tri := ns Plane (Mat 2)
abbrev Quad := Plane →L[ℝ] Tri
@[reducible] local instance : NormedAddCommGroup Quad := nc Plane Tri
@[reducible] local instance : NormedSpace ℝ Quad := ns Plane Tri
def H3 (f : Gauge 2) : Plane → Tri := fderiv ℝ (H f)
def H4 (f : Gauge 2) : Plane → Quad := fderiv ℝ (H3 f)
theorem smoothH3 {f : Gauge 2} (hf : SmoothNorm f) {x : Plane} (hx : x ≠ 0) :
    ContDiffAt ℝ ∞ (H3 f) x := (H_smooth hf hx).fderiv_right (by simp)

theorem scaleH {f : Gauge 2} (hf : SmoothNorm f) : Scales (H f) 1 :=
  fun _ hx _ ht => by rw [pow_one];exact H_scale hf hx ht

theorem scaleH3 {f : Gauge 2} (hf : SmoothNorm f) : Scales (H3 f) 2 :=
  (scaleH hf).step fun _ hx => (H_smooth hf hx).differentiableAt (by simp)

theorem scaleH4 {f : Gauge 2} (hf : SmoothNorm f) : Scales (H4 f) 3 :=
  (scaleH3 hf).step fun _ hx => (smoothH3 hf hx).differentiableAt (by simp)

theorem scaleP {f : Gauge 2} (hf : SmoothNorm f) : Scales (momentum f) 0 :=
  fun _ hx _ ht => by rw [pow_zero,one_smul];exact (hf.homogeneous hx ht).symm

namespace Data
variable (d : Data) {x : Plane}
theorem limit (hx : x ≠ 0) {f : Gauge 2 → Plane → F} {k : ℕ}
    (hs : ∀ {g}, SmoothNorm g → Scales (f g) k)
    (hc : ContinuousAt (f d.G) x)
    (he : ∀ i y, ‖y‖ = 1 → dist (f (d.f i) y) (f d.G y) ≤ d.eps i) :
    Lim (fun i => f (d.f i)) (f d.G) x := by
  have ht : Tendsto (fun p : ℕ × Plane => ‖p.2‖⁻¹ ^ k * d.eps p.1) (At x) (𝓝 0) := by
    simpa [At] using (((tendsto_snd (f := along) (g := 𝓝 x)).norm.inv₀
      (norm_ne_zero_iff.mpr hx)).pow k).mul (d.small.comp tendsto_fst)
  apply tendsto_of_tendsto_of_dist (hc.tendsto.comp tendsto_snd)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (Eventually.of_forall fun _ => dist_nonneg)
  filter_upwards [(tendsto_snd (f := along)).eventually (eventually_ne_nhds hx)] with p hp
  have hu := norm_pos_iff.mpr hp
  have hv := inv_pos.mpr hu
  have hh := he p.1 (‖p.2‖⁻¹ • p.2) (by rw [norm_smul,Real.norm_of_nonneg hv.le,inv_mul_cancel₀ hu.ne'])
  simp only [comp_apply]
  rw [hs d.smooth hp hv,hs (d.good p.1) hp hv,dist_comm,dist_eq_norm,← smul_sub,norm_smul,
    Real.norm_of_nonneg (pow_nonneg hv.le _),← dist_eq_norm]
  exact mul_le_mul_of_nonneg_left hh (pow_nonneg hv.le _)

theorem lh (hx : x ≠ 0) : Lim (fun i => H (d.f i)) (H d.G) x :=
  d.limit hx scaleH (H_smooth d.smooth hx).continuousAt
    fun i _ h => by rw [dist_eq_norm]; exact (unit_error d.round (by decide) (d.near i) h).2

theorem l3 (hx : x ≠ 0) : Lim (fun i => H3 (d.f i)) (H3 d.G) x := by
  apply d.limit hx scaleH3 (smoothH3 d.smooth hx).continuousAt
  intro i y hy
  have h := d.near i y (by simpa using hy) 3 (by decide)
  rw [← d.round,jet_distance,jet_distance,jet_distance,jet_zero] at h
  exact h.le

theorem l4 (hx : x ≠ 0) : Lim (fun i => H4 (d.f i)) (H4 d.G) x := by
  apply d.limit hx scaleH4 ((smoothH3 d.smooth hx).continuousAt_fderiv (by simp))
  intro i y hy
  have h := d.near i y (by simpa using hy) 4 le_rfl
  rw [← d.round,jet_distance,jet_distance,jet_distance,jet_distance,jet_zero] at h
  exact h.le

theorem lp (hx : x ≠ 0) : Lim (fun i => momentum (d.f i)) (momentum d.G) x :=
  d.limit hx scaleP (d.smooth.momentum_diff hx).continuousAt
    fun i _ h => by rw [dist_eq_norm]; exact (unit_error d.round (by decide) (d.near i) h).1

theorem one {f : Gauge 2 → Plane → F} (hx : x ≠ 0)
    (hd : ∀ {g}, SmoothNorm g → ∀ {y}, y ≠ 0 → DifferentiableAt ℝ (f g) y)
    (a : Lim (fun i => f (d.f i)) (f d.G) x)
    (b : Lim (fun i => fderiv ℝ (f (d.f i))) (fderiv ℝ (f d.G)) x) :
    One (fun i => f (d.f i)) (f d.G) x := by
  refine ⟨?_,hd d.smooth hx,(eventually_ne_nhds hx).mono fun _ h => hd d.smooth h,a,b⟩
  filter_upwards [(tendsto_snd (f := along)).eventually (eventually_ne_nhds hx)] with p hp
  exact hd (d.good _) hp

theorem Hess (hx : x ≠ 0) : TwoD (fun i => H (d.f i)) (H d.G) x :=
  ⟨d.one (f := H) hx (fun h _ hu => (H_smooth h hu).differentiableAt (by simp)) (d.lh hx) (d.l3 hx),
   d.one (f := H3) hx (fun h _ hu => (smoothH3 h hu).differentiableAt (by simp)) (d.l3 hx) (d.l4 hx)⟩

theorem mom (hx : x ≠ 0) : TwoD (fun i => momentum (d.f i)) (momentum d.G) x :=
  ⟨d.one (f := momentum) hx (fun h _ hu => h.momentum_diff hu) (d.lp hx) (d.lh hx),
   (d.Hess hx).toOne⟩
end Data

end MinkowskiBilliard.V3.Triangle.Regular.Edge
