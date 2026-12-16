module

public import MinkowskiBilliardLean.V3.PolarBall

/-! Stability of a smooth norm in a smooth finite-parameter family
of absolutely homogeneous functions. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff
namespace MinkowskiBilliard.V3

variable {d : ℕ} {f : V d → ℝ} {x : V d}

def Homogeneous (f : V d → ℝ) := ∀ (a : ℝ) x, f (a • x) = ‖a‖ * f x

def energy (f : V d → ℝ) (x : V d) := f x ^ 2 / 2

def PosHom (f : V d → ℝ) := ∀ (a : ℝ), 0 ≤ a → ∀ x, f (a • x) = a * f x

theorem Homogeneous.posHom (h : Homogeneous f) : PosHom f :=
  fun a ha x => by rw [h a,Real.norm_of_nonneg ha]

structure StrongGauge (f : V d → ℝ) : Prop where
  hom : PosHom f
  smooth : ∀ x, x ≠ 0 → ContDiffAt ℝ ∞ f x
  pos : ∀ x, x ≠ 0 → 0 < f x
  curved : ∀ x, x ≠ 0 → ∀ v, v ≠ 0 → 0 < hessianDiag (energy f) x v

namespace PosHom

variable (h : PosHom f) (hs : ∀ x, x ≠ 0 → ContDiffAt ℝ ∞ f x)
include h hs

theorem euler (hx : x ≠ 0) : fderiv ℝ f x x = f x := by
  have hd := (hs _ (show (1:ℝ) • x ≠ 0 by rwa [one_smul])).differentiableAt (by simp)
  have dh := hd.hasFDerivAt.comp_hasDerivAt (f := fun t : ℝ => t • x) (1:ℝ)
    ((hasDerivAt_id' (1:ℝ)).smul_const x)
  have he : (fun t : ℝ => f (t • x)) =ᶠ[𝓝 1] fun t => t * f x := by
    filter_upwards [lt_mem_nhds one_pos] with t ht
    rw [h t (le_of_lt ht)]
  simpa using dh.unique (((hasDerivAt_id' (1:ℝ)).mul_const (f x)).congr_of_eventuallyEq he)

theorem scaled_deriv (hx : x ≠ 0) {t : ℝ} (ht : 0 < t) :
    fderiv ℝ f (t • x) = fderiv ℝ f x := by
  have hd := (hs _ (smul_ne_zero ht.ne' hx)).differentiableAt (by simp)
  have hd' := (hs _ hx).differentiableAt (by simp)
  have dh := hd.hasFDerivAt.comp x ((hasFDerivAt_id (𝕜 := ℝ) x).const_smul t)
  have eq : (fun y => f (t • y)) =ᶠ[𝓝 x] t • f :=
    Eventually.of_forall fun y => by simp [h t ht.le]
  apply ContinuousLinearMap.ext
  intro u
  have he := DFunLike.congr_fun (dh.unique
    ((hd'.hasFDerivAt.const_smul t).congr_of_eventuallyEq eq)) u
  simpa [ht.ne'] using he

theorem scaled_energy (hx : x ≠ 0) {t : ℝ} (ht : 0 < t) (u : V d) :
    hessianDiag (energy f) (t • x) u = hessianDiag (energy f) x u := by
  have hd {y : V d} (hy : y ≠ 0) : DifferentiableAt ℝ (fderiv ℝ f) y :=
    ((hs y hy).fderiv_right (m := 1) (by simp)).differentiableAt one_ne_zero
  have dh := (hd (smul_ne_zero ht.ne' hx)).hasFDerivAt.comp x
    ((hasFDerivAt_id (𝕜 := ℝ) x).const_smul t)
  have he := dh.unique ((hd hx).hasFDerivAt.congr_of_eventuallyEq
    ((eventually_ne_nhds hx).mono fun _ hy => h.scaled_deriv hs hy ht))
  have eq : t * hessianDiag f (t • x) u = hessianDiag f x u := by
    have hh : fderiv ℝ (fderiv ℝ f) (t • x) (t • u) = fderiv ℝ (fderiv ℝ f) x u :=
      DFunLike.congr_fun he u
    rw [map_smul] at hh
    exact DFunLike.congr_fun hh u
  unfold energy
  rw [energy_hessian (hs _ (smul_ne_zero ht.ne' hx)),energy_hessian (hs _ hx),
    h.scaled_deriv hs hx ht,h t ht.le,← eq]
  ring

theorem convex_hessian (hx : x ≠ 0) (hp : 0 < f x)
    (hc : ∀ v : V d, v ≠ 0 → 0 < hessianDiag (energy f) x v) (v : V d) :
    0 ≤ hessianDiag f x v := by
  have hd : DifferentiableAt ℝ (fderiv ℝ f) x :=
    ((hs _ hx).fderiv_right (m := 1) (by simp)).differentiableAt one_ne_zero
  have hr : fderiv ℝ (fderiv ℝ f) x x = 0 := by
    have he : (fun t : ℝ => fderiv ℝ f (t • x)) =ᶠ[𝓝 1] fun _ => fderiv ℝ f x :=
      (lt_mem_nhds one_pos : ∀ᶠ t : ℝ in 𝓝 1, 0 < t).mono fun _ ht => h.scaled_deriv hs hx ht
    have hh := (show DifferentiableAt ℝ (fderiv ℝ f) ((1:ℝ) • x) by rwa [one_smul]).hasFDerivAt
    simpa using (hh.comp_hasDerivAt (f := fun t : ℝ => t • x) (1:ℝ)
      ((hasDerivAt_id' (1:ℝ)).smul_const x)).unique ((hasDerivAt_const _ _).congr_of_eventuallyEq he)
  have hl : fderiv ℝ (fderiv ℝ f) x v x = 0 := by
    have he : (fun y => fderiv ℝ f y y) =ᶠ[𝓝 x] f :=
      (eventually_ne_nhds hx).mono fun _ hy => h.euler hs hy
    have hh := hd.hasFDerivAt.clm_apply (hasFDerivAt_id x)
    have eq := DFunLike.congr_fun (hh.unique
      (((hs _ hx).differentiableAt (by simp)).hasFDerivAt.congr_of_eventuallyEq he)) v
    exact add_left_cancel (eq.trans (add_zero _).symm)
  let u := v - (fderiv ℝ f x v / f x) • x
  have ht : fderiv ℝ f x u = 0 := by simp [u,h.euler hs hx,div_mul_cancel₀ _ hp.ne']
  have he : 0 ≤ hessianDiag (energy f) x u := by
    by_cases hu : u = 0
    · simp [hu,hessianDiag]
    exact (hc u hu).le
  unfold energy at he
  rw [energy_hessian (hs _ hx),ht,zero_pow (by decide : 2 ≠ 0),zero_add] at he
  have hu := nonneg_of_mul_nonneg_right he hp
  simpa [u,hessianDiag,map_sub,map_smul,hr,hl] using hu

end PosHom


theorem strong_of_sphere (hh : PosHom f) (hs : ∀ x, x ≠ 0 → ContDiffAt ℝ ∞ f x)
    (hp : ∀ x ∈ Metric.sphere (0:V d) 1, 0 < f x ∧
      ∀ v ∈ Metric.sphere (0:V d) 1, 0 < hessianDiag (energy f) x v) :
    StrongGauge f := by
  have unit (y : V d) (hy : y ≠ 0) : ‖y‖⁻¹ • y ∈ Metric.sphere (0:V d) 1 := by
    simp [norm_smul,norm_ne_zero_iff.mpr hy]
  have pos (y : V d) (hy : y ≠ 0) : 0 < f y := by
    have h := (hp _ (unit y hy)).1
    rw [hh _ (by positivity)] at h
    exact pos_of_mul_pos_right h (by positivity)
  have curv (y : V d) (hy : y ≠ 0) (v : V d) (hv : v ≠ 0) :
      0 < hessianDiag (energy f) y v := by
    have h := (hp _ (unit y hy)).2 _ (unit v hv)
    rw [hh.scaled_energy hs hy (inv_pos.mpr (norm_pos_iff.mpr hy))] at h
    unfold hessianDiag at h
    rw [map_smul,map_smul,smul_apply,smul_eq_mul,smul_eq_mul] at h
    exact pos_of_mul_pos_right (pos_of_mul_pos_right h (by positivity)) (by positivity)
  exact ⟨hh,hs,pos,curv⟩

theorem StrongGauge.norm (h : StrongGauge f) (hh : Homogeneous f) :
    ∃ F : Gauge d, SmoothNorm F ∧ (F : V d → ℝ) = f := by
  obtain ⟨ph,hs,pos,curv⟩ := h
  let F := Seminorm.of f (triangle_of_curvature hh fun y hy =>
    ⟨pos y hy,hs y hy,ph.convex_hessian hs hy (pos y hy) (curv y hy)⟩) hh
  refine ⟨F,⟨fun y => ⟨fun hz => ?_,fun he => he ▸ map_zero F⟩,map_neg_eq_map F,
    fun y hy => ⟨hs y hy,curv y hy⟩⟩,rfl⟩
  exact Classical.byContradiction fun hn => (pos y hn).ne' hz

open Circular

theorem stable_gauge {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G : E → V d → ℝ} (hF : StrongGauge (G 0))
    (hh : ∀ p, PosHom (G p))
    (hs : ∀ p x, x ≠ 0 → ContDiffAt ℝ ∞ (uncurry G) (p,x)) :
    ∀ᶠ p in 𝓝 0, StrongGauge (G p) := by
  let K := Metric.sphere (0:V d) 1
  let R := fun z : (E × V d) × V d =>
    0 < hessianDiag (energy (G z.1.1)) z.1.2 z.2
  have he (x : V d) (hx : x ∈ K) : x ≠ 0 := fun h => by simp [K,h] at hx
  have ha (x : V d) (hx : x ∈ K) (v : V d) (hv : v ∈ K) :
      ∀ᶠ z in 𝓝 (((0:E),x),v), R z := by
    have hE : ContDiffAt ℝ ∞ (uncurry (fun p => energy (G p))) (0,x) :=
      ((hs _ _ (he x hx)).pow 2).div_const 2
    have hD := partial_smooth (h := fun p => fderiv ℝ (energy (G p))) (z := ((0:E),x))
      (partial_smooth hE)
    have hc := ((hD.continuousAt.comp (f := Prod.fst) (continuousAt_fst
      (p := (((0:E),x),v)))).clm_apply continuousAt_snd).clm_apply continuousAt_snd
    have hp : 0 < hessianDiag (energy (G 0)) x v := by
      exact hF.curved x (he x hx) v (he v hv)
    exact hc.eventually (lt_mem_nhds hp)
  have hu := compact_uniform (a := (0:E))
    (R := fun z : E × V d => 0 < G z.1 z.2 ∧ ∀ v ∈ K, R (z,v))
    (isCompact_sphere (0:V d) 1) (fun x hx =>
      ((hs 0 x (he x hx)).continuousAt.eventually (lt_mem_nhds
        (show 0 < G 0 x from hF.pos x (he x hx)))).and
          (compact_uniform (R := R) (isCompact_sphere (0:V d) 1) (ha x hx)))
  exact hu.mono fun p hp => strong_of_sphere (hh p) (fun _ h => slice_diff (hs p _ h)) hp

theorem stable_norm {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G : E → V d → ℝ} {F : Gauge d} (hF : SmoothNorm F)
    (h0 : G 0 = (F : V d → ℝ)) (hh : ∀ p, Homogeneous (G p))
    (hs : ∀ p x, x ≠ 0 → ContDiffAt ℝ ∞ (uncurry G) (p,x)) :
    ∀ᶠ p in 𝓝 0, ∃ H : Gauge d, SmoothNorm H ∧ (H : V d → ℝ) = G p := by
  have hg : StrongGauge (G 0) := by
    refine ⟨(hh 0).posHom,fun _ h => slice_diff (hs _ _ h),?_,?_⟩
    · rw [h0]; exact fun _ h => hF.pos h
    rw [h0]; exact fun _ h => (hF.2.2 _ h).2
  exact (stable_gauge hg (fun p => (hh p).posHom) hs).mono fun p h => h.norm (hh p)

end MinkowskiBilliard.V3
