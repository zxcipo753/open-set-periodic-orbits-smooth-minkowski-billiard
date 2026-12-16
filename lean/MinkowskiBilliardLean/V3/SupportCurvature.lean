module

public import MinkowskiBilliardLean.V3.CenteredSupport

/-! Local inversion of the scaled Gauss map and strict curvature of support. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff
namespace MinkowskiBilliard.V3.Polar

variable {d : ℕ} {Ω : Set (V d)} {o x v : V d} {g : V d → ℝ}
  {A : V d ≃L[ℝ] V d} {t : ℝ}

set_option maxHeartbeats 800000 in
theorem normal_inverse (hg : Defining Ω x g)
    (hp : ∀ u, u ≠ 0 → fderiv ℝ g x u = 0 → 0 < hessianDiag g x u)
    (ht : 0 < t) (he : pull A v = t • fderiv ℝ g x) :
    ∃ (X : V d → V d) (T : V d → ℝ), X v = x ∧ T v = t ∧
      ∀ᶠ y in 𝓝 v, ContDiffAt ℝ ∞ X y ∧ ContDiffAt ℝ ∞ T y ∧
        g (X y) = 0 ∧ pull A y = T y • fderiv ℝ g (X y) := by
  let D := fderiv ℝ g
  let E := V d × ℝ
  let Φ := fun p : E => ((t+p.2) • D (x+p.1) - pull A v, g (x+p.1))
  have hz : Φ 0 = 0 := by simp [Φ,D,he,hg.1]
  have ha : ∀ᶠ p in 𝓝 (0:E), ContDiffAt ℝ ∞ g (x+p.1) := by
    have hc : Tendsto (fun p : E => x+p.1) (𝓝 0) (𝓝 x) := by
      exact ((show Continuous (fun p : E => x+p.1) by fun_prop).tendsto 0).mono_right (by simp)
    exact hc.eventually (hg.2.2.mono fun _ h => h.1)
  have hs : ∀ᶠ p in 𝓝 (0:E), ContDiffAt ℝ ∞ Φ p := by
    filter_upwards [ha] with p h
    have hd : ContDiffAt ℝ ∞ D (x+p.1) := h.fderiv_right (by simp)
    have hc : ContDiffAt ℝ ∞ (fun p : E => x+p.1) p := contDiffAt_const.add contDiffAt_fst
    exact (((contDiffAt_const.add contDiffAt_snd).smul (hd.comp p hc)).sub
      contDiffAt_const).prodMk (h.comp p hc)
  have hi (p : E) (h : fderiv ℝ Φ 0 p = 0) : p = 0 := by
    have hx := (hasFDerivAt_fst (𝕜 := ℝ) (p := (0:E))).const_add x
    have hg' := hg.2.2.self_of_nhds.1
    have hd : ContDiffAt ℝ ∞ D x := hg'.fderiv_right (by simp)
    have hd' := (hd.differentiableAt (by simp)).hasFDerivAt
    have dg := (hg'.differentiableAt (by simp)).hasFDerivAt
    have eq : x = x + (0:E).1 := by simp
    rw [eq] at hd' dg
    have hφ := ((((hasFDerivAt_snd (𝕜 := ℝ) (p := (0:E))).const_add t).smul
      (hd'.comp (f := fun p : E => x+p.1) (0:E) hx)).sub_const (pull A v)).prodMk (dg.comp (f := fun p : E => x+p.1) (0:E) hx)
    have hval : fderiv ℝ Φ 0 p =
        (t • fderiv ℝ D x p.1 + p.2 • D x,D x p.1) := by
      rw [show fderiv ℝ Φ 0 = _ from hφ.fderiv]
      simp [D]
      exact ⟨rfl,rfl⟩
    rw [hval] at h
    have h1 : t • fderiv ℝ D x p.1 + p.2 • D x = 0 := congrArg Prod.fst h
    have h2 : D x p.1 = 0 := congrArg Prod.snd h
    have hu : p.1 = 0 := by
      by_contra hn
      have hh := DFunLike.congr_fun h1 p.1
      rw [add_apply,smul_apply,smul_apply,h2,smul_zero,add_zero,smul_eq_mul] at hh
      exact (mul_pos ht (hp _ hn h2)).ne' hh
    rw [hu,map_zero,smul_zero,zero_add] at h1
    exact Prod.ext hu ((smul_eq_zero.mp h1).resolve_right hg.2.1)
  obtain ⟨ψ,hψ,-,hr⟩ := Caps.inverse_germ hz hs
    (by rw [Module.finrank_prod,Module.finrank_prod,Caps.dual_dim]) hi
  let R := fun y => (pull A y - pull A v,(0:ℝ))
  have hr0 : R v = 0 := Prod.ext (sub_self _) rfl
  have hR : ContDiff ℝ ∞ R := ((pull A).contDiff.sub contDiff_const).prodMk contDiff_const
  refine ⟨fun y => x + (ψ (R y)).1, fun y => t + (ψ (R y)).2,
    by simp [hr0,hψ],by simp [hr0,hψ],?_⟩
  filter_upwards [(hR.continuous.tendsto v |>.mono_right (by rw [hr0])).eventually hr] with y hy
  have hsm := hy.1.comp y hR.contDiffAt
  exact ⟨contDiffAt_const.add hsm.fst,contDiffAt_const.add hsm.snd,
    congrArg Prod.snd hy.2,sub_left_inj.mp (congrArg Prod.fst hy.2).symm⟩


set_option maxHeartbeats 800000 in
theorem height_curved_of_mem (hΩ : Domain Ω) (hp : Positive Ω) (ho : o ∈ Ω)
    (hv : v ≠ 0) :
    ContDiffAt ℝ ∞ (height Ω o A) v ∧ ∀ w : V d, w ≠ 0 →
      0 < hessianDiag (fun y => (height Ω o A y)^2/2) v w := by
  obtain ⟨x,hx,hm⟩ := max_exists hΩ (pull A v)
  have hl : pull A v ≠ 0 := (map_ne_zero_iff _ (pull A).injective).mpr hv
  have hfr := max_frontier hl hx hm
  obtain ⟨g,hg,hc⟩ := hp x hfr
  obtain ⟨t,ht,he⟩ := max_normal hg hl hm
  obtain ⟨X,T,hx0,ht0,hn⟩ := normal_inverse hg hc ht he
  obtain ⟨hs,hs',-, -⟩ := hn.self_of_nhds
  have hr : ∀ᶠ y in 𝓝 v, X y ∈ closure Ω ∧ height Ω o A y = pull A y (X y-o) := by
    have hxc : Tendsto X (𝓝 v) (𝓝 x) := hs.continuousAt.tendsto.mono_right (by rw [hx0])
    filter_upwards [hn,hxc.eventually hg.near_zero,hxc.eventually (Defining.frontier_iff hg),
      hs'.continuousAt.eventually (lt_mem_nhds (show 0 < T v by rwa [ht0]))] with y hy hz hf hty
    have hxy := hf.mpr hy.2.2.1
    exact ⟨hxy.1,height_eq hΩ hxy.1 (normal_max hΩ hxy (hz hy.2.2.1) hty hy.2.2.2)⟩
  have hd : ∀ᶠ y in 𝓝 v, ContDiffAt ℝ ∞ (height Ω o A) y := by
    filter_upwards [hn,eventually_eventually_nhds.mpr hr] with y hy hh
    exact ((pull A).contDiff.contDiffAt.clm_apply (hy.1.sub contDiffAt_const)).congr_of_eventuallyEq
      (hh.mono fun _ h => h.2)
  have dh : fderiv ℝ (height Ω o A) =ᶠ[𝓝 v] fun y => innerSL ℝ (A (X y-o)) := by
    filter_upwards [hd,hr] with y hy h
    exact height_deriv hΩ h.1 h.2 (hy.differentiableAt (by simp))
  refine ⟨hd.self_of_nhds,fun w hw => ?_⟩
  let u := fderiv ℝ X v w
  have dX := (hs.differentiableAt (by simp)).hasFDerivAt
  have dT := (hs'.differentiableAt (by simp)).hasFDerivAt
  have hg' : ContDiffAt ℝ ∞ g (X v) := hx0.symm ▸ hg.2.2.self_of_nhds.1
  have hgD : ContDiffAt ℝ ∞ (fderiv ℝ g) (X v) := hg'.fderiv_right (by simp)
  have htan : fderiv ℝ g x u = 0 := by
    have hh := ((hg'.differentiableAt (by simp)).hasFDerivAt.comp v dX).congr_of_eventuallyEq
      (show (fun _ => (0:ℝ)) =ᶠ[𝓝 v] g ∘ X from hn.mono fun _ h => h.2.2.1.symm)
    rw [← hx0]
    exact DFunLike.congr_fun (hh.unique (hasFDerivAt_const _ _)) w
  have de : pull A w = t • fderiv ℝ (fderiv ℝ g) x u + fderiv ℝ T v w • fderiv ℝ g x := by
    have hh := (dT.smul ((hgD.differentiableAt (by simp)).hasFDerivAt.comp v dX)
      ).congr_of_eventuallyEq (show ⇑(pull A) =ᶠ[𝓝 v] _ from hn.mono fun _ h => h.2.2.2)
    have h := DFunLike.congr_fun ((pull A).hasFDerivAt.unique hh) w
    simp only [ht0,hx0,comp_apply,ContinuousLinearMap.comp_apply,
      add_apply,smul_apply,ContinuousLinearMap.smulRight_apply] at h
    exact h
  have hh : hessianDiag (height Ω o A) v w = t * hessianDiag g x u := by
    have hd' := ((innerSL ℝ (E := V d)).hasFDerivAt.comp v
      (A.hasFDerivAt.comp v (dX.sub_const o))).congr_of_eventuallyEq dh
    have hh' : hessianDiag (height Ω o A) v w = pull A w u := by
      unfold hessianDiag
      rw [hd'.fderiv]
      exact real_inner_comm w (A u)
    rw [hh',de,add_apply,smul_apply,smul_apply,htan,smul_zero,add_zero]
    rfl
  rw [energy_hessian hd.self_of_nhds,hh]
  have hpos : 0 < height Ω o A v := height_pos_of_mem hΩ ho hv
  by_cases hu : u = 0
  · rw [hu,map_zero,smul_zero,zero_add] at de
    have hw' : pull A w ≠ 0 := (map_ne_zero_iff _ (pull A).injective).mpr hw
    have htw : fderiv ℝ T v w ≠ 0 := fun h => hw' (by rw [de,h,zero_smul])
    have hgx : fderiv ℝ g x (x-o) ≠ 0 := by
      rw [height_eq hΩ hx hm,he,smul_apply,smul_eq_mul] at hpos
      exact (pos_of_mul_pos_right hpos ht.le).ne'
    rw [dh.eq_of_nhds,hx0,innerSL_apply_apply,real_inner_comm,← pull_apply,de,smul_apply,
      smul_eq_mul,hu,show hessianDiag g x 0 = 0 by simp [hessianDiag],mul_zero,mul_zero,add_zero]
    exact sq_pos_of_ne_zero (mul_ne_zero htw hgx)
  exact add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos hpos (mul_pos ht (hc _ hu htan)))

theorem height_curved (hΩ : Domain Ω) (hp : Positive Ω) (ho : SymmetricAt Ω o)
    (hv : v ≠ 0) :
    ContDiffAt ℝ ∞ (height Ω o A) v ∧ ∀ w : V d, w ≠ 0 →
      0 < hessianDiag (fun y => (height Ω o A y)^2/2) v w :=
  height_curved_of_mem hΩ hp (center_mem hΩ ho) hv

theorem smooth_support (hΩ : Domain Ω) (hp : Positive Ω) (ho : SymmetricAt Ω o)
    (A : V d ≃L[ℝ] V d) :
    ∃ G : Gauge d, (G : V d → ℝ) = support ((fun x => A (x-o)) '' Ω) ∧ SmoothNorm G := by
  obtain ⟨G,hG⟩ := height_gauge hΩ ho A
  refine ⟨G,hG,fun x => ⟨fun h => ?_,fun he => he ▸ map_zero G⟩,map_neg_eq_map G,?_⟩
  · by_contra hn
    exact (height_pos (A := A) hΩ ho hn).ne' (hG ▸ h)
  intro v hv
  rw [hG]
  exact height_curved hΩ hp ho hv

end MinkowskiBilliard.V3.Polar
