module

public import MinkowskiBilliardLean.V3.CriticalFibers

/-! Reparametrizing a regular curve in the affine coordinates of its normalized graph. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff
namespace MinkowskiBilliard.V3.Planar.Projective

variable {X : ℝ → P} {L M : P →L[ℝ] ℝ} {g : ℝ → ℝ} {a : ℝ}

theorem coordinate_deriv (L : P →L[ℝ] ℝ) (o : P) (h : ContDiffAt ℝ ∞ X a) :
    HasDerivAt (xy L o X) (L (deriv X a)) a :=
  L.hasFDerivAt.comp_hasDerivAt a ((h.differentiableAt (by simp)).hasDerivAt.sub_const o)

theorem normalize_parameter (hi : ∀ v, L v = 0 → M v = 0 → v = 0)
    (hg' : ∀ᶠ t in 𝓝 0, ContDiffAt ℝ ∞ g t)
    (hx : ∀ᶠ t in 𝓝 a, ContDiffAt ℝ ∞ X t ∧ deriv X t ≠ 0)
    (he : ∀ᶠ t in 𝓝 a, M (X t - X a) = g (L (X t - X a))) :
    ∃ τ : ℝ → ℝ, τ 0 = a ∧ ContDiffAt ℝ ∞ τ 0 ∧
      ∀ᶠ t in 𝓝 0, L (X (τ t) - X a) = t ∧ M (X (τ t) - X a) = g t ∧
        M (deriv X (τ t)) = deriv g t * L (deriv X (τ t)) := by
  let x := xy L (X a) X
  have h0 : x a = 0 := by simp [x,xy]
  have hs : ∀ᶠ t in 𝓝 a, ContDiffAt ℝ ∞ x t := hx.mono fun _ h =>
    L.contDiff.contDiffAt.comp _ (h.1.sub contDiffAt_const)
  have ht : Tendsto x (𝓝 a) (𝓝 0) :=
    hs.self_of_nhds.continuousAt.tendsto.mono_right (by rw [h0])
  have hd : ∀ᶠ t in 𝓝 a, M (deriv X t) = deriv g (x t) * L (deriv X t) := by
    filter_upwards [hx,ht.eventually hg',eventually_eventually_nhds.mpr he] with t h h' h''
    exact (coordinate_deriv M (X a) h.1).unique
      (((h'.differentiableAt (by simp)).hasDerivAt.comp t
        (coordinate_deriv L (X a) h.1)).congr_of_eventuallyEq h'')
  have hn : deriv x a ≠ 0 := by
    rw [show deriv x a = _ from (coordinate_deriv L (X a) hx.self_of_nhds.1).deriv]
    intro h
    exact hx.self_of_nhds.2 (hi _ h (by rw [hd.self_of_nhds,h,mul_zero]))
  have hstrict := hs.self_of_nhds.hasStrictDerivAt (by simp)
  let τ := hstrict.localInverse x (deriv x a) a hn
  have hτ : τ 0 = a := by rw [← h0]; exact (hstrict.eventually_left_inverse hn).self_of_nhds
  have hτs : ContDiffAt ℝ ∞ τ 0 := by
    rw [← h0]
    exact hs.self_of_nhds.to_localInverse
      ((hs.self_of_nhds.differentiableAt (by simp)).hasDerivAt.hasFDerivAt_equiv hn) (by simp)
  have hτt := hτs.continuousAt.tendsto.mono_right (show 𝓝 (τ 0) ≤ 𝓝 a by rw [hτ])
  have hr : ∀ᶠ t in 𝓝 0, x (τ t) = t := by
    rw [← h0]; exact hstrict.eventually_right_inverse hn
  refine ⟨τ,hτ,hτs,?_⟩
  filter_upwards [hr,hτt.eventually hd,hτt.eventually he] with t h h' h''
  exact ⟨h,h''.trans (congrArg g h),h'.trans (by rw [h])⟩

theorem expand_form (hi : ∀ v, L v = 0 → M v = 0 → v = 0) (q : P) :
    ∃ r u : ℝ, ∀ v, inner ℝ q v = r * L v + u * M v := by
  let T := L.prod M
  have h : T.IsInvertible := Caps.invertible _ (by simp [P,V,Module.finrank_prod])
    (fun v hv => hi v (congrArg Prod.fst hv) (congrArg Prod.snd hv))
  obtain ⟨e,he⟩ := h
  refine ⟨inner ℝ q (e.symm (1,0)),inner ℝ q (e.symm (0,1)),fun v => ?_⟩
  have hv : L v • e.symm (1,0) + M v • e.symm (0,1) = v := by
    rw [← map_smul,← map_smul,← map_add,show L v • ((1,0) : Plane) + M v • ((0,1) : Plane)
      = e v from by rw [← ContinuousLinearEquiv.coe_coe,he]; ext <;> simp [T]]
    exact e.symm_apply_apply v
  conv_lhs => rw [← hv]
  rw [inner_add_right,inner_smul_right,inner_smul_right]
  ring

theorem tangent_multiple {n : P →L[ℝ] ℝ} {t u : P} (hn : n ≠ 0)
    (ht : t ≠ 0) (he : n t = 0) (hu : n u = 0) : ∃ k : ℝ, k • t = u := by
  have h : n.toLinearMap.ker ≠ ⊤ := fun h => hn
    (ContinuousLinearMap.ext fun x => DFunLike.congr_fun (LinearMap.ker_eq_top.mp h) x)
  have hd := Submodule.finrank_lt h
  rw [finrank_euclideanSpace_fin] at hd
  have heq := Submodule.eq_of_le_of_finrank_le
    ((Submodule.span_singleton_le_iff_mem t n.toLinearMap.ker).mpr he)
    (by rw [finrank_span_singleton ht]; omega)
  exact Submodule.mem_span_singleton.mp (heq.symm ▸ (show u ∈ n.toLinearMap.ker from hu))

end MinkowskiBilliard.V3.Planar.Projective
