module

public import MinkowskiBilliardLean.V3.CubicPath
public import MinkowskiBilliardLean.V3.EquilateralArc

/-! An explicit nonzero cubic on the Hessian kernel. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff RealInnerProductSpace
namespace MinkowskiBilliard.V3.Triangle.Equilateral

theorem residual (t l : ℝ) (ht : 1+t ≠ 0)
    (hl : (l - Real.sqrt 3 * (1 + shift t - slide t))^2 =
      4 * (3 + 3 * slide t - 5 * shift t)) :
    (l - 3 * Real.sqrt 3) * ((2 * Real.sqrt 3 * (1 + shift t - slide t) -
      3 * Real.sqrt 3 - l) * (1+3*t^2)^2 / (1152 * (1+t))) = t^3 := by
  have hs : (l - 3 * Real.sqrt 3) * (2 * Real.sqrt 3 * (1 + shift t - slide t) -
      3 * Real.sqrt 3 - l) = 2 * shift t ^ 2 - 6 * shift t * slide t := by
    linear_combination -hl + shift_relation t +
      (2 - shift t + slide t)^2 * Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  rw [← mul_div_assoc,← mul_assoc,hs]
  unfold shift slide
  field_simp
  ring

theorem cubic_test {L : ℝ → ℝ} (hl : ContDiffAt ℝ ∞ L 0) (h0 : L 0 = 3 * Real.sqrt 3)
    (he : ∀ᶠ t in 𝓝 (0:ℝ), (L t - Real.sqrt 3 * (1 + shift t - slide t))^2 =
      4 * (3 + 3 * slide t - 5 * shift t)) :
    ¬ VanishThrough (fun t => L t - L 0) 0 3 := by
  intro hn
  let m := fun t => (2 * Real.sqrt 3 * (1 + shift t - slide t) - 3 * Real.sqrt 3 - L t) *
    (1+3*t^2)^2 / (1152 * (1+t))
  have hm : ContDiffAt ℝ ∞ m 0 := by
    have h₁ := shift_smooth.contDiffAt (x := 0)
    have h₂ := slide_smooth.contDiffAt (x := 0)
    unfold m
    fun_prop (disch := norm_num)
  have h : VanishThrough (fun t : ℝ => t^3) 0 3 := by
    apply (hn.bilinear_left (ContinuousLinearMap.mul ℝ ℝ) (hl.sub contDiffAt_const) hm).congr
    filter_upwards [he,lt_mem_nhds (show (-1:ℝ) < 0 by norm_num)] with t ht hs
    rw [h0]
    exact residual t (L t) (by change -1 < t at hs; linarith) ht
  have h3 : iteratedDeriv 3 (fun t : ℝ => t^3) 0 = 0 := by
    rw [iteratedDeriv_eq_iteratedFDeriv,h 3 le_rfl]
    rfl
  rw [iteratedDeriv_fun_pow_zero] at h3
  norm_num [Nat.factorial] at h3

variable {d : ℕ} {a b c : V d} {F : Gauge d} {Ω : Set (V d)}

theorem Frame.lift (h : Frame a b c) (ht : Ω = table a b c) (A : Wall Ω a) :
    ∃ X : ℝ → U d, ContDiffAt ℝ ∞ X 0 ∧ X 0 = 0 ∧
      fderiv ℝ A.pt 0 (fderiv ℝ X 0 1) = (8:ℝ) • (b-c) ∧
      A.pt ∘ X =ᶠ[𝓝 0] move a b c := by
  subst Ω
  let X := A.coord ∘ move a b c
  have hs : ContDiffAt ℝ ∞ X 0 := (A.proj.comp (move_smooth _ _ _)).contDiffAt
  have h0 : X 0 = 0 := by rw [show X 0 = A.coord (move a b c 0) from rfl,move_zero,A.zero]
  have he : A.pt ∘ X =ᶠ[𝓝 0] move a b c := by
    have hm : Tendsto (move a b c) (𝓝 0) (𝓝 a) :=
      (move_smooth a b c).continuous.continuousAt.tendsto.mono_right (by rw [move_zero])
    filter_upwards [hm.eventually A.right,h.on_table] with t h₁ h₂
    exact h₁ h₂
  refine ⟨X,hs,h0,?_,he⟩
  have ha : DifferentiableAt ℝ A.pt (X 0) := by
    rw [h0]
    exact A.smooth.self_of_nhds.1.differentiableAt (by simp)
  have hd := (ha.hasFDerivAt.comp_hasDerivAt 0 (hs.differentiableAt (by simp)).hasFDerivAt.hasDerivAt
    ).unique ((move_deriv a b c).congr_of_eventuallyEq he)
  rwa [h0] at hd

theorem Frame.fixed (h : Frame a b c) :
    closeVelocity a b ((8:ℝ) • (b-c)) ((8:ℝ) • (a-c)) = 0 := by
  simp only [closeVelocity,real_inner_smul_right,inner_sub_right,h.unit,h.next,h.bc,
    real_inner_comm c a,h.ca]
  rw [show c = -(a+b) from eq_neg_of_add_eq_zero_right h.sum]
  module

theorem Frame.cubic (h : Frame a b c) (hF : SmoothNorm F) (he : (F : V d → ℝ) = norm)
    (A : Wall (table a b c) a) (B : Wall (table a b c) b) (C : Wall (table a b c) c) :
    ¬ CubicZero (length F A B C) := by
  intro hz
  obtain ⟨X,hx,hx0,hx',hX⟩ := h.lift rfl A
  obtain ⟨Y,hy,hy0,hy',hY⟩ := h.swap.lift (table_swap a b c).symm B
  let γ : ℝ → Three d := fun t => (X t,Y t,0)
  have hγ : ContDiffAt ℝ ∞ γ 0 := hx.prodMk (hy.prodMk contDiffAt_const)
  have h0 : γ 0 = 0 := by simp [γ,hx0,hy0]
  have hk : second (length F A B C) (fderiv ℝ γ 0 1) = 0 := by
    have hd := (hx.differentiableAt (by simp)).hasFDerivAt.prodMk
      ((hy.differentiableAt (by simp)).hasFDerivAt.prodMk (hasFDerivAt_const (0 : U d) 0))
    rw [show fderiv ℝ γ 0 = _ from hd.fderiv]
    apply h.kernel A B C hF he (fderiv ℝ X 0 1) (fderiv ℝ Y 0 1) (0 : U d)
    rw [map_zero,hx',hy',h.fixed]
  have hb := h.rot.step he
  have hc := h.rot.rot.step he
  rw [table_rot] at hb
  rw [table_rot,table_rot] at hc
  have hl := length_smooth hF (h.step he) hb hc A B C
  have hs := length_stationary hF (table_positive a b c).1 (h.step he) hb hc A B C
  apply cubic_test (L := length F A B C ∘ γ)
    ((show ContDiffAt ℝ ∞ (length F A B C) (γ 0) by rw [h0]; exact hl).comp 0 hγ)
    _ _ (hz.path hl hs hγ h0 hk)
  · rw [comp_apply,h0]
    change F (B.pt 0 - A.pt 0) + F (C.pt 0 - B.pt 0) + F (A.pt 0 - C.pt 0) = _
    rw [A.base,B.base,C.base,he,h.edge,h.rot.edge,h.rot.rot.edge]
    ring
  filter_upwards [hX,hY,h.perimeter] with t ht ht' hp
  simp only [comp_apply] at ht ht'
  simp only [comp_apply,γ,length,C.base,he,ht,ht']
  exact hp

end MinkowskiBilliard.V3.Triangle.Equilateral
