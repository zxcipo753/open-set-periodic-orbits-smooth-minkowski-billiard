module

public import MinkowskiBilliardLean.V3.SecondVariation
public import MinkowskiBilliardLean.V3.EquilateralOrbit

/-! Edge and boundary contributions to the equilateral second variation. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff RealInnerProductSpace
namespace MinkowskiBilliard.V3.Triangle.Equilateral

variable {d : ℕ} {a b c : V d} {F : Gauge d}

theorem edge_form (hF : SmoothNorm F) (he : (F : V d → ℝ) = norm)
    {x : V d} (hx : ‖x‖ = Real.sqrt 3) (u v w : V d) :
    Real.sqrt 3 * edgeForm F x u v w =
      ⟪x,w⟫ + ⟪u,v⟫ - ⟪x,u⟫ * ⟪x,v⟫ / 3 := by
  have hn : x ≠ 0 := norm_ne_zero_iff.mp (by rw [hx]; positivity)
  have hh : (fun y => F y * momentum F y v) =ᶠ[𝓝 x] fun y => ⟪v,y⟫ := by
    filter_upwards [eventually_ne_nhds hn] with y hy
    rw [he,momentum_norm he hy,real_inner_comm]
  have hd := (hF.diff hn).hasFDerivAt.mul ((hF.momentum_diff hn).hasFDerivAt.clm_apply
    (hasFDerivAt_const v x))
  have h := DFunLike.congr_fun (hd.unique
    ((innerSL ℝ v).hasFDerivAt.congr_of_eventuallyEq hh)) u
  change F x * (momentum F x 0 + fderiv ℝ (momentum F) x u v) +
    momentum F x v * momentum F x u = ⟪v,u⟫ at h
  rw [map_zero,zero_add,he,hx,real_inner_comm] at h
  have m (y : V d) : Real.sqrt 3 * momentum F x y = ⟪x,y⟫ := by
    rw [← hx,momentum_norm he hn]
  rw [edgeForm,mul_add,m w,← m u,← m v]
  linear_combination h + (momentum F x u * momentum F x v / 3) *
    (Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3))

theorem local_second (P : V d →L[ℝ] V d) (a u v : V d) :
    fderiv ℝ (fderiv ℝ (localLevel P a)) a u v = 2 * ⟪u,v⟫ + 6 * ⟪P u,P v⟫ := by
  let Q := (ContinuousLinearMap.compL ℝ (V d) (V d) ℝ).flip P
  let L := (2:ℕ) • innerSL ℝ (E := V d) +
    (3:ℝ) • ((2:ℕ) • Q.comp ((innerSL ℝ).comp P))
  have hd : HasFDerivAt (fderiv ℝ (localLevel P a)) L a :=
    (L.hasFDerivAt.add_const ((6:ℝ) • innerSL ℝ a)).congr_of_eventuallyEq
      (Eventually.of_forall (local_deriv P a))
  rw [hd.fderiv]
  unfold L
  rw [two_smul,two_smul]
  change (⟪u,v⟫ + ⟪u,v⟫) + 3 * (⟪P u,P v⟫ + ⟪P u,P v⟫) = _
  ring

theorem Frame.third (h : Frame a b c) {u : V d} (hu : ⟪a,u⟫ = 0) :
    ⟪c,u⟫ = -⟪b,u⟫ := by
  rw [show c = -(a+b) from eq_neg_of_add_eq_zero_right h.sum,inner_neg_left,
    inner_add_left,hu,zero_add]

theorem Frame.perp_pair (h : Frame a b c) {u v : V d} (hu : ⟪a,u⟫ = 0)
    (hv : ⟪a,v⟫ = 0) :
    ⟪perp a b c u,perp a b c v⟫ = ⟪u,v⟫ - 4/3 * ⟪b,u⟫ * ⟪b,v⟫ := by
  have eq (x : V d) (hx : ⟪a,x⟫ = 0) :
      perp a b c x = x - (2/3 * ⟪b,x⟫) • (b-c) := by
    rw [perp_apply,hx,h.third hx]
    module
  rw [eq _ hu,eq _ hv]
  simp only [inner_sub_right,inner_sub_left,real_inner_smul_left,real_inner_smul_right]
  rw [real_inner_comm b u,real_inner_comm c u,real_inner_comm b c,
    h.next,h.last,h.bc,h.third hu,h.third hv]
  ring

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem Frame.boundary (h : Frame a b c) {X : E → V d}
    (hx : ContDiffAt ℝ ∞ X 0) (hx0 : X 0 = a)
    (hb : ∀ᶠ y in 𝓝 0, X y ∈ frontier (table a b c)) (u v : E) :
    let U := fderiv ℝ X 0 u
    let W := fderiv ℝ X 0 v
    ⟪a,U⟫ = 0 ∧ ⟪a,W⟫ = 0 ∧
      ⟪a,second X u v⟫ = ⟪b,U⟫ * ⟪b,W⟫ - ⟪U,W⟫ := by
  let P := perp a b c
  let G := localLevel P a
  have hg : ContDiffAt ℝ ∞ G (X 0) := (local_smooth _ _).contDiffAt
  have hz : G ∘ X =ᶠ[𝓝 0] fun _ => 0 := by
    have ht := hx.continuousAt.tendsto.mono_right (show 𝓝 (X 0) ≤ 𝓝 a by rw [hx0])
    filter_upwards [hb,ht.eventually (h.defining.frontier_zero
      (table_positive a b c).1.1.2.2.1)] with y hy he
    exact he hy
  have tan (w : E) : ⟪a,fderiv ℝ X 0 w⟫ = 0 := by
    have hh := DFunLike.congr_fun (hz.fderiv_eq (𝕜 := ℝ)) w
    rw [fderiv_comp _ (hg.differentiableAt (by simp)) (hx.differentiableAt (by simp)),
      ContinuousLinearMap.comp_apply,hx0,fderiv_const_apply,zero_apply] at hh
    unfold G P at hh
    rw [at_center _ h.zero] at hh
    linarith
  refine ⟨tan u,tan v,?_⟩
  have hh := second_at_comp hx hg u v
  have hz' : second (G ∘ X) = 0 := by
    unfold second
    rw [(hz.fderiv (𝕜 := ℝ)).fderiv_eq (𝕜 := ℝ)]
    simp
  rw [hz',hx0] at hh
  unfold G P at hh
  rw [local_second,at_center _ h.zero,h.perp_pair (tan u) (tan v),zero_apply,zero_apply] at hh
  linarith

end MinkowskiBilliard.V3.Triangle.Equilateral
