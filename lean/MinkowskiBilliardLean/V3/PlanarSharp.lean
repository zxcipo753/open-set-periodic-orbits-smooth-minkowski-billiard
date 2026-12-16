module

public import MinkowskiBilliardLean.V3.ThinSymmetry
public import MinkowskiBilliardLean.V3.ThinQuartic

/-! Unconditional sharpness in dimension two in the original outgoing charts. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff RealInnerProductSpace
namespace MinkowskiBilliard.V3.Triangle.Isosceles



namespace Arc
variable {S : Scene} (P : Charts S)

def L := P.cost ∘ path3 P

theorem length_formula : ∀ᶠ t in 𝓝 0, L P t = 2*(S.F (incoming S.s t) + u S.s t) := by
  have hu := (smoothU S.s).continuous.tendsto 0
  rw [show u S.s 0 = S.s by simp [u,x,n]] at hu
  filter_upwards [path_eq P,ray_data S,hu.eventually (lt_mem_nhds S.small.1)] with t h h' hp
  have hv : move S.s 1 t - move S.s (-1) t = (2*u S.s t) • z := by
    apply coords <;> simp [move,z]; ring
  have hs : 0 ≤ 2*u S.s t := (mul_pos (by norm_num) hp).le
  unfold L Charts.cost length
  rw [comp_apply,h.1,h.2.1,h.2.2,hv,map_smul_eq_mul,Real.norm_of_nonneg hs,S.fit.unitZ]
  change S.F (incoming S.s t) + S.F (outgoingRay S.s t) + _ = _
  rw [← h'.2.2.2.1];ring

include P in
theorem order : OrderLE S.F S.Ω S.A 3 := by
  by_contra hn
  obtain ⟨Z,hZ⟩ := (stationary_iff (by decide) S.smooth S.dom S.triangle S.abStep S.bcStep
    S.caStep P.A P.B P.C).mp hn
  have hv := reflected_arc (by decide) S.smooth S.dom S.abStep S.bcStep S.caStep hZ
    (pathS P) (path0 P) (reflects P)
  have hs : ContDiffAt ℝ ∞ (L P) 0 :=
    (show ContDiffAt ℝ ∞ P.cost (path3 P 0) by rw [path0];exact P.smooth).comp 0 (pathS P)
  have h0 : L P 0 = 2*(1+S.s) := by
    rw [(length_formula P).self_of_nhds,in0,S.fit.unitV]
    simp [u,x,n]
  apply quartic S.small hs h0 _ hv
  filter_upwards [length_formula P,ray_data S] with t h h'
  rw [h,← h'.2.2.2.2]
  ring

theorem exact_three (S : Scene) : ExactOrder S.F S.Ω S.A 3 := by
  obtain ⟨A⟩ := wall_exists (by decide) S.dom S.frontA
  obtain ⟨B⟩ := wall_exists (by decide) S.dom S.frontB
  obtain ⟨C⟩ := wall_exists (by decide) S.dom S.frontC
  let Q : Charts S := ⟨A,B,C⟩
  have hn := (second_agreement (by decide) S.smooth S.dom S.abStep S.bcStep S.caStep
    A B C S.triangle).mpr ⟨Q.maximal,Q.cubic⟩
  refine ⟨hasCharts_of_table (by decide) S.smooth S.dom.1 _ S.abStep.1,order Q,?_⟩
  intro D φ hφ y hy h0 j hj
  exact vanishing_lift (by decide) S.smooth S.dom S.triangle hn (hφ.2.2 y hy).1 h0
    ((hφ.1.eventually_mem hy).mono fun _ h => hφ.2.1 h) j (by omega)

end Arc

theorem planar_sharp : Sharp 2 := by
  apply Circular.all_indices (R := fun G : Gauge 2 => ∃ T, Domain T ∧ Positive T ∧
    ∃ t ∈ triangles G T, ExactOrder G T t (returnOrder 2))
  intro n ε he
  apply Eventually.of_forall
  intro _
  obtain ⟨S,h⟩ := scene_exists n he
  exact ⟨S.F,S.smooth,h,S.Ω,S.dom,S.pos,S.A,S.triangle,Arc.exact_three S⟩

theorem sharp_all {d : ℕ} (hd : 2 ≤ d) : Sharp d := by
  rcases hd.eq_or_lt with rfl|h
  · exact planar_sharp
  exact spatial_sharp h

end MinkowskiBilliard.V3.Triangle.Isosceles
