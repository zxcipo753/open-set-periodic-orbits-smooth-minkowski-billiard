module

public import MinkowskiBilliardLean.V3.PlanarGerms
public import MinkowskiBilliardLean.V3.PolarBall

/-! Cartesian graph germs at the six contacts of any regular planar triangle. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff
namespace MinkowskiBilliard.V3

theorem Polar.dual_frontier {d : ℕ} (hd : 2 ≤ d) {F : Gauge d} (hF : SmoothNorm F) :
    ∃ H : Gauge d, SmoothNorm H ∧ frontier (dualBody F) = frontier (Polar.ball H) ∧
      ∀ v, F v = 1 → momVector F v ∈ frontier (dualBody F) ∧
        momentum H (momVector F v) = innerSL ℝ v := by
  obtain ⟨H,hH,he,hv⟩ := Polar.dual_body hd hF
  have hb := Polar.ball_domain hd hH
  have hi : (interior (Polar.ball H)).Nonempty := by
    rw [hb.1.2.2.1.interior_eq]
    exact hb.1.2.1.nonempty
  have hf : frontier (dualBody F) = frontier (Polar.ball H) := by
    rw [he,frontier,closure_closure,hb.2.interior_closure_eq_interior_of_nonempty_interior hi]
    rfl
  refine ⟨H,hH,hf,fun v h => ⟨?_,(hv v h).2⟩⟩
  rw [hf,Polar.ball_frontier hH]
  exact (hv v h).1

namespace Planar
variable {Ω : Set P} {x : P} {F : Gauge 2} {s : State 2}

def axisMap (b : Bool) : P →L[ℝ] ℝ :=
  EuclideanSpace.proj (if b then 1 else 0)

theorem axis_apply (b : Bool) (y : P) : axisMap b y = along b y := by cases b <;> rfl

theorem axes_ext (b : Bool) {u v : P} (h : axisMap b u = axisMap b v)
    (k : axisMap (!b) u = axisMap (!b) v) : u = v := by
  ext i
  cases b <;> fin_cases i
  · exact h
  · exact k
  · exact k
  · exact h

theorem axis_injective {D : P →L[ℝ] ℝ} (hn : D ≠ 0) :
    ∃ b : Bool, ∀ u, axisMap b u = 0 → D u = 0 → u = 0 := by
  let e : P := !₂[0,1]
  let f : P := !₂[1,0]
  have de (y : P) : y = y 0 • f + y 1 • e := by
    ext i
    fin_cases i <;> simp [e,f]
  by_cases he : D e = 0
  · have hf : D f ≠ 0 := by
      intro hh
      apply hn
      apply ContinuousLinearMap.ext
      intro y
      rw [de y,map_add,map_smul,map_smul,hh,he,smul_zero,smul_zero,add_zero,zero_apply]
    refine ⟨true,fun u hu hd => ?_⟩
    change u 1 = 0 at hu
    rw [de u,hu,zero_smul,add_zero,map_smul,smul_eq_mul] at hd
    rw [de u,hu,(mul_eq_zero.mp hd).resolve_right hf,zero_smul,zero_smul,add_zero]
  refine ⟨false,fun u hu hd => ?_⟩
  change u 0 = 0 at hu
  rw [de u,hu,zero_smul,zero_add,map_smul,smul_eq_mul] at hd
  rw [de u,hu,(mul_eq_zero.mp hd).resolve_right he,zero_smul,zero_smul,add_zero]

theorem graph_exists (ht : Table Ω) (hx : x ∈ frontier Ω) :
    ∃ b f, GraphAt (frontier Ω) x b f := by
  obtain ⟨g,hg⟩ := ht.2.2.2 _ hx
  obtain ⟨b,hi⟩ := axis_injective hg.2.1
  let T := fun u => (axisMap b u,g (x+u))
  have hz : T 0 = 0 := by simp [T,hg.1]
  have hc : Tendsto (fun u : P => x+u) (𝓝 0) (𝓝 x) :=
    (continuous_const.add continuous_id |>.tendsto 0).mono_right (by simp)
  have hs : ∀ᶠ u in 𝓝 0, ContDiffAt ℝ ∞ T u := by
    filter_upwards [hc.eventually hg.2.2] with u h
    exact (axisMap b).contDiff.contDiffAt.prodMk (h.1.comp u (contDiffAt_const.add contDiffAt_id))
  have hr (u : P) (h : fderiv ℝ T 0 u = 0) : u = 0 := by
    have hd : ContDiffAt ℝ ∞ g (x+0) := by rw [add_zero]; exact hg.2.2.self_of_nhds.1
    have hh := (axisMap b).hasFDerivAt.prodMk
      ((hd.differentiableAt (by simp)).hasFDerivAt.comp (f := fun y => x+y) 0
        ((hasFDerivAt_id _).const_add x))
    rw [show fderiv ℝ T 0 = _ from hh.fderiv,add_zero] at h
    exact hi u (congrArg Prod.fst h) (congrArg Prod.snd h)
  obtain ⟨R,h0,hl,hr'⟩ := Caps.inverse_germ hz hs (by simp [P,V,Module.finrank_prod]) hr
  let Y := fun t : ℝ => R (t,0)
  have hy : Y 0 = 0 := h0
  have hpair : Tendsto (fun t : ℝ => (t,(0:ℝ))) (𝓝 0) (𝓝 0) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  have hY : ∀ᶠ t in 𝓝 0, ContDiffAt ℝ ∞ Y t ∧ T (Y t) = (t,0) := by
    filter_upwards [hpair.eventually hr'] with t h
    exact ⟨h.1.comp t (contDiffAt_id.prodMk contDiffAt_const),h.2⟩
  refine ⟨b,fun t => axisMap (!b) (Y t),hx,by simp [hy],?_,?_⟩
  · exact hY.mono fun t h => (axisMap (!b)).contDiff.contDiffAt.comp t h.1
  have hsub : Tendsto (fun y => y-x) (𝓝 x) (𝓝 0) :=
    ((continuous_id.sub continuous_const).tendsto x).mono_right (by simp)
  have hm : Tendsto (axisMap b) (𝓝 0) (𝓝 0) :=
    ((axisMap b).continuous.tendsto 0).mono_right (by rw [map_zero])
  filter_upwards [hsub.eventually hl,hsub.eventually (hm.eventually hY),Defining.frontier_iff hg]
    with y h1 h2 hf
  rw [hf,← axis_apply,← axis_apply]
  constructor
  · intro h
    have eq : T (y-x) = (axisMap b (y-x),0) := by simp [T,h]
    rw [eq] at h1
    exact congrArg (axisMap (!b)) h1.symm
  intro h
  have et := h2.2
  have eq := axes_ext b (congrArg Prod.fst et).symm h
  have h0' : g (x+Y (axisMap b (y-x))) = 0 := congrArg Prod.snd et
  rwa [← eq,add_sub_cancel] at h0'

theorem localGraphs_of_triangle (hF : SmoothNorm F) (hΩ : Domain Ω) (hs : s ∈ triangles F Ω) :
    ∃ b f, LocalGraphs F Ω s b f := by
  obtain ⟨H,hH,he,hv⟩ := Polar.dual_frontier le_rfl hF
  have each (i : Idx) : ∃ b f, GraphAt (oval F Ω i.2) (atContact F Ω s i) b f := by
    obtain ⟨j,b⟩ := i
    have h := (regular_step hs j.isLt).1
    cases b
    · exact graph_exists hΩ.1 h.1
    simp only [oval,atContact,ite_true,he]
    exact graph_exists (Polar.ball_domain le_rfl hH).1 (he ▸ (hv _ h.2.1).1)
  choose b f hf using each
  exact ⟨b,f,hf⟩

end Planar
end MinkowskiBilliard.V3
