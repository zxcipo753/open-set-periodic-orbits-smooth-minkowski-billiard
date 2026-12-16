module

public import MinkowskiBilliardLean.V3.GraphNormals

/-! Free position and momentum coordinates at the first bounce. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff
namespace MinkowskiBilliard.V3.Planar

variable {F : Gauge 2} {Ω : Set P} {s : State 2} {b : Axis} {f : Arcs}

def readPair (X : Idx → P) (b : Axis) (F : Gauge 2) (t : State 2) : P :=
  !₂[param (X (0,false)) (b (0,false)) t.1,
    param (X (0,true)) (b (0,true)) (momVector F t.2)]

theorem mom_smooth (hF : SmoothNorm F) {v : P} (hv : F v = 1) :
    ContDiffAt ℝ ∞ (momVector F) v :=
  Polar.loc_smooth (ContinuousLinearEquiv.refl ℝ _) hF hv

theorem read_smooth (X : Idx → P) (b : Axis) (hF : SmoothNorm F)
    {t : State 2} (ht : t ∈ outgoing F Ω) :
    ContDiffAt ℝ ∞ (readPair X b F) t := by
  apply contDiffAt_euclidean.mpr
  intro i
  fin_cases i
  · exact (param_smooth _ _).contDiffAt.comp t contDiffAt_fst
  exact (param_smooth _ _).contDiffAt.comp t ((mom_smooth hF ht.2.1).comp t contDiffAt_snd)

def writePair (X : Idx → P) (b : Axis) (f : Arcs) (H : Gauge 2) (v : P) : State 2 :=
  (arc (X (0,false)) (b (0,false)) (f (0,false)) (v 0),
    momVector H (arc (X (0,true)) (b (0,true)) (f (0,true)) (v 1)))

theorem arc_smooth {x : P} {k : Bool} {A : Set P} {g : ℝ → ℝ} (h : GraphAt A x k g) :
    ContDiffAt ℝ ∞ (arc x k g) 0 :=
  contDiffAt_const.add ((contDiffAt_id.smul contDiffAt_const).add
    (h.2.2.1.self_of_nhds.smul contDiffAt_const))

theorem read_inverse (hF : SmoothNorm F) (hs : s ∈ outgoing F Ω)
    (hg : LocalGraphs F Ω s b f) :
    ∃ W : P → State 2, ContDiffAt ℝ ∞ W 0 ∧
      ∀ᶠ t in 𝓝 s, t ∈ outgoing F Ω → W (readPair (atContact F Ω s) b F t) = t := by
  let X := atContact F Ω s
  obtain ⟨H,hH,he,hg'⟩ := Polar.dual_frontier le_rfl hF
  have h0 : GraphAt (frontier Ω) s.1 (b (0,false)) (f (0,false)) := hg (0,false)
  have h1 : GraphAt (frontier (dualBody F)) (momVector F s.2) (b (0,true)) (f (0,true)) :=
    hg (0,true)
  refine ⟨writePair X b f H,?_,?_⟩
  · have hm := mom_smooth hH ((Polar.ball_frontier hH).mp (he ▸ h1.1))
    have hd : ContDiffAt ℝ ∞ (momVector H ∘
        arc (momVector F s.2) (b (0,true)) (f (0,true))) 0 := by
      apply ContDiffAt.comp _ _ (arc_smooth h1)
      simpa [arc,h1.2.1] using hm
    exact ((arc_smooth h0).comp (0:P) (EuclideanSpace.proj (0 : Fin 2) : P →L[ℝ] ℝ).contDiff.contDiffAt).prodMk
      (hd.comp (0:P) (EuclideanSpace.proj (1 : Fin 2) : P →L[ℝ] ℝ).contDiff.contDiffAt)
  have hc := ((mom_smooth hF hs.2.1).comp (f := Prod.snd) s contDiffAt_snd).continuousAt
  filter_upwards [continuousAt_fst.eventually h0.localArc,hc.eventually h1.localArc] with t ht ht' hout
  refine Prod.ext (ht hout.1).atPoint ?_
  have hh := (ht' (hg' _ hout.2.1).1).atPoint
  change momVector H (arc (momVector F s.2) (b (0,true)) (f (0,true))
    (param (momVector F s.2) (b (0,true)) (momVector F t.2))) = t.2
  simp only [comp_apply] at hh
  rw [hh,momVector,(hg' _ hout.2.1).2]
  exact (InnerProductSpace.toDual ℝ P).symm_apply_apply _

theorem free_chart (hF : SmoothNorm F) (hΩ : Domain Ω) (hs : s ∈ triangles F Ω)
    (hg : LocalGraphs F Ω s b f) (hflat : FlatReturn F Ω s) :
    ∃ S : P → State 2, S 0 = s ∧ ContDiffAt ℝ ∞ S 0 ∧
      (∀ᶠ y in 𝓝 0, S y ∈ outgoing F Ω ∧ readPair (atContact F Ω s) b F (S y) = y) ∧
      ∀ n, VanishThrough (fun y => (billiard F Ω)^[3] (S y) - S y) 0 n := by
  let T := readPair (atContact F Ω s) b F
  have ho := RegularOrbit.mem_outgoing hs
  obtain ⟨D,φ,hC,x,hx,hx'⟩ := hasCharts_of_table le_rfl hF hΩ.1 s ho
  obtain ⟨W,hw,hinv⟩ := read_inverse hF ho hg
  let ψ := fun y => φ (x+y)
  have hp : ∀ᶠ y in 𝓝 0, ψ y ∈ outgoing F Ω ∧ ContDiffAt ℝ ∞ ψ y := by
    have ht : Tendsto (fun y => x+y) (𝓝 0) (𝓝 x) :=
      ((continuous_const.add continuous_id).tendsto 0).mono_right (by simp)
    filter_upwards [ht.eventually (hC.1.mem_nhds hx)] with y hy
    exact ⟨hC.2.1 hy,(hC.2.2 _ hy).1.comp y (contDiffAt_const.add contDiffAt_id)⟩
  have hp0 : ψ 0 = s := by simp [ψ,hx']
  have hz : T (ψ 0) = 0 := by rw [hp0]; simp [T,readPair,atContact,param]
  have ht : ∀ᶠ y in 𝓝 0, ContDiffAt ℝ ∞ (T ∘ ψ) y :=
    hp.mono fun y h => (read_smooth _ _ hF h.1).comp y h.2
  have hi (v) (h : fderiv ℝ (T ∘ ψ) 0 v = 0) : v = 0 := by
    have hs' : Tendsto ψ (𝓝 0) (𝓝 s) := hp.self_of_nhds.2.continuousAt.tendsto.mono_right
      (by rw [hp0])
    have he : ψ =ᶠ[𝓝 0] W ∘ (T ∘ ψ) := by
      filter_upwards [hp,hs'.eventually hinv] with y hy h'
      exact (h' hy.1).symm
    have hd : ContDiffAt ℝ ∞ W ((T ∘ ψ) 0) := by rwa [comp_apply,hz]
    have hh := ((hd.differentiableAt (by simp)).hasFDerivAt.comp _
      (ht.self_of_nhds.differentiableAt (by simp)).hasFDerivAt).congr_of_eventuallyEq he
    have ht' : ContDiffAt ℝ ∞ φ (x+0) := by rw [add_zero]; exact (hC.2.2 _ hx).1
    have hd' := (ht'.differentiableAt (by simp)).hasFDerivAt.comp (f := fun y => x+y) 0
      ((hasFDerivAt_id _).const_add x)
    have hval := DFunLike.congr_fun (hd'.unique hh) v
    simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.id_apply,h,map_zero,add_zero] at hval
    exact (hC.2.2 _ hx).2 (hval.trans (map_zero _).symm)
  obtain ⟨R,hr,-,he⟩ := Caps.inverse_germ (φ := T ∘ ψ) hz ht
    (by simp [Parameters,P,V]) hi
  have hr' := he.self_of_nhds.1
  have hψ : ContDiffAt ℝ ∞ ψ (R 0) := by rw [hr]; exact hp.self_of_nhds.2
  refine ⟨ψ ∘ R,by rw [comp_apply,hr,hp0],hψ.comp 0 hr',?_,?_⟩
  · have hl : Tendsto R (𝓝 0) (𝓝 0) := hr'.continuousAt.tendsto.mono_right (by rw [hr])
    filter_upwards [he,hl.eventually hp]
      with y hy hy'
    exact ⟨hy'.1,hy.2⟩
  intro n
  have h0 : x + R 0 = x := by rw [hr,add_zero]
  have hv : VanishThrough (defect F Ω φ) (x + R 0) n := by
    rw [h0]; exact fun j _ => hflat D φ hC x hx hx' j
  have hd : ContDiffAt ℝ ∞ (defect F Ω φ) (x + R 0) := by
    rw [h0]; exact defect_smooth_at hF hΩ hs hC hx hx'
  exact hv.comp (τ := fun y => x + R y) (x := 0) hd (contDiffAt_const.add hr')

end MinkowskiBilliard.V3.Planar
