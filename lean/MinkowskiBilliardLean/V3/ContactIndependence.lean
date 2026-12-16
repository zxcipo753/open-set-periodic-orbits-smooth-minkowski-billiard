module

public import MinkowskiBilliardLean.V3.FlatSheets

/-! Only the three opposite pairs can fail to give local coordinates at a flat triangle. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff
namespace MinkowskiBilliard.V3.Planar

variable {F : Gauge 2} {Ω : Set P} {s : State 2} {b : Axis} {f : Arcs} {S : P → State 2}

theorem graph_curved {x : P} {k : Bool} {g : ℝ → ℝ}
    (hp : Positive Ω) (ha : GraphAt (frontier Ω) x k g) : iteratedDeriv 2 g 0 ≠ 0 := by
  obtain ⟨G,hG,hc⟩ := hp x ha.1
  have ha0 : arc x k g 0 = x := by simp [arc,ha.2.1]
  have hs := ha.2.2.1
  have hd := arc_deriv x k hs.self_of_nhds
  have ht : Tendsto (arc x k g) (𝓝 0) (𝓝 x) :=
    hd.continuousAt.tendsto.mono_right (by rw [ha0])
  have h0 := (ha.localArc.self_of_nhds ha.1).inside
  rw [param,sub_self,map_zero] at h0
  have he : (fun t => fderiv ℝ G (arc x k g t) (velocity k (deriv g t))) =ᶠ[𝓝 0] fun _ => 0 := by
    filter_upwards [h0,ht.eventually ha.localArc,ht.eventually hG.near_zero,
      ht.eventually (Defining.frontier_iff hG)] with t h h' h'' h'''
    have hh := (h' h).tangent (h'' (h'''.mp h))
    rwa [(arc_axes x k g t).1] at hh
  have hv : velocity k (deriv g 0) ≠ 0 := by
    intro hz
    have h : axisMap k (velocity k (deriv g 0)) = 1 := by cases k <;> simp [velocity,axisMap,basisVec]
    rw [hz,map_zero] at h
    exact zero_ne_one h
  have hh := he.self_of_nhds
  dsimp only at hh
  rw [ha0] at hh
  have hpos := hc _ hv hh
  have hD : ContDiffAt ℝ ∞ (fderiv ℝ G) (arc x k g 0) := by
    rw [ha0]; exact hG.2.2.self_of_nhds.1.fderiv_right (by simp)
  have h₂ : ContDiffAt ℝ ∞ (deriv g) 0 :=
    (hs.self_of_nhds.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const
  have h' := ((hD.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt 0 hd).clm_apply
    (((h₂.differentiableAt (by simp)).hasDerivAt.smul_const (basisVec (!k))).const_add (basisVec k))
  have hz := h'.unique ((hasDerivAt_const _ _).congr_of_eventuallyEq he)
  intro hn
  rw [show 2 = 1+1 from rfl,iteratedDeriv_succ,iteratedDeriv_one] at hn
  rw [hn,zero_smul,map_zero,ha0] at hz
  rw [add_zero] at hz
  exact hpos.ne' hz

theorem contact_curved (hF : SmoothNorm F) (hp : Positive Ω) (hg : LocalGraphs F Ω s b f)
    (i) : iteratedDeriv 2 (f i) 0 ≠ 0 := by
  rcases i with ⟨j,k⟩
  cases k
  · exact graph_curved hp (hg (j,false))
  obtain ⟨H,hH,he,-⟩ := Polar.dual_frontier le_rfl hF
  have h := hg (j,true)
  simp only [oval,ite_true,he] at h
  exact graph_curved (Polar.ball_positive hH) h

def opposite (i : Idx) := forward (forward (forward i))

theorem cyclic_adjacent {d e a : Six} (he : ∀ i, e i ≠ 0)
    (hz : cyclic d e a = 0) (i : Idx) (hi : a i = 0) (hj : a (forward i) = 0) :
    a = 0 := by
  have step (j : Idx) (h : a j = 0) (h' : a (forward j) = 0) : a (forward (forward j)) = 0 := by
    have hh := congrFun hz (forward j)
    simp only [cyclic,back_forward,h,h',mul_zero,zero_add,add_zero,Pi.zero_apply] at hh
    exact (mul_eq_zero.mp hh).resolve_left (he _)
  have h2 := step i hi hj
  have h3 := step _ hj h2
  have h4 := step _ h2 h3
  have h5 := step _ h3 h4
  apply cyclic_solve he _ hz
  intro k
  rcases i with ⟨j,l⟩
  fin_cases j <;> cases l <;> cases k <;>
    first | exact hi | exact hj | exact h2 | exact h3 | exact h4 | exact h5

theorem cyclic_pair {d e a : Six} (hd : ∀ i, d i ≠ 0) (he : ∀ i, e i ≠ 0)
    (hz : cyclic d e a = 0) {i j : Idx} (hne : i ≠ j) (ho : opposite i ≠ j)
    (hi : a i = 0) (hj : a j = 0) : a = 0 := by
  have haux (k : Idx) (h : a k = 0) (h' : a (forward (forward k)) = 0) : a = 0 := by
    have hh := congrFun hz (forward k)
    simp only [cyclic,back_forward,h,h',mul_zero,add_zero,Pi.zero_apply] at hh
    exact cyclic_adjacent he hz k h ((mul_eq_zero.mp hh).resolve_left (hd _))
  have hall : ∀ i j : Idx, i ≠ j → opposite i ≠ j →
      forward i = j ∨ forward j = i ∨ forward (forward i) = j ∨ forward (forward j) = i := by
    decide
  rcases hall i j hne ho with h|h|h|h
  · exact cyclic_adjacent he hz i hi (h.symm ▸ hj)
  · exact cyclic_adjacent he hz j hj (h.symm ▸ hi)
  · exact haux i hi (h.symm ▸ hj)
  exact haux j hj (h.symm ▸ hi)

def OppositeIndependent (u : Surface) :=
  ∀ i, ∃ v, rate u (opposite i) v = 0 ∧ rate u i v ≠ 0

theorem FlatChart.nonopposite (h : FlatChart F Ω s b S) (hp : Positive Ω)
    (hg : LocalGraphs F Ω s b f) {i j : Idx} (hij : i ≠ j) (heq : opposite i ≠ j) :
    ∃ v, rate (parameters F Ω s b S) j v = 0 ∧
      rate (parameters F Ω s b S) i v ≠ 0 := by
  let u := parameters F Ω s b S
  let X := atContact F Ω s
  let d := fun i => normalCoeff X b i * iteratedDeriv 2 (f i) 0
  obtain ⟨hn,he⟩ := nonzero_blocks h.norm h.tri hg
  have hd (i) : d i ≠ 0 := mul_ne_zero (hn i) (contact_curved h.norm hp hg i)
  have hz (v : P) : cyclic d (edge b f) (fun i => rate u i v) = 0 := by
    have ha := h.regular hg
    have h0 : fderiv ℝ (rows X b ∘ contact f u) 0 v = 0 := by
      rw [← iteratedFDeriv_one_apply (fun _ => v),h.flat_rows hg,zero_apply]
    rw [fderiv_comp _ ((rows_smooth X b).differentiable (by simp) _)
      (ha.regular.differentiableAt (by simp)),ContinuousLinearMap.comp_apply,contact_deriv ha,
      ← jac,rows_tangent ha (fun i => (hg i).2.1)] at h0
    exact h0
  have hf (k) : rate u (0,k) = axisMap k := by
    rw [rate,show u (0,k) = axisMap k from funext fun v => (axis_apply k v).symm,
      (axisMap k).hasFDerivAt.fderiv]
  let L := (rate u i).prod (rate u j)
  have hi : L.IsInvertible := by
    apply Caps.invertible _ (by simp [P,V,Module.finrank_prod])
    intro v hv
    have hall := cyclic_pair hd he (hz v) hij heq (congrArg Prod.fst hv) (congrArg Prod.snd hv)
    apply axes_ext false
    · rw [map_zero,← hf]; exact congrFun hall (0,false)
    rw [map_zero,← hf]; exact congrFun hall (0,true)
  obtain ⟨E,hE⟩ := hi
  have hh : L (E.symm (1,0)) = (1,0) := by rw [← hE]; exact E.apply_symm_apply _
  exact ⟨E.symm (1,0),congrArg Prod.snd hh,(show rate u i (E.symm (1,0)) = 1 from
    congrArg Prod.fst hh).trans_ne one_ne_zero⟩

theorem FlatChart.pairs (h : FlatChart F Ω s b S) (hp : Positive Ω)
    (hg : LocalGraphs F Ω s b f) (ho : OppositeIndependent (parameters F Ω s b S)) :
    Pairwise fun i j => ∃ v, rate (parameters F Ω s b S) j v = 0 ∧
      rate (parameters F Ω s b S) i v ≠ 0 := by
  intro i j hij
  by_cases heq : opposite i = j
  · subst j; exact ho i
  exact h.nonopposite hp hg hij heq

theorem independent_of_opposite (hF : SmoothNorm F) (hΩ : Domain Ω) (hp : Positive Ω)
    (hs : s ∈ triangles F Ω) (hflat : FlatReturn F Ω s)
    (ho : ∀ b f, LocalGraphs F Ω s b f → ∀ S, FlatChart F Ω s b S →
      OppositeIndependent (parameters F Ω s b S)) : Independent F Ω s := by
  intro b f hg
  obtain ⟨S,h0,hd,hr,hv⟩ := free_chart hF hΩ hs hg hflat
  have h : FlatChart F Ω s b S := ⟨hF,hΩ,hs,h0,hd,hr,hv⟩
  exact ⟨S,h,h.pairs hp hg (ho b f hg S h)⟩

end MinkowskiBilliard.V3.Planar
