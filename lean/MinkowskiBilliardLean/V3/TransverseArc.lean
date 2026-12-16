module

public import MinkowskiBilliardLean.V3.ChordTangency

/-! Transverse analytic arcs through a residual intersection of a tangent line.
The projection along the line preserves every covector annihilating it. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff
namespace MinkowskiBilliard.V3.Chord

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  [FiniteDimensional ℂ E] {f : E → ℂ} {x v : E} {L : E →L[ℂ] ℂ}

theorem projection (hf : AnalyticAt ℂ f x) (hz : f x = 0)
    (hv : fderiv ℂ f x v ≠ 0) :
    ∃ Y : E → E, Y 0 = x ∧ AnalyticAt ℂ Y 0 ∧
      (∀ᶠ y in 𝓝 0, f (Y y) = 0 ∧ ∃ a : ℂ, Y y = x + y + a • v) ∧
      ∀ᶠ z in 𝓝 x, f z = 0 → Y (z-x) = z := by
  let D := E × ℂ
  let P := fun u : D => x + u.1 + u.2 • v
  let T := fun u : D => (u.1,f (P u))
  have hp : P 0 = x := by simp [P]
  have ht : T 0 = 0 := Prod.ext rfl (by simp [T,hp,hz])
  have hs : AnalyticAt ℂ P 0 :=
    (analyticAt_const.fun_add analyticAt_fst).fun_add (analyticAt_snd.fun_smul analyticAt_const)
  have hf' : AnalyticAt ℂ f (P 0) := hp.symm ▸ hf
  have hT : ContDiffAt ℂ ⊤ T 0 := (analyticAt_fst.prod (hf'.comp hs)).contDiffAt
  have hi : Injective (fderiv ℂ T 0) := by
    change Injective (fderiv ℂ T 0).toLinearMap
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro u hu
    change fderiv ℂ T 0 u = 0 at hu
    have dp := ((hasFDerivAt_fst (𝕜 := ℂ) (p := (0:D))).const_add x).add
      (hasFDerivAt_snd.smul_const v)
    have dt := hasFDerivAt_fst.prodMk (hf'.differentiableAt.hasFDerivAt.comp (f := P) 0 dp)
    rw [show fderiv ℂ T 0 = _ from dt.fderiv] at hu
    have h1 : u.1 = 0 := congrArg Prod.fst hu
    have h2 : fderiv ℂ f (P 0) (u.1 + u.2 • v) = 0 := congrArg Prod.snd hu
    rw [hp,h1,zero_add,map_smul,smul_eq_mul] at h2
    exact Prod.ext h1 ((mul_eq_zero.mp h2).resolve_right hv)
  have hsur : Surjective (fderiv ℂ T 0) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := (fderiv ℂ T 0).toLinearMap) rfl).mp hi
  let e := ContinuousLinearEquiv.ofBijective (fderiv ℂ T 0) (LinearMap.ker_eq_bot.mpr hi)
    (LinearMap.range_eq_top.mpr hsur)
  have hd : HasFDerivAt T (e : D →L[ℂ] D) 0 := (hT.differentiableAt (by simp)).hasFDerivAt
  have hh := hT.hasStrictFDerivAt' hd (by simp)
  let R := hh.localInverse T e 0
  have h0 : R 0 = 0 := (congrArg R ht.symm).trans hh.localInverse_apply_image
  have hr : AnalyticAt ℂ R 0 := by
    rw [← ht]
    exact (hT.to_localInverse hd (by simp)).analyticAt
  let Y := fun y => P (R (y,0))
  have hy : Y 0 = x := by change P (R 0) = x; rw [h0,hp]
  have hpair : AnalyticAt ℂ (fun y : E => (y,(0:ℂ))) 0 := analyticAt_id.prod analyticAt_const
  have hy' : AnalyticAt ℂ Y 0 :=
    (show AnalyticAt ℂ P (R (0,0)) by change AnalyticAt ℂ P (R 0); rwa [h0]).comp
      (f := fun y => R (y,0)) (hr.comp (f := fun y => (y,0)) hpair)
  refine ⟨Y,hy,hy',?_,?_⟩
  · have hlim : Tendsto (fun y : E => (y,(0:ℂ))) (𝓝 0) (𝓝 (T 0)) := by
      rw [ht]; exact hpair.continuousAt.tendsto
    filter_upwards [hlim.eventually hh.eventually_right_inverse] with y h
    have h1 : (R (y,0)).1 = y := congrArg Prod.fst h
    exact ⟨congrArg Prod.snd h,(R (y,0)).2,by simp only [Y,P,h1]⟩
  have hlim : Tendsto (fun z => (z-x,(0:ℂ))) (𝓝 x) (𝓝 (0:D)) :=
    ((continuous_id.sub continuous_const).prodMk continuous_const |>.tendsto x).mono_right
      (by simp)
  filter_upwards [hlim.eventually hh.eventually_left_inverse] with z h he
  have eq : T (z-x,0) = (z-x,0) := by simp [T,P,he]
  change R (T (z-x,0)) = _ at h
  rw [eq] at h
  simp [Y,h,P]


omit [FiniteDimensional ℂ E] [CompleteSpace E] in
theorem avoiding_direction {Q : E → ℂ} (hq : AnalyticAt ℂ Q 0)
    (hn : ∃ᶠ y in 𝓝 0, Q y ≠ 0) (hl : L ≠ 0) :
    ∃ w, L w ≠ 0 ∧ ∀ᶠ z : ℂ in 𝓝[≠] 0, Q (z • w) ≠ 0 := by
  obtain ⟨ε,hε,he⟩ := Metric.mem_nhds_iff.mp hq.eventually_analyticAt
  obtain ⟨u,hu,hu'⟩ := (hn.and_eventually (eventually_mem_set.mpr
    (Metric.ball_mem_nhds (0:E) (half_pos hε)))).exists
  have hnear : ∀ᶠ w in 𝓝 u, Q w ≠ 0 ∧ w ∈ Metric.ball (0:E) (ε/2) := by
    have ha : AnalyticAt ℂ Q u := he (Metric.ball_subset_ball (half_le_self hε.le) hu')
    exact (ha.continuousAt.eventually_ne hu).and (Metric.isOpen_ball.mem_nhds hu')
  obtain ⟨w,hw,hwq,hwε⟩ : ∃ w, L w ≠ 0 ∧ Q w ≠ 0 ∧ w ∈ Metric.ball (0:E) (ε/2) := by
    by_contra! hall
    have hzero : ⇑L =ᶠ[𝓝 u] fun _ => 0 := by
      filter_upwards [hnear] with y hy
      by_contra hh
      exact hall y hh hy.1 hy.2
    exact hl (L.hasFDerivAt.unique ((hasFDerivAt_const _ _).congr_of_eventuallyEq hzero))
  let S := Metric.ball (0:ℂ) 2
  have ha : AnalyticOnNhd ℂ (fun z : ℂ => Q (z • w)) S := by
    intro z hz
    have hy : z • w ∈ Metric.ball (0:E) ε := by
      rw [Metric.mem_ball,dist_zero_right,norm_smul]
      have hz' : ‖z‖ < 2 := by simpa [S] using hz
      have hw' : ‖w‖ < ε/2 := by simpa using hwε
      nlinarith [mul_le_mul_of_nonneg_right hz'.le (norm_nonneg w)]
    exact (show AnalyticAt ℂ Q (z • w) from he hy).comp (f := fun z : ℂ => z • w)
      (analyticAt_id.fun_smul analyticAt_const)
  have h0 : (0:ℂ) ∈ S := by simp [S]
  refine ⟨w,hw,?_⟩
  apply (ha 0 h0).eventually_eq_zero_or_eventually_ne_zero.resolve_left
  intro h
  have hz := ha.eqOn_of_preconnected_of_eventuallyEq
    (show AnalyticOnNhd ℂ (fun _ : ℂ => (0:ℂ)) S from fun _ _ => analyticAt_const)
    (convex_ball _ _).isPreconnected h0 h
  exact hwq (by simpa using hz (show (1:ℂ) ∈ S by norm_num [S]))

theorem transverse_arc {Q : E → ℂ} (hf : AnalyticAt ℂ f x) (hz : f x = 0)
    (hv : fderiv ℂ f x v ≠ 0) (hl : L ≠ 0) (htan : L v = 0)
    (hq : AnalyticAt ℂ Q x) (hn : ∃ᶠ y in 𝓝 x, f y = 0 ∧ Q y ≠ 0) :
    ∃ X : ℂ → E, X 0 = x ∧ AnalyticAt ℂ X 0 ∧ L (deriv X 0) ≠ 0 ∧
      ∀ᶠ z in 𝓝[≠] 0, f (X z) = 0 ∧ Q (X z) ≠ 0 := by
  obtain ⟨Y,h0,hy,he,hr⟩ := projection hf hz hv
  have ha : AnalyticAt ℂ (Q ∘ Y) 0 := (show AnalyticAt ℂ Q (Y 0) by rwa [h0]).comp hy
  have hfreq : ∃ᶠ y in 𝓝 0, (Q ∘ Y) y ≠ 0 := by
    intro h
    have hsub : Tendsto (fun y => y-x) (𝓝 x) (𝓝 0) :=
      ((continuous_id.sub continuous_const).tendsto x).mono_right (by simp)
    obtain ⟨y,⟨hy1,hy2⟩,h1,h2⟩ := (hn.and_eventually (hr.and (hsub.eventually h))).exists
    exact h2 (by change Q (Y (y-x)) ≠ 0; rw [h1 hy1]; exact hy2)
  obtain ⟨w,hw,hq'⟩ := avoiding_direction ha hfreq hl
  let X := fun z : ℂ => Y (z • w)
  have hX : AnalyticAt ℂ X 0 :=
    (show AnalyticAt ℂ Y ((0:ℂ) • w) by rwa [zero_smul]).comp (f := fun z : ℂ => z • w)
      (analyticAt_id.fun_smul analyticAt_const)
  have ht : Tendsto (fun z : ℂ => z • w) (𝓝 0) (𝓝 0) :=
    (continuous_id.smul continuous_const |>.tendsto 0).mono_right (by simp)
  refine ⟨X,by simp [X,h0],hX,?_,?_⟩
  · have eq : L ∘ X =ᶠ[𝓝 0] fun z => L x + z * L w := by
      filter_upwards [ht.eventually he] with z h
      obtain ⟨a,ha⟩ := h.2
      simp only [comp_apply,X,ha,map_add,map_smul,htan,mul_zero,add_zero,smul_eq_mul]
    have hh := L.hasFDerivAt.comp_hasDerivAt 0 hX.differentiableAt.hasDerivAt
    have h' := hh.unique ((((hasDerivAt_id' (0:ℂ)).mul_const (L w)).const_add (L x)).congr_of_eventuallyEq eq)
    rwa [h',one_mul]
  filter_upwards [hq',(ht.eventually he).filter_mono nhdsWithin_le_nhds] with z h h'
  exact ⟨h'.1,h⟩

/-- A line transverse to the source and tangent to the target rules out
a splitting into rational branches on the source. The common denominator
need not be nonzero at the transverse point itself. -/
theorem no_rational_split {ι : Type} [Fintype ι] {g Q : E → ℂ} {P : ι → E → ℂ}
    {a : ℂ} {c : ℂ → ℂ} (hf : AnalyticAt ℂ f x) (hz : f x = 0)
    (hv : fderiv ℂ f x v ≠ 0)
    (hg : HasFDerivAt g L (x+a • v)) (hy : g (x+a • v) = 0) (hl : L ≠ 0) (htan : L v = 0)
    (hp : ∀ i, AnalyticAt ℂ (P i) x) (hq : AnalyticAt ℂ Q x)
    (hn : ∃ᶠ y in 𝓝 x, f y = 0 ∧ Q y ≠ 0) (hc : c a ≠ 0)
    (hs : ∀ᶠ y in 𝓝 x, f y = 0 → Q y ≠ 0 → ∀ r : ℂ,
      g (y + r • v) = c r * ∏ i, (r - P i y / Q y)) : False := by
  obtain ⟨X,h0,hX,hL,he⟩ := transverse_arc hf hz hv hl htan hq hn
  have ht (i : ι) : MeromorphicAt (fun z => P i (X z) / Q (X z)) 0 :=
    ((show AnalyticAt ℂ (P i) (X 0) by rw [h0]; exact hp i).comp hX).meromorphicAt.div
      ((show AnalyticAt ℂ Q (X 0) by rwa [h0]).comp hX).meromorphicAt
  apply no_split_on_arc (g := g) (a := a) hX.differentiableAt.hasDerivAt
    (by rwa [h0]) (by rwa [h0]) htan hL ht hc
  have hm : Tendsto X (𝓝[≠] 0) (𝓝 x) :=
    hX.continuousAt.continuousWithinAt.tendsto.mono_right (by rw [h0])
  filter_upwards [he,hm.eventually hs] with z hz' h
  exact h hz'.1 hz'.2

end MinkowskiBilliard.V3.Chord
