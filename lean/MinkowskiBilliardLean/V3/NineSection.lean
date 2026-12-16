module

public import MinkowskiBilliardLean.V3.NineCoordinates

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff
namespace MinkowskiBilliard.Nine.Wide

open ConvexDraft (square)

variable {a d : Param} {F : Gauge 2}

theorem tangent_at (ha : a ∈ square) (i : Idx) :
    normal 0.1 i (pos i a) (deriv γ (chartS i a)) = 0 := by
  have hp := patch_def (pos_mem ha i)
  let s := chartS i a
  have ht : γ s = pos i a := (chartS_spec ha i).2
  have hg : level 0.1 i ∘ γ =ᶠ[𝓝 s] fun _ => 0 := by
    rw [← ht] at hp
    filter_upwards [γ_smooth.continuous.continuousAt.eventually
      (hp.frontier_zero table_convex.1.2.2.1)] with t h
    exact h (γ_front t)
  have hd := (level_deriv δ_box i (γ s)).comp_hasDerivAt s
    (γ_smooth.differentiable (by simp) s).hasDerivAt
  rw [ht] at hd
  exact hd.unique ((hasDerivAt_const s (0:ℝ)).congr_of_eventuallyEq hg)

theorem tangent_line {n : V 2 →L[ℝ] ℝ} {t u : V 2} (hn : n ≠ 0)
    (ht : ‖t‖ = 1) (he : n t = 0) (hu : n u = 0) : ∃ k : ℝ, k • t = u := by
  have h : n.toLinearMap.ker ≠ ⊤ := fun h => hn
    (ContinuousLinearMap.ext fun x => DFunLike.congr_fun (LinearMap.ker_eq_top.mp h) x)
  have hd := Submodule.finrank_lt h
  rw [finrank_euclideanSpace_fin] at hd
  have heq := Submodule.eq_of_le_of_finrank_le
    ((Submodule.span_singleton_le_iff_mem t n.toLinearMap.ker).mpr he)
    (by rw [finrank_span_singleton (norm_ne_zero_iff.mp (ht ▸ one_ne_zero))]; omega)
  exact Submodule.mem_span_singleton.mp (heq.symm ▸ (show u ∈ n.toLinearMap.ker from hu))

theorem chart_reflect (ha : a ∈ square) (i : Idx) :
    chartPair (step i) i a = chartPair (step i) (step i) a := by
  have hz := jump_normal ha (step i)
  obtain ⟨k,hk⟩ := hz
  have hh := DFunLike.congr_fun hk (deriv γ (chartS (step i) a))
  rw [jump,Equiv.symm_apply_apply,sub_apply,smul_apply,tangent_at ha,smul_zero] at hh
  exact Prod.ext rfl (sub_eq_zero.mp hh)

theorem inward (hF : SmoothNorm F) (ha : a ∈ square) (i : Idx) :
    normal 0.1 i (pos i a) (state F i a).2 < 0 := by
  change normal 0.1 i (pos i a) (normalized F (vel i a)) < 0
  rw [normalized,map_smul,smul_eq_mul]
  exact mul_neg_of_pos_of_neg (inv_pos.mpr (hF.pos (vel_ne _ _))) (outgoing_sign ha i)

theorem tangential_unique (hF : SmoothNorm F) {n : V 2 →L[ℝ] ℝ} {v w t : V 2}
    (hv : F v = 1) (hw : F w = 1) (nv : n v < 0) (nw : n w < 0)
    (ht : ‖t‖ = 1) (hn : n t = 0) (hm : momentum F v t = momentum F w t) : v = w := by
  by_contra h
  have hne : n ≠ 0 := fun he => nv.ne (by rw [he,zero_apply])
  have hz : n (n v • w - n w • v) = 0 := by simp [mul_comm]
  obtain ⟨r,hr⟩ := tangent_line hne ht hn hz
  have he : momentum F v (n v • w - n w • v) = momentum F w (n v • w - n w • v) := by
    rw [← hr,map_smul,map_smul,hm]
  simp only [map_sub,map_smul,smul_eq_mul,hF.euler (unit_ne_zero hv),
    hF.euler (unit_ne_zero hw),hv,hw] at he
  linarith [mul_lt_mul_of_neg_left (hF.strict_support hv hw h) nv,
    mul_lt_mul_of_neg_left (hF.strict_support hw hv (Ne.symm h)) nw]

theorem state_inj_at (hF : SmoothNorm F) (he : MatchesSquare F) (i : Idx) :
    InjOn (state F i) square := by
  intro a ha d hd h
  apply state_inj hF he ha hd
  let B := billiard F Ω
  have ret (u : Param) (hu : u ∈ square) :
      B^[9-i.val] (state F i u) = state F 0 u := by
    rw [← state_iter hF he hu i]
    change B^[9-i.val] (B^[i.val] _) = _
    rw [← iterate_add_apply,Nat.sub_add_cancel i.isLt.le]
    exact (square_polygon hF he hu).iterate hF table_convex.1.2.2.1 _ le_rfl
      |>.trans (square_polygon hF he hu).back
  rw [← ret a ha,← ret d hd,h]

theorem pair_inj (hF : SmoothNorm F) (he : MatchesSquare F) (i : Idx) :
    InjOn (chartPair i i) square := by
  intro a ha d hd h
  have hs : chartS i a = chartS i d := congrArg Prod.fst h
  have hp : pos i a = pos i d := by rw [← (chartS_spec ha i).2,hs,(chartS_spec hd i).2]
  have hn := inward hF hd i
  rw [← hp] at hn
  apply state_inj_at hF he i ha hd
  refine Prod.ext hp (tangential_unique hF (state_out hF he ha i).2.1
    (state_out hF he hd i).2.1 (inward hF ha i) hn (γ_unit _) (tangent_at ha i) ?_)
  rw [state_mom hF he ha,state_mom hF he hd]
  have hh : mom i a (deriv γ (chartS i a)) = mom i d (deriv γ (chartS i d)) :=
    congrArg Prod.snd h
  rw [hh,hs]

def coords (F : Gauge 2) (U : Set (State 2)) : Set Param :=
  {p | p.1 ∈ Ico 0 perimeterL ∧ ∃ v, (γ p.1,v) ∈ U ∧ p.2 = momentum F v (deriv γ p.1)}

theorem coords_branch (hF : SmoothNorm F) (he : MatchesSquare F) (i : Idx) :
    coords F (branch F i) = chartPair i i '' square := by
  apply Subset.antisymm
  · rintro p ⟨hs,v,⟨a,ha,h⟩,hm⟩
    have hp : pos i a = γ p.1 := congrArg Prod.fst h
    have hv : (state F i a).2 = v := congrArg Prod.snd h
    have ht := chartS_spec ha i
    have heq := γ_bij.2.1 ht.1 hs (ht.2.trans hp)
    refine ⟨a,ha,Prod.ext heq ?_⟩
    change mom i a (deriv γ (chartS i a)) = p.2
    rw [heq,← state_mom hF he ha,hv,hm]
  · rintro _ ⟨a,ha,rfl⟩
    have ht := chartS_spec ha i
    exact ⟨ht.1,(state F i a).2,⟨a,ha,Prod.ext ht.2.symm rfl⟩,by rw [state_mom hF he ha]; rfl⟩

end MinkowskiBilliard.Nine.Wide
