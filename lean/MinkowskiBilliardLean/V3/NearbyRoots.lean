module

public import MinkowskiBilliardLean.V3.LineDegree

/-! A complex root persists under small changes of base point, with no simplicity assumption. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff
namespace MinkowskiBilliard.V3.Chord
open MvPolynomial

theorem product_bound (ε : ℝ) (he : 0 < ε) (m : Multiset ℂ)
    (hm : ∀ z ∈ m, ε ≤ ‖z‖) : ε ^ m.card ≤ ‖(m.map ((0:ℂ) - ·)).prod‖ := by
  induction m using Multiset.induction_on with
  | empty => simp
  | @cons a m ih =>
    rw [Multiset.card_cons,pow_succ',Multiset.map_cons,Multiset.prod_cons,norm_mul,
      zero_sub,norm_neg]
    exact mul_le_mul (hm a (by simp)) (ih fun z hz => hm z (by simp [hz]))
      (by positivity) (norm_nonneg _)

variable {σ : Type} [Fintype σ] {p : MvPolynomial σ ℂ} {x v : σ → ℂ}

theorem roots_near (hx : eval x p = 0) (hv : eval v (topForm p) ≠ 0)
    {W : Set (σ → ℂ)} (hw : W ∈ 𝓝 x) :
    ∀ᶠ y in 𝓝 x, ∃ t : ℂ, y+t • v ∈ W ∧ eval (y+t • v) p = 0 := by
  have hc : Continuous (fun a : (σ → ℂ) × ℂ => a.1 + a.2 • v) :=
    continuous_fst.add (continuous_snd.smul continuous_const)
  have hn := hc.continuousAt (x := (x,0)) |>.preimage_mem_nhds
    (show W ∈ 𝓝 (x + (0:ℂ) • v) by simpa using hw)
  obtain ⟨ε,he,hε⟩ := Metric.mem_nhds_iff.mp hn
  have hh : ‖eval x p‖ < ‖eval v (topForm p)‖ * ε ^ p.totalDegree := by
    rw [hx,norm_zero]
    positivity
  filter_upwards [((eval_smooth p).continuous.norm.continuousAt.eventually (gt_mem_nhds hh)),
    Metric.ball_mem_nhds x he] with y hy hy'
  let f := alongLine y v p
  have hs := IsAlgClosed.splits f
  obtain ⟨hd,hl⟩ := along_degree p y hv
  obtain ⟨t,ht,ht'⟩ : ∃ t ∈ f.roots, ‖t‖ < ε := by
    by_contra! hm
    have h := product_bound ε he f.roots hm
    rw [← hs.natDegree_eq_card_roots,show f.natDegree = _ from hd] at h
    have eq : eval y p = f.eval 0 := by simp [f,along_eval]
    change ‖eval y p‖ < _ at hy
    rw [eq,hs.eval_eq_prod_roots,norm_mul,show f.leadingCoeff = _ from hl] at hy
    exact hy.not_ge (mul_le_mul_of_nonneg_left h (norm_nonneg _))
  refine ⟨t,hε (show (y,t) ∈ Metric.ball (x,(0:ℂ)) ε from ?_),?_⟩
  · rw [Metric.mem_ball,Prod.dist_eq,max_lt_iff,dist_zero_right]
    exact ⟨hy',ht'⟩
  rw [← along_eval]
  exact Polynomial.isRoot_of_mem_roots ht

omit [Fintype σ] in
theorem line_not_zero (x : σ → ℂ) (hv : eval v (topForm p) ≠ 0) :
    ∃ t : ℂ, eval (x+t • v) p ≠ 0 := by
  by_contra! he
  have hz : alongLine x v p = 0 := Polynomial.funext fun t => by rw [along_eval,he,Polynomial.eval_zero]
  exact hv (by rw [← (along_degree p x hv).2,hz,Polynomial.leadingCoeff_zero])

omit [Fintype σ] in
theorem top_direction (hp : p ≠ 0) (hx : eval x p = 0) :
    ∃ v : σ → ℂ, eval v (topForm p) ≠ 0 ∧ v ≠ 0 := by
  obtain ⟨v,hv⟩ : ∃ v, eval v (topForm p) ≠ 0 := by
    by_contra! he
    exact top_nonzero hp (MvPolynomial.funext fun t => by rw [he,map_zero])
  refine ⟨v,hv,fun e => ?_⟩
  obtain ⟨t,ht⟩ := line_not_zero x hv
  exact ht (by rw [e,smul_zero,add_zero,hx])

end MinkowskiBilliard.V3.Chord
