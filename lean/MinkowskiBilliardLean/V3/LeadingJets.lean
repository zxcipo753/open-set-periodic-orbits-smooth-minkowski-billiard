module

public import MinkowskiBilliardLean.V3.TriangleIdentities
public import Mathlib.Analysis.Calculus.ContDiff.Comp

/-! The two extreme terms of the higher chain rule. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff
namespace MinkowskiBilliard.V3.Jets

variable {n : ℕ}

theorem part_bound (c : OrderedFinpartition n) (j : Fin c.length) :
    c.partSize j + c.length ≤ n + 1 := by
  have hs : ∑ i, c.partSize i = n := by simpa using c.sum_sigma_eq_sum (fun _ => (1:ℕ))
  have h := Finset.single_le_sum (f := fun i => c.partSize i - 1) (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ j)
  have he : ∑ i, (c.partSize i - 1 + 1) = n := by
    simpa only [fun i => Nat.sub_add_cancel (c.partSize_pos i)] using hs
  rw [Finset.sum_add_distrib] at he
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,mul_one] at he
  omega

theorem maximal (c : OrderedFinpartition n) (h : c.length = n) :
    c = OrderedFinpartition.atomic n := by
  have hp (i) : c.partSize i = 1 := by
    have := part_bound c i
    have := c.partSize_pos i
    omega
  rcases c with ⟨l,p,hs,e,hm,he,hdis,hcov⟩
  change l = n at h
  subst l
  obtain rfl : p = fun _ => 1 := funext hp
  have heq : e = fun i _ => i := by
    funext i j
    have hj : j = (⟨1-1,by decide⟩ : Fin 1) := Subsingleton.elim _ _
    rw [hj]
    exact congrFun he.eq_id i
  subst e
  rfl

variable {E H K : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup H] [NormedSpace ℝ H] [NormedAddCommGroup K] [NormedSpace ℝ K]
  {x : E} {f g : E → H} {T : H → K}

theorem chain (ht : ContDiffAt ℝ ∞ T (f x)) (hf : ContDiffAt ℝ ∞ f x)
    (v : Fin n → E) :
    iteratedFDeriv ℝ n (T ∘ f) x v =
      ∑ c : OrderedFinpartition n, iteratedFDeriv ℝ c.length T (f x) fun i =>
        iteratedFDeriv ℝ (c.partSize i) f x (v ∘ c.emb i) := by
  rw [iteratedFDeriv_comp ht hf (by simp),FormalMultilinearSeries.taylorComp,sum_apply]
  rfl

theorem outer (ht : ContDiffAt ℝ ∞ T (f x)) (hf : ContDiffAt ℝ ∞ f x)
    (hz : ∀ m < n, iteratedFDeriv ℝ m T (f x) = 0) (v : Fin n → E) :
    iteratedFDeriv ℝ n (T ∘ f) x v =
      iteratedFDeriv ℝ n T (f x) (fun i => fderiv ℝ f x (v i)) := by
  rw [chain ht hf,Fintype.sum_eq_single (OrderedFinpartition.atomic n)]
  · change iteratedFDeriv ℝ n T (f x) (fun i =>
      iteratedFDeriv ℝ 1 f x (fun _ => v i)) = _
    simp only [iteratedFDeriv_one_apply]
  intro c hc
  rw [hz _ (lt_of_le_of_ne c.length_le (mt (maximal c) hc)),zero_apply]

theorem critical (ht : ContDiffAt ℝ ∞ T (f x)) (hf : ContDiffAt ℝ ∞ f x)
    (hg : ContDiffAt ℝ ∞ g x) (he : f x = g x)
    (hz : fderiv ℝ T (f x) = 0)
    (h : ∀ m < n, iteratedFDeriv ℝ m f x = iteratedFDeriv ℝ m g x) (v : Fin n → E) :
    iteratedFDeriv ℝ n (T ∘ f) x v = iteratedFDeriv ℝ n (T ∘ g) x v := by
  have ht' : ContDiffAt ℝ ∞ T (g x) := he ▸ ht
  rw [chain ht hf,chain ht' hg,← he]
  apply Finset.sum_congr rfl
  intro c _
  by_cases hl : c.length = 1
  · have hs : iteratedFDeriv ℝ c.length T (f x) = 0 := by
      rw [hl]
      ext m
      rw [iteratedFDeriv_one_apply,hz,zero_apply,zero_apply]
    rw [hs,zero_apply,zero_apply]
  congr 1
  funext i
  have hm := part_bound c i
  have hi := i.isLt
  rw [h _ (by omega)]

theorem inner (ht : ContDiffAt ℝ ∞ T (f x)) (hf : ContDiffAt ℝ ∞ f x)
    (hg : ContDiffAt ℝ ∞ g x) (he : f x = g x)
    (h : ∀ m < n, iteratedFDeriv ℝ m f x = iteratedFDeriv ℝ m g x) (v : Fin n → E) :
    iteratedFDeriv ℝ n (T ∘ f) x v - iteratedFDeriv ℝ n (T ∘ g) x v =
      fderiv ℝ T (f x) (iteratedFDeriv ℝ n f x v - iteratedFDeriv ℝ n g x v) := by
  let L := fderiv ℝ T (f x)
  have ht' : ContDiffAt ℝ ∞ T (g x) := he ▸ ht
  have hz : fderiv ℝ (T - ⇑L) (f x) = 0 := by
    rw [fderiv_sub (ht.differentiableAt (by simp)) L.differentiableAt,L.hasFDerivAt.fderiv]
    exact sub_self _
  have hh := critical (T := T - ⇑L) (ht.sub L.contDiff.contDiffAt) hf hg he hz h v
  rw [show (T - ⇑L) ∘ f = T ∘ f - L ∘ f from rfl,show (T - ⇑L) ∘ g = T ∘ g - L ∘ g from rfl,
    iteratedFDeriv_sub_apply ((ht.comp x hf).of_le (by simp))
      ((L.contDiff.contDiffAt.comp x hf).of_le (by simp)),
    iteratedFDeriv_sub_apply ((ht'.comp x hg).of_le (by simp))
      ((L.contDiff.contDiffAt.comp x hg).of_le (by simp)),
    L.iteratedFDeriv_comp_left hf (by simp),L.iteratedFDeriv_comp_left hg (by simp),
    sub_apply,sub_apply] at hh
  rw [map_sub]
  change iteratedFDeriv ℝ n (T ∘ f) x v - L (iteratedFDeriv ℝ n f x v) =
    iteratedFDeriv ℝ n (T ∘ g) x v - L (iteratedFDeriv ℝ n g x v) at hh
  rw [sub_eq_iff_eq_add.mp hh]
  unfold L
  abel

end MinkowskiBilliard.V3.Jets
