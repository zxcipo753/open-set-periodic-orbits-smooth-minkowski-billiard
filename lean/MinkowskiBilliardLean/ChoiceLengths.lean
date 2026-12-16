module

public import MinkowskiBilliardLean.MarkedLengths
public import MinkowskiBilliardLean.HighTable

/-! Choice of lengths in §7, including uniform lower bounds, small auxiliary totals and clearance for the contact theorem. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff
namespace MinkowskiBilliard

namespace Lengths
open Finset

variable {d : ℕ} {I : Type} [Fintype I] [DecidableEq I] {σ : Equiv.Perm I}

variable {B : Type} {A : B → Finset I} {i j : I} {S T : Finset I} {v : I → V d}
  {x y : I → ℝ}

variable [Fintype B] {D : B → Finset I} {c : B → I → ℝ} {L : B → ℝ}

theorem Marked.choose_lengths [Nonempty I] (h : Marked σ v A D c L) :
    ∃ lower : B → I → ℝ, (∀ b, ∀ i ∈ A b, L b*c b i/2 < lower b i ∧ 0 < lower b i) ∧
      ∀ ε : ℝ, 0 < ε → ∃ (y : I → ℝ) (Q : I → V d), Reference σ v Q y ∧
        (∀ b, total (A b) y = L b) ∧ total (auxSet A) y < ε ∧
        ∀ b, ∀ i ∈ A b, lower b i < y i := by
  obtain ⟨x,hz,ha,ht,hp⟩ := h.start
  let lower := fun b i => (max (L b*c b i/2) 0 + x i)/2
  have hl (b : B) (i : I) (hi : i ∈ A b) : max (L b*c b i/2) 0 < x i :=
    max_lt (hp b i hi).1 (hp b i hi).2
  refine ⟨lower,?_,?_⟩
  · intro b i hi
    exact max_lt_iff.mp (by unfold lower; linarith [hl b i hi])
  intro ε hε
  let U := {u : I → ℝ | total (auxSet A) u < ε ∧ ∀ b, ∀ i ∈ A b, lower b i < u i}
  have ho : IsOpen U := by
    apply isOpen_iff_mem_nhds.mpr
    intro u hu
    have hc := (total (auxSet A)).continuous_of_finiteDimensional.continuousAt (x := u)
    apply Eventually.and (hc.eventually (gt_mem_nhds hu.1))
    apply eventually_all.mpr
    intro b
    apply eventually_all.mpr
    intro i
    by_cases hi : i ∈ A b
    · exact ((continuous_apply i).continuousAt.eventually (lt_mem_nhds (hu.2 b i hi))).mono
        fun _ he _ => he
    exact Eventually.of_forall fun _ hk => False.elim (hi hk)
  have hu : x ∈ U := by
    have ht' : total (auxSet A) x = 0 := Finset.sum_eq_zero fun i hi => ha i (mem_aux.mp hi)
    exact ⟨ht'.symm ▸ hε,fun b i hi => by unfold lower; linarith [hl b i hi]⟩
  obtain ⟨z,hu',hp',hz',ht'⟩ := h.lists.positive hz ha (fun b i hi => (hp b i hi).2) ho hu
  obtain ⟨y,hy,hy',Q,hQ⟩ := h.lists.adjust hz' hp' ho hu'
  exact ⟨y,Q,hQ,fun b => (hy' b).trans ((ht' b).trans (ht b)),hy.1,hy.2⟩

variable {Q : I → V d}

omit [Fintype I] [DecidableEq I] in
theorem Reference.distinct (h : Reference σ v Q x) (hv : ∀ j, v j ≠ 0) : Injective Q := by
  intro a b he
  by_contra hab
  by_cases hn : a = σ b
  · subst a
    exact (smul_ne_zero (h.pos b).ne' (hv b)) ((h.chord b).symm.trans (sub_eq_zero.mpr he))
  exact h.clear a b hab hn (by rw [he,sub_self]; exact Submodule.zero_mem _)

omit [Fintype I] [DecidableEq I] in
theorem Reference.segment (h : Reference σ v Q x) (hv : ∀ j, v j ≠ 0) (a b : I) :
    Q a ∉ openSegment ℝ (Q b) (Q (σ b)) := by
  rw [openSegment_eq_image']
  rintro ⟨t,ht,he⟩
  have hn : Q (σ b) - Q b ≠ 0 := by rw [h.chord]; exact smul_ne_zero (h.pos b).ne' (hv b)
  have he' : t • (Q (σ b) - Q b) = Q a - Q b := by rw [← he,add_sub_cancel_left]
  have h₁ : a ≠ b := by
    rintro rfl
    rw [sub_self] at he'
    exact smul_ne_zero ht.1.ne' hn he'
  have h₂ : a ≠ σ b := by
    intro e
    rw [e] at he'
    exact ht.2.ne (smul_left_injective ℝ hn (he'.trans (one_smul ℝ _).symm))
  apply h.clear a b h₁ h₂
  rw [← he',h.chord,smul_smul]
  exact Submodule.mem_span_singleton.mpr ⟨_,rfl⟩

omit [Fintype I] [DecidableEq I] in
theorem Reference.contact (h : Reference σ v Q x) (g : I → V d → ℝ)
    (hg : ∀ i, ∀ᶠ y in 𝓝 (Q i), ContDiffAt ℝ ∞ (g i) y) (hz : ∀ i, g i (Q i) = 0)
    (ho : ∀ i, fderiv ℝ (g i) (Q i) (v i) < 0)
    (hi : ∀ i, 0 < fderiv ℝ (g (σ i)) (Q (σ i)) (v i)) : ContactData σ Q g := by
  have hv (i : I) : v i ≠ 0 := by
    intro he
    have hh := ho i
    rw [he,map_zero] at hh
    exact lt_irrefl _ hh
  refine ⟨h.distinct hv,h.segment hv,hg,hz,?_,?_⟩
  · intro i
    rw [h.chord,map_smul,smul_eq_mul]
    exact mul_neg_of_pos_of_neg (h.pos i) (ho i)
  · intro i
    rw [← neg_sub,h.chord,map_neg,neg_lt_zero,map_smul,smul_eq_mul]
    exact mul_pos (h.pos i) (hi i)

end Lengths
end MinkowskiBilliard
