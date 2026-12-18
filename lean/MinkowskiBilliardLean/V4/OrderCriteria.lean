module

public import MinkowskiBilliardLean.V4.Order4Generic
public import MinkowskiBilliardLean.V4.CurvatureRank
public import MinkowskiBilliardLean.V3.StationaryCriterion

/-! Sufficient and necessary action-jet criteria for `OrderLE F Ω s 4`, `OrderGE F Ω s 4`,
`ExactOrder F Ω s 4`, and `OrderGE F Ω s 5` on planar triangles.
Shared engine for `SharpGenericNorms`, `SharpGenericTables`, and `Proposition1` (`d = 2`). -/

@[expose] public section
noncomputable section
open Set Filter Topology Function Real
open scoped ContDiff
namespace MinkowskiBilliard.V4

open V3 V3.Planar V3.Triangle

/-! ### Part 1: Planar ray polarization for arbitrary-order Fréchet derivatives -/

/-- The `k`-th directional derivative along `t ↦ g (x + t • v)` equals `iteratedFDeriv ℝ k g x (fun _ => v)`. -/
theorem iteratedDeriv_line_eq {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    ∀ (k : ℕ) {g : E → ℝ} {x : E} (v : E),
    ContDiffAt ℝ ∞ g x →
    iteratedDeriv k (fun t : ℝ => g (x + t • v)) 0 = iteratedFDeriv ℝ k g x (fun _ => v)
  | 0, g, x, v, _ => by simp [iteratedDeriv_zero, iteratedFDeriv_zero_apply]
  | k + 1, g, x, v, hg => by
    rw [iteratedDeriv_succ']
    have hdiff : (fun t : ℝ => deriv (fun s : ℝ => g (x + s • v)) t) =ᶠ[𝓝 (0 : ℝ)]
        fun t : ℝ => fderiv ℝ g (x + t • v) v := by
      have hg1 : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ 1 g y :=
        (hg.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).eventually (by simp)
      have ht : Tendsto (fun t : ℝ => x + t • v) (𝓝 (0 : ℝ)) (𝓝 x) := by
        have h : ContinuousAt (fun t : ℝ => x + t • v) 0 :=
          continuousAt_const.add (continuousAt_id.smul continuousAt_const)
        simpa using h.tendsto
      filter_upwards [ht.eventually hg1] with t hgt
      have hline : HasDerivAt (fun s : ℝ => x + s • v) v t := by
        simpa using ((hasDerivAt_id' t).smul_const v).const_add x
      exact ((hgt.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t hline).deriv
    rw [hdiff.iteratedDeriv_eq k]
    have hfd_sm : ContDiffAt ℝ ∞ (fun y : E => fderiv ℝ g y v) x :=
      (hg.fderiv_right (by simp)).clm_apply contDiffAt_const
    rw [iteratedDeriv_line_eq k v hfd_sm]
    let ev : (E →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ v
    have hcomp : (fun y : E => fderiv ℝ g y v) = ev ∘ fderiv ℝ g := rfl
    rw [hcomp, ev.iteratedFDeriv_comp_left (hg.fderiv_right (m := ∞) (by simp)) (by simp)]
    change ev (iteratedFDeriv ℝ k (fderiv ℝ g) x (fun _ => v)) = _
    simp only [ev, ContinuousLinearMap.apply_apply, iteratedFDeriv_succ_apply_right]
    rfl

theorem iteratedDeriv_ray_eq {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → ℝ} (hg : ContDiffAt ℝ ∞ g 0) (v : E) (k : ℕ) :
    iteratedDeriv k (fun t : ℝ => g (t • v)) 0 = iteratedFDeriv ℝ k g 0 (fun _ => v) := by
  have := iteratedDeriv_line_eq k (x := (0 : E)) v hg
  simpa only [zero_add] using this

/-- Adjacent transposition invariance of `iteratedFDeriv ℝ k g x` for `C^k` functions. -/
theorem iteratedFDeriv_swap_adj {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    ∀ (k : ℕ) {g : E → ℝ} {x : E} (_ : ContDiffAt ℝ (k : ℕ∞ω) g x)
      (i : Fin k) (hi : i.val + 1 < k) (v : Fin k → E),
      iteratedFDeriv ℝ k g x (v ∘ Equiv.swap i ⟨i.val + 1, hi⟩) = iteratedFDeriv ℝ k g x v
  | 0, _, _, _, i, _, _ => i.elim0
  | 1, _, _, _, i, hi, _ => by omega
  | k + 2, g, x, hg, i, hi, v => by
    cases i using Fin.cases with
    | zero =>
      let ψ : E → ℝ := fun y => iteratedFDeriv ℝ k g y (Fin.tail (Fin.tail v))
      have hψ_sm : ContDiffAt ℝ (2 : ℕ∞ω) ψ x := by
        let ev : ContinuousMultilinearMap ℝ (fun _ : Fin k => E) ℝ →L[ℝ] ℝ :=
          ContinuousMultilinearMap.apply ℝ (fun _ : Fin k => E) ℝ (Fin.tail (Fin.tail v))
        exact ev.contDiff.contDiffAt.comp x
          (hg.iteratedFDeriv_right (m := (2 : ℕ∞ω)) (by norm_cast; omega))
      have h2 (u w : E) : iteratedFDeriv ℝ (k + 2) g x (Fin.cons u (Fin.cons w (Fin.tail (Fin.tail v)))) =
          fderiv ℝ (fderiv ℝ ψ) x u w := by
        have hev_eq : (fun y => fderiv ℝ ψ y w) =ᶠ[𝓝 x]
            fun y => iteratedFDeriv ℝ (k + 1) g y (Fin.cons w (Fin.tail (Fin.tail v))) := by
          have hg2 : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ((k + 2 : ℕ) : ℕ∞ω) g y := hg.eventually (WithTop.coe_injective.ne (ENat.natCast_ne_top (k + 2)))
          filter_upwards [hg2] with y hgy
          let ev : ContinuousMultilinearMap ℝ (fun _ : Fin k => E) ℝ →L[ℝ] ℝ :=
            ContinuousMultilinearMap.apply ℝ (fun _ : Fin k => E) ℝ (Fin.tail (Fin.tail v))
          have hcomp : ψ = ev ∘ iteratedFDeriv ℝ k g := rfl
          have hk_diff : DifferentiableAt ℝ (iteratedFDeriv ℝ k g) y :=
            (hgy.iteratedFDeriv_right (m := (1 : ℕ∞ω)) (by norm_cast; omega)).differentiableAt (by simp)
          rw [hcomp, fderiv_comp y ev.differentiableAt hk_diff, ev.hasFDerivAt.fderiv, ContinuousLinearMap.comp_apply]
          simp only [ev, ContinuousMultilinearMap.apply_apply, iteratedFDeriv_succ_apply_left,
            Fin.cons_zero, Fin.tail_cons]
        have hstep2 : fderiv ℝ (fderiv ℝ ψ) x u w = fderiv ℝ (fun y => fderiv ℝ ψ y w) x u := by
          let ev : (E →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ w
          have hcomp : (fun y => fderiv ℝ ψ y w) = ev ∘ fderiv ℝ ψ := rfl
          have hfd_diff : DifferentiableAt ℝ (fderiv ℝ ψ) x :=
            (hψ_sm.fderiv_right (m := (1 : ℕ∞ω)) (by norm_num)).differentiableAt (by simp)
          rw [hcomp, fderiv_comp x ev.differentiableAt hfd_diff, ev.hasFDerivAt.fderiv, ContinuousLinearMap.comp_apply]; rfl
        rw [hstep2, hev_eq.fderiv_eq]
        let ev : ContinuousMultilinearMap ℝ (fun _ : Fin (k + 1) => E) ℝ →L[ℝ] ℝ :=
          ContinuousMultilinearMap.apply ℝ (fun _ : Fin (k + 1) => E) ℝ (Fin.cons w (Fin.tail (Fin.tail v)))
        have hcomp : (fun y => iteratedFDeriv ℝ (k + 1) g y (Fin.cons w (Fin.tail (Fin.tail v)))) =
            ev ∘ iteratedFDeriv ℝ (k + 1) g := rfl
        have hk1_diff : DifferentiableAt ℝ (iteratedFDeriv ℝ (k + 1) g) x :=
          (hg.iteratedFDeriv_right (m := (1 : ℕ∞ω)) (by norm_cast; omega)).differentiableAt (by simp)
        rw [hcomp, fderiv_comp x ev.differentiableAt hk1_diff, ev.hasFDerivAt.fderiv, ContinuousLinearMap.comp_apply]
        simp only [ev, ContinuousMultilinearMap.apply_apply, iteratedFDeriv_succ_apply_left,
          Fin.cons_zero, Fin.tail_cons]
      have hv_eq : v = Fin.cons (v 0) (Fin.cons (v 1) (Fin.tail (Fin.tail v))) := by
        ext j; refine Fin.cases rfl (fun j' => Fin.cases rfl (fun j'' => rfl) j') j
      have h1eq : (⟨(0 : Fin (k + 2)).val + 1, hi⟩ : Fin (k + 2)) = 1 := by ext; simp
      have hsw_eq : v ∘ Equiv.swap 0 ⟨(0 : Fin (k + 2)).val + 1, hi⟩ =
          Fin.cons (v 1) (Fin.cons (v 0) (Fin.tail (Fin.tail v))) := by
        rw [h1eq]
        ext j; refine Fin.cases (by simp [Equiv.swap_apply_left]) (fun j' =>
          Fin.cases (by simp [Equiv.swap_apply_right]) (fun j'' => by
            have hne0 : j''.succ.succ ≠ (0 : Fin (k + 2)) := Fin.succ_ne_zero _
            have hne1 : j''.succ.succ ≠ (1 : Fin (k + 2)) := by
              intro h; have := congrArg Fin.val h; simp at this
            simp [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne hne0 hne1, Fin.tail]) j') j
      rw [hsw_eq, h2 (v 1) (v 0), hψ_sm.isSymmSndFDerivAt (by simp) (v 1) (v 0), ← h2 (v 0) (v 1), ← hv_eq]
    | succ i' =>
      have hi' : i'.val + 1 < k + 1 := by simp only [Fin.val_succ] at hi; omega
      have hsw_zero : (v ∘ Equiv.swap i'.succ ⟨i'.succ.val + 1, hi⟩) 0 = v 0 := by
        have h1 : (0 : Fin (k + 2)) ≠ i'.succ := (Fin.succ_ne_zero _).symm
        have h2 : (0 : Fin (k + 2)) ≠ ⟨i'.succ.val + 1, hi⟩ := by
          intro h; have := congrArg Fin.val h; simp at this
        change v (Equiv.swap i'.succ ⟨i'.succ.val + 1, hi⟩ 0) = v 0
        rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
      have hsw_tail : Fin.tail (v ∘ Equiv.swap i'.succ ⟨i'.succ.val + 1, hi⟩) =
          Fin.tail v ∘ Equiv.swap i' ⟨i'.val + 1, hi'⟩ := by
        ext j
        simp only [Fin.tail, Function.comp_apply]
        by_cases h1 : j = i'
        · subst h1; simp only [Equiv.swap_apply_left]; rfl
        · by_cases h2 : j = ⟨i'.val + 1, hi'⟩
          · subst h2
            have heq : (⟨i'.val + 1, hi'⟩ : Fin (k + 1)).succ = ⟨i'.succ.val + 1, hi⟩ := by ext; simp
            rw [heq, Equiv.swap_apply_right, Equiv.swap_apply_right]
          · have h1' : j.succ ≠ i'.succ := fun h => h1 (Fin.succ_injective _ h)
            have h2' : j.succ ≠ ⟨i'.succ.val + 1, hi⟩ := fun h => h2 (by
              ext; have := congrArg Fin.val h; simp at this; omega)
            rw [Equiv.swap_apply_of_ne_of_ne h1' h2', Equiv.swap_apply_of_ne_of_ne h1 h2]
      have hev_eq : (fun y => iteratedFDeriv ℝ (k + 1) g y (Fin.tail v ∘ Equiv.swap i' ⟨i'.val + 1, hi'⟩)) =ᶠ[𝓝 x]
          fun y => iteratedFDeriv ℝ (k + 1) g y (Fin.tail v) := by
        have hg1 : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ((k + 2 : ℕ) : ℕ∞ω) g y := hg.eventually (WithTop.coe_injective.ne (ENat.natCast_ne_top (k + 2)))
        filter_upwards [hg1] with y hgy
        exact iteratedFDeriv_swap_adj (k + 1) (hgy.of_le (by norm_cast; omega)) i' hi' (Fin.tail v)
      have happly (w : Fin (k + 1) → E) :
          iteratedFDeriv ℝ (k + 2) g x (Fin.cons (v 0) w) =
          fderiv ℝ (fun y => iteratedFDeriv ℝ (k + 1) g y w) x (v 0) := by
        let ev : ContinuousMultilinearMap ℝ (fun _ : Fin (k + 1) => E) ℝ →L[ℝ] ℝ :=
          ContinuousMultilinearMap.apply ℝ (fun _ : Fin (k + 1) => E) ℝ w
        have hcomp : (fun y => iteratedFDeriv ℝ (k + 1) g y w) = ev ∘ iteratedFDeriv ℝ (k + 1) g := rfl
        have hk1_diff : DifferentiableAt ℝ (iteratedFDeriv ℝ (k + 1) g) x :=
          (hg.iteratedFDeriv_right (m := (1 : ℕ∞ω)) (by norm_cast; omega)).differentiableAt (by simp)
        rw [hcomp, fderiv_comp x ev.differentiableAt hk1_diff, ev.hasFDerivAt.fderiv, ContinuousLinearMap.comp_apply]
        simp only [ev, ContinuousMultilinearMap.apply_apply, iteratedFDeriv_succ_apply_left,
          Fin.cons_zero, Fin.tail_cons]
      have hv1 : v ∘ Equiv.swap i'.succ ⟨i'.succ.val + 1, hi⟩ =
          Fin.cons (v 0) (Fin.tail v ∘ Equiv.swap i' ⟨i'.val + 1, hi'⟩) := by
        rw [← hsw_tail, ← hsw_zero, Fin.cons_self_tail]
      have hv2 : v = Fin.cons (v 0) (Fin.tail v) := (Fin.cons_self_tail v).symm
      rw [hv1, happly, hev_eq.fderiv_eq, ← happly, ← hv2]

/-- Bubble-sort invariance: any adjacent-swap-invariant function on `Fin k → Bool` depends only on
the count of `true` entries. -/
private theorem bool_count_eq_of_swap_adj {k : ℕ} {F : (Fin k → Bool) → ℝ}
    (hswap : ∀ (c : Fin k → Bool) (i : Fin k) (hi : i.val + 1 < k),
      F (c ∘ Equiv.swap i ⟨i.val + 1, hi⟩) = F c) :
    ∀ c : Fin k → Bool,
      F c = F (fun i : Fin k => decide (k - (Finset.univ.filter fun j => c j = true).card ≤ i.val)) := by
  let inv (c : Fin k → Bool) : ℕ :=
    (Finset.univ.filter fun p : Fin k × Fin k => p.1.val < p.2.val ∧ c p.1 = true ∧ c p.2 = false).card
  have hmain : ∀ n : ℕ, ∀ c : Fin k → Bool, inv c = n →
      F c = F (fun i : Fin k => decide (k - (Finset.univ.filter fun j => c j = true).card ≤ i.val)) := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro c hn
      by_cases h0 : n = 0
      · subst h0
        have hmono : ∀ i j : Fin k, i.val < j.val → c i = true → c j = true := by
          intro i j hij hci
          by_contra hcj
          have hcf : c j = false := Bool.eq_false_iff.mpr hcj
          have hmem : (i, j) ∈ Finset.univ.filter fun p : Fin k × Fin k => p.1.val < p.2.val ∧ c p.1 = true ∧ c p.2 = false :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij, hci, hcf⟩
          have hpos : 0 < inv c := Finset.card_pos.mpr ⟨(i, j), hmem⟩
          omega
        let m := (Finset.univ.filter fun j : Fin k => c j = true).card
        have hceq : c = fun i : Fin k => decide (k - m ≤ i.val) := by
          funext i
          by_cases hci : c i = true
          · have hsub : (Finset.univ.filter fun j : Fin k => i.val ≤ j.val) ⊆
                Finset.univ.filter fun j : Fin k => c j = true := by
              intro j hj
              rw [Finset.mem_filter] at hj ⊢
              refine ⟨Finset.mem_univ _, ?_⟩
              rcases lt_or_eq_of_le hj.2 with hlt | heq
              · exact hmono i j hlt hci
              · have : j = i := Fin.ext heq.symm; rw [this]; exact hci
            have hcard_ge : k - i.val ≤ m := by
              have hc1 : (Finset.univ.filter fun j : Fin k => i.val ≤ j.val).card = k - i.val := by
                have heq' : (Finset.univ.filter fun j : Fin k => i.val ≤ j.val) =
                    (Finset.Ico i.val k).attach.image fun a => ⟨a.1, (Finset.mem_Ico.mp a.2).2⟩ := by
                  ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
                    Finset.mem_attach, true_and, Subtype.exists, Finset.mem_Ico]
                  exact ⟨fun h => ⟨j.val, ⟨h, j.isLt⟩, rfl⟩, fun ⟨a, ⟨ha1, _⟩, ha2⟩ => by rw [← ha2]; exact ha1⟩
                rw [heq', Finset.card_image_of_injective _ (fun a b h => Subtype.ext (congrArg Fin.val h)),
                  Finset.card_attach, Nat.card_Ico]
              exact hc1 ▸ Finset.card_le_card hsub
            rw [hci]; symm; exact decide_eq_true (by omega)
          · have hcf : c i = false := Bool.eq_false_iff.mpr hci
            have hsub : (Finset.univ.filter fun j : Fin k => c j = true) ⊆
                Finset.univ.filter fun j : Fin k => i.val < j.val := by
              intro j hj
              rw [Finset.mem_filter] at hj ⊢
              refine ⟨Finset.mem_univ _, ?_⟩
              by_contra hle; push Not at hle
              rcases lt_or_eq_of_le hle with hlt | heq
              · have := hmono j i hlt hj.2; rw [this] at hcf; exact Bool.noConfusion hcf
              · have : j = i := Fin.ext heq; rw [this, hcf] at hj; exact Bool.noConfusion hj.2
            have hcard_lt : m ≤ k - (i.val + 1) := by
              have hc1 : (Finset.univ.filter fun j : Fin k => i.val < j.val).card = k - (i.val + 1) := by
                have heq' : (Finset.univ.filter fun j : Fin k => i.val < j.val) =
                    (Finset.Ico (i.val + 1) k).attach.image fun a => ⟨a.1, (Finset.mem_Ico.mp a.2).2⟩ := by
                  ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
                    Finset.mem_attach, true_and, Subtype.exists, Finset.mem_Ico]
                  exact ⟨fun h => ⟨j.val, ⟨h, j.isLt⟩, rfl⟩, fun ⟨a, ⟨ha1, _⟩, ha2⟩ => by rw [← ha2]; exact ha1⟩
                rw [heq', Finset.card_image_of_injective _ (fun a b h => Subtype.ext (congrArg Fin.val h)),
                  Finset.card_attach, Nat.card_Ico]
              exact hc1 ▸ Finset.card_le_card hsub
            rw [hcf]; symm; exact decide_eq_false (by omega)
        conv_lhs => rw [hceq]
      · have hpos : 0 < inv c := by omega
        obtain ⟨⟨a, b⟩, hab⟩ := Finset.card_pos.mp hpos
        rw [Finset.mem_filter] at hab
        have hex_adj : ∃ i : Fin k, ∃ hi : i.val + 1 < k, c i = true ∧ c ⟨i.val + 1, hi⟩ = false := by
          have : ∀ d : ℕ, ∀ x y : Fin k, y.val - x.val = d → x.val < y.val → c x = true → c y = false →
              ∃ i : Fin k, ∃ hi : i.val + 1 < k, c i = true ∧ c ⟨i.val + 1, hi⟩ = false := by
            intro d
            induction d with
            | zero => intro x y h1 h2; omega
            | succ d' ihd =>
              intro x y hd hlt hx hy
              by_cases h1 : x.val + 1 = y.val
              · exact ⟨x, by omega, hx, by rwa [show (⟨x.val + 1, by omega⟩ : Fin k) = y from Fin.ext h1]⟩
              · let mid : Fin k := ⟨x.val + 1, by omega⟩
                cases hcm : c mid with
                | false => exact ⟨x, by omega, hx, hcm⟩
                | true => exact ihd mid y (by dsimp only [mid]; omega) (by dsimp only [mid]; omega) hcm hy
          exact this (b.val - a.val) a b rfl hab.2.1 hab.2.2.1 hab.2.2.2
        obtain ⟨i, hi, hci, hci1⟩ := hex_adj
        let σ := Equiv.swap i ⟨i.val + 1, hi⟩
        let c' := c ∘ σ
        have hcard_eq : (Finset.univ.filter fun j => c' j = true).card =
            (Finset.univ.filter fun j => c j = true).card := by
          apply Finset.card_bij (fun j _ => σ j)
          · intro j hj; rw [Finset.mem_filter] at hj ⊢; exact ⟨Finset.mem_univ _, hj.2⟩
          · intro j1 _ j2 _ h; exact σ.injective h
          · intro j hj; refine ⟨σ.symm j, ?_, σ.apply_symm_apply j⟩
            rw [Finset.mem_filter] at hj ⊢; exact ⟨Finset.mem_univ _, by simp [c', hj.2]⟩
        have hinv_lt : inv c' < inv c := by
          let S := Finset.univ.filter fun p : Fin k × Fin k => p.1.val < p.2.val ∧ c p.1 = true ∧ c p.2 = false
          let S' := Finset.univ.filter fun p : Fin k × Fin k => p.1.val < p.2.val ∧ c' p.1 = true ∧ c' p.2 = false
          have hmap : S'.image (fun p => (σ p.1, σ p.2)) ⊆ S.erase (i, ⟨i.val + 1, hi⟩) := by
            intro q hq
            obtain ⟨⟨p1, p2⟩, hp, rfl⟩ := Finset.mem_image.mp hq
            rw [Finset.mem_filter] at hp
            rw [Finset.mem_erase, Finset.mem_filter]
            have hne_pair : (σ p1, σ p2) ≠ (i, ⟨i.val + 1, hi⟩) := by
              intro heq
              have h1 : σ p1 = i := congrArg Prod.fst heq
              have h2 : σ p2 = ⟨i.val + 1, hi⟩ := congrArg Prod.snd heq
              have hp1 : p1 = ⟨i.val + 1, hi⟩ := by have := congrArg σ h1; simpa [σ] using this
              have hp2 : p2 = i := by have := congrArg σ h2; simpa [σ] using this
              have := hp.2.1; rw [hp1, hp2] at this; simp at this
            refine ⟨hne_pair, Finset.mem_univ _, ?_, hp.2.2.1, hp.2.2.2⟩
            by_cases h1a : p1 = i
            · have : c' p1 = false := by rw [h1a]; simp [c', σ, hci1]
              rw [this] at hp; exact Bool.noConfusion hp.2.2.1
            · by_cases h1b : p1 = ⟨i.val + 1, hi⟩
              · have hp2_gt : i.val + 1 < p2.val := by have := hp.2.1; rw [h1b] at this; exact this
                have hp2_ne1 : p2 ≠ i := fun h => by rw [h] at hp2_gt; omega
                have hp2_ne2 : p2 ≠ ⟨i.val + 1, hi⟩ := fun h => by rw [h] at hp2_gt; exact lt_irrefl _ hp2_gt
                rw [h1b]; simp only [σ, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hp2_ne1 hp2_ne2]
                omega
              · by_cases h2a : p2 = i
                · have hp1_lt : p1.val < i.val := by have := hp.2.1; rw [h2a] at this; exact this
                  rw [h2a]; simp only [σ, Equiv.swap_apply_of_ne_of_ne h1a h1b, Equiv.swap_apply_left]
                  omega
                · by_cases h2b : p2 = ⟨i.val + 1, hi⟩
                  · have : c' p2 = true := by rw [h2b]; simp [c', σ, hci]
                    rw [this] at hp; exact Bool.noConfusion hp.2.2.2
                  · simp only [σ, Equiv.swap_apply_of_ne_of_ne h1a h1b, Equiv.swap_apply_of_ne_of_ne h2a h2b]
                    exact hp.2.1
          have hinj : Function.Injective (fun p : Fin k × Fin k => (σ p.1, σ p.2)) :=
            fun p q h => Prod.ext (σ.injective (congrArg Prod.fst h)) (σ.injective (congrArg Prod.snd h))
          have hmem_pair : (i, ⟨i.val + 1, hi⟩) ∈ S :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp, hci, hci1⟩
          calc inv c' = (S'.image (fun p => (σ p.1, σ p.2))).card := (Finset.card_image_of_injective _ hinj).symm
            _ ≤ (S.erase (i, ⟨i.val + 1, hi⟩)).card := Finset.card_le_card hmap
            _ < S.card := Finset.card_erase_lt_of_mem hmem_pair
        rw [← hswap c i hi, ih (inv c') (hn ▸ hinv_lt) c' rfl, hcard_eq]
  exact fun c => hmain (inv c) c rfl

/-- **Planar ray polarization**: if `g : P → ℝ` is smooth at `0` and all `k`-th directional
derivatives along rays vanish, then `iteratedFDeriv ℝ k g 0 = 0`. -/
theorem iteratedFDeriv_eq_zero_of_ray {g : P → ℝ} (hg : ContDiffAt ℝ ∞ g 0) (k : ℕ)
    (hray : ∀ v : P, iteratedDeriv k (fun t : ℝ => g (t • v)) 0 = 0) :
    iteratedFDeriv ℝ k g 0 = 0 := by
  let M := iteratedFDeriv ℝ k g 0
  let e : Bool → P := fun b => if b then !₂[0, 1] else !₂[1, 0]
  have hM_ray (v : P) : M (fun _ => v) = 0 := by
    rw [← iteratedDeriv_ray_eq hg v k]; exact hray v
  have hM_swap (c : Fin k → Bool) (i : Fin k) (hi : i.val + 1 < k) :
      M (fun j => e ((c ∘ Equiv.swap i ⟨i.val + 1, hi⟩) j)) = M (fun j => e (c j)) :=
    iteratedFDeriv_swap_adj k (hg.of_le (by simp)) i hi (fun j => e (c j))
  let a : ℕ → ℝ := fun m => M (fun i : Fin k => e (decide (k - m ≤ i.val)))
  have hM_count (c : Fin k → Bool) :
      M (fun j => e (c j)) = a (Finset.univ.filter fun j => c j = true).card :=
    bool_count_eq_of_swap_adj (F := fun c => M (fun j => e (c j))) hM_swap c
  have hpoly (t : ℝ) : ∑ m ∈ Finset.range (k + 1), (k.choose m : ℝ) * a m * t ^ m = 0 := by
    have hv_eq : (fun _ : Fin k => !₂[1, 0] + t • !₂[0, 1]) =
        fun _ : Fin k => ∑ b : Bool, (if b then t else 1) • e b := by
      funext _; simp [e]; abel
    have hexp : M (fun _ => !₂[1, 0] + t • !₂[0, 1]) =
        ∑ c : Fin k → Bool, (∏ j : Fin k, if c j then t else 1) * M (fun j => e (c j)) := by
      rw [hv_eq, ContinuousMultilinearMap.map_sum_finset]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [ContinuousMultilinearMap.map_smul_univ]; simp [smul_eq_mul]
    have h0 : ∑ c : Fin k → Bool, (∏ j : Fin k, if c j then t else 1) * M (fun j => e (c j)) = 0 := by
      rw [← hexp]; exact hM_ray (!₂[1, 0] + t • !₂[0, 1])
    have hgroup : ∑ c : Fin k → Bool, (∏ j : Fin k, if c j then t else 1) * M (fun j => e (c j)) =
        ∑ m ∈ Finset.range (k + 1), (k.choose m : ℝ) * a m * t ^ m := by
      have hpart : ∀ c : Fin k → Bool, (Finset.univ.filter fun j => c j = true).card ∈ Finset.range (k + 1) :=
        fun c => Finset.mem_range.mpr (Nat.lt_succ_of_le (by
          simpa using Finset.card_le_univ (Finset.univ.filter fun j => c j = true)))
      rw [← Finset.sum_fiberwise_of_maps_to (fun c _ => hpart c)]
      refine Finset.sum_congr rfl fun m hm => ?_
      have hterm : ∀ c ∈ Finset.univ.filter (fun c : Fin k → Bool => (Finset.univ.filter fun j => c j = true).card = m),
          (∏ j : Fin k, if c j then t else 1) * M (fun j => e (c j)) = a m * t ^ m := by
        intro c hc
        rw [Finset.mem_filter] at hc
        rw [hM_count c, hc.2]
        have hprod : (∏ j : Fin k, if c j then t else 1) = t ^ m := by
          rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun j => c j = true)]
          have h1 : ∏ j ∈ Finset.univ.filter (fun j => c j = true), (if c j then t else 1) = t ^ m := by
            calc ∏ j ∈ Finset.univ.filter (fun j => c j = true), (if c j then t else 1)
                = ∏ _j ∈ Finset.univ.filter (fun j => c j = true), t :=
                  Finset.prod_congr rfl fun j hj => by rw [(Finset.mem_filter.mp hj).2]; rfl
              _ = t ^ (Finset.univ.filter fun j => c j = true).card := Finset.prod_const t
              _ = t ^ m := by rw [hc.2]
          have h2 : ∏ j ∈ Finset.univ.filter (fun j => ¬ c j = true), (if c j then t else 1) = 1 :=
            Finset.prod_eq_one fun j hj => by
              have : c j = false := Bool.eq_false_iff.mpr (Finset.mem_filter.mp hj).2
              simp [this]
          rw [h1, h2, mul_one]
        rw [hprod]; ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
      have hcard_fib : (Finset.univ.filter (fun c : Fin k → Bool =>
          (Finset.univ.filter fun j => c j = true).card = m)).card = k.choose m := by
        let f : (Fin k → Bool) → Finset (Fin k) := fun c => Finset.univ.filter fun j => c j = true
        have hbij : (Finset.univ.filter (fun c : Fin k → Bool => (f c).card = m)).card =
            (Finset.powersetCard m (Finset.univ : Finset (Fin k))).card := by
          apply Finset.card_bij (fun c _ => f c)
          · intro c hc; rw [Finset.mem_filter] at hc
            exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hc.2⟩
          · intro c1 _ c2 _ h
            funext j
            have := Finset.ext_iff.mp h j
            simp only [f, Finset.mem_filter, Finset.mem_univ, true_and] at this
            cases h1 : c1 j <;> cases h2 : c2 j <;> simp_all
          · intro S hS
            rw [Finset.mem_powersetCard] at hS
            refine ⟨fun j => decide (j ∈ S), ?_, ?_⟩
            · rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
              have heqS : f (fun j => decide (j ∈ S)) = S := by ext j; simp [f]
              rw [heqS]; exact hS.2
            · ext j; simp [f]
        rw [hbij, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
      rw [hcard_fib]; ring
    linarith
  have ha_zero : ∀ m ≤ k, a m = 0 := by
    let Ppoly : Polynomial ℝ := ∑ m ∈ Finset.range (k + 1), Polynomial.C ((k.choose m : ℝ) * a m) * Polynomial.X ^ m
    have hPeval (t : ℝ) : Ppoly.eval t = 0 := by
      simp only [Ppoly, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
        Polynomial.eval_X]
      exact hpoly t
    have hP0 : Ppoly = 0 := by
      by_contra hne
      have hfin : (Set.univ : Set ℝ).Infinite := Set.infinite_univ
      have hsub : (Set.univ : Set ℝ) ⊆ (Ppoly.roots.toFinset : Set ℝ) := fun t _ => by
        rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hne, Polynomial.IsRoot.def]
        exact hPeval t
      exact hfin ((Ppoly.roots.toFinset.finite_toSet).subset hsub)
    intro m hm
    have hcoeff : Ppoly.coeff m = 0 := by rw [hP0, Polynomial.coeff_zero]
    simp only [Ppoly, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow] at hcoeff
    rw [Finset.sum_ite_eq (Finset.range (k + 1)) m, ite_eq_left (Finset.mem_range.mpr (Nat.lt_succ_of_le hm))] at hcoeff
    exact (mul_eq_zero.mp hcoeff).resolve_left (Nat.cast_ne_zero.mpr (Nat.choose_pos hm).ne')
  apply ContinuousMultilinearMap.ext
  intro v
  have hv_eq : v = fun j : Fin k => ∑ b : Bool, (if b then v j 1 else v j 0) • e b := by
    funext j; ext l; rcases fin2_cases' l with rfl | rfl <;> simp [e]
  rw [hv_eq, ContinuousMultilinearMap.map_sum_finset]
  apply Finset.sum_eq_zero
  intro c _
  rw [ContinuousMultilinearMap.map_smul_univ, hM_count c,
    ha_zero _ (by simpa using Finset.card_le_univ (Finset.univ.filter fun j => c j = true)), smul_zero]

/-! ### Part 2: Necessary order-4 bound (`R5 ≠ 0 → OrderLE F Ω s 4`) -/

/-- If `R5 X b d x1 x2 x3 ≠ 0` along some ray `v : P`, then `OrderLE F Ω s 4`. -/
theorem orderLE_four_of_R5_ne {F : Gauge 2} {Ω : Set P} {s : State 2} {b : Axis} {f : Arcs}
    (hF : SmoothNorm F) (hΩ : Domain Ω) (hs : s ∈ triangles F Ω)
    (hg : LocalGraphs F Ω s b f)
    (hR5 : ∃ v : P,
      let X := atContact F Ω s
      let d : Jet5 := fun i k => iteratedDeriv (k.val + 1) (f i) 0
      let dv := dDiag X b d
      let ev := eEdge b d
      let x1 := linFormVec dv ev v
      let x2 := solveBlock4 dv ev (-rhs2 X b d x1)
      let x3 := solveBlock4 dv ev (-rhs3 X b d x1 x2)
      R5 X b d x1 x2 x3 ≠ 0) :
    OrderLE F Ω s 4 := by
  by_contra hn4
  obtain ⟨u, hu0, hu_sm, hfree, hstat⟩ := order4_surface hF hΩ hs hn4 hg
  obtain ⟨_, hed_ne, hcurv_t, _⟩ := triangle_curv_signs hF hΩ hs hg
  have hrav := ray_action_vanish (fun i => (hg i).2.1) (fun i => (hg i).2.2.1.self_of_nhds)
    hu0 hu_sm hfree hstat (fun j => (hcurv_t j).ne) hed_ne
  obtain ⟨v, hv⟩ := hR5
  exact hv (hrav.2.2 v).2.2

/-! ### Part 3: Sufficient action-jet criteria (`OrderGE F Ω s 4`, `ExactOrder F Ω s 4`, `OrderGE F Ω s 5`) -/

/-- Core criterion: if `rank1` holds and `R3 = R4 = 0` (resp. `R3 = R4 = R5 = 0`), then
`OrderGE F Ω s 4` (resp. `OrderGE F Ω s 5`). -/
theorem orderGE_of_action_jets {F : Gauge 2} {Ω : Set P} {s : State 2} {b : Axis} {f : Arcs}
    (hF : SmoothNorm F) (hΩ : Domain Ω) (hs : s ∈ triangles F Ω)
    (hg : LocalGraphs F Ω s b f)
    (hrank1 : ∀ j : Fin 3,
      let d : Jet5 := fun i k => iteratedDeriv (k.val + 1) (f i) 0
      let dv := dDiag (atContact F Ω s) b d
      let ev := eEdge b d
      schurDiag dv ev j = Moff dv ev j * Moff dv ev (j - 1) / Moff dv ev (j + 1))
    (r : ℕ) (hr : r = 3 ∨ r = 4)
    (hR34 : ∀ v : P,
      let X := atContact F Ω s
      let d : Jet5 := fun i k => iteratedDeriv (k.val + 1) (f i) 0
      let dv := dDiag X b d
      let ev := eEdge b d
      let x1 := linFormVec dv ev v
      let x2 := solveBlock4 dv ev (-rhs2 X b d x1)
      let x3 := solveBlock4 dv ev (-rhs3 X b d x1 x2)
      R3 X b d x1 = 0 ∧ R4 X b d x1 x2 = 0 ∧ (r = 4 → R5 X b d x1 x2 x3 = 0)) :
    OrderGE F Ω s (r + 1) := by
  let X := atContact F Ω s
  let d : Jet5 := fun i k => iteratedDeriv (k.val + 1) (f i) 0
  let dv := dDiag X b d
  let ev := eEdge b d
  obtain ⟨hnc_ne, hed_ne, hcurv_t, _⟩ := triangle_curv_signs hF hΩ hs hg
  have hM_ne (j : Fin 3) : Moff dv ev j ≠ 0 :=
    div_ne_zero (mul_ne_zero (neg_ne_zero.mpr (hed_ne (j, false))) (hed_ne (j, true))) (hcurv_t j).ne
  have hS2_ne : schurDiag dv ev 2 ≠ 0 := by
    rw [hrank1 2]
    exact div_ne_zero (mul_ne_zero (hM_ne 2) (hM_ne (2 - 1))) (hM_ne (2 + 1))
  let A : Wall Ω (cycle F Ω s 0).1 := wallOfGraphAt (hg (0, false))
  let B : Wall Ω (cycle F Ω s 1).1 := wallOfGraphAt (hg (1, false))
  let C : Wall Ω (cycle F Ω s 2).1 := wallOfGraphAt (hg (2, false))
  have ha := cycle_step hs 0
  have hb := cycle_step hs 1
  have hc := cycle_step hs 2
  have hL_sm : ContDiffAt ℝ ∞ (length F A B C) 0 := length_smooth hF ha hb hc A B C
  let toThree : P × ℝ →L[ℝ] Three 2 :=
    (ContinuousLinearMap.pi fun _ : Fin 1 => (EuclideanSpace.proj (0 : Fin 2) : P →L[ℝ] ℝ).comp
      (ContinuousLinearMap.fst ℝ P ℝ)).prod
    ((ContinuousLinearMap.pi fun _ : Fin 1 => (EuclideanSpace.proj (1 : Fin 2) : P →L[ℝ] ℝ).comp
      (ContinuousLinearMap.fst ℝ P ℝ)).prod
     (ContinuousLinearMap.pi fun _ : Fin 1 => ContinuousLinearMap.snd ℝ P ℝ))
  let e2 : Three 2 := (0, 0, fun _ => 1)
  let posPt (p : P × ℝ) (j : Fin 3) : P :=
    arc (X (j, false)) (b (j, false)) (f (j, false))
      (if j = 0 then p.1 0 else if j = 1 then p.1 1 else p.2)
  let chordVec (p : P × ℝ) (j : Fin 3) : P := posPt p (j + 1) - posPt p j
  let momPt (p : P × ℝ) (j : Fin 3) : P := momVector F (chordVec p j)
  let Q : P × ℝ → Six := fun p i => match i with
    | (j, false) => if j = 0 then p.1 0 else if j = 1 then p.1 1 else p.2
    | (j, true) => param (X (j, true)) (b (j, true)) (momPt p j)
  have h10 : ((1 : Fin 3) = 0) = False := by decide
  have h20 : ((2 : Fin 3) = 0) = False := by decide
  have h21 : ((2 : Fin 3) = 1) = False := by decide
  have hpos0 (j : Fin 3) : posPt 0 j = X (j, false) := by
    rcases fin3_cases' j with rfl | rfl | rfl <;> simp [posPt, arc, (hg _).2.1, h10, h20, h21]
  have hchord0 (j : Fin 3) : chordVec 0 j = sides F Ω s j := by
    simp only [chordVec, hpos0, sides, X, atContact_false_eq]
  have hchord0_ne (j : Fin 3) : chordVec 0 j ≠ 0 := by
    rw [hchord0 j]
    obtain ⟨r', hr', heq⟩ := sides_eq hs j
    rw [heq]; exact smul_ne_zero hr'.ne' (unit_ne_zero (cycle_step hs j).1.2.1)
  have hmom0 (j : Fin 3) : momPt 0 j = X (j, true) := by
    simp only [momPt, hchord0 j]
    obtain ⟨r', hr', heq⟩ := sides_eq hs j
    rw [heq, momVector, momentum_smul_pos hF (unit_ne_zero (cycle_step hs j).1.2.1) hr']
    rfl
  have hpos_sm (j : Fin 3) : ContDiffAt ℝ ∞ (fun p => posPt p j) 0 := by
    have hc_sm : ContDiffAt ℝ ∞ (fun p : P × ℝ => if j = 0 then p.1 0 else if j = 1 then p.1 1 else p.2) 0 := by
      rcases fin3_cases' j with rfl | rfl | rfl
      · exact (EuclideanSpace.proj (0 : Fin 2) : P →L[ℝ] ℝ).contDiff.contDiffAt.comp 0 contDiffAt_fst
      · exact (EuclideanSpace.proj (1 : Fin 2) : P →L[ℝ] ℝ).contDiff.contDiffAt.comp 0 contDiffAt_fst
      · exact contDiffAt_snd
    have hc0 : (if j = 0 then (0 : P × ℝ).1 0 else if j = 1 then (0 : P × ℝ).1 1 else (0 : P × ℝ).2) = 0 := by
      rcases fin3_cases' j with rfl | rfl | rfl <;> simp [h10, h20, h21]
    exact contDiffAt_const.add ((hc_sm.smul contDiffAt_const).add
      (((show ContDiffAt ℝ ∞ (f (j, false)) _ by rw [hc0]; exact (hg (j, false)).2.2.1.self_of_nhds).comp 0 hc_sm).smul
        contDiffAt_const))
  have hchord_sm (j : Fin 3) : ContDiffAt ℝ ∞ (fun p => chordVec p j) 0 :=
    (hpos_sm (j + 1)).sub (hpos_sm j)
  have hmom_sm (j : Fin 3) : ContDiffAt ℝ ∞ (fun p => momPt p j) 0 := by
    have hfd : ContDiffAt ℝ ∞ (fun p : P × ℝ => fderiv ℝ (F : P → ℝ) (chordVec p j)) 0 :=
      (((hF.2.2 _ (hchord0_ne j)).1).fderiv_right (by simp)).comp (0 : P × ℝ) (hchord_sm j)
    exact (InnerProductSpace.toDual ℝ P).symm.contDiff.contDiffAt.comp (0 : P × ℝ) hfd
  have hQ0 : Q 0 = 0 := by
    funext ⟨j, m⟩; cases m with
    | false => rcases fin3_cases' j with rfl | rfl | rfl <;> simp [Q, h10, h20, h21]
    | true => simp [Q, hmom0, param]
  have hQ_sm : ContDiffAt ℝ ∞ Q 0 := by
    apply contDiffAt_pi.mpr; rintro ⟨j, m⟩
    cases m with
    | false =>
      rcases fin3_cases' j with rfl | rfl | rfl
      · exact (EuclideanSpace.proj (0 : Fin 2) : P →L[ℝ] ℝ).contDiff.contDiffAt.comp 0 contDiffAt_fst
      · exact (EuclideanSpace.proj (1 : Fin 2) : P →L[ℝ] ℝ).contDiff.contDiffAt.comp 0 contDiffAt_fst
      · exact contDiffAt_snd
    | true => exact (param_smooth (X (j, true)) (b (j, true))).contDiffAt.comp 0 (hmom_sm j)
  let Qcontact (p : P × ℝ) : V3.Planar.ContactData :=
    fun q => ![Q p q.1, f q.1 (Q p q.1), deriv (f q.1) (Q p q.1)] q.2
  obtain ⟨H, hH, _, hbH, hmH⟩ := polar_support hF
  have hmom_arc (j : Fin 3) : ∀ᶠ p in 𝓝 (0 : P × ℝ),
      chordVec p j ≠ 0 ∧
      arc (X (j, true)) (b (j, true)) (f (j, true)) (Q p (j, true)) = momPt p j ∧
      rows X b (Qcontact p) (j, true) = 0 := by
    have hch_ne : ∀ᶠ p in 𝓝 (0 : P × ℝ), chordVec p j ≠ 0 :=
      (hchord_sm j).continuousAt.eventually_ne (hchord0_ne j)
    have hmt : Tendsto (fun p => momPt p j) (𝓝 0) (𝓝 (X (j, true))) :=
      (hmom_sm j).continuousAt.tendsto.mono_right (by rw [hmom0 j])
    filter_upwards [hch_ne, hmt.eventually (hg (j, true)).localArc] with p hne hl
    have hu_unit : F (normalized F (chordVec p j)) = 1 := hF.unit hne
    have hmem_ball : momPt p j ∈ frontier (Polar.ball H) := by
      have heq_m : momPt p j = momVector F (normalized F (chordVec p j)) := by
        simp only [momPt, momVector, hF.momentum_unit hne]
      rw [heq_m]; exact (Polar.ball_frontier hH).mpr (hmH _ hu_unit).1
    have hmem_dual : momPt p j ∈ frontier (dualBody F) := by rw [hbH]; exact hmem_ball
    have hloc := hl hmem_dual
    have harc_eq : arc (X (j, true)) (b (j, true)) (f (j, true)) (Q p (j, true)) = momPt p j := hloc.atPoint
    refine ⟨hne, harc_eq, ?_⟩
    have hdef : Defining (Polar.ball H) (momPt p j) (Polar.level H) := by
      have heq_m : momPt p j = momVector F (normalized F (chordVec p j)) := by
        simp only [momPt, momVector, hF.momentum_unit hne]
      rw [heq_m]; exact Polar.level_defining hH (hmH _ hu_unit).1
    have hloc' : LocalArc (frontier (Polar.ball H)) (atContact F Ω s (j, true)) (b (j, true))
        (f (j, true)) (momPt p j) := by
      rw [← hbH]; exact hloc
    have htan := hloc'.tangent hdef
    have hfd_H : fderiv ℝ (Polar.level H) (momPt p j) = innerSL ℝ (normalized F (chordVec p j)) := by
      have heq_m : momPt p j = momVector F (normalized F (chordVec p j)) := by
        simp only [momPt, momVector, hF.momentum_unit hne]
      rw [heq_m, Polar.level_deriv hH (unit_ne_zero (hmH _ hu_unit).1), (hmH _ hu_unit).2]
    rw [hfd_H, innerSL_apply_apply] at htan
    have hperp : inner ℝ (velocity (b (j, true)) (deriv (f (j, true)) (Q p (j, true)))) (chordVec p j) = 0 := by
      rw [real_inner_comm]
      have hsc : chordVec p j = F (chordVec p j) • normalized F (chordVec p j) := by
        simp [normalized, smul_smul, mul_inv_cancel₀ (hF.pos hne).ne']
      rw [hsc, real_inner_smul_left, htan, mul_zero]
    have hpt_f (r : Fin 3) : point X b (Qcontact p) (r, false) = posPt p r := rfl
    simp only [rows, sign, forward, back, ↓reduceIte, hpt_f, Qcontact, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons, one_mul]
    exact hperp
  have hL_stat : fderiv ℝ (length F A B C) 0 = 0 := by
    have hBA : B.pt 0 - A.pt 0 = sides F Ω s 0 := by rw [B.base, A.base]; rfl
    have hCB : C.pt 0 - B.pt 0 = sides F Ω s 1 := by rw [C.base, B.base]; rfl
    have hAC : A.pt 0 - C.pt 0 = sides F Ω s 2 := by rw [A.base, C.base]; rfl
    have hfd0 := length_deriv hF A.smooth.self_of_nhds.1 B.smooth.self_of_nhds.1 C.smooth.self_of_nhds.1
      (by rw [hBA, ← hchord0 0]; exact hchord0_ne 0)
      (by rw [hCB, ← hchord0 1]; exact hchord0_ne 1)
      (by rw [hAC, ← hchord0 2]; exact hchord0_ne 2)
    have hm_eq (j : Fin 3) : momentum F (sides F Ω s j) = momentum F (cycle F Ω s j).2 := by
      obtain ⟨r', hr', heq⟩ := sides_eq hs j
      rw [heq, momentum_smul_pos hF (unit_ne_zero (cycle_step hs j).1.2.1) hr']
    have hA0 : force A 0 (momentum F (A.pt 0 - C.pt 0)) (momentum F (B.pt 0 - A.pt 0)) = 0 := by
      rw [hAC, hBA, hm_eq 2, hm_eq 0]
      exact force_zero hΩ hc (by simpa [show (2 : Fin 3) + 1 = 0 by decide] using A.base) A.smooth
    have hB0 : force B 0 (momentum F (B.pt 0 - A.pt 0)) (momentum F (C.pt 0 - B.pt 0)) = 0 := by
      rw [hBA, hCB, hm_eq 0, hm_eq 1]
      exact force_zero hΩ ha B.base B.smooth
    have hC0 : force C 0 (momentum F (C.pt 0 - B.pt 0)) (momentum F (A.pt 0 - C.pt 0)) = 0 := by
      rw [hCB, hAC, hm_eq 1, hm_eq 2]
      exact force_zero hΩ hb C.base C.smooth
    change fderiv ℝ (length F A B C) (0, 0, 0) = 0
    rw [hfd0, hA0, hB0, hC0]
    apply ContinuousLinearMap.ext; intro ⟨x, y, z⟩
    simp [combine]
  have hL_deriv_eq : ∀ᶠ p in 𝓝 (0 : P × ℝ),
      fderiv ℝ (length F A B C) (toThree p) (fun _ => 1, 0, 0) =
        rows X b (Qcontact p) (0, false) ∧
      fderiv ℝ (length F A B C) (toThree p) (0, fun _ => 1, 0) =
        rows X b (Qcontact p) (1, false) ∧
      fderiv ℝ (length F A B C) (toThree p) (0, 0, fun _ => 1) =
        rows X b (Qcontact p) (2, false) := by
    have hf_sm_ev (j : Fin 3) : ∀ᶠ p in 𝓝 (0 : P × ℝ),
        ContDiffAt ℝ ∞ (f (j, false)) (if j = 0 then p.1 0 else if j = 1 then p.1 1 else p.2) := by
      have ht : Tendsto (fun p : P × ℝ => if j = 0 then p.1 0 else if j = 1 then p.1 1 else p.2) (𝓝 0) (𝓝 0) := by
        rcases fin3_cases' j with rfl | rfl | rfl
        · change Tendsto ((EuclideanSpace.proj (0 : Fin 2) : P →L[ℝ] ℝ) ∘ Prod.fst) (𝓝 0) (𝓝 0)
          simpa using ((EuclideanSpace.proj (0 : Fin 2) : P →L[ℝ] ℝ).continuous.comp continuous_fst).continuousAt (x := (0 : P × ℝ)) |>.tendsto
        · change Tendsto ((EuclideanSpace.proj (1 : Fin 2) : P →L[ℝ] ℝ) ∘ Prod.fst) (𝓝 0) (𝓝 0)
          simpa using ((EuclideanSpace.proj (1 : Fin 2) : P →L[ℝ] ℝ).continuous.comp continuous_fst).continuousAt (x := (0 : P × ℝ)) |>.tendsto
        · simpa using continuous_snd.continuousAt (x := (0 : P × ℝ)) |>.tendsto
      exact ht.eventually (hg (j, false)).2.2.1
    filter_upwards [eventually_all.mpr hmom_arc, eventually_all.mpr hf_sm_ev] with p hma hfs
    have hwall_sm (j : Fin 3) (W : Wall Ω (cycle F Ω s j).1) (hW : W = wallOfGraphAt (hg (j, false))) :
        ContDiffAt ℝ ∞ W.pt (fun _ => Q p (j, false)) := by
      subst hW
      let qj : U 2 := fun _ => Q p (j, false)
      have hpr : ContDiffAt ℝ ∞ (fun y : U 2 => y 0) qj :=
        (ContinuousLinearMap.proj (0 : Fin 1) : U 2 →L[ℝ] ℝ).contDiff.contDiffAt
      exact contDiffAt_const.add ((hpr.smul contDiffAt_const).add (((hfs j).comp qj hpr).smul contDiffAt_const))
    have hfd := length_deriv hF (hwall_sm 0 A rfl) (hwall_sm 1 B rfl) (hwall_sm 2 C rfl)
      (hma 0).1 (hma 1).1 (hma 2).1
    have hderiv_wall (j : Fin 3) (W : Wall Ω (cycle F Ω s j).1) (hW : W = wallOfGraphAt (hg (j, false))) :
        fderiv ℝ W.pt (fun _ => Q p (j, false)) (fun _ => 1) =
        velocity (b (j, false)) (deriv (f (j, false)) (Q p (j, false))) := by
      subst hW
      have h1 : HasDerivAt (arc (X (j, false)) (b (j, false)) (f (j, false)))
          (velocity (b (j, false)) (deriv (f (j, false)) (Q p (j, false))))
          (Q p (j, false)) :=
        arc_deriv _ _ (hfs j)
      have h2 := h1.hasFDerivAt.comp (fun _ : Fin 1 => Q p (j, false))
        (ContinuousLinearMap.proj (0 : Fin 1) : U 2 →L[ℝ] ℝ).hasFDerivAt
      have heq := congrArg (fun L : U 2 →L[ℝ] P => L (fun _ => 1)) h2.fderiv
      have hfun : (wallOfGraphAt (hg (j, false))).pt =
          arc (X (j, false)) (b (j, false)) (f (j, false)) ∘ ⇑(ContinuousLinearMap.proj (0 : Fin 1) : U 2 →L[ℝ] ℝ) := rfl
      rw [hfun]
      simpa [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply] using heq
    have hrow_eval (j : Fin 3) :
        (momentum F (chordVec p (j - 1)) - momentum F (chordVec p j))
          (velocity (b (j, false)) (deriv (f (j, false)) (Q p (j, false)))) =
        rows X b (Qcontact p) (j, false) := by
      have hpt_t (r : Fin 3) : point X b (Qcontact p) (r, true) = momPt p r := (hma r).2.1
      simp only [rows, sign, forward, back, Bool.false_eq_true, ↓reduceIte, hpt_t, Qcontact,
        Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, neg_one_mul, sub_apply]
      rw [← mom_apply, ← mom_apply, inner_sub_right, real_inner_comm (velocity _ _),
        real_inner_comm (velocity _ _)]
      simp only [momPt]; ring
    have hto : toThree p = (fun _ => Q p (0, false), fun _ => Q p (1, false), fun _ => Q p (2, false)) := by
      simp [toThree, Q, h10, h20, h21]
    rw [hto]
    refine ⟨?_, ?_, ?_⟩
    · have h0 := congrArg (fun L => L (fun _ => 1, 0, 0)) hfd
      simp only [combine, force, add_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', map_zero, add_zero] at h0
      rw [hderiv_wall 0 A rfl] at h0
      simpa [show (0 : Fin 3) - 1 = 2 by decide] using h0.trans (hrow_eval 0)
    · have h1 := congrArg (fun L => L (0, fun _ => 1, 0)) hfd
      simp only [combine, force, add_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', map_zero, zero_add, add_zero] at h1
      rw [hderiv_wall 1 B rfl] at h1
      simpa [show (1 : Fin 3) - 1 = 0 by decide] using h1.trans (hrow_eval 1)
    · have h2 := congrArg (fun L => L (0, 0, fun _ => 1)) hfd
      simp only [combine, force, add_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', map_zero, zero_add] at h2
      rw [hderiv_wall 2 C rfl] at h2
      simpa [show (2 : Fin 3) - 1 = 1 by decide] using h2.trans (hrow_eval 2)
  have hrow0 : ∀ i : Idx, row0 X b d i = 0 := by
    intro i
    have hrow_at0 : rows X b (Qcontact 0) i = 0 := by
      rcases i with ⟨j, m⟩; cases m with
      | true => exact (hmom_arc j).self_of_nhds.2.2
      | false =>
        have hst := hL_deriv_eq.self_of_nhds
        have h0 : fderiv ℝ (length F A B C) (toThree 0) = 0 := by
          rw [map_zero]; exact hL_stat
        rcases fin3_cases' j with rfl | rfl | rfl
        · have := hst.1; rw [h0] at this; simp at this; exact this.symm
        · have := hst.2.1; rw [h0] at this; simp at this; exact this.symm
        · have := hst.2.2; rw [h0] at this; simp at this; exact this.symm
    have heq0 : row0 X b d i = rows X b (Qcontact 0) i := by
      unfold row0 Tvec rows point Qcontact
      simp only [d, Fin.val_zero, zero_add, iteratedDeriv_one, hQ0, Pi.zero_apply,
        (hg _).2.1, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, zero_smul, add_zero]
    rw [heq0, hrow_at0]
  -- Step 1: Solve `∂L/∂z = 0` for `z = zFn y` using `ContDiffAt.localInverse` on `Ψ (y, z) = (y, ∂L/∂z)`
  let Ψ : P × ℝ → P × ℝ := fun p => (p.1, fderiv ℝ (length F A B C) (toThree p) e2)
  have hΨ0 : Ψ 0 = 0 := by
    change ((0 : P), fderiv ℝ (length F A B C) (toThree 0) e2) = (0, 0)
    exact Prod.ext rfl (by rw [map_zero, hL_stat]; rfl)
  have hΨ_sm : ContDiffAt ℝ ∞ Ψ 0 :=
    contDiffAt_fst.prodMk ((((show ContDiffAt ℝ ∞ (fderiv ℝ (length F A B C)) (toThree 0) by
      rw [map_zero]; exact hL_sm.fderiv_right (by simp)).comp 0 toThree.contDiff.contDiffAt)).clm_apply contDiffAt_const)
  have hΨ_inj : ∀ w : P × ℝ, fderiv ℝ Ψ 0 w = 0 → w = 0 := by
    intro ⟨w1, w2⟩ hw
    have hw1 : w1 = 0 := by
      have hpr := (ContinuousLinearMap.fst ℝ P ℝ).hasFDerivAt.comp 0 (hΨ_sm.differentiableAt (by simp)).hasFDerivAt
      have hcomp_eq : (ContinuousLinearMap.fst ℝ P ℝ ∘ Ψ) = ContinuousLinearMap.fst ℝ P ℝ := rfl
      have hfd1 := hpr.fderiv
      rw [hcomp_eq, ContinuousLinearMap.fderiv] at hfd1
      have := congrArg (fun L : P × ℝ →L[ℝ] P => L (w1, w2)) hfd1
      simpa [hw] using this
    subst hw1
    change ((0 : P), w2) = (0, 0)
    refine Prod.ext rfl ?_
    let q : Idx → ℝ → ℝ := fun i t => Q (0, t) i
    have hline : ContDiffAt ℝ ∞ (fun t : ℝ => ((0 : P), t)) 0 := contDiffAt_const.prodMk contDiffAt_id
    have hq_sm (i : Idx) : ContDiffAt ℝ ∞ (q i) 0 :=
      ((ContinuousLinearMap.proj i : Six →L[ℝ] ℝ).contDiff.contDiffAt.comp 0 hQ_sm).comp 0 hline
    have hq0 (i : Idx) : q i 0 = 0 := by
      change Q 0 i = 0; rw [hQ0]; rfl
    have hx_f0 : iteratedDeriv 1 (q (0, false)) 0 = 0 := by
      have : q (0, false) = fun _ => 0 := rfl
      rw [this, iteratedDeriv_one, deriv_const]
    have hx_f1 : iteratedDeriv 1 (q (1, false)) 0 = 0 := by
      have : q (1, false) = fun _ => 0 := rfl
      rw [this, iteratedDeriv_one, deriv_const]
    have hx_f2 : iteratedDeriv 1 (q (2, false)) 0 = 1 := by
      have : q (2, false) = id := rfl
      rw [this, iteratedDeriv_one, deriv_id 0]
    have hx_t (j : Fin 3) : iteratedDeriv 1 (q (j, true)) 0 =
        -(ev (j, false) * iteratedDeriv 1 (q (j, false)) 0 + ev (j, true) * iteratedDeriv 1 (q (j + 1, false)) 0) / dv (j, true) := by
      have h0 : row1d X b f q (j, true) =ᶠ[𝓝 0] fun _ => 0 := by
        have ht : Tendsto (fun t : ℝ => ((0 : P), t)) (𝓝 0) (𝓝 0) := hline.continuousAt.tendsto
        filter_upwards [ht.eventually (hmom_arc j)] with t ht
        exact ht.2.2
      have hd1 := (row1d_derivs (fun i => (hg i).2.1) (fun i => (hg i).2.2.1.self_of_nhds) hq_sm hq0 hrow0 (j, true)).1
      rw [h0.iteratedDeriv_eq 1, iteratedDeriv_one, deriv_const] at hd1
      unfold cyclic forward back at hd1; simp only [↓reduceIte] at hd1
      have hdt_ne : dv (j, true) ≠ 0 := (hcurv_t j).ne
      field_simp [hdt_ne]; linarith
    have hd_r2 : deriv (row1d X b f q (2, false)) 0 = schurDiag dv ev 2 := by
      have hd1 := (row1d_derivs (fun i => (hg i).2.1) (fun i => (hg i).2.2.1.self_of_nhds) hq_sm hq0 hrow0 (2, false)).1
      rw [iteratedDeriv_one] at hd1
      unfold cyclic forward back at hd1; simp only [Bool.false_eq_true, ↓reduceIte] at hd1
      rw [hd1, hx_t 2, hx_t (2 - 1), show (2 : Fin 3) - 1 + 1 = 2 by decide,
        show (2 : Fin 3) + 1 = 0 by decide, show (2 : Fin 3) - 1 = 1 by decide,
        hx_f0, hx_f1, hx_f2]
      unfold schurDiag; rw [show (2 : Fin 3) - 1 = 1 by decide]
      have hdt2 := (hcurv_t 2).ne; have hdt1 := (hcurv_t 1).ne
      field_simp [hdt2, hdt1]; ring
    have hd_psi2 : deriv (fun t : ℝ => (Ψ (0, t)).2) 0 = schurDiag dv ev 2 := by
      have hev : (fun t : ℝ => (Ψ (0, t)).2) =ᶠ[𝓝 0] row1d X b f q (2, false) := by
        have ht : Tendsto (fun t : ℝ => ((0 : P), t)) (𝓝 0) (𝓝 0) := hline.continuousAt.tendsto
        filter_upwards [ht.eventually hL_deriv_eq] with t ht
        exact ht.2.2
      rw [hev.deriv_eq, hd_r2]
    have h0_w2 : w2 * schurDiag dv ev 2 = 0 := by
      have hpr := (ContinuousLinearMap.snd ℝ P ℝ).hasFDerivAt.comp 0 (hΨ_sm.differentiableAt (by simp)).hasFDerivAt
      have hl' : HasDerivAt (fun t : ℝ => ((0 : P), t)) ((0 : P), (1 : ℝ)) (0 : ℝ) :=
        (hasDerivAt_const (0 : ℝ) (0 : P)).prodMk (hasDerivAt_id' (0 : ℝ))
      have hcomp : deriv (fun t : ℝ => (Ψ (0, t)).2) 0 = (fderiv ℝ Ψ 0 ((0 : P), (1 : ℝ))).2 :=
        (hpr.comp_hasDerivAt (0 : ℝ) hl').deriv
      have hsc : ((0 : P), w2) = w2 • ((0 : P), (1 : ℝ)) := by ext <;> simp
      have hw2 : (fderiv ℝ Ψ 0 ((0 : P), w2)).2 = 0 := congrArg Prod.snd hw
      rw [hsc, map_smul, Prod.smul_snd, smul_eq_mul, ← hcomp, hd_psi2] at hw2
      exact hw2
    exact (mul_eq_zero.mp h0_w2).resolve_right hS2_ne
  obtain ⟨eΨ, heΨ⟩ := Caps.invertible (fderiv ℝ Ψ 0) rfl hΨ_inj
  have hΨ_strict : HasStrictFDerivAt Ψ (eΨ : P × ℝ →L[ℝ] P × ℝ) 0 := by
    rw [heΨ]; exact hΨ_sm.hasStrictFDerivAt (by simp)
  let Ψinv : P × ℝ → P × ℝ := hΨ_sm.localInverse hΨ_strict.hasFDerivAt (by simp)
  have hΨinv0 : Ψinv 0 = 0 := by simpa [hΨ0, Ψinv, ContDiffAt.localInverse] using hΨ_strict.localInverse_apply_image
  have hΨinv_sm : ContDiffAt ℝ ∞ Ψinv 0 := by
    simpa [hΨ0, Ψinv] using hΨ_sm.to_localInverse (f' := eΨ) hΨ_strict.hasFDerivAt
  have hΨinv_ri : ∀ᶠ p in 𝓝 (0 : P × ℝ), Ψ (Ψinv p) = p := by
    simpa [hΨ0, Ψinv, ContDiffAt.localInverse] using hΨ_strict.eventually_right_inverse
  let zFn : P → ℝ := fun y => (Ψinv (y, 0)).2
  have hz0 : zFn 0 = 0 := congrArg Prod.snd hΨinv0
  have hz_sm : ContDiffAt ℝ ∞ zFn 0 :=
    contDiffAt_snd.comp (0 : P) (hΨinv_sm.comp (0 : P) (contDiffAt_id.prodMk contDiffAt_const))
  have hz_eq : ∀ᶠ y in 𝓝 (0 : P), Ψinv (y, 0) = (y, zFn y) ∧ fderiv ℝ (length F A B C) (toThree (y, zFn y)) e2 = 0 := by
    have ht : Tendsto (fun y : P => (y, (0 : ℝ))) (𝓝 0) (𝓝 0) :=
      (continuous_id.prodMk continuous_const).continuousAt (x := (0 : P)) |>.tendsto
    filter_upwards [ht.eventually hΨinv_ri] with y hy
    have h1 : (Ψinv (y, 0)).1 = y := congrArg Prod.fst hy
    have h2 : fderiv ℝ (length F A B C) (toThree (Ψinv (y, 0))) e2 = 0 := congrArg Prod.snd hy
    have hpair : Ψinv (y, 0) = (y, zFn y) := Prod.ext h1 rfl
    rw [hpair] at h2
    exact ⟨hpair, h2⟩
  -- Step 2: Reduced length `Lred y := length F A B C (toThree (y, zFn y))` vanishes along all rays through order `r + 1`
  let u : P → Six := fun y => Q (y, zFn y)
  have hu0 : u 0 = 0 := by
    change Q (0, zFn 0) = 0; rw [hz0]; exact hQ0
  have hpair_sm : ContDiffAt ℝ ∞ (fun y : P => (y, zFn y)) 0 := contDiffAt_id.prodMk hz_sm
  have hu_sm : ContDiffAt ℝ ∞ u 0 :=
    ContDiffAt.comp (g := Q) (f := fun y : P => (y, zFn y)) (0 : P)
      (by rw [hz0]; exact hQ_sm) hpair_sm
  let Lred : P → ℝ := fun y => length F A B C (toThree (y, zFn y))
  have hto3_sm : ContDiffAt ℝ ∞ (fun y : P => toThree (y, zFn y)) 0 :=
    ContDiffAt.comp (g := toThree) (f := fun y : P => (y, zFn y)) (0 : P)
      toThree.contDiff.contDiffAt hpair_sm
  have hLred_sm : ContDiffAt ℝ ∞ Lred 0 :=
    ContDiffAt.comp (g := length F A B C) (f := fun y : P => toThree (y, zFn y)) (0 : P)
      (by rw [hz0, show ((0 : P), (0 : ℝ)) = 0 from rfl, map_zero]; exact hL_sm) hto3_sm
  have hLred_ray (v : P) (m : ℕ) (hm1 : 1 ≤ m) (hm2 : m ≤ r + 1) :
      iteratedDeriv m (fun t : ℝ => Lred (t • v)) 0 = 0 := by
    let q : Idx → ℝ → ℝ := fun i t => u (t • v) i
    have hline : ContDiffAt ℝ ∞ (fun t : ℝ => t • v) 0 :=
      (contDiffAt_id : ContDiffAt ℝ ∞ (fun t : ℝ => t) 0).smul (contDiffAt_const (c := v))
    have hq_sm (i : Idx) : ContDiffAt ℝ ∞ (q i) 0 := by
      have hu_sm' : ContDiffAt ℝ ∞ u ((0 : ℝ) • v) := by rw [zero_smul]; exact hu_sm
      exact ((ContinuousLinearMap.proj i : Six →L[ℝ] ℝ).contDiff.contDiffAt.comp ((0 : ℝ) • v) hu_sm').comp (0 : ℝ) hline
    have hq0 (i : Idx) : q i 0 = 0 := by simp [q, hu0]
    have ht_pair : Tendsto (fun t : ℝ => (t • v, zFn (t • v))) (𝓝 (0 : ℝ)) (𝓝 0) := by
      have hz_line : ContDiffAt ℝ ∞ (fun t : ℝ => zFn (t • v)) 0 :=
        ContDiffAt.comp (g := zFn) (f := fun t : ℝ => t • v) (0 : ℝ) (by rw [zero_smul]; exact hz_sm) hline
      have h1 : ContDiffAt ℝ ∞ (fun t : ℝ => (t • v, zFn (t • v))) 0 := hline.prodMk hz_line
      have h2 := h1.continuousAt.tendsto
      rwa [zero_smul, hz0] at h2
    have hact_eq : (fun t : ℝ => Lred (t • v)) =ᶠ[𝓝 0] action1d X b f q := by
      filter_upwards [ht_pair.eventually (eventually_all.mpr hmom_arc)] with t hma
      have hterm (j : Fin 3) :
          inner ℝ (curve1d X b f q (j, true) t) (curve1d X b f q (j + 1, false) t - curve1d X b f q (j, false) t) =
          F (chordVec (t • v, zFn (t • v)) j) := by
        have hc_t : curve1d X b f q (j, true) t = momPt (t • v, zFn (t • v)) j := (hma j).2.1
        have hc_f (k : Fin 3) : curve1d X b f q (k, false) t = posPt (t • v, zFn (t • v)) k := rfl
        rw [hc_t, hc_f, hc_f]
        change inner ℝ (momVector F (chordVec (t • v, zFn (t • v)) j)) (chordVec (t • v, zFn (t • v)) j) = _
        rw [mom_apply, hF.euler (hma j).1]
      simp only [action1d, hterm, Fin.sum_univ_three, Lred, length]
      rfl
    have h4_zero : ∀ᶠ t in 𝓝 (0 : ℝ),
        row1d X b f q (2, false) t = 0 ∧ ∀ j : Fin 3, row1d X b f q (j, true) t = 0 := by
      have ht_y : Tendsto (fun t : ℝ => t • v) (𝓝 (0 : ℝ)) (𝓝 0) := by
        simpa [zero_smul] using hline.continuousAt.tendsto
      filter_upwards [ht_y.eventually hz_eq, ht_pair.eventually hL_deriv_eq,
        ht_pair.eventually (eventually_all.mpr hmom_arc)] with t hz' hLd hma
      refine ⟨?_, fun j => (hma j).2.2⟩
      have h2 := hLd.2.2; rw [hz'.2] at h2; exact h2.symm
    have hz_2f : row1d X b f q (2, false) =ᶠ[𝓝 0] fun _ => 0 := h4_zero.mono fun _ h => h.1
    have hz_t (j : Fin 3) : row1d X b f q (j, true) =ᶠ[𝓝 0] fun _ => 0 := h4_zero.mono fun _ h => h.2 j
    have hfree_d (n : ℕ) :
        iteratedDeriv n (q (0, false)) 0 = iteratedDeriv n (fun t : ℝ => t * v 0) 0 ∧
        iteratedDeriv n (q (1, false)) 0 = iteratedDeriv n (fun t : ℝ => t * v 1) 0 := by
      have h0 : q (0, false) = fun t : ℝ => t * v 0 := by funext t; simp [q, u, Q]
      have h1 : q (1, false) = fun t : ℝ => t * v 1 := by funext t; simp [q, u, Q, h10]
      rw [h0, h1]; exact ⟨rfl, rfl⟩
    have hlin_cyc : cyclic dv ev (linFormVec dv ev v) = 0 :=
      linFormVec_cyclic (fun j => (hcurv_t j).ne) hM_ne hrank1 v
    have hsb0 : solveBlock4 dv ev 0 = 0 := by
      symm
      apply solveBlock4_unique (fun j => (hcurv_t j).ne) hS2_ne rfl rfl
      · simp [cyclic]
      · intro j; simp [cyclic]
    have hx1_eq : (fun i => iteratedDeriv 1 (q i) 0) = linFormVec dv ev v := by
      let δ : Six := fun i => iteratedDeriv 1 (q i) 0 - linFormVec dv ev v i
      have hδ0 : δ = 0 := by
        rw [← hsb0]
        apply solveBlock4_unique (rhs := 0) (fun j => (hcurv_t j).ne) hS2_ne
        · dsimp only [δ]; rw [(hfree_d 1).1, iteratedDeriv_one]
          have := ((hasDerivAt_id' (0 : ℝ)).mul_const (v 0)).deriv
          simp [this, linFormVec, linForm, linFormPos]
        · dsimp only [δ]; rw [(hfree_d 1).2, iteratedDeriv_one]
          have := ((hasDerivAt_id' (0 : ℝ)).mul_const (v 1)).deriv
          simp [this, linFormVec, linForm, linFormPos, h10]
        · have h2 := (row1d_derivs (fun i => (hg i).2.1) (fun i => (hg i).2.2.1.self_of_nhds) hq_sm hq0 hrow0 (2, false)).1
          rw [hz_2f.iteratedDeriv_eq 1, iteratedDeriv_one, deriv_const] at h2
          have hlin2 : cyclic dv ev (linFormVec dv ev v) (2, false) = 0 := congrFun hlin_cyc (2, false)
          change dv (2, false) * (iteratedDeriv 1 (q (2, false)) 0 - linFormVec dv ev v (2, false)) +
            ev (2, false) * (iteratedDeriv 1 (q (forward (2, false))) 0 - linFormVec dv ev v (forward (2, false))) +
            ev (back (2, false)) * (iteratedDeriv 1 (q (back (2, false))) 0 - linFormVec dv ev v (back (2, false))) = 0
          dsimp only [cyclic] at h2 hlin2
          linear_combination -h2 - hlin2
        · intro j
          have h2 := (row1d_derivs (fun i => (hg i).2.1) (fun i => (hg i).2.2.1.self_of_nhds) hq_sm hq0 hrow0 (j, true)).1
          rw [(hz_t j).iteratedDeriv_eq 1, iteratedDeriv_one, deriv_const] at h2
          have hlinj : cyclic dv ev (linFormVec dv ev v) (j, true) = 0 := congrFun hlin_cyc (j, true)
          change dv (j, true) * (iteratedDeriv 1 (q (j, true)) 0 - linFormVec dv ev v (j, true)) +
            ev (j, true) * (iteratedDeriv 1 (q (forward (j, true))) 0 - linFormVec dv ev v (forward (j, true))) +
            ev (back (j, true)) * (iteratedDeriv 1 (q (back (j, true))) 0 - linFormVec dv ev v (back (j, true))) = 0
          dsimp only [cyclic] at h2 hlinj
          linear_combination -h2 - hlinj
      funext i; exact sub_eq_zero.mp (congrFun hδ0 i)
    have hmul_d2 (c : ℝ) : iteratedDeriv 2 (fun t : ℝ => t * c) 0 = 0 := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
      have hd1 : deriv (fun t : ℝ => t * c) = fun _ => c := by
        funext t; have := ((hasDerivAt_id' t).mul_const c).deriv; simp [this]
      rw [hd1, deriv_const]
    have hmul_d3 (c : ℝ) : iteratedDeriv 3 (fun t : ℝ => t * c) 0 = 0 := by
      rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one]
      have hd1 : deriv (fun t : ℝ => t * c) = fun _ => c := by
        funext t; have := ((hasDerivAt_id' t).mul_const c).deriv; simp [this]
      have hd2 : deriv (fun _ : ℝ => c) = fun _ => 0 := by funext t; exact deriv_const t c
      rw [hd1, hd2, deriv_const]
    have hx2_eq : (fun i => iteratedDeriv 2 (q i) 0) = solveBlock4 dv ev (-rhs2 X b d (linFormVec dv ev v)) := by
      apply solveBlock4_unique (fun j => (hcurv_t j).ne) hS2_ne
      · rw [(hfree_d 2).1, hmul_d2]
      · rw [(hfree_d 2).2, hmul_d2]
      · have h2 := (row1d_derivs (fun i => (hg i).2.1) (fun i => (hg i).2.2.1.self_of_nhds) hq_sm hq0 hrow0 (2, false)).2.1
        rw [hz_2f.iteratedDeriv_eq 2, iteratedDeriv_succ, iteratedDeriv_one] at h2
        simp only [deriv_const, deriv_const'] at h2
        rw [hx1_eq] at h2; simp only [Pi.neg_apply]; linarith
      · intro j
        have h2 := (row1d_derivs (fun i => (hg i).2.1) (fun i => (hg i).2.2.1.self_of_nhds) hq_sm hq0 hrow0 (j, true)).2.1
        rw [(hz_t j).iteratedDeriv_eq 2, iteratedDeriv_succ, iteratedDeriv_one] at h2
        simp only [deriv_const, deriv_const'] at h2
        rw [hx1_eq] at h2; simp only [Pi.neg_apply]; linarith
    have hx3_eq : (fun i => iteratedDeriv 3 (q i) 0) =
        solveBlock4 dv ev (-rhs3 X b d (linFormVec dv ev v) (solveBlock4 dv ev (-rhs2 X b d (linFormVec dv ev v)))) := by
      apply solveBlock4_unique (fun j => (hcurv_t j).ne) hS2_ne
      · rw [(hfree_d 3).1, hmul_d3]
      · rw [(hfree_d 3).2, hmul_d3]
      · have h3 := (row1d_derivs (fun i => (hg i).2.1) (fun i => (hg i).2.2.1.self_of_nhds) hq_sm hq0 hrow0 (2, false)).2.2
        rw [hz_2f.iteratedDeriv_eq 3, iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one] at h3
        simp only [deriv_const, deriv_const'] at h3
        rw [hx1_eq, hx2_eq] at h3; simp only [Pi.neg_apply]; linarith
      · intro j
        have h3 := (row1d_derivs (fun i => (hg i).2.1) (fun i => (hg i).2.2.1.self_of_nhds) hq_sm hq0 hrow0 (j, true)).2.2
        rw [(hz_t j).iteratedDeriv_eq 3, iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one] at h3
        simp only [deriv_const, deriv_const'] at h3
        rw [hx1_eq, hx2_eq] at h3; simp only [Pi.neg_apply]; linarith
    have hact := action1d_derivs (fun i => (hg i).2.1) (fun i => (hg i).2.2.1.self_of_nhds) hq_sm hq0 hrow0
      (by rw [hx1_eq]; exact hlin_cyc)
    have hda := deriv_action1d (X := X) (b := b) (fun i => (hg i).2.2.1.self_of_nhds) hq_sm hq0
    rw [hact_eq.iteratedDeriv_eq m]
    have hcases : m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ (m = 5 ∧ r = 4) := by omega
    rcases hcases with rfl | rfl | rfl | rfl | ⟨rfl, hr4⟩
    · rw [iteratedDeriv_one, hda.eq_of_nhds]
      refine Finset.sum_eq_zero fun i _ => ?_
      have hr0 : row1d X b f q i 0 = row0 X b d i := by
        unfold row1d row0 Tvec curve1d arc
        simp only [d, Fin.val_zero, zero_add, iteratedDeriv_one, hq0, (hg _).2.1, zero_smul, add_zero]
      rw [hr0, hrow0 i, zero_mul]
    · rw [iteratedDeriv_succ', hda.iteratedDeriv_eq 1, iteratedDeriv_one]
      have hsm_r (i : Idx) : ContDiffAt ℝ ∞ (row1d X b f q i) 0 := by
        have hc1 := curve1d_derivs (X := X) (b := b) (q := q) (forward i) (hg _).2.1 (hg _).2.2.1.self_of_nhds (hq_sm _) (hq0 _)
        have hc2 := curve1d_derivs (X := X) (b := b) (q := q) (back i) (hg _).2.1 (hg _).2.2.1.self_of_nhds (hq_sm _) (hq0 _)
        have hdf_sm : ContDiffAt ℝ ∞ (deriv (f i)) (q i 0) := by
          rw [hq0 i]; exact contDiffAt_deriv (hg i).2.2.1.self_of_nhds
        exact contDiffAt_const.mul ((contDiffAt_const.add ((hdf_sm.comp 0 (hq_sm i)).smul contDiffAt_const)).inner ℝ
          (hc1.1.sub hc2.1))
      have hsm_dq (i : Idx) : ContDiffAt ℝ ∞ (deriv (q i)) 0 := contDiffAt_deriv (hq_sm i)
      rw [deriv_fun_sum fun i _ => ((hsm_r i).mul (hsm_dq i)).differentiableAt (by simp)]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [deriv_fun_mul ((hsm_r i).differentiableAt (by simp)) ((hsm_dq i).differentiableAt (by simp))]
      have hr0 : row1d X b f q i 0 = row0 X b d i := by
        unfold row1d row0 Tvec curve1d arc
        simp only [d, Fin.val_zero, zero_add, iteratedDeriv_one, hq0, (hg _).2.1, zero_smul, add_zero]
      have hr1 := (row1d_derivs (fun i => (hg i).2.1) (fun i => (hg i).2.2.1.self_of_nhds) hq_sm hq0 hrow0 i).1
      rw [iteratedDeriv_one] at hr1
      rw [hr0, hrow0 i, zero_mul, add_zero, hr1, hx1_eq, congrFun hlin_cyc i]
      simp
    · rw [hact.1, hx1_eq]; exact (hR34 v).1
    · rw [hact.2.1, hx1_eq, hx2_eq]; exact (hR34 v).2.1
    · rw [hact.2.2, hx1_eq, hx2_eq, hx3_eq]; exact (hR34 v).2.2 hr4
  -- Step 3: Polarization gives `VanishThrough (fderiv ℝ Lred) 0 r` → `Stationary F A B C (graph Z) 0 r`!
  have hLred_van : VanishThrough (fderiv ℝ Lred) 0 r := by
    intro j hj
    have hjk : iteratedFDeriv ℝ (j + 1) Lred 0 = 0 :=
      iteratedFDeriv_eq_zero_of_ray hLred_sm (j + 1) fun v => hLred_ray v (j + 1) (by omega) (by omega)
    apply ContinuousMultilinearMap.ext; intro w
    apply ContinuousLinearMap.ext; intro u0
    have h1 := congrArg (fun M : ContinuousMultilinearMap ℝ (fun _ : Fin (j + 1) => P) ℝ =>
      M (Fin.snoc w u0)) hjk
    rw [iteratedFDeriv_succ_apply_right, Fin.init_snoc, Fin.snoc_last] at h1
    simpa using h1
  -- Build exact CLM `(L : P →L[ℝ] ℝ) ↦ (a, b, c) ↦ L !₂[a 0, b 0]`!
  let projTwo : Three 2 →L[ℝ] P :=
    ((ContinuousLinearMap.proj (0 : Fin 1) : U 2 →L[ℝ] ℝ).comp (ContinuousLinearMap.fst ℝ _ _)).smulRight !₂[1, 0] +
    ((ContinuousLinearMap.proj (0 : Fin 1) : U 2 →L[ℝ] ℝ).comp ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))).smulRight !₂[0, 1]
  have hprojTwo (q : Three 2) : projTwo q = !₂[q.1 0, q.2.1 0] := by
    ext k; rcases fin2_cases' k with rfl | rfl <;> simp [projTwo]
  let liftGrad : (P →L[ℝ] ℝ) →L[ℝ] (Three 2 →L[ℝ] ℝ) := projTwo.precomp ℝ
  have hgrad_eq : (fun y : P => fderiv ℝ (length F A B C) (toThree (y, zFn y))) =ᶠ[𝓝 0]
      liftGrad ∘ fderiv ℝ Lred := by
    have hL1 : ∀ᶠ q in 𝓝 (0 : Three 2), ContDiffAt ℝ 1 (length F A B C) q :=
      (hL_sm.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).eventually (by simp)
    have hz1 : ∀ᶠ y in 𝓝 (0 : P), ContDiffAt ℝ 1 zFn y :=
      (hz_sm.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).eventually (by simp)
    have ht3 : Tendsto (fun y : P => toThree (y, zFn y)) (𝓝 0) (𝓝 0) := by
      have h1 := hto3_sm.continuousAt.tendsto
      rwa [hz0, show ((0 : P), (0 : ℝ)) = 0 from rfl, map_zero] at h1
    filter_upwards [hz_eq, ht3.eventually hL1, hz1] with y hyz hLq hzy
    have hcomp_fd : fderiv ℝ Lred y =
        (fderiv ℝ (length F A B C) (toThree (y, zFn y))).comp
          (toThree.comp ((ContinuousLinearMap.id ℝ P).prod (fderiv ℝ zFn y))) := by
      have h1 : HasFDerivAt (fun w : P => (w, zFn w)) ((ContinuousLinearMap.id ℝ P).prod (fderiv ℝ zFn y)) y :=
        (hasFDerivAt_id y).prodMk (hzy.differentiableAt (by simp)).hasFDerivAt
      have h2 := (hLq.differentiableAt (by simp)).hasFDerivAt.comp y (toThree.hasFDerivAt.comp y h1)
      exact h2.fderiv
    apply ContinuousLinearMap.ext; rintro ⟨a, b', c'⟩
    have hdecomp : (a, b', c') = a 0 • (fun _ => 1, 0, 0) + b' 0 • (0, fun _ => 1, 0) + c' 0 • e2 := by
      ext i <;> fin_cases i <;> simp [e2]
    have hL_e2 : fderiv ℝ (length F A B C) (toThree (y, zFn y)) e2 = 0 := hyz.2
    have hEval (w : P) : fderiv ℝ Lred y w = fderiv ℝ (length F A B C) (toThree (y, zFn y)) (toThree (w, 0)) := by
      rw [hcomp_fd]
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply]
      have hsp : toThree (w, fderiv ℝ zFn y w) = toThree (w, 0) + (fderiv ℝ zFn y w) • e2 := by
        ext i <;> fin_cases i <;> simp [toThree, e2]
      rw [hsp, map_add, map_smul, hL_e2, smul_zero, add_zero]
    change fderiv ℝ (length F A B C) (toThree (y, zFn y)) (a, b', c') = fderiv ℝ Lred y (projTwo (a, b', c'))
    rw [hEval, hprojTwo]
    conv_lhs => rw [hdecomp]
    rw [map_add, map_add, map_smul, map_smul, map_smul, hL_e2, smul_zero, add_zero]
    have hto3_eq : toThree (!₂[a 0, b' 0], 0) = a 0 • (fun _ => 1, 0, 0) + b' 0 • (0, fun _ => 1, 0) := by
      ext i <;> fin_cases i <;> simp [toThree]
    rw [hto3_eq, map_add, map_smul, map_smul]
  let fromTwo : Two 2 →L[ℝ] P :=
    ((ContinuousLinearMap.proj (0 : Fin 1) : U 2 →L[ℝ] ℝ).comp (ContinuousLinearMap.fst ℝ _ _)).smulRight !₂[1, 0] +
    ((ContinuousLinearMap.proj (0 : Fin 1) : U 2 →L[ℝ] ℝ).comp (ContinuousLinearMap.snd ℝ _ _)).smulRight !₂[0, 1]
  have hfromTwo (y : Two 2) : fromTwo y = !₂[y.1 0, y.2 0] := by
    ext k; rcases fin2_cases' k with rfl | rfl <;> simp [fromTwo]
  let Z : Two 2 → U 2 := fun y _ => zFn (fromTwo y)
  have hgraph_eq (y : Two 2) : Triangle.graph Z y = toThree (fromTwo y, zFn (fromTwo y)) := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> (ext i; fin_cases i; simp [Triangle.graph, Z, toThree, hfromTwo])
  have hstat_Z : Stationary F A B C (Triangle.graph Z) 0 r := by
    refine ⟨?_, ?_, ?_⟩
    · rw [hgraph_eq, map_zero, hz0]; exact map_zero toThree
    · have h1 : Triangle.graph Z = fun y => toThree (fromTwo y, zFn (fromTwo y)) := funext hgraph_eq
      rw [h1]
      exact toThree.contDiff.contDiffAt.comp 0
        (fromTwo.contDiff.contDiffAt.prodMk
          ((show ContDiffAt ℝ ∞ zFn (fromTwo 0) by rw [map_zero]; exact hz_sm).comp 0 fromTwo.contDiff.contDiffAt))
    · have hvan_p : VanishThrough (fun y : P => fderiv ℝ (length F A B C) (toThree (y, zFn y))) 0 r :=
        (hLred_van.clm_comp liftGrad (hLred_sm.fderiv_right (by simp))).congr (hgrad_eq.mono fun _ h => h.symm)
      have hsm_p : ContDiffAt ℝ ∞ (fun y : P => fderiv ℝ (length F A B C) (toThree (y, zFn y))) 0 :=
        (show ContDiffAt ℝ ∞ (fderiv ℝ (length F A B C)) (toThree (0, zFn 0)) by
          rw [hz0]; exact (show toThree (0, 0) = 0 from map_zero _) ▸ hL_sm.fderiv_right (by simp)).comp 0
          (toThree.contDiff.contDiffAt.comp 0 (contDiffAt_id.prodMk hz_sm))
      have hcomp_van : VanishThrough ((fun y : P => fderiv ℝ (length F A B C) (toThree (y, zFn y))) ∘ fromTwo) 0 r :=
        VanishThrough.comp (f := fun y : P => fderiv ℝ (length F A B C) (toThree (y, zFn y))) (τ := fromTwo)
          (by rw [map_zero]; exact hsm_p) fromTwo.contDiff.contDiffAt (by rw [map_zero]; exact hvan_p)
      apply hcomp_van.congr
      exact Eventually.of_forall fun y => by simp only [comp_apply, hgraph_eq]
  refine ⟨hasCharts_of_table le_rfl hF hΩ.1 s ha.1, fun D φ hφ x hx he => ?_⟩
  refine ⟨defect_smooth_at hF hΩ hs hφ hx he, fun j hj => ?_⟩
  exact hstat_Z.chart le_rfl hF hΩ hs ha hb hc hφ hx he j (by omega)

/-- Exact order-4 criterion: `rank1 + R3 = 0 + R4 = 0 + (∃ v, R5 ≠ 0) → ExactOrder F Ω s 4`. -/
theorem exactOrder_four_of_action_jets {F : Gauge 2} {Ω : Set P} {s : State 2} {b : Axis} {f : Arcs}
    (hF : SmoothNorm F) (hΩ : Domain Ω) (hs : s ∈ triangles F Ω)
    (hg : LocalGraphs F Ω s b f)
    (hrank1 : ∀ j : Fin 3,
      let d : Jet5 := fun i k => iteratedDeriv (k.val + 1) (f i) 0
      let dv := dDiag (atContact F Ω s) b d
      let ev := eEdge b d
      schurDiag dv ev j = Moff dv ev j * Moff dv ev (j - 1) / Moff dv ev (j + 1))
    (hR34 : ∀ v : P,
      let X := atContact F Ω s
      let d : Jet5 := fun i k => iteratedDeriv (k.val + 1) (f i) 0
      let dv := dDiag X b d
      let ev := eEdge b d
      let x1 := linFormVec dv ev v
      let x2 := solveBlock4 dv ev (-rhs2 X b d x1)
      R3 X b d x1 = 0 ∧ R4 X b d x1 x2 = 0)
    (hR5 : ∃ v : P,
      let X := atContact F Ω s
      let d : Jet5 := fun i k => iteratedDeriv (k.val + 1) (f i) 0
      let dv := dDiag X b d
      let ev := eEdge b d
      let x1 := linFormVec dv ev v
      let x2 := solveBlock4 dv ev (-rhs2 X b d x1)
      let x3 := solveBlock4 dv ev (-rhs3 X b d x1 x2)
      R5 X b d x1 x2 x3 ≠ 0) :
    ExactOrder F Ω s 4 := by
  have hge := orderGE_of_action_jets hF hΩ hs hg hrank1 3 (Or.inl rfl)
    fun v => ⟨(hR34 v).1, (hR34 v).2, fun h => (by decide : (3 : ℕ) ≠ 4) h |>.elim⟩
  have hle := orderLE_four_of_R5_ne hF hΩ hs hg hR5
  exact ⟨hge.1, hle, fun D φ hφ x hx he j hj => (hge.2 D φ hφ x hx he).2 j hj⟩

end MinkowskiBilliard.V4
