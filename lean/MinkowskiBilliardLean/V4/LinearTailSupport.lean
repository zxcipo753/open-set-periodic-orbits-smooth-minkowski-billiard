module

public import MinkowskiBilliardLean.V4.LinearTailGeom
public import MinkowskiBilliardLean.AxisCones

/-! Part 2 of Theorem 2(iii) (`V4.LinearPeriodTails`):
1. Exact frame closure across all `2ν` switches (`frame_last`),
2. Strict convex support (`strict_support`) and origin interior (`origin_interior`),
3. Distinctness modulo sign (`vel_axes : Caps.Axes (S.vel θ t)`),
packaged in `Spec.exists_good_params` for all small `θ > 0` with exact exchange parameter
`t ∈ [-2/5, -1/5]`. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped RealInnerProductSpace
namespace MinkowskiBilliard.V4.LinearTail

open Exchange

namespace Spec

variable (S : Spec)

/-! ### Section 1: Disjointness of Block Base Intervals and Edge-Side Indexing -/

lemma baseStart_mono_lt {b₁ b₂ : S.Block} (h : b₁.val < b₂.val) :
    S.baseStart b₁ + S.baseSides b₁ ≤ S.baseStart b₂ := by
  unfold baseStart baseSides
  split_ifs <;> omega

/-- Base side index `< S.N` owned by edge `a`. -/
def edgeSide (a : S.Edge) : ℕ :=
  let b := a.1
  let k := a.2.val
  if k = 0 then S.baseStart b
  else if k ≤ S.repCount b then S.baseStart b + 1
  else S.baseStart b + 1 + (k - S.repCount b)

lemma edgeSide_bounds (a : S.Edge) :
    S.baseStart a.1 ≤ S.edgeSide a ∧ S.edgeSide a < S.baseStart a.1 + S.baseSides a.1 := by
  unfold edgeSide; dsimp only
  have hk := a.2.isLt
  have hce : S.countEdge a.1 = S.repCount a.1 + S.baseSides a.1 - 1 := rfl
  have hrc := S.repCount_ge2 a.1
  have hbs := S.baseSides_ge3 a.1
  split_ifs <;> omega

lemma edgeSide_lt_N (a : S.Edge) : S.edgeSide a < S.N := by
  have h1 := (S.edgeSide_bounds a).2
  have h2 := S.baseStart_lt_N a.1
  omega

lemma block_side_disjoint {b₁ b₂ : S.Block} (hne : b₁ ≠ b₂)
    {j₁ j₂ : ℕ} (h1 : S.baseStart b₁ ≤ j₁) (h1' : j₁ < S.baseStart b₁ + S.baseSides b₁)
    (h2 : S.baseStart b₂ ≤ j₂) (h2' : j₂ < S.baseStart b₂ + S.baseSides b₂) :
    j₁ ≠ j₂ := by
  have hval : b₁.val ≠ b₂.val := fun h => hne (Fin.ext h)
  rcases lt_or_gt_of_ne hval with hlt | hgt
  · have := S.baseStart_mono_lt hlt; omega
  · have := S.baseStart_mono_lt hgt; omega

lemma edgeSide_ne_of_block_ne {a₁ a₂ : S.Edge} (h : a₁.1 ≠ a₂.1) :
    S.edgeSide a₁ ≠ S.edgeSide a₂ :=
  S.block_side_disjoint h (S.edgeSide_bounds a₁).1 (S.edgeSide_bounds a₁).2
    (S.edgeSide_bounds a₂).1 (S.edgeSide_bounds a₂).2

lemma edgeSide_eq_iff {a₁ a₂ : S.Edge} (hne : a₁ ≠ a₂) :
    S.edgeSide a₁ = S.edgeSide a₂ ↔
      a₁.1 = a₂.1 ∧ 1 ≤ a₁.2.val ∧ a₁.2.val ≤ S.repCount a₁.1 ∧
        1 ≤ a₂.2.val ∧ a₂.2.val ≤ S.repCount a₂.1 := by
  constructor
  · intro heq
    have hb : a₁.1 = a₂.1 := by
      by_contra hne'
      exact S.edgeSide_ne_of_block_ne hne' heq
    rcases a₁ with ⟨b, ⟨k₁, hk₁⟩⟩
    rcases a₂ with ⟨b', ⟨k₂, hk₂⟩⟩
    dsimp only at hb; subst hb
    have hkne : k₁ ≠ k₂ := fun h => hne (by subst h; rfl)
    unfold edgeSide at heq; dsimp only at heq
    split_ifs at heq
    all_goals try omega
    dsimp only; exact ⟨rfl, by omega, by omega, by omega, by omega⟩
  · rintro ⟨hb, h1, h1', h2, h2'⟩
    rcases a₁ with ⟨b, ⟨k₁, hk₁⟩⟩
    rcases a₂ with ⟨b', ⟨k₂, hk₂⟩⟩
    dsimp only at hb h1 h1' h2 h2'; subst hb
    unfold edgeSide; dsimp only
    split_ifs <;> omega

/-- Base vertex index `< S.N` for non-replacement edges (and start of replacement segment). -/
lemma baseStart_ne_rep_verts (b b' : S.Block) :
    S.baseStart b ≠ S.baseStart b' + 1 ∧
    S.baseStart b ≠ (S.baseStart b' + 2) % S.N := by
  have hbs := S.baseSides_ge3 b'
  have hlt := S.baseStart_lt_N b'
  have hlt2 : S.baseStart b' + 2 < S.N := by omega
  rw [Nat.mod_eq_of_lt hlt2]
  by_cases heq : b = b'
  · subst heq; omega
  · constructor
    · exact S.block_side_disjoint heq le_rfl (by have := S.baseSides_ge3 b; omega) (by omega) (by omega)
    · exact S.block_side_disjoint heq le_rfl (by have := S.baseSides_ge3 b; omega) (by omega) (by omega)

lemma baseTail_ne_rep_verts (b b' : S.Block) (h4 : S.baseSides b = 4) :
    S.baseStart b + 3 ≠ S.baseStart b' + 1 ∧
    S.baseStart b + 3 ≠ (S.baseStart b' + 2) % S.N := by
  have hbs := S.baseSides_ge3 b'
  have hlt := S.baseStart_lt_N b'
  have hlt2 : S.baseStart b' + 2 < S.N := by omega
  rw [Nat.mod_eq_of_lt hlt2]
  by_cases heq : b = b'
  · subst heq; omega
  · constructor
    · exact S.block_side_disjoint heq (by omega) (by omega) (by omega) (by omega)
    · exact S.block_side_disjoint heq (by omega) (by omega) (by omega) (by omega)

/-! ### Section 2: Exact Frame Closure Across All `2ν` Switches -/

lemma reflE_smul (n w : S.E) (c : ℝ) : S.reflE n (c • w) = c • S.reflE n w := by
  unfold reflE
  rw [real_inner_smul_right, smul_sub, smul_smul]
  congr 2; ring

lemma lift3_cos_sin (j : ℕ) (aux : S.E) (φ : ℝ) :
    S.lift3 j aux ![Real.cos φ, Real.sin φ, 0] =
      S.planeVec (Real.cos (2 * (j : ℝ) * S.β + φ)) (Real.sin (2 * (j : ℝ) * S.β + φ)) ∧
    S.lift3 j aux ![-Real.sin φ, Real.cos φ, 0] =
      S.planeVec (-Real.sin (2 * (j : ℝ) * S.β + φ)) (Real.cos (2 * (j : ℝ) * S.β + φ)) := by
  constructor <;> (
    unfold lift3 uBase JuBase planeVec
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, zero_smul, add_zero,
      smul_add, smul_smul, Real.cos_add, Real.sin_add]
    rw [add_add_add_comm, ← add_smul, ← add_smul]
    congr 1 <;> ring_nf)

lemma lift3_Jv0 (j : ℕ) (aux : S.E) (θ : ℝ) :
    S.lift3 j aux (Jv0 θ) =
      S.planeVec (-Real.sin (2 * (j : ℝ) * S.β - θ)) (Real.cos (2 * (j : ℝ) * S.β - θ)) := by
  have h := (S.lift3_cos_sin j aux (-θ)).2
  rw [Real.sin_neg, neg_neg, Real.cos_neg, ← sub_eq_add_neg] at h
  exact h

lemma lift3_Jv3 (j : ℕ) (aux : S.E) (θ : ℝ) :
    S.lift3 j aux (Jv3 θ) =
      S.planeVec (-Real.sin (2 * (j : ℝ) * S.β + θ)) (Real.cos (2 * (j : ℝ) * S.β + θ)) :=
  (S.lift3_cos_sin j aux θ).2

lemma lift3_e3 (j : ℕ) (aux : S.E) : S.lift3 j aux e3 = aux := by
  unfold lift3 e3
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, zero_smul, one_smul, zero_add]

lemma vel_ortho_of_ortho {θ t : ℝ} (b : S.Block) (w : S.E)
    (h0 : ⟪S.e0, w⟫ = 0) (h1 : ⟪S.e1, w⟫ = 0) (ha : ⟪S.blockAux b, w⟫ = 0)
    (k : Fin (S.countEdge b)) :
    ⟪S.vel θ t ⟨b, k⟩, w⟫ = 0 := by
  have hpl (x y : ℝ) : ⟪S.planeVec x y, w⟫ = 0 := by
    unfold planeVec
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, h0, h1]; ring
  unfold vel; dsimp only
  split_ifs
  · exact hpl _ _
  · unfold lift3 uBase JuBase
    rw [inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_smul_left, hpl, hpl, ha]; ring
  · exact hpl _ _

lemma blockFrame_ortho_fix {θ t : ℝ} (b : S.Block) (l : Fin S.m)
    (h0 : ⟪S.e0, S.initFrame b l⟫ = 0) (h1 : ⟪S.e1, S.initFrame b l⟫ = 0)
    (ha : ⟪S.blockAux b, S.initFrame b l⟫ = 0)
    (k : ℕ) (hk : k < S.countEdge b) :
    blockFrame S θ t b k hk l = S.initFrame b l := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change S.reflE (S.vel θ t ⟨b, ⟨k, by omega⟩⟩ - S.vel θ t ⟨b, ⟨k + 1, hk⟩⟩)
      (blockFrame S θ t b k (by omega) l) = S.initFrame b l
    rw [ih (by omega)]
    apply S.reflE_ortho_fix
    rw [inner_sub_left, S.vel_ortho_of_ortho b _ h0 h1 ha ⟨k, by omega⟩,
      S.vel_ortho_of_ortho b _ h0 h1 ha ⟨k + 1, hk⟩, sub_self]

lemma blockFrame_planar_step {θ t : ℝ} (hθ0 : 0 < θ) (hθ : θ ≤ 1 / 16) (hθβ : 2 * θ < S.β)
    (ht : |t| ≤ 1 / 2) (b : S.Block) (l : Fin S.m) {k : ℕ} (hk : k + 1 < S.countEdge b)
    {α₁ α₂ s : ℝ}
    (hv1 : S.vel θ t ⟨b, ⟨k, by omega⟩⟩ = S.planeVec (Real.cos α₁) (Real.sin α₁))
    (hv2 : S.vel θ t ⟨b, ⟨k + 1, hk⟩⟩ = S.planeVec (Real.cos α₂) (Real.sin α₂))
    (hf1 : blockFrame S θ t b k (by omega) l = s • S.planeVec (-Real.sin α₁) (Real.cos α₁)) :
    blockFrame S θ t b (k + 1) hk l = (-s) • S.planeVec (-Real.sin α₂) (Real.cos α₂) := by
  have hne := S.wallNormal_ne_zero_internal hθ0 hθ hθβ ht b hk
  change S.reflE (S.vel θ t ⟨b, ⟨k, by omega⟩⟩ - S.vel θ t ⟨b, ⟨k + 1, hk⟩⟩)
    (blockFrame S θ t b k (by omega) l) = _
  rw [hv1, hv2] at hne ⊢
  rw [hf1, S.reflE_smul, S.reflE_plane_J hne, smul_neg, ← neg_smul]

lemma passiveAxis_eq_of_adj {i₁ i₂ l : Fin S.m} (h1 : l ≠ i₁) (h2 : l ≠ i₂)
    (hadj : i₁.val + 1 = i₂.val ∨ i₂.val + 1 = i₁.val) :
    S.passiveAxis i₁ l h1 = S.passiveAxis i₂ l h2 := by
  have hne1 : l.val ≠ i₁.val := fun h => h1 (Fin.ext h)
  have hne2 : l.val ≠ i₂.val := fun h => h2 (Fin.ext h)
  unfold passiveAxis
  by_cases hlt1 : l.val < i₁.val
  · have hlt2 : l.val < i₂.val := by omega
    simp only [hlt1, hlt2, ↓reduceDIte]
  · have hlt2 : ¬ l.val < i₂.val := by omega
    simp only [hlt1, hlt2, ↓reduceDIte]

lemma passiveAxis_congr {i₁ i₂ k₁ k₂ : Fin S.m} (hi : i₁ = i₂) (hk : k₁ = k₂)
    (h1 : k₁ ≠ i₁) (h2 : k₂ ≠ i₂) :
    S.passiveAxis i₁ k₁ h1 = S.passiveAxis i₂ k₂ h2 := by
  subst hi hk; rfl

lemma passiveAxis_ortho_extra {i : ℕ} (hi : i + 1 < S.m) {i0 l : Fin S.m}
    (_hi0 : i0.val = i ∨ i0.val = i + 1) (hl : l ≠ i0)
    (hl1 : l.val ≠ i) (hl2 : l.val ≠ i + 1) :
    ⟪S.extraAxis i hi, S.passiveAxis i0 l hl⟫ = 0 := by
  have haux_def : S.extraAxis i hi = EuclideanSpace.single ⟨i + 2, by omega⟩ 1 := rfl
  rw [haux_def]; unfold passiveAxis
  split_ifs with hlt
  · rw [EuclideanSpace.inner_single_left]
    simp [EuclideanSpace.single, PiLp.single_apply, Fin.ext_iff]; omega
  · rw [EuclideanSpace.inner_single_left]
    simp [EuclideanSpace.single, PiLp.single_apply, Fin.ext_iff]; omega

lemma passiveAxis_up_target (i : ℕ) (hi : i + 1 < S.m) :
    S.passiveAxis ⟨i, by omega⟩ ⟨i + 1, hi⟩ (by intro h; have := congrArg Fin.val h; dsimp at this; omega) =
      S.extraAxis i hi ∧
    S.passiveAxis ⟨i + 1, hi⟩ ⟨i, by omega⟩ (by intro h; have := congrArg Fin.val h; dsimp at this; omega) =
      S.extraAxis i hi := by
  constructor
  · unfold passiveAxis extraAxis
    have hnot : ¬ (i + 1 < i) := by omega
    simp only [hnot, ↓reduceDIte]
  · unfold passiveAxis extraAxis
    have hlt : i < i + 1 := by omega
    simp only [hlt, ↓reduceDIte]

private def planarBlockAng (b : S.Block) (θ : ℝ) (k : ℕ) : ℝ :=
  if k = 0 then 2 * (S.baseStart b : ℝ) * S.β
  else if k ≤ S.repCount b then 2 * ((S.baseStart b + 1 : ℕ) : ℝ) * S.β + planarAng (S.repCount b) θ (k - 1)
  else 2 * ((S.baseStart b + 1 + (k - S.repCount b) : ℕ) : ℝ) * S.β

private lemma vel_planar_block (b : S.Block) (hpl : S.blockKind b = .sameAB ∨ S.blockKind b = .sameBA)
    (θ t : ℝ) (k : ℕ) (hk : k < S.countEdge b) :
    S.vel θ t ⟨b, ⟨k, hk⟩⟩ =
      S.planeVec (Real.cos (S.planarBlockAng b θ k)) (Real.sin (S.planarBlockAng b θ k)) := by
  unfold vel planarBlockAng; dsimp only
  split_ifs with h0 hr
  · rfl
  · rcases hpl with hAB | hBA
    · simp only [blockAux, hAB, S.repLocalDir_sameAB hAB, planarDir]
      exact (S.lift3_cos_sin (S.baseStart b + 1) 0 (planarAng (S.repCount b) θ (k - 1))).1
    · simp only [blockAux, hBA, S.repLocalDir_sameBA hBA, planarDir]
      exact (S.lift3_cos_sin (S.baseStart b + 1) 0 (planarAng (S.repCount b) θ (k - 1))).1
  · rfl

private lemma blockFrame_planar_block {θ t : ℝ} (hθ0 : 0 < θ) (hθ : θ ≤ 1 / 16) (hθβ : 2 * θ < S.β)
    (ht : |t| ≤ 1 / 2) (b : S.Block) (hpl : S.blockKind b = .sameAB ∨ S.blockKind b = .sameBA)
    (k : ℕ) (hk : k < S.countEdge b) :
    blockFrame S θ t b k hk (S.act b) =
      ((-1 : ℝ) ^ k * S.swSign b) •
        S.planeVec (-Real.sin (S.planarBlockAng b θ k)) (Real.cos (S.planarBlockAng b θ k)) := by
  induction k with
  | zero =>
    change S.initFrame b (S.act b) = _
    simp [initFrame, planarBlockAng, JuBase]
  | succ k ih =>
    have hstep := S.blockFrame_planar_step hθ0 hθ hθβ ht b (S.act b) hk
      (S.vel_planar_block b hpl θ t k (by omega))
      (S.vel_planar_block b hpl θ t (k + 1) hk)
      (ih (by omega))
    rw [hstep]
    congr 1; rw [pow_succ]; ring

lemma blockKind_act_next (b : S.Block) :
    (∀ i hi, S.blockKind b = .up i hi →
      S.act b = ⟨i, by omega⟩ ∧ S.act (S.nextBlock b) = ⟨i + 1, hi⟩ ∧
      S.swSign b = -1 ∧ S.repCount b = 4 ∧ S.baseSides b = 3 ∧ S.countEdge b = 6) ∧
    (∀ i hi, S.blockKind b = .down i hi →
      S.act b = ⟨i + 1, hi⟩ ∧ S.act (S.nextBlock b) = ⟨i, by omega⟩ ∧
      S.swSign b = 1 ∧ S.repCount b = 5 ∧ S.baseSides b = 3 ∧ S.countEdge b = 7) ∧
    (S.blockKind b = .sameAB →
      S.act (S.nextBlock b) = S.act b ∧ S.swSign b = -1 ∧ S.countEdge b = 5) ∧
    (S.blockKind b = .sameBA →
      S.act (S.nextBlock b) = S.act b ∧ S.swSign b = 1 ∧
      (S.countEdge b = 4 + 2 * S.h ∨ S.countEdge b = 4)) := by
  have hb := b.isLt; have hm := S.hm
  have hnb := S.nextBlock_val b
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i hi hk
    have hk' := hk; unfold blockKind at hk'
    have hlt : b.val + 1 < S.m := by
      by_contra h; simp only [h, ↓reduceDIte] at hk'
      split_ifs at hk'
    have hi_eq : b.val = i := by
      simp only [hlt, ↓reduceDIte] at hk'; cases hk'; rfl
    have hnb_eq : (S.nextBlock b).val = b.val + 1 := by
      rw [hnb, Nat.mod_eq_of_lt (by have := S.nu_ge; omega)]
    refine ⟨Fin.ext (by rw [S.act_val]; dsimp only; split_ifs; all_goals omega),
      Fin.ext (by rw [S.act_val, hnb_eq]; dsimp only; split_ifs; all_goals omega),
      by unfold swSign isB; simp only [show b.val < S.m by omega, ↓reduceIte, Bool.false_eq_true],
      by unfold repCount; rw [hk],
      by unfold baseSides; split_ifs; all_goals omega,
      by unfold countEdge repCount baseSides; rw [hk]; dsimp only; split_ifs; all_goals omega⟩
  · intro i hi hk
    have hk' := hk; unfold blockKind at hk'
    have hge : S.m ≤ b.val ∧ b.val + 1 < 2 * S.m := by
      split_ifs at hk'
      all_goals try cases hk'
      omega
    have hi_eq : 2 * S.m - 2 - b.val = i := by
      simp only [show ¬ (b.val + 1 < S.m) by omega, show ¬ (b.val + 1 = S.m) by omega, hge.2, ↓reduceDIte] at hk'
      cases hk'; rfl
    have hnb_eq : (S.nextBlock b).val = b.val + 1 := by
      rw [hnb, Nat.mod_eq_of_lt (by have := S.nu_ge; omega)]
    refine ⟨Fin.ext (by rw [S.act_val]; dsimp only; split_ifs <;> omega),
      Fin.ext (by rw [S.act_val, hnb_eq]; dsimp only; split_ifs <;> omega),
      by unfold swSign isB; simp only [show ¬ b.val < S.m by omega, show b.val < 2 * S.m by omega, ↓reduceIte],
      by unfold repCount; rw [hk],
      by unfold baseSides; split_ifs <;> omega,
      by unfold countEdge repCount baseSides; rw [hk]; dsimp only; split_ifs <;> omega⟩
  · intro hk
    have hcase : b.val + 1 = S.m ∨ b.val = 2 * S.m := by
      have hk' := hk; unfold blockKind at hk'
      rcases S.nu_cases with ⟨_, hnu⟩ | ⟨_, hnu⟩ <;> (split_ifs at hk' <;> (try cases hk') <;> omega)
    refine ⟨Fin.ext ?_, ?_, ?_⟩
    · rw [S.act_val, S.act_val]
      have hnb_eq : (S.nextBlock b).val = b.val + 1 := by
        rw [hnb]; rcases S.nu_cases with ⟨_, hnu⟩ | ⟨_, hnu⟩
        · rw [Nat.mod_eq_of_lt (by omega)]
        · rw [Nat.mod_eq_of_lt (by omega)]
      rw [hnb_eq]; rcases hcase with h1 | h2 <;> (split_ifs <;> omega)
    · unfold swSign isB
      rcases hcase with h1 | h2
      · simp only [show b.val < S.m by omega, ↓reduceIte, Bool.false_eq_true]
      · rw [h2]; simp only [show ¬ 2 * S.m < S.m by omega, lt_self_iff_false, ↓reduceIte, Bool.false_eq_true]
    · rw [S.countEdge_formula]; rcases hcase with h1 | h2 <;> (split_ifs <;> omega)
  · intro hk
    have hcase : b.val + 1 = 2 * S.m ∨ b.val = 2 * S.m + 1 := by
      have hk' := hk; unfold blockKind at hk'
      rcases S.nu_cases with ⟨_, hnu⟩ | ⟨_, hnu⟩ <;> (split_ifs at hk' <;> (try cases hk') <;> omega)
    refine ⟨Fin.ext ?_, ?_, ?_⟩
    · rw [S.act_val, S.act_val]
      rcases S.nu_cases with ⟨_, hnu⟩ | ⟨_, hnu⟩
      · have hnb0 : (S.nextBlock b).val = 0 := by rw [hnb, show b.val + 1 = 2 * S.nu by omega, Nat.mod_self]
        rw [hnb0]; split_ifs <;> omega
      · rcases hcase with h1 | h2
        · have hnb1 : (S.nextBlock b).val = 2 * S.m := by rw [hnb, Nat.mod_eq_of_lt (by omega)]; omega
          rw [hnb1]; split_ifs <;> omega
        · have hnb0 : (S.nextBlock b).val = 0 := by rw [hnb, show b.val + 1 = 2 * S.nu by omega, Nat.mod_self]
          rw [hnb0]; split_ifs <;> omega
    · unfold swSign isB
      rcases hcase with h1 | h2
      · simp only [show ¬ b.val < S.m by omega, show b.val < 2 * S.m by omega, ↓reduceIte]
      · simp only [show ¬ b.val < S.m by omega, show ¬ b.val < 2 * S.m by omega, show ¬ b.val = 2 * S.m by omega, ↓reduceIte]
    · rw [S.countEdge_formula]
      rcases hcase with h1 | h2
      · left; split_ifs <;> omega
      · right; split_ifs <;> omega

private lemma blockFrame_exMap_chain {θ t : ℝ} (hθ0 : 0 < θ) (hθ : θ ≤ 1 / 4) (ht : |t| ≤ 1 / 2)
    (b : S.Block) (i : ℕ) (hi : i + 1 < S.m) (l : Fin S.m)
    (k0 : ℕ) (hk3 : k0 + 3 < S.countEdge b)
    (_haux : S.blockAux b = S.extraAxis i hi)
    (hv0 : S.vel θ t ⟨b, ⟨k0, by omega⟩⟩ = S.lift3 (S.baseStart b + 1) (S.extraAxis i hi) (exDir θ t 0))
    (hv1 : S.vel θ t ⟨b, ⟨k0 + 1, by omega⟩⟩ = S.lift3 (S.baseStart b + 1) (S.extraAxis i hi) (exDir θ t 1))
    (hv2 : S.vel θ t ⟨b, ⟨k0 + 2, by omega⟩⟩ = S.lift3 (S.baseStart b + 1) (S.extraAxis i hi) (exDir θ t 2))
    (hv3 : S.vel θ t ⟨b, ⟨k0 + 3, hk3⟩⟩ = S.lift3 (S.baseStart b + 1) (S.extraAxis i hi) (exDir θ t 3))
    (w : R3) (hstart : blockFrame S θ t b k0 (by omega) l = S.lift3 (S.baseStart b + 1) (S.extraAxis i hi) w) :
    blockFrame S θ t b (k0 + 3) hk3 l = S.lift3 (S.baseStart b + 1) (S.extraAxis i hi) (exMap θ t w) := by
  have hao := S.extraAxis_ortho i hi
  have hau : ⟪S.extraAxis i hi, S.uBase (S.baseStart b + 1)⟫ = 0 := by
    rw [real_inner_comm]; exact S.planeVec_extra_inner _ _ i hi
  have haJ : ⟪S.extraAxis i hi, S.JuBase (S.baseStart b + 1)⟫ = 0 := by
    rw [real_inner_comm]; exact S.planeVec_extra_inner _ _ i hi
  have hsub (a₁ a₂ : R3) :
      S.lift3 (S.baseStart b + 1) (S.extraAxis i hi) a₁ - S.lift3 (S.baseStart b + 1) (S.extraAxis i hi) a₂ =
      S.lift3 (S.baseStart b + 1) (S.extraAxis i hi) (fun c => a₁ c - a₂ c) := by
    unfold lift3; simp only [sub_smul]; abel
  have hs1 : blockFrame S θ t b (k0 + 1) (by omega) l =
      S.lift3 (S.baseStart b + 1) (S.extraAxis i hi) (refl3 (fun c => exDir θ t 0 c - exDir θ t 1 c) w) := by
    change S.reflE (S.vel θ t ⟨b, ⟨k0, by omega⟩⟩ - S.vel θ t ⟨b, ⟨k0 + 1, by omega⟩⟩)
      (blockFrame S θ t b k0 (by omega) l) = _
    rw [hv0, hv1, hstart, hsub, S.reflE_lift3 hau haJ hao.1]
  have hs2 : blockFrame S θ t b (k0 + 2) (by omega) l =
      S.lift3 (S.baseStart b + 1) (S.extraAxis i hi)
        (refl3 (fun c => exDir θ t 1 c - exDir θ t 2 c) (refl3 (fun c => exDir θ t 0 c - exDir θ t 1 c) w)) := by
    change S.reflE (S.vel θ t ⟨b, ⟨k0 + 1, by omega⟩⟩ - S.vel θ t ⟨b, ⟨k0 + 2, by omega⟩⟩)
      (blockFrame S θ t b (k0 + 1) (by omega) l) = _
    rw [hv1, hv2, hs1, hsub, S.reflE_lift3 hau haJ hao.1]
  have hs3 : blockFrame S θ t b (k0 + 3) hk3 l =
      S.lift3 (S.baseStart b + 1) (S.extraAxis i hi)
        (refl3 (fun c => exDir θ t 2 c - exDir θ t 3 c)
          (refl3 (fun c => exDir θ t 1 c - exDir θ t 2 c)
            (refl3 (fun c => exDir θ t 0 c - exDir θ t 1 c) w))) := by
    change S.reflE (S.vel θ t ⟨b, ⟨k0 + 2, by omega⟩⟩ - S.vel θ t ⟨b, ⟨k0 + 3, hk3⟩⟩)
      (blockFrame S θ t b (k0 + 2) (by omega) l) = _
    rw [hv2, hv3, hs2, hsub, S.reflE_lift3 hau haJ hao.1]
  have hrefl_neg (n v : R3) : refl3 (fun c => -n c) v = refl3 n v := by
    have h := refl3_smul_normal (c := -1) (by norm_num) n v
    simpa [neg_one_mul] using h
  have hfn (a₁ a₂ : R3) : (fun c => a₁ c - a₂ c) = fun c => -(a₂ c - a₁ c) := by funext c; ring
  rw [hs3, hfn (exDir θ t 2), hrefl_neg, hfn (exDir θ t 1), hrefl_neg, hfn (exDir θ t 0), hrefl_neg,
    ← exMap_eq_actual hθ0 hθ ht w]

/-- **Exact Frame Closure Across All `2ν` Switches**:
Transporting `initFrame b` across every internal turn of block `b` produces the exact
incoming frame at `nextBlock b` (`-JuBase` on `act (nextBlock b)`, `passiveAxis` on all other columns)! -/
theorem frame_last {θ t : ℝ} (hθ0 : 0 < θ) (hθ : θ ≤ 1 / 16) (hθβ : 2 * θ < S.β)
    (ht : |t| ≤ 1 / 2)
    (hexJ : exMap θ t (Jv0 θ) = e3) (hexE : exMap θ t e3 = Jv3 θ)
    (b : S.Block) (l : Fin S.m) :
    S.frame θ t (S.lastEdge b) l =
      if hl : l = S.act (S.nextBlock b) then
        -S.JuBase (S.baseStart b + S.baseSides b - 1)
      else
        S.passiveAxis (S.act (S.nextBlock b)) l hl := by
  have hba := S.blockKind_act_next b
  cases hk : S.blockKind b with
  | sameAB =>
    obtain ⟨hact_eq, hsw, hce⟩ := hba.2.2.1 hk
    by_cases hl : l = S.act (S.nextBlock b)
    · simp only [hl, ↓reduceDIte]
      unfold frame lastEdge Blocks.last; dsimp only
      rw [hact_eq, S.blockFrame_planar_block hθ0 hθ hθβ ht b (Or.inl hk)]
      have hk4 : S.countEdge b - 1 = 4 := by omega
      have hrc := S.repCount_ge2 b; have hbs := S.baseSides_ge3 b
      have hce_def : S.countEdge b = S.repCount b + S.baseSides b - 1 := rfl
      have hang : S.planarBlockAng b θ (S.countEdge b - 1) =
          2 * ((S.baseStart b + S.baseSides b - 1 : ℕ) : ℝ) * S.β := by
        unfold planarBlockAng
        have h1 : S.countEdge b - 1 ≠ 0 := by omega
        have h2 : ¬ S.countEdge b - 1 ≤ S.repCount b := by omega
        simp only [h1, h2, ↓reduceIte]
        congr 2; exact_mod_cast (by omega : S.baseStart b + 1 + (S.countEdge b - 1 - S.repCount b) = S.baseStart b + S.baseSides b - 1)
      rw [hang, hk4, hsw]; norm_num; rfl
    · simp only [hl, ↓reduceDIte]
      have hl' : l ≠ S.act b := fun h => hl (h.trans hact_eq.symm)
      have hinit : S.initFrame b l = S.passiveAxis (S.act b) l hl' := by
        unfold initFrame; simp only [hl', ↓reduceDIte]
      have hfix := S.blockFrame_ortho_fix (θ := θ) (t := t) b l
        (by rw [hinit, real_inner_comm]; exact (S.passiveAxis_ortho _ _ _).2.1)
        (by rw [hinit, real_inner_comm]; exact (S.passiveAxis_ortho _ _ _).2.2)
        (by unfold blockAux; rw [hk]; simp)
        (S.countEdge b - 1) (by have := S.countEdge_pos b; omega)
      unfold frame lastEdge Blocks.last; dsimp only
      rw [hfix, hinit]
      congr 1; exact hact_eq.symm
  | sameBA =>
    obtain ⟨hact_eq, hsw, hce_cases⟩ := hba.2.2.2 hk
    by_cases hl : l = S.act (S.nextBlock b)
    · simp only [hl, ↓reduceDIte]
      unfold frame lastEdge Blocks.last; dsimp only
      rw [hact_eq, S.blockFrame_planar_block hθ0 hθ hθβ ht b (Or.inr hk)]
      have hpow : (-1 : ℝ) ^ (S.countEdge b - 1) = -1 := by
        rcases hce_cases with h4h | h4
        · rw [h4h, show 4 + 2 * S.h - 1 = 2 * S.h + 3 by omega, pow_add, pow_mul]; norm_num
        · rw [h4]; norm_num
      have hrc := S.repCount_ge2 b; have hbs := S.baseSides_ge3 b
      have hce_def : S.countEdge b = S.repCount b + S.baseSides b - 1 := rfl
      have hang : S.planarBlockAng b θ (S.countEdge b - 1) =
          2 * ((S.baseStart b + S.baseSides b - 1 : ℕ) : ℝ) * S.β := by
        unfold planarBlockAng
        have h1 : S.countEdge b - 1 ≠ 0 := by omega
        have h2 : ¬ S.countEdge b - 1 ≤ S.repCount b := by omega
        simp only [h1, h2, ↓reduceIte]
        congr 2; exact_mod_cast (by omega : S.baseStart b + 1 + (S.countEdge b - 1 - S.repCount b) = S.baseStart b + S.baseSides b - 1)
      rw [hpow, hsw, hang]; norm_num; rfl
    · simp only [hl, ↓reduceDIte]
      have hl' : l ≠ S.act b := fun h => hl (h.trans hact_eq.symm)
      have hinit : S.initFrame b l = S.passiveAxis (S.act b) l hl' := by
        unfold initFrame; simp only [hl', ↓reduceDIte]
      have hfix := S.blockFrame_ortho_fix (θ := θ) (t := t) b l
        (by rw [hinit, real_inner_comm]; exact (S.passiveAxis_ortho _ _ _).2.1)
        (by rw [hinit, real_inner_comm]; exact (S.passiveAxis_ortho _ _ _).2.2)
        (by unfold blockAux; rw [hk]; simp)
        (S.countEdge b - 1) (by have := S.countEdge_pos b; omega)
      unfold frame lastEdge Blocks.last; dsimp only
      rw [hfix, hinit]
      congr 1; exact hact_eq.symm
  | up i hi =>
    obtain ⟨hact_b, hact_nb, hsw, hrc, hbs, hce⟩ := hba.1 i hi hk
    have haux : S.blockAux b = S.extraAxis i hi := by unfold blockAux; rw [hk]
    have hv0 : S.vel θ t ⟨b, ⟨0, by omega⟩⟩ = S.uBase (S.baseStart b) := by simp [vel]
    have hv1 : S.vel θ t ⟨b, ⟨1, by omega⟩⟩ = S.lift3 (S.baseStart b + 1) (S.extraAxis i hi) (exDir θ t 0) := by
      unfold vel; dsimp only; simp only [show (1 : ℕ) ≠ 0 by omega, show 1 ≤ S.repCount b by omega, ↓reduceDIte, haux, S.repLocalDir_up hk]; rfl
    have hv2 : S.vel θ t ⟨b, ⟨2, by omega⟩⟩ = S.lift3 (S.baseStart b + 1) (S.extraAxis i hi) (exDir θ t 1) := by
      unfold vel; dsimp only; simp only [show (2 : ℕ) ≠ 0 by omega, show 2 ≤ S.repCount b by omega, ↓reduceDIte, haux, S.repLocalDir_up hk]; rfl
    have hv3 : S.vel θ t ⟨b, ⟨3, by omega⟩⟩ = S.lift3 (S.baseStart b + 1) (S.extraAxis i hi) (exDir θ t 2) := by
      unfold vel; dsimp only; simp only [show (3 : ℕ) ≠ 0 by omega, show 3 ≤ S.repCount b by omega, ↓reduceDIte, haux, S.repLocalDir_up hk]; rfl
    have hv4 : S.vel θ t ⟨b, ⟨4, by omega⟩⟩ = S.lift3 (S.baseStart b + 1) (S.extraAxis i hi) (exDir θ t 3) := by
      unfold vel; dsimp only; simp only [show (4 : ℕ) ≠ 0 by omega, show 4 ≤ S.repCount b by omega, ↓reduceDIte, haux, S.repLocalDir_up hk]; rfl
    have hv5 : S.vel θ t ⟨b, ⟨5, by omega⟩⟩ = S.uBase (S.baseStart b + 2) := by
      unfold vel; dsimp only; simp only [show (5 : ℕ) ≠ 0 by omega, show ¬ 5 ≤ S.repCount b by omega, ↓reduceDIte]
      congr 1; omega
    have hv1_pl : S.vel θ t ⟨b, ⟨1, by omega⟩⟩ =
        S.planeVec (Real.cos (2 * ((S.baseStart b + 1 : ℕ) : ℝ) * S.β - θ))
          (Real.sin (2 * ((S.baseStart b + 1 : ℕ) : ℝ) * S.β - θ)) := by
      rw [hv1]
      have h := (S.lift3_cos_sin (S.baseStart b + 1) (S.extraAxis i hi) (-θ)).1
      rw [Real.cos_neg, Real.sin_neg, ← sub_eq_add_neg] at h
      exact h
    have hv4_pl : S.vel θ t ⟨b, ⟨4, by omega⟩⟩ =
        S.planeVec (Real.cos (2 * ((S.baseStart b + 1 : ℕ) : ℝ) * S.β + θ))
          (Real.sin (2 * ((S.baseStart b + 1 : ℕ) : ℝ) * S.β + θ)) := by
      rw [hv4]; exact (S.lift3_cos_sin (S.baseStart b + 1) (S.extraAxis i hi) θ).1
    have hlast_eq : S.frame θ t (S.lastEdge b) l = blockFrame S θ t b 5 (by omega) l := by
      unfold frame lastEdge Blocks.last; dsimp only
      congr 1; omega
    rw [hlast_eq]
    by_cases hl : l = S.act (S.nextBlock b)
    · simp only [hl, ↓reduceDIte]
      have hne_b : l ≠ S.act b := by
        rw [hl, hact_nb, hact_b]; intro h; have := congrArg Fin.val h; dsimp at this; omega
      have hinit : blockFrame S θ t b 0 (by omega) l = S.extraAxis i hi := by
        change S.initFrame b l = _
        unfold initFrame; simp only [hne_b, ↓reduceDIte]
        exact (S.passiveAxis_congr hact_b (hl.trans hact_nb) _ _).trans (S.passiveAxis_up_target i hi).1
      have h1 : blockFrame S θ t b 1 (by omega) l = S.lift3 (S.baseStart b + 1) (S.extraAxis i hi) e3 := by
        change S.reflE (S.vel θ t ⟨b, ⟨0, by omega⟩⟩ - S.vel θ t ⟨b, ⟨1, by omega⟩⟩)
          (blockFrame S θ t b 0 (by omega) l) = _
        rw [hinit, hv0, hv1_pl, S.lift3_e3]
        apply S.reflE_ortho_fix; unfold uBase
        rw [inner_sub_left, S.planeVec_extra_inner, S.planeVec_extra_inner, sub_self]
      have h4 : blockFrame S θ t b 4 (by omega) l =
          (1 : ℝ) • S.planeVec (-Real.sin (2 * ((S.baseStart b + 1 : ℕ) : ℝ) * S.β + θ))
            (Real.cos (2 * ((S.baseStart b + 1 : ℕ) : ℝ) * S.β + θ)) := by
        rw [S.blockFrame_exMap_chain hθ0 (by linarith) ht b i hi l 1 (by omega) haux hv1 hv2 hv3 hv4 e3 h1,
          hexE, S.lift3_Jv3, one_smul]
      have h5 := S.blockFrame_planar_step hθ0 hθ hθβ ht b l (k := 4) (by omega) hv4_pl hv5 h4
      rw [← hl, h5, neg_one_smul, show S.baseStart b + S.baseSides b - 1 = S.baseStart b + 2 by omega]; rfl
    · simp only [hl, ↓reduceDIte]
      by_cases hlb : l = S.act b
      · have hinit : blockFrame S θ t b 0 (by omega) l =
            (-1 : ℝ) • S.planeVec (-Real.sin (2 * (S.baseStart b : ℝ) * S.β))
              (Real.cos (2 * (S.baseStart b : ℝ) * S.β)) := by
          change S.initFrame b l = _
          unfold initFrame; simp only [hlb, ↓reduceDIte, hsw]; rfl
        have h1 : blockFrame S θ t b 1 (by omega) l =
            S.lift3 (S.baseStart b + 1) (S.extraAxis i hi) (Jv0 θ) := by
          have hs := S.blockFrame_planar_step hθ0 hθ hθβ ht b l (k := 0) (by omega) hv0 hv1_pl hinit
          rw [hs, neg_neg, one_smul, ← S.lift3_Jv0]
        have h4 : blockFrame S θ t b 4 (by omega) l = S.extraAxis i hi := by
          rw [S.blockFrame_exMap_chain hθ0 (by linarith) ht b i hi l 1 (by omega) haux hv1 hv2 hv3 hv4 (Jv0 θ) h1,
            hexJ, S.lift3_e3]
        have h5 : blockFrame S θ t b 5 (by omega) l = S.extraAxis i hi := by
          change S.reflE (S.vel θ t ⟨b, ⟨4, by omega⟩⟩ - S.vel θ t ⟨b, ⟨5, by omega⟩⟩)
            (blockFrame S θ t b 4 (by omega) l) = _
          rw [h4, hv4_pl, hv5]
          apply S.reflE_ortho_fix; unfold uBase
          rw [inner_sub_left, S.planeVec_extra_inner, S.planeVec_extra_inner, sub_self]
        rw [h5]
        exact (S.passiveAxis_up_target i hi).2.symm.trans (S.passiveAxis_congr hact_nb.symm (hlb.trans hact_b).symm _ _)
      · have hinit : S.initFrame b l = S.passiveAxis (S.act b) l hlb := by
          unfold initFrame; simp only [hlb, ↓reduceDIte]
        have hl_ne_i : l.val ≠ i := fun h => hlb (Fin.ext (by rw [hact_b]; exact h))
        have hl_ne_i1 : l.val ≠ i + 1 := fun h => hl (Fin.ext (by rw [hact_nb]; exact h))
        have hfix := S.blockFrame_ortho_fix (θ := θ) (t := t) b l
          (by rw [hinit, real_inner_comm]; exact (S.passiveAxis_ortho _ _ _).2.1)
          (by rw [hinit, real_inner_comm]; exact (S.passiveAxis_ortho _ _ _).2.2)
          (by rw [haux, hinit]; exact S.passiveAxis_ortho_extra hi (Or.inl (by rw [hact_b])) hlb hl_ne_i hl_ne_i1)
          5 (by omega)
        rw [hfix, hinit]
        exact S.passiveAxis_eq_of_adj hlb hl (Or.inl (by rw [hact_b, hact_nb]))
  | down i hi =>
    obtain ⟨hact_b, hact_nb, hsw, hrc, hbs, hce⟩ := hba.2.1 i hi hk
    have haux : S.blockAux b = S.extraAxis i hi := by unfold blockAux; rw [hk]
    have hv0 : S.vel θ t ⟨b, ⟨0, by omega⟩⟩ = S.uBase (S.baseStart b) := by simp [vel]
    have hv1 : S.vel θ t ⟨b, ⟨1, by omega⟩⟩ = S.lift3 (S.baseStart b + 1) (S.extraAxis i hi) (dsDir θ t 0) := by
      unfold vel; dsimp only; simp only [show (1 : ℕ) ≠ 0 by omega, show 1 ≤ S.repCount b by omega, ↓reduceDIte, haux, S.repLocalDir_down hk]; rfl
    have hv2 : S.vel θ t ⟨b, ⟨2, by omega⟩⟩ = S.lift3 (S.baseStart b + 1) (S.extraAxis i hi) (exDir θ t 0) := by
      unfold vel; dsimp only; simp only [show (2 : ℕ) ≠ 0 by omega, show 2 ≤ S.repCount b by omega, ↓reduceDIte, haux, S.repLocalDir_down hk]; rfl
    have hv3 : S.vel θ t ⟨b, ⟨3, by omega⟩⟩ = S.lift3 (S.baseStart b + 1) (S.extraAxis i hi) (exDir θ t 1) := by
      unfold vel; dsimp only; simp only [show (3 : ℕ) ≠ 0 by omega, show 3 ≤ S.repCount b by omega, ↓reduceDIte, haux, S.repLocalDir_down hk]; rfl
    have hv4 : S.vel θ t ⟨b, ⟨4, by omega⟩⟩ = S.lift3 (S.baseStart b + 1) (S.extraAxis i hi) (exDir θ t 2) := by
      unfold vel; dsimp only; simp only [show (4 : ℕ) ≠ 0 by omega, show 4 ≤ S.repCount b by omega, ↓reduceDIte, haux, S.repLocalDir_down hk]; rfl
    have hv5 : S.vel θ t ⟨b, ⟨5, by omega⟩⟩ = S.lift3 (S.baseStart b + 1) (S.extraAxis i hi) (exDir θ t 3) := by
      unfold vel; dsimp only; simp only [show (5 : ℕ) ≠ 0 by omega, show 5 ≤ S.repCount b by omega, ↓reduceDIte, haux, S.repLocalDir_down hk]; rfl
    have hv6 : S.vel θ t ⟨b, ⟨6, by omega⟩⟩ = S.uBase (S.baseStart b + 2) := by
      unfold vel; dsimp only; simp only [show (6 : ℕ) ≠ 0 by omega, show ¬ 6 ≤ S.repCount b by omega, ↓reduceDIte]
      congr 1; omega
    have hv1_pl : S.vel θ t ⟨b, ⟨1, by omega⟩⟩ =
        S.planeVec (Real.cos (2 * ((S.baseStart b + 1 : ℕ) : ℝ) * S.β - 2 * θ))
          (Real.sin (2 * ((S.baseStart b + 1 : ℕ) : ℝ) * S.β - 2 * θ)) := by
      rw [hv1]
      have h := (S.lift3_cos_sin (S.baseStart b + 1) (S.extraAxis i hi) (-(2 * θ))).1
      rw [Real.cos_neg, Real.sin_neg, ← sub_eq_add_neg] at h
      exact h
    have hv2_pl : S.vel θ t ⟨b, ⟨2, by omega⟩⟩ =
        S.planeVec (Real.cos (2 * ((S.baseStart b + 1 : ℕ) : ℝ) * S.β - θ))
          (Real.sin (2 * ((S.baseStart b + 1 : ℕ) : ℝ) * S.β - θ)) := by
      rw [hv2]
      have h := (S.lift3_cos_sin (S.baseStart b + 1) (S.extraAxis i hi) (-θ)).1
      rw [Real.cos_neg, Real.sin_neg, ← sub_eq_add_neg] at h
      exact h
    have hv5_pl : S.vel θ t ⟨b, ⟨5, by omega⟩⟩ =
        S.planeVec (Real.cos (2 * ((S.baseStart b + 1 : ℕ) : ℝ) * S.β + θ))
          (Real.sin (2 * ((S.baseStart b + 1 : ℕ) : ℝ) * S.β + θ)) := by
      rw [hv5]; exact (S.lift3_cos_sin (S.baseStart b + 1) (S.extraAxis i hi) θ).1
    have hlast_eq : S.frame θ t (S.lastEdge b) l = blockFrame S θ t b 6 (by omega) l := by
      unfold frame lastEdge Blocks.last; dsimp only
      congr 1; omega
    rw [hlast_eq]
    by_cases hl : l = S.act (S.nextBlock b)
    · simp only [hl, ↓reduceDIte]
      have hne_b : l ≠ S.act b := by
        rw [hl, hact_nb, hact_b]; intro h; have := congrArg Fin.val h; dsimp at this; omega
      have hinit : blockFrame S θ t b 0 (by omega) l = S.extraAxis i hi := by
        change S.initFrame b l = _
        unfold initFrame; simp only [hne_b, ↓reduceDIte]
        exact (S.passiveAxis_congr hact_b (hl.trans hact_nb) _ _).trans (S.passiveAxis_up_target i hi).2
      have h1 : blockFrame S θ t b 1 (by omega) l = S.extraAxis i hi := by
        change S.reflE (S.vel θ t ⟨b, ⟨0, by omega⟩⟩ - S.vel θ t ⟨b, ⟨1, by omega⟩⟩)
          (blockFrame S θ t b 0 (by omega) l) = _
        rw [hinit, hv0, hv1_pl]
        apply S.reflE_ortho_fix; unfold uBase
        rw [inner_sub_left, S.planeVec_extra_inner, S.planeVec_extra_inner, sub_self]
      have h2 : blockFrame S θ t b 2 (by omega) l = S.lift3 (S.baseStart b + 1) (S.extraAxis i hi) e3 := by
        change S.reflE (S.vel θ t ⟨b, ⟨1, by omega⟩⟩ - S.vel θ t ⟨b, ⟨2, by omega⟩⟩)
          (blockFrame S θ t b 1 (by omega) l) = _
        rw [h1, hv1_pl, hv2_pl, S.lift3_e3]
        apply S.reflE_ortho_fix
        rw [inner_sub_left, S.planeVec_extra_inner, S.planeVec_extra_inner, sub_self]
      have h5 : blockFrame S θ t b 5 (by omega) l =
          (1 : ℝ) • S.planeVec (-Real.sin (2 * ((S.baseStart b + 1 : ℕ) : ℝ) * S.β + θ))
            (Real.cos (2 * ((S.baseStart b + 1 : ℕ) : ℝ) * S.β + θ)) := by
        rw [S.blockFrame_exMap_chain hθ0 (by linarith) ht b i hi l 2 (by omega) haux hv2 hv3 hv4 hv5 e3 h2,
          hexE, S.lift3_Jv3, one_smul]
      have h6 := S.blockFrame_planar_step hθ0 hθ hθβ ht b l (k := 5) (by omega) hv5_pl hv6 h5
      rw [← hl, h6, neg_one_smul, show S.baseStart b + S.baseSides b - 1 = S.baseStart b + 2 by omega]; rfl
    · simp only [hl, ↓reduceDIte]
      by_cases hlb : l = S.act b
      · have hinit : blockFrame S θ t b 0 (by omega) l =
            (1 : ℝ) • S.planeVec (-Real.sin (2 * (S.baseStart b : ℝ) * S.β))
              (Real.cos (2 * (S.baseStart b : ℝ) * S.β)) := by
          change S.initFrame b l = _
          unfold initFrame; simp only [hlb, ↓reduceDIte, hsw]; rfl
        have h1 := S.blockFrame_planar_step hθ0 hθ hθβ ht b l (k := 0) (by omega) hv0 hv1_pl hinit
        have h2 : blockFrame S θ t b 2 (by omega) l =
            S.lift3 (S.baseStart b + 1) (S.extraAxis i hi) (Jv0 θ) := by
          have hs := S.blockFrame_planar_step hθ0 hθ hθβ ht b l (k := 1) (by omega) hv1_pl hv2_pl h1
          rw [hs, neg_neg, one_smul, ← S.lift3_Jv0]
        have h5 : blockFrame S θ t b 5 (by omega) l = S.extraAxis i hi := by
          rw [S.blockFrame_exMap_chain hθ0 (by linarith) ht b i hi l 2 (by omega) haux hv2 hv3 hv4 hv5 (Jv0 θ) h2,
            hexJ, S.lift3_e3]
        have h6 : blockFrame S θ t b 6 (by omega) l = S.extraAxis i hi := by
          change S.reflE (S.vel θ t ⟨b, ⟨5, by omega⟩⟩ - S.vel θ t ⟨b, ⟨6, by omega⟩⟩)
            (blockFrame S θ t b 5 (by omega) l) = _
          rw [h5, hv5_pl, hv6]
          apply S.reflE_ortho_fix; unfold uBase
          rw [inner_sub_left, S.planeVec_extra_inner, S.planeVec_extra_inner, sub_self]
        rw [h6]
        exact (S.passiveAxis_up_target i hi).1.symm.trans (S.passiveAxis_congr hact_nb.symm (hlb.trans hact_b).symm _ _)
      · have hinit : S.initFrame b l = S.passiveAxis (S.act b) l hlb := by
          unfold initFrame; simp only [hlb, ↓reduceDIte]
        have hl_ne_i1 : l.val ≠ i + 1 := fun h => hlb (Fin.ext (by rw [hact_b]; exact h))
        have hl_ne_i : l.val ≠ i := fun h => hl (Fin.ext (by rw [hact_nb]; exact h))
        have hfix := S.blockFrame_ortho_fix (θ := θ) (t := t) b l
          (by rw [hinit, real_inner_comm]; exact (S.passiveAxis_ortho _ _ _).2.1)
          (by rw [hinit, real_inner_comm]; exact (S.passiveAxis_ortho _ _ _).2.2)
          (by rw [haux, hinit]; exact S.passiveAxis_ortho_extra hi (Or.inr (by rw [hact_b])) hlb hl_ne_i hl_ne_i1)
          6 (by omega)
        rw [hfix, hinit]
        exact S.passiveAxis_eq_of_adj hlb hl (Or.inr (by rw [hact_b, hact_nb]))

/-! ### Section 3: Uniform `O(θ)` Perturbation Bounds, Strict Convex Support, Origin Interior & `Axes` -/

private lemma sin_abs_le_abs (x : ℝ) : |Real.sin x| ≤ |x| := Real.abs_sin_le_abs

private lemma one_sub_cos_le_sq {x : ℝ} : 1 - Real.cos x ≤ x ^ 2 / 2 := by
  have h : 1 - x ^ 2 / 2 ≤ Real.cos x := Real.one_sub_sq_div_two_le_cos
  linarith

private lemma sin_ge_half {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) : x / 2 ≤ Real.sin x := by
  rcases eq_or_lt_of_le hx0 with rfl | hpos
  · simp
  · have hlt := Real.sin_gt_sub_cube hpos
    have hsq : x ^ 2 ≤ 1 / 4 := by nlinarith
    have hcb : x ^ 3 ≤ x / 4 := by nlinarith
    linarith

lemma repCount_le_maxR (b : S.Block) : S.repCount b ≤ 2 * S.h + 5 := by
  unfold repCount
  cases S.blockKind b with
  | up _ _ => dsimp only; omega
  | down _ _ => dsimp only; omega
  | sameAB => dsimp only; split_ifs <;> omega
  | sameBA => dsimp only; split_ifs <;> omega

lemma repLocalDir_approx {θ t : ℝ} (hθ0 : 0 < θ) (hθ : θ ≤ 1 / 16) (ht : |t| ≤ 1 / 2)
    (b : S.Block) (r : Fin (S.repCount b)) :
    1 - 2 * θ ^ 2 ≤ S.repLocalDir b θ t r 0 ∧ S.repLocalDir b θ t r 0 ≤ 1 ∧
    |S.repLocalDir b θ t r 1| ≤ 2 * θ ∧ |S.repLocalDir b θ t r 2| ≤ θ := by
  have hθ' : |θ| ≤ 1 / 4 := by rw [abs_of_pos hθ0]; linarith
  have hsle : |Real.sin θ| ≤ θ := by
    calc |Real.sin θ| ≤ |θ| := Real.abs_sin_le_abs
    _ = θ := abs_of_pos hθ0
  have hs2le : |Real.sin (2 * θ)| ≤ 2 * θ := by
    calc |Real.sin (2 * θ)| ≤ |2 * θ| := Real.abs_sin_le_abs
    _ = 2 * θ := abs_of_pos (by linarith)
  have hc1 : 1 - 2 * θ ^ 2 ≤ Real.cos θ := by nlinarith [one_sub_cos_le_sq (x := θ)]
  have hc2 : 1 - 2 * θ ^ 2 ≤ Real.cos (2 * θ) := by nlinarith [one_sub_cos_le_sq (x := 2 * θ)]
  have ha1 : 1 - 2 * θ ^ 2 ≤ aVal θ t := by
    have ⟨halo, _⟩ := aVal_quad_bounds hθ0 hθ ht
    have ht2 : t ^ 2 ≤ 1 / 4 := by nlinarith [abs_le.mp ht]
    have hs0 := Real.sin_pos_of_pos_of_lt_pi hθ0 (by linarith [Real.two_le_pi])
    have hs2 : Real.sin θ ^ 2 ≤ θ ^ 2 := by nlinarith [abs_le.mp hsle]
    have hθ2 : θ ^ 2 ≤ 1 / 256 := by nlinarith
    have hs4 : Real.sin θ ^ 4 ≤ θ ^ 2 / 4 := by nlinarith [sq_nonneg (Real.sin θ)]
    nlinarith [sq_nonneg (Real.sin θ)]
  have ha_le1 : aVal θ t ≤ 1 := by
    have h1 := (aVal_quad_bounds hθ0 hθ ht).2
    have h2 : 0 ≤ (1 + t ^ 2) / 4 * Real.sin θ ^ 2 / 2 := by positivity
    linarith
  have hts_le : |t * Real.sin θ / 2| ≤ θ := by
    rw [abs_div, abs_mul, abs_two]
    have := mul_le_mul ht hsle (abs_nonneg _) (by norm_num)
    linarith
  have hts_neg_le : |-t * Real.sin θ / 2| ≤ θ := by
    rw [show -t * Real.sin θ / 2 = -(t * Real.sin θ / 2) by ring, abs_neg]; exact hts_le
  cases hk : S.blockKind b with
  | up i hi =>
    have hrc4 : S.repCount b = 4 := by unfold repCount; rw [hk]
    rw [S.repLocalDir_up hk]
    have hcases : r.val = 0 ∨ r.val = 1 ∨ r.val = 2 ∨ r.val = 3 := by have := r.isLt; omega
    rcases hcases with hr | hr | hr | hr
    · simp only [hr, exDir, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      exact ⟨hc1, Real.cos_le_one _, by rw [abs_neg]; linarith, by simp [hθ0.le]⟩
    · simp only [hr, exDir, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      exact ⟨ha1, ha_le1, by rw [abs_div, abs_neg, abs_two]; linarith, hts_le⟩
    · simp only [hr, exDir, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      exact ⟨ha1, ha_le1, by rw [abs_div, abs_two]; linarith, hts_neg_le⟩
    · simp only [hr, exDir, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      exact ⟨hc1, Real.cos_le_one _, by linarith, by simp [hθ0.le]⟩
  | down i hi =>
    have hrc5 : S.repCount b = 5 := by unfold repCount; rw [hk]
    rw [S.repLocalDir_down hk]
    have hcases : r.val = 0 ∨ r.val = 1 ∨ r.val = 2 ∨ r.val = 3 ∨ r.val = 4 := by have := r.isLt; omega
    rcases hcases with hr | hr | hr | hr | hr
    · simp only [hr, dsDir, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      exact ⟨hc2, Real.cos_le_one _, by rw [abs_neg]; exact hs2le, by simp [hθ0.le]⟩
    · simp only [hr, dsDir, exDir, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      exact ⟨hc1, Real.cos_le_one _, by rw [abs_neg]; linarith, by simp [hθ0.le]⟩
    · simp only [hr, dsDir, exDir, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      exact ⟨ha1, ha_le1, by rw [abs_div, abs_neg, abs_two]; linarith, hts_le⟩
    · simp only [hr, dsDir, exDir, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      exact ⟨ha1, ha_le1, by rw [abs_div, abs_two]; linarith, hts_neg_le⟩
    · simp only [hr, dsDir, exDir, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      exact ⟨hc1, Real.cos_le_one _, by linarith, by simp [hθ0.le]⟩
  | sameAB =>
    rw [S.repLocalDir_sameAB hk]
    simp only [planarDir, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have habs : |planarAng (S.repCount b) θ r.val| ≤ θ := planar_ang_bounds (S.repCount_ge2 b) hθ0 r
    have hsq : planarAng (S.repCount b) θ r.val ^ 2 ≤ θ ^ 2 := by nlinarith [abs_le.mp habs]
    refine ⟨by nlinarith [one_sub_cos_le_sq (x := planarAng (S.repCount b) θ r.val)], Real.cos_le_one _, ?_, by simp [hθ0.le]⟩
    calc |Real.sin (planarAng (S.repCount b) θ r.val)| ≤ |planarAng (S.repCount b) θ r.val| := Real.abs_sin_le_abs
    _ ≤ 2 * θ := by linarith
  | sameBA =>
    rw [S.repLocalDir_sameBA hk]
    simp only [planarDir, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have habs : |planarAng (S.repCount b) θ r.val| ≤ θ := planar_ang_bounds (S.repCount_ge2 b) hθ0 r
    have hsq : planarAng (S.repCount b) θ r.val ^ 2 ≤ θ ^ 2 := by nlinarith [abs_le.mp habs]
    refine ⟨by nlinarith [one_sub_cos_le_sq (x := planarAng (S.repCount b) θ r.val)], Real.cos_le_one _, ?_, by simp [hθ0.le]⟩
    calc |Real.sin (planarAng (S.repCount b) θ r.val)| ≤ |planarAng (S.repCount b) θ r.val| := Real.abs_sin_le_abs
    _ ≤ 2 * θ := by linarith

lemma blockAux_norm_le_one (b : S.Block) : ‖S.blockAux b‖ ≤ 1 := by
  unfold blockAux
  cases S.blockKind b with
  | up i hi =>
    have h := (S.extraAxis_ortho i hi).1
    rw [real_inner_self_eq_norm_sq] at h
    nlinarith [norm_nonneg (S.extraAxis i hi)]
  | down i hi =>
    have h := (S.extraAxis_ortho i hi).1
    rw [real_inner_self_eq_norm_sq] at h
    nlinarith [norm_nonneg (S.extraAxis i hi)]
  | sameAB => simp
  | sameBA => simp

lemma vel_approx {θ t : ℝ} (hθ0 : 0 < θ) (hθ : θ ≤ 1 / 16) (ht : |t| ≤ 1 / 2) (a : S.Edge) :
    ‖S.vel θ t a - S.uBase (S.edgeSide a)‖ ≤ 4 * θ := by
  unfold vel edgeSide; dsimp only
  split_ifs with h0 hr
  · simp [hθ0.le]
  · obtain ⟨h0lo, h0hi, h1, h2⟩ := S.repLocalDir_approx hθ0 hθ ht a.1 ⟨a.2.val - 1, by omega⟩
    have hdiff : S.lift3 (S.baseStart a.1 + 1) (S.blockAux a.1) (S.repLocalDir a.1 θ t ⟨a.2.val - 1, by omega⟩) -
        S.uBase (S.baseStart a.1 + 1) =
        (S.repLocalDir a.1 θ t ⟨a.2.val - 1, by omega⟩ 0 - 1) • S.uBase (S.baseStart a.1 + 1) +
        S.repLocalDir a.1 θ t ⟨a.2.val - 1, by omega⟩ 1 • S.JuBase (S.baseStart a.1 + 1) +
        S.repLocalDir a.1 θ t ⟨a.2.val - 1, by omega⟩ 2 • S.blockAux a.1 := by
      unfold lift3; rw [sub_smul, one_smul]; abel
    rw [hdiff]
    have hu := S.uBase_norm (S.baseStart a.1 + 1)
    have hJu : ‖S.JuBase (S.baseStart a.1 + 1)‖ = 1 := by
      have h := (S.uBase_ortho (S.baseStart a.1 + 1)).2.1
      rw [real_inner_self_eq_norm_sq] at h; nlinarith [norm_nonneg (S.JuBase (S.baseStart a.1 + 1))]
    have haux := S.blockAux_norm_le_one a.1
    have htr2 := norm_add_le
      ((S.repLocalDir a.1 θ t ⟨a.2.val - 1, by omega⟩ 0 - 1) • S.uBase (S.baseStart a.1 + 1))
      (S.repLocalDir a.1 θ t ⟨a.2.val - 1, by omega⟩ 1 • S.JuBase (S.baseStart a.1 + 1))
    have hn0 : ‖(S.repLocalDir a.1 θ t ⟨a.2.val - 1, by omega⟩ 0 - 1) • S.uBase (S.baseStart a.1 + 1)‖ ≤ θ := by
      rw [norm_smul, hu, mul_one, Real.norm_eq_abs, abs_le]
      exact ⟨by nlinarith, by linarith⟩
    have hn1 : ‖S.repLocalDir a.1 θ t ⟨a.2.val - 1, by omega⟩ 1 • S.JuBase (S.baseStart a.1 + 1)‖ ≤ 2 * θ := by
      rw [norm_smul, hJu, mul_one, Real.norm_eq_abs]; exact h1
    have hn2 : ‖S.repLocalDir a.1 θ t ⟨a.2.val - 1, by omega⟩ 2 • S.blockAux a.1‖ ≤ θ := by
      rw [norm_smul, Real.norm_eq_abs]
      calc |S.repLocalDir a.1 θ t ⟨a.2.val - 1, by omega⟩ 2| * ‖S.blockAux a.1‖
          ≤ θ * 1 := mul_le_mul h2 haux (norm_nonneg _) hθ0.le
      _ = θ := mul_one θ
    linarith [norm_add_le
      ((S.repLocalDir a.1 θ t ⟨a.2.val - 1, by omega⟩ 0 - 1) • S.uBase (S.baseStart a.1 + 1) +
        S.repLocalDir a.1 θ t ⟨a.2.val - 1, by omega⟩ 1 • S.JuBase (S.baseStart a.1 + 1))
      (S.repLocalDir a.1 θ t ⟨a.2.val - 1, by omega⟩ 2 • S.blockAux a.1)]
  · simp [hθ0.le]

lemma repLocalLen_sum_le_two {θ t : ℝ} (hθ0 : 0 < θ) (hθ : θ ≤ 1 / 16) (ht : |t| ≤ 1 / 2)
    (b : S.Block) :
    (∑ r : Fin (S.repCount b), S.repLocalLen b θ t r) ≤ 2 := by
  have hdisp := S.rep_sum_disp b hθ0 hθ ht
  have hdot := congrArg (fun x => ⟪S.uBase (S.baseStart b + 1), x⟫) hdisp
  rw [(S.uBase_ortho _).1, inner_sum] at hdot
  have hterm (r : Fin (S.repCount b)) :
      ⟪S.uBase (S.baseStart b + 1),
        S.repLocalLen b θ t r • S.lift3 (S.baseStart b + 1) (S.blockAux b) (S.repLocalDir b θ t r)⟫ =
      S.repLocalLen b θ t r * S.repLocalDir b θ t r 0 := by
    rw [real_inner_smul_right]; congr 1
    unfold lift3; simp only [inner_add_right, real_inner_smul_right, (S.uBase_ortho _).1, (S.uBase_ortho _).2.2]
    have haux0 : ⟪S.uBase (S.baseStart b + 1), S.blockAux b⟫ = 0 := by
      unfold blockAux; cases S.blockKind b <;> try simp
      · exact S.planeVec_extra_inner _ _ _ _
      · exact S.planeVec_extra_inner _ _ _ _
    rw [haux0]; ring
  simp_rw [hterm] at hdot
  have hle : (1 / 2 : ℝ) * ∑ r : Fin (S.repCount b), S.repLocalLen b θ t r ≤
      ∑ r : Fin (S.repCount b), S.repLocalLen b θ t r * S.repLocalDir b θ t r 0 := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro r _
    have hlp : 0 < S.repLocalLen b θ t r := by
      have hpos := S.len_pos hθ0 hθ ht ⟨b, ⟨r.val + 1, by have := r.isLt; have := S.baseSides_ge3 b; unfold countEdge; omega⟩⟩
      unfold len at hpos; dsimp only at hpos
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, show r.val + 1 ≤ S.repCount b by omega, ↓reduceDIte,
        Nat.add_sub_cancel] at hpos
      exact hpos
    have h0lo : 1 / 2 ≤ S.repLocalDir b θ t r 0 := by
      have := (S.repLocalDir_approx hθ0 hθ ht b r).1; nlinarith
    nlinarith
  linarith

lemma rep_pt_approx {θ t : ℝ} (hθ0 : 0 < θ) (hθ : θ ≤ 1 / 16) (ht : |t| ≤ 1 / 2)
    (b : S.Block) (k : ℕ) (hk1 : 1 ≤ k) (hkr : k ≤ S.repCount b) :
    ∃ lam : ℝ, 0 ≤ lam ∧ lam ≤ 1 ∧
      ‖S.pt θ t ⟨b, ⟨k, by have := S.baseSides_ge3 b; unfold countEdge; omega⟩⟩ -
        ((1 - lam) • S.PBase (S.baseStart b + 1) + lam • S.PBase (S.baseStart b + 2))‖ ≤ 6 * θ := by
  let F := Finset.univ.filter (fun r : Fin (S.repCount b) => r.val < k - 1)
  let lam := ∑ r ∈ F, S.repLocalLen b θ t r * S.repLocalDir b θ t r 0
  have hlp (r : Fin (S.repCount b)) : 0 < S.repLocalLen b θ t r := by
    have hpos := S.len_pos hθ0 hθ ht ⟨b, ⟨r.val + 1, by have := r.isLt; have := S.baseSides_ge3 b; unfold countEdge; omega⟩⟩
    unfold len at hpos; dsimp only at hpos
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, show r.val + 1 ≤ S.repCount b by omega, ↓reduceDIte,
      Nat.add_sub_cancel] at hpos
    exact hpos
  have hterm_nn (r : Fin (S.repCount b)) : 0 ≤ S.repLocalLen b θ t r * S.repLocalDir b θ t r 0 := by
    have := (S.repLocalDir_approx hθ0 hθ ht b r).1
    exact mul_nonneg (hlp r).le (by nlinarith)
  have hlam_nn : 0 ≤ lam := Finset.sum_nonneg fun r _ => hterm_nn r
  have hlam_le1 : lam ≤ 1 := by
    have hdisp := S.rep_sum_disp b hθ0 hθ ht
    have hdot := congrArg (fun x => ⟪S.uBase (S.baseStart b + 1), x⟫) hdisp
    rw [(S.uBase_ortho _).1, inner_sum] at hdot
    have hterm (r : Fin (S.repCount b)) :
        ⟪S.uBase (S.baseStart b + 1),
          S.repLocalLen b θ t r • S.lift3 (S.baseStart b + 1) (S.blockAux b) (S.repLocalDir b θ t r)⟫ =
        S.repLocalLen b θ t r * S.repLocalDir b θ t r 0 := by
      rw [real_inner_smul_right]; congr 1
      unfold lift3; simp only [inner_add_right, real_inner_smul_right, (S.uBase_ortho _).1, (S.uBase_ortho _).2.2]
      have haux0 : ⟪S.uBase (S.baseStart b + 1), S.blockAux b⟫ = 0 := by
        unfold blockAux; cases S.blockKind b <;> try simp
        · exact S.planeVec_extra_inner _ _ _ _
        · exact S.planeVec_extra_inner _ _ _ _
      rw [haux0]; ring
    simp_rw [hterm] at hdot
    calc lam ≤ ∑ r : Fin (S.repCount b), S.repLocalLen b θ t r * S.repLocalDir b θ t r 0 :=
        Finset.sum_le_univ_sum_of_nonneg hterm_nn
    _ = 1 := hdot
  refine ⟨lam, hlam_nn, hlam_le1, ?_⟩
  have hseg : (1 - lam) • S.PBase (S.baseStart b + 1) + lam • S.PBase (S.baseStart b + 2) =
      S.PBase (S.baseStart b + 1) + lam • S.uBase (S.baseStart b + 1) := by
    have hst := S.PBase_step (S.baseStart b + 1)
    rw [show S.baseStart b + 1 + 1 = S.baseStart b + 2 by omega] at hst
    rw [← hst, sub_smul, one_smul, smul_sub]; abel
  rw [hseg]
  unfold pt; dsimp only
  simp only [show k ≠ 0 by omega, hkr, ↓reduceDIte]
  have hdiff : (S.PBase (S.baseStart b + 1) +
      ∑ r ∈ F, S.repLocalLen b θ t r • S.lift3 (S.baseStart b + 1) (S.blockAux b) (S.repLocalDir b θ t r)) -
      (S.PBase (S.baseStart b + 1) + lam • S.uBase (S.baseStart b + 1)) =
      (∑ r ∈ F, S.repLocalLen b θ t r * S.repLocalDir b θ t r 1) • S.JuBase (S.baseStart b + 1) +
      (∑ r ∈ F, S.repLocalLen b θ t r * S.repLocalDir b θ t r 2) • S.blockAux b := by
    simp only [lift3, smul_add, smul_smul, Finset.sum_add_distrib, ← Finset.sum_smul, lam]
    abel
  rw [hdiff]
  have hsumL : ∑ r ∈ F, S.repLocalLen b θ t r ≤ 2 :=
    (Finset.sum_le_univ_sum_of_nonneg fun r => (hlp r).le).trans (S.repLocalLen_sum_le_two hθ0 hθ ht b)
  have hJu : ‖S.JuBase (S.baseStart b + 1)‖ = 1 := by
    have h := (S.uBase_ortho (S.baseStart b + 1)).2.1
    rw [real_inner_self_eq_norm_sq] at h; nlinarith [norm_nonneg (S.JuBase (S.baseStart b + 1))]
  have hc1 : |∑ r ∈ F, S.repLocalLen b θ t r * S.repLocalDir b θ t r 1| ≤ 4 * θ := by
    calc |∑ r ∈ F, S.repLocalLen b θ t r * S.repLocalDir b θ t r 1|
        ≤ ∑ r ∈ F, |S.repLocalLen b θ t r * S.repLocalDir b θ t r 1| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ r ∈ F, S.repLocalLen b θ t r * (2 * θ) := by
        apply Finset.sum_le_sum; intro r _
        rw [abs_mul, abs_of_pos (hlp r)]
        exact mul_le_mul_of_nonneg_left (S.repLocalDir_approx hθ0 hθ ht b r).2.2.1 (hlp r).le
    _ = (∑ r ∈ F, S.repLocalLen b θ t r) * (2 * θ) := (Finset.sum_mul _ _ _).symm
    _ ≤ 2 * (2 * θ) := mul_le_mul_of_nonneg_right hsumL (by linarith)
    _ = 4 * θ := by ring
  have hc2 : |∑ r ∈ F, S.repLocalLen b θ t r * S.repLocalDir b θ t r 2| ≤ 2 * θ := by
    calc |∑ r ∈ F, S.repLocalLen b θ t r * S.repLocalDir b θ t r 2|
        ≤ ∑ r ∈ F, |S.repLocalLen b θ t r * S.repLocalDir b θ t r 2| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ r ∈ F, S.repLocalLen b θ t r * θ := by
        apply Finset.sum_le_sum; intro r _
        rw [abs_mul, abs_of_pos (hlp r)]
        exact mul_le_mul_of_nonneg_left (S.repLocalDir_approx hθ0 hθ ht b r).2.2.2 (hlp r).le
    _ = (∑ r ∈ F, S.repLocalLen b θ t r) * θ := (Finset.sum_mul _ _ _).symm
    _ ≤ 2 * θ := mul_le_mul_of_nonneg_right hsumL hθ0.le
  calc ‖(∑ r ∈ F, S.repLocalLen b θ t r * S.repLocalDir b θ t r 1) • S.JuBase (S.baseStart b + 1) +
        (∑ r ∈ F, S.repLocalLen b θ t r * S.repLocalDir b θ t r 2) • S.blockAux b‖
      ≤ ‖(∑ r ∈ F, S.repLocalLen b θ t r * S.repLocalDir b θ t r 1) • S.JuBase (S.baseStart b + 1)‖ +
        ‖(∑ r ∈ F, S.repLocalLen b θ t r * S.repLocalDir b θ t r 2) • S.blockAux b‖ := norm_add_le _ _
  _ ≤ 4 * θ + 2 * θ := by
      rw [norm_smul, norm_smul, hJu, mul_one, Real.norm_eq_abs, Real.norm_eq_abs]
      have h2 := mul_le_mul hc2 (S.blockAux_norm_le_one b) (norm_nonneg _) (by linarith)
      linarith
  _ = 6 * θ := by ring

lemma PBase_norm (j : ℕ) : ‖S.PBase j‖ = S.RVal := by
  have hsq : ‖S.PBase j‖ ^ 2 = S.RVal ^ 2 := by
    unfold PBase
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, S.planeVec_norm_sq]
    linear_combination S.RVal ^ 2 * Real.sin_sq_add_cos_sq ((2 * (j : ℝ) - 1) * S.β)
  nlinarith [norm_nonneg (S.PBase j), S.RVal_pos]

lemma pt_norm_le {θ t : ℝ} (hθ0 : 0 < θ) (hθ : θ ≤ 1 / 16) (ht : |t| ≤ 1 / 2) (a : S.Edge) :
    ‖S.pt θ t a‖ ≤ S.RVal + 6 * θ := by
  rcases a with ⟨b, ⟨k, hk⟩⟩
  by_cases h0 : k = 0
  · subst h0; unfold pt; dsimp only; simp only [↓reduceDIte, S.PBase_norm]; linarith
  · by_cases hr : k ≤ S.repCount b
    · obtain ⟨lam, h0l, hl1, happ⟩ := S.rep_pt_approx hθ0 hθ ht b k (by omega) hr
      have hseg : ‖(1 - lam) • S.PBase (S.baseStart b + 1) + lam • S.PBase (S.baseStart b + 2)‖ ≤ S.RVal := by
        calc _ ≤ ‖(1 - lam) • S.PBase (S.baseStart b + 1)‖ + ‖lam • S.PBase (S.baseStart b + 2)‖ := norm_add_le _ _
        _ = (1 - lam) * S.RVal + lam * S.RVal := by
            rw [norm_smul, norm_smul, S.PBase_norm, S.PBase_norm, Real.norm_eq_abs, Real.norm_eq_abs,
              abs_of_nonneg (by linarith), abs_of_nonneg h0l]
        _ = S.RVal := by ring
      have htr := norm_sub_le (S.pt θ t ⟨b, ⟨k, hk⟩⟩ - ((1 - lam) • S.PBase (S.baseStart b + 1) + lam • S.PBase (S.baseStart b + 2)))
        (-((1 - lam) • S.PBase (S.baseStart b + 1) + lam • S.PBase (S.baseStart b + 2)))
      rw [sub_neg_eq_add, sub_add_cancel, norm_neg] at htr
      linarith
    · unfold pt; dsimp only; simp only [h0, hr, ↓reduceDIte, S.PBase_norm]; linarith

lemma pt_perp_plane_bound {θ t : ℝ} (hθ0 : 0 < θ) (hθ : θ ≤ 1 / 16) (ht : |t| ≤ 1 / 2)
    (a : S.Edge) (w : S.E) (hw0 : ⟪S.e0, w⟫ = 0) (hw1 : ⟪S.e1, w⟫ = 0) (hwn : ‖w‖ ≤ 1) :
    |⟪w, S.pt θ t a⟫| ≤ 6 * θ := by
  have hP0 (j : ℕ) : ⟪w, S.PBase j⟫ = 0 := by
    unfold PBase planeVec
    rw [real_inner_smul_right, inner_add_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_comm S.e0 w, real_inner_comm S.e1 w, hw0, hw1]; ring
  rcases a with ⟨b, ⟨k, hk⟩⟩
  by_cases h0 : k = 0
  · subst h0; unfold pt; dsimp only; simp only [↓reduceDIte, hP0, abs_zero]; linarith
  · by_cases hr : k ≤ S.repCount b
    · obtain ⟨lam, _, _, happ⟩ := S.rep_pt_approx hθ0 hθ ht b k (by omega) hr
      set q := (1 - lam) • S.PBase (S.baseStart b + 1) + lam • S.PBase (S.baseStart b + 2)
      have hq0 : ⟪w, q⟫ = 0 := by
        simp only [q, inner_add_right, real_inner_smul_right, hP0, mul_zero, add_zero]
      rw [show ⟪w, S.pt θ t ⟨b, ⟨k, hk⟩⟩⟫ = ⟪w, S.pt θ t ⟨b, ⟨k, hk⟩⟩ - q⟫ by rw [inner_sub_right, hq0, sub_zero]]
      calc |⟪w, S.pt θ t ⟨b, ⟨k, hk⟩⟩ - q⟫| ≤ ‖w‖ * ‖S.pt θ t ⟨b, ⟨k, hk⟩⟩ - q‖ := abs_real_inner_le_norm _ _
      _ ≤ 1 * (6 * θ) := mul_le_mul hwn happ (norm_nonneg _) zero_le_one
      _ = 6 * θ := one_mul _
    · unfold pt; dsimp only; simp only [h0, hr, ↓reduceDIte, hP0, abs_zero]; linarith

/-- Helper: every internal replacement wall normal `(w_{k-2} - w_{k-1})` has `y`-coord `≤ -θ / (2 * maxR)`
and `x`-coord `O(θ²)` and `z`-coord `O(θ)`! -/
private lemma internal_normal_bounds {θ t : ℝ} (hθ0 : 0 < θ) (hθ : θ ≤ 1 / 16) (ht : |t| ≤ 1 / 2)
    (b : S.Block) (k : ℕ) (hk2 : 2 ≤ k) (hkr : k ≤ S.repCount b) :
    let d : R3 := fun c => S.repLocalDir b θ t ⟨k - 2, by omega⟩ c - S.repLocalDir b θ t ⟨k - 1, by omega⟩ c
    |d 0| ≤ 4 * θ ^ 2 ∧
    d 1 ≤ -(θ / (2 * ((2 * S.h + 5 : ℕ) : ℝ))) ∧
    -4 * θ ≤ d 1 ∧
    |d 2| ≤ 2 * θ := by
  intro d
  have h1 := S.repLocalDir_approx hθ0 hθ ht b ⟨k - 2, by omega⟩
  have h2 := S.repLocalDir_approx hθ0 hθ ht b ⟨k - 1, by omega⟩
  have hd0 : |d 0| ≤ 4 * θ ^ 2 := by
    dsimp only [d]; rw [abs_le]; constructor <;> linarith [h1.1, h1.2.1, h2.1, h2.2.1]
  have hd1_lo : -4 * θ ≤ d 1 := by
    dsimp only [d]; linarith [(abs_le.mp h1.2.2.1).1, (abs_le.mp h2.2.2.1).2]
  have hd2 : |d 2| ≤ 2 * θ := by
    dsimp only [d]; rw [abs_le]; constructor <;> linarith [(abs_le.mp h1.2.2.2).1, (abs_le.mp h1.2.2.2).2,
      (abs_le.mp h2.2.2.2).1, (abs_le.mp h2.2.2.2).2]
  have hMpos : (0 : ℝ) < ((2 * S.h + 5 : ℕ) : ℝ) := by positivity
  have hMge5 : (5 : ℝ) ≤ ((2 * S.h + 5 : ℕ) : ℝ) := by exact_mod_cast (by omega : 5 ≤ 2 * S.h + 5)
  have hsin_lo : θ / 2 ≤ Real.sin θ := sin_ge_half hθ0.le (by linarith)
  have hd1_hi : d 1 ≤ -(θ / (2 * ((2 * S.h + 5 : ℕ) : ℝ))) := by
    have hθ_div : θ / (2 * ((2 * S.h + 5 : ℕ) : ℝ)) ≤ θ / 4 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    have hplanar_step (q : ℕ) (hq2 : 2 ≤ q) (hqM : q ≤ 2 * S.h + 5) (hkq : k ≤ q) :
        Real.sin (planarAng q θ (k - 2)) - Real.sin (planarAng q θ (k - 1)) ≤
          -(θ / (2 * ((2 * S.h + 5 : ℕ) : ℝ))) := by
      set α₁ := planarAng q θ (k - 2)
      set α₂ := planarAng q θ (k - 1)
      have hdiff : α₂ - α₁ = 2 * θ / ((q - 1 : ℕ) : ℝ) := by
        have hq1 : ((q - 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : q - 1 ≠ 0)
        unfold α₁ α₂ planarAng
        have hc : ((k - 1 : ℕ) : ℝ) = ((k - 2 : ℕ) : ℝ) + 1 := by exact_mod_cast (by omega : k - 1 = (k - 2) + 1)
        rw [hc]; field_simp; ring
      have hsum_le : |(α₁ + α₂) / 2| ≤ θ := by
        have hb1 := abs_le.mp (planar_ang_bounds hq2 hθ0 ⟨k - 2, by omega⟩)
        have hb2 := abs_le.mp (planar_ang_bounds hq2 hθ0 ⟨k - 1, by omega⟩)
        rw [abs_le]; constructor <;> linarith
      have hcos_mid : 1 / 2 ≤ Real.cos ((α₁ + α₂) / 2) := by
        have hsq : ((α₁ + α₂) / 2) ^ 2 ≤ θ ^ 2 := by nlinarith [abs_le.mp hsum_le]
        nlinarith [one_sub_cos_le_sq (x := (α₁ + α₂) / 2)]
      have hsin_step : θ / ((q - 1 : ℕ) : ℝ) / 2 ≤ Real.sin ((α₂ - α₁) / 2) := by
        rw [show (α₂ - α₁) / 2 = θ / ((q - 1 : ℕ) : ℝ) by rw [hdiff]; ring]
        apply sin_ge_half (by positivity)
        have h1 : (1 : ℝ) ≤ ((q - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ q - 1)
        rw [div_le_iff₀ (by positivity)]; nlinarith
      have htrig : Real.sin α₁ - Real.sin α₂ = -2 * Real.cos ((α₁ + α₂) / 2) * Real.sin ((α₂ - α₁) / 2) := by
        have h := Real.sin_sub_sin α₂ α₁
        rw [add_comm α₂ α₁] at h
        linarith
      have hq_le : ((q - 1 : ℕ) : ℝ) ≤ ((2 * S.h + 5 : ℕ) : ℝ) := by exact_mod_cast (by omega : q - 1 ≤ 2 * S.h + 5)
      have hstep_ge : θ / (2 * ((2 * S.h + 5 : ℕ) : ℝ)) ≤ θ / ((q - 1 : ℕ) : ℝ) / 2 := by
        have hq1_pos : (0 : ℝ) < ((q - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < q - 1)
        rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      have hprod : (1 / 2) * (θ / (2 * ((2 * S.h + 5 : ℕ) : ℝ))) ≤
          Real.cos ((α₁ + α₂) / 2) * Real.sin ((α₂ - α₁) / 2) :=
        mul_le_mul hcos_mid (le_trans hstep_ge hsin_step) (by positivity) (by linarith)
      linarith
    cases hk : S.blockKind b with
    | up i hi =>
      have hrc4 : S.repCount b = 4 := by unfold repCount; rw [hk]
      dsimp only [d]; rw [S.repLocalDir_up hk, S.repLocalDir_up hk]
      have hk_cases : k = 2 ∨ k = 3 ∨ k = 4 := by omega
      rcases hk_cases with rfl | rfl | rfl
      · change exDir θ t 0 1 - exDir θ t 1 1 ≤ _; simp only [exDir, Matrix.cons_val_one, Matrix.cons_val_zero]; linarith
      · change exDir θ t 1 1 - exDir θ t 2 1 ≤ _; simp only [exDir, Matrix.cons_val_one, Matrix.cons_val_zero]; linarith
      · change exDir θ t 2 1 - exDir θ t 3 1 ≤ _; simp only [exDir, Matrix.cons_val_one, Matrix.cons_val_zero]; linarith
    | down i hi =>
      have hrc5 : S.repCount b = 5 := by unfold repCount; rw [hk]
      dsimp only [d]; rw [S.repLocalDir_down hk, S.repLocalDir_down hk]
      have hk_cases : k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by omega
      rcases hk_cases with rfl | rfl | rfl | rfl
      · change dsDir θ t 0 1 - dsDir θ t 1 1 ≤ _
        simp only [dsDir, exDir, Matrix.cons_val_one, Matrix.cons_val_zero]
        rw [Real.sin_two_mul]
        have hcos_hi : 3 / 4 ≤ Real.cos θ := by nlinarith [one_sub_cos_le_sq (x := θ)]
        nlinarith
      · change dsDir θ t 1 1 - dsDir θ t 2 1 ≤ _; simp only [dsDir, exDir, Matrix.cons_val_one, Matrix.cons_val_zero]; linarith
      · change dsDir θ t 2 1 - dsDir θ t 3 1 ≤ _; simp only [dsDir, exDir, Matrix.cons_val_one, Matrix.cons_val_zero]; linarith
      · change dsDir θ t 3 1 - dsDir θ t 4 1 ≤ _; simp only [dsDir, exDir, Matrix.cons_val_one, Matrix.cons_val_zero]; linarith
    | sameAB =>
      dsimp only [d]; rw [S.repLocalDir_sameAB hk, S.repLocalDir_sameAB hk]
      simp only [planarDir, Matrix.cons_val_one, Matrix.cons_val_zero]
      exact hplanar_step (S.repCount b) (S.repCount_ge2 b) (S.repCount_le_maxR b) hkr
    | sameBA =>
      dsimp only [d]; rw [S.repLocalDir_sameBA hk, S.repLocalDir_sameBA hk]
      simp only [planarDir, Matrix.cons_val_one, Matrix.cons_val_zero]
      exact hplanar_step (S.repCount b) (S.repCount_ge2 b) (S.repCount_le_maxR b) hkr
  exact ⟨hd0, hd1_hi, hd1_lo, hd2⟩

/-- Same-chain strict support at any internal replacement vertex `a = ⟨b, k⟩` (`2 ≤ k ≤ repCount b`):
holds for ALL `0 < θ ≤ 1/16`, `|t| ≤ 1/2`! -/
private lemma same_chain_support {θ t : ℝ} (hθ0 : 0 < θ) (hθ : θ ≤ 1 / 16) (ht : |t| ≤ 1 / 2)
    (b : S.Block) (k j : ℕ) (hk2 : 2 ≤ k) (hkr : k ≤ S.repCount b)
    (hj1 : 1 ≤ j) (hjr1 : j ≤ S.repCount b + 1) (hne : j ≠ k) :
    ⟪S.wallNormal θ t ⟨b, ⟨k, by have := S.baseSides_ge3 b; unfold countEdge; omega⟩⟩,
      S.pt θ t ⟨b, ⟨j, by have := S.baseSides_ge3 b; unfold countEdge; omega⟩⟩ -
      S.pt θ t ⟨b, ⟨k, by have := S.baseSides_ge3 b; unfold countEdge; omega⟩⟩⟫ < 0 := by
  have hk_lt : k < S.countEdge b := by have := S.baseSides_ge3 b; unfold countEdge; omega
  have hj_lt : j < S.countEdge b := by have := S.baseSides_ge3 b; unfold countEdge; omega
  have hstep_symm : S.step.symm ⟨b, ⟨k, hk_lt⟩⟩ = ⟨b, ⟨k - 1, by omega⟩⟩ := by
    apply S.step.injective
    rw [Equiv.apply_symm_apply]; unfold step
    have h := Blocks.step_inside S.countEdge_pos S.nextBlock ⟨b, ⟨k - 1, by omega⟩⟩ (by dsimp only; omega)
    rw [h]; congr 1; ext; dsimp only; omega
  have hwn : S.wallNormal θ t ⟨b, ⟨k, hk_lt⟩⟩ =
      S.lift3 (S.baseStart b + 1) (S.blockAux b)
        (fun c => S.repLocalDir b θ t ⟨k - 2, by omega⟩ c - S.repLocalDir b θ t ⟨k - 1, by omega⟩ c) := by
    unfold wallNormal; rw [hstep_symm]
    unfold vel; dsimp only
    have hsub : k - 1 - 1 = k - 2 := by omega
    simp only [show k - 1 ≠ 0 by omega, show k - 1 ≤ S.repCount b by omega,
      show k ≠ 0 by omega, hkr, ↓reduceDIte, hsub]
    unfold lift3; simp only [sub_smul]; abel
  -- Express `pt ⟨b, j⟩` as `PBase(s+1) + ∑_{r < j-1} L_r • lift3(w_r)` (even at `j = repCount b + 1`!):
  have hpt_rep (m : ℕ) (hm1 : 1 ≤ m) (hmr : m ≤ S.repCount b + 1) (hmlt : m < S.countEdge b) :
      S.pt θ t ⟨b, ⟨m, hmlt⟩⟩ = S.PBase (S.baseStart b + 1) +
        ∑ r ∈ Finset.univ.filter (fun r : Fin (S.repCount b) => r.val < m - 1),
          S.repLocalLen b θ t r • S.lift3 (S.baseStart b + 1) (S.blockAux b) (S.repLocalDir b θ t r) := by
    by_cases hle : m ≤ S.repCount b
    · unfold pt; dsimp only; simp only [show m ≠ 0 by omega, hle, ↓reduceDIte]
    · have hmeq : m = S.repCount b + 1 := by omega
      unfold pt; dsimp only; simp only [show m ≠ 0 by omega, hle, ↓reduceDIte]
      have hall : Finset.univ.filter (fun r : Fin (S.repCount b) => r.val < m - 1) = Finset.univ := by
        ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; have := r.isLt; omega
      rw [hall, S.rep_sum_disp b hθ0 hθ ht,
        show S.baseStart b + 1 + (m - S.repCount b) = (S.baseStart b + 1) + 1 by omega]
      have hst := S.PBase_step (S.baseStart b + 1)
      rw [← hst]; abel
  rw [hwn, hpt_rep j hj1 hjr1 hj_lt, hpt_rep k (by omega) (by omega) hk_lt, add_sub_add_left_eq_sub]
  -- Sign of `⟪lift3 d, lift3 w_r⟫` for every `r : Fin (repCount b)`!
  have hdot_sign (r : Fin (S.repCount b)) :
      let nE := S.lift3 (S.baseStart b + 1) (S.blockAux b)
        (fun c => S.repLocalDir b θ t ⟨k - 2, by omega⟩ c - S.repLocalDir b θ t ⟨k - 1, by omega⟩ c)
      (r.val < k - 1 → 0 < ⟪nE, S.lift3 (S.baseStart b + 1) (S.blockAux b) (S.repLocalDir b θ t r)⟫) ∧
      (k - 1 ≤ r.val → ⟪nE, S.lift3 (S.baseStart b + 1) (S.blockAux b) (S.repLocalDir b θ t r)⟫ < 0) := by
    intro nE
    cases hk' : S.blockKind b with
    | up i hi =>
      have hrc4 : S.repCount b = 4 := by unfold repCount; rw [hk']
      have hao := S.extraAxis_ortho i hi
      simp only [nE, blockAux, hk', S.repLocalDir_up hk']
      rw [S.lift3_inner (by rw [real_inner_comm]; exact S.planeVec_extra_inner _ _ i hi)
        (by rw [real_inner_comm]; exact S.planeVec_extra_inner _ _ i hi) hao.1]
      have hds := ds_chain_dot_sign hθ0 hθ ht ⟨k, by omega⟩ ⟨r.val + 1, by have := r.isLt; omega⟩ (by dsimp only; omega)
      have hsame1 : (fun c => dsDir θ t ⟨k - 1, by omega⟩ c - dsDir θ t ⟨k, by omega⟩ c) =
          (fun c => exDir θ t ⟨k - 2, by omega⟩ c - exDir θ t ⟨k - 1, by omega⟩ c) := by
        have hk_c : k = 2 ∨ k = 3 ∨ k = 4 := by omega
        rcases hk_c with rfl | rfl | rfl <;> rfl
      have hsame2 : dsDir θ t ⟨r.val + 1, by have := r.isLt; omega⟩ = exDir θ t ⟨r.val, by have := r.isLt; omega⟩ := by
        have hr_c : r.val = 0 ∨ r.val = 1 ∨ r.val = 2 ∨ r.val = 3 := by have := r.isLt; omega
        rcases hr_c with hr | hr | hr | hr <;> simp [hr, dsDir]
      dsimp only at hds; rw [hsame1, hsame2] at hds
      exact ⟨fun h => hds.1 (by omega), fun h => hds.2 (by omega)⟩
    | down i hi =>
      have hrc5 : S.repCount b = 5 := by unfold repCount; rw [hk']
      have hao := S.extraAxis_ortho i hi
      simp only [nE, blockAux, hk', S.repLocalDir_down hk']
      rw [S.lift3_inner (by rw [real_inner_comm]; exact S.planeVec_extra_inner _ _ i hi)
        (by rw [real_inner_comm]; exact S.planeVec_extra_inner _ _ i hi) hao.1]
      have hds := ds_chain_dot_sign hθ0 hθ ht ⟨k - 1, by omega⟩ ⟨r.val, by have := r.isLt; omega⟩ (by dsimp only; omega)
      dsimp only at hds
      have heq : k - 1 - 1 = k - 2 := by omega
      simp only [heq] at hds
      exact ⟨fun h => hds.1 h, fun h => hds.2 h⟩
    | sameAB =>
      simp only [nE, blockAux, hk', S.repLocalDir_sameAB hk']
      rw [S.lift3_inner_planar]
      have hpl := planar_chain_dot_sign (S.repCount_ge2 b) hθ0 (by linarith)
        (k := k - 1) (j := r.val) (by omega) (by omega) r.isLt
      have heq : k - 1 - 1 = k - 2 := by omega
      unfold dot3 planarDir at hpl; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, heq] at hpl
      unfold planarDir; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      exact ⟨fun h => by linarith [hpl.1 h], fun h => by linarith [hpl.2 h]⟩
    | sameBA =>
      simp only [nE, blockAux, hk', S.repLocalDir_sameBA hk']
      rw [S.lift3_inner_planar]
      have hpl := planar_chain_dot_sign (S.repCount_ge2 b) hθ0 (by linarith)
        (k := k - 1) (j := r.val) (by omega) (by omega) r.isLt
      have heq : k - 1 - 1 = k - 2 := by omega
      unfold dot3 planarDir at hpl; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, heq] at hpl
      unfold planarDir; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      exact ⟨fun h => by linarith [hpl.1 h], fun h => by linarith [hpl.2 h]⟩
  have hlp (r : Fin (S.repCount b)) : 0 < S.repLocalLen b θ t r := by
    have hpos := S.len_pos hθ0 hθ ht ⟨b, ⟨r.val + 1, by have := r.isLt; have := S.baseSides_ge3 b; unfold countEdge; omega⟩⟩
    unfold len at hpos; dsimp only at hpos
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, show r.val + 1 ≤ S.repCount b by omega, ↓reduceDIte,
      Nat.add_sub_cancel] at hpos
    exact hpos
  let F1 := Finset.univ.filter (fun r : Fin (S.repCount b) => r.val < j - 1)
  let F2 := Finset.univ.filter (fun r : Fin (S.repCount b) => r.val < k - 1)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hsub : F1 ⊆ F2 := fun r hr => by
      simp only [F1, F2, Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢; omega
    have hdiff : (∑ r ∈ F1, S.repLocalLen b θ t r • S.lift3 (S.baseStart b + 1) (S.blockAux b) (S.repLocalDir b θ t r)) -
        (∑ r ∈ F2, S.repLocalLen b θ t r • S.lift3 (S.baseStart b + 1) (S.blockAux b) (S.repLocalDir b θ t r)) =
        -(∑ r ∈ F2 \ F1, S.repLocalLen b θ t r • S.lift3 (S.baseStart b + 1) (S.blockAux b) (S.repLocalDir b θ t r)) := by
      rw [← Finset.sum_sdiff hsub]; abel
    rw [hdiff, inner_neg_right, neg_lt_zero, inner_sum]
    apply Finset.sum_pos
    · intro r hr
      simp only [Finset.mem_sdiff, F2, F1, Finset.mem_filter, Finset.mem_univ, true_and] at hr
      rw [real_inner_smul_right]
      exact mul_pos (hlp r) ((hdot_sign r).1 hr.1)
    · refine ⟨⟨j - 1, by omega⟩, ?_⟩
      simp only [Finset.mem_sdiff, F2, F1, Finset.mem_filter, Finset.mem_univ, true_and]; omega
  · have hsub : F2 ⊆ F1 := fun r hr => by
      simp only [F1, F2, Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢; omega
    have hdiff : (∑ r ∈ F1, S.repLocalLen b θ t r • S.lift3 (S.baseStart b + 1) (S.blockAux b) (S.repLocalDir b θ t r)) -
        (∑ r ∈ F2, S.repLocalLen b θ t r • S.lift3 (S.baseStart b + 1) (S.blockAux b) (S.repLocalDir b θ t r)) =
        ∑ r ∈ F1 \ F2, S.repLocalLen b θ t r • S.lift3 (S.baseStart b + 1) (S.blockAux b) (S.repLocalDir b θ t r) := by
      rw [← Finset.sum_sdiff hsub]; abel
    rw [hdiff, inner_sum]
    have hneg : 0 < ∑ r ∈ F1 \ F2,
        -(⟪S.lift3 (S.baseStart b + 1) (S.blockAux b)
            (fun c => S.repLocalDir b θ t ⟨k - 2, by omega⟩ c - S.repLocalDir b θ t ⟨k - 1, by omega⟩ c),
          S.repLocalLen b θ t r • S.lift3 (S.baseStart b + 1) (S.blockAux b) (S.repLocalDir b θ t r)⟫) := by
      apply Finset.sum_pos
      · intro r hr
        simp only [Finset.mem_sdiff, F1, F2, Finset.mem_filter, Finset.mem_univ, true_and] at hr
        rw [real_inner_smul_right, neg_pos]
        exact mul_neg_of_pos_of_neg (hlp r) ((hdot_sign r).2 (by omega))
      · refine ⟨⟨k - 1, by omega⟩, ?_⟩
        simp only [Finset.mem_sdiff, F1, F2, Finset.mem_filter, Finset.mem_univ, true_and]; omega
    rw [Finset.sum_neg_distrib, neg_pos] at hneg
    exact hneg

private lemma good_near_wSw_neg {θ t γ_v : ℝ} (hθ0 : 0 < θ) (hθ16 : θ ≤ 1 / 16)
    (hγv_pos : 0 < γ_v)
    (hθ_v1 : θ < S.bVal * γ_v / (8 * S.RVal + 32))
    (hθ_v2 : θ < S.bVal * S.RVal / (8 * S.RVal + 32))
    (a : S.Edge) (j : ℕ) (y : S.E)
    (hpt : S.pt θ t a = S.PBase j)
    (hn_err : ‖S.wallNormal θ t a - (2 * S.bVal) • (-S.wSw j)‖ ≤ 4 * θ)
    (hyn : ‖y‖ ≤ S.RVal + 6 * θ)
    (hdot : ⟪-S.wSw j, y - S.PBase j⟫ ≤ -min γ_v S.RVal + 6 * θ) :
    ⟪S.wallNormal θ t a, y - S.pt θ t a⟫ < 0 := by
  rw [hpt]
  have hsp : ⟪S.wallNormal θ t a, y - S.PBase j⟫ =
      (2 * S.bVal) * ⟪-S.wSw j, y - S.PBase j⟫ +
      ⟪S.wallNormal θ t a - (2 * S.bVal) • (-S.wSw j), y - S.PBase j⟫ := by
    rw [inner_sub_left, real_inner_smul_left]; ring
  have hdiff_n : ‖y - S.PBase j‖ ≤ 2 * S.RVal + 6 * θ := by
    calc ‖y - S.PBase j‖ ≤ ‖y‖ + ‖S.PBase j‖ := norm_sub_le _ _
    _ ≤ (S.RVal + 6 * θ) + S.RVal := add_le_add hyn (S.PBase_norm j).le
    _ = 2 * S.RVal + 6 * θ := by ring
  have herr : |⟪S.wallNormal θ t a - (2 * S.bVal) • (-S.wSw j), y - S.PBase j⟫| ≤ 4 * θ * (2 * S.RVal + 6 * θ) := by
    calc _ ≤ ‖S.wallNormal θ t a - (2 * S.bVal) • (-S.wSw j)‖ * ‖y - S.PBase j‖ := abs_real_inner_le_norm _ _
    _ ≤ (4 * θ) * (2 * S.RVal + 6 * θ) := mul_le_mul hn_err hdiff_n (norm_nonneg _) (by linarith)
  have hR32 : 0 < 8 * S.RVal + 32 := by linarith only [S.RVal_pos]
  have hb_min : (8 * S.RVal + 32) * θ < 2 * S.bVal * min γ_v S.RVal := by
    have h1 : θ * (8 * S.RVal + 32) < S.bVal * γ_v := (lt_div_iff₀ hR32).mp hθ_v1
    have h2 : θ * (8 * S.RVal + 32) < S.bVal * S.RVal := (lt_div_iff₀ hR32).mp hθ_v2
    have h3 : (8 * S.RVal + 32) * θ < S.bVal * min γ_v S.RVal := by
      rcases min_cases γ_v S.RVal with ⟨hm, _⟩ | ⟨hm, _⟩ <;> (rw [hm]; linarith only [h1, h2])
    have hp : 0 < S.bVal * min γ_v S.RVal := mul_pos S.bVal_pos (lt_min hγv_pos S.RVal_pos)
    linarith only [h3, hp]
  have hb_le1 : S.bVal ≤ 1 := Real.sin_le_one S.β
  rw [hsp]
  have hterm1 : (2 * S.bVal) * ⟪-S.wSw j, y - S.PBase j⟫ ≤ -2 * S.bVal * min γ_v S.RVal + 12 * θ := by
    have h1 := mul_le_mul_of_nonneg_left hdot (by linarith only [S.bVal_pos] : 0 ≤ 2 * S.bVal)
    have h2 : 2 * S.bVal * (6 * θ) ≤ 12 * θ := by nlinarith only [hb_le1, hθ0]
    linarith only [h1, h2]
  have hterm2 : ⟪S.wallNormal θ t a - (2 * S.bVal) • (-S.wSw j), y - S.PBase j⟫ ≤ (8 * S.RVal + 2) * θ := by
    have h1 : 4 * θ * (2 * S.RVal + 6 * θ) ≤ (8 * S.RVal + 2) * θ := by nlinarith only [hθ0, hθ16]
    linarith only [(abs_le.mp herr).2, h1]
  linarith only [hterm1, hterm2, hb_min, hθ0]

private lemma good_internal_off_neg {θ t γ_s : ℝ} (hθ0 : 0 < θ) (hθ16 : θ ≤ 1 / 16) (ht : |t| ≤ 1 / 2)
    (hγs_pos : 0 < γ_s)
    (hθ_s1 : θ < γ_s / (8 * ((2 * S.h + 5 : ℕ) : ℝ) * (8 * S.RVal + 24)))
    (hθ_s2 : θ < S.RVal * S.cVal / (8 * ((2 * S.h + 5 : ℕ) : ℝ) * (8 * S.RVal + 24)))
    (hθ_g1 : θ < γ_s / 24)
    (hθ_g2 : θ < S.RVal * S.cVal / 24)
    (b : S.Block) (k : ℕ) (hk2 : 2 ≤ k) (hkr : k ≤ S.repCount b) (y : S.E)
    (hyn : ‖y‖ ≤ S.RVal + 6 * θ)
    (hy_perp : |⟪S.blockAux b, y⟫| ≤ 6 * θ)
    (hJu_dot : ⟪-S.JuBase (S.baseStart b + 1), y - S.PBase (S.baseStart b + 1)⟫ ≤ -min γ_s (S.RVal * S.cVal) + 6 * θ) :
    ⟪S.wallNormal θ t ⟨b, ⟨k, by have := S.baseSides_ge3 b; unfold countEdge; omega⟩⟩,
      y - S.pt θ t ⟨b, ⟨k, by have := S.baseSides_ge3 b; unfold countEdge; omega⟩⟩⟫ < 0 := by
  let M : ℝ := ((2 * S.h + 5 : ℕ) : ℝ)
  have hMpos : 0 < M := by positivity
  have hJu_norm (j : ℕ) : ‖S.JuBase j‖ = 1 := by
    have h := (S.uBase_ortho j).2.1; rw [real_inner_self_eq_norm_sq] at h; nlinarith [norm_nonneg (S.JuBase j)]
  have hk_lt : k < S.countEdge b := by have := S.baseSides_ge3 b; unfold countEdge; omega
  have hstep_symm : S.step.symm ⟨b, ⟨k, hk_lt⟩⟩ = ⟨b, ⟨k - 1, by omega⟩⟩ := by
    apply S.step.injective; rw [Equiv.apply_symm_apply]; unfold step
    have h := Blocks.step_inside S.countEdge_pos S.nextBlock ⟨b, ⟨k - 1, by omega⟩⟩ (by dsimp only; omega)
    rw [h]; congr 1; ext; dsimp only; omega
  let d : R3 := fun c => S.repLocalDir b θ t ⟨k - 2, by omega⟩ c - S.repLocalDir b θ t ⟨k - 1, by omega⟩ c
  have hwn : S.wallNormal θ t ⟨b, ⟨k, hk_lt⟩⟩ = S.lift3 (S.baseStart b + 1) (S.blockAux b) d := by
    unfold wallNormal; rw [hstep_symm]; unfold vel; dsimp only
    have hsub : k - 1 - 1 = k - 2 := by omega
    simp only [show k - 1 ≠ 0 by omega, show k - 1 ≤ S.repCount b by omega, show k ≠ 0 by omega, hkr, ↓reduceDIte, hsub]
    unfold lift3 d; simp only [sub_smul]; abel
  obtain ⟨hd0, hd1_hi, hd1_lo, hd2⟩ := S.internal_normal_bounds hθ0 hθ16 ht b k hk2 hkr
  obtain ⟨lam, _, _, happ⟩ := S.rep_pt_approx hθ0 hθ16 ht b k (by omega) hkr
  set q := (1 - lam) • S.PBase (S.baseStart b + 1) + lam • S.PBase (S.baseStart b + 2)
  have hq_Ju : ⟪-S.JuBase (S.baseStart b + 1), q - S.PBase (S.baseStart b + 1)⟫ = 0 := by
    have he : q - S.PBase (S.baseStart b + 1) = lam • S.uBase (S.baseStart b + 1) := by
      have hst := S.PBase_step (S.baseStart b + 1)
      rw [show S.baseStart b + 1 + 1 = S.baseStart b + 2 by omega] at hst
      simp only [q, ← hst, sub_smul, one_smul, smul_sub]; abel
    rw [he, real_inner_smul_right, inner_neg_left, real_inner_comm, (S.uBase_ortho _).2.2, neg_zero, mul_zero]
  have hJu_diff : ⟪-S.JuBase (S.baseStart b + 1), y - S.pt θ t ⟨b, ⟨k, hk_lt⟩⟩⟫ ≤
      -min γ_s (S.RVal * S.cVal) + 12 * θ := by
    have hsp : y - S.pt θ t ⟨b, ⟨k, hk_lt⟩⟩ =
        (y - S.PBase (S.baseStart b + 1)) - (q - S.PBase (S.baseStart b + 1)) -
        (S.pt θ t ⟨b, ⟨k, hk_lt⟩⟩ - q) := by abel
    rw [hsp, inner_sub_right, inner_sub_right, hq_Ju, sub_zero]
    have herr : |⟪-S.JuBase (S.baseStart b + 1), S.pt θ t ⟨b, ⟨k, hk_lt⟩⟩ - q⟫| ≤ 6 * θ := by
      calc _ ≤ ‖-S.JuBase (S.baseStart b + 1)‖ * ‖S.pt θ t ⟨b, ⟨k, hk_lt⟩⟩ - q‖ := abs_real_inner_le_norm _ _
      _ ≤ 1 * (6 * θ) := by rw [norm_neg, hJu_norm]; exact mul_le_mul_of_nonneg_left happ zero_le_one
      _ = 6 * θ := one_mul _
    linarith only [hJu_dot, (abs_le.mp herr).1]
  have haux_ortho_e0 : ⟪S.e0, S.blockAux b⟫ = 0 := by
    unfold blockAux; cases S.blockKind b <;> try simp
    · rw [real_inner_comm]; exact (S.extraAxis_ortho _ _).2.1
    · rw [real_inner_comm]; exact (S.extraAxis_ortho _ _).2.1
  have haux_ortho_e1 : ⟪S.e1, S.blockAux b⟫ = 0 := by
    unfold blockAux; cases S.blockKind b <;> try simp
    · rw [real_inner_comm]; exact (S.extraAxis_ortho _ _).2.2
    · rw [real_inner_comm]; exact (S.extraAxis_ortho _ _).2.2
  have hpt_perp := S.pt_perp_plane_bound hθ0 hθ16 ht ⟨b, ⟨k, hk_lt⟩⟩ (S.blockAux b)
    haux_ortho_e0 haux_ortho_e1 (S.blockAux_norm_le_one b)
  have hpt_n := S.pt_norm_le hθ0 hθ16 ht ⟨b, ⟨k, hk_lt⟩⟩
  have hdiff_n : ‖y - S.pt θ t ⟨b, ⟨k, hk_lt⟩⟩‖ ≤ 2 * S.RVal + 12 * θ := by
    calc ‖y - S.pt θ t ⟨b, ⟨k, hk_lt⟩⟩‖ ≤ ‖y‖ + ‖S.pt θ t ⟨b, ⟨k, hk_lt⟩⟩‖ := norm_sub_le _ _
    _ ≤ (S.RVal + 6 * θ) + (S.RVal + 6 * θ) := add_le_add hyn hpt_n
    _ = 2 * S.RVal + 12 * θ := by ring
  rw [hwn]; unfold lift3
  rw [inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left]
  have hterm0 : d 0 * ⟪S.uBase (S.baseStart b + 1), y - S.pt θ t ⟨b, ⟨k, hk_lt⟩⟩⟫ ≤
      4 * θ ^ 2 * (2 * S.RVal + 12 * θ) := by
    have h1 : |d 0 * ⟪S.uBase (S.baseStart b + 1), y - S.pt θ t ⟨b, ⟨k, hk_lt⟩⟩⟫| ≤
        4 * θ ^ 2 * (2 * S.RVal + 12 * θ) := by
      rw [abs_mul]
      have hu : |⟪S.uBase (S.baseStart b + 1), y - S.pt θ t ⟨b, ⟨k, hk_lt⟩⟩⟫| ≤ 2 * S.RVal + 12 * θ := by
        calc _ ≤ ‖S.uBase (S.baseStart b + 1)‖ * ‖y - S.pt θ t ⟨b, ⟨k, hk_lt⟩⟩‖ := abs_real_inner_le_norm _ _
        _ = ‖y - S.pt θ t ⟨b, ⟨k, hk_lt⟩⟩‖ := by rw [S.uBase_norm, one_mul]
        _ ≤ _ := hdiff_n
      exact mul_le_mul hd0 hu (abs_nonneg _) (by positivity)
    exact (abs_le.mp h1).2
  have hterm2 : d 2 * ⟪S.blockAux b, y - S.pt θ t ⟨b, ⟨k, hk_lt⟩⟩⟫ ≤ 24 * θ ^ 2 := by
    have h1 : |d 2 * ⟪S.blockAux b, y - S.pt θ t ⟨b, ⟨k, hk_lt⟩⟩⟫| ≤ (2 * θ) * (12 * θ) := by
      rw [abs_mul, inner_sub_right]
      exact mul_le_mul hd2 (by rw [abs_le]; constructor <;> linarith only [(abs_le.mp hy_perp).1, (abs_le.mp hy_perp).2, (abs_le.mp hpt_perp).1, (abs_le.mp hpt_perp).2])
        (abs_nonneg _) (by linarith only [hθ0])
    linarith only [(abs_le.mp h1).2]
  have hmin_ge : 24 * θ < min γ_s (S.RVal * S.cVal) := by
    rcases min_cases γ_s (S.RVal * S.cVal) with ⟨hm, _⟩ | ⟨hm, _⟩ <;> (rw [hm]; linarith only [hθ_g1, hθ_g2])
  have hterm1 : d 1 * ⟪S.JuBase (S.baseStart b + 1), y - S.pt θ t ⟨b, ⟨k, hk_lt⟩⟩⟫ ≤
      -(θ / (2 * M)) * (min γ_s (S.RVal * S.cVal) / 2) := by
    rw [show d 1 * ⟪S.JuBase (S.baseStart b + 1), y - S.pt θ t ⟨b, ⟨k, hk_lt⟩⟩⟫ =
        (-d 1) * ⟪-S.JuBase (S.baseStart b + 1), y - S.pt θ t ⟨b, ⟨k, hk_lt⟩⟩⟫ by rw [inner_neg_left]; ring]
    have hpos1 : θ / (2 * M) ≤ -d 1 := by linarith only [hd1_hi]
    have hneg2 : ⟪-S.JuBase (S.baseStart b + 1), y - S.pt θ t ⟨b, ⟨k, hk_lt⟩⟩⟫ ≤ -(min γ_s (S.RVal * S.cVal) / 2) := by
      linarith only [hJu_diff, hmin_ge]
    have hdiv_pos : 0 < θ / (2 * M) := div_pos hθ0 (mul_pos two_pos hMpos)
    have hmin_pos : 0 < min γ_s (S.RVal * S.cVal) := lt_min hγs_pos (mul_pos S.RVal_pos S.cVal_pos)
    nlinarith only [hpos1, hneg2, hdiv_pos, hmin_pos]
  have hden_pos : 0 < 8 * M * (8 * S.RVal + 24) := by have := S.RVal_pos; positivity
  have hmargin : (8 * M * (8 * S.RVal + 24)) * θ < min γ_s (S.RVal * S.cVal) := by
    have h1 := (lt_div_iff₀ hden_pos).mp hθ_s1
    have h2 := (lt_div_iff₀ hden_pos).mp hθ_s2
    rcases min_cases γ_s (S.RVal * S.cVal) with ⟨hm, _⟩ | ⟨hm, _⟩ <;> (rw [hm]; linarith only [h1, h2])
  have hfinal : 4 * θ ^ 2 * (2 * S.RVal + 12 * θ) + 24 * θ ^ 2 < (θ / (2 * M)) * (min γ_s (S.RVal * S.cVal) / 2) := by
    have hθ2_pos : 0 < θ ^ 2 := sq_pos_of_pos hθ0
    have hbd1 : 4 * θ ^ 2 * (2 * S.RVal + 12 * θ) + 24 * θ ^ 2 ≤ (8 * S.RVal + 28) * θ ^ 2 := by
      nlinarith only [hθ0, hθ16, hθ2_pos]
    have hbd2 : (8 * S.RVal + 28) * θ ^ 2 < (2 * (8 * S.RVal + 24)) * θ ^ 2 := by
      nlinarith only [hθ2_pos, S.RVal_pos]
    have hmul : (2 * (8 * S.RVal + 24)) * θ ^ 2 < (θ / (2 * M)) * (min γ_s (S.RVal * S.cVal) / 2) := by
      rw [show (θ / (2 * M)) * (min γ_s (S.RVal * S.cVal) / 2) = θ * min γ_s (S.RVal * S.cVal) / (4 * M) by ring,
        lt_div_iff₀ (by positivity)]
      nlinarith only [hθ0, hmargin]
    linarith only [hbd1, hbd2, hmul]
  linarith only [hterm0, hterm1, hterm2, hfinal]

private lemma good_sw_diff (j : ℕ) : S.uBase (j + S.N - 1) - S.uBase j = (2 * S.bVal) • (-S.wSw j) := by
  have hsw := S.sw_dirs j
  rw [hsw.2.2.1, hsw.1, sub_add_eq_sub_sub, sub_sub_cancel_left, ← neg_smul, ← sub_smul, smul_neg, ← neg_smul]
  congr 1; ring

private lemma good_origin_interior {θ t γ_v γ_s : ℝ} (hθ0 : 0 < θ) (hθ16 : θ ≤ 1 / 16) (ht : |t| ≤ 1 / 2)
    (hγv_pos : 0 < γ_v) (hγs_pos : 0 < γ_s)
    (hθ_v1 : θ < S.bVal * γ_v / (8 * S.RVal + 32))
    (hθ_v2 : θ < S.bVal * S.RVal / (8 * S.RVal + 32))
    (hθ_s1 : θ < γ_s / (8 * ((2 * S.h + 5 : ℕ) : ℝ) * (8 * S.RVal + 24)))
    (hθ_s2 : θ < S.RVal * S.cVal / (8 * ((2 * S.h + 5 : ℕ) : ℝ) * (8 * S.RVal + 24)))
    (hθ_g1 : θ < γ_s / 24)
    (hθ_g2 : θ < S.RVal * S.cVal / 24) :
    ∀ a : S.Edge, ⟪S.wallNormal θ t a, 0 - S.pt θ t a⟫ < 0 := by
  have hsw_diff := S.good_sw_diff
  have h_near_wSw_neg := S.good_near_wSw_neg (t := t) hθ0 hθ16 hγv_pos hθ_v1 hθ_v2
  have h_internal_off_neg := S.good_internal_off_neg hθ0 hθ16 ht hγs_pos hθ_s1 hθ_s2 hθ_g1 hθ_g2
  -- Origin strictly interior `∀ a, ⟪wallNormal a, 0 - pt a⟫ < 0`
  intro a
  rcases a with ⟨b, ⟨k, hk⟩⟩
  have hrc := S.repCount_ge2 b; have hbs := S.baseSides_ge3 b
  have hce : S.countEdge b = S.repCount b + S.baseSides b - 1 := rfl
  have h0_wSw (j : ℕ) : ⟪-S.wSw j, 0 - S.PBase j⟫ = -S.RVal := by
    rw [zero_sub, inner_neg_right, S.PBase_dot_neg_wSw, show 2 * ((j : ℝ) - (j : ℝ)) * S.β = 0 by ring,
      Real.cos_zero, mul_one]
  have h0_Ju (j : ℕ) : ⟪-S.JuBase j, 0 - S.PBase j⟫ = -(S.RVal * S.cVal) := by
    rw [zero_sub, inner_neg_right, S.PBase_dot_neg_JuBase, show (2 * ((j : ℝ) - (j : ℝ)) - 1) * S.β = -S.β by ring,
      Real.cos_neg]; rfl
  by_cases hk0 : k = 0
  · subst hk0
    have hwn : S.wallNormal θ t ⟨b, ⟨0, hk⟩⟩ = (2 * S.bVal) • (-S.wSw (S.baseStart b)) := by
      change S.wallNormal θ t (S.start b) = _
      rw [S.wallNormal_start, smul_neg, ← neg_smul]; congr 1; ring
    rw [hwn, show S.pt θ t ⟨b, ⟨0, hk⟩⟩ = S.PBase (S.baseStart b) from S.pt_start θ t b,
      real_inner_smul_left, h0_wSw]
    nlinarith [S.bVal_pos, S.RVal_pos]
  · by_cases hk1 : k = 1
    · subst hk1
      have hstep_symm : S.step.symm ⟨b, ⟨1, hk⟩⟩ = ⟨b, ⟨0, by omega⟩⟩ := by
        apply S.step.injective; rw [Equiv.apply_symm_apply]; unfold step
        exact (Blocks.step_inside S.countEdge_pos S.nextBlock ⟨b, ⟨0, by omega⟩⟩ (by dsimp only; omega)).symm
      have hwn_eq : S.wallNormal θ t ⟨b, ⟨1, hk⟩⟩ = S.uBase (S.baseStart b) - S.vel θ t ⟨b, ⟨1, hk⟩⟩ := by
        unfold wallNormal; rw [hstep_symm]; exact congrArg (· - _) (S.vel_start θ t b)
      have hpt1 : S.pt θ t ⟨b, ⟨1, hk⟩⟩ = S.PBase (S.baseStart b + 1) := by
        unfold pt; dsimp only
        simp only [one_ne_zero, show 1 ≤ S.repCount b by omega, ↓reduceDIte, Nat.sub_self,
          Nat.not_lt_zero, Finset.filter_false, Finset.sum_empty, add_zero]
      have hn_err : ‖S.wallNormal θ t ⟨b, ⟨1, hk⟩⟩ - (2 * S.bVal) • (-S.wSw (S.baseStart b + 1))‖ ≤ 4 * θ := by
        rw [hwn_eq, ← hsw_diff]
        have hper : S.uBase (S.baseStart b + 1 + S.N - 1) = S.uBase (S.baseStart b) := by
          rw [← S.uBase_periodic (S.baseStart b + 1 + S.N - 1),
            show S.baseStart b + 1 + S.N - 1 = S.baseStart b + S.N by omega, Nat.add_mod_right, S.uBase_periodic]
        rw [hper, show S.uBase (S.baseStart b) - S.vel θ t ⟨b, ⟨1, hk⟩⟩ -
            (S.uBase (S.baseStart b) - S.uBase (S.baseStart b + 1)) =
            -(S.vel θ t ⟨b, ⟨1, hk⟩⟩ - S.uBase (S.baseStart b + 1)) by abel, norm_neg]
        have h := S.vel_approx hθ0 hθ16 ht ⟨b, ⟨1, hk⟩⟩
        unfold edgeSide at h; dsimp only at h
        simp only [one_ne_zero, show 1 ≤ S.repCount b by omega, ↓reduceIte] at h; exact h
      exact h_near_wSw_neg ⟨b, ⟨1, hk⟩⟩ (S.baseStart b + 1) 0 hpt1 hn_err
        (by rw [norm_zero]; linarith [S.RVal_pos]) (by rw [h0_wSw]; linarith [min_le_right γ_v S.RVal])
    · by_cases hkr : k ≤ S.repCount b
      · exact h_internal_off_neg b k (by omega) hkr 0
          (by rw [norm_zero]; linarith [S.RVal_pos])
          (by rw [inner_zero_right, abs_zero]; linarith)
          (by rw [h0_Ju]; linarith [min_le_right γ_s (S.RVal * S.cVal)])
      · by_cases hkr1 : k = S.repCount b + 1
        · subst hkr1
          have hstep_symm : S.step.symm ⟨b, ⟨S.repCount b + 1, hk⟩⟩ = ⟨b, ⟨S.repCount b, by omega⟩⟩ := by
            apply S.step.injective; rw [Equiv.apply_symm_apply]; unfold step
            exact (Blocks.step_inside S.countEdge_pos S.nextBlock ⟨b, ⟨S.repCount b, by omega⟩⟩ (by dsimp only; omega)).symm
          have hwn_eq : S.wallNormal θ t ⟨b, ⟨S.repCount b + 1, hk⟩⟩ =
              S.vel θ t ⟨b, ⟨S.repCount b, by omega⟩⟩ - S.uBase (S.baseStart b + 2) := by
            unfold wallNormal; rw [hstep_symm]; congr 1; unfold vel; dsimp only
            simp only [show S.repCount b + 1 ≠ 0 by omega, show ¬ S.repCount b + 1 ≤ S.repCount b by omega, ↓reduceDIte]
            congr 1; omega
          have hpt2 : S.pt θ t ⟨b, ⟨S.repCount b + 1, hk⟩⟩ = S.PBase (S.baseStart b + 2) := by
            unfold pt; dsimp only
            simp only [show S.repCount b + 1 ≠ 0 by omega, show ¬ S.repCount b + 1 ≤ S.repCount b by omega, ↓reduceDIte]
            congr 1; omega
          have hn_err : ‖S.wallNormal θ t ⟨b, ⟨S.repCount b + 1, hk⟩⟩ -
              (2 * S.bVal) • (-S.wSw (S.baseStart b + 2))‖ ≤ 4 * θ := by
            rw [hwn_eq, ← hsw_diff]
            have hper : S.uBase (S.baseStart b + 2 + S.N - 1) = S.uBase (S.baseStart b + 1) := by
              rw [← S.uBase_periodic (S.baseStart b + 2 + S.N - 1),
                show S.baseStart b + 2 + S.N - 1 = (S.baseStart b + 1) + S.N by omega, Nat.add_mod_right, S.uBase_periodic]
            rw [hper, show S.vel θ t ⟨b, ⟨S.repCount b, by omega⟩⟩ - S.uBase (S.baseStart b + 2) -
                (S.uBase (S.baseStart b + 1) - S.uBase (S.baseStart b + 2)) =
                S.vel θ t ⟨b, ⟨S.repCount b, by omega⟩⟩ - S.uBase (S.baseStart b + 1) by abel]
            have h := S.vel_approx hθ0 hθ16 ht ⟨b, ⟨S.repCount b, by omega⟩⟩
            unfold edgeSide at h; dsimp only at h
            simp only [show S.repCount b ≠ 0 by omega, le_rfl, ↓reduceIte] at h; exact h
          exact h_near_wSw_neg ⟨b, ⟨S.repCount b + 1, hk⟩⟩ (S.baseStart b + 2) 0 hpt2 hn_err
            (by rw [norm_zero]; linarith [S.RVal_pos]) (by rw [h0_wSw]; linarith [min_le_right γ_v S.RVal])
        · have hbs4 : S.baseSides b = 4 := by have := S.baseSides_le4 b; omega
          have hkeq : k = S.repCount b + 2 := by omega
          subst hkeq
          have hstep_symm : S.step.symm ⟨b, ⟨S.repCount b + 2, hk⟩⟩ = ⟨b, ⟨S.repCount b + 1, by omega⟩⟩ := by
            apply S.step.injective; rw [Equiv.apply_symm_apply]; unfold step
            exact (Blocks.step_inside S.countEdge_pos S.nextBlock ⟨b, ⟨S.repCount b + 1, by omega⟩⟩ (by dsimp only; omega)).symm
          have hwn : S.wallNormal θ t ⟨b, ⟨S.repCount b + 2, hk⟩⟩ = (2 * S.bVal) • (-S.wSw (S.baseStart b + 3)) := by
            unfold wallNormal; rw [hstep_symm]; unfold vel; dsimp only
            simp only [show S.repCount b + 1 ≠ 0 by omega, show ¬ S.repCount b + 1 ≤ S.repCount b by omega,
              show S.repCount b + 2 ≠ 0 by omega, show ¬ S.repCount b + 2 ≤ S.repCount b by omega, ↓reduceDIte]
            rw [show S.baseStart b + 1 + (S.repCount b + 1 - S.repCount b) = S.baseStart b + 2 by omega,
              show S.baseStart b + 1 + (S.repCount b + 2 - S.repCount b) = S.baseStart b + 3 by omega,
              ← hsw_diff]
            congr 1
            rw [← S.uBase_periodic (S.baseStart b + 3 + S.N - 1),
              show S.baseStart b + 3 + S.N - 1 = (S.baseStart b + 2) + S.N by omega, Nat.add_mod_right, S.uBase_periodic]
          have hpt3 : S.pt θ t ⟨b, ⟨S.repCount b + 2, hk⟩⟩ = S.PBase (S.baseStart b + 3) := by
            unfold pt; dsimp only
            simp only [show S.repCount b + 2 ≠ 0 by omega, show ¬ S.repCount b + 2 ≤ S.repCount b by omega, ↓reduceDIte]
            congr 1; omega
          rw [hwn, hpt3, real_inner_smul_left, h0_wSw]
          nlinarith [S.bVal_pos, S.RVal_pos]

private lemma good_vel_axes {θ t : ℝ} (hθ0 : 0 < θ) (hθ16 : θ ≤ 1 / 16) (ht : |t| ≤ 1 / 2)
    (hθ_c1 : θ < (1 - S.cVal) / 16) :
    Caps.Axes (S.vel θ t) := by
  -- `Caps.Axes (S.vel θ t)`: unit vectors and pairwise non-collinear!
  refine ⟨S.vel_unit hθ0 hθ16 ht, fun a₁ a₂ hne hmem => ?_⟩
  rw [Submodule.mem_span_singleton] at hmem
  obtain ⟨c, hc⟩ := hmem
  have hc_abs : |c| = 1 := by
    have h1 := S.vel_unit hθ0 hθ16 ht a₁
    have h2 := S.vel_unit hθ0 hθ16 ht a₂
    rw [← hc, norm_smul, Real.norm_eq_abs, h1, mul_one] at h2; exact h2
  have hdot_abs : |⟪S.vel θ t a₁, S.vel θ t a₂⟫| = 1 := by
    rw [← hc, real_inner_smul_right, real_inner_self_eq_norm_sq, S.vel_unit hθ0 hθ16 ht a₁, one_pow, mul_one, hc_abs]
  by_cases hside : S.edgeSide a₁ = S.edgeSide a₂
  · -- Same replaced side `b`: strictly increasing `JuBase`-component + positive `uBase`-component!
    obtain ⟨hb, h1, h1', h2, h2'⟩ := (S.edgeSide_eq_iff hne).mp hside
    rcases a₁ with ⟨b, ⟨k₁, hk₁⟩⟩
    rcases a₂ with ⟨b', ⟨k₂, hk₂⟩⟩
    dsimp only at hb h1 h1' h2 h2' hc; subst hb
    have hkne : k₁ ≠ k₂ := fun h => hne (by subst h; rfl)
    have hdot_u (k : ℕ) (hk : k < S.countEdge b) (hge : 1 ≤ k) (hle : k ≤ S.repCount b) :
        ⟪S.uBase (S.baseStart b + 1), S.vel θ t ⟨b, ⟨k, hk⟩⟩⟫ =
          S.repLocalDir b θ t ⟨k - 1, by omega⟩ 0 ∧
        ⟪S.JuBase (S.baseStart b + 1), S.vel θ t ⟨b, ⟨k, hk⟩⟩⟫ =
          S.repLocalDir b θ t ⟨k - 1, by omega⟩ 1 := by
      unfold vel; dsimp only; simp only [show k ≠ 0 by omega, hle, ↓reduceDIte]
      have haux_u : ⟪S.uBase (S.baseStart b + 1), S.blockAux b⟫ = 0 := by
        unfold blockAux; cases S.blockKind b <;> try simp
        · exact S.planeVec_extra_inner _ _ _ _
        · exact S.planeVec_extra_inner _ _ _ _
      have haux_Ju : ⟪S.JuBase (S.baseStart b + 1), S.blockAux b⟫ = 0 := by
        unfold blockAux; cases S.blockKind b <;> try simp
        · exact S.planeVec_extra_inner _ _ _ _
        · exact S.planeVec_extra_inner _ _ _ _
      have hJuu : ⟪S.JuBase (S.baseStart b + 1), S.uBase (S.baseStart b + 1)⟫ = 0 := by
        rw [real_inner_comm]; exact (S.uBase_ortho _).2.2
      constructor <;> (unfold lift3; simp only [inner_add_right, real_inner_smul_right,
        (S.uBase_ortho _).1, (S.uBase_ortho _).2.1, (S.uBase_ortho _).2.2, hJuu, haux_u, haux_Ju]; ring)
    have hc_eq1 : c = 1 := by
      have hdu := congrArg (fun x => ⟪S.uBase (S.baseStart b + 1), x⟫) hc
      rw [real_inner_smul_right, (hdot_u k₁ hk₁ h1 h1').1, (hdot_u k₂ hk₂ h2 h2').1] at hdu
      have hp1 := (S.repLocalDir_approx hθ0 hθ16 ht b ⟨k₁ - 1, by omega⟩).1
      have hp2 := (S.repLocalDir_approx hθ0 hθ16 ht b ⟨k₂ - 1, by omega⟩).1
      rcases eq_or_eq_neg_of_abs_eq hc_abs with rfl | rfl
      · rfl
      · nlinarith
    rw [hc_eq1, one_smul] at hc
    have hdJ := congrArg (fun x => ⟪S.JuBase (S.baseStart b + 1), x⟫) hc
    rw [(hdot_u k₁ hk₁ h1 h1').2, (hdot_u k₂ hk₂ h2 h2').2] at hdJ
    -- Strict monotonicity of `r ↦ repLocalDir b θ t r 1`:
    have hmono : ∀ r₁ r₂ : Fin (S.repCount b), r₁.val < r₂.val →
        S.repLocalDir b θ t r₁ 1 < S.repLocalDir b θ t r₂ 1 := by
      intro r₁ r₂ hlt
      have hstep (j : ℕ) (hj : j + 1 < S.repCount b) :
          S.repLocalDir b θ t ⟨j, by omega⟩ 1 < S.repLocalDir b θ t ⟨j + 1, hj⟩ 1 := by
        have hbnd := (S.internal_normal_bounds hθ0 hθ16 ht b (j + 2) (by omega) (by omega)).2.1
        dsimp only at hbnd
        have he1 : j + 2 - 2 = j := by omega
        have he2 : j + 2 - 1 = j + 1 := by omega
        simp only [he1, he2] at hbnd
        have hpos : 0 < θ / (2 * ((2 * S.h + 5 : ℕ) : ℝ)) := by positivity
        linarith
      have hrec : ∀ d : ℕ, ∀ j : ℕ, (hj : j + d + 1 < S.repCount b) →
          S.repLocalDir b θ t ⟨j, by omega⟩ 1 < S.repLocalDir b θ t ⟨j + d + 1, hj⟩ 1 := by
        intro d; induction d with
        | zero => intro j hj; exact hstep j hj
        | succ d ih =>
          intro j hj
          exact lt_trans (ih j (by omega)) (hstep (j + d + 1) (by omega))
      have h1' := hrec (r₂.val - r₁.val - 1) r₁.val (by have := r₂.isLt; omega)
      convert h1' using 2
      ext; dsimp only; omega
    rcases lt_or_gt_of_ne hkne with hlt | hgt
    · exact (hmono ⟨k₁ - 1, by omega⟩ ⟨k₂ - 1, by omega⟩ (by dsimp; omega)).ne hdJ
    · exact (hmono ⟨k₂ - 1, by omega⟩ ⟨k₁ - 1, by omega⟩ (by dsimp; omega)).ne hdJ.symm
  · -- Different base sides: `|⟪uBase j₁, uBase j₂⟫| ≤ cVal`, perturbation `≤ 8θ < 1 - cVal`!
    have hbase := S.uBase_distinct_mod_sign (S.edgeSide_lt_N a₁) (S.edgeSide_lt_N a₂) hside
    have ha1 := S.vel_approx hθ0 hθ16 ht a₁
    have ha2 := S.vel_approx hθ0 hθ16 ht a₂
    have herr : |⟪S.vel θ t a₁, S.vel θ t a₂⟫ - ⟪S.uBase (S.edgeSide a₁), S.uBase (S.edgeSide a₂)⟫| ≤ 8 * θ := by
      have hsp : ⟪S.vel θ t a₁, S.vel θ t a₂⟫ - ⟪S.uBase (S.edgeSide a₁), S.uBase (S.edgeSide a₂)⟫ =
          ⟪S.vel θ t a₁ - S.uBase (S.edgeSide a₁), S.vel θ t a₂⟫ +
          ⟪S.uBase (S.edgeSide a₁), S.vel θ t a₂ - S.uBase (S.edgeSide a₂)⟫ := by
        simp only [inner_sub_left, inner_sub_right]; ring
      rw [hsp]
      have h1 : |⟪S.vel θ t a₁ - S.uBase (S.edgeSide a₁), S.vel θ t a₂⟫| ≤ 4 * θ := by
        calc _ ≤ ‖S.vel θ t a₁ - S.uBase (S.edgeSide a₁)‖ * ‖S.vel θ t a₂‖ := abs_real_inner_le_norm _ _
        _ = ‖S.vel θ t a₁ - S.uBase (S.edgeSide a₁)‖ := by rw [S.vel_unit hθ0 hθ16 ht, mul_one]
        _ ≤ 4 * θ := ha1
      have h2 : |⟪S.uBase (S.edgeSide a₁), S.vel θ t a₂ - S.uBase (S.edgeSide a₂)⟫| ≤ 4 * θ := by
        calc _ ≤ ‖S.uBase (S.edgeSide a₁)‖ * ‖S.vel θ t a₂ - S.uBase (S.edgeSide a₂)‖ := abs_real_inner_le_norm _ _
        _ = ‖S.vel θ t a₂ - S.uBase (S.edgeSide a₂)‖ := by rw [S.uBase_norm, one_mul]
        _ ≤ 4 * θ := ha2
      calc _ ≤ |⟪S.vel θ t a₁ - S.uBase (S.edgeSide a₁), S.vel θ t a₂⟫| +
          |⟪S.uBase (S.edgeSide a₁), S.vel θ t a₂ - S.uBase (S.edgeSide a₂)⟫| := abs_add_le _ _
      _ ≤ 4 * θ + 4 * θ := add_le_add h1 h2
      _ = 8 * θ := by ring
    have hlt1 : |⟪S.vel θ t a₁, S.vel θ t a₂⟫| < 1 := by
      have htri : |⟪S.vel θ t a₁, S.vel θ t a₂⟫| ≤ |⟪S.uBase (S.edgeSide a₁), S.uBase (S.edgeSide a₂)⟫| + 8 * θ := by
        have := abs_sub_abs_le_abs_sub (⟪S.vel θ t a₁, S.vel θ t a₂⟫) (⟪S.uBase (S.edgeSide a₁), S.uBase (S.edgeSide a₂)⟫)
        linarith
      linarith
    linarith

private lemma good_strict_support {θ t γ_v γ_s : ℝ} (hθ0 : 0 < θ) (hθ16 : θ ≤ 1 / 16) (ht : |t| ≤ 1 / 2)
    (hγv_pos : 0 < γ_v)
    (hγv : ∀ i j : ℕ, i < S.N → j < S.N → i ≠ j → ⟪-S.wSw i, S.PBase j - S.PBase i⟫ ≤ -γ_v)
    (hγs_pos : 0 < γ_s)
    (hγs : ∀ j k : ℕ, j < S.N → k < S.N → k ≠ j → k ≠ (j + 1) % S.N → ⟪-S.JuBase j, S.PBase k - S.PBase j⟫ ≤ -γ_s)
    (hθ_v1 : θ < S.bVal * γ_v / (8 * S.RVal + 32))
    (hθ_v2 : θ < S.bVal * S.RVal / (8 * S.RVal + 32))
    (hθ_s1 : θ < γ_s / (8 * ((2 * S.h + 5 : ℕ) : ℝ) * (8 * S.RVal + 24)))
    (hθ_s2 : θ < S.RVal * S.cVal / (8 * ((2 * S.h + 5 : ℕ) : ℝ) * (8 * S.RVal + 24)))
    (hθ_c2 : θ < (1 - Real.cos (2 * S.β)) / 16)
    (hθ_g1 : θ < γ_s / 24)
    (hθ_g2 : θ < S.RVal * S.cVal / 24) :
    ∀ a₁ a₂ : S.Edge, a₁ ≠ a₂ → ⟪S.wallNormal θ t a₁, S.pt θ t a₂ - S.pt θ t a₁⟫ < 0 := by
  have hsw_diff := S.good_sw_diff
  have hwSw_norm (j : ℕ) : ‖S.wSw j‖ = 1 := by
    have h := (S.sw_ortho j).2.1; rw [real_inner_self_eq_norm_sq] at h; nlinarith [norm_nonneg (S.wSw j)]
  have hJu_norm (j : ℕ) : ‖S.JuBase j‖ = 1 := by
    have h := (S.uBase_ortho j).2.1; rw [real_inner_self_eq_norm_sq] at h; nlinarith [norm_nonneg (S.JuBase j)]
  have h_near_wSw_neg := S.good_near_wSw_neg (t := t) hθ0 hθ16 hγv_pos hθ_v1 hθ_v2
  have h_internal_off_neg := S.good_internal_off_neg hθ0 hθ16 ht hγs_pos hθ_s1 hθ_s2 hθ_g1 hθ_g2
  -- Helper: bound `⟪-wSw j, pt a' - PBase j⟫` whenever `a'` does NOT touch `j`!
  have h_wSw_pt_le (j : ℕ) (hj : j < S.N) (a' : S.Edge)
      (hdisj : (a'.2.val = 0 → S.baseStart a'.1 ≠ j) ∧
        (1 ≤ a'.2.val → a'.2.val ≤ S.repCount a'.1 →
          S.baseStart a'.1 + 1 ≠ j ∧ (S.baseStart a'.1 + 2) % S.N ≠ j) ∧
        (S.repCount a'.1 < a'.2.val → S.baseStart a'.1 + 1 + (a'.2.val - S.repCount a'.1) ≠ j)) :
      ⟪-S.wSw j, S.pt θ t a' - S.PBase j⟫ ≤ -γ_v + 6 * θ := by
    rcases a' with ⟨b', ⟨k', hk'⟩⟩
    dsimp only at hdisj
    by_cases h0 : k' = 0
    · subst h0; unfold pt; dsimp only; simp only [↓reduceDIte]
      have hne : j ≠ S.baseStart b' := (hdisj.1 rfl).symm
      have hlt : S.baseStart b' < S.N := by have := S.baseStart_lt_N b'; have := S.baseSides_ge3 b'; omega
      linarith [hγv j (S.baseStart b') hj hlt hne]
    · by_cases hr : k' ≤ S.repCount b'
      · obtain ⟨lam, h0l, hl1, happ⟩ := S.rep_pt_approx hθ0 hθ16 ht b' k' (by omega) hr
        obtain ⟨hne1, hne2⟩ := hdisj.2.1 (by omega) hr
        have hlt1 : S.baseStart b' + 1 < S.N := by have := S.baseStart_lt_N b'; have := S.baseSides_ge3 b'; omega
        have hlt2 : (S.baseStart b' + 2) % S.N < S.N := Nat.mod_lt _ (by have := S.N_ge7; omega)
        have hg1 := hγv j (S.baseStart b' + 1) hj hlt1 hne1.symm
        have hg2 : ⟪-S.wSw j, S.PBase (S.baseStart b' + 2) - S.PBase j⟫ ≤ -γ_v := by
          rw [← S.PBase_periodic (S.baseStart b' + 2)]
          exact hγv j ((S.baseStart b' + 2) % S.N) hj hlt2 hne2.symm
        set q := (1 - lam) • S.PBase (S.baseStart b' + 1) + lam • S.PBase (S.baseStart b' + 2)
        have hq : ⟪-S.wSw j, q - S.PBase j⟫ ≤ -γ_v := by
          have he : q - S.PBase j =
              (1 - lam) • (S.PBase (S.baseStart b' + 1) - S.PBase j) +
              lam • (S.PBase (S.baseStart b' + 2) - S.PBase j) := by
            simp only [q, smul_sub, sub_smul, one_smul]; abel
          rw [he, inner_add_right, real_inner_smul_right, real_inner_smul_right]
          nlinarith
        have herr : |⟪-S.wSw j, S.pt θ t ⟨b', ⟨k', hk'⟩⟩ - q⟫| ≤ 6 * θ := by
          calc _ ≤ ‖-S.wSw j‖ * ‖S.pt θ t ⟨b', ⟨k', hk'⟩⟩ - q‖ := abs_real_inner_le_norm _ _
          _ ≤ 1 * (6 * θ) := by rw [norm_neg, hwSw_norm]; exact mul_le_mul_of_nonneg_left happ zero_le_one
          _ = 6 * θ := one_mul _
        have hsp : S.pt θ t ⟨b', ⟨k', hk'⟩⟩ - S.PBase j =
            (q - S.PBase j) + (S.pt θ t ⟨b', ⟨k', hk'⟩⟩ - q) := by abel
        rw [hsp, inner_add_right]
        linarith [(abs_le.mp herr).2]
      · unfold pt; dsimp only; simp only [h0, hr, ↓reduceDIte]
        have hne : j ≠ S.baseStart b' + 1 + (k' - S.repCount b') := (hdisj.2.2 (by omega)).symm
        have hce : S.countEdge b' = S.repCount b' + S.baseSides b' - 1 := rfl
        have hlt : S.baseStart b' + 1 + (k' - S.repCount b') < S.N := by
          have := S.baseStart_lt_N b'; omega
        linarith [hγv j _ hj hlt hne]
  -- Helper: bound `⟪-JuBase s1, pt a' - PBase s1⟫` whenever `a'` is OFF the chain `{⟨b, 1⟩..⟨b, r+1⟩}`!
  have h_Ju_pt_le (b : S.Block) (a' : S.Edge)
      (hoff : a'.1 ≠ b ∨ a'.2.val = 0 ∨ S.repCount b + 1 < a'.2.val) :
      ⟪-S.JuBase (S.baseStart b + 1), S.pt θ t a' - S.PBase (S.baseStart b + 1)⟫ ≤ -γ_s + 6 * θ := by
    have hs1_lt : S.baseStart b + 1 < S.N := by have := S.baseStart_lt_N b; have := S.baseSides_ge3 b; omega
    have hs2_lt : S.baseStart b + 2 < S.N := by have := S.baseStart_lt_N b; have := S.baseSides_ge3 b; omega
    have hmod_s2 : (S.baseStart b + 1 + 1) % S.N = S.baseStart b + 2 := Nat.mod_eq_of_lt (by omega)
    rcases a' with ⟨b', ⟨k', hk'⟩⟩
    dsimp only at hoff
    have hpt_ne (v : ℕ) (hv : v < S.N) (h1 : v ≠ S.baseStart b + 1) (h2 : v ≠ S.baseStart b + 2) :
        ⟪-S.JuBase (S.baseStart b + 1), S.PBase v - S.PBase (S.baseStart b + 1)⟫ ≤ -γ_s :=
      hγs (S.baseStart b + 1) v hs1_lt hv h1 (by rw [hmod_s2]; exact h2)
    by_cases h0 : k' = 0
    · subst h0; unfold pt; dsimp only; simp only [↓reduceDIte]
      have hne := S.baseStart_ne_rep_verts b' b
      have hlt : S.baseStart b' < S.N := by have := S.baseStart_lt_N b'; have := S.baseSides_ge3 b'; omega
      rw [Nat.mod_eq_of_lt hs2_lt] at hne
      linarith [hpt_ne (S.baseStart b') hlt hne.1 hne.2]
    · by_cases hr : k' ≤ S.repCount b'
      · have hbb' : b' ≠ b := by
          rcases hoff with hne | h0' | hgt
          · exact hne
          · omega
          · intro heq; subst heq; omega
        obtain ⟨lam, h0l, hl1, happ⟩ := S.rep_pt_approx hθ0 hθ16 ht b' k' (by omega) hr
        have hlt1 : S.baseStart b' + 1 < S.N := by have := S.baseStart_lt_N b'; have := S.baseSides_ge3 b'; omega
        have hlt2 : S.baseStart b' + 2 < S.N := by have := S.baseStart_lt_N b'; have := S.baseSides_ge3 b'; omega
        have hne11 : S.baseStart b' + 1 ≠ S.baseStart b + 1 :=
          S.block_side_disjoint hbb' (by omega) (by have := S.baseSides_ge3 b'; omega) (by omega) (by have := S.baseSides_ge3 b; omega)
        have hne12 : S.baseStart b' + 1 ≠ S.baseStart b + 2 :=
          S.block_side_disjoint hbb' (by omega) (by have := S.baseSides_ge3 b'; omega) (by omega) (by have := S.baseSides_ge3 b; omega)
        have hne21 : S.baseStart b' + 2 ≠ S.baseStart b + 1 :=
          S.block_side_disjoint hbb' (by omega) (by have := S.baseSides_ge3 b'; omega) (by omega) (by have := S.baseSides_ge3 b; omega)
        have hne22 : S.baseStart b' + 2 ≠ S.baseStart b + 2 :=
          S.block_side_disjoint hbb' (by omega) (by have := S.baseSides_ge3 b'; omega) (by omega) (by have := S.baseSides_ge3 b; omega)
        have hg1 := hpt_ne _ hlt1 hne11 hne12
        have hg2 := hpt_ne _ hlt2 hne21 hne22
        set q := (1 - lam) • S.PBase (S.baseStart b' + 1) + lam • S.PBase (S.baseStart b' + 2)
        have hq : ⟪-S.JuBase (S.baseStart b + 1), q - S.PBase (S.baseStart b + 1)⟫ ≤ -γ_s := by
          have he : q - S.PBase (S.baseStart b + 1) =
              (1 - lam) • (S.PBase (S.baseStart b' + 1) - S.PBase (S.baseStart b + 1)) +
              lam • (S.PBase (S.baseStart b' + 2) - S.PBase (S.baseStart b + 1)) := by
            simp only [q, smul_sub, sub_smul, one_smul]; abel
          rw [he, inner_add_right, real_inner_smul_right, real_inner_smul_right]; nlinarith
        have herr : |⟪-S.JuBase (S.baseStart b + 1), S.pt θ t ⟨b', ⟨k', hk'⟩⟩ - q⟫| ≤ 6 * θ := by
          calc _ ≤ ‖-S.JuBase (S.baseStart b + 1)‖ * ‖S.pt θ t ⟨b', ⟨k', hk'⟩⟩ - q‖ := abs_real_inner_le_norm _ _
          _ ≤ 1 * (6 * θ) := by rw [norm_neg, hJu_norm]; exact mul_le_mul_of_nonneg_left happ zero_le_one
          _ = 6 * θ := one_mul _
        have hsp : S.pt θ t ⟨b', ⟨k', hk'⟩⟩ - S.PBase (S.baseStart b + 1) =
            (q - S.PBase (S.baseStart b + 1)) + (S.pt θ t ⟨b', ⟨k', hk'⟩⟩ - q) := by abel
        rw [hsp, inner_add_right]; linarith [(abs_le.mp herr).2]
      · unfold pt; dsimp only; simp only [h0, hr, ↓reduceDIte]
        have hce : S.countEdge b' = S.repCount b' + S.baseSides b' - 1 := rfl
        have hbs' := S.baseSides_ge3 b'
        have hv_lt : S.baseStart b' + 1 + (k' - S.repCount b') < S.N := by have := S.baseStart_lt_N b'; omega
        have hne1 : S.baseStart b' + 1 + (k' - S.repCount b') ≠ S.baseStart b + 1 := by
          by_cases hbb' : b' = b
          · subst hbb'; omega
          · exact S.block_side_disjoint hbb' (by omega) (by omega) (by omega) (by have := S.baseSides_ge3 b; omega)
        have hne2 : S.baseStart b' + 1 + (k' - S.repCount b') ≠ S.baseStart b + 2 := by
          by_cases hbb' : b' = b
          · subst hbb'
            rcases hoff with hne | h0' | hgt
            · exact absurd rfl hne
            · omega
            · omega
          · exact S.block_side_disjoint hbb' (by omega) (by omega) (by omega) (by have := S.baseSides_ge3 b; omega)
        linarith [hpt_ne _ hv_lt hne1 hne2]

  -- Strict convex support `∀ a₁ ≠ a₂, ⟪wallNormal a₁, pt a₂ - pt a₁⟫ < 0`
  intro a₁ a₂ hne
  rcases a₁ with ⟨b, ⟨k, hk⟩⟩
  have hrc := S.repCount_ge2 b; have hbs := S.baseSides_ge3 b
  have hce : S.countEdge b = S.repCount b + S.baseSides b - 1 := rfl
  by_cases hk0 : k = 0
  · -- Switch vertex `k = 0`: `wallNormal = (2b) • (-wSw (baseStart b))`!
    subst hk0
    have hwn : S.wallNormal θ t ⟨b, ⟨0, hk⟩⟩ = (2 * S.bVal) • (-S.wSw (S.baseStart b)) := by
      change S.wallNormal θ t (S.start b) = _
      rw [S.wallNormal_start, smul_neg, ← neg_smul]; congr 1; ring
    apply h_near_wSw_neg ⟨b, ⟨0, hk⟩⟩ (S.baseStart b) (S.pt θ t a₂)
    · exact S.pt_start θ t b
    · rw [hwn, sub_self, norm_zero]; linarith
    · exact S.pt_norm_le hθ0 hθ16 ht a₂
    · have hs_lt : S.baseStart b < S.N := by have := S.baseStart_lt_N b; omega
      have hle := h_wSw_pt_le (S.baseStart b) hs_lt a₂ ⟨?_, ?_, ?_⟩
      · linarith [min_le_left γ_v S.RVal]
      · intro h0'
        have hbb' : a₂.1 ≠ b := fun heq => hne (by rcases a₂ with ⟨b', ⟨k', hk'⟩⟩; dsimp at heq h0'; subst heq h0'; rfl)
        exact S.block_side_disjoint hbb' le_rfl (by have := S.baseSides_ge3 a₂.1; omega) le_rfl (by omega)
      · intro _ _
        have h := S.baseStart_ne_rep_verts b a₂.1
        exact ⟨h.1.symm, h.2.symm⟩
      · intro hgt'
        by_cases hbb' : a₂.1 = b
        · subst hbb'; omega
        · have hce' : S.countEdge a₂.1 = S.repCount a₂.1 + S.baseSides a₂.1 - 1 := rfl
          exact S.block_side_disjoint hbb' (by omega) (by have := a₂.2.isLt; omega) le_rfl (by omega)
  · by_cases hk1 : k = 1
    · -- Start of replacement chain `k = 1`: `pt = PBase (s + 1)`, `wallNormal = uBase s - lift3(s+1, w_0)`
      subst hk1
      have hstep_symm : S.step.symm ⟨b, ⟨1, hk⟩⟩ = ⟨b, ⟨0, by omega⟩⟩ := by
        apply S.step.injective; rw [Equiv.apply_symm_apply]; unfold step
        have h := Blocks.step_inside S.countEdge_pos S.nextBlock ⟨b, ⟨0, by omega⟩⟩ (by dsimp only; omega)
        exact h.symm
      have hwn_eq : S.wallNormal θ t ⟨b, ⟨1, hk⟩⟩ =
          S.uBase (S.baseStart b) - S.vel θ t ⟨b, ⟨1, hk⟩⟩ := by
        unfold wallNormal; rw [hstep_symm]; exact congrArg (· - _) (S.vel_start θ t b)
      have hpt1 : S.pt θ t ⟨b, ⟨1, hk⟩⟩ = S.PBase (S.baseStart b + 1) := by
        unfold pt; dsimp only
        simp only [one_ne_zero, show 1 ≤ S.repCount b by omega, ↓reduceDIte, Nat.sub_self,
          Nat.not_lt_zero, Finset.filter_false, Finset.sum_empty, add_zero]
      by_cases hin : a₂.1 = b ∧ 2 ≤ a₂.2.val ∧ a₂.2.val ≤ S.repCount b
      · -- `a₂` is an internal replacement vertex on the SAME chain `b`:
        rcases a₂ with ⟨b', ⟨j, hj⟩⟩
        obtain ⟨hb', hj2, hjr⟩ := hin
        dsimp only at hb' hj2 hjr; subst b'
        have hptj : S.pt θ t ⟨b, ⟨j, hj⟩⟩ = S.PBase (S.baseStart b + 1) +
            ∑ r ∈ Finset.univ.filter (fun r : Fin (S.repCount b) => r.val < j - 1),
              S.repLocalLen b θ t r • S.lift3 (S.baseStart b + 1) (S.blockAux b) (S.repLocalDir b θ t r) := by
          unfold pt; dsimp only; simp only [show j ≠ 0 by omega, hjr, ↓reduceDIte]
        rw [hptj, hpt1, add_sub_cancel_left, inner_sum]
        have hneg_sum : 0 < ∑ r ∈ Finset.univ.filter (fun r : Fin (S.repCount b) => r.val < j - 1),
            -⟪S.wallNormal θ t ⟨b, ⟨1, hk⟩⟩,
              S.repLocalLen b θ t r • S.lift3 (S.baseStart b + 1) (S.blockAux b) (S.repLocalDir b θ t r)⟫ := by
          apply Finset.sum_pos
          · intro r _
            have hlp : 0 < S.repLocalLen b θ t r := by
              have hpos := S.len_pos hθ0 hθ16 ht ⟨b, ⟨r.val + 1, by have := r.isLt; omega⟩⟩
              unfold len at hpos; dsimp only at hpos
              simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, show r.val + 1 ≤ S.repCount b by omega,
                ↓reduceDIte, Nat.add_sub_cancel] at hpos; exact hpos
            rw [real_inner_smul_right, neg_pos]
            apply mul_neg_of_pos_of_neg hlp
            -- `⟪uBase s - vel(b,1), vel(b, r+1)⟫ = cos(2β) - 1 + O(θ) < 0`!
            have hvel_r : S.lift3 (S.baseStart b + 1) (S.blockAux b) (S.repLocalDir b θ t r) =
                S.vel θ t ⟨b, ⟨r.val + 1, by have := r.isLt; omega⟩⟩ := by
              unfold vel; dsimp only
              simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, show r.val + 1 ≤ S.repCount b by omega,
                ↓reduceDIte, Nat.add_sub_cancel]
            rw [hwn_eq, hvel_r]
            have hv1_a : ‖S.vel θ t ⟨b, ⟨1, hk⟩⟩ - S.uBase (S.baseStart b + 1)‖ ≤ 4 * θ := by
              have h := S.vel_approx hθ0 hθ16 ht ⟨b, ⟨1, hk⟩⟩
              unfold edgeSide at h; dsimp only at h
              simp only [one_ne_zero, show 1 ≤ S.repCount b by omega, ↓reduceIte] at h; exact h
            have hvr_a : ‖S.vel θ t ⟨b, ⟨r.val + 1, by have := r.isLt; omega⟩⟩ - S.uBase (S.baseStart b + 1)‖ ≤ 4 * θ := by
              have h := S.vel_approx hθ0 hθ16 ht ⟨b, ⟨r.val + 1, by have := r.isLt; omega⟩⟩
              unfold edgeSide at h; dsimp only at h
              simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, show r.val + 1 ≤ S.repCount b by omega,
                ↓reduceIte] at h; exact h
            have hdot0 : ⟪S.uBase (S.baseStart b) - S.uBase (S.baseStart b + 1), S.uBase (S.baseStart b + 1)⟫ =
                Real.cos (2 * S.β) - 1 := by
              rw [inner_sub_left, S.uBase_inner, (S.uBase_ortho _).1]
              congr 1; rw [← Real.cos_neg]; congr 1; push_cast; ring
            have herr1 : |⟪S.uBase (S.baseStart b) - S.vel θ t ⟨b, ⟨1, hk⟩⟩,
                S.vel θ t ⟨b, ⟨r.val + 1, by have := r.isLt; omega⟩⟩ - S.uBase (S.baseStart b + 1)⟫| ≤ 8 * θ := by
              calc _ ≤ ‖S.uBase (S.baseStart b) - S.vel θ t ⟨b, ⟨1, hk⟩⟩‖ *
                  ‖S.vel θ t ⟨b, ⟨r.val + 1, by have := r.isLt; omega⟩⟩ - S.uBase (S.baseStart b + 1)‖ :=
                    abs_real_inner_le_norm _ _
              _ ≤ 2 * (4 * θ) := mul_le_mul
                  (by calc _ ≤ ‖S.uBase (S.baseStart b)‖ + ‖S.vel θ t ⟨b, ⟨1, hk⟩⟩‖ := norm_sub_le _ _
                      _ = 2 := by rw [S.uBase_norm, S.vel_unit hθ0 hθ16 ht]; norm_num)
                  hvr_a (norm_nonneg _) (by norm_num)
              _ = 8 * θ := by ring
            have herr2 : |⟪S.uBase (S.baseStart b + 1) - S.vel θ t ⟨b, ⟨1, hk⟩⟩, S.uBase (S.baseStart b + 1)⟫| ≤ 4 * θ := by
              calc _ ≤ ‖S.uBase (S.baseStart b + 1) - S.vel θ t ⟨b, ⟨1, hk⟩⟩‖ * ‖S.uBase (S.baseStart b + 1)‖ :=
                    abs_real_inner_le_norm _ _
              _ ≤ (4 * θ) * 1 := by rw [norm_sub_rev, S.uBase_norm]; exact mul_le_mul_of_nonneg_right hv1_a zero_le_one
              _ = 4 * θ := mul_one _
            have hsp : ⟪S.uBase (S.baseStart b) - S.vel θ t ⟨b, ⟨1, hk⟩⟩,
                S.vel θ t ⟨b, ⟨r.val + 1, by have := r.isLt; omega⟩⟩⟫ =
                ⟪S.uBase (S.baseStart b) - S.uBase (S.baseStart b + 1), S.uBase (S.baseStart b + 1)⟫ +
                ⟪S.uBase (S.baseStart b + 1) - S.vel θ t ⟨b, ⟨1, hk⟩⟩, S.uBase (S.baseStart b + 1)⟫ +
                ⟪S.uBase (S.baseStart b) - S.vel θ t ⟨b, ⟨1, hk⟩⟩,
                  S.vel θ t ⟨b, ⟨r.val + 1, by have := r.isLt; omega⟩⟩ - S.uBase (S.baseStart b + 1)⟫ := by
              simp only [inner_sub_left, inner_sub_right]; ring
            rw [hsp, hdot0]; linarith [(abs_le.mp herr1).2, (abs_le.mp herr2).2]
          · refine ⟨⟨0, by omega⟩, ?_⟩; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
        rw [Finset.sum_neg_distrib, neg_pos] at hneg_sum; exact hneg_sum
      · -- `a₂` is NOT an internal replacement vertex on chain `b`: use `h_near_wSw_neg` at `j = baseStart b + 1`!
        have hs1_lt : S.baseStart b + 1 < S.N := by have := S.baseStart_lt_N b; omega
        have hn_err : ‖S.wallNormal θ t ⟨b, ⟨1, hk⟩⟩ - (2 * S.bVal) • (-S.wSw (S.baseStart b + 1))‖ ≤ 4 * θ := by
          rw [hwn_eq, ← hsw_diff]
          have hper : S.uBase (S.baseStart b + 1 + S.N - 1) = S.uBase (S.baseStart b) := by
            rw [← S.uBase_periodic (S.baseStart b + 1 + S.N - 1),
              show S.baseStart b + 1 + S.N - 1 = S.baseStart b + S.N by omega, Nat.add_mod_right, S.uBase_periodic]
          rw [hper, show S.uBase (S.baseStart b) - S.vel θ t ⟨b, ⟨1, hk⟩⟩ -
              (S.uBase (S.baseStart b) - S.uBase (S.baseStart b + 1)) =
              -(S.vel θ t ⟨b, ⟨1, hk⟩⟩ - S.uBase (S.baseStart b + 1)) by abel, norm_neg]
          have h := S.vel_approx hθ0 hθ16 ht ⟨b, ⟨1, hk⟩⟩
          unfold edgeSide at h; dsimp only at h
          simp only [one_ne_zero, show 1 ≤ S.repCount b by omega, ↓reduceIte] at h; exact h
        apply h_near_wSw_neg ⟨b, ⟨1, hk⟩⟩ (S.baseStart b + 1) (S.pt θ t a₂) hpt1 hn_err
          (S.pt_norm_le hθ0 hθ16 ht a₂)
        have hle := h_wSw_pt_le (S.baseStart b + 1) hs1_lt a₂ ⟨?_, ?_, ?_⟩
        · linarith [min_le_left γ_v S.RVal]
        · intro _; exact (S.baseStart_ne_rep_verts a₂.1 b).1
        · intro h1' hle'
          have hbb' : a₂.1 ≠ b := by
            intro heq; apply hin; refine ⟨heq, ?_, by rw [← heq]; exact hle'⟩
            have hne1 : a₂.2.val ≠ 1 := fun h1 => hne (by rcases a₂ with ⟨b', ⟨k', hk'⟩⟩; dsimp at heq h1; subst heq h1; rfl)
            omega
          have hlt2 : S.baseStart a₂.1 + 2 < S.N := by have := S.baseStart_lt_N a₂.1; have := S.baseSides_ge3 a₂.1; omega
          rw [Nat.mod_eq_of_lt hlt2]
          exact ⟨S.block_side_disjoint hbb' (by omega) (by have := S.baseSides_ge3 a₂.1; omega) (by omega) (by omega),
            S.block_side_disjoint hbb' (by omega) (by have := S.baseSides_ge3 a₂.1; omega) (by omega) (by omega)⟩
        · intro hgt'
          by_cases hbb' : a₂.1 = b
          · subst hbb'; omega
          · have hce' : S.countEdge a₂.1 = S.repCount a₂.1 + S.baseSides a₂.1 - 1 := rfl
            exact S.block_side_disjoint hbb' (by omega) (by have := a₂.2.isLt; omega) (by omega) (by omega)
    · by_cases hkr : k ≤ S.repCount b
      · -- Internal replacement vertex `2 ≤ k ≤ repCount b`!
        by_cases hin : a₂.1 = b ∧ 1 ≤ a₂.2.val ∧ a₂.2.val ≤ S.repCount b + 1
        · rcases a₂ with ⟨b', ⟨j, hj⟩⟩
          obtain ⟨hb', hj1, hjr1⟩ := hin
          dsimp only at hb' hj1 hjr1; subst b'
          have hne_jk : j ≠ k := fun h => hne (by subst h; rfl)
          exact S.same_chain_support hθ0 hθ16 ht b k j (by omega) hkr hj1 hjr1 hne_jk
        · have hoff : a₂.1 ≠ b ∨ a₂.2.val = 0 ∨ S.repCount b + 1 < a₂.2.val := by
            by_cases hbb : a₂.1 = b
            · right; by_cases h0' : a₂.2.val = 0
              · exact Or.inl h0'
              · right; by_contra hle'; apply hin; exact ⟨hbb, by omega, by omega⟩
            · exact Or.inl hbb
          have haux_e0 : ⟪S.e0, S.blockAux b⟫ = 0 := by
            unfold blockAux; cases S.blockKind b <;> try simp
            · rw [real_inner_comm]; exact (S.extraAxis_ortho _ _).2.1
            · rw [real_inner_comm]; exact (S.extraAxis_ortho _ _).2.1
          have haux_e1 : ⟪S.e1, S.blockAux b⟫ = 0 := by
            unfold blockAux; cases S.blockKind b <;> try simp
            · rw [real_inner_comm]; exact (S.extraAxis_ortho _ _).2.2
            · rw [real_inner_comm]; exact (S.extraAxis_ortho _ _).2.2
          exact h_internal_off_neg b k (by omega) hkr (S.pt θ t a₂)
            (S.pt_norm_le hθ0 hθ16 ht a₂)
            (S.pt_perp_plane_bound hθ0 hθ16 ht a₂ (S.blockAux b) haux_e0 haux_e1 (S.blockAux_norm_le_one b))
            (by linarith [h_Ju_pt_le b a₂ hoff, min_le_left γ_s (S.RVal * S.cVal)])
      · by_cases hkr1 : k = S.repCount b + 1
        · -- End of replacement chain `k = repCount b + 1`: `pt = PBase (s + 2)`!
          subst hkr1
          have hstep_symm : S.step.symm ⟨b, ⟨S.repCount b + 1, hk⟩⟩ = ⟨b, ⟨S.repCount b, by omega⟩⟩ := by
            apply S.step.injective; rw [Equiv.apply_symm_apply]; unfold step
            have h := Blocks.step_inside S.countEdge_pos S.nextBlock ⟨b, ⟨S.repCount b, by omega⟩⟩ (by dsimp only; omega)
            exact h.symm
          have hwn_eq : S.wallNormal θ t ⟨b, ⟨S.repCount b + 1, hk⟩⟩ =
              S.vel θ t ⟨b, ⟨S.repCount b, by omega⟩⟩ - S.uBase (S.baseStart b + 2) := by
            unfold wallNormal; rw [hstep_symm]
            congr 1; unfold vel; dsimp only
            simp only [show S.repCount b + 1 ≠ 0 by omega, show ¬ S.repCount b + 1 ≤ S.repCount b by omega, ↓reduceDIte]
            congr 1; omega
          have hpt2 : S.pt θ t ⟨b, ⟨S.repCount b + 1, hk⟩⟩ = S.PBase (S.baseStart b + 2) := by
            unfold pt; dsimp only
            simp only [show S.repCount b + 1 ≠ 0 by omega, show ¬ S.repCount b + 1 ≤ S.repCount b by omega, ↓reduceDIte]
            congr 1; omega
          by_cases hin : a₂.1 = b ∧ 1 ≤ a₂.2.val ∧ a₂.2.val ≤ S.repCount b
          · -- `a₂` is in the replacement chain of block `b`: `pt a₂ - PBase(s+2) = -∑_{r ≥ j-1} L_r • lift3 w_r`!
            rcases a₂ with ⟨b', ⟨j, hj⟩⟩
            obtain ⟨hb', hj1, hjr⟩ := hin
            dsimp only at hb' hj1 hjr; subst b'
            have hptj : S.pt θ t ⟨b, ⟨j, hj⟩⟩ = S.PBase (S.baseStart b + 1) +
                ∑ r ∈ Finset.univ.filter (fun r : Fin (S.repCount b) => r.val < j - 1),
                  S.repLocalLen b θ t r • S.lift3 (S.baseStart b + 1) (S.blockAux b) (S.repLocalDir b θ t r) := by
              unfold pt; dsimp only; simp only [show j ≠ 0 by omega, hjr, ↓reduceDIte]
            have hpt2' : S.PBase (S.baseStart b + 2) = S.PBase (S.baseStart b + 1) +
                ∑ r : Fin (S.repCount b),
                  S.repLocalLen b θ t r • S.lift3 (S.baseStart b + 1) (S.blockAux b) (S.repLocalDir b θ t r) := by
              rw [S.rep_sum_disp b hθ0 hθ16 ht]
              have hst := S.PBase_step (S.baseStart b + 1)
              rw [show S.baseStart b + 1 + 1 = S.baseStart b + 2 by omega] at hst
              rw [← hst]; abel
            let F1 := Finset.univ.filter (fun r : Fin (S.repCount b) => r.val < j - 1)
            have hdiff : S.pt θ t ⟨b, ⟨j, hj⟩⟩ - S.pt θ t ⟨b, ⟨S.repCount b + 1, hk⟩⟩ =
                -(∑ r ∈ Finset.univ \ F1,
                  S.repLocalLen b θ t r • S.lift3 (S.baseStart b + 1) (S.blockAux b) (S.repLocalDir b θ t r)) := by
              rw [hptj, hpt2, hpt2', add_sub_add_left_eq_sub, ← Finset.sum_sdiff (Finset.subset_univ F1)]; abel
            rw [hdiff, inner_neg_right, neg_lt_zero, inner_sum]
            apply Finset.sum_pos
            · intro r _
              have hlp : 0 < S.repLocalLen b θ t r := by
                have hpos := S.len_pos hθ0 hθ16 ht ⟨b, ⟨r.val + 1, by have := r.isLt; omega⟩⟩
                unfold len at hpos; dsimp only at hpos
                simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, show r.val + 1 ≤ S.repCount b by omega,
                  ↓reduceDIte, Nat.add_sub_cancel] at hpos; exact hpos
              rw [real_inner_smul_right]
              apply mul_pos hlp
              have hvel_r : S.lift3 (S.baseStart b + 1) (S.blockAux b) (S.repLocalDir b θ t r) =
                  S.vel θ t ⟨b, ⟨r.val + 1, by have := r.isLt; omega⟩⟩ := by
                unfold vel; dsimp only
                simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, show r.val + 1 ≤ S.repCount b by omega,
                  ↓reduceDIte, Nat.add_sub_cancel]
              rw [hwn_eq, hvel_r]
              have hvl_a : ‖S.vel θ t ⟨b, ⟨S.repCount b, by omega⟩⟩ - S.uBase (S.baseStart b + 1)‖ ≤ 4 * θ := by
                have h := S.vel_approx hθ0 hθ16 ht ⟨b, ⟨S.repCount b, by omega⟩⟩
                unfold edgeSide at h; dsimp only at h
                simp only [show S.repCount b ≠ 0 by omega, le_rfl, ↓reduceIte] at h; exact h
              have hvr_a : ‖S.vel θ t ⟨b, ⟨r.val + 1, by have := r.isLt; omega⟩⟩ - S.uBase (S.baseStart b + 1)‖ ≤ 4 * θ := by
                have h := S.vel_approx hθ0 hθ16 ht ⟨b, ⟨r.val + 1, by have := r.isLt; omega⟩⟩
                unfold edgeSide at h; dsimp only at h
                simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, show r.val + 1 ≤ S.repCount b by omega,
                  ↓reduceIte] at h; exact h
              have hdot0 : ⟪S.uBase (S.baseStart b + 1) - S.uBase (S.baseStart b + 2), S.uBase (S.baseStart b + 1)⟫ =
                  1 - Real.cos (2 * S.β) := by
                rw [inner_sub_left, (S.uBase_ortho _).1, S.uBase_inner]
                congr 1; congr 1; push_cast; ring
              have herr1 : |⟪S.vel θ t ⟨b, ⟨S.repCount b, by omega⟩⟩ - S.uBase (S.baseStart b + 2),
                  S.vel θ t ⟨b, ⟨r.val + 1, by have := r.isLt; omega⟩⟩ - S.uBase (S.baseStart b + 1)⟫| ≤ 8 * θ := by
                calc _ ≤ ‖S.vel θ t ⟨b, ⟨S.repCount b, by omega⟩⟩ - S.uBase (S.baseStart b + 2)‖ *
                    ‖S.vel θ t ⟨b, ⟨r.val + 1, by have := r.isLt; omega⟩⟩ - S.uBase (S.baseStart b + 1)‖ :=
                      abs_real_inner_le_norm _ _
                _ ≤ 2 * (4 * θ) := mul_le_mul
                    (by calc _ ≤ ‖S.vel θ t ⟨b, ⟨S.repCount b, by omega⟩⟩‖ + ‖S.uBase (S.baseStart b + 2)‖ := norm_sub_le _ _
                        _ = 2 := by rw [S.vel_unit hθ0 hθ16 ht, S.uBase_norm]; norm_num)
                    hvr_a (norm_nonneg _) (by norm_num)
                _ = 8 * θ := by ring
              have herr2 : |⟪S.vel θ t ⟨b, ⟨S.repCount b, by omega⟩⟩ - S.uBase (S.baseStart b + 1),
                  S.uBase (S.baseStart b + 1)⟫| ≤ 4 * θ := by
                calc _ ≤ ‖S.vel θ t ⟨b, ⟨S.repCount b, by omega⟩⟩ - S.uBase (S.baseStart b + 1)‖ * ‖S.uBase (S.baseStart b + 1)‖ :=
                      abs_real_inner_le_norm _ _
                _ ≤ (4 * θ) * 1 := by rw [S.uBase_norm]; exact mul_le_mul_of_nonneg_right hvl_a zero_le_one
                _ = 4 * θ := mul_one _
              have hsp : ⟪S.vel θ t ⟨b, ⟨S.repCount b, by omega⟩⟩ - S.uBase (S.baseStart b + 2),
                  S.vel θ t ⟨b, ⟨r.val + 1, by have := r.isLt; omega⟩⟩⟫ =
                  ⟪S.uBase (S.baseStart b + 1) - S.uBase (S.baseStart b + 2), S.uBase (S.baseStart b + 1)⟫ +
                  ⟪S.vel θ t ⟨b, ⟨S.repCount b, by omega⟩⟩ - S.uBase (S.baseStart b + 1), S.uBase (S.baseStart b + 1)⟫ +
                  ⟪S.vel θ t ⟨b, ⟨S.repCount b, by omega⟩⟩ - S.uBase (S.baseStart b + 2),
                    S.vel θ t ⟨b, ⟨r.val + 1, by have := r.isLt; omega⟩⟩ - S.uBase (S.baseStart b + 1)⟫ := by
                simp only [inner_sub_left, inner_sub_right]; ring
              rw [hsp, hdot0]; linarith [(abs_le.mp herr1).1, (abs_le.mp herr2).1]
            · refine ⟨⟨j - 1, by omega⟩, ?_⟩
              simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, F1, Finset.mem_filter]; omega
          · -- Off chain `b`: use `h_near_wSw_neg` at `j = baseStart b + 2`!
            have hs2_lt : S.baseStart b + 2 < S.N := by have := S.baseStart_lt_N b; omega
            have hn_err : ‖S.wallNormal θ t ⟨b, ⟨S.repCount b + 1, hk⟩⟩ -
                (2 * S.bVal) • (-S.wSw (S.baseStart b + 2))‖ ≤ 4 * θ := by
              rw [hwn_eq, ← hsw_diff]
              have hper : S.uBase (S.baseStart b + 2 + S.N - 1) = S.uBase (S.baseStart b + 1) := by
                rw [← S.uBase_periodic (S.baseStart b + 2 + S.N - 1),
                  show S.baseStart b + 2 + S.N - 1 = (S.baseStart b + 1) + S.N by omega, Nat.add_mod_right, S.uBase_periodic]
              rw [hper, show S.vel θ t ⟨b, ⟨S.repCount b, by omega⟩⟩ - S.uBase (S.baseStart b + 2) -
                  (S.uBase (S.baseStart b + 1) - S.uBase (S.baseStart b + 2)) =
                  S.vel θ t ⟨b, ⟨S.repCount b, by omega⟩⟩ - S.uBase (S.baseStart b + 1) by abel]
              have h := S.vel_approx hθ0 hθ16 ht ⟨b, ⟨S.repCount b, by omega⟩⟩
              unfold edgeSide at h; dsimp only at h
              simp only [show S.repCount b ≠ 0 by omega, le_rfl, ↓reduceIte] at h; exact h
            apply h_near_wSw_neg ⟨b, ⟨S.repCount b + 1, hk⟩⟩ (S.baseStart b + 2) (S.pt θ t a₂) hpt2 hn_err
              (S.pt_norm_le hθ0 hθ16 ht a₂)
            have hle := h_wSw_pt_le (S.baseStart b + 2) hs2_lt a₂ ⟨?_, ?_, ?_⟩
            · linarith [min_le_left γ_v S.RVal]
            · intro _
              have h := (S.baseStart_ne_rep_verts a₂.1 b).2
              rw [Nat.mod_eq_of_lt hs2_lt] at h; exact h
            · intro h1' hle'
              have hbb' : a₂.1 ≠ b := fun heq => hin ⟨heq, h1', by rw [← heq]; exact hle'⟩
              have hlt2' : S.baseStart a₂.1 + 2 < S.N := by have := S.baseStart_lt_N a₂.1; have := S.baseSides_ge3 a₂.1; omega
              rw [Nat.mod_eq_of_lt hlt2']
              exact ⟨S.block_side_disjoint hbb' (by omega) (by have := S.baseSides_ge3 a₂.1; omega) (by omega) (by omega),
                S.block_side_disjoint hbb' (by omega) (by have := S.baseSides_ge3 a₂.1; omega) (by omega) (by omega)⟩
            · intro hgt'
              by_cases hbb' : a₂.1 = b
              · have hne' : a₂.2.val ≠ S.repCount b + 1 := fun h1 =>
                  hne (by rcases a₂ with ⟨b', ⟨k', hk'⟩⟩; dsimp at hbb' h1; subst hbb' h1; rfl)
                subst hbb'; omega
              · have hce' : S.countEdge a₂.1 = S.repCount a₂.1 + S.baseSides a₂.1 - 1 := rfl
                exact S.block_side_disjoint hbb' (by omega) (by have := a₂.2.isLt; omega) (by omega) (by omega)
        · -- Unreplaced base tail vertex `k = repCount b + 2` (only when `baseSides b = 4`)!
          have hbs4 : S.baseSides b = 4 := by have := S.baseSides_le4 b; omega
          have hkeq : k = S.repCount b + 2 := by omega
          subst hkeq
          have hstep_symm : S.step.symm ⟨b, ⟨S.repCount b + 2, hk⟩⟩ = ⟨b, ⟨S.repCount b + 1, by omega⟩⟩ := by
            apply S.step.injective; rw [Equiv.apply_symm_apply]; unfold step
            have h := Blocks.step_inside S.countEdge_pos S.nextBlock ⟨b, ⟨S.repCount b + 1, by omega⟩⟩ (by dsimp only; omega)
            exact h.symm
          have hwn : S.wallNormal θ t ⟨b, ⟨S.repCount b + 2, hk⟩⟩ = (2 * S.bVal) • (-S.wSw (S.baseStart b + 3)) := by
            unfold wallNormal; rw [hstep_symm]; unfold vel; dsimp only
            simp only [show S.repCount b + 1 ≠ 0 by omega, show ¬ S.repCount b + 1 ≤ S.repCount b by omega,
              show S.repCount b + 2 ≠ 0 by omega, show ¬ S.repCount b + 2 ≤ S.repCount b by omega, ↓reduceDIte]
            rw [show S.baseStart b + 1 + (S.repCount b + 1 - S.repCount b) = S.baseStart b + 2 by omega,
              show S.baseStart b + 1 + (S.repCount b + 2 - S.repCount b) = S.baseStart b + 3 by omega,
              ← hsw_diff]
            congr 1
            rw [← S.uBase_periodic (S.baseStart b + 3 + S.N - 1),
              show S.baseStart b + 3 + S.N - 1 = (S.baseStart b + 2) + S.N by omega, Nat.add_mod_right, S.uBase_periodic]
          have hpt3 : S.pt θ t ⟨b, ⟨S.repCount b + 2, hk⟩⟩ = S.PBase (S.baseStart b + 3) := by
            unfold pt; dsimp only
            simp only [show S.repCount b + 2 ≠ 0 by omega, show ¬ S.repCount b + 2 ≤ S.repCount b by omega, ↓reduceDIte]
            congr 1; omega
          have hs3_lt : S.baseStart b + 3 < S.N := by have := S.baseStart_lt_N b; omega
          apply h_near_wSw_neg ⟨b, ⟨S.repCount b + 2, hk⟩⟩ (S.baseStart b + 3) (S.pt θ t a₂) hpt3
            (by rw [hwn, sub_self, norm_zero]; linarith) (S.pt_norm_le hθ0 hθ16 ht a₂)
          have hle := h_wSw_pt_le (S.baseStart b + 3) hs3_lt a₂ ⟨?_, ?_, ?_⟩
          · linarith [min_le_left γ_v S.RVal]
          · intro _
            by_cases hbb' : a₂.1 = b
            · subst hbb'; omega
            · exact S.block_side_disjoint hbb' le_rfl (by have := S.baseSides_ge3 a₂.1; omega) (by omega) (by omega)
          · intro _ _
            have h := S.baseTail_ne_rep_verts b a₂.1 hbs4
            exact ⟨h.1.symm, h.2.symm⟩
          · intro hgt'
            by_cases hbb' : a₂.1 = b
            · have hne' : a₂.2.val ≠ S.repCount b + 2 := fun h1 =>
                hne (by rcases a₂ with ⟨b', ⟨k', hk'⟩⟩; dsimp at hbb' h1; subst hbb' h1; rfl)
              subst hbb'; omega
            · have hce' : S.countEdge a₂.1 = S.repCount a₂.1 + S.baseSides a₂.1 - 1 := rfl
              exact S.block_side_disjoint hbb' (by omega) (by have := a₂.2.isLt; omega) (by omega) (by omega)

/-- **Master Geometry Package for Small `θ > 0`**:
For all sufficiently small `θ > 0`, there exists an exact exchange parameter `t ∈ [-2/5, -1/5]`
giving:
1. `0 < θ ≤ 1/16`, `2 * θ < S.β`, `|t| ≤ 1/2`,
2. Exact frame closure across ALL `2ν` switches (`frame_last`),
3. Strict convex support at EVERY vertex (`∀ a ≠ a', ⟪wallNormal a, pt a' - pt a⟫ < 0`),
4. Origin strictly interior (`∀ a, ⟪wallNormal a, 0 - pt a⟫ < 0`),
5. Distinct velocities modulo sign (`Caps.Axes (S.vel θ t)`). -/
theorem exists_good_params :
    ∃ θ₀ > 0, ∀ θ ∈ Ioo (0 : ℝ) θ₀, ∃ t ∈ Icc (-(2 / 5 : ℝ)) (-(1 / 5 : ℝ)),
      θ ≤ 1 / 16 ∧ 2 * θ < S.β ∧ |t| ≤ 1 / 2 ∧
      exMap θ t (Jv0 θ) = e3 ∧ exMap θ t e3 = Jv3 θ ∧
      (∀ a₁ a₂ : S.Edge, a₁ ≠ a₂ → ⟪S.wallNormal θ t a₁, S.pt θ t a₂ - S.pt θ t a₁⟫ < 0) ∧
      (∀ a : S.Edge, ⟪S.wallNormal θ t a, 0 - S.pt θ t a⟫ < 0) ∧
      Caps.Axes (S.vel θ t) := by
  obtain ⟨θ_ex, hθ_ex_pos, _, hex⟩ := exists_exact_exchange
  obtain ⟨γ_v, hγv_pos, hγv⟩ := S.base_vertex_support_gap
  obtain ⟨γ_s, hγs_pos, hγs⟩ := S.base_side_support_gap
  have h1c_pos : 0 < 1 - S.cVal := by
    unfold cVal
    have hlt : Real.cos S.β < 1 :=
      (Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨S.β_pos.le, by linarith [S.β_le, Real.pi_pos]⟩ S.β_pos).trans_eq Real.cos_zero
    linarith
  have h1c2_pos : 0 < 1 - Real.cos (2 * S.β) := by
    have hlt : Real.cos (2 * S.β) < 1 :=
      (Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨by linarith [S.β_pos], by linarith [S.β_le, Real.pi_pos]⟩
        (by linarith [S.β_pos])).trans_eq Real.cos_zero
    linarith
  let M : ℝ := ((2 * S.h + 5 : ℕ) : ℝ)
  have hMpos : 0 < M := by positivity
  -- Choose `θ₀ > 0` small enough for every explicit linear margin!
  let θ₁ := min θ_ex (min (1 / 16) (S.β / 4))
  let θ₂ := min (S.bVal * γ_v / (8 * S.RVal + 32)) (S.bVal * S.RVal / (8 * S.RVal + 32))
  let θ₃ := min (γ_s / (8 * M * (8 * S.RVal + 24))) ((S.RVal * S.cVal) / (8 * M * (8 * S.RVal + 24)))
  let θ₄ := min ((1 - S.cVal) / 16) ((1 - Real.cos (2 * S.β)) / 16)
  let θ₅ := min (γ_s / 24) (S.RVal * S.cVal / 24)
  let θ₀ := min θ₁ (min θ₂ (min θ₃ (min θ₄ θ₅)))
  have hθ₀_pos : 0 < θ₀ := by
    have hb := S.bVal_pos; have hR := S.RVal_pos; have hc := S.cVal_pos; have hβ := S.β_pos
    exact lt_min (lt_min hθ_ex_pos (lt_min (by norm_num) (by positivity)))
      (lt_min (lt_min (by positivity) (by positivity))
        (lt_min (lt_min (by positivity) (by positivity))
          (lt_min (lt_min (by positivity) (by positivity)) (lt_min (by positivity) (by positivity)))))
  refine ⟨θ₀, hθ₀_pos, fun θ hθ => ?_⟩
  have hθ0 : 0 < θ := hθ.1
  have hθ_lt : θ < θ₀ := hθ.2
  have hθ_ex : θ < θ_ex := lt_of_lt_of_le hθ_lt (le_trans (min_le_left _ _) (min_le_left _ _))
  have hθ16 : θ ≤ 1 / 16 := (lt_of_lt_of_le hθ_lt (le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))).le
  have hθβ : 2 * θ < S.β := by
    have : θ < S.β / 4 := lt_of_lt_of_le hθ_lt (le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (min_le_right _ _)))
    linarith
  have hθ_v1 : θ < S.bVal * γ_v / (8 * S.RVal + 32) :=
    lt_of_lt_of_le hθ_lt (le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (min_le_left _ _)))
  have hθ_v2 : θ < S.bVal * S.RVal / (8 * S.RVal + 32) :=
    lt_of_lt_of_le hθ_lt (le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (min_le_right _ _)))
  have hθ_s1 : θ < γ_s / (8 * M * (8 * S.RVal + 24)) :=
    lt_of_lt_of_le hθ_lt (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (min_le_left _ _))))
  have hθ_s2 : θ < S.RVal * S.cVal / (8 * M * (8 * S.RVal + 24)) :=
    lt_of_lt_of_le hθ_lt (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (min_le_right _ _))))
  have hθ_c1 : θ < (1 - S.cVal) / 16 :=
    lt_of_lt_of_le hθ_lt (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (min_le_left _ _)))))
  have hθ_c2 : θ < (1 - Real.cos (2 * S.β)) / 16 :=
    lt_of_lt_of_le hθ_lt (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (min_le_right _ _)))))
  have hθ_g1 : θ < γ_s / 24 :=
    lt_of_lt_of_le hθ_lt (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))))
  have hθ_g2 : θ < S.RVal * S.cVal / 24 :=
    lt_of_lt_of_le hθ_lt (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _)))))
  obtain ⟨t, ht_mem, _, hexJ, hexE⟩ := hex θ ⟨hθ0, hθ_ex⟩
  have ht : |t| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [ht_mem.1], by linarith [ht_mem.2]⟩
  exact ⟨t, ht_mem, hθ16, hθβ, ht, hexJ, hexE,
    S.good_strict_support hθ0 hθ16 ht hγv_pos hγv hγs_pos hγs hθ_v1 hθ_v2 hθ_s1 hθ_s2 hθ_c2 hθ_g1 hθ_g2,
    S.good_origin_interior hθ0 hθ16 ht hγv_pos hγs_pos hθ_v1 hθ_v2 hθ_s1 hθ_s2 hθ_g1 hθ_g2,
    S.good_vel_axes hθ0 hθ16 ht hθ_c1⟩

end Spec
end MinkowskiBilliard.V4.LinearTail
