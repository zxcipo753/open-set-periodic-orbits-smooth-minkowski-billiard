module

public import MinkowskiBilliardLean.V3.ConvexStages

/-! Full proof of `V3.Theorem1` (Smooth Minkowski Billiards `v3.0.0`, Theorem 1):
    For every dimension `d ≥ 2`, there exists a sequence of smooth strictly convex
    Minkowski norms `F_n` converging in `C^∞(S^{d-1})` to the Euclidean norm, together
    with smooth convex tables `Ω_n` (simply connected when `d = 2`), each admitting an
    open `2(d - 1)`-dimensional family of periodic billiard orbits. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff
namespace MinkowskiBilliard.V3

open Real Circular Caps Assembly

section Helpers

variable {m : ℕ}

private theorem critical_radial_sub_one : Critical (fun u : U m => radial u - 1) where
  zero := by simp
  smooth := (radial_near (m := m)).mono fun _ hu => hu.1.sub contDiffAt_const
  deriv := by
    have hd : HasFDerivAt (fun u : U m => radial u - 1) (fderiv ℝ (radial (m := m)) 0) 0 := by
      simpa using ((radial_near (m := m)).self_of_nhds.1.differentiableAt (by simp)).hasFDerivAt.sub_const 1
    rw [hd.fderiv, fderiv_radial_zero]

private theorem critical_comp_regular {f : U m → ℝ} {g : U m → U m}
    (hf : Critical f) (hg : Regular g) : Critical (f ∘ g) where
  zero := by simp [hg.zero, hf.zero]
  smooth := by
    filter_upwards [hg.smooth, hg.limit.eventually hf.smooth] with u hgu hfu
    exact hfu.comp u hgu
  deriv := by
    have h1 : DifferentiableAt ℝ f (g 0) := by
      rw [hg.zero]; exact hf.smooth.self_of_nhds.differentiableAt (by simp)
    have h2 : DifferentiableAt ℝ g 0 := hg.diff
    rw [fderiv_comp _ h1 h2, hg.zero, hf.deriv, ContinuousLinearMap.zero_comp]

private theorem critical_inner_immersed {q n : U m → E m}
    (hs : ∀ᶠ u in 𝓝 0, ContDiffAt ℝ ∞ q u) (himm : Immersed q n) :
    Critical (fun u => inner ℝ (n 0) (q u) - inner ℝ (n 0) (q 0)) where
  zero := sub_self _
  smooth := hs.mono fun u hu => ((innerSL ℝ (n 0)).contDiff.contDiffAt.comp u hu).sub contDiffAt_const
  deriv := by
    have hq : DifferentiableAt ℝ q 0 := hs.self_of_nhds.differentiableAt (by simp)
    have hd : HasFDerivAt (fun u => inner ℝ (n 0) (q u) - inner ℝ (n 0) (q 0))
        ((innerSL ℝ (n 0)).comp (fderiv ℝ q 0)) 0 := by
      simpa using ((innerSL ℝ (n 0)).hasFDerivAt.comp 0 hq.hasFDerivAt).sub_const (inner ℝ (n 0) (q 0))
    rw [hd.fderiv]
    ext a
    simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply, zero_apply]
    have hh := (himm.near.self_of_nhds.2 (n 0)).mpr ⟨1, by rw [one_smul]⟩ a
    rw [form_deriv hq, innerSL_apply_apply, real_inner_comm] at hh
    exact hh

private theorem critical_finset_sum {ι : Type*} (s : Finset ι) (c : ι → ℝ) (f : ι → U m → ℝ)
    (hf : ∀ i ∈ s, Critical (f i)) :
    Critical (fun u => ∑ i ∈ s, c i * f i u) where
  zero := Finset.sum_eq_zero fun i hi => by rw [(hf i hi).zero, mul_zero]
  smooth := by
    have hall : ∀ᶠ u in 𝓝 (0 : U m), ∀ i ∈ s, ContDiffAt ℝ ∞ (f i) u := by
      classical
      induction s using Finset.induction_on with
      | empty => exact Eventually.of_forall fun _ _ h => (Finset.notMem_empty _ h).elim
      | insert a t _ ih =>
        have ha : ∀ᶠ u in 𝓝 (0 : U m), ContDiffAt ℝ ∞ (f a) u := (hf a (Finset.mem_insert_self _ _)).smooth
        have ht : ∀ᶠ u in 𝓝 (0 : U m), ∀ i ∈ t, ContDiffAt ℝ ∞ (f i) u :=
          ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
        filter_upwards [ha, ht] with u hua hut i hi
        rcases Finset.mem_insert.mp hi with rfl | hit
        · exact hua
        · exact hut i hit
    filter_upwards [hall] with u hu
    exact ContDiffAt.sum fun i hi => contDiffAt_const.mul (hu i hi)
  deriv := by
    have hterm (i : ι) (hi : i ∈ s) : HasFDerivAt (fun u => c i * f i u) (0 : U m →L[ℝ] ℝ) 0 := by
      have hd := ((hf i hi).smooth.self_of_nhds.differentiableAt (by simp)).hasFDerivAt.const_mul (c i)
      rw [(hf i hi).deriv, smul_zero] at hd
      exact hd
    simpa only [Finset.sum_const_zero] using (HasFDerivAt.fun_sum (u := s) hterm).fderiv

private theorem changePatch_smooth [NeZero m] (pg : PerturbedGrid (gridOf m))
    {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < π / 2) (i : Fin m) (b : Bool) (c : Fin 6) {p : Control}
    (hmult : ∀ᶠ u in 𝓝 (0 : U m), ContDiffAt ℝ ∞ (swMult (m := m) β hβ0 hβ1 i b (changeMove c) p) u) :
    ∀ᶠ u in 𝓝 (0 : U m), ContDiffAt ℝ ∞ (changePatch pg β hβ0 hβ1 i b c p) u := by
  have hψ : ∀ᶠ u in 𝓝 (0 : U m), ContDiffAt ℝ ∞ (swChangeSlot (m := m) β hβ0 hβ1 i b (changeMove c) p) u :=
    hmult.mono fun _ hu => smooth_dilate i hu contDiffAt_id
  have hψt : Tendsto (swChangeSlot (m := m) β hβ0 hβ1 i b (changeMove c) p) (𝓝 0) (𝓝 0) := by
    have h0 : swChangeSlot (m := m) β hβ0 hβ1 i b (changeMove c) p 0 = 0 := adjust_zero _ _
    simpa only [h0] using hψ.self_of_nhds.continuousAt.tendsto
  have hdet_sm {f : U m → E m} {b0 : E m} {u : U m} (hf : ContDiffAt ℝ ∞ f u) :
      ContDiffAt ℝ ∞ (fun y => planarDet (f y) b0) u := by
    unfold planarDet
    exact (((innerSL ℝ (e0 (m := m))).contDiff.contDiffAt.comp u hf).mul contDiffAt_const).sub
      (((innerSL ℝ (e1 (m := m))).contDiff.contDiffAt.comp u hf).mul contDiffAt_const)
  unfold changePatch
  split_ifs
  · unfold sphModFwd
    filter_upwards [hψ, sphChart_smooth _ _, sphChart_smooth _ _,
      hψt.eventually (sphChart_smooth _ _)] with u h1 h2 h3 h4
    exact h2.add (((hdet_sm (h3.sub (h4.comp u h1))).div_const _).neg.smul contDiffAt_const)
  · unfold sphModRev
    filter_upwards [hψ, sphChart_smooth _ _, sphChart_smooth _ _,
      hψt.eventually (sphChart_smooth _ _)] with u h1 h2 h3 h4
    exact h2.add (((hdet_sm ((h4.comp u h1).sub h3)).div_const _).smul contDiffAt_const)

end Helpers

section VertexPartition

variable {m : ℕ} [NeZero m]

/-- Inverse of `changeMark : Fin 6 → Fin 7` away from `a = 3`. -/
def toChange (a : Fin 7) (_ha : a.val ≠ 3) : Fin 6 :=
  if hlt : a.val < 3 then ⟨a.val, by omega⟩ else ⟨a.val - 1, by have := a.isLt; omega⟩

theorem changeMark_toChange (a : Fin 7) (ha : a.val ≠ 3) : changeMark (toChange a ha) = a := by
  apply Fin.ext
  unfold changeMark toChange
  by_cases hlt : a.val < 3
  · rw [dite_eq_left hlt]; dsimp only; rw [dite_eq_left hlt]
  · rw [dite_eq_right hlt]; dsimp only; rw [dite_eq_right (by omega)]; dsimp only; omega

theorem toChange_changeMark (c : Fin 6) (hne : (changeMark c).val ≠ 3) :
    toChange (changeMark c) hne = c :=
  changeMark_inj (changeMark_toChange (changeMark c) hne)

/-- `true` iff main index `p` is independent of the middle-mark (`a = 3`) lap counts `N_mid`. -/
def isFixedMain (p : Fin (gridOf m).P) : Bool :=
  match mainRole p with
  | .mark _ _ a => decide (a.val ≠ 3)
  | _ =>
    match mainRole ((gridOf m).mainNext p) with
    | .mark _ _ a => decide (a.val ≠ 3)
    | _ => true

/-- Unique `(i, b)` tuple owner of main index `p` (`(i, false)` inside switch interval `i`,
    else `(⟨0, _⟩, true)` outside all switch intervals). -/
def fixedBlockOf (p : Fin (gridOf m).P) : Fin m × Bool :=
  if h : ∃ i : Fin m, inSwitchInterval i p = true then
    (Classical.choose h, false)
  else
    (⟨0, NeZero.pos m⟩, true)

theorem select_fixedBlockOf {N_lap : Fin m × Bool × Fin 7 → ℕ} (v : Vert m N_lap)
    (x : Circular.Param m) :
    select (labelOf N_lap) v x = uBlock (fixedBlockOf v.1).1 (fixedBlockOf v.1).2 x := by
  unfold fixedBlockOf
  split_ifs with h
  · exact select_labelOf_in (Classical.choose_spec h) x
  · push Not at h
    have hout : ∀ i : Fin m, inSwitchInterval i v.1 = false := by
      intro i; cases hc : inSwitchInterval i v.1
      · rfl
      · exact absurd hc (h i)
    exact select_labelOf_out hout x

omit [NeZero m] in
private theorem stepPerm_symm_eq (N_lap : Fin m × Bool × Fin 7 → ℕ) (v : Vert m N_lap) :
    (stepPerm N_lap).symm v =
      if h : 0 < v.2.val then
        ⟨v.1, ⟨v.2.val - 1, by omega⟩⟩
      else
        let p' := (gridOf m).mainPrev v.1
        ⟨p', ⟨slotCount N_lap p' - 1, Nat.sub_lt (slotCount_pos N_lap p') Nat.one_pos⟩⟩ := rfl

omit [NeZero m] in
private theorem mainPrev_mainNext_eq (p : Fin (gridOf m).P) :
    (gridOf m).mainPrev ((gridOf m).mainNext p) = p := by
  apply Fin.ext
  have hP := (gridOf m).P_ge
  by_cases hlt : p.val + 1 < (gridOf m).P
  · have h1 := (gridOf m).mainNext_val_lt hlt
    rw [(gridOf m).mainPrev_val_pos (by omega), h1]; omega
  · have h1 := (gridOf m).mainNext_val_last (i := p) (by have := p.isLt; omega)
    rw [(gridOf m).mainPrev_val_zero h1]; have := p.isLt; omega

omit [NeZero m] in
private theorem prev_plain_of_site (s : Fin (gridOf m).B) (hs : 0 < s.val) :
    mainRole ((gridOf m).mainPrev ((gridOf m).siteIdx s)) = .plain := by
  have hM := (gridOf m).M_ge
  have hMp := (gridOf m).M_pos
  have hpos : 0 < ((gridOf m).siteIdx s).val := Nat.mul_pos hs hMp
  have hval : ((gridOf m).mainPrev ((gridOf m).siteIdx s)).val = s.val * (gridOf m).M - 1 :=
    (gridOf m).mainPrev_val_pos hpos
  have hmod : ((gridOf m).mainPrev ((gridOf m).siteIdx s)).val % (gridOf m).M = (gridOf m).M - 1 := by
    have heq : s.val * (gridOf m).M - 1 = ((gridOf m).M - 1) + (s.val - 1) * (gridOf m).M := by
      have : (s.val - 1 + 1) * (gridOf m).M = s.val * (gridOf m).M := by rw [Nat.sub_add_cancel hs]
      rw [add_mul, one_mul] at this; omega
    rw [hval, heq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
  exact mainRole_plain_of_mod_ne _ (by rw [hmod]; omega) (by rw [hmod]; omega)

private theorem prev_plain_of_mark (i : Fin m) (b : Bool) (a : Fin 7) :
    mainRole ((gridOf m).mainPrev ((gridOf m).siteIdx (markSite i b a))) = .plain :=
  prev_plain_of_site (markSite i b a) (by change 0 < 17 * i.val + (if b then 10 else 2) + a.val; cases b <;> simp)

private theorem prev_plain_of_sw' (i : Fin m) (b : Bool) :
    mainRole ((gridOf m).mainPrev ((gridOf m).siteIdx (swSite i b))) = .plain :=
  prev_plain_of_site (swSite i b) (by change 0 < 17 * i.val + (if b then 9 else 1); cases b <;> simp)

theorem isFixedMain_eq_false_iff (p : Fin (gridOf m).P) :
    isFixedMain p = false ↔
      ∃ (i : Fin m) (b : Bool),
        p = (gridOf m).siteIdx (markSite i b ⟨3, by decide⟩) ∨
        p = (gridOf m).mainPrev ((gridOf m).siteIdx (markSite i b ⟨3, by decide⟩)) := by
  unfold isFixedMain
  constructor
  · intro h
    cases hr : mainRole p with
    | mark i b a =>
      rw [hr] at h; simp only [decide_eq_false_iff_not, ne_eq, not_not] at h
      have ha3 : a = ⟨3, by decide⟩ := Fin.ext h
      rw [ha3] at hr
      exact ⟨i, b, Or.inl ((mainRole_eq_mark_iff p i b _).mp hr)⟩
    | _ =>
      rw [hr] at h
      cases hrn : mainRole ((gridOf m).mainNext p) with
      | mark i b a =>
        rw [hrn] at h; simp only [decide_eq_false_iff_not, ne_eq, not_not] at h
        have ha3 : a = ⟨3, by decide⟩ := Fin.ext h
        rw [ha3] at hrn
        have hp : (gridOf m).mainNext p = (gridOf m).siteIdx (markSite i b ⟨3, by decide⟩) :=
          (mainRole_eq_mark_iff _ i b _).mp hrn
        refine ⟨i, b, Or.inr ?_⟩
        rw [← hp, mainPrev_mainNext_eq]
      | _ => rw [hrn] at h; cases h
  · rintro ⟨i, b, rfl | rfl⟩
    · rw [mainRole_markSite]; simp
    · rw [prev_plain_of_mark i b ⟨3, by decide⟩, (gridOf m).mainNext_mainPrev, mainRole_markSite]; simp

omit [NeZero m] in
theorem slotCount_fixed_eq {h : ℕ} (N_mid : Fin m × Bool → ℕ) {p : Fin (gridOf m).P}
    (hf : isFixedMain p = true) :
    slotCount (markLapCount h N_mid) p = slotCount (markLapCount h (fun _ => 1)) p := by
  unfold slotCount
  cases hr : mainRole p with
  | mark i b a =>
    have ha3 : a.val ≠ 3 := by
      unfold isFixedMain at hf; rw [hr] at hf; simpa using hf
    unfold markLapCount; simp only [ite_eq_right ha3]
  | _ => rfl

abbrev fixedToBase {h : ℕ} (N_mid : Fin m × Bool → ℕ)
    (v : Vert m (markLapCount h N_mid)) (hv : isFixedMain v.1 = true) :
    Vert m (markLapCount h (fun _ => 1)) :=
  ⟨v.1, ⟨v.2.val, lt_of_lt_of_eq v.2.isLt (slotCount_fixed_eq N_mid hv)⟩⟩

theorem select_a3_block {N_lap : Fin m × Bool × Fin 7 → ℕ} (i : Fin m) (b : Bool)
    (v : Vert m N_lap)
    (hv : v.1 = (gridOf m).siteIdx (markSite i b ⟨3, by decide⟩) ∨
          v.1 = (gridOf m).mainPrev ((gridOf m).siteIdx (markSite i b ⟨3, by decide⟩)))
    (x : Circular.Param m) :
    select (labelOf N_lap) v x = uBlock i b x := by
  have hmk : ∀ v0 : Vert m N_lap, v0.1 = (gridOf m).siteIdx (markSite i b ⟨3, by decide⟩) →
      select (labelOf N_lap) v0 x = uBlock i b x := by
    intro v0 hv0
    have hm := inSwitchInterval_markSite (m := m) i b ⟨3, by decide⟩
    cases b
    · rw [← hv0] at hm; exact select_labelOf_in (hm.1 rfl) x
    · rw [← hv0] at hm; exact select_labelOf_out (hm.2 rfl) x
  rcases hv with h1 | h2
  · exact hmk v h1
  · let v0 : Vert m N_lap := ⟨(gridOf m).siteIdx (markSite i b ⟨3, by decide⟩), ⟨0, slotCount_pos _ _⟩⟩
    have hnsw : ∀ i' b', mainRole v0.1 ≠ .sw i' b' := by
      intro i' b' hsw; dsimp only [v0] at hsw; rw [mainRole_markSite] at hsw; cases hsw
    have hprev : (stepPerm N_lap).symm v0 = v := by
      have hsc : slotCount N_lap ((gridOf m).mainPrev ((gridOf m).siteIdx (markSite i b ⟨3, by decide⟩))) = 1 := by
        unfold slotCount; rw [prev_plain_of_mark i b ⟨3, by decide⟩]
      rw [stepPerm_symm_eq, dite_eq_right (by change ¬ 0 < 0; omega)]
      refine vert_ext h2.symm ?_
      have hvlt : v.2.val < 1 := lt_of_lt_of_eq v.2.isLt (by rw [h2, hsc])
      dsimp only [v0]; rw [hsc]; omega
    rw [← hprev, select_labelOf_nonSwitch hnsw x]
    exact hmk v0 rfl

end VertexPartition

/-! ### Modular Assembly Structure `T1Assembly` (Clean Heartbeat Separation) -/

section AssemblyData

variable {m : ℕ} [NeZero m]

abbrev β_of (m : ℕ) : ℝ := π / ((gridOf m).P : ℝ)

theorem β_of_pos (m : ℕ) : 0 < β_of m := by
  have hP := (gridOf m).P_ge
  exact div_pos pi_pos (by positivity)

theorem β_of_lt (m : ℕ) : β_of m < π / 2 := by
  have hP := (gridOf m).P_ge
  have hP2 : (2 : ℝ) < (gridOf m).P := by exact_mod_cast (by omega : 2 < (gridOf m).P)
  exact div_lt_div_of_pos_left pi_pos two_pos hP2

/-- Cast a `MarkRealization` across definitional site/N_lap/w equalities without `subst` issues. -/
def castMR {pg : PerturbedGrid (gridOf m)} {s₁ s₂ : Fin (gridOf m).B} {N₁ N₂ : ℕ}
    {w₁ w₂ : Fin (gridOf m).K → E m} {δ : ℝ}
    (hs : s₁ = s₂) (hN : N₁ = N₂) (hw : w₁ = w₂)
    (mr : MarkRealization pg s₁ N₁ w₁ δ) : MarkRealization pg s₂ N₂ w₂ δ :=
  hs ▸ hN ▸ hw ▸ mr

theorem castMR_Cin {pg : PerturbedGrid (gridOf m)} {s₁ s₂ : Fin (gridOf m).B} {N₁ N₂ : ℕ}
    {w₁ w₂ : Fin (gridOf m).K → E m} {δ : ℝ} (hs : s₁ = s₂) (hN : N₁ = N₂) (hw : w₁ = w₂)
    (mr : MarkRealization pg s₁ N₁ w₁ δ) : (castMR hs hN hw mr).Cin = mr.Cin := by
  subst hs; subst hN; subst hw; rfl

theorem castMR_Cout {pg : PerturbedGrid (gridOf m)} {s₁ s₂ : Fin (gridOf m).B} {N₁ N₂ : ℕ}
    {w₁ w₂ : Fin (gridOf m).K → E m} {δ : ℝ} (hs : s₁ = s₂) (hN : N₁ = N₂) (hw : w₁ = w₂)
    (mr : MarkRealization pg s₁ N₁ w₁ δ) : (castMR hs hN hw mr).Cout = mr.Cout := by
  subst hs; subst hN; subst hw; rfl

theorem castMR_lenIn {pg : PerturbedGrid (gridOf m)} {s₁ s₂ : Fin (gridOf m).B} {N₁ N₂ : ℕ}
    {w₁ w₂ : Fin (gridOf m).K → E m} {δ : ℝ} (hs : s₁ = s₂) (hN : N₁ = N₂) (hw : w₁ = w₂)
    (mr : MarkRealization pg s₁ N₁ w₁ δ) : (castMR hs hN hw mr).lenIn = mr.lenIn := by
  subst hs; subst hN; subst hw; rfl

theorem castMR_lenOut {pg : PerturbedGrid (gridOf m)} {s₁ s₂ : Fin (gridOf m).B} {N₁ N₂ : ℕ}
    {w₁ w₂ : Fin (gridOf m).K → E m} {δ : ℝ} (hs : s₁ = s₂) (hN : N₁ = N₂) (hw : w₁ = w₂)
    (mr : MarkRealization pg s₁ N₁ w₁ δ) : (castMR hs hN hw mr).lenOut = mr.lenOut := by
  subst hs; subst hN; subst hw; rfl

theorem castMR_dirIn {pg : PerturbedGrid (gridOf m)} {s₁ s₂ : Fin (gridOf m).B} {N₁ N₂ : ℕ}
    {w₁ w₂ : Fin (gridOf m).K → E m} {δ : ℝ} (hs : s₁ = s₂) (hN : N₁ = N₂) (hw : w₁ = w₂)
    (mr : MarkRealization pg s₁ N₁ w₁ δ) : (castMR hs hN hw mr).dirIn = mr.dirIn := by
  subst hs; subst hN; subst hw; rfl

theorem castMR_dirOut {pg : PerturbedGrid (gridOf m)} {s₁ s₂ : Fin (gridOf m).B} {N₁ N₂ : ℕ}
    {w₁ w₂ : Fin (gridOf m).K → E m} {δ : ℝ} (hs : s₁ = s₂) (hN : N₁ = N₂) (hw : w₁ = w₂)
    (mr : MarkRealization pg s₁ N₁ w₁ δ) : (castMR hs hN hw mr).dirOut = mr.dirOut := by
  subst hs; subst hN; subst hw; rfl

theorem castMR_lapEdgeLen {pg : PerturbedGrid (gridOf m)} {s₁ s₂ : Fin (gridOf m).B} {N₁ N₂ : ℕ}
    {w₁ w₂ : Fin (gridOf m).K → E m} {δ : ℝ} (hs : s₁ = s₂) (hN : N₁ = N₂) (hw : w₁ = w₂)
    (mr : MarkRealization pg s₁ N₁ w₁ δ) (k : ℕ) :
    (castMR hs hN hw mr).lapEdgeLen k = mr.lapEdgeLen k := by
  subst hs; subst hN; subst hw; rfl

/-- Bundled fixed-stage + final-stage data for `Theorem1` so each proof stage
    (`Realized`, `OnWalls`, `ConstAction`) typechecks fast in isolation. -/
structure T1Data (m : ℕ) [NeZero m] (k : ℕ) (ε : ℝ) where
  hε : 0 < ε
  pg : PerturbedGrid (gridOf m)
  r : ℝ
  hr_pos : 0 < r
  hsep : Separated r (specAxis pg)
  hmain_out : ∀ p : Fin (gridOf m).P, Outside r (specAxis pg) (pg.mainDir p)
  hlap_out : ∀ (s : Fin (gridOf m).B) (l : Fin (gridOf m).K),
    (∀ idx : SpecIdx m, specSiteLap idx ≠ (s, l)) → Outside r (specAxis pg) (pg.lapDir s l)
  bc : BendChoice pg r
  mm : MarkMargin bc
  h : ℕ
  hh : 1 ≤ h
  hready_ch : ∀ i b c, Ready r k ε (pg.lapDir (markSite i b (changeMark c)) ⟨1, by have := (gridOf m).K_ge; omega⟩)
    (changePatch pg (β_of m) (β_of_pos m) (β_of_lt m) i b c (Circular.control (2 * h + 1)))
  hmult_ch : ∀ i b c, ∀ᶠ u in 𝓝 (0 : U m),
    ContDiffAt ℝ ∞ (swMult (m := m) (β_of m) (β_of_pos m) (β_of_lt m) i b (changeMove c) (Circular.control (2 * h + 1))) u
  hreg_sw : ∀ i b w, Regular (swChangeSlot (m := m) (β_of m) (β_of_pos m) (β_of_lt m) i b w (Circular.control (2 * h + 1)))
  mr_ch : ∀ i b c, MarkRealization pg (markSite i b (changeMark c))
    (markLapCount h (fun _ => 1) (i, b, changeMark c))
    (fun l => if l.val = 1 then
      normal (pg.lapDir (markSite i b (changeMark c)) ⟨1, by have := (gridOf m).K_ge; omega⟩)
        (changePatch pg (β_of m) (β_of_pos m) (β_of_lt m) i b c (Circular.control (2 * h + 1))) 0
      else pg.lapDir (markSite i b (changeMark c)) l) mm.δ
  a0 : Fin m × Bool → ℝ
  b0 : Fin m × Bool → ℝ
  ha0_pos : ∀ ib, 0 < a0 ib
  hb0_pos : ∀ ib, 0 < b0 ib
  hrep_bal : ∀ ib,
    have hK := (gridOf m).K_ge
    let s := markSite ib.1 ib.2 ⟨3, by decide⟩
    a0 ib • (pg.lapDir (m := m) s ⟨1, by omega⟩ - pg.lapDir s ⟨0, by omega⟩) +
    b0 ib • (pg.lapDir (m := m) s ⟨3, by omega⟩ - pg.lapDir s ⟨2, by omega⟩) =
    pg.lapDir (m := m) s ⟨2, by omega⟩ - pg.lapDir s ⟨1, by omega⟩
  stageMid_inv : Fin m × Bool → U m → U m
  hinv_reg : ∀ ib, Regular (stageMid_inv ib)
  hinv_left : ∀ ib, ∀ᶠ u in 𝓝 (0 : U m),
    stageMid_inv ib (stageMid (β_of m) (β_of_pos m) (β_of_lt m) ib.1 ib.2 h (Circular.control (2 * h + 1)) u) = u
  M_0 : ℝ
  hM0_pos : 0 < M_0
  N_mid : Fin m × Bool → ℕ
  hN_mid_pos : ∀ ib, 1 ≤ N_mid ib
  mr_mid_dummy : ∀ i b, MarkRealization pg (markSite i b ⟨3, by decide⟩) 1
    (pg.lapDir (markSite i b ⟨3, by decide⟩)) mm.δ
  mr_mid : ∀ i b, MarkRealization pg (markSite i b ⟨3, by decide⟩) (N_mid (i, b))
    (pg.lapDir (markSite i b ⟨3, by decide⟩)) mm.δ
  H : Fin m × Bool → U m → ℝ
  hH_crit : ∀ ib, Critical (H ib)
  hready_rep1 : ∀ ib, Ready r k ε (pg.lapDir (markSite ib.1 ib.2 ⟨3, by decide⟩) ⟨1, by have := (gridOf m).K_ge; omega⟩)
    (sphRep1 (pg.lapDir (markSite ib.1 ib.2 ⟨3, by decide⟩) ⟨0, by have := (gridOf m).K_ge; omega⟩)
      (pg.lapDir (markSite ib.1 ib.2 ⟨3, by decide⟩) ⟨1, by have := (gridOf m).K_ge; omega⟩)
      (markFrame pg ib.1 ib.2 ⟨3, by decide⟩ ⟨1, by have := (gridOf m).K_ge; omega⟩) (a0 ib) (H ib))
  hready_rep2 : ∀ ib, Ready r k ε (pg.lapDir (markSite ib.1 ib.2 ⟨3, by decide⟩) ⟨2, by have := (gridOf m).K_ge; omega⟩)
    (sphRep2 (pg.lapDir (markSite ib.1 ib.2 ⟨3, by decide⟩) ⟨2, by have := (gridOf m).K_ge; omega⟩)
      (pg.lapDir (markSite ib.1 ib.2 ⟨3, by decide⟩) ⟨3, by have := (gridOf m).K_ge; omega⟩)
      (markFrame pg ib.1 ib.2 ⟨3, by decide⟩ ⟨2, by have := (gridOf m).K_ge; omega⟩) (b0 ib) (H ib))
  F : Gauge (m + 1)
  hF_sm : SmoothNorm F
  hF_close : Circular.Close k ε F
  hF_round : ∀ x, Outside r (specAxis pg) x → (F : E m → ℝ) =ᶠ[𝓝 x] fun y => ‖y‖
  hF_ch : ∀ i b c,
    let cap := changePatch pg (β_of m) (β_of_pos m) (β_of_lt m) i b c (Circular.control (2 * h + 1))
    momentum F ∘ normal (pg.lapDir (markSite i b (changeMark c)) ⟨1, by have := (gridOf m).K_ge; omega⟩) cap =ᶠ[𝓝 0] form cap
  hF_rep1 : ∀ ib,
    let cap := sphRep1 (pg.lapDir (markSite ib.1 ib.2 ⟨3, by decide⟩) ⟨0, by have := (gridOf m).K_ge; omega⟩)
      (pg.lapDir (markSite ib.1 ib.2 ⟨3, by decide⟩) ⟨1, by have := (gridOf m).K_ge; omega⟩)
      (markFrame pg ib.1 ib.2 ⟨3, by decide⟩ ⟨1, by have := (gridOf m).K_ge; omega⟩) (a0 ib) (H ib)
    momentum F ∘ normal (pg.lapDir (markSite ib.1 ib.2 ⟨3, by decide⟩) ⟨1, by have := (gridOf m).K_ge; omega⟩) cap =ᶠ[𝓝 0] form cap
  hF_rep2 : ∀ ib,
    let cap := sphRep2 (pg.lapDir (markSite ib.1 ib.2 ⟨3, by decide⟩) ⟨2, by have := (gridOf m).K_ge; omega⟩)
      (pg.lapDir (markSite ib.1 ib.2 ⟨3, by decide⟩) ⟨3, by have := (gridOf m).K_ge; omega⟩)
      (markFrame pg ib.1 ib.2 ⟨3, by decide⟩ ⟨2, by have := (gridOf m).K_ge; omega⟩) (b0 ib) (H ib)
    momentum F ∘ normal (pg.lapDir (markSite ib.1 ib.2 ⟨3, by decide⟩) ⟨2, by have := (gridOf m).K_ge; omega⟩) cap =ᶠ[𝓝 0] form cap

namespace T1Data

variable {k : ℕ} {ε : ℝ} (d : T1Data m k ε)

abbrev p_ctrl : Control := Circular.control (2 * d.h + 1)

def w_ch (i : Fin m) (b : Bool) (c : Fin 6) : Fin (gridOf m).K → E m :=
  fun l =>
    if l.val = 1 then
      normal (d.pg.lapDir (markSite i b (changeMark c)) ⟨1, by have := (gridOf m).K_ge; omega⟩)
        (changePatch d.pg (β_of m) (β_of_pos m) (β_of_lt m) i b c d.p_ctrl) 0
    else d.pg.lapDir (markSite i b (changeMark c)) l

def w_all : (Fin m × Bool × Fin 7) → Fin (gridOf m).K → E m := fun t =>
  if ha : t.2.2.val ≠ 3 then d.w_ch t.1 t.2.1 (toChange t.2.2 ha)
  else d.pg.lapDir (markSite t.1 t.2.1 t.2.2)

theorem w_all_ch (i : Fin m) (b : Bool) (c : Fin 6) :
    d.w_all (i, b, changeMark c) = d.w_ch i b c := by
  have hne : (changeMark c).val ≠ 3 := changeMark_ne_three c
  unfold w_all; dsimp only; rw [dite_eq_left hne, toChange_changeMark]

theorem w_all_a3 (i : Fin m) (b : Bool) :
    d.w_all (i, b, ⟨3, by decide⟩) = d.pg.lapDir (markSite i b ⟨3, by decide⟩) := by
  unfold w_all; dsimp only; rw [dite_eq_right (by simp)]

abbrev mkPoly (N_mid : Fin m × Bool → ℕ)
    (mr_mid : ∀ i b, MarkRealization d.pg (markSite i b ⟨3, by decide⟩) (N_mid (i, b))
      (d.pg.lapDir (markSite i b ⟨3, by decide⟩)) d.mm.δ)
    (c_sw : ℝ) (hc_sw : 0 < c_sw) : PolyInput d.pg d.r where
  bc := d.bc
  mm := d.mm
  hmain_out := d.hmain_out
  hlap_out := d.hlap_out
  N_lap := markLapCount d.h N_mid
  w_mark := d.w_all
  mr := fun t =>
    if ha : t.2.2.val ≠ 3 then
      castMR
        (congrArg (markSite t.1 t.2.1) (changeMark_toChange t.2.2 ha))
        (by rw [changeMark_toChange t.2.2 ha]; rcases t with ⟨i, b, a⟩; unfold markLapCount; simp only [ite_eq_right ha])
        (by change d.w_ch t.1 t.2.1 (toChange t.2.2 ha) = d.w_all t; rw [← d.w_all_ch, changeMark_toChange t.2.2 ha])
        (d.mr_ch t.1 t.2.1 (toChange t.2.2 ha))
    else
      have ha3 : t.2.2 = ⟨3, by decide⟩ := Fin.ext (by push Not at ha; exact ha)
      castMR
        (congrArg (markSite t.1 t.2.1) ha3.symm)
        (by rcases t with ⟨i, b, a⟩; dsimp only at ha3 ⊢; rw [ha3]; simp [markLapCount])
        (by rcases t with ⟨i, b, a⟩; dsimp only at ha3 ⊢; rw [ha3]; exact (d.w_all_a3 i b).symm)
        (mr_mid t.1 t.2.1)
  c_sw := c_sw
  hc_sw := hc_sw

abbrev pi_base : PolyInput d.pg d.r := d.mkPoly (fun _ => 1) d.mr_mid_dummy 1 one_pos

abbrev pi : PolyInput d.pg d.r :=
  d.mkPoly d.N_mid d.mr_mid (d.M_0 / swCentral (β_of m) m)
    (div_pos d.hM0_pos (swCentral_pos (β_of_pos m) (β_of_lt m) m))

def patchFixed (v : Vert m (markLapCount d.h (fun _ => 1))) (u : U m) : E m :=
  let st := stageOf (β_of m) (β_of_pos m) (β_of_lt m) d.h d.p_ctrl (fun _ => 1) v u
  match mainRole v.1 with
  | .mark i b a =>
    if _hlt : v.2.val < markLapCount d.h (fun _ => 1) (i, b, a) * (gridOf m).K then
      if ha : a.val ≠ 3 then
        if v.2.val % (gridOf m).K = 1 then
          changePatch d.pg (β_of m) (β_of_pos m) (β_of_lt m) i b (toChange a ha) d.p_ctrl st
        else sphChart (d.pi_base.momDir v) (frameOf d.pi_base.momDir d.bc.θ d.pg v) st
      else sphChart (d.pi_base.momDir v) (frameOf d.pi_base.momDir d.bc.θ d.pg v) st
    else sphChart (d.pi_base.momDir v) (frameOf d.pi_base.momDir d.bc.θ d.pg v) st
  | _ => sphChart (d.pi_base.momDir v) (frameOf d.pi_base.momDir d.bc.θ d.pg v) st

def patch (v : Vert m (markLapCount d.h d.N_mid)) (u : U m) : E m :=
  let st := stageOf (β_of m) (β_of_pos m) (β_of_lt m) d.h d.p_ctrl d.N_mid v u
  match mainRole v.1 with
  | .mark i b a =>
    if _hlt : v.2.val < markLapCount d.h d.N_mid (i, b, a) * (gridOf m).K then
      if ha : a.val ≠ 3 then
        if v.2.val % (gridOf m).K = 1 then
          changePatch d.pg (β_of m) (β_of_pos m) (β_of_lt m) i b (toChange a ha) d.p_ctrl st
        else sphChart (d.pi.momDir v) (frameOf d.pi.momDir d.bc.θ d.pg v) st
      else
        if v.2.val % (gridOf m).K = 1 then
          sphRep1 (d.pg.lapDir (markSite i b ⟨3, by decide⟩) ⟨0, by have := (gridOf m).K_ge; omega⟩)
            (d.pg.lapDir (markSite i b ⟨3, by decide⟩) ⟨1, by have := (gridOf m).K_ge; omega⟩)
            (markFrame d.pg i b ⟨3, by decide⟩ ⟨1, by have := (gridOf m).K_ge; omega⟩) (d.a0 (i, b)) (d.H (i, b)) st
        else if v.2.val % (gridOf m).K = 2 then
          sphRep2 (d.pg.lapDir (markSite i b ⟨3, by decide⟩) ⟨2, by have := (gridOf m).K_ge; omega⟩)
            (d.pg.lapDir (markSite i b ⟨3, by decide⟩) ⟨3, by have := (gridOf m).K_ge; omega⟩)
            (markFrame d.pg i b ⟨3, by decide⟩ ⟨2, by have := (gridOf m).K_ge; omega⟩) (d.b0 (i, b)) (d.H (i, b)) st
        else sphChart (d.pi.momDir v) (frameOf d.pi.momDir d.bc.θ d.pg v) st
    else sphChart (d.pi.momDir v) (frameOf d.pi.momDir d.bc.θ d.pg v) st
  | _ => sphChart (d.pi.momDir v) (frameOf d.pi.momDir d.bc.θ d.pg v) st

def Q (v : Vert m (markLapCount d.h d.N_mid)) (x : Circular.Param m) : E m :=
  match mainRole v.1 with
  | .sw i b =>
    let φ := d.pg.mainAng ((gridOf m).siteIdx (swSite i b))
    let σ : ℝ := if b then 1 else -1
    d.pi.Q0 v + d.pi.c_sw • swShift (β_of m) (left2 φ) (-dir2 φ) σ (swAngleOf (β_of m) i b x)
  | _ => d.pi.Q0 v

theorem Q_zero (v : Vert m (markLapCount d.h d.N_mid)) : d.Q v 0 = d.pi.Q0 v := by
  unfold Q
  cases mainRole v.1 with
  | sw i b => dsimp only; rw [swAngleOf_zero, swShift_zero, smul_zero, add_zero]
  | _ => rfl

def L_mid_total (ib : Fin m × Bool) : ℝ :=
  (d.mr_mid ib.1 ib.2).lenIn + (d.mr_mid ib.1 ib.2).totalLapLen + (d.mr_mid ib.1 ib.2).lenOut

def C_rep (ib : Fin m × Bool) : ℝ :=
  have hK := (gridOf m).K_ge
  let s := markSite ib.1 ib.2 ⟨3, by decide⟩
  (∑ r_idx ∈ Finset.range (d.N_mid ib), (d.mr_mid ib.1 ib.2).lapEdgeLen (r_idx * (gridOf m).K + 1)) *
    (d.a0 ib * (1 - inner ℝ (d.pg.lapDir (m := m) s ⟨1, by omega⟩) (d.pg.lapDir s ⟨0, by omega⟩))) +
  (∑ r_idx ∈ Finset.range (d.N_mid ib), (d.mr_mid ib.1 ib.2).lapEdgeLen (r_idx * (gridOf m).K + 2)) *
    (d.b0 ib * (1 - inner ℝ (d.pg.lapDir (m := m) s ⟨2, by omega⟩) (d.pg.lapDir s ⟨3, by omega⟩)))

def S_fixed (ib : Fin m × Bool) : Finset (Vert m (markLapCount d.h (fun _ => 1))) :=
  Finset.univ.filter (fun v => isFixedMain v.1 = true ∧ fixedBlockOf v.1 = ib)

def R_fixed (ib : Fin m × Bool) (u : U m) : ℝ :=
  ∑ v ∈ d.S_fixed ib, d.pi_base.lenOf v *
    (inner ℝ (d.pi_base.velDir v) (d.patchFixed v u) - inner ℝ (d.pi_base.velDir v) (d.patchFixed v 0))

/-- Stage 1: Every vertex patch `d.patch v` is `Realized` by `d.F` along `d.pi.velDir v`. -/
theorem realized (v : Vert m (markLapCount d.h d.N_mid)) :
    Circular.Realized d.F (d.patch v) (d.pi.velDir v) := by
  have hK := (gridOf m).K_ge
  have hKpos : 0 < (gridOf m).K := by omega
  have hst_reg : Regular (stageOf (β_of m) (β_of_pos m) (β_of_lt m) d.h d.p_ctrl d.N_mid v) :=
    stageOf_regular (β_of_pos m) (β_of_lt m) d.hreg_sw v
  have hround_case
      (hns : ∀ (i : Fin m) (b : Bool) (a : Fin 7), mainRole v.1 = .mark i b a →
        v.2.val < markLapCount d.h d.N_mid (i, b, a) * (gridOf m).K →
        ∀ idx : SpecIdx m, specSiteLap idx ≠
          (markSite i b a, ⟨v.2.val % (gridOf m).K, Nat.mod_lt _ hKpos⟩))
      (hvel : d.pi.velDir v = d.pi.momDir v)
      (hp : d.patch v = sphChart (d.pi.momDir v) (frameOf d.pi.momDir d.bc.θ d.pg v) ∘
        stageOf (β_of m) (β_of_pos m) (β_of_lt m) d.h d.p_ctrl d.N_mid v) :
      Circular.Realized d.F (d.patch v) (d.pi.velDir v) := by
    rw [hvel, hp]
    exact (sphChart_round_realized (frameOf_ortho d.pi.momDirSpec v)
      (d.hF_round _ (d.pi.outside_nonSpec v hns))).comp hst_reg
  cases hr : mainRole v.1 with
  | mark i b a =>
    by_cases hlt : v.2.val < markLapCount d.h d.N_mid (i, b, a) * (gridOf m).K
    · by_cases ha : a.val ≠ 3
      · let c := toChange a ha
        have hca : changeMark c = a := changeMark_toChange a ha
        by_cases hmod1 : v.2.val % (gridOf m).K = 1
        · let cap := changePatch d.pg (β_of m) (β_of_pos m) (β_of_lt m) i b c d.p_ctrl
          let ax := d.pg.lapDir (m := m) (markSite i b (changeMark c)) ⟨1, by omega⟩
          have hvel : d.pi.velDir v = normal ax cap 0 := by
            unfold PolyInput.velDir; rw [hr]; dsimp only [pi, mkPoly]
            rw [ite_eq_right hlt.ne, ← hca, d.w_all_ch]; unfold w_ch; rw [ite_eq_left hmod1]
          have hp : d.patch v = cap ∘ stageOf (β_of m) (β_of_pos m) (β_of_lt m) d.h d.p_ctrl d.N_mid v := by
            funext u; unfold patch; rw [hr]; dsimp only
            rw [dite_eq_left hlt, dite_eq_left ha, ite_eq_left hmod1]; rfl
          rw [hvel, hp]
          exact Realized.comp ⟨normal ax cap, rfl, (d.hready_ch i b c).1, d.hF_ch i b c⟩ hst_reg
        · apply hround_case
          · intro i' b' a' hr' _ idx heq
            rw [hr] at hr'; cases hr'
            rcases idx with ⟨⟨i2, b2⟩, c2 | t2⟩
            · simp only [specSiteLap, Prod.mk.injEq] at heq
              exact hmod1 (congrArg Fin.val heq.2).symm
            · simp only [specSiteLap, Prod.mk.injEq] at heq
              obtain ⟨_, _, ha'⟩ := markSite_inj heq.1
              exact ha (congrArg Fin.val ha').symm
          · unfold PolyInput.velDir PolyInput.momDir; rw [hr]; dsimp only [pi, mkPoly]
            rw [ite_eq_right hlt.ne, ite_eq_right hlt.ne, ← hca, d.w_all_ch]
            unfold w_ch; rw [ite_eq_right hmod1]
          · funext u; unfold patch; rw [hr]; dsimp only
            rw [dite_eq_left hlt, dite_eq_left ha, ite_eq_right hmod1]; rfl
      · have ha3 : a = ⟨3, by decide⟩ := Fin.ext (by push Not at ha; exact ha)
        rw [ha3] at hr hlt
        by_cases hmod1 : v.2.val % (gridOf m).K = 1
        · let cap := sphRep1 (d.pg.lapDir (markSite i b ⟨3, by decide⟩) ⟨0, by omega⟩)
            (d.pg.lapDir (markSite i b ⟨3, by decide⟩) ⟨1, by omega⟩)
            (markFrame d.pg i b ⟨3, by decide⟩ ⟨1, by omega⟩) (d.a0 (i, b)) (d.H (i, b))
          let ax := d.pg.lapDir (m := m) (markSite i b ⟨3, by decide⟩) ⟨1, by omega⟩
          have hvel : d.pi.velDir v = normal ax cap 0 := by
            have hn0 : normal ax cap 0 = ax :=
              sphRep_normal (markFrame_ortho d.pg i b ⟨3, by decide⟩ ⟨1, by omega⟩) (d.hH_crit (i, b))
            rw [hn0]; unfold PolyInput.velDir; rw [hr]; dsimp only [pi, mkPoly]
            rw [ite_eq_right hlt.ne, d.w_all_a3]
            exact congrArg (d.pg.lapDir _) (Fin.ext hmod1)
          have hp : d.patch v = cap ∘ stageOf (β_of m) (β_of_pos m) (β_of_lt m) d.h d.p_ctrl d.N_mid v := by
            funext u; unfold patch; rw [hr]; dsimp only
            rw [dite_eq_left hlt, dite_eq_right (by simp), ite_eq_left hmod1]; rfl
          rw [hvel, hp]
          exact Realized.comp ⟨normal ax cap, rfl, (d.hready_rep1 (i, b)).1, d.hF_rep1 (i, b)⟩ hst_reg
        · by_cases hmod2 : v.2.val % (gridOf m).K = 2
          · let cap := sphRep2 (d.pg.lapDir (markSite i b ⟨3, by decide⟩) ⟨2, by omega⟩)
              (d.pg.lapDir (markSite i b ⟨3, by decide⟩) ⟨3, by omega⟩)
              (markFrame d.pg i b ⟨3, by decide⟩ ⟨2, by omega⟩) (d.b0 (i, b)) (d.H (i, b))
            let ax := d.pg.lapDir (m := m) (markSite i b ⟨3, by decide⟩) ⟨2, by omega⟩
            have hvel : d.pi.velDir v = normal ax cap 0 := by
              have hn0 : normal ax cap 0 = ax :=
                sphRep2_normal (markFrame_ortho d.pg i b ⟨3, by decide⟩ ⟨2, by omega⟩) (d.hH_crit (i, b))
              rw [hn0]; unfold PolyInput.velDir; rw [hr]; dsimp only [pi, mkPoly]
              rw [ite_eq_right hlt.ne, d.w_all_a3]
              exact congrArg (d.pg.lapDir _) (Fin.ext hmod2)
            have hp : d.patch v = cap ∘ stageOf (β_of m) (β_of_pos m) (β_of_lt m) d.h d.p_ctrl d.N_mid v := by
              funext u; unfold patch; rw [hr]; dsimp only
              rw [dite_eq_left hlt, dite_eq_right (by simp), ite_eq_right hmod1, ite_eq_left hmod2]; rfl
            rw [hvel, hp]
            exact Realized.comp ⟨normal ax cap, rfl, (d.hready_rep2 (i, b)).1, d.hF_rep2 (i, b)⟩ hst_reg
          · apply hround_case
            · intro i' b' a' hr' _ idx heq
              rw [hr] at hr'; cases hr'
              rcases idx with ⟨⟨i2, b2⟩, c2 | t2⟩
              · simp only [specSiteLap, Prod.mk.injEq] at heq
                exact hmod1 (congrArg Fin.val heq.2).symm
              · simp only [specSiteLap, Prod.mk.injEq] at heq
                cases t2
                · exact hmod1 (congrArg Fin.val heq.2).symm
                · exact hmod2 (congrArg Fin.val heq.2).symm
            · unfold PolyInput.velDir PolyInput.momDir; rw [hr]; dsimp only [pi, mkPoly]
              rw [ite_eq_right hlt.ne, ite_eq_right hlt.ne, d.w_all_a3]
            · funext u; unfold patch; rw [hr]; dsimp only
              rw [dite_eq_left hlt, dite_eq_right (by simp), ite_eq_right hmod1, ite_eq_right hmod2]; rfl
    · have hN : v.2.val = markLapCount d.h d.N_mid (i, b, a) * (gridOf m).K := by
        have hvlt := v.2.isLt
        have hsc : slotCount (markLapCount d.h d.N_mid) v.1 = markLapCount d.h d.N_mid (i, b, a) * (gridOf m).K + 1 := by
          unfold slotCount; rw [hr]
        omega
      apply hround_case
      · intro i' b' a' hr' hlt'; rw [hr] at hr'; cases hr'; omega
      · unfold PolyInput.velDir PolyInput.momDir; rw [hr]; dsimp only [pi, mkPoly]
        rw [ite_eq_left hN, ite_eq_left hN]
      · funext u; unfold patch; rw [hr]; dsimp only; rw [dite_eq_right hlt]; rfl
  | pflip _ =>
    exact hround_case (fun _ _ _ h => by rw [hr] at h; cases h)
      (by unfold PolyInput.velDir; rw [hr]) (by funext u; unfold patch; rw [hr]; rfl)
  | qbend _ _ _ =>
    exact hround_case (fun _ _ _ h => by rw [hr] at h; cases h)
      (by unfold PolyInput.velDir; rw [hr]) (by funext u; unfold patch; rw [hr]; rfl)
  | sw _ _ =>
    exact hround_case (fun _ _ _ h => by rw [hr] at h; cases h)
      (by unfold PolyInput.velDir; rw [hr]) (by funext u; unfold patch; rw [hr]; rfl)
  | plain =>
    exact hround_case (fun _ _ _ h => by rw [hr] at h; cases h)
      (by unfold PolyInput.velDir; rw [hr]) (by funext u; unfold patch; rw [hr]; rfl)

/-- Stage 2A1: Flat-wall momentum jump law at change-mark transitions (`a.val ≠ 3`, `mod K < 3`). -/
theorem flat_jump_change (v : Vert m (markLapCount d.h d.N_mid))
    (hnsw : ∀ i b, mainRole v.1 ≠ .sw i b) (u : U m)
    (i : Fin m) (b : Bool) (a : Fin 7) (ha3 : a.val ≠ 3)
    (hrp : mainRole ((stepPerm (markLapCount d.h d.N_mid)).symm v).1 = .mark i b a)
    (hltp : ((stepPerm (markLapCount d.h d.N_mid)).symm v).2.val < markLapCount d.h d.N_mid (i, b, a) * (gridOf m).K)
    (hmod3 : ((stepPerm (markLapCount d.h d.N_mid)).symm v).2.val % (gridOf m).K < 3)
    (hrc : mainRole v.1 = .mark i b a)
    (hltc : v.2.val < markLapCount d.h d.N_mid (i, b, a) * (gridOf m).K)
    (hmodc : v.2.val % (gridOf m).K = ((stepPerm (markLapCount d.h d.N_mid)).symm v).2.val % (gridOf m).K + 1) :
    ∃ t : ℝ, d.patch ((stepPerm (markLapCount d.h d.N_mid)).symm v) u - d.patch v u =
      t • (d.pi.momDir ((stepPerm (markLapCount d.h d.N_mid)).symm v) - d.pi.momDir v) := by
  have hK := (gridOf m).K_ge
  have hKpos : 0 < (gridOf m).K := by omega
  let N_lap := markLapCount d.h d.N_mid
  let vp := (stepPerm N_lap).symm v
  change mainRole vp.1 = .mark i b a at hrp
  change vp.2.val < N_lap (i, b, a) * (gridOf m).K at hltp
  change vp.2.val % (gridOf m).K < 3 at hmod3
  change v.2.val % (gridOf m).K = vp.2.val % (gridOf m).K + 1 at hmodc
  have hstep_vp : stepPerm N_lap vp = v := Equiv.apply_symm_apply _ _
  have hst_step := stageOf_step (m := m) (β_of_pos m) (β_of_lt m) d.hh d.p_ctrl d.hN_mid_pos vp
  dsimp only at hst_step; rw [hstep_vp] at hst_step
  have hmp1 : frameOf d.pi.momDir d.bc.θ d.pg vp = markFrame d.pg i b a ⟨vp.2.val % (gridOf m).K, Nat.mod_lt _ hKpos⟩ :=
    frameOf_eq_markFrame d.pi vp i b a hrp hltp
  have hmp2 : d.pi.momDir vp = d.pg.lapDir (markSite i b a) ⟨vp.2.val % (gridOf m).K, Nat.mod_lt _ hKpos⟩ := by
    unfold PolyInput.momDir; rw [hrp]; dsimp only [pi, mkPoly]; rw [ite_eq_right hltp.ne]
  have hmc1 : frameOf d.pi.momDir d.bc.θ d.pg v = markFrame d.pg i b a ⟨v.2.val % (gridOf m).K, Nat.mod_lt _ hKpos⟩ :=
    frameOf_eq_markFrame d.pi v i b a hrc hltc
  have hmc2 : d.pi.momDir v = d.pg.lapDir (markSite i b a) ⟨v.2.val % (gridOf m).K, Nat.mod_lt _ hKpos⟩ := by
    unfold PolyInput.momDir; rw [hrc]; dsimp only [pi, mkPoly]; rw [ite_eq_right hltc.ne]
  have htr01 := markFrame_transport d.pg i b a ⟨0, by omega⟩ (by dsimp only; omega)
  have htr12 := markFrame_transport d.pg i b a ⟨1, by omega⟩ (by dsimp only; omega)
  let c := toChange a ha3
  have hca : changeMark c = a := changeMark_toChange a ha3
  have hdet := d.pg.lap_det_ne_zero (m := m) (markSite i b a)
  have hpass (y : U m) (j : Fin m) (hj : j ≠ i) :
      swChangeSlot (m := m) (β_of m) (β_of_pos m) (β_of_lt m) i b (changeMove c) d.p_ctrl y j = y j := by
    unfold swChangeSlot adjust; exact dilate_other hj _ _
  have hmod_cases : vp.2.val % (gridOf m).K = 0 ∨ vp.2.val % (gridOf m).K = 1 ∨
      vp.2.val % (gridOf m).K = 2 := by omega
  rcases hmod_cases with hm0 | hm1 | hm2
  · have hl0 : (⟨vp.2.val % (gridOf m).K, Nat.mod_lt _ hKpos⟩ : Fin (gridOf m).K) = ⟨0, by omega⟩ :=
      Fin.ext hm0
    have hl1 : (⟨v.2.val % (gridOf m).K, Nat.mod_lt _ hKpos⟩ : Fin (gridOf m).K) = ⟨1, by omega⟩ :=
      Fin.ext (by dsimp only; omega)
    have hmv0 : d.pi.momDir vp = d.pg.lapDir (markSite i b a) ⟨0, by omega⟩ := by
      rw [hmp2, hl0]
    have hmv1 : d.pi.momDir v = d.pg.lapDir (markSite i b a) ⟨1, by omega⟩ := by
      rw [hmc2, hl1]
    have hpp : d.patch vp u = sphChart (d.pg.lapDir (markSite i b a) ⟨0, by omega⟩)
        (markFrame d.pg i b a ⟨0, by omega⟩) (stageOf (β_of m) (β_of_pos m) (β_of_lt m) d.h d.p_ctrl d.N_mid vp u) := by
      unfold patch; rw [hrp]; dsimp only
      rw [dite_eq_left hltp, dite_eq_left ha3, ite_eq_right (by omega), hmv0, hmp1, hl0]
    have hpc : d.patch v u = changePatch d.pg (β_of m) (β_of_pos m) (β_of_lt m) i b c d.p_ctrl
        (stageOf (β_of m) (β_of_pos m) (β_of_lt m) d.h d.p_ctrl d.N_mid v u) := by
      unfold patch; rw [hrc]; dsimp only
      rw [dite_eq_left hltc, dite_eq_left ha3, ite_eq_left (by omega)]
    change ∃ t, d.patch vp u - d.patch v u = t • (d.pi.momDir vp - d.pi.momDir v)
    rw [hmv0, hmv1, hpp, hpc]
    by_cases hc3 : c.val < 3
    · have hst_eq : stageOf (β_of m) (β_of_pos m) (β_of_lt m) d.h d.p_ctrl d.N_mid v =
          stageOf (β_of m) (β_of_pos m) (β_of_lt m) d.h d.p_ctrl d.N_mid vp := by
        apply hst_step.2.2; intro i' b' c' hr' _
        rw [hrp] at hr'; cases hr'
        have hc'_eq : c' = c := changeMark_inj hca.symm
        rw [hc'_eq]; exact ⟨fun _ => by omega, fun h => by omega⟩
      rw [hst_eq]; unfold changePatch; rw [ite_eq_left hc3, hca]
      exact (sphModFwd_laws (IsPlanar.of_left2 _) (IsPlanar.of_left2 _) (IsPlanar.of_left2 _)
        (markFrame_i_planar d.pg i b a ⟨2, by omega⟩) hdet.1 htr01 htr12
        (fun _ => hpass) d.p_ctrl _).1
    · have hst_eq : stageOf (β_of m) (β_of_pos m) (β_of_lt m) d.h d.p_ctrl d.N_mid vp =
          swChangeSlot (β_of m) (β_of_pos m) (β_of_lt m) i b (changeMove c) d.p_ctrl ∘
            stageOf (β_of m) (β_of_pos m) (β_of_lt m) d.h d.p_ctrl d.N_mid v :=
        hst_step.2.1 i b c (by rwa [hca]) (by rwa [hca]) (by omega) hm0
      rw [hst_eq, Function.comp_apply]; unfold changePatch; rw [ite_eq_right hc3, hca]
      exact (sphModRev_laws (IsPlanar.of_left2 _) (IsPlanar.of_left2 _) (IsPlanar.of_left2 _)
        (markFrame_i_planar d.pg i b a ⟨0, by omega⟩) hdet.2 htr01 htr12
        (fun _ => hpass) d.p_ctrl _).1
  · have hl1 : (⟨vp.2.val % (gridOf m).K, Nat.mod_lt _ hKpos⟩ : Fin (gridOf m).K) = ⟨1, by omega⟩ :=
      Fin.ext hm1
    have hl2 : (⟨v.2.val % (gridOf m).K, Nat.mod_lt _ hKpos⟩ : Fin (gridOf m).K) = ⟨2, by omega⟩ :=
      Fin.ext (by dsimp only; omega)
    have hmv1 : d.pi.momDir vp = d.pg.lapDir (markSite i b a) ⟨1, by omega⟩ := by
      rw [hmp2, hl1]
    have hmv2 : d.pi.momDir v = d.pg.lapDir (markSite i b a) ⟨2, by omega⟩ := by
      rw [hmc2, hl2]
    have hpp : d.patch vp u = changePatch d.pg (β_of m) (β_of_pos m) (β_of_lt m) i b c d.p_ctrl
        (stageOf (β_of m) (β_of_pos m) (β_of_lt m) d.h d.p_ctrl d.N_mid vp u) := by
      unfold patch; rw [hrp]; dsimp only
      rw [dite_eq_left hltp, dite_eq_left ha3, ite_eq_left hm1]
    have hpc : d.patch v u = sphChart (d.pg.lapDir (markSite i b a) ⟨2, by omega⟩)
        (markFrame d.pg i b a ⟨2, by omega⟩) (stageOf (β_of m) (β_of_pos m) (β_of_lt m) d.h d.p_ctrl d.N_mid v u) := by
      unfold patch; rw [hrc]; dsimp only
      rw [dite_eq_left hltc, dite_eq_left ha3, ite_eq_right (by omega), hmv2, hmc1, hl2]
    change ∃ t, d.patch vp u - d.patch v u = t • (d.pi.momDir vp - d.pi.momDir v)
    rw [hmv1, hmv2, hpp, hpc]
    by_cases hc3 : c.val < 3
    · have hst_eq : stageOf (β_of m) (β_of_pos m) (β_of_lt m) d.h d.p_ctrl d.N_mid v =
          swChangeSlot (β_of m) (β_of_pos m) (β_of_lt m) i b (changeMove c) d.p_ctrl ∘
            stageOf (β_of m) (β_of_pos m) (β_of_lt m) d.h d.p_ctrl d.N_mid vp :=
        hst_step.1 i b c (by rwa [hca]) (by rwa [hca]) hc3 hm1
      rw [hst_eq, Function.comp_apply]; unfold changePatch; rw [ite_eq_left hc3, hca]
      exact (sphModFwd_laws (IsPlanar.of_left2 _) (IsPlanar.of_left2 _) (IsPlanar.of_left2 _)
        (markFrame_i_planar d.pg i b a ⟨2, by omega⟩) hdet.1 htr01 htr12
        (fun _ => hpass) d.p_ctrl _).2
    · have hst_eq : stageOf (β_of m) (β_of_pos m) (β_of_lt m) d.h d.p_ctrl d.N_mid v =
          stageOf (β_of m) (β_of_pos m) (β_of_lt m) d.h d.p_ctrl d.N_mid vp := by
        apply hst_step.2.2; intro i' b' c' hr' _
        rw [hrp] at hr'; cases hr'
        have hc'_eq : c' = c := changeMark_inj hca.symm
        rw [hc'_eq]; exact ⟨fun h => by omega, fun _ => by omega⟩
      rw [hst_eq]; unfold changePatch; rw [ite_eq_right hc3, hca]
      exact (sphModRev_laws (IsPlanar.of_left2 _) (IsPlanar.of_left2 _) (IsPlanar.of_left2 _)
        (markFrame_i_planar d.pg i b a ⟨0, by omega⟩) hdet.2 htr01 htr12
        (fun _ => hpass) d.p_ctrl _).2
  · have hst_eq : stageOf (β_of m) (β_of_pos m) (β_of_lt m) d.h d.p_ctrl d.N_mid v =
        stageOf (β_of m) (β_of_pos m) (β_of_lt m) d.h d.p_ctrl d.N_mid vp := by
      apply hst_step.2.2; intro i' b' c' hr' _
      exact ⟨fun _ => by omega, fun _ => by omega⟩
    have hpp : d.patch vp u = sphChart (d.pi.momDir vp) (frameOf d.pi.momDir d.bc.θ d.pg vp)
        (stageOf (β_of m) (β_of_pos m) (β_of_lt m) d.h d.p_ctrl d.N_mid vp u) := by
      unfold patch; rw [hrp]; dsimp only
      rw [dite_eq_left hltp, dite_eq_left ha3, ite_eq_right (by omega)]
    have hpc : d.patch v u = sphChart (d.pi.momDir v) (frameOf d.pi.momDir d.bc.θ d.pg v)
        (stageOf (β_of m) (β_of_pos m) (β_of_lt m) d.h d.p_ctrl d.N_mid vp u) := by
      unfold patch; rw [hrc, hst_eq]; dsimp only
      rw [dite_eq_left hltc, dite_eq_left ha3, ite_eq_right (by omega)]
    change ∃ t, d.patch vp u - d.patch v u = t • (d.pi.momDir vp - d.pi.momDir v)
    rw [hpp, hpc]
    have htr : frameOf d.pi.momDir d.bc.θ d.pg v =
        fun k => refl (d.pi.momDir vp) (d.pi.momDir v) (frameOf d.pi.momDir d.bc.θ d.pg vp k) := by
      have h := frameOf_transport d.pi.momDirSpec vp (by intro i' b' hsw; rw [hstep_vp] at hsw; exact hnsw i' b' hsw)
      rw [hstep_vp] at h; funext k; exact h k
    rw [htr]; exact sphChart_flat _

/-- Stage 2A2: Flat-wall momentum jump law at repair-mark transitions (`a = 3`, `mod K < 3`). -/
theorem flat_jump_repair (v : Vert m (markLapCount d.h d.N_mid)) (u : U m)
    (i : Fin m) (b : Bool)
    (hrp : mainRole ((stepPerm (markLapCount d.h d.N_mid)).symm v).1 = .mark i b ⟨3, by decide⟩)
    (hltp : ((stepPerm (markLapCount d.h d.N_mid)).symm v).2.val <
      markLapCount d.h d.N_mid (i, b, ⟨3, by decide⟩) * (gridOf m).K)
    (hmod3 : ((stepPerm (markLapCount d.h d.N_mid)).symm v).2.val % (gridOf m).K < 3)
    (hrc : mainRole v.1 = .mark i b ⟨3, by decide⟩)
    (hltc : v.2.val < markLapCount d.h d.N_mid (i, b, ⟨3, by decide⟩) * (gridOf m).K)
    (hmodc : v.2.val % (gridOf m).K = ((stepPerm (markLapCount d.h d.N_mid)).symm v).2.val % (gridOf m).K + 1) :
    ∃ t : ℝ, d.patch ((stepPerm (markLapCount d.h d.N_mid)).symm v) u - d.patch v u =
      t • (d.pi.momDir ((stepPerm (markLapCount d.h d.N_mid)).symm v) - d.pi.momDir v) := by
  have hK := (gridOf m).K_ge
  have hKpos : 0 < (gridOf m).K := by omega
  let N_lap := markLapCount d.h d.N_mid
  let vp := (stepPerm N_lap).symm v
  change mainRole vp.1 = .mark i b ⟨3, by decide⟩ at hrp
  change vp.2.val < N_lap (i, b, ⟨3, by decide⟩) * (gridOf m).K at hltp
  change vp.2.val % (gridOf m).K < 3 at hmod3
  change v.2.val % (gridOf m).K = vp.2.val % (gridOf m).K + 1 at hmodc
  have hmp1 : frameOf d.pi.momDir d.bc.θ d.pg vp =
      markFrame d.pg i b ⟨3, by decide⟩ ⟨vp.2.val % (gridOf m).K, Nat.mod_lt _ hKpos⟩ :=
    frameOf_eq_markFrame d.pi vp i b ⟨3, by decide⟩ hrp hltp
  have hmp2 : d.pi.momDir vp =
      d.pg.lapDir (markSite i b ⟨3, by decide⟩) ⟨vp.2.val % (gridOf m).K, Nat.mod_lt _ hKpos⟩ := by
    unfold PolyInput.momDir; rw [hrp]; dsimp only [pi, mkPoly]; rw [ite_eq_right hltp.ne]
  have hmc1 : frameOf d.pi.momDir d.bc.θ d.pg v =
      markFrame d.pg i b ⟨3, by decide⟩ ⟨v.2.val % (gridOf m).K, Nat.mod_lt _ hKpos⟩ :=
    frameOf_eq_markFrame d.pi v i b ⟨3, by decide⟩ hrc hltc
  have hmc2 : d.pi.momDir v =
      d.pg.lapDir (markSite i b ⟨3, by decide⟩) ⟨v.2.val % (gridOf m).K, Nat.mod_lt _ hKpos⟩ := by
    unfold PolyInput.momDir; rw [hrc]; dsimp only [pi, mkPoly]; rw [ite_eq_right hltc.ne]
  have htr01 := markFrame_transport d.pg i b ⟨3, by decide⟩ ⟨0, by omega⟩ (by dsimp only; omega)
  have htr12 := markFrame_transport d.pg i b ⟨3, by decide⟩ ⟨1, by omega⟩ (by dsimp only; omega)
  have htr23 := markFrame_transport d.pg i b ⟨3, by decide⟩ ⟨2, by omega⟩ (by dsimp only; omega)
  have hst_p := (stageOf_a3 (m := m) (β_of_pos m) (β_of_lt m) d.h d.p_ctrl d.N_mid i b).1 vp hrp
  have hst_c := (stageOf_a3 (m := m) (β_of_pos m) (β_of_lt m) d.h d.p_ctrl d.N_mid i b).1 v hrc
  have hne3 : ¬ ((⟨3, by decide⟩ : Fin 7).val ≠ 3) := by simp
  have hmod_cases : vp.2.val % (gridOf m).K = 0 ∨ vp.2.val % (gridOf m).K = 1 ∨
      vp.2.val % (gridOf m).K = 2 := by omega
  change ∃ t, d.patch vp u - d.patch v u = t • (d.pi.momDir vp - d.pi.momDir v)
  rcases hmod_cases with hm0 | hm1 | hm2
  · have hl0 : (⟨vp.2.val % (gridOf m).K, Nat.mod_lt _ hKpos⟩ : Fin (gridOf m).K) = ⟨0, by omega⟩ :=
      Fin.ext hm0
    have hl1 : (⟨v.2.val % (gridOf m).K, Nat.mod_lt _ hKpos⟩ : Fin (gridOf m).K) = ⟨1, by omega⟩ :=
      Fin.ext (by dsimp only; omega)
    have hmv0 : d.pi.momDir vp = d.pg.lapDir (markSite i b ⟨3, by decide⟩) ⟨0, by omega⟩ := by
      rw [hmp2, hl0]
    have hmv1 : d.pi.momDir v = d.pg.lapDir (markSite i b ⟨3, by decide⟩) ⟨1, by omega⟩ := by
      rw [hmc2, hl1]
    have hpp : d.patch vp u = sphChart (d.pg.lapDir (markSite i b ⟨3, by decide⟩) ⟨0, by omega⟩)
        (markFrame d.pg i b ⟨3, by decide⟩ ⟨0, by omega⟩) (stageMid (β_of m) (β_of_pos m) (β_of_lt m) i b d.h d.p_ctrl u) := by
      unfold patch; rw [hrp, hst_p]; dsimp only
      rw [dite_eq_left hltp, dite_eq_right hne3, ite_eq_right (by omega), ite_eq_right (by omega), hmv0, hmp1, hl0]
    have hpc : d.patch v u = sphRep1 (d.pg.lapDir (markSite i b ⟨3, by decide⟩) ⟨0, by omega⟩)
        (d.pg.lapDir (markSite i b ⟨3, by decide⟩) ⟨1, by omega⟩)
        (markFrame d.pg i b ⟨3, by decide⟩ ⟨1, by omega⟩) (d.a0 (i, b)) (d.H (i, b))
        (stageMid (β_of m) (β_of_pos m) (β_of_lt m) i b d.h d.p_ctrl u) := by
      unfold patch; rw [hrc, hst_c]; dsimp only
      rw [dite_eq_left hltc, dite_eq_right hne3, ite_eq_left (by omega)]
    rw [hmv0, hmv1, hpp, hpc]
    exact (sphRep_laws htr01 htr12 htr23 (d.hrep_bal (i, b)) _).1
  · have hl1 : (⟨vp.2.val % (gridOf m).K, Nat.mod_lt _ hKpos⟩ : Fin (gridOf m).K) = ⟨1, by omega⟩ :=
      Fin.ext hm1
    have hl2 : (⟨v.2.val % (gridOf m).K, Nat.mod_lt _ hKpos⟩ : Fin (gridOf m).K) = ⟨2, by omega⟩ :=
      Fin.ext (by dsimp only; omega)
    have hmv1 : d.pi.momDir vp = d.pg.lapDir (markSite i b ⟨3, by decide⟩) ⟨1, by omega⟩ := by
      rw [hmp2, hl1]
    have hmv2 : d.pi.momDir v = d.pg.lapDir (markSite i b ⟨3, by decide⟩) ⟨2, by omega⟩ := by
      rw [hmc2, hl2]
    have hpp : d.patch vp u = sphRep1 (d.pg.lapDir (markSite i b ⟨3, by decide⟩) ⟨0, by omega⟩)
        (d.pg.lapDir (markSite i b ⟨3, by decide⟩) ⟨1, by omega⟩)
        (markFrame d.pg i b ⟨3, by decide⟩ ⟨1, by omega⟩) (d.a0 (i, b)) (d.H (i, b))
        (stageMid (β_of m) (β_of_pos m) (β_of_lt m) i b d.h d.p_ctrl u) := by
      unfold patch; rw [hrp, hst_p]; dsimp only
      rw [dite_eq_left hltp, dite_eq_right hne3, ite_eq_left hm1]
    have hpc : d.patch v u = sphRep2 (d.pg.lapDir (markSite i b ⟨3, by decide⟩) ⟨2, by omega⟩)
        (d.pg.lapDir (markSite i b ⟨3, by decide⟩) ⟨3, by omega⟩)
        (markFrame d.pg i b ⟨3, by decide⟩ ⟨2, by omega⟩) (d.b0 (i, b)) (d.H (i, b))
        (stageMid (β_of m) (β_of_pos m) (β_of_lt m) i b d.h d.p_ctrl u) := by
      unfold patch; rw [hrc, hst_c]; dsimp only
      rw [dite_eq_left hltc, dite_eq_right hne3, ite_eq_right (by omega), ite_eq_left (by omega)]
    rw [hmv1, hmv2, hpp, hpc]
    exact (sphRep_laws htr01 htr12 htr23 (d.hrep_bal (i, b)) _).2.1
  · have hl2 : (⟨vp.2.val % (gridOf m).K, Nat.mod_lt _ hKpos⟩ : Fin (gridOf m).K) = ⟨2, by omega⟩ :=
      Fin.ext hm2
    have hl3 : (⟨v.2.val % (gridOf m).K, Nat.mod_lt _ hKpos⟩ : Fin (gridOf m).K) = ⟨3, by omega⟩ :=
      Fin.ext (by dsimp only; omega)
    have hmv2 : d.pi.momDir vp = d.pg.lapDir (markSite i b ⟨3, by decide⟩) ⟨2, by omega⟩ := by
      rw [hmp2, hl2]
    have hmv3 : d.pi.momDir v = d.pg.lapDir (markSite i b ⟨3, by decide⟩) ⟨3, by omega⟩ := by
      rw [hmc2, hl3]
    have hpp : d.patch vp u = sphRep2 (d.pg.lapDir (markSite i b ⟨3, by decide⟩) ⟨2, by omega⟩)
        (d.pg.lapDir (markSite i b ⟨3, by decide⟩) ⟨3, by omega⟩)
        (markFrame d.pg i b ⟨3, by decide⟩ ⟨2, by omega⟩) (d.b0 (i, b)) (d.H (i, b))
        (stageMid (β_of m) (β_of_pos m) (β_of_lt m) i b d.h d.p_ctrl u) := by
      unfold patch; rw [hrp, hst_p]; dsimp only
      rw [dite_eq_left hltp, dite_eq_right hne3, ite_eq_right (by omega), ite_eq_left hm2]
    have hpc : d.patch v u = sphChart (d.pg.lapDir (markSite i b ⟨3, by decide⟩) ⟨3, by omega⟩)
        (markFrame d.pg i b ⟨3, by decide⟩ ⟨3, by omega⟩) (stageMid (β_of m) (β_of_pos m) (β_of_lt m) i b d.h d.p_ctrl u) := by
      unfold patch; rw [hrc, hst_c]; dsimp only
      rw [dite_eq_left hltc, dite_eq_right hne3, ite_eq_right (by omega), ite_eq_right (by omega), hmv3, hmc1, hl3]
    rw [hmv2, hmv3, hpp, hpc]
    exact (sphRep_laws htr01 htr12 htr23 (d.hrep_bal (i, b)) _).2.2

/-- Stage 2A3: Flat-wall momentum jump law at all non-special non-switch vertices. -/
theorem flat_jump_plain (v : Vert m (markLapCount d.h d.N_mid))
    (hnsw : ∀ i b, mainRole v.1 ≠ .sw i b) (u : U m)
    (hnot_spec : ¬ ∃ (i : Fin m) (b : Bool) (a : Fin 7),
      mainRole ((stepPerm (markLapCount d.h d.N_mid)).symm v).1 = .mark i b a ∧
      ((stepPerm (markLapCount d.h d.N_mid)).symm v).2.val < markLapCount d.h d.N_mid (i, b, a) * (gridOf m).K ∧
      ((stepPerm (markLapCount d.h d.N_mid)).symm v).2.val % (gridOf m).K < 3) :
    ∃ t : ℝ, d.patch ((stepPerm (markLapCount d.h d.N_mid)).symm v) u - d.patch v u =
      t • (d.pi.momDir ((stepPerm (markLapCount d.h d.N_mid)).symm v) - d.pi.momDir v) := by
  have hK := (gridOf m).K_ge
  have hKpos : 0 < (gridOf m).K := by omega
  let N_lap := markLapCount d.h d.N_mid
  let vp := (stepPerm N_lap).symm v
  have hstep_vp : stepPerm N_lap vp = v := Equiv.apply_symm_apply _ _
  have hst_step := stageOf_step (m := m) (β_of_pos m) (β_of_lt m) d.hh d.p_ctrl d.hN_mid_pos vp
  dsimp only at hst_step; rw [hstep_vp] at hst_step
  have hnot_vp (i : Fin m) (b : Bool) (a : Fin 7) (hrp : mainRole vp.1 = .mark i b a)
      (hltp : vp.2.val < N_lap (i, b, a) * (gridOf m).K) : 3 ≤ vp.2.val % (gridOf m).K := by
    by_contra hlt3
    exact hnot_spec ⟨i, b, a, hrp, hltp, by change vp.2.val % (gridOf m).K < 3; omega⟩
  have hst_eq : stageOf (β_of m) (β_of_pos m) (β_of_lt m) d.h d.p_ctrl d.N_mid v =
      stageOf (β_of m) (β_of_pos m) (β_of_lt m) d.h d.p_ctrl d.N_mid vp := by
    apply hst_step.2.2; intro i b c hr' hlt'
    have hge3 := hnot_vp i b (changeMark c) hr' hlt'
    exact ⟨fun _ => by omega, fun _ => by omega⟩
  have hpp : d.patch vp u = sphChart (d.pi.momDir vp) (frameOf d.pi.momDir d.bc.θ d.pg vp)
      (stageOf (β_of m) (β_of_pos m) (β_of_lt m) d.h d.p_ctrl d.N_mid vp u) := by
    unfold patch
    cases hrp : mainRole vp.1 with
    | mark i b a =>
      dsimp only
      by_cases hltp : vp.2.val < N_lap (i, b, a) * (gridOf m).K
      · have hge3 := hnot_vp i b a hrp hltp
        rw [dite_eq_left hltp]
        split_ifs <;> first | rfl | omega
      · rw [dite_eq_right hltp]
    | _ => rfl
  have hpc : d.patch v u = sphChart (d.pi.momDir v) (frameOf d.pi.momDir d.bc.θ d.pg v)
      (stageOf (β_of m) (β_of_pos m) (β_of_lt m) d.h d.p_ctrl d.N_mid vp u) := by
    unfold patch; rw [hst_eq]
    cases hrc : mainRole v.1 with
    | mark i b a =>
      dsimp only
      by_cases hltc : v.2.val < N_lap (i, b, a) * (gridOf m).K
      · have hnot12 : v.2.val % (gridOf m).K ≠ 1 ∧ v.2.val % (gridOf m).K ≠ 2 := by
          rcases Nat.eq_zero_or_pos v.2.val with hv0 | hvpos
          · rw [hv0, Nat.zero_mod]; omega
          · have hvp_eq : vp = ⟨v.1, ⟨v.2.val - 1, lt_of_le_of_lt (Nat.sub_le _ _) v.2.isLt⟩⟩ := by
              dsimp only [vp]; rw [stepPerm_symm_eq, dite_eq_left hvpos]
            have hrp : mainRole vp.1 = .mark i b a := by rw [hvp_eq]; exact hrc
            have hltp : vp.2.val < N_lap (i, b, a) * (gridOf m).K := by rw [hvp_eq]; dsimp only; omega
            have hge3 := hnot_vp i b a hrp hltp
            rw [hvp_eq] at hge3; dsimp only at hge3
            have hdiv := Nat.div_add_mod (v.2.val - 1) (gridOf m).K
            have hmodlt := Nat.mod_lt (v.2.val - 1) hKpos
            by_cases hwrap : (v.2.val - 1) % (gridOf m).K + 1 < (gridOf m).K
            · have heq : v.2.val = ((v.2.val - 1) % (gridOf m).K + 1) + ((v.2.val - 1) / (gridOf m).K) * (gridOf m).K := by
                rw [mul_comm] at hdiv; omega
              have hm : v.2.val % (gridOf m).K = (v.2.val - 1) % (gridOf m).K + 1 := by
                conv_lhs => rw [heq]
                rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hwrap]
              omega
            · have heq : v.2.val = ((v.2.val - 1) / (gridOf m).K + 1) * (gridOf m).K := by
                rw [mul_comm] at hdiv; rw [add_mul, one_mul]; omega
              have hm : v.2.val % (gridOf m).K = 0 := by conv_lhs => rw [heq]; rw [Nat.mul_mod_left]
              omega
        rw [dite_eq_left hltc]
        split_ifs <;> first | rfl | omega
      · rw [dite_eq_right hltc]
    | _ => rfl
  change ∃ t, d.patch vp u - d.patch v u = t • (d.pi.momDir vp - d.pi.momDir v)
  rw [hpp, hpc]
  have htr : frameOf d.pi.momDir d.bc.θ d.pg v =
      fun k => refl (d.pi.momDir vp) (d.pi.momDir v) (frameOf d.pi.momDir d.bc.θ d.pg vp k) := by
    have h := frameOf_transport d.pi.momDirSpec vp (by intro i' b' hsw; rw [hstep_vp] at hsw; exact hnsw i' b' hsw)
    rw [hstep_vp] at h; funext k; exact h k
  rw [htr]; exact sphChart_flat _

/-- Stage 2A: Flat-wall momentum jump law at EVERY non-switch vertex `v`. -/
theorem flat_jump (v : Vert m (markLapCount d.h d.N_mid))
    (hnsw : ∀ i b, mainRole v.1 ≠ .sw i b) (u : U m) :
    ∃ t : ℝ, d.patch ((stepPerm (markLapCount d.h d.N_mid)).symm v) u - d.patch v u =
      t • (d.pi.momDir ((stepPerm (markLapCount d.h d.N_mid)).symm v) - d.pi.momDir v) := by
  have hK := (gridOf m).K_ge
  let N_lap := markLapCount d.h d.N_mid
  let vp := (stepPerm N_lap).symm v
  have hstep_vp : stepPerm N_lap vp = v := Equiv.apply_symm_apply _ _
  by_cases hspec_pair : ∃ (i : Fin m) (b : Bool) (a : Fin 7),
      mainRole vp.1 = .mark i b a ∧ vp.2.val < N_lap (i, b, a) * (gridOf m).K ∧
      vp.2.val % (gridOf m).K < 3
  · obtain ⟨i, b, a, hrp, hltp, hmod3⟩ := hspec_pair
    have hsc : slotCount N_lap vp.1 = N_lap (i, b, a) * (gridOf m).K + 1 := by unfold slotCount; rw [hrp]
    have hstay : vp.2.val + 1 < slotCount N_lap vp.1 := by omega
    have hv_eq : v = ⟨vp.1, ⟨vp.2.val + 1, hstay⟩⟩ := by
      rw [← hstep_vp]; change stepFun N_lap vp = _; unfold stepFun; rw [dite_eq_left hstay]
    have hmodc : v.2.val % (gridOf m).K = vp.2.val % (gridOf m).K + 1 := by
      rw [hv_eq]; dsimp only
      rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < (gridOf m).K), Nat.mod_eq_of_lt (by omega)]
    have hrc : mainRole v.1 = .mark i b a := by rw [hv_eq]; exact hrp
    have hltc : v.2.val < N_lap (i, b, a) * (gridOf m).K := by
      rw [hv_eq]; dsimp only
      by_contra hge
      have heq : vp.2.val + 1 = N_lap (i, b, a) * (gridOf m).K := by omega
      have h0 : (vp.2.val + 1) % (gridOf m).K = 0 := by rw [heq, Nat.mul_mod_left]
      rw [hv_eq] at hmodc; dsimp only at hmodc; omega
    by_cases ha3 : a.val ≠ 3
    · exact d.flat_jump_change v hnsw u i b a ha3 hrp hltp hmod3 hrc hltc hmodc
    · have ha3' : a = ⟨3, by decide⟩ := Fin.ext (by push Not at ha3; exact ha3)
      rw [ha3'] at hrp hltp hrc hltc
      exact d.flat_jump_repair v u i b hrp hltp hmod3 hrc hltc hmodc
  · exact d.flat_jump_plain v hnsw u hspec_pair

/-- Stage 3A: Fixed-vertex agreement between `d.pi` and `d.pi_base` (`isFixedMain v.1 = true`). -/
theorem fix_agree (v : Vert m (markLapCount d.h d.N_mid)) (hv : isFixedMain v.1 = true) (u : U m) :
    d.pi.lenOf v * inner ℝ (d.pi.velDir v) (d.patch v u) =
      d.pi_base.lenOf (fixedToBase d.N_mid v hv) *
        inner ℝ (d.pi_base.velDir (fixedToBase d.N_mid v hv))
          (d.patchFixed (fixedToBase d.N_mid v hv) u) := by
  let v' : Vert m (markLapCount d.h (fun _ => 1)) := fixedToBase d.N_mid v hv
  change d.pi.lenOf v * inner ℝ (d.pi.velDir v) (d.patch v u) =
    d.pi_base.lenOf v' * inner ℝ (d.pi_base.velDir v') (d.patchFixed v' u)
  have hlen_eq : d.pi.lenOf v = d.pi_base.lenOf v' := by
    unfold PolyInput.lenOf; dsimp only [v', fixedToBase]
    cases hr : mainRole v.1 with
    | mark i b a =>
      have ha3 : a.val ≠ 3 := by unfold isFixedMain at hv; rw [hr] at hv; simpa using hv
      have hNeq : markLapCount d.h d.N_mid (i, b, a) = markLapCount d.h (fun _ => 1) (i, b, a) := by
        unfold markLapCount; simp only [ite_eq_right ha3]
      dsimp only [pi, pi_base, mkPoly]
      by_cases hlt : v.2.val = markLapCount d.h (fun _ => 1) (i, b, a) * (gridOf m).K
      · have hlt1 : v.2.val = markLapCount d.h d.N_mid (i, b, a) * (gridOf m).K := by rw [hNeq]; exact hlt
        rw [ite_eq_left hlt1, ite_eq_left hlt, dite_eq_left ha3, dite_eq_left ha3, castMR_lenOut, castMR_lenOut]
      · have hlt1 : v.2.val ≠ markLapCount d.h d.N_mid (i, b, a) * (gridOf m).K := by rw [hNeq]; exact hlt
        rw [ite_eq_right hlt1, ite_eq_right hlt, dite_eq_left ha3, dite_eq_left ha3, castMR_lapEdgeLen, castMR_lapEdgeLen]
    | pflip _ => rfl
    | qbend _ _ _ => rfl
    | sw _ _ => rfl
    | plain =>
      dsimp only
      cases hrn : mainRole ((gridOf m).mainNext v.1) with
      | mark i b a =>
        have ha3 : a.val ≠ 3 := by
          unfold isFixedMain at hv; rw [hr, hrn] at hv; simpa using hv
        dsimp only [pi, pi_base, mkPoly]
        rw [dite_eq_left ha3, dite_eq_left ha3, castMR_lenIn, castMR_lenIn]
      | _ => rfl
  have hmom_eq : d.pi.momDir v = d.pi_base.momDir v' := by
    unfold PolyInput.momDir; dsimp only [v', fixedToBase]
    cases hr : mainRole v.1 with
    | mark i b a =>
      have ha3 : a.val ≠ 3 := by unfold isFixedMain at hv; rw [hr] at hv; simpa using hv
      have hNeq : markLapCount d.h d.N_mid (i, b, a) = markLapCount d.h (fun _ => 1) (i, b, a) := by
        unfold markLapCount; simp only [ite_eq_right ha3]
      dsimp only [pi, pi_base, mkPoly]
      by_cases hlt : v.2.val = markLapCount d.h (fun _ => 1) (i, b, a) * (gridOf m).K
      · have hlt1 : v.2.val = markLapCount d.h d.N_mid (i, b, a) * (gridOf m).K := by rw [hNeq]; exact hlt
        rw [ite_eq_left hlt1, ite_eq_left hlt, dite_eq_left ha3, dite_eq_left ha3, castMR_dirOut, castMR_dirOut]
      · have hlt1 : v.2.val ≠ markLapCount d.h d.N_mid (i, b, a) * (gridOf m).K := by rw [hNeq]; exact hlt
        rw [ite_eq_right hlt1, ite_eq_right hlt]
    | pflip _ => rfl
    | qbend _ _ _ => rfl
    | sw _ _ => rfl
    | plain =>
      dsimp only
      cases hrn : mainRole ((gridOf m).mainNext v.1) with
      | mark i b a =>
        have ha3 : a.val ≠ 3 := by
          unfold isFixedMain at hv; rw [hr, hrn] at hv; simpa using hv
        dsimp only [pi, pi_base, mkPoly]
        rw [dite_eq_left ha3, dite_eq_left ha3, castMR_dirIn, castMR_dirIn]
      | _ => rfl
  have hvel_eq : d.pi.velDir v = d.pi_base.velDir v' := by
    unfold PolyInput.velDir; dsimp only [v', fixedToBase]
    cases hr : mainRole v.1 with
    | mark i b a =>
      have ha3 : a.val ≠ 3 := by unfold isFixedMain at hv; rw [hr] at hv; simpa using hv
      have hNeq : markLapCount d.h d.N_mid (i, b, a) = markLapCount d.h (fun _ => 1) (i, b, a) := by
        unfold markLapCount; simp only [ite_eq_right ha3]
      dsimp only [pi, pi_base, mkPoly]
      by_cases hlt : v.2.val = markLapCount d.h (fun _ => 1) (i, b, a) * (gridOf m).K
      · have hlt1 : v.2.val = markLapCount d.h d.N_mid (i, b, a) * (gridOf m).K := by rw [hNeq]; exact hlt
        rw [ite_eq_left hlt1, ite_eq_left hlt, dite_eq_left ha3, dite_eq_left ha3, castMR_dirOut, castMR_dirOut]
      · have hlt1 : v.2.val ≠ markLapCount d.h d.N_mid (i, b, a) * (gridOf m).K := by rw [hNeq]; exact hlt
        rw [ite_eq_right hlt1, ite_eq_right hlt]
    | _ => exact hmom_eq
  have hfr_eq : frameOf d.pi.momDir d.bc.θ d.pg v = frameOf d.pi_base.momDir d.bc.θ d.pg v' := by
    funext j; unfold frameOf; dsimp only [v', fixedToBase]; rw [hmom_eq]
  have hst_eq : stageOf (β_of m) (β_of_pos m) (β_of_lt m) d.h d.p_ctrl d.N_mid v u =
      stageOf (β_of m) (β_of_pos m) (β_of_lt m) d.h d.p_ctrl (fun _ => 1) v' u := by
    unfold stageOf; dsimp only [v', fixedToBase]
    cases hr : mainRole v.1 with
    | mark i b a =>
      have ha3 : a.val ≠ 3 := by unfold isFixedMain at hv; rw [hr] at hv; simpa using hv
      have hNeq : markLapCount d.h d.N_mid (i, b, a) = markLapCount d.h (fun _ => 1) (i, b, a) := by
        unfold markLapCount; simp only [ite_eq_right ha3]
      dsimp only; rw [hNeq]
    | _ => rfl
  have hpat_eq : d.patch v u = d.patchFixed v' u := by
    unfold patch patchFixed; dsimp only [v', fixedToBase]; rw [hst_eq, hmom_eq, hfr_eq]
    cases hr : mainRole v.1 with
    | mark i b a =>
      have ha3 : a.val ≠ 3 := by unfold isFixedMain at hv; rw [hr] at hv; simpa using hv
      have hNeq : markLapCount d.h d.N_mid (i, b, a) = markLapCount d.h (fun _ => 1) (i, b, a) := by
        unfold markLapCount; simp only [ite_eq_right ha3]
      dsimp only; rw [hNeq]
      by_cases hlt : v.2.val < markLapCount d.h (fun _ => 1) (i, b, a) * (gridOf m).K
      · rw [dite_eq_left hlt, dite_eq_left hlt, dite_eq_left ha3, dite_eq_left ha3]
      · rw [dite_eq_right hlt, dite_eq_right hlt]
    | _ => rfl
  rw [hlen_eq, hvel_eq, hpat_eq]

/-- Stage 3B: Exact sum of the non-fixed middle-mark (`a = 3`) edges across all `2m` blocks! -/
theorem nonfix_sum (x : Circular.Param m) :
    ∑ v ∈ Finset.univ.filter (fun v : Vert m (markLapCount d.h d.N_mid) => ¬ isFixedMain v.1 = true),
      d.pi.lenOf v * inner ℝ (d.pi.velDir v) (d.patch v (select (labelOf (markLapCount d.h d.N_mid)) v x)) =
    ∑ ib : Fin m × Bool,
      (d.L_mid_total ib * radial (stageMid (β_of m) (β_of_pos m) (β_of_lt m) ib.1 ib.2 d.h d.p_ctrl (uBlock ib.1 ib.2 x)) +
        d.C_rep ib * d.H ib (stageMid (β_of m) (β_of_pos m) (β_of_lt m) ib.1 ib.2 d.h d.p_ctrl (uBlock ib.1 ib.2 x))) := by
  have hK := (gridOf m).K_ge
  have hKpos : 0 < (gridOf m).K := by omega
  let N_lap := markLapCount d.h d.N_mid
  let blkSet (ib : Fin m × Bool) : Finset (Vert m N_lap) :=
    Finset.univ.filter (fun v =>
      v.1 = (gridOf m).siteIdx (markSite ib.1 ib.2 ⟨3, by decide⟩) ∨
      v.1 = (gridOf m).mainPrev ((gridOf m).siteIdx (markSite ib.1 ib.2 ⟨3, by decide⟩)))
  have hdisj : PairwiseDisjoint (Finset.univ : Finset (Fin m × Bool)) blkSet := by
    rintro ⟨i1, b1⟩ _ ⟨i2, b2⟩ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]; intro v hv1 hv2
    have h1 := (Finset.mem_filter.mp hv1).2
    have h2 := (Finset.mem_filter.mp hv2).2
    apply hne
    rcases h1 with h1a | h1b <;> rcases h2 with h2a | h2b
    · have hm := congrArg mainRole (h1a.symm.trans h2a)
      rw [mainRole_markSite, mainRole_markSite] at hm; cases hm; rfl
    · have hm := congrArg mainRole (h1a.symm.trans h2b)
      rw [mainRole_markSite, prev_plain_of_mark i2 b2 ⟨3, by decide⟩] at hm; cases hm
    · have hm := congrArg mainRole (h1b.symm.trans h2a)
      rw [prev_plain_of_mark i1 b1 ⟨3, by decide⟩, mainRole_markSite] at hm; cases hm
    · have heq := congrArg (gridOf m).mainNext (h1b.symm.trans h2b)
      rw [(gridOf m).mainNext_mainPrev, (gridOf m).mainNext_mainPrev] at heq
      have hm := congrArg mainRole heq
      rw [mainRole_markSite, mainRole_markSite] at hm; cases hm; rfl
  have hbiUnion : Finset.univ.filter (fun v : Vert m N_lap => ¬ isFixedMain v.1 = true) =
      Finset.univ.biUnion blkSet := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.not_eq_true,
      Finset.mem_biUnion, blkSet, isFixedMain_eq_false_iff, Prod.exists]
  rw [hbiUnion, Finset.sum_biUnion hdisj]
  apply Finset.sum_congr rfl; rintro ⟨i, b⟩ _
  let ib : Fin m × Bool := (i, b)
  let p3 := (gridOf m).siteIdx (markSite i b ⟨3, by decide⟩)
  let p_prev := (gridOf m).mainPrev p3
  let y := stageMid (β_of m) (β_of_pos m) (β_of_lt m) i b d.h d.p_ctrl (uBlock i b x)
  have hsc_p3 : slotCount N_lap p3 = d.N_mid ib * (gridOf m).K + 1 := by
    unfold slotCount; rw [mainRole_markSite]; simp [N_lap, markLapCount, ib]
  let v_in : Vert m N_lap := ⟨p_prev, ⟨0, slotCount_pos _ _⟩⟩
  let v_out : Vert m N_lap := ⟨p3, ⟨d.N_mid ib * (gridOf m).K, by rw [hsc_p3]; omega⟩⟩
  let f_int (k : ℕ) (hk : k < d.N_mid ib * (gridOf m).K) : Vert m N_lap :=
    ⟨p3, ⟨k, by rw [hsc_p3]; omega⟩⟩
  have hN_eq : markLapCount d.h d.N_mid (i, b, ⟨3, by decide⟩) = d.N_mid ib := by
    dsimp only [markLapCount, ib]; norm_num
  have hmr_Cin : (d.pi.mr (i, b, ⟨3, by decide⟩)).Cin = (d.mr_mid i b).Cin := by
    dsimp only [pi, mkPoly]; rw [dite_eq_right (by simp), castMR_Cin]
  have hmr_Cout : (d.pi.mr (i, b, ⟨3, by decide⟩)).Cout = (d.mr_mid i b).Cout := by
    dsimp only [pi, mkPoly]; rw [dite_eq_right (by simp), castMR_Cout]
  have hmr_lap (k : ℕ) : (d.pi.mr (i, b, ⟨3, by decide⟩)).lapEdgeLen k = (d.mr_mid i b).lapEdgeLen k := by
    dsimp only [pi, mkPoly]; rw [dite_eq_right (by simp), castMR_lapEdgeLen]
  have hterm_in : d.pi.lenOf v_in * inner ℝ (d.pi.velDir v_in) (d.patch v_in (select (labelOf N_lap) v_in x)) =
      (d.mr_mid i b).lenIn * radial y := by
    have hsel : select (labelOf N_lap) v_in x = uBlock i b x := select_a3_block i b v_in (Or.inr rfl) x
    have hp_pl := prev_plain_of_mark i b ⟨3, by decide⟩
    have hst := (stageOf_a3 (m := m) (β_of_pos m) (β_of_lt m) d.h d.p_ctrl d.N_mid i b).2
    have hlen : d.pi.lenOf v_in = (d.mr_mid i b).lenIn := by
      unfold PolyInput.lenOf; dsimp only [v_in, p_prev]; rw [hp_pl]; dsimp only
      rw [(gridOf m).mainNext_mainPrev, mainRole_markSite]; dsimp only
      unfold MarkRealization.lenIn; rw [hmr_Cin]
    have hvel : d.pi.velDir v_in = d.pi.momDir v_in := by
      unfold PolyInput.velDir; dsimp only [v_in, p_prev]; rw [hp_pl]
    have hpat : d.patch v_in (uBlock i b x) =
        sphChart (d.pi.momDir v_in) (frameOf d.pi.momDir d.bc.θ d.pg v_in) y := by
      unfold patch; dsimp only [v_in, p_prev]; rw [hp_pl]; dsimp only
      change sphChart _ _ (stageOf (β_of m) (β_of_pos m) (β_of_lt m) d.h d.p_ctrl d.N_mid v_in (uBlock i b x)) = _
      rw [hst]
    rw [hsel, hlen, hvel, hpat, sphChart_inner_v (frameOf_ortho d.pi.momDirSpec v_in)]
  have hterm_out : d.pi.lenOf v_out * inner ℝ (d.pi.velDir v_out) (d.patch v_out (select (labelOf N_lap) v_out x)) =
      (d.mr_mid i b).lenOut * radial y := by
    have hsel : select (labelOf N_lap) v_out x = uBlock i b x := select_a3_block i b v_out (Or.inl rfl) x
    have hst := (stageOf_a3 (m := m) (β_of_pos m) (β_of_lt m) d.h d.p_ctrl d.N_mid i b).1 v_out (mainRole_markSite i b ⟨3, by decide⟩)
    have hlen : d.pi.lenOf v_out = (d.mr_mid i b).lenOut := by
      unfold PolyInput.lenOf; dsimp only [v_out, p3]; rw [mainRole_markSite]; dsimp only
      rw [ite_eq_left (by rw [hN_eq])]; unfold MarkRealization.lenOut; rw [hmr_Cout]
    have hvel : d.pi.velDir v_out = d.pi.momDir v_out := by
      unfold PolyInput.velDir PolyInput.momDir; dsimp only [v_out, p3]; rw [mainRole_markSite]; dsimp only
      rw [ite_eq_left (by rw [hN_eq]), ite_eq_left (by rw [hN_eq])]
    have hpat : d.patch v_out (uBlock i b x) =
        sphChart (d.pi.momDir v_out) (frameOf d.pi.momDir d.bc.θ d.pg v_out) y := by
      unfold patch; rw [hst]; dsimp only [v_out, p3]; rw [mainRole_markSite]; dsimp only
      rw [dite_eq_right (by rw [hN_eq]; exact lt_irrefl _)]
    rw [hsel, hlen, hvel, hpat, sphChart_inner_v (frameOf_ortho d.pi.momDirSpec v_out)]
  have hterm_int (k : ℕ) (hk : k < d.N_mid ib * (gridOf m).K) :
      d.pi.lenOf (f_int k hk) * inner ℝ (d.pi.velDir (f_int k hk))
        (d.patch (f_int k hk) (select (labelOf N_lap) (f_int k hk) x)) =
      (d.mr_mid i b).lapEdgeLen k * radial y +
      (if k % (gridOf m).K = 1 then
        (d.mr_mid i b).lapEdgeLen k * (d.a0 ib * (1 - inner ℝ (d.pg.lapDir (m := m) (markSite i b ⟨3, by decide⟩) ⟨1, by omega⟩)
          (d.pg.lapDir (markSite i b ⟨3, by decide⟩) ⟨0, by omega⟩)) * d.H ib y)
      else if k % (gridOf m).K = 2 then
        (d.mr_mid i b).lapEdgeLen k * (d.b0 ib * (1 - inner ℝ (d.pg.lapDir (m := m) (markSite i b ⟨3, by decide⟩) ⟨2, by omega⟩)
          (d.pg.lapDir (markSite i b ⟨3, by decide⟩) ⟨3, by omega⟩)) * d.H ib y)
      else 0) := by
    have hsel : select (labelOf N_lap) (f_int k hk) x = uBlock i b x :=
      select_a3_block i b (f_int k hk) (Or.inl rfl) x
    have hst := (stageOf_a3 (m := m) (β_of_pos m) (β_of_lt m) d.h d.p_ctrl d.N_mid i b).1 (f_int k hk) (mainRole_markSite i b ⟨3, by decide⟩)
    have hk' : k < markLapCount d.h d.N_mid (i, b, ⟨3, by decide⟩) * (gridOf m).K := by rwa [hN_eq]
    have hlen : d.pi.lenOf (f_int k hk) = (d.mr_mid i b).lapEdgeLen k := by
      unfold PolyInput.lenOf; dsimp only [f_int, p3]; rw [mainRole_markSite]; dsimp only
      rw [ite_eq_right hk'.ne]; exact hmr_lap k
    have hvel : d.pi.velDir (f_int k hk) = d.pg.lapDir (markSite i b ⟨3, by decide⟩) ⟨k % (gridOf m).K, Nat.mod_lt _ hKpos⟩ := by
      unfold PolyInput.velDir; dsimp only [f_int, p3]; rw [mainRole_markSite]; dsimp only
      rw [ite_eq_right hk'.ne]; exact congrFun (d.w_all_a3 i b) _
    have hmom : d.pi.momDir (f_int k hk) = d.pg.lapDir (markSite i b ⟨3, by decide⟩) ⟨k % (gridOf m).K, Nat.mod_lt _ hKpos⟩ := by
      unfold PolyInput.momDir; dsimp only [f_int, p3]; rw [mainRole_markSite]; dsimp only
      rw [ite_eq_right hk'.ne]
    rw [hsel, hlen]
    by_cases hm1 : k % (gridOf m).K = 1
    · rw [ite_eq_left hm1]
      have hpat : d.patch (f_int k hk) (uBlock i b x) =
          sphRep1 (d.pg.lapDir (markSite i b ⟨3, by decide⟩) ⟨0, by omega⟩)
            (d.pg.lapDir (markSite i b ⟨3, by decide⟩) ⟨1, by omega⟩)
            (markFrame d.pg i b ⟨3, by decide⟩ ⟨1, by omega⟩) (d.a0 ib) (d.H ib) y := by
        unfold patch; rw [hst]; dsimp only [f_int, p3]; rw [mainRole_markSite]; dsimp only
        rw [dite_eq_left hk', dite_eq_right (by simp), ite_eq_left hm1]
      have hv1 : d.pi.velDir (f_int k hk) = d.pg.lapDir (markSite i b ⟨3, by decide⟩) ⟨1, by omega⟩ := by
        rw [hvel]; exact congrArg _ (Fin.ext hm1)
      rw [hv1, hpat, sphRep1_inner (markFrame_ortho d.pg i b ⟨3, by decide⟩ ⟨1, by omega⟩)]; ring
    · rw [ite_eq_right hm1]
      by_cases hm2 : k % (gridOf m).K = 2
      · rw [ite_eq_left hm2]
        have hpat : d.patch (f_int k hk) (uBlock i b x) =
            sphRep2 (d.pg.lapDir (markSite i b ⟨3, by decide⟩) ⟨2, by omega⟩)
              (d.pg.lapDir (markSite i b ⟨3, by decide⟩) ⟨3, by omega⟩)
              (markFrame d.pg i b ⟨3, by decide⟩ ⟨2, by omega⟩) (d.b0 ib) (d.H ib) y := by
          unfold patch; rw [hst]; dsimp only [f_int, p3]; rw [mainRole_markSite]; dsimp only
          rw [dite_eq_left hk', dite_eq_right (by simp), ite_eq_right hm1, ite_eq_left hm2]
        have hv2 : d.pi.velDir (f_int k hk) = d.pg.lapDir (markSite i b ⟨3, by decide⟩) ⟨2, by omega⟩ := by
          rw [hvel]; exact congrArg _ (Fin.ext hm2)
        rw [hv2, hpat, sphRep2_inner (markFrame_ortho d.pg i b ⟨3, by decide⟩ ⟨2, by omega⟩)]; ring
      · rw [ite_eq_right hm2, add_zero]
        have hpat : d.patch (f_int k hk) (uBlock i b x) =
            sphChart (d.pi.momDir (f_int k hk)) (frameOf d.pi.momDir d.bc.θ d.pg (f_int k hk)) y := by
          unfold patch; rw [hst]; dsimp only [f_int, p3]; rw [mainRole_markSite]; dsimp only
          rw [dite_eq_left hk', dite_eq_right (by simp), ite_eq_right hm1, ite_eq_right hm2]
        rw [hvel, ← hmom, hpat, sphChart_inner_v (frameOf_ortho d.pi.momDirSpec (f_int k hk))]
  let S_int : Finset (Vert m N_lap) := (Finset.range (d.N_mid ib * (gridOf m).K)).attach.image
    (fun k => f_int k.1 (Finset.mem_range.mp k.2))
  have hvin_not_out : v_in ≠ v_out := by
    intro h1; have h2 := congrArg mainRole (congrArg Sigma.fst h1)
    dsimp only [v_in, v_out, p_prev, p3] at h2
    rw [prev_plain_of_mark i b ⟨3, by decide⟩, mainRole_markSite] at h2; cases h2
  have hvin_not_int : v_in ∉ S_int := by
    intro h1; obtain ⟨k, _, hk⟩ := Finset.mem_image.mp h1
    have h2 := congrArg mainRole (congrArg Sigma.fst hk)
    dsimp only [v_in, f_int, p_prev, p3] at h2
    rw [mainRole_markSite, prev_plain_of_mark i b ⟨3, by decide⟩] at h2; cases h2
  have hvout_not_int : v_out ∉ S_int := by
    intro h1; obtain ⟨k, _, hk⟩ := Finset.mem_image.mp h1
    have h2 : k.1 = d.N_mid ib * (gridOf m).K := congrArg (fun z : Vert m N_lap => z.2.val) hk
    have hlt := Finset.mem_range.mp k.2; omega
  have hblk_eq : blkSet ib = insert v_in (insert v_out S_int) := by
    ext v
    simp only [blkSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      S_int, Finset.mem_image, Finset.mem_attach, Subtype.exists, Finset.mem_range]
    constructor
    · rintro (h1 | h2)
      · have hvlt : v.2.val < d.N_mid ib * (gridOf m).K + 1 :=
          lt_of_lt_of_eq v.2.isLt (by rw [h1, hsc_p3])
        by_cases hlast : v.2.val = d.N_mid ib * (gridOf m).K
        · exact Or.inr (Or.inl (vert_ext h1 hlast))
        · exact Or.inr (Or.inr ⟨v.2.val, by omega, vert_ext h1.symm rfl⟩)
      · have hsc : slotCount N_lap p_prev = 1 := by unfold slotCount; rw [prev_plain_of_mark i b ⟨3, by decide⟩]
        have hvlt : v.2.val < 1 := lt_of_lt_of_eq v.2.isLt (by rw [h2, hsc])
        exact Or.inl (vert_ext h2 (by dsimp only [v_in]; omega))
    · rintro (rfl | rfl | ⟨k, hk, rfl⟩)
      · exact Or.inr rfl
      · exact Or.inl rfl
      · exact Or.inl rfl
  rw [hblk_eq, Finset.sum_insert (by simp [hvin_not_out, hvin_not_int]),
      Finset.sum_insert hvout_not_int, hterm_in, hterm_out]
  have hf_int_inj : ∀ a ∈ (Finset.range (d.N_mid ib * (gridOf m).K)).attach,
      ∀ b ∈ (Finset.range (d.N_mid ib * (gridOf m).K)).attach,
      f_int a.1 (Finset.mem_range.mp a.2) = f_int b.1 (Finset.mem_range.mp b.2) → a = b := by
    intro a _ b _ h; exact Subtype.ext (congrArg (fun z : Vert m N_lap => z.2.val) h)
  rw [Finset.sum_image hf_int_inj]
  have hint_sum :
      ∑ k ∈ (Finset.range (d.N_mid ib * (gridOf m).K)).attach,
        d.pi.lenOf (f_int k.1 (Finset.mem_range.mp k.2)) *
          inner ℝ (d.pi.velDir (f_int k.1 (Finset.mem_range.mp k.2)))
            (d.patch (f_int k.1 (Finset.mem_range.mp k.2)) (select (labelOf N_lap) (f_int k.1 (Finset.mem_range.mp k.2)) x)) =
      (d.mr_mid i b).totalLapLen * radial y + d.C_rep ib * d.H ib y := by
    have h1 :
        ∑ k ∈ (Finset.range (d.N_mid ib * (gridOf m).K)).attach,
          d.pi.lenOf (f_int k.1 (Finset.mem_range.mp k.2)) *
            inner ℝ (d.pi.velDir (f_int k.1 (Finset.mem_range.mp k.2)))
              (d.patch (f_int k.1 (Finset.mem_range.mp k.2)) (select (labelOf N_lap) (f_int k.1 (Finset.mem_range.mp k.2)) x)) =
        ∑ k ∈ Finset.range (d.N_mid ib * (gridOf m).K),
          ((d.mr_mid i b).lapEdgeLen k * radial y +
            (if k % (gridOf m).K = 1 then
              (d.mr_mid i b).lapEdgeLen k * (d.a0 ib * (1 - inner ℝ (d.pg.lapDir (m := m) (markSite i b ⟨3, by decide⟩) ⟨1, by omega⟩)
                (d.pg.lapDir (markSite i b ⟨3, by decide⟩) ⟨0, by omega⟩)) * d.H ib y)
            else 0) +
            (if k % (gridOf m).K = 2 then
              (d.mr_mid i b).lapEdgeLen k * (d.b0 ib * (1 - inner ℝ (d.pg.lapDir (m := m) (markSite i b ⟨3, by decide⟩) ⟨2, by omega⟩)
                (d.pg.lapDir (markSite i b ⟨3, by decide⟩) ⟨3, by omega⟩)) * d.H ib y)
            else 0)) := by
      rw [← Finset.sum_attach (Finset.range (d.N_mid ib * (gridOf m).K))]
      apply Finset.sum_congr rfl; intro k _
      rw [hterm_int k.1 (Finset.mem_range.mp k.2)]
      by_cases hm1 : k.1 % (gridOf m).K = 1
      · rw [ite_eq_left hm1, ite_eq_left hm1, ite_eq_right (by omega)]; ring
      · rw [ite_eq_right hm1, ite_eq_right hm1]; ring
    have hmod_sum (c0 : ℕ) (hc0 : c0 < (gridOf m).K) (f : ℕ → ℝ) :
        ∑ k ∈ Finset.range (d.N_mid ib * (gridOf m).K), (if k % (gridOf m).K = c0 then f k else 0) =
        ∑ r_idx ∈ Finset.range (d.N_mid ib), f (r_idx * (gridOf m).K + c0) := by
      induction d.N_mid ib with
      | zero => simp
      | succ n ih =>
        rw [Nat.succ_mul, Finset.sum_range_add, Finset.sum_range_succ, ih]
        congr 1
        rw [Finset.sum_eq_single c0]
        · rw [Nat.mul_comm n, Nat.mul_add_mod, Nat.mod_eq_of_lt hc0, ite_eq_left rfl, Nat.mul_comm]
        · intro j hj hne
          have hjlt := Finset.mem_range.mp hj
          rw [Nat.mul_comm n, Nat.mul_add_mod, Nat.mod_eq_of_lt hjlt, ite_eq_right hne]
        · intro hnot; exact absurd (Finset.mem_range.mpr hc0) hnot
    rw [h1, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul,
        hmod_sum 1 (by omega), hmod_sum 2 (by omega),
        ← Finset.sum_mul, ← Finset.sum_mul]
    unfold MarkRealization.totalLapLen C_rep; ring
  rw [hint_sum]; unfold L_mid_total; ring

/-- Stage 4A: OnWalls incidence and reflection law along `d.Q` and `B`. -/
theorem on_walls
    {G : Wall m (markLapCount d.h d.N_mid) → E m → ℝ}
    {B : Vert m (markLapCount d.h d.N_mid) → Submodule ℝ (E m)}
    (hFlat : ∀ v : Vert m (markLapCount d.h d.N_mid), (∀ i b, mainRole v.1 ≠ .sw i b) →
      (∃ c : ℝ, d.pi.momDir ((stepPerm (markLapCount d.h d.N_mid)).symm v) - d.pi.momDir v =
        c • d.pi.wallNormal (wallOf (markLapCount d.h d.N_mid) v)) ∧
      (∀ z : B v, G (wallOf (markLapCount d.h d.N_mid) v) (d.pi.Q0 v + z.val) = 0 ∧
        fderiv ℝ (G (wallOf (markLapCount d.h d.N_mid) v)) (d.pi.Q0 v + z.val) =
          innerSL ℝ (d.pi.wallNormal (wallOf (markLapCount d.h d.N_mid) v))))
    (hSw_G : ∀ (i : Fin m) (b : Bool),
      let v_sw : Vert m (markLapCount d.h d.N_mid) := ⟨(gridOf m).siteIdx (swSite i b), ⟨0, slotCount_pos _ _⟩⟩
      let φ := d.pg.mainAng ((gridOf m).siteIdx (swSite i b))
      let e : E m := left2 φ
      let w : E m := -dir2 φ
      let σ : ℝ := if b then 1 else -1
      ∀ᶠ U in 𝓝 (β_of m), ∀ z : B v_sw,
        G (wallOf (markLapCount d.h d.N_mid) v_sw) (d.pi.Q0 v_sw + d.pi.c_sw • swShift (β_of m) e w σ U + z.val) = 0 ∧
        fderiv ℝ (G (wallOf (markLapCount d.h d.N_mid) v_sw)) (d.pi.Q0 v_sw + d.pi.c_sw • swShift (β_of m) e w σ U + z.val) =
          (cos (U - β_of m))⁻¹ • innerSL ℝ (swNormal (β_of m) e w σ U)) :
    ∀ᶠ x in 𝓝 (0 : Circular.Param m), ∀ v : Vert m (markLapCount d.h d.N_mid),
      ContDiffAt ℝ ∞ (d.Q v) x ∧
      ∀ z : B v, G (wallOf (markLapCount d.h d.N_mid) v) (d.Q v x + z.val) = 0 ∧
        ∃ c : ℝ, pull (labelOf (markLapCount d.h d.N_mid)) (form ∘ d.patch) ((stepPerm (markLapCount d.h d.N_mid)).symm v) x -
          pull (labelOf (markLapCount d.h d.N_mid)) (form ∘ d.patch) v x =
          c • fderiv ℝ (G (wallOf (markLapCount d.h d.N_mid) v)) (d.Q v x + z.val) := by
  let N_lap := markLapCount d.h d.N_mid
  have hsw_ang_tend (i : Fin m) (b : Bool) : Tendsto (swAngleOf (m := m) (β_of m) i b) (𝓝 0) (𝓝 (β_of m)) := by
    have h0 : swAngleOf (m := m) (β_of m) i b 0 = β_of m := swAngleOf_zero (β_of m) i b
    simpa only [h0] using (swAngleOf_smooth (m := m) (β_of m) i b).self_of_nhds.continuousAt.tendsto
  have hsinβ : sin (β_of m) ≠ 0 :=
    (sin_pos_of_pos_of_lt_pi (β_of_pos m) (by linarith [β_of_lt m, pi_pos])).ne'
  have hsw_all : ∀ᶠ x in 𝓝 (0 : Circular.Param m), ∀ (i : Fin m) (b : Bool),
      ContDiffAt ℝ ∞ (swAngleOf (β_of m) i b) x ∧
      ContDiffAt ℝ ∞ (swShift (β_of m) (left2 (m := m) (d.pg.mainAng ((gridOf m).siteIdx (swSite i b))))
        (-dir2 (d.pg.mainAng ((gridOf m).siteIdx (swSite i b)))) (if b then 1 else -1)) (swAngleOf (β_of m) i b x) ∧
      cos (swAngleOf (β_of m) i b x - β_of m) ≠ 0 ∧
      (let v_sw : Vert m N_lap := ⟨(gridOf m).siteIdx (swSite i b), ⟨0, slotCount_pos _ _⟩⟩
       ∀ z : B v_sw,
         G (wallOf N_lap v_sw) (d.pi.Q0 v_sw + d.pi.c_sw • swShift (β_of m)
           (left2 (d.pg.mainAng ((gridOf m).siteIdx (swSite i b))))
           (-dir2 (d.pg.mainAng ((gridOf m).siteIdx (swSite i b)))) (if b then 1 else -1)
           (swAngleOf (β_of m) i b x) + z.val) = 0 ∧
         fderiv ℝ (G (wallOf N_lap v_sw)) (d.pi.Q0 v_sw + d.pi.c_sw • swShift (β_of m)
           (left2 (d.pg.mainAng ((gridOf m).siteIdx (swSite i b))))
           (-dir2 (d.pg.mainAng ((gridOf m).siteIdx (swSite i b)))) (if b then 1 else -1)
           (swAngleOf (β_of m) i b x) + z.val) =
           (cos (swAngleOf (β_of m) i b x - β_of m))⁻¹ • innerSL ℝ (swNormal (β_of m)
             (left2 (d.pg.mainAng ((gridOf m).siteIdx (swSite i b))))
             (-dir2 (d.pg.mainAng ((gridOf m).siteIdx (swSite i b)))) (if b then 1 else -1)
             (swAngleOf (β_of m) i b x))) := by
    rw [eventually_all]; intro i; rw [eventually_all]; intro b
    have hcos_cont : Continuous (fun U : ℝ => cos (U - β_of m)) :=
      Real.continuous_cos.comp (continuous_id.sub continuous_const)
    have hcos_ne : ∀ᶠ U in 𝓝 (β_of m), cos (U - β_of m) ≠ 0 :=
      hcos_cont.continuousAt.eventually_ne (by simp)
    have hsh_sm : ∀ᶠ U in 𝓝 (β_of m), ContDiffAt ℝ ∞ (swShift (β_of m)
        (left2 (m := m) (d.pg.mainAng ((gridOf m).siteIdx (swSite i b))))
        (-dir2 (d.pg.mainAng ((gridOf m).siteIdx (swSite i b)))) (if b then 1 else -1)) U := by
      have h : ContDiff ℝ ∞ (swShift (β_of m)
          (left2 (m := m) (d.pg.mainAng ((gridOf m).siteIdx (swSite i b))))
          (-dir2 (d.pg.mainAng ((gridOf m).siteIdx (swSite i b)))) (if b then 1 else -1)) := by
        unfold swShift swF swFp swNormal swTangent; fun_prop
      exact Filter.Eventually.of_forall fun U => h.contDiffAt
    filter_upwards [swAngleOf_smooth (β_of m) i b, (hsw_ang_tend i b).eventually hsh_sm,
      (hsw_ang_tend i b).eventually hcos_ne, (hsw_ang_tend i b).eventually (hSw_G i b)]
      with x h1 h2 h3 h4
    exact ⟨h1, h2, h3, h4⟩
  have hjumps := eventually_all.mpr fun i : Fin m => switch_jump_and_shift d.pi i
  filter_upwards [hsw_all, hjumps] with x hx_sw hx_jmp v
  cases hr : mainRole v.1 with
  | sw i b =>
    have hv_eq : v = ⟨(gridOf m).siteIdx (swSite i b), ⟨0, slotCount_pos _ _⟩⟩ := by
      have hp := (mainRole_eq_sw_iff v.1 i b).mp hr
      have hsc : slotCount N_lap v.1 = 1 := by unfold slotCount; rw [hr]
      have hvlt : v.2.val < 1 := lt_of_lt_of_eq v.2.isLt hsc
      exact vert_ext hp (by dsimp only; omega)
    subst hv_eq
    obtain ⟨hang_sm, hsh_sm, hcos_ne, hG_sw⟩ := hx_sw i b
    constructor
    · have hQ_eq : d.Q ⟨(gridOf m).siteIdx (swSite i b), ⟨0, slotCount_pos _ _⟩⟩ =
          fun y => d.pi.Q0 ⟨(gridOf m).siteIdx (swSite i b), ⟨0, slotCount_pos _ _⟩⟩ +
            d.pi.c_sw • swShift (β_of m) (left2 (d.pg.mainAng ((gridOf m).siteIdx (swSite i b))))
              (-dir2 (d.pg.mainAng ((gridOf m).siteIdx (swSite i b)))) (if b then 1 else -1)
              (swAngleOf (β_of m) i b y) := by
        funext y; unfold Q; rw [mainRole_swSite i b]
      rw [hQ_eq]
      exact (contDiffAt_const (c := d.pi.Q0 ⟨(gridOf m).siteIdx (swSite i b), ⟨0, slotCount_pos _ _⟩⟩)).add
        ((contDiffAt_const (c := d.pi.c_sw)).smul (hsh_sm.comp x hang_sm))
    · intro z
      obtain ⟨hGz, hfd⟩ := hG_sw z
      have hQx : d.Q ⟨(gridOf m).siteIdx (swSite i b), ⟨0, slotCount_pos _ _⟩⟩ x =
          d.pi.Q0 ⟨(gridOf m).siteIdx (swSite i b), ⟨0, slotCount_pos _ _⟩⟩ +
            d.pi.c_sw • swShift (β_of m) (left2 (d.pg.mainAng ((gridOf m).siteIdx (swSite i b))))
              (-dir2 (d.pg.mainAng ((gridOf m).siteIdx (swSite i b)))) (if b then 1 else -1)
              (swAngleOf (β_of m) i b x) := by unfold Q; rw [mainRole_swSite i b]
      rw [hQx]
      refine ⟨hGz, ?_⟩
      rw [hfd]
      let v_sw : Vert m N_lap := ⟨(gridOf m).siteIdx (swSite i b), ⟨0, slotCount_pos _ _⟩⟩
      have hst_sw := stageOf_switch (m := m) (β_of_pos m) (β_of_lt m) d.h d.p_ctrl d.N_mid i b
      have hp_v : d.patch v_sw = sphChart (d.pi.momDir v_sw) (frameOf d.pi.momDir d.bc.θ d.pg v_sw) := by
        funext u; unfold patch; rw [hst_sw.1, id_eq, mainRole_swSite i b]
      have hp_prev : d.patch ((stepPerm N_lap).symm v_sw) =
          sphChart (d.pi.momDir ((stepPerm N_lap).symm v_sw))
            (frameOf d.pi.momDir d.bc.θ d.pg ((stepPerm N_lap).symm v_sw)) := by
        have hprev_pl : mainRole ((stepPerm N_lap).symm v_sw).1 = .plain := by
          have h1 : ((stepPerm N_lap).symm v_sw).1 = (gridOf m).mainPrev v_sw.1 := by
            rw [stepPerm_symm_eq, dite_eq_right (by change ¬ 0 < 0; omega)]
          rw [h1]; exact prev_plain_of_sw' i b
        funext u; unfold patch; rw [hst_sw.2, id_eq, hprev_pl]
      have hpull : pull (labelOf N_lap) (form ∘ d.patch) ((stepPerm N_lap).symm v_sw) x -
          pull (labelOf N_lap) (form ∘ d.patch) v_sw x =
          innerSL ℝ (d.patch ((stepPerm N_lap).symm v_sw) (select (labelOf N_lap) ((stepPerm N_lap).symm v_sw) x) -
            d.patch v_sw (select (labelOf N_lap) v_sw x)) := by
        ext y; simp [pull, form]
      rw [hpull, hp_v, hp_prev]
      cases b
      · obtain ⟨hA, -, -⟩ := hx_jmp i
        change _ = _ • swNormal (β_of m) _ _ _ (swAngleOf (β_of m) i false x) at hA
        rw [hA, map_smul]
        refine ⟨cos (swAngleOf (β_of m) i false x - β_of m) *
          (rho i (uTrue x) * (2 * sin (β_of m + angle i (uTrue x) - angle i (uBlock i false x)))), ?_⟩
        rw [smul_smul]
        congr 1
        field_simp [hcos_ne]
      · obtain ⟨-, hB, -⟩ := hx_jmp i
        change _ = _ • swNormal (β_of m) _ _ _ (swAngleOf (β_of m) i true x) at hB
        rw [hB, map_smul]
        refine ⟨cos (swAngleOf (β_of m) i true x - β_of m) *
          (rho i (uTrue x) * (2 * sin (β_of m + angle i (uBlock i false x) + angle i (uTrue x)))), ?_⟩
        rw [smul_smul]
        congr 1
        field_simp [hcos_ne]
  | _ =>
    have hnsw : ∀ i b, mainRole v.1 ≠ .sw i b := fun i b h => by rw [hr] at h; cases h
    have hQ_const : d.Q v = fun _ => d.pi.Q0 v := by
      funext y; unfold Q
      cases hr' : mainRole v.1 with
      | sw i b => exact absurd hr' (hnsw i b)
      | _ => rfl
    rw [hQ_const]
    refine ⟨contDiffAt_const, fun z => ?_⟩
    obtain ⟨⟨c_par, hpar⟩, hflat_G⟩ := hFlat v hnsw
    obtain ⟨hGz, hfd⟩ := hflat_G z
    refine ⟨hGz, ?_⟩
    rw [hfd]
    let u := select (labelOf N_lap) v x
    have hsel_eq : select (labelOf N_lap) ((stepPerm N_lap).symm v) x = u :=
      select_labelOf_nonSwitch hnsw x
    have hpull : pull (labelOf N_lap) (form ∘ d.patch) ((stepPerm N_lap).symm v) x -
        pull (labelOf N_lap) (form ∘ d.patch) v x =
        innerSL ℝ (d.patch ((stepPerm N_lap).symm v) u - d.patch v u) := by
      ext y
      change inner ℝ (d.patch ((stepPerm N_lap).symm v) (select (labelOf N_lap) ((stepPerm N_lap).symm v) x)) y -
        inner ℝ (d.patch v (select (labelOf N_lap) v x)) y =
        inner ℝ (d.patch ((stepPerm N_lap).symm v) u - d.patch v u) y
      rw [hsel_eq, inner_sub_left]
    rw [hpull]
    obtain ⟨t, ht⟩ := d.flat_jump v hnsw u
    exact ⟨t * c_par, by rw [ht, hpar, smul_smul, map_smul]⟩

/-- Stage 4B1: Fixed-vertex action sum equals `C_fixed + ∑ ib, R_fixed ib (uBlock ib x)`. -/
theorem fix_sum (x : Circular.Param m) :
    let N_lap := markLapCount d.h d.N_mid
    let C_fixed : ℝ :=
      ∑ v ∈ Finset.univ.filter (fun v : Vert m (markLapCount d.h (fun _ => 1)) => isFixedMain v.1 = true),
        d.pi_base.lenOf v * inner ℝ (d.pi_base.velDir v) (d.patchFixed v 0)
    ∑ v ∈ Finset.univ.filter (fun v : Vert m N_lap => isFixedMain v.1 = true),
      d.pi.lenOf v * inner ℝ (d.pi.velDir v) (d.patch v (select (labelOf N_lap) v x)) =
    C_fixed + ∑ ib : Fin m × Bool, d.R_fixed ib (uBlock ib.1 ib.2 x) := by
  intro N_lap C_fixed
  have hbi :
      ∑ v ∈ Finset.univ.filter (fun v : Vert m N_lap => isFixedMain v.1 = true),
        d.pi.lenOf v * inner ℝ (d.pi.velDir v) (d.patch v (select (labelOf N_lap) v x)) =
      ∑ v ∈ Finset.univ.filter (fun v : Vert m (markLapCount d.h (fun _ => 1)) => isFixedMain v.1 = true),
        d.pi_base.lenOf v * inner ℝ (d.pi_base.velDir v)
          (d.patchFixed v (uBlock (fixedBlockOf v.1).1 (fixedBlockOf v.1).2 x)) := by
    refine Finset.sum_bij (fun v hv => fixedToBase (h := d.h) d.N_mid v (Finset.mem_filter.mp hv).2)
      (fun v hv => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hv).2⟩)
      (fun v₁ _ v₂ _ h => by
        have hp : v₁.1 = v₂.1 := by simpa only [fixedToBase] using congrArg Sigma.fst h
        have hk : v₁.2.val = v₂.2.val := by
          simpa only [fixedToBase] using
            congrArg (fun w : Vert m (markLapCount d.h (fun _ => 1)) => w.2.val) h
        exact vert_ext hp hk)
      (fun w hw =>
        ⟨⟨w.1, ⟨w.2.val, lt_of_lt_of_eq w.2.isLt (slotCount_fixed_eq d.N_mid (Finset.mem_filter.mp hw).2).symm⟩⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hw).2⟩, vert_ext rfl rfl⟩)
      (fun v hv => by
        rw [select_fixedBlockOf v x]
        exact d.fix_agree v (Finset.mem_filter.mp hv).2
          (uBlock (fixedBlockOf v.1).1 (fixedBlockOf v.1).2 x))
  rw [hbi]
  have hsplit_zero :
      ∑ v ∈ Finset.univ.filter (fun v : Vert m (markLapCount d.h (fun _ => 1)) => isFixedMain v.1 = true),
        d.pi_base.lenOf v * inner ℝ (d.pi_base.velDir v)
          (d.patchFixed v (uBlock (fixedBlockOf v.1).1 (fixedBlockOf v.1).2 x)) =
      C_fixed + ∑ v ∈ Finset.univ.filter (fun v : Vert m (markLapCount d.h (fun _ => 1)) => isFixedMain v.1 = true),
        d.pi_base.lenOf v * (inner ℝ (d.pi_base.velDir v)
          (d.patchFixed v (uBlock (fixedBlockOf v.1).1 (fixedBlockOf v.1).2 x)) -
          inner ℝ (d.pi_base.velDir v) (d.patchFixed v 0)) := by
    dsimp only [C_fixed]; rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro v _; ring
  rw [hsplit_zero]; apply congrArg (C_fixed + ·)
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun v : Vert m (markLapCount d.h (fun _ => 1)) => fixedBlockOf v.1)
    (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
  apply Finset.sum_congr rfl; intro ib _
  unfold R_fixed S_fixed
  rw [Finset.filter_filter]
  apply Finset.sum_congr rfl; intro v hv
  rw [(Finset.mem_filter.mp hv).2.2]

/-- Stage 4B2: Exact constancy of the total action near `0`. -/
theorem const_action
    (hH_eq : ∀ ib : Fin m × Bool, ∀ y : U m,
      d.H ib y = (-(d.L_mid_total ib - d.M_0) / d.C_rep ib) * (radial y - 1) +
        (-1 / d.C_rep ib) * d.R_fixed ib (d.stageMid_inv ib y))
    (hC_pos : ∀ ib : Fin m × Bool, 0 < d.C_rep ib) :
    ∃ C : ℝ, ∀ᶠ x in 𝓝 (0 : Circular.Param m),
      action (stepPerm (markLapCount d.h d.N_mid))
        (fun v => pull (labelOf (markLapCount d.h d.N_mid)) (form ∘ d.patch) v x)
        (fun v => d.Q v x) = C := by
  let N_lap := markLapCount d.h d.N_mid
  let C_fixed : ℝ :=
    ∑ v ∈ Finset.univ.filter (fun v : Vert m (markLapCount d.h (fun _ => 1)) => isFixedMain v.1 = true),
      d.pi_base.lenOf v * inner ℝ (d.pi_base.velDir v) (d.patchFixed v 0)
  refine ⟨C_fixed + ∑ ib : Fin m × Bool, d.L_mid_total ib, ?_⟩
  have hpair_tend : Tendsto (fun x : Circular.Param m => (uTrue x, uFalse x)) (𝓝 0) (𝓝 0) := by
    have hc : Continuous (fun x : Circular.Param m => (uTrue x, uFalse x)) :=
      uTrue_continuous.prodMk (continuous_pi fun k => continuous_apply (k, false))
    have h0 : (uTrue (m := m) 0, uFalse (m := m) 0) = 0 := Prod.ext (by ext; rfl) (by ext; rfl)
    simpa only [h0] using hc.tendsto 0
  have hgrand := hpair_tend.eventually (swGrand_cancel (m := m) (β_of_pos m) (β_of_lt m))
  have htcost := eventually_all.mpr fun ib : Fin m × Bool =>
    (uBlock_tendsto ib.1 ib.2).eventually (swTarget_cost (β_of_pos m) (β_of_lt m) ib.1 ib.2)
  have hrun := eventually_all.mpr fun ib : Fin m × Bool =>
    (uBlock_tendsto ib.1 ib.2).eventually (swExact_run_odd (β_of_pos m) (β_of_lt m) ib.1 ib.2 d.hh)
  have hinv_ev := eventually_all.mpr fun ib : Fin m × Bool =>
    (uBlock_tendsto ib.1 ib.2).eventually (d.hinv_left ib)
  have hjmp_ev := eventually_all.mpr fun i : Fin m => switch_jump_and_shift d.pi i
  filter_upwards [hgrand, htcost, hrun, hinv_ev, hjmp_ev] with x hx_gr hx_tc hx_run hx_inv hx_jmp
  rw [action_shift (stepPerm N_lap) (fun v => pull (labelOf N_lap) (form ∘ d.patch) v x) d.pi.Q0 (fun v => d.Q v x)]
  have hsw_sum : ∑ v : Vert m N_lap,
      (pull (labelOf N_lap) (form ∘ d.patch) ((stepPerm N_lap).symm v) x -
        pull (labelOf N_lap) (form ∘ d.patch) v x) (d.Q v x - d.pi.Q0 v) =
      ∑ ib : Fin m × Bool, d.M_0 * (1 - radial (stageMid (β_of m) (β_of_pos m) (β_of_lt m) ib.1 ib.2 d.h d.p_ctrl (uBlock ib.1 ib.2 x))) := by
    let f_sw (p : Fin m × Bool) : Vert m N_lap :=
      ⟨(gridOf m).siteIdx (swSite p.1 p.2), ⟨0, slotCount_pos _ _⟩⟩
    have hf_inj : Injective f_sw := by
      intro ⟨i1, b1⟩ ⟨i2, b2⟩ h1
      have h2 := congrArg mainRole (congrArg Sigma.fst h1)
      rw [mainRole_swSite, mainRole_swSite] at h2; cases h2; rfl
    have hzero_other : ∀ v : Vert m N_lap, v ∉ Finset.univ.image f_sw →
        (pull (labelOf N_lap) (form ∘ d.patch) ((stepPerm N_lap).symm v) x -
          pull (labelOf N_lap) (form ∘ d.patch) v x) (d.Q v x - d.pi.Q0 v) = 0 := by
      intro v hv
      have hnsw : ∀ i b, mainRole v.1 ≠ .sw i b := by
        intro i b hr; apply hv
        refine Finset.mem_image.mpr ⟨(i, b), Finset.mem_univ _, ?_⟩
        have hp := (mainRole_eq_sw_iff v.1 i b).mp hr
        have hsc : slotCount N_lap v.1 = 1 := by unfold slotCount; rw [hr]
        exact vert_ext hp.symm (by have := v.2.isLt; dsimp only [f_sw]; omega)
      have hQe : d.Q v x = d.pi.Q0 v := by
        unfold Q; cases hr : mainRole v.1 with
        | sw i b => exact absurd hr (hnsw i b)
        | _ => rfl
      rw [hQe, sub_self, map_zero]
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image f_sw)) (fun v _ hv => hzero_other v hv),
        Finset.sum_image (fun a _ b _ h => hf_inj h), Fintype.sum_prod_type]
    have hpair_sw (i : Fin m) :
        ∑ b : Bool, (pull (labelOf N_lap) (form ∘ d.patch) ((stepPerm N_lap).symm (f_sw (i, b))) x -
          pull (labelOf N_lap) (form ∘ d.patch) (f_sw (i, b)) x) (d.Q (f_sw (i, b)) x - d.pi.Q0 (f_sw (i, b))) =
        d.pi.c_sw * rho i (uTrue x) * swH (β_of m) (angle i (uBlock i false x)) (β_of m + angle i (uTrue x)) := by
      rw [Fintype.sum_bool, add_comm]
      have heval (b : Bool) :
          (pull (labelOf N_lap) (form ∘ d.patch) ((stepPerm N_lap).symm (f_sw (i, b))) x -
            pull (labelOf N_lap) (form ∘ d.patch) (f_sw (i, b)) x) (d.Q (f_sw (i, b)) x - d.pi.Q0 (f_sw (i, b))) =
          inner ℝ (sphChart (d.pi.momDir ((stepPerm N_lap).symm (f_sw (i, b))))
              (frameOf d.pi.momDir d.bc.θ d.pg ((stepPerm N_lap).symm (f_sw (i, b))))
              (select (labelOf N_lap) ((stepPerm N_lap).symm (f_sw (i, b))) x) -
            sphChart (d.pi.momDir (f_sw (i, b))) (frameOf d.pi.momDir d.bc.θ d.pg (f_sw (i, b)))
              (select (labelOf N_lap) (f_sw (i, b)) x))
            (d.pi.c_sw • swShift (β_of m) (left2 (d.pg.mainAng ((gridOf m).siteIdx (swSite i b))))
              (-dir2 (d.pg.mainAng ((gridOf m).siteIdx (swSite i b)))) (if b then 1 else -1)
              (swAngleOf (β_of m) i b x)) := by
        have hst_sw := stageOf_switch (m := m) (β_of_pos m) (β_of_lt m) d.h d.p_ctrl d.N_mid i b
        have hp_v : d.patch (f_sw (i, b)) = sphChart (d.pi.momDir (f_sw (i, b))) (frameOf d.pi.momDir d.bc.θ d.pg (f_sw (i, b))) := by
          funext u; unfold patch; dsimp only [f_sw]; rw [hst_sw.1, id_eq, mainRole_swSite i b]
        have hp_prev : d.patch ((stepPerm N_lap).symm (f_sw (i, b))) =
            sphChart (d.pi.momDir ((stepPerm N_lap).symm (f_sw (i, b))))
              (frameOf d.pi.momDir d.bc.θ d.pg ((stepPerm N_lap).symm (f_sw (i, b)))) := by
          have hprev_pl : mainRole ((stepPerm N_lap).symm (f_sw (i, b))).1 = .plain := by
            have h1 : ((stepPerm N_lap).symm (f_sw (i, b))).1 = (gridOf m).mainPrev (f_sw (i, b)).1 := by
              rw [stepPerm_symm_eq, dite_eq_right (by change ¬ 0 < 0; omega)]
            rw [h1]; exact prev_plain_of_sw' i b
          funext u; unfold patch; rw [hst_sw.2, id_eq, hprev_pl]
        have hQdiff : d.Q (f_sw (i, b)) x - d.pi.Q0 (f_sw (i, b)) =
            d.pi.c_sw • swShift (β_of m) (left2 (d.pg.mainAng ((gridOf m).siteIdx (swSite i b))))
              (-dir2 (d.pg.mainAng ((gridOf m).siteIdx (swSite i b)))) (if b then 1 else -1)
              (swAngleOf (β_of m) i b x) := by
          unfold Q; dsimp only [f_sw]; rw [mainRole_swSite i b, add_sub_cancel_left]
        rw [hQdiff]; simp only [sub_apply, pull, Function.comp_apply, form,
          innerSL_apply_apply, hp_v, hp_prev, ← inner_sub_left]
      rw [heval false, heval true]
      have h22 := (hx_jmp i).2.2
      change _ = d.pi.c_sw * rho i (uTrue x) * swH (β_of m) (angle i (uBlock i false x)) (β_of m + angle i (uTrue x)) at h22
      simpa only [Bool.false_eq_true, ↓reduceIte] using h22
    calc ∑ i : Fin m, ∑ b : Bool, (pull (labelOf N_lap) (form ∘ d.patch) ((stepPerm N_lap).symm (f_sw (i, b))) x -
            pull (labelOf N_lap) (form ∘ d.patch) (f_sw (i, b)) x) (d.Q (f_sw (i, b)) x - d.pi.Q0 (f_sw (i, b)))
        = ∑ i : Fin m, d.pi.c_sw * (rho i (uTrue x) * swH (β_of m) (angle i (uBlock i false x)) (β_of m + angle i (uTrue x))) := by
            apply Finset.sum_congr rfl; intro i _; rw [hpair_sw i, mul_assoc]
      _ = d.pi.c_sw * ∑ i : Fin m, rho i (uTrue x) * swH (β_of m) (angle i (uBlock i false x)) (β_of m + angle i (uTrue x)) := by
            rw [← Finset.mul_sum]
      _ = d.pi.c_sw * ∑ i : Fin m, (swDeficit (β_of m) (β_of_pos m) (β_of_lt m) i false (uBlock i false x) +
            swDeficit (β_of m) (β_of_pos m) (β_of_lt m) i true (uBlock i true x)) := by
            congr 1; exact hx_gr.symm
      _ = ∑ i : Fin m, (d.pi.c_sw * (swCentral (β_of m) m * (1 - radial (swTarget (β_of m) (β_of_pos m) (β_of_lt m) i false (uBlock i false x)))) +
            d.pi.c_sw * (swCentral (β_of m) m * (1 - radial (swTarget (β_of m) (β_of_pos m) (β_of_lt m) i true (uBlock i true x))))) := by
            rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _
            rw [← hx_tc (i, false), ← hx_tc (i, true), mul_add]
      _ = ∑ ib : Fin m × Bool, d.M_0 * (1 - radial (stageMid (β_of m) (β_of_pos m) (β_of_lt m) ib.1 ib.2 d.h d.p_ctrl (uBlock ib.1 ib.2 x))) := by
            rw [Fintype.sum_prod_type]; apply Finset.sum_congr rfl; intro i _
            rw [Fintype.sum_bool, add_comm]
            have hr0 : stageMid (β_of m) (β_of_pos m) (β_of_lt m) i false d.h d.p_ctrl (uBlock i false x) =
                swTarget (β_of m) (β_of_pos m) (β_of_lt m) i false (uBlock i false x) := hx_run (i, false)
            have hr1 : stageMid (β_of m) (β_of_pos m) (β_of_lt m) i true d.h d.p_ctrl (uBlock i true x) =
                swTarget (β_of m) (β_of_pos m) (β_of_lt m) i true (uBlock i true x) := hx_run (i, true)
            rw [hr0, hr1]
            have hc : d.pi.c_sw * swCentral (β_of m) m = d.M_0 :=
              div_mul_cancel₀ d.M_0 (swCentral_pos (β_of_pos m) (β_of_lt m) m).ne'
            rw [← mul_assoc, ← mul_assoc, hc]
  have hbase_eq : action (stepPerm N_lap) (fun v => pull (labelOf N_lap) (form ∘ d.patch) v x) d.pi.Q0 =
      ∑ v : Vert m N_lap, d.pi.lenOf v * inner ℝ (d.pi.velDir v) (d.patch v (select (labelOf N_lap) v x)) := by
    unfold action
    apply Finset.sum_congr rfl; intro v _
    simp only [pull, Function.comp_apply, form, innerSL_apply_apply]
    have hch := (d.pi.chord_eq v).2
    change d.pi.Q0 (stepPerm N_lap v) - d.pi.Q0 v = d.pi.lenOf v • d.pi.velDir v at hch
    rw [hch, inner_smul_right, real_inner_comm (d.pi.velDir v)]
  rw [hsw_sum, hbase_eq]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun v : Vert m N_lap => isFixedMain v.1 = true)]
  rw [d.fix_sum x, d.nonfix_sum x]
  have hcancel_ib (ib : Fin m × Bool) :
      d.R_fixed ib (uBlock ib.1 ib.2 x) +
      (d.L_mid_total ib * radial (stageMid (β_of m) (β_of_pos m) (β_of_lt m) ib.1 ib.2 d.h d.p_ctrl (uBlock ib.1 ib.2 x)) +
        d.C_rep ib * d.H ib (stageMid (β_of m) (β_of_pos m) (β_of_lt m) ib.1 ib.2 d.h d.p_ctrl (uBlock ib.1 ib.2 x))) +
      d.M_0 * (1 - radial (stageMid (β_of m) (β_of_pos m) (β_of_lt m) ib.1 ib.2 d.h d.p_ctrl (uBlock ib.1 ib.2 x))) =
      d.L_mid_total ib := by
    let y := stageMid (β_of m) (β_of_pos m) (β_of_lt m) ib.1 ib.2 d.h d.p_ctrl (uBlock ib.1 ib.2 x)
    have hH_val : d.H ib y =
        (-(d.L_mid_total ib - d.M_0) / d.C_rep ib) * (radial y - 1) +
          (-1 / d.C_rep ib) * d.R_fixed ib (uBlock ib.1 ib.2 x) := by
      rw [hH_eq ib y, hx_inv ib]
    have hCne := (hC_pos ib).ne'
    change d.R_fixed ib (uBlock ib.1 ib.2 x) + (d.L_mid_total ib * radial y + d.C_rep ib * d.H ib y) +
      d.M_0 * (1 - radial y) = d.L_mid_total ib
    rw [hH_val]; field_simp [hCne]; ring
  calc (C_fixed + ∑ ib : Fin m × Bool, d.R_fixed ib (uBlock ib.1 ib.2 x) +
          ∑ ib : Fin m × Bool, (d.L_mid_total ib * radial (stageMid (β_of m) (β_of_pos m) (β_of_lt m) ib.1 ib.2 d.h d.p_ctrl (uBlock ib.1 ib.2 x)) +
            d.C_rep ib * d.H ib (stageMid (β_of m) (β_of_pos m) (β_of_lt m) ib.1 ib.2 d.h d.p_ctrl (uBlock ib.1 ib.2 x)))) +
        ∑ ib : Fin m × Bool, d.M_0 * (1 - radial (stageMid (β_of m) (β_of_pos m) (β_of_lt m) ib.1 ib.2 d.h d.p_ctrl (uBlock ib.1 ib.2 x)))
      = C_fixed + ∑ ib : Fin m × Bool,
          (d.R_fixed ib (uBlock ib.1 ib.2 x) +
            (d.L_mid_total ib * radial (stageMid (β_of m) (β_of_pos m) (β_of_lt m) ib.1 ib.2 d.h d.p_ctrl (uBlock ib.1 ib.2 x)) +
              d.C_rep ib * d.H ib (stageMid (β_of m) (β_of_pos m) (β_of_lt m) ib.1 ib.2 d.h d.p_ctrl (uBlock ib.1 ib.2 x))) +
            d.M_0 * (1 - radial (stageMid (β_of m) (β_of_pos m) (β_of_lt m) ib.1 ib.2 d.h d.p_ctrl (uBlock ib.1 ib.2 x)))) := by
          simp only [Finset.sum_add_distrib]; ring
    _ = C_fixed + ∑ ib : Fin m × Bool, d.L_mid_total ib := by
          congr 1; exact Finset.sum_congr rfl fun ib _ => hcancel_ib ib

/-- Stage 4C: Assemble everything via `build_convex_family` -> `Admits d.F`. -/
theorem to_admits
    (hH_eq : ∀ ib : Fin m × Bool, ∀ y : U m,
      d.H ib y = (-(d.L_mid_total ib - d.M_0) / d.C_rep ib) * (radial y - 1) +
        (-1 / d.C_rep ib) * d.R_fixed ib (d.stageMid_inv ib y))
    (hC_pos : ∀ ib : Fin m × Bool, 0 < d.C_rep ib) :
    Admits d.F := by
  let N_lap := markLapCount d.h d.N_mid
  obtain ⟨G, B, hW_sm, hW_conv, hW_0, hW_sep, hQ_inj, hW_z, hW_le, hW_lt, hdim, hFlat, hSw_G⟩ :=
    d.pi.build_walls
  exact build_convex_family d.hF_sm (stepPerm_isCycleOn N_lap) (labels_step N_lap)
    d.realized hW_sm hW_conv hW_0
    (fun wall v hv => by rw [d.Q_zero]; exact hW_sep wall v hv)
    (fun u v huv => hQ_inj (by dsimp only at huv; rwa [d.Q_zero, d.Q_zero] at huv))
    (wallOf_step_ne N_lap)
    (fun v => by rw [d.Q_zero]; exact hW_z v)
    (fun u v => by rw [d.Q_zero, d.Q_zero]; exact hW_le u v)
    (fun u v huv => by rw [d.Q_zero, d.Q_zero]; exact hW_lt u v huv)
    (d.on_walls hFlat hSw_G) hdim
    (fun v => by rw [d.Q_zero, d.Q_zero]; exact ⟨d.pi.lenOf v, d.pi.chord_eq v⟩)
    (d.const_action hH_eq hC_pos)

end T1Data

end AssemblyData

/-! ### Parameter Selection & Final Proof of `theorem_1` -/

section MainProof

variable {m : ℕ} [NeZero m]

theorem admits_near_round (m : ℕ) [NeZero m] (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ F : Gauge (m + 1), SmoothNorm F ∧ Circular.Close k ε F ∧ Admits F := by
  classical
  have hK := (gridOf m).K_ge
  have hKpos : 0 < (gridOf m).K := by omega
  have hβ0 := β_of_pos m
  have hβ1 := β_of_lt m
  -- Step 1: Fix `pg`, `r`, `bc`, `mm`, and choose `h ≥ 1`, `p_ctrl`, `mr_ch`.
  obtain ⟨pg⟩ := PerturbedGrid.exists (gridOf m)
  obtain ⟨r, hr_pos, hsep, hmain_out, hlap_out⟩ := reserve_special_axes pg
  obtain ⟨bc⟩ := exists_bend_choice pg hmain_out
  obtain ⟨mm⟩ := exists_mark_margin bc hmain_out
  have hex_mr (i : Fin m) (b : Bool) (c : Fin 6) :=
    exists_mark_realization pg (markSite i b (changeMark c)) mm.hδ_pos
  choose ε_w hεw_pos hmk_change using hex_mr
  have hctrl_lim : Tendsto (fun h : ℕ => Circular.control (2 * h + 1)) atTop (𝓝 0) :=
    Circular.control_limit.comp (tendsto_atTop_atTop.mpr fun N => ⟨N, fun n hn => by omega⟩)
  have hall_p : ∀ᶠ p : Control in 𝓝 0,
      (∀ (i : Fin m) (b : Bool) (c : Fin 6),
        Ready r k ε (pg.lapDir (markSite i b (changeMark c)) ⟨1, by omega⟩)
          (changePatch pg (β_of m) hβ0 hβ1 i b c p) ∧
        ‖normal (pg.lapDir (markSite i b (changeMark c)) ⟨1, by omega⟩)
            (changePatch pg (β_of m) hβ0 hβ1 i b c p) 0 -
          pg.lapDir (markSite i b (changeMark c)) ⟨1, by omega⟩‖ < ε_w i b c ∧
        (∀ᶠ u in 𝓝 (0 : U m), ContDiffAt ℝ ∞ (swMult (m := m) (β_of m) hβ0 hβ1 i b (changeMove c) p) u)) ∧
      (∀ (i : Fin m) (b : Bool) (w : Move),
        Regular (swChangeSlot (m := m) (β_of m) hβ0 hβ1 i b w p)) := by
    have h1 : ∀ᶠ p : Control in 𝓝 0, ∀ (i : Fin m) (b : Bool) (c : Fin 6),
        Ready r k ε (pg.lapDir (markSite i b (changeMark c)) ⟨1, by omega⟩)
          (changePatch pg (β_of m) hβ0 hβ1 i b c p) ∧
        ‖normal (pg.lapDir (markSite i b (changeMark c)) ⟨1, by omega⟩)
            (changePatch pg (β_of m) hβ0 hβ1 i b c p) 0 -
          pg.lapDir (markSite i b (changeMark c)) ⟨1, by omega⟩‖ < ε_w i b c ∧
        (∀ᶠ u in 𝓝 (0 : U m), ContDiffAt ℝ ∞ (swMult (m := m) (β_of m) hβ0 hβ1 i b (changeMove c) p) u) := by
      rw [eventually_all]; intro i; rw [eventually_all]; intro b; rw [eventually_all]; intro c
      have hdef := changePatch_deform pg hβ0 hβ1 i b c
      have hlim_ball : ∀ᶠ p : Control in 𝓝 0,
          ‖normal (pg.lapDir (markSite i b (changeMark c)) ⟨1, by omega⟩)
              (changePatch pg (β_of m) hβ0 hβ1 i b c p) 0 -
            pg.lapDir (markSite i b (changeMark c)) ⟨1, by omega⟩‖ < ε_w i b c := by
        filter_upwards [hdef.center_limit.eventually (Metric.ball_mem_nhds _ (hεw_pos i b c))] with p hp
        simpa [Metric.mem_ball, dist_eq_norm] using hp
      have hmult_ev : ∀ᶠ p : Control in 𝓝 0,
          ∀ᶠ u in 𝓝 (0 : U m), ContDiffAt ℝ ∞ (swMult (m := m) (β_of m) hβ0 hβ1 i b (changeMove c) p) u := by
        have ht : Tendsto (fun p : Control => (p, (0 : U m))) (𝓝 0) (𝓝 0) :=
          tendsto_id.prodMk_nhds tendsto_const_nhds
        filter_upwards [ht.eventually (eventually_eventually_nhds.mpr
          (swMult_near (m := m) hβ0 hβ1 i b (changeMove c)))] with p hp
        have hv : Tendsto (fun u : U m => (p, u)) (𝓝 0) (𝓝 (p, 0)) :=
          tendsto_const_nhds.prodMk_nhds tendsto_id
        exact (hv.eventually hp).mono fun u hu => hu.comp u (contDiffAt_const.prodMk contDiffAt_id)
      exact (hdef.ready hr_pos k hε).and (hlim_ball.and hmult_ev)
    have h2 : ∀ᶠ p : Control in 𝓝 0, ∀ (i : Fin m) (b : Bool) (w : Move),
        Regular (swChangeSlot (m := m) (β_of m) hβ0 hβ1 i b w p) := by
      rw [eventually_all]; intro i; rw [eventually_all]; intro b
      filter_upwards [swChange_regular (m := m) hβ0 hβ1 i b .grow,
        swChange_regular (m := m) hβ0 hβ1 i b .bend,
        swChange_regular (m := m) hβ0 hβ1 i b .shrink,
        swChange_regular (m := m) hβ0 hβ1 i b .idle] with p h1 h2 h3 h4 w
      cases w <;> assumption
    exact h1.and h2
  obtain ⟨h, hh, ⟨hchange_props, hreg_sw⟩⟩ :=
    ((eventually_ge_atTop 1).and (hctrl_lim.eventually hall_p)).exists
  let p_ctrl : Control := Circular.control (2 * h + 1)
  have hready_ch (i : Fin m) (b : Bool) (c : Fin 6) := (hchange_props i b c).1
  have hclose_ch (i : Fin m) (b : Bool) (c : Fin 6) := (hchange_props i b c).2.1
  have hmult_ch (i : Fin m) (b : Bool) (c : Fin 6) := (hchange_props i b c).2.2
  let w_ch (i : Fin m) (b : Bool) (c : Fin 6) : Fin (gridOf m).K → E m :=
    fun l =>
      if l.val = 1 then
        normal (pg.lapDir (markSite i b (changeMark c)) ⟨1, by omega⟩)
          (changePatch pg (β_of m) hβ0 hβ1 i b c p_ctrl) 0
      else pg.lapDir (markSite i b (changeMark c)) l
  have hw_ch_mr (i : Fin m) (b : Bool) (c : Fin 6) :
      Nonempty (MarkRealization pg (markSite i b (changeMark c))
        (markLapCount h (fun _ => 1) (i, b, changeMark c)) (w_ch i b c) mm.δ) := by
    apply hmk_change i b c (w_ch i b c)
    · intro l; dsimp only [w_ch]; split_ifs
      · exact changePatch_normal_planar pg hβ0 hβ1 i b c
          (hmult_ch i b c).self_of_nhds (hready_ch i b c).1
      · exact IsPlanar.of_left2 _
    · dsimp only [w_ch]; simp
    · dsimp only [w_ch]; rw [ite_eq_right (by omega)]
    · intro l; dsimp only [w_ch]; split_ifs with hl1
      · have hl_eq : l = ⟨1, by omega⟩ := Fin.ext hl1
        rw [hl_eq]; exact hclose_ch i b c
      · rw [sub_self, norm_zero]; exact hεw_pos i b c
    · dsimp only [markLapCount]; split_ifs <;> omega
  let mr_ch (i : Fin m) (b : Bool) (c : Fin 6) := Classical.choice (hw_ch_mr i b c)
  let w_all : (Fin m × Bool × Fin 7) → Fin (gridOf m).K → E m := fun t =>
    if ha : t.2.2.val ≠ 3 then w_ch t.1 t.2.1 (toChange t.2.2 ha)
    else pg.lapDir (markSite t.1 t.2.1 t.2.2)
  have hw_all_ch (i : Fin m) (b : Bool) (c : Fin 6) : w_all (i, b, changeMark c) = w_ch i b c := by
    have hne : (changeMark c).val ≠ 3 := changeMark_ne_three c
    dsimp only [w_all]; rw [dite_eq_left hne, toChange_changeMark]
  have hw_all_a3 (i : Fin m) (b : Bool) : w_all (i, b, ⟨3, by decide⟩) = pg.lapDir (markSite i b ⟨3, by decide⟩) := by
    dsimp only [w_all]; rw [dite_eq_right (by simp)]
  -- Step 2: Construct `stageMid_inv`, `pi_base`, `R_fixed`, and `Critical (R_fixed ib ∘ stageMid_inv ib)`.
  have hstageMid_reg (i : Fin m) (b : Bool) : Regular (stageMid (m := m) (β_of m) hβ0 hβ1 i b h p_ctrl) := by
    have hiter (w k) : Regular (swIter (m := m) (β_of m) hβ0 hβ1 i b w p_ctrl k) := by
      induction k with
      | zero => exact reg_id
      | succ n ih =>
        have : swIter (m := m) (β_of m) hβ0 hβ1 i b w p_ctrl (n + 1) =
            swChangeSlot (β_of m) hβ0 hβ1 i b w p_ctrl ∘ swIter (β_of m) hβ0 hβ1 i b w p_ctrl n := by
          funext u; exact Function.iterate_succ_apply' _ n u
        rw [this]; exact (hreg_sw i b w).comp ih
    exact (hiter .shrink h).comp ((hreg_sw i b .bend).comp (hiter .grow h))
  choose stageMid_inv hinv_reg hinv_left _ using fun ib : Fin m × Bool => (hstageMid_reg ib.1 ib.2).inverse
  have hmr_mid_dummy_ex (i : Fin m) (b : Bool) :=
    exists_mark_realization_mid pg (markSite i b ⟨3, by decide⟩) mm.hδ_pos (N_lap := 1) le_rfl
  let mr_mid_dummy (i : Fin m) (b : Bool) := (hmr_mid_dummy_ex i b).choose
  let pi_base : PolyInput pg r :=
    { bc := bc, mm := mm, hmain_out := hmain_out, hlap_out := hlap_out,
      N_lap := markLapCount h (fun _ => 1), w_mark := w_all,
      mr := fun t =>
        if ha : t.2.2.val ≠ 3 then
          castMR (congrArg (markSite t.1 t.2.1) (changeMark_toChange t.2.2 ha))
            (by rw [changeMark_toChange t.2.2 ha])
            (by rw [← hw_all_ch, changeMark_toChange t.2.2 ha])
            (mr_ch t.1 t.2.1 (toChange t.2.2 ha))
        else
          have ha3 : t.2.2 = ⟨3, by decide⟩ := Fin.ext (by push Not at ha; exact ha)
          castMR (congrArg (markSite t.1 t.2.1) ha3.symm)
            (by rcases t with ⟨i, b, a⟩; dsimp only at ha3 ⊢; rw [ha3]; simp [markLapCount])
            (by rcases t with ⟨i, b, a⟩; dsimp only at ha3 ⊢; rw [ha3]; exact (hw_all_a3 i b).symm)
            (mr_mid_dummy t.1 t.2.1),
      c_sw := 1, hc_sw := one_pos }
  let patchFixed (v : Vert m (markLapCount h (fun _ => 1))) (u : U m) : E m :=
    let st := stageOf (β_of m) hβ0 hβ1 h p_ctrl (fun _ => 1) v u
    match mainRole v.1 with
    | .mark i b a =>
      if _hlt : v.2.val < markLapCount h (fun _ => 1) (i, b, a) * (gridOf m).K then
        if ha : a.val ≠ 3 then
          if v.2.val % (gridOf m).K = 1 then
            changePatch pg (β_of m) hβ0 hβ1 i b (toChange a ha) p_ctrl st
          else sphChart (pi_base.momDir v) (frameOf pi_base.momDir bc.θ pg v) st
        else sphChart (pi_base.momDir v) (frameOf pi_base.momDir bc.θ pg v) st
      else sphChart (pi_base.momDir v) (frameOf pi_base.momDir bc.θ pg v) st
    | _ => sphChart (pi_base.momDir v) (frameOf pi_base.momDir bc.θ pg v) st
  have hcrit_edge (v : Vert m (markLapCount h (fun _ => 1))) (hf : isFixedMain v.1 = true) :
      Critical (fun u => inner ℝ (pi_base.velDir v) (patchFixed v u) -
        inner ℝ (pi_base.velDir v) (patchFixed v 0)) := by
    have hst_reg : Regular (stageOf (β_of m) hβ0 hβ1 h p_ctrl (fun _ => 1) v) :=
      stageOf_regular hβ0 hβ1 hreg_sw v
    have hchart_case (hvel : pi_base.velDir v = pi_base.momDir v)
        (hpf : patchFixed v = sphChart (pi_base.momDir v) (frameOf pi_base.momDir bc.θ pg v) ∘
          stageOf (β_of m) hβ0 hβ1 h p_ctrl (fun _ => 1) v) :
        Critical (fun u => inner ℝ (pi_base.velDir v) (patchFixed v u) -
          inner ℝ (pi_base.velDir v) (patchFixed v 0)) := by
      have hortho := frameOf_ortho pi_base.momDirSpec v
      have heq : (fun u => inner ℝ (pi_base.velDir v) (patchFixed v u) -
          inner ℝ (pi_base.velDir v) (patchFixed v 0)) =
          (fun y => radial y - 1) ∘ stageOf (β_of m) hβ0 hβ1 h p_ctrl (fun _ => 1) v := by
        funext u
        rw [hvel, hpf, Function.comp_apply, Function.comp_apply, sphChart_inner_v hortho,
            sphChart_inner_v hortho, hst_reg.zero, radial_zero]; rfl
      rw [heq]
      exact critical_comp_regular critical_radial_sub_one hst_reg
    cases hr : mainRole v.1 with
    | mark i b a =>
      have ha3 : a.val ≠ 3 := by unfold isFixedMain at hf; rw [hr] at hf; simpa using hf
      by_cases hlt : v.2.val < markLapCount h (fun _ => 1) (i, b, a) * (gridOf m).K
      · by_cases hmod1 : v.2.val % (gridOf m).K = 1
        · let c := toChange a ha3
          have hca : changeMark c = a := changeMark_toChange a ha3
          have hpf : patchFixed v = changePatch pg (β_of m) hβ0 hβ1 i b c p_ctrl ∘
              stageOf (β_of m) hβ0 hβ1 h p_ctrl (fun _ => 1) v := by
            funext u; dsimp only [patchFixed]; rw [hr]; dsimp only
            rw [dite_eq_left hlt, dite_eq_left ha3, ite_eq_left hmod1]; rfl
          have hvel : pi_base.velDir v =
              normal (pg.lapDir (markSite i b (changeMark c)) ⟨1, by omega⟩)
                (changePatch pg (β_of m) hβ0 hβ1 i b c p_ctrl) 0 := by
            unfold PolyInput.velDir; rw [hr]; dsimp only [pi_base]
            rw [ite_eq_right hlt.ne]; dsimp only [w_all]; rw [dite_eq_left ha3]
            dsimp only [w_ch]; rw [ite_eq_left hmod1]
          have heq : (fun u => inner ℝ (pi_base.velDir v) (patchFixed v u) -
              inner ℝ (pi_base.velDir v) (patchFixed v 0)) =
              (fun y => inner ℝ (normal (pg.lapDir (markSite i b (changeMark c)) ⟨1, by omega⟩)
                (changePatch pg (β_of m) hβ0 hβ1 i b c p_ctrl) 0) (changePatch pg (β_of m) hβ0 hβ1 i b c p_ctrl y) -
                inner ℝ (normal (pg.lapDir (markSite i b (changeMark c)) ⟨1, by omega⟩)
                (changePatch pg (β_of m) hβ0 hβ1 i b c p_ctrl) 0) (changePatch pg (β_of m) hβ0 hβ1 i b c p_ctrl 0)) ∘
              stageOf (β_of m) hβ0 hβ1 h p_ctrl (fun _ => 1) v := by
            funext u; rw [hvel, hpf, Function.comp_apply, Function.comp_apply, hst_reg.zero]; rfl
          rw [heq]
          exact critical_comp_regular
            (critical_inner_immersed (changePatch_smooth pg hβ0 hβ1 i b c (hmult_ch i b c))
              (hready_ch i b c).1) hst_reg
        · apply hchart_case
          · unfold PolyInput.velDir PolyInput.momDir; rw [hr]; dsimp only [pi_base]
            rw [ite_eq_right hlt.ne, ite_eq_right hlt.ne, ← changeMark_toChange a ha3, hw_all_ch]
            dsimp only [w_ch]; rw [ite_eq_right hmod1]
          · funext u; dsimp only [patchFixed]; rw [hr]; dsimp only
            rw [dite_eq_left hlt, dite_eq_left ha3, ite_eq_right hmod1]; rfl
      · apply hchart_case
        · have hN : v.2.val = markLapCount h (fun _ => 1) (i, b, a) * (gridOf m).K := by
            have hvlt := v.2.isLt
            have hsc : slotCount (markLapCount h (fun _ => 1)) v.1 = markLapCount h (fun _ => 1) (i, b, a) * (gridOf m).K + 1 := by
              unfold slotCount; rw [hr]
            omega
          unfold PolyInput.velDir PolyInput.momDir; rw [hr]; dsimp only [pi_base]
          rw [ite_eq_left hN, ite_eq_left hN]
        · funext u; dsimp only [patchFixed]; rw [hr]; dsimp only; rw [dite_eq_right hlt]; rfl
    | pflip _ =>
      exact hchart_case (by unfold PolyInput.velDir; rw [hr]) (by funext u; dsimp only [patchFixed]; rw [hr]; rfl)
    | qbend _ _ _ =>
      exact hchart_case (by unfold PolyInput.velDir; rw [hr]) (by funext u; dsimp only [patchFixed]; rw [hr]; rfl)
    | sw _ _ =>
      exact hchart_case (by unfold PolyInput.velDir; rw [hr]) (by funext u; dsimp only [patchFixed]; rw [hr]; rfl)
    | plain =>
      exact hchart_case (by unfold PolyInput.velDir; rw [hr]) (by funext u; dsimp only [patchFixed]; rw [hr]; rfl)
  let S_fixed (ib : Fin m × Bool) : Finset (Vert m (markLapCount h (fun _ => 1))) :=
    Finset.univ.filter (fun v => isFixedMain v.1 = true ∧ fixedBlockOf v.1 = ib)
  let R_fixed (ib : Fin m × Bool) (u : U m) : ℝ :=
    ∑ v ∈ S_fixed ib, pi_base.lenOf v *
      (inner ℝ (pi_base.velDir v) (patchFixed v u) - inner ℝ (pi_base.velDir v) (patchFixed v 0))
  have hcrit_R (ib : Fin m × Bool) : Critical (R_fixed ib) :=
    critical_finset_sum (S_fixed ib) _ _ fun v hv => hcrit_edge v (Finset.mem_filter.mp hv).2.1
  let H_fam (ib : Fin m × Bool) (p : Fin 2 → ℝ) (y : U m) : ℝ :=
    ∑ j : Fin 2, p j * (if j.val = 0 then radial y - 1 else R_fixed ib (stageMid_inv ib y))
  have hcorr_H (ib : Fin m × Bool) : Corrections (H_fam ib) := by
    apply critical_combo
    intro j; fin_cases j
    · simp only [↓reduceIte]; exact critical_radial_sub_one (m := m)
    · simp only [one_ne_zero, ↓reduceIte]; exact critical_comp_regular (hcrit_R ib) (hinv_reg ib)
  -- Step 3: Repair coefficients `(a0, b0)` and uniform `ρ > 0` independent of `M_0`.
  choose a0 b0 ha0_pos hb0_pos hrep_bal using fun ib : Fin m × Bool =>
    pg.exists_lap_repair_coeffs (m := m) (markSite ib.1 ib.2 ⟨3, by decide⟩)
  have hrep_ready (ib : Fin m × Bool) :
      ∀ᶠ p : Fin 2 → ℝ in 𝓝 0,
        Ready r k ε (pg.lapDir (markSite ib.1 ib.2 ⟨3, by decide⟩) ⟨1, by omega⟩)
          (sphRep1 (pg.lapDir (markSite ib.1 ib.2 ⟨3, by decide⟩) ⟨0, by omega⟩)
            (pg.lapDir (markSite ib.1 ib.2 ⟨3, by decide⟩) ⟨1, by omega⟩)
            (markFrame pg ib.1 ib.2 ⟨3, by decide⟩ ⟨1, by omega⟩) (a0 ib) (H_fam ib p)) ∧
        Ready r k ε (pg.lapDir (markSite ib.1 ib.2 ⟨3, by decide⟩) ⟨2, by omega⟩)
          (sphRep2 (pg.lapDir (markSite ib.1 ib.2 ⟨3, by decide⟩) ⟨2, by omega⟩)
            (pg.lapDir (markSite ib.1 ib.2 ⟨3, by decide⟩) ⟨3, by omega⟩)
            (markFrame pg ib.1 ib.2 ⟨3, by decide⟩ ⟨2, by omega⟩) (b0 ib) (H_fam ib p)) :=
    ((sphRep1_deform (markFrame_ortho pg ib.1 ib.2 ⟨3, by decide⟩ ⟨1, by omega⟩) (hcorr_H ib)).ready hr_pos k hε).and
      ((sphRep2_deform (markFrame_ortho pg ib.1 ib.2 ⟨3, by decide⟩ ⟨2, by omega⟩) (hcorr_H ib)).ready hr_pos k hε)
  obtain ⟨ρ, hρ_pos, hρ_ready⟩ := Metric.eventually_nhds_iff.mp (eventually_all.mpr hrep_ready)
  -- Step 4: Uniform constants `L_star`, `c_rep_unit`, and choice of large `M_0`.
  let L_star (ib : Fin m × Bool) : ℝ :=
    ∑ l : Fin (gridOf m).K, (pg.toLapGeom (m := m) (markSite ib.1 ib.2 ⟨3, by decide⟩)).L l
  have hL_star_gt1 (ib : Fin m × Bool) : 1 < L_star ib := by
    let s := markSite ib.1 ib.2 ⟨3, by decide⟩
    have hper := pg.lap_perim_gt_one (m := m) s
    have heq : L_star ib = ∑ l : Fin (gridOf m).K, ‖pg.lapPt (m := m) s ((gridOf m).lapNext l) - pg.lapPt s l‖ := by
      apply Finset.sum_congr rfl; intro l _
      have hc := pg.lapChord_eq (m := m) s l
      have hnorm : ‖pg.lapDir (m := m) s l‖ = 1 := by
        set u := pg.lapDir (m := m) s l
        have hsq : ‖u‖ ^ 2 = 1 := by rw [← real_inner_self_eq_norm_sq]; exact left2_norm_sq _
        nlinarith [norm_nonneg u]
      rw [hc.1, norm_smul, Real.norm_eq_abs, abs_of_pos hc.2, hnorm, mul_one]; rfl
    rwa [heq]
  let c_rep_unit (ib : Fin m × Bool) : ℝ :=
    let s := markSite ib.1 ib.2 ⟨3, by decide⟩
    let lg := pg.toLapGeom (m := m) s
    (lg.L ⟨1, by have := lg.hK4; omega⟩ / 2) * (a0 ib * (1 - inner ℝ (pg.lapDir (m := m) s ⟨1, by omega⟩)
      (pg.lapDir s ⟨0, by omega⟩))) +
    (lg.L ⟨2, by have := lg.hK4; omega⟩ / 2) * (b0 ib * (1 - inner ℝ (pg.lapDir (m := m) s ⟨2, by omega⟩)
      (pg.lapDir s ⟨3, by omega⟩)))
  have hc_rep_pos (ib : Fin m × Bool) : 0 < c_rep_unit ib := by
    let s := markSite ib.1 ib.2 ⟨3, by decide⟩
    let lg := pg.toLapGeom (m := m) s
    have hL1 : 0 < lg.L ⟨1, by have := lg.hK4; omega⟩ := lg.hL_pos _
    have hL2 : 0 < lg.L ⟨2, by have := lg.hK4; omega⟩ := lg.hL_pos _
    have hne01 : pg.lapDir (m := m) s ⟨1, by omega⟩ ≠ pg.lapDir s ⟨0, by omega⟩ :=
      ((pg.nonparallel_all (m := m)).2.2 s ⟨1, by omega⟩ s ⟨0, by omega⟩ (by simp)).1
    have hne23 : pg.lapDir (m := m) s ⟨2, by omega⟩ ≠ pg.lapDir s ⟨3, by omega⟩ :=
      ((pg.nonparallel_all (m := m)).2.2 s ⟨2, by omega⟩ s ⟨3, by omega⟩ (by simp)).1
    have h1sub (u v : E m) (hu : inner ℝ u u = 1) (hv : inner ℝ v v = 1) (hne : u ≠ v) :
        0 < 1 - inner ℝ u v := by
      have hpos : 0 < ‖u - v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne))
      rw [norm_sub_sq_real, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, hu, hv] at hpos
      linarith
    have hi1 := h1sub _ _ (left2_norm_sq _) (left2_norm_sq _) hne01
    have hi2 := h1sub _ _ (left2_norm_sq _) (left2_norm_sq _) hne23
    have ha := ha0_pos ib; have hb := hb0_pos ib
    change 0 < (lg.L ⟨1, by have := lg.hK4; omega⟩ / 2) *
        (a0 ib * (1 - inner ℝ (pg.lapDir (m := m) s ⟨1, by omega⟩) (pg.lapDir s ⟨0, by omega⟩))) +
      (lg.L ⟨2, by have := lg.hK4; omega⟩ / 2) *
        (b0 ib * (1 - inner ℝ (pg.lapDir (m := m) s ⟨2, by omega⟩) (pg.lapDir s ⟨3, by omega⟩)))
    exact add_pos (mul_pos (half_pos hL1) (mul_pos ha hi1)) (mul_pos (half_pos hL2) (mul_pos hb hi2))
  have hM0_ex : ∃ M_0 : ℝ, 0 < M_0 ∧ ∀ ib : Fin m × Bool,
      L_star ib ≤ M_0 ∧ (L_star ib + 9) / (M_0 * (c_rep_unit ib / L_star ib)) < ρ := by
    let B_max : ℝ := ∑ ib : Fin m × Bool, (L_star ib + (L_star ib + 9) * L_star ib / (ρ * c_rep_unit ib) + 1)
    have hB_pos : 0 < B_max := by
      apply Finset.sum_pos
      · intro ib _; have hL := hL_star_gt1 ib; have hc := hc_rep_pos ib; positivity
      · exact ⟨(⟨0, NeZero.pos m⟩, false), Finset.mem_univ _⟩
    refine ⟨B_max + 1, by linarith, fun ib => ?_⟩
    have hterm : L_star ib + (L_star ib + 9) * L_star ib / (ρ * c_rep_unit ib) + 1 ≤ B_max := by
      apply Finset.single_le_sum (f := fun j : Fin m × Bool =>
        L_star j + (L_star j + 9) * L_star j / (ρ * c_rep_unit j) + 1)
      · intro j _; have hL := hL_star_gt1 j; have hc := hc_rep_pos j; positivity
      · exact Finset.mem_univ ib
    have hL := hL_star_gt1 ib; have hc := hc_rep_pos ib
    have hfrac_nn : 0 ≤ (L_star ib + 9) * L_star ib / (ρ * c_rep_unit ib) := by positivity
    refine ⟨by linarith, ?_⟩
    have hden : 0 < (B_max + 1) * (c_rep_unit ib / L_star ib) := by positivity
    rw [div_lt_iff₀ hden]
    have hgt : (L_star ib + 9) * L_star ib / (ρ * c_rep_unit ib) < B_max + 1 := by linarith
    have h1 := (div_lt_iff₀ (mul_pos hρ_pos hc)).mp hgt
    have h2 : ρ * ((B_max + 1) * (c_rep_unit ib / L_star ib)) = (B_max + 1) * (ρ * c_rep_unit ib) / L_star ib := by ring
    rw [h2, lt_div_iff₀ (by linarith)]
    linarith
  obtain ⟨M_0, hM0_pos, hM0_big⟩ := hM0_ex
  -- Step 5: Build `N_mid`, `mr_mid`, `p_rep`, `H`, glue `F`, and pack into `T1Data`!
  let N_mid (ib : Fin m × Bool) : ℕ := max 1 (Nat.ceil (M_0 / L_star ib))
  have hN_mid_pos (ib : Fin m × Bool) : 1 ≤ N_mid ib := le_max_left _ _
  have hmr_mid_ex (i : Fin m) (b : Bool) :=
    exists_mark_realization_mid pg (markSite i b ⟨3, by decide⟩) mm.hδ_pos (hN_mid_pos (i, b))
  let mr_mid (i : Fin m) (b : Bool) := (hmr_mid_ex i b).choose
  have hmr_mid_len (i : Fin m) (b : Bool) :
      |(mr_mid i b).totalLapLen - (N_mid (i, b) : ℝ) * L_star (i, b)| < 2 :=
    (hmr_mid_ex i b).choose_spec
  let L_mid_total (ib : Fin m × Bool) : ℝ :=
    (mr_mid ib.1 ib.2).lenIn + (mr_mid ib.1 ib.2).totalLapLen + (mr_mid ib.1 ib.2).lenOut
  let C_rep (ib : Fin m × Bool) : ℝ :=
    let s := markSite ib.1 ib.2 ⟨3, by decide⟩
    (∑ r_idx ∈ Finset.range (N_mid ib), (mr_mid ib.1 ib.2).lapEdgeLen (r_idx * (gridOf m).K + 1)) *
      (a0 ib * (1 - inner ℝ (pg.lapDir (m := m) s ⟨1, by omega⟩) (pg.lapDir s ⟨0, by omega⟩))) +
    (∑ r_idx ∈ Finset.range (N_mid ib), (mr_mid ib.1 ib.2).lapEdgeLen (r_idx * (gridOf m).K + 2)) *
      (b0 ib * (1 - inner ℝ (pg.lapDir (m := m) s ⟨2, by omega⟩) (pg.lapDir s ⟨3, by omega⟩)))
  have hL_mid_bound (ib : Fin m × Bool) : |L_mid_total ib - M_0| < L_star ib + 8 := by
    have hL := hL_star_gt1 ib
    have hceil_ge : M_0 / L_star ib ≤ (Nat.ceil (M_0 / L_star ib) : ℝ) := Nat.le_ceil _
    have hceil_lt : (Nat.ceil (M_0 / L_star ib) : ℝ) < M_0 / L_star ib + 1 := Nat.ceil_lt_add_one (by positivity)
    have hN_eq : N_mid ib = Nat.ceil (M_0 / L_star ib) := by
      apply max_eq_right
      exact Nat.one_le_iff_ne_zero.mpr fun hz => by
        have hle : M_0 / L_star ib ≤ 0 := by simpa [hz] using hceil_ge
        have : 0 < M_0 / L_star ib := div_pos hM0_pos (by linarith)
        linarith
    have hNL_diff : |(N_mid ib : ℝ) * L_star ib - M_0| < L_star ib := by
      rw [hN_eq, abs_lt]
      have h1 : M_0 ≤ (Nat.ceil (M_0 / L_star ib) : ℝ) * L_star ib := (div_le_iff₀ (by linarith)).mp hceil_ge
      have h2 : (Nat.ceil (M_0 / L_star ib) : ℝ) * L_star ib < M_0 + L_star ib := by
        have := mul_lt_mul_of_pos_right hceil_lt (by linarith : 0 < L_star ib)
        rw [add_mul, one_mul, div_mul_cancel₀ _ (by linarith)] at this; exact this
      constructor <;> linarith
    have hnorm_main (q : Fin (gridOf m).P) : ‖pg.mainPt (m := m) q‖ = 1 := by
      set u := pg.mainPt (m := m) q
      have hsq : ‖u‖ ^ 2 = 1 := by rw [← real_inner_self_eq_norm_sq]; exact dir2_norm_sq _
      nlinarith [norm_nonneg u]
    have hlenIn_lt : (mr_mid ib.1 ib.2).lenIn < 3 := by
      unfold MarkRealization.lenIn
      have h1 : ‖(mr_mid ib.1 ib.2).Cin - pg.mainPt ((gridOf m).siteIdx (markSite ib.1 ib.2 ⟨3, by decide⟩))‖ < mm.δ :=
        (mr_mid ib.1 ib.2).hCin_close
      have htri := norm_sub_le_norm_sub_add_norm_sub (mr_mid ib.1 ib.2).Cin
        (pg.mainPt ((gridOf m).siteIdx (markSite ib.1 ib.2 ⟨3, by decide⟩)))
        (pg.mainPt ((gridOf m).mainPrev ((gridOf m).siteIdx (markSite ib.1 ib.2 ⟨3, by decide⟩))))
      have h2 : ‖pg.mainPt (m := m) ((gridOf m).siteIdx (markSite ib.1 ib.2 ⟨3, by decide⟩)) -
          pg.mainPt ((gridOf m).mainPrev ((gridOf m).siteIdx (markSite ib.1 ib.2 ⟨3, by decide⟩)))‖ ≤ 2 := by
        calc _ ≤ ‖pg.mainPt (m := m) _‖ + ‖pg.mainPt (m := m) _‖ := norm_sub_le _ _
          _ = 2 := by rw [hnorm_main, hnorm_main]; norm_num
      linarith [mm.hδ_lt_quarter]
    have hlenOut_lt : (mr_mid ib.1 ib.2).lenOut < 3 := by
      unfold MarkRealization.lenOut
      have h1 : ‖(mr_mid ib.1 ib.2).Cout - pg.mainPt ((gridOf m).siteIdx (markSite ib.1 ib.2 ⟨3, by decide⟩))‖ < mm.δ :=
        (mr_mid ib.1 ib.2).hCout_close
      have htri := norm_sub_le_norm_sub_add_norm_sub
        (pg.mainPt ((gridOf m).mainNext ((gridOf m).siteIdx (markSite ib.1 ib.2 ⟨3, by decide⟩))))
        (pg.mainPt ((gridOf m).siteIdx (markSite ib.1 ib.2 ⟨3, by decide⟩))) (mr_mid ib.1 ib.2).Cout
      have h2 : ‖pg.mainPt (m := m) ((gridOf m).mainNext ((gridOf m).siteIdx (markSite ib.1 ib.2 ⟨3, by decide⟩))) -
          pg.mainPt ((gridOf m).siteIdx (markSite ib.1 ib.2 ⟨3, by decide⟩))‖ ≤ 2 := by
        calc _ ≤ ‖pg.mainPt (m := m) _‖ + ‖pg.mainPt (m := m) _‖ := norm_sub_le _ _
          _ = 2 := by rw [hnorm_main, hnorm_main]; norm_num
      rw [norm_sub_rev] at h1
      linarith [mm.hδ_lt_quarter]
    have hlenIn_nn : 0 ≤ (mr_mid ib.1 ib.2).lenIn := norm_nonneg _
    have hlenOut_nn : 0 ≤ (mr_mid ib.1 ib.2).lenOut := norm_nonneg _
    have hlap := hmr_mid_len ib.1 ib.2
    rw [abs_lt] at hlap hNL_diff ⊢
    dsimp only [L_mid_total]
    constructor <;> linarith
  have hC_rep_ge (ib : Fin m × Bool) : M_0 * (c_rep_unit ib / L_star ib) ≤ C_rep ib := by
    let s := markSite ib.1 ib.2 ⟨3, by decide⟩
    let lg := pg.toLapGeom (m := m) s
    have hge1 (r_idx : ℕ) (hr : r_idx < N_mid ib) :
        lg.L ⟨1, by have := lg.hK4; omega⟩ / 2 ≤ (mr_mid ib.1 ib.2).lapEdgeLen (r_idx * (gridOf m).K + 1) := by
      have hne0 : r_idx * (gridOf m).K + 1 ≠ 0 := by omega
      have hneL : r_idx * (gridOf m).K + 1 ≠ N_mid ib * (gridOf m).K - 1 := by
        have h1 : (r_idx + 1) * (gridOf m).K ≤ N_mid ib * (gridOf m).K := Nat.mul_le_mul_right _ hr
        rw [add_mul, one_mul] at h1; omega
      unfold MarkRealization.lapEdgeLen; rw [ite_eq_right hne0, ite_eq_right hneL]
      have hdiv : (r_idx * (gridOf m).K + 1) / (gridOf m).K = r_idx := by
        rw [add_comm, Nat.add_mul_div_right _ _ hKpos, Nat.div_eq_of_lt (by omega), zero_add]
      have hmod : (r_idx * (gridOf m).K + 1) % (gridOf m).K = 1 := by
        rw [add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
      rw [hdiv, hmod]
      have hc := (mr_mid ib.1 ib.2).ht_mid_close r_idx hr 1 (by omega)
      have hidx : lg.idx 1 = ⟨1, by have := lg.hK4; omega⟩ := Fin.ext (Nat.mod_eq_of_lt (by have := lg.hK4; omega))
      rw [hidx, abs_lt] at hc
      have hδ := mm.hδ_lt_lapL s ⟨1, by omega⟩
      change mm.δ < lg.L ⟨1, by have := lg.hK4; omega⟩ / 2 at hδ
      linarith
    have hge2 (r_idx : ℕ) (hr : r_idx < N_mid ib) :
        lg.L ⟨2, by have := lg.hK4; omega⟩ / 2 ≤ (mr_mid ib.1 ib.2).lapEdgeLen (r_idx * (gridOf m).K + 2) := by
      have hne0 : r_idx * (gridOf m).K + 2 ≠ 0 := by omega
      have hneL : r_idx * (gridOf m).K + 2 ≠ N_mid ib * (gridOf m).K - 1 := by
        have h1 : (r_idx + 1) * (gridOf m).K ≤ N_mid ib * (gridOf m).K := Nat.mul_le_mul_right _ hr
        rw [add_mul, one_mul] at h1; omega
      unfold MarkRealization.lapEdgeLen; rw [ite_eq_right hne0, ite_eq_right hneL]
      have hdiv : (r_idx * (gridOf m).K + 2) / (gridOf m).K = r_idx := by
        rw [add_comm, Nat.add_mul_div_right _ _ hKpos, Nat.div_eq_of_lt (by omega), zero_add]
      have hmod : (r_idx * (gridOf m).K + 2) % (gridOf m).K = 2 := by
        rw [add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
      rw [hdiv, hmod]
      have hc := (mr_mid ib.1 ib.2).ht_mid_close r_idx hr 2 (by omega)
      have hidx : lg.idx 2 = ⟨2, by have := lg.hK4; omega⟩ := Fin.ext (Nat.mod_eq_of_lt (by have := lg.hK4; omega))
      rw [hidx, abs_lt] at hc
      have hδ := mm.hδ_lt_lapL s ⟨2, by omega⟩
      change mm.δ < lg.L ⟨2, by have := lg.hK4; omega⟩ / 2 at hδ
      linarith
    have hsum1 : (N_mid ib : ℝ) * (lg.L ⟨1, by have := lg.hK4; omega⟩ / 2) ≤
        ∑ r_idx ∈ Finset.range (N_mid ib), (mr_mid ib.1 ib.2).lapEdgeLen (r_idx * (gridOf m).K + 1) := by
      calc (N_mid ib : ℝ) * (lg.L ⟨1, by have := lg.hK4; omega⟩ / 2)
          = ∑ _r ∈ Finset.range (N_mid ib), (lg.L ⟨1, by have := lg.hK4; omega⟩ / 2) := by simp
        _ ≤ _ := Finset.sum_le_sum fun r_idx hr => hge1 r_idx (Finset.mem_range.mp hr)
    have hsum2 : (N_mid ib : ℝ) * (lg.L ⟨2, by have := lg.hK4; omega⟩ / 2) ≤
        ∑ r_idx ∈ Finset.range (N_mid ib), (mr_mid ib.1 ib.2).lapEdgeLen (r_idx * (gridOf m).K + 2) := by
      calc (N_mid ib : ℝ) * (lg.L ⟨2, by have := lg.hK4; omega⟩ / 2)
          = ∑ _r ∈ Finset.range (N_mid ib), (lg.L ⟨2, by have := lg.hK4; omega⟩ / 2) := by simp
        _ ≤ _ := Finset.sum_le_sum fun r_idx hr => hge2 r_idx (Finset.mem_range.mp hr)
    have h1sub_nn (l1 l2 : Fin (gridOf m).K) : 0 ≤ 1 - inner ℝ (pg.lapDir (m := m) s l1) (pg.lapDir s l2) := by
      have hsq : 0 ≤ ‖pg.lapDir (m := m) s l1 - pg.lapDir s l2‖ ^ 2 := sq_nonneg _
      have h1 : inner ℝ (pg.lapDir (m := m) s l1) (pg.lapDir s l1) = 1 := left2_norm_sq _
      have h2 : inner ℝ (pg.lapDir (m := m) s l2) (pg.lapDir s l2) = 1 := left2_norm_sq _
      rw [norm_sub_sq_real, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, h1, h2] at hsq
      linarith
    have hN_ge : M_0 / L_star ib ≤ (N_mid ib : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 (Nat.ceil (M_0 / L_star ib)))
    have hmul1 := mul_le_mul_of_nonneg_right hsum1 (mul_nonneg (ha0_pos ib).le (h1sub_nn ⟨1, by omega⟩ ⟨0, by omega⟩))
    have hmul2 := mul_le_mul_of_nonneg_right hsum2 (mul_nonneg (hb0_pos ib).le (h1sub_nn ⟨2, by omega⟩ ⟨3, by omega⟩))
    have h3 : M_0 * (c_rep_unit ib / L_star ib) = (M_0 / L_star ib) * c_rep_unit ib := by ring
    calc M_0 * (c_rep_unit ib / L_star ib)
        = (M_0 / L_star ib) * c_rep_unit ib := h3
      _ ≤ (N_mid ib : ℝ) * c_rep_unit ib := mul_le_mul_of_nonneg_right hN_ge (hc_rep_pos ib).le
      _ ≤ C_rep ib := by dsimp only [C_rep, c_rep_unit]; linarith
  have hC_rep_pos (ib : Fin m × Bool) : 0 < C_rep ib :=
    lt_of_lt_of_le (mul_pos hM0_pos (div_pos (hc_rep_pos ib) (by linarith [hL_star_gt1 ib]))) (hC_rep_ge ib)
  let p_rep (ib : Fin m × Bool) : Fin 2 → ℝ :=
    fun j => if j.val = 0 then -(L_mid_total ib - M_0) / C_rep ib else -1 / C_rep ib
  have hp_rep_small (ib : Fin m × Bool) : dist (p_rep ib) 0 < ρ := by
    rw [dist_zero_right, pi_norm_lt_iff hρ_pos]
    intro j
    have hC := hC_rep_ge ib; have hCpos := hC_rep_pos ib
    have hden_pos : 0 < M_0 * (c_rep_unit ib / L_star ib) :=
      mul_pos hM0_pos (div_pos (hc_rep_pos ib) (by linarith [hL_star_gt1 ib]))
    fin_cases j
    · dsimp only [p_rep]; simp only [↓reduceIte, Real.norm_eq_abs, abs_div, abs_neg, abs_of_pos hCpos]
      calc |L_mid_total ib - M_0| / C_rep ib
          < (L_star ib + 9) / C_rep ib := div_lt_div_of_pos_right (by linarith [hL_mid_bound ib]) hCpos
        _ ≤ (L_star ib + 9) / (M_0 * (c_rep_unit ib / L_star ib)) :=
            div_le_div_of_nonneg_left (by linarith [hL_star_gt1 ib]) hden_pos hC
        _ < ρ := (hM0_big ib).2
    · dsimp only [p_rep]; simp only [one_ne_zero, ↓reduceIte, Real.norm_eq_abs, abs_div, abs_neg, abs_one, abs_of_pos hCpos]
      calc 1 / C_rep ib
          < (L_star ib + 9) / C_rep ib := div_lt_div_of_pos_right (by linarith [hL_star_gt1 ib]) hCpos
        _ ≤ (L_star ib + 9) / (M_0 * (c_rep_unit ib / L_star ib)) :=
            div_le_div_of_nonneg_left (by linarith [hL_star_gt1 ib]) hden_pos hC
        _ < ρ := (hM0_big ib).2
  let H (ib : Fin m × Bool) : U m → ℝ := H_fam ib (p_rep ib)
  let capPatch (idx : SpecIdx m) : U m → E m :=
    match idx.2 with
    | .inl c => changePatch pg (β_of m) hβ0 hβ1 idx.1.1 idx.1.2 c p_ctrl
    | .inr t =>
      if t then
        sphRep2 (pg.lapDir (markSite idx.1.1 idx.1.2 ⟨3, by decide⟩) ⟨2, by omega⟩)
          (pg.lapDir (markSite idx.1.1 idx.1.2 ⟨3, by decide⟩) ⟨3, by omega⟩)
          (markFrame pg idx.1.1 idx.1.2 ⟨3, by decide⟩ ⟨2, by omega⟩) (b0 idx.1) (H idx.1)
      else
        sphRep1 (pg.lapDir (markSite idx.1.1 idx.1.2 ⟨3, by decide⟩) ⟨0, by omega⟩)
          (pg.lapDir (markSite idx.1.1 idx.1.2 ⟨3, by decide⟩) ⟨1, by omega⟩)
          (markFrame pg idx.1.1 idx.1.2 ⟨3, by decide⟩ ⟨1, by omega⟩) (a0 idx.1) (H idx.1)
  have hcap_ready (idx : SpecIdx m) : Ready r k ε (specAxis pg idx) (capPatch idx) := by
    rcases idx with ⟨⟨i, b⟩, c | t⟩
    · exact hready_ch i b c
    · cases t
      · exact (hρ_ready (hp_rep_small (i, b)) (i, b)).1
      · exact (hρ_ready (hp_rep_small (i, b)) (i, b)).2
  obtain ⟨F, hF_sm, hF_close, hF_round, hF_caps⟩ :=
    realize_caps (specAxes pg) hsep hε hcap_ready
  let dat : T1Data m k ε :=
    { hε := hε, pg := pg, r := r, hr_pos := hr_pos, hsep := hsep,
      hmain_out := hmain_out, hlap_out := hlap_out, bc := bc, mm := mm,
      h := h, hh := hh, hready_ch := hready_ch, hmult_ch := hmult_ch, hreg_sw := hreg_sw,
      mr_ch := mr_ch, a0 := a0, b0 := b0, ha0_pos := ha0_pos, hb0_pos := hb0_pos,
      hrep_bal := hrep_bal, stageMid_inv := stageMid_inv, hinv_reg := hinv_reg,
      hinv_left := hinv_left, M_0 := M_0, hM0_pos := hM0_pos,
      N_mid := N_mid, hN_mid_pos := hN_mid_pos,
      mr_mid_dummy := mr_mid_dummy, mr_mid := mr_mid,
      H := H, hH_crit := fun ib => (hcorr_H ib).critical (p_rep ib),
      hready_rep1 := fun ib => (hρ_ready (hp_rep_small ib) ib).1,
      hready_rep2 := fun ib => (hρ_ready (hp_rep_small ib) ib).2,
      F := F, hF_sm := hF_sm, hF_close := hF_close, hF_round := hF_round,
      hF_ch := fun i b c => hF_caps ((i, b), .inl c),
      hF_rep1 := fun ib => hF_caps (ib, .inr false),
      hF_rep2 := fun ib => hF_caps (ib, .inr true) }
  refine ⟨F, hF_sm, hF_close, dat.to_admits ?_ hC_rep_pos⟩
  intro ib y
  change H_fam ib (p_rep ib) y = _
  dsimp only [H_fam, p_rep]
  rw [Fin.sum_univ_two]
  simp only [Fin.val_zero, ↓reduceIte, Fin.val_one, one_ne_zero]
  rfl

end MainProof

/-- **Theorem 1** (Smooth Minkowski Billiards `v3.0.0`):
    In every dimension `d ≥ 2`, arbitrarily `C^∞`-close to the Euclidean norm there exist
    smooth strictly convex norms `F_n` and smooth convex tables `Ω_n` (simply connected for
    `d = 2`) admitting open `2(d - 1)`-parameter families of periodic billiard orbits. -/
theorem theorem_1 : Theorem1 := by
  apply smooth_of_finite
  intro d hd k ε hε
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 := ⟨d - 1, by omega⟩
  have : NeZero m := ⟨by omega⟩
  exact admits_near_round m k hε

end MinkowskiBilliard.V3
