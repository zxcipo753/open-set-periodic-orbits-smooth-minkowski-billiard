module

public import MinkowskiBilliardLean.V4.SpecGate
public import MinkowskiBilliardLean.V3.GenericSupports
public import MinkowskiBilliardLean.V3.TableSupports
public import MinkowskiBilliardLean.V3.SupportRecords

/-! Fifth-order angular jet avoidance (`17 < 18`) for `V4.Theorem5`, plus smooth conversion
from 5th-order graph jets `(X, f'(0), ..., f^{(5)}(0))` to 5th-order angular support jets. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function Real
open scoped ContDiff
namespace MinkowskiBilliard.V4

open V3 V3.Planar

/-! ### Part 1: 5th-order jet interpolation and Hausdorff-dimension avoidance (`17 < 18`) -/

/-- Fifth-order angular jet values `((g ∘ direction)^{(j)}(t i))` for `i : Fin 3`, `j : Fin 6`. -/
def jetValues5 (g : P → ℝ) (t : Fin 3 → ℝ) : JetList5 :=
  fun i j => iteratedDeriv j.val (g ∘ direction) (t i)

theorem dense_avoid5 (D : ℕ → Set Inputs17) (u : ℕ → Inputs17 → JetList5)
    (hu : ∀ n, DifferentiableOn ℝ (u n) (D n)) :
    Dense (⋃ n, u n '' D n)ᶜ := by
  apply dense_compl_of_dimH_lt_finrank
  rw [dimH_iUnion]
  refine lt_of_le_of_lt (b := (Module.finrank ℝ Inputs17 : ENNReal)) (iSup_le fun n =>
    (hu n).dimH_image_le.trans ((dimH_mono (subset_univ _)).trans_eq
      (Real.dimH_univ_eq_finrank Inputs17))) ?_
  apply Nat.cast_lt.mpr
  simp [Inputs17, JetList5, Module.finrank_pi_fintype]

theorem jetValues5_close {g h : P → ℝ} {ε : ℝ} (he : 0 < ε) (hc : Near g h 5 ε)
    (t : Fin 3 → ℝ) : dist (jetValues5 g t) (jetValues5 h t) < ε := by
  apply (dist_pi_lt_iff he).mpr
  intro i
  apply (dist_pi_lt_iff he).mpr
  intro j
  rw [Real.dist_eq]
  exact hc (t i) j.val (by omega)

theorem avoid_open5 {K : Set Inputs17} (hk : IsCompact K) (θ : Inputs17 → Fin 3 → ℝ)
    {J : Inputs17 → JetList5} {g : P → ℝ} (hc : ContinuousOn (fun x => jetValues5 g (θ x)) K)
    (hj : ContinuousOn J K) (h : ∀ x ∈ K, jetValues5 g (θ x) ≠ J x) :
    ∃ ε > 0, ∀ f, Near g f 5 ε → ∀ x ∈ K, jetValues5 f (θ x) ≠ J x := by
  by_cases hn : K.Nonempty
  · obtain ⟨y, hy, hm⟩ := hk.exists_isMinOn hn (continuous_dist.comp_continuousOn (hc.prodMk hj))
    have he := dist_pos.mpr (h y hy)
    refine ⟨_, he, ?_⟩
    intro f hf x hx heq
    have hlt := jetValues5_close he hf (θ x)
    rw [heq] at hlt
    exact hlt.not_ge (hm hx)
  exact ⟨1, one_pos, fun _ _ x hx => (hn ⟨x, hx⟩).elim⟩

theorem generic_of_jet_lists5 {α : Type} {valid : α → Prop} {H : α → P → ℝ}
    {goal : α → Prop} {D : ℕ → Set Inputs17} {θ : ℕ → Inputs17 → Fin 3 → ℝ}
    {J : ℕ → Inputs17 → JetList5}
    (hd : ∀ n, IsOpen (D n)) (hj : ∀ n, ContinuousOn (J n) (D n))
    (hc : ∀ a, valid a → ∀ n, ContinuousOn (fun x => jetValues5 (H a) (θ n x)) (D n))
    (hbad : ∀ a, valid a → ¬ goal a → ∃ n x, x ∈ D n ∧ jetValues5 (H a) (θ n x) = J n x)
    (hp : ∀ a, valid a → ∀ n k ε, 0 < ε →
      ∃ (f : JetList5 → α) (u : Inputs17 → JetList5),
        DifferentiableOn ℝ u (D n) ∧
        ∀ᶠ c in 𝓝 0, valid (f c) ∧ Near (H a) (H (f c)) k ε ∧
          ∀ x ∈ D n, jetValues5 (H (f c)) (θ n x) = J n x → c = u x) :
    Generic valid H goal := by
  have hσ (n : ℕ) : IsSigmaCompact (D n) := by
    let _ := (hd n).locallyCompactSpace
    exact isSigmaCompact_iff_sigmaCompactSpace.mpr inferInstance
  choose K hk he using hσ
  have sub (n m : ℕ) : K n m ⊆ D n := (subset_iUnion (K n) m).trans_eq (he n)
  let U (p : ℕ) : Set α := {a | ∀ x ∈ K p.unpair.1 p.unpair.2,
    jetValues5 (H a) (θ p.unpair.1 x) ≠ J p.unpair.1 x}
  refine ⟨U, fun p => ⟨?_, ?_⟩, ?_⟩
  · intro a ha hmem
    obtain ⟨ε, hε, h⟩ := avoid_open5 (hk p.unpair.1 p.unpair.2) (θ p.unpair.1)
      ((hc a ha _).mono (sub _ _)) ((hj _).mono (sub _ _)) hmem
    exact ⟨5, ε, hε, fun b _ => h (H b)⟩
  · intro a ha k ε hε
    obtain ⟨f, u, hu, h⟩ := hp a ha p.unpair.1 k ε hε
    obtain ⟨c, hc', hv, hn, hs⟩ :=
      (dense_avoid5 (fun _ => D p.unpair.1) (fun _ => u) (fun _ => hu)).inter_nhds_nonempty h
    refine ⟨f c, ?_, hv, hn⟩
    intro x hx heq
    exact hc' (mem_iUnion.mpr ⟨0, x, sub _ _ hx, (hs x (sub _ _ hx) heq).symm⟩)
  · intro a ha h
    by_contra hng
    obtain ⟨n, x, hx, heq⟩ := hbad a ha hng
    rw [← he n] at hx
    obtain ⟨m, hm⟩ := mem_iUnion.mp hx
    have h' := h (Nat.pair n m)
    simp only [U, mem_ofPred, Nat.unpair_pair] at h'
    exact h' x hm heq

abbrev Entry5 := Fin 3 × Fin 6

structure BasisFamily5 where
  fn : Entry5 → P → ℝ
  regular : ∀ i, Variation (fn i)

namespace BasisFamily5

def coord (p : Entry5) : JetList5 →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj p.2 : (Fin 6 → ℝ) →L[ℝ] ℝ).comp
    (ContinuousLinearMap.proj p.1 : JetList5 →L[ℝ] (Fin 6 → ℝ))

def matrix (b : BasisFamily5) (θ : Fin 3 → ℝ) : JetList5 →L[ℝ] JetList5 :=
  ∑ p, (coord p).smulRight (jetValues5 (b.fn p) θ)

theorem matrix_apply (b : BasisFamily5) (θ : Fin 3 → ℝ) (c : JetList5) (i j) :
    b.matrix θ c i j = ∑ p, c p.1 p.2 * jetValues5 (b.fn p) θ i j := by
  simp [matrix, Finset.sum_apply, coord]

theorem jets5_diff {f : P → ℝ} (hf : ContDiff ℝ ∞ (f ∘ direction)) :
    Differentiable ℝ (jetValues5 f) :=
  differentiable_pi.mpr fun i => differentiable_pi.mpr fun j =>
    (hf.differentiable_iteratedDeriv j.val
      (by exact_mod_cast WithTop.coe_lt_top j.val)).comp (differentiable_apply i)

theorem matrix_diff (b : BasisFamily5) : Differentiable ℝ b.matrix := by
  unfold matrix
  exact Differentiable.fun_sum fun p _ =>
    ((ContinuousLinearMap.smulRightL ℝ JetList5 JetList5 (coord p)).differentiable).comp
      (jets5_diff (b.regular p).angular)

def patch (b : BasisFamily5) := {θ | (b.matrix θ).IsInvertible}

theorem patch_open (b : BasisFamily5) : IsOpen b.patch :=
  isOpen_iff_mem_nhds.mpr fun _ h =>
    b.matrix_diff.continuous.continuousAt.eventually
      (ContinuousLinearMap.IsInvertible.eventually_nhds h)

theorem exists_basis {θ : Fin 3 → ℝ} (h : Separate θ) :
    ∃ b : BasisFamily5, θ ∈ b.patch := by
  choose f hf hj using fun i (m : Fin 6) => basis_power h i (m.castLE (by decide))
  let b : BasisFamily5 := ⟨fun p => f p.1 p.2, fun p => hf p.1 p.2⟩
  refine ⟨b, Caps.invertible _ rfl fun c hc => ?_⟩
  funext i j
  have he := congrFun (congrFun hc i) j
  rw [matrix_apply, Finset.sum_eq_single (i, j)] at he
  · have hj' : jetValues5 (b.fn (i, j)) θ i j = (j.val.factorial : ℝ) := by
      have := hj i j i (j.castLE (by decide))
      simpa [b, jetValues5, jetValues] using this
    have hn : (j.val.factorial : ℝ) ≠ 0 := by positivity
    simpa [hj', hn] using he
  · rintro ⟨k, l⟩ _ hne
    have hh : ¬ (k = i ∧ l = j) := fun h' => hne (Prod.ext h'.1 h'.2)
    have hj' : jetValues5 (b.fn (k, l)) θ i j = 0 := by
      have h0 := hj k l i (j.castLE (by decide : 6 ≤ 13))
      have hh' : ¬ (k = i ∧ l.castLE (by decide : 6 ≤ 13) = j.castLE (by decide : 6 ≤ 13)) :=
        fun h' => hh ⟨h'.1, Fin.ext (congrArg (Fin.val : Fin 13 → ℕ) h'.2)⟩
      rw [ite_eq_right hh'] at h0
      exact h0
    simp [hj']
  · simp

theorem countable_cover :
    ∃ b : ℕ → BasisFamily5, ∀ θ, Separate θ → ∃ n, θ ∈ (b n).patch := by
  let _ : Nonempty BasisFamily5 :=
    ⟨⟨fun _ _ => 0, fun _ => ⟨fun _ _ => (mul_zero _).symm, fun _ _ => contDiffAt_const⟩⟩⟩
  have hl : IsLindelof {θ | Separate θ} := isLindelof_iff_lindelofSpace.mpr inferInstance
  obtain ⟨b, hb⟩ := hl.indexed_countable_subcover patch patch_open
    (fun _ h => mem_iUnion.mpr (exists_basis h))
  exact ⟨b, fun _ h => mem_iUnion.mp (hb h)⟩

/-- Embed a `BasisFamily5` into a full `V3.Planar.BasisFamily` by padding degrees `6..12` with `0`. -/
def toBasisFamily (b : BasisFamily5) : BasisFamily where
  fn p := if h : p.2.val < 6 then b.fn (p.1, ⟨p.2.val, h⟩) else fun _ => 0
  regular p := by
    split_ifs with h
    · exact b.regular _
    · exact ⟨fun _ _ => (mul_zero _).symm, fun _ _ => contDiffAt_const⟩

/-- Embed `c : JetList5` into `JetList` by padding degrees `6..12` with `0`. -/
def padL : JetList5 →L[ℝ] JetList :=
  LinearMap.toContinuousLinearMap
    { toFun := fun c i j => if h : j.val < 6 then c i ⟨j.val, h⟩ else 0
      map_add' := fun c₁ c₂ => by funext i j; dsimp; split_ifs <;> simp
      map_smul' := fun r c => by funext i j; dsimp; split_ifs <;> simp }

def perturb (b : BasisFamily5) (f : P → ℝ) (c : JetList5) (x : P) : ℝ :=
  f x + ∑ p : Entry5, c p.1 p.2 * b.fn p x

theorem perturb_eq_toBasis (b : BasisFamily5) (f : P → ℝ) (c : JetList5) :
    b.perturb f c = b.toBasisFamily.perturb f (padL c) := by
  funext x
  simp only [perturb, BasisFamily.perturb, toBasisFamily, padL, LinearMap.coe_toContinuousLinearMap',
    LinearMap.coe_mk, AddHom.coe_mk]
  congr 1
  symm
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hsplit : ∑ j : Fin 13, (if h : j.val < 6 then c i ⟨j.val, h⟩ else 0) *
      (if h : j.val < 6 then b.fn (i, ⟨j.val, h⟩) x else 0) =
      ∑ j : Fin 6, c i j * b.fn (i, j) x := by
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image (Fin.castLE (by decide : 6 ≤ 13))))]
    · rw [Finset.sum_image (g := Fin.castLE (by decide : 6 ≤ 13))
          (fun a _ b _ h => Fin.ext (congrArg (Fin.val : Fin 13 → ℕ) h))]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [j.isLt]
    · intro j _ hj
      simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists] at hj
      have hge : ¬ j.val < 6 := fun hlt => hj ⟨j.val, hlt⟩ (Fin.ext rfl)
      simp [hge]
  exact hsplit

@[simp] theorem perturb_zero (b : BasisFamily5) (f : P → ℝ) : b.perturb f 0 = f := by
  funext x; simp [perturb]

theorem perturb_smooth (b : BasisFamily5) {f : P → ℝ} (hf : ∀ x, x ≠ 0 → ContDiffAt ℝ ∞ f x)
    (c : JetList5) (x : P) (hx : x ≠ 0) :
    ContDiffAt ℝ ∞ (uncurry (b.perturb f)) (c, x) :=
  ((hf x hx).comp (c, x) contDiffAt_snd).add
    (ContDiffAt.sum (f := fun p (z : JetList5 × P) => coord p z.1 * b.fn p z.2)
      fun p _ => ((coord p).contDiff.contDiffAt.comp _ contDiffAt_fst).mul
        (((b.regular p).smooth x hx).comp _ contDiffAt_snd))

theorem perturb_jets5 (b : BasisFamily5) {f : P → ℝ} (hf : ContDiff ℝ ∞ (f ∘ direction))
    (c : JetList5) (θ : Fin 3 → ℝ) :
    jetValues5 (b.perturb f c) θ = jetValues5 f θ + b.matrix θ c := by
  funext i j
  let g := fun p t => c p.1 p.2 * (b.fn p ∘ direction) t
  have hs (p : Entry5) : ContDiffAt ℝ (j.val : ℕ∞ω) (b.fn p ∘ direction) (θ i) :=
    (b.regular p).angular.contDiffAt.of_le (by simp)
  have hg (p : Entry5) (_ : p ∈ Finset.univ) : ContDiffAt ℝ (j.val : ℕ∞ω) (g p) (θ i) :=
    contDiffAt_const.mul (hs p)
  rw [Pi.add_apply, Pi.add_apply, matrix_apply]
  change iteratedDeriv j.val (fun t => (f ∘ direction) t + ∑ p, g p t) (θ i) = _
  rw [iteratedDeriv_fun_add (hf.contDiffAt.of_le (by simp)) (ContDiffAt.sum hg),
    iteratedDeriv_fun_sum hg]
  congr 1
  exact Finset.sum_congr rfl fun p _ => iteratedDeriv_const_mul _ (hs p)

end BasisFamily5

def Lists5 {α : Type} (valid : α → Prop) (H : α → P → ℝ) (goal : α → Prop) : Prop :=
  ∃ (D : ℕ → Set Inputs17) (θ : ℕ → Inputs17 → Fin 3 → ℝ) (J : ℕ → Inputs17 → JetList5),
    (∀ n, IsOpen (D n) ∧ ContDiffOn ℝ ∞ (θ n) (D n) ∧ ContDiffOn ℝ ∞ (J n) (D n) ∧
      ∀ x ∈ D n, Separate (θ n x)) ∧
    ∀ a, valid a → ¬ goal a → ∃ n x, x ∈ D n ∧ jetValues5 (H a) (θ n x) = J n x

theorem generic_of_lists5 {α : Type} {valid : α → Prop} {H : α → P → ℝ} {goal : α → Prop}
    (hs : StableSupports valid H) (hl : Lists5 valid H goal) :
    Generic valid H goal := by
  classical
  obtain ⟨D, θ, J, hd, hbad⟩ := hl
  obtain ⟨b, hb⟩ := BasisFamily5.countable_cover
  let D' := fun n : ℕ => D n.unpair.1 ∩ (θ n.unpair.1) ⁻¹' (b n.unpair.2).patch
  have hang (a) (ha : valid a) : ContDiff ℝ ∞ (H a ∘ direction) :=
    contDiff_iff_contDiffAt.mpr fun t =>
      ((hs a ha).1 _ (direction_ne t)).comp t direction_smooth.contDiffAt
  have sub (n : ℕ) : D' n ⊆ D n.unpair.1 := inter_subset_left
  apply generic_of_jet_lists5 (D := D') (θ := fun n => θ n.unpair.1) (J := fun n => J n.unpair.1)
  · exact fun n => (hd _).2.1.continuousOn.isOpen_inter_preimage (hd _).1
      (b n.unpair.2).patch_open
  · exact fun n => (hd _).2.2.1.continuousOn.mono (sub n)
  · exact fun a ha n => (BasisFamily5.jets5_diff (hang a ha)).continuous.comp_continuousOn
      ((hd _).2.1.continuousOn.mono (sub n))
  · intro a ha hg
    obtain ⟨n, x, hx, he⟩ := hbad a ha hg
    obtain ⟨m, hm⟩ := hb _ ((hd n).2.2.2 x hx)
    exact ⟨Nat.pair n m, x, by simpa [D'] using
      (show x ∈ D n ∩ (θ n) ⁻¹' (b m).patch ∧ jetValues5 (H a) (θ n x) = J n x from
        ⟨⟨hx, hm⟩, he⟩)⟩
  intro a ha n k ε hε
  let B := b n.unpair.2
  let t := θ n.unpair.1
  let j := J n.unpair.1
  let u := fun x => (B.matrix (t x)).inverse (j x - jetValues5 (H a) (t x))
  have hh : ∀ c : JetList5, ∃ y, (∃ z, valid z ∧ H z = B.perturb (H a) c) →
      valid y ∧ H y = B.perturb (H a) c := by
    intro c
    by_cases h : ∃ z, valid z ∧ H z = B.perturb (H a) c
    · exact ⟨h.choose, fun _ => h.choose_spec⟩
    exact ⟨a, fun h' => (h h').elim⟩
  choose f hf using hh
  have hinv (x) (hx : x ∈ D' n) : (B.matrix (t x)).IsInvertible := hx.2
  refine ⟨f, u, ?_, ?_⟩
  · intro x hx
    have hθ : DifferentiableWithinAt ℝ t (D' n) x :=
      ((hd _).2.1.differentiableOn (by simp) x hx.1).mono (sub n)
    have hj' : DifferentiableWithinAt ℝ j (D' n) x :=
      ((hd _).2.2.1.differentiableOn (by simp) x hx.1).mono (sub n)
    exact (((hinv x hx).contDiffAt_map_inverse.differentiableAt (n := 1) one_ne_zero).comp_differentiableWithinAt
      x ((B.matrix_diff (t x)).comp_differentiableWithinAt x hθ)).clm_apply
        (hj'.sub ((BasisFamily5.jets5_diff (hang a ha) (t x)).comp_differentiableWithinAt x hθ))
  have hst5 : ∀ᶠ c : JetList5 in 𝓝 0, ∃ y, valid y ∧ H y = B.perturb (H a) c := by
    have hst := (hs a ha).2 B.toBasisFamily
    have hc : Tendsto BasisFamily5.padL (𝓝 (0 : JetList5)) (𝓝 (0 : JetList)) := by
      simpa using BasisFamily5.padL.continuous.tendsto (0 : JetList5)
    filter_upwards [hc.eventually hst] with c ⟨y, hvy, hy⟩
    exact ⟨y, hvy, by rw [hy, B.perturb_eq_toBasis]⟩
  filter_upwards [hst5, eventually_near (B.perturb_smooth (hs a ha).1 0) k hε] with c hc hn
  obtain ⟨hv, he⟩ := hf c hc
  rw [B.perturb_zero] at hn
  refine ⟨hv, he.symm ▸ hn, ?_⟩
  intro x hx h
  rw [he, B.perturb_jets5 (hang a ha)] at h
  symm
  apply (hinv x hx).inverse_apply_eq.mpr
  dsimp only [j, t]
  rw [← h, add_sub_cancel_left]

theorem genericNormsOrder4_of_finiteObstruction5 (hl : FiniteObstruction5) :
    GenericNormsOrder4 := by
  unfold GenericNormsOrder4
  apply generic_of_lists5
  · intro F hF
    have hf := norm_variation hF
    exact ⟨hf.smooth, fun b => stable_norm hF b.perturb_zero
      (b.perturb_hom hf.hom) (b.perturb_smooth hf.smooth)⟩
  obtain ⟨D, θ, J, hd, h⟩ := hl
  refine ⟨D, θ, J, hd, ?_⟩
  intro F hF hn
  push Not at hn
  obtain ⟨Ω, hΩ, hno⟩ := hn
  have hnot_ord : ¬ (∀ s ∈ triangles F Ω, OrderLE F Ω s 4) := fun hord =>
    hno (obstruction_of_orderLE le_rfl hF hΩ hord)
  push Not at hnot_ord
  obtain ⟨s, hs, hn4⟩ := hnot_ord
  obtain ⟨n, x, hx, he⟩ := h F hF Ω hΩ s hs hn4
  exact ⟨n, x, hx, funext fun i => funext (he i)⟩

def TableLists5 : Prop :=
  Lists5 (fun Ω : Set P => Domain Ω ∧ Positive Ω) support
    (fun Ω => ∀ F, SmoothNorm F → ObstructionOrder4 F Ω)

theorem genericTablesOrder4_of_lists5 (hl : TableLists5) : GenericTablesOrder4 :=
  generic_of_lists5 stable_tables hl

/-! ### Part 2: Explicit analytic map from 5th-order graph jets `(X, d_1..d_5)` to 5th-order
angular support jets `(θ₀, H^{(0..5)}(θ₀))` on `{d | d 1 ≠ 0}`. -/

/-- The degree-5 Taylor polynomial `t ↦ ∑_{k=0}^4 (d k / (k+1)!) * t^(k+1)`. -/
def poly5 (d : Fin 5 → ℝ) (t : ℝ) : ℝ :=
  d 0 * t + (d 1 / 2) * t ^ 2 + (d 2 / 6) * t ^ 3 + (d 3 / 24) * t ^ 4 + (d 4 / 120) * t ^ 5

theorem poly5_smooth : ContDiff ℝ ω (uncurry poly5) := by
  unfold uncurry poly5; fun_prop

theorem poly5_zero (d : Fin 5 → ℝ) : poly5 d 0 = 0 := by simp [poly5]

theorem poly5_iteratedDeriv (d : Fin 5 → ℝ) (k : Fin 5) :
    iteratedDeriv (k.val + 1) (poly5 d) 0 = d k := by
  have hpoly : poly5 d = fun t : ℝ =>
      ∑ j : Fin 5, (d j / ((j.val + 1).factorial : ℝ)) * t ^ (j.val + 1) := by
    funext t; simp [poly5, Fin.sum_univ_five, Nat.factorial]; ring
  rw [hpoly]
  have hsum : iteratedDeriv (k.val + 1)
      (fun t : ℝ => ∑ j : Fin 5, (d j / ((j.val + 1).factorial : ℝ)) * t ^ (j.val + 1)) 0 =
      ∑ j : Fin 5, (d j / ((j.val + 1).factorial : ℝ)) *
        iteratedDeriv (k.val + 1) (fun t : ℝ => t ^ (j.val + 1)) 0 := by
    rw [iteratedDeriv_fun_sum (fun j _ => by fun_prop)]
    exact Finset.sum_congr rfl fun j _ => iteratedDeriv_const_mul _ (by fun_prop)
  rw [hsum, Finset.sum_eq_single k]
  · rw [iteratedDeriv_fun_pow_zero, ite_eq_left rfl]
    have hf : ((k.val + 1).factorial : ℝ) ≠ 0 := by positivity
    field_simp [hf]
  · intro j _ hjk
    have hne : k.val + 1 ≠ j.val + 1 := fun h => hjk (Fin.ext (by omega))
    rw [iteratedDeriv_fun_pow_zero, ite_eq_right hne, Nat.cast_zero, mul_zero]
  · simp

/-- `deriv (direction) θ` as a smooth vector `(-sin θ, cos θ)`. -/
def dirDeriv (θ : ℝ) : P := !₂[-Real.sin θ, Real.cos θ]

theorem hasDerivAt_direction (θ : ℝ) : HasDerivAt direction (dirDeriv θ) θ := by
  have h1 := ((Real.hasDerivAt_cos θ).smul_const (!₂[(1 : ℝ), 0])).add
    ((Real.hasDerivAt_sin θ).smul_const (!₂[(0 : ℝ), 1]))
  refine (h1.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)).congr_deriv ?_
  · ext i; fin_cases i <;> simp [direction]
  · ext i; fin_cases i <;> simp [dirDeriv]

theorem inner_direction_velocity_normalAngle (b σ : Bool) (g : ℝ → ℝ) (t : ℝ) :
    inner ℝ (direction (normalAngle b σ g t)) (velocity b (deriv g t)) = 0 := by
  rw [normalAngle, Function.comp_apply, angle_direction, real_inner_smul_left]
  have h0 : inner ℝ (basisVec (!b) - deriv g t • basisVec b) (velocity b (deriv g t)) = 0 := by
    rw [velocity, inner_add_right, real_inner_smul_right, inner_sub_left, inner_sub_left,
      real_inner_smul_left, real_inner_smul_left]
    cases b <;> simp [basisVec, PiLp.inner_apply, Fin.sum_univ_two, EuclideanSpace.norm_eq]
  rw [h0, mul_zero]

private theorem contDiffAt_iteratedDeriv {f : ℝ → ℝ} {x : ℝ} (hf : ContDiffAt ℝ ∞ f x) (m : ℕ) :
    ContDiffAt ℝ ∞ (iteratedDeriv m f) x := by
  induction m with
  | zero => simpa using hf
  | succ m ih =>
    rw [iteratedDeriv_succ]
    exact (ih.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const

/-- Key identity: if `H (dir (θ t)) = ⟨dir (θ t), arc X b f t⟩` near `0` with `θ = normalAngle b σ f`
and `f''(0) ≠ 0`, then `deriv (H ∘ direction) ∘ θ =ᶠ[𝓝 0] fun t => ⟨dirDeriv (θ t), arc X b f t⟩`. -/
theorem support_deriv_eq_inner {H : P → ℝ} {X : P} {b σ : Bool} {f : ℝ → ℝ}
    (hH : ContDiff ℝ ∞ (H ∘ direction)) (hf : ContDiffAt ℝ ∞ f 0) (hf2 : iteratedDeriv 2 f 0 ≠ 0)
    (hsup : (fun t => H (direction (normalAngle b σ f t))) =ᶠ[𝓝 (0 : ℝ)]
      fun t => inner ℝ (direction (normalAngle b σ f t)) (arc X b f t)) :
    (deriv (H ∘ direction) ∘ normalAngle b σ f) =ᶠ[𝓝 (0 : ℝ)]
      fun t => inner ℝ (dirDeriv (normalAngle b σ f t)) (arc X b f t) := by
  let θ := normalAngle b σ f
  have hf_ev : ∀ᶠ t in 𝓝 (0 : ℝ), ContDiffAt ℝ 2 f t :=
    (hf.of_le (show (2 : ℕ∞ω) ≤ ∞ by simp)).eventually (by simp)
  have hdf_sm : ContDiffAt ℝ ∞ (deriv f) 0 := by
    simpa [iteratedDeriv_one] using contDiffAt_iteratedDeriv hf 1
  have hθ_sm : ContDiffAt ℝ ∞ θ 0 :=
    ((angle_analytic b σ).of_le (by simp)).contDiffAt.comp 0 hdf_sm
  have hθ'_0 : deriv θ 0 ≠ 0 := by
    have ha := ((angle_analytic b σ).differentiable (by simp) (deriv f 0)).hasDerivAt
    have hd : HasDerivAt (deriv f) (iteratedDeriv 2 f 0) 0 := by
      have h1 := (hdf_sm.differentiableAt (by simp)).hasDerivAt
      simpa [iteratedDeriv_succ, iteratedDeriv_one] using h1
    change deriv (angle b σ ∘ deriv f) 0 ≠ 0
    rw [(ha.comp 0 hd).deriv]
    exact mul_ne_zero (angle_ne b σ _) hf2
  have hθ'_ev : ∀ᶠ t in 𝓝 (0 : ℝ), deriv θ t ≠ 0 :=
    ((contDiffAt_iteratedDeriv hθ_sm 1).continuousAt.congr
      (Eventually.of_forall fun t => congrFun iteratedDeriv_one t)).eventually
      (eventually_ne_nhds hθ'_0)
  have hsup_ev := hsup.eventuallyEq_nhds
  filter_upwards [hf_ev, hθ'_ev, hsup_ev] with t hft hθ't hst
  have hθ_t : HasDerivAt θ (deriv θ t) t := by
    have hdf_t : ContDiffAt ℝ 1 (deriv f) t :=
      (hft.fderiv_right (m := 1) (by decide)).clm_apply contDiffAt_const
    have hsm : ContDiffAt ℝ 1 θ t :=
      ((angle_analytic b σ).of_le (by simp)).contDiffAt.comp t hdf_t
    exact (hsm.differentiableAt (by simp)).hasDerivAt
  have hlhs : HasDerivAt (fun r => (H ∘ direction) (θ r)) (deriv (H ∘ direction) (θ t) * deriv θ t) t :=
    ((hH.differentiable (by simp) (θ t)).hasDerivAt).comp t hθ_t
  have hdir_t : HasDerivAt (fun r => direction (θ r)) (deriv θ t • dirDeriv (θ t)) t :=
    (hasDerivAt_direction (θ t)).scomp t hθ_t
  have harc_t : HasDerivAt (arc X b f) (velocity b (deriv f t)) t := by
    have hfd : HasDerivAt f (deriv f t) t := (hft.differentiableAt (by simp)).hasDerivAt
    simpa only [velocity, one_smul] using! (((hasDerivAt_id' t).smul_const (basisVec b)).add
      (hfd.smul_const (basisVec (!b)))).const_add X
  have hrhs : HasDerivAt (fun r => inner ℝ (direction (θ r)) (arc X b f r))
      (inner ℝ (direction (θ t)) (velocity b (deriv f t)) +
        inner ℝ (deriv θ t • dirDeriv (θ t)) (arc X b f t)) t :=
    hdir_t.inner ℝ harc_t
  have heq := (hlhs.congr_of_eventuallyEq hst.symm).unique hrhs
  rw [inner_direction_velocity_normalAngle, zero_add, real_inner_smul_left, mul_comm (deriv θ t)] at heq
  exact mul_right_cancel₀ hθ't heq

/-- Recursive Bell-inversion formula: given `u_j = u^{(j)}(0)` (`j = 1..4`, `u_1 ≠ 0`) and
`c_n = (w ∘ u)^{(n)}(0)` (`n = 0..4`), computes `w^{(n)}(u(0))` for `n = 0..4`. -/
def bellW1 (u1 c1 : ℝ) : ℝ := c1 / u1
def bellW2 (u1 u2 c1 c2 : ℝ) : ℝ := (c2 - bellW1 u1 c1 * u2) / u1 ^ 2
def bellW3 (u1 u2 u3 c1 c2 c3 : ℝ) : ℝ :=
  (c3 - 3 * u1 * u2 * bellW2 u1 u2 c1 c2 - u3 * bellW1 u1 c1) / u1 ^ 3
def bellW4 (u1 u2 u3 u4 c1 c2 c3 c4 : ℝ) : ℝ :=
  (c4 - 6 * u1 ^ 2 * u2 * bellW3 u1 u2 u3 c1 c2 c3 -
    (4 * u1 * u3 + 3 * u2 ^ 2) * bellW2 u1 u2 c1 c2 - u4 * bellW1 u1 c1) / u1 ^ 4

def bellInvert (u1 u2 u3 u4 c0 c1 c2 c3 c4 : ℝ) : Fin 5 → ℝ
  | ⟨0, _⟩ => c0
  | ⟨1, _⟩ => bellW1 u1 c1
  | ⟨2, _⟩ => bellW2 u1 u2 c1 c2
  | ⟨3, _⟩ => bellW3 u1 u2 u3 c1 c2 c3
  | ⟨4, _⟩ => bellW4 u1 u2 u3 u4 c1 c2 c3 c4

theorem bellInvert_correct {u w : ℝ → ℝ} (hu : ContDiffAt ℝ ∞ u 0)
    (hw : ContDiffAt ℝ ∞ w (u 0)) (hu1 : deriv u 0 ≠ 0) (k : Fin 5) :
    bellInvert (iteratedDeriv 1 u 0) (iteratedDeriv 2 u 0) (iteratedDeriv 3 u 0)
      (iteratedDeriv 4 u 0) (iteratedDeriv 0 (w ∘ u) 0) (iteratedDeriv 1 (w ∘ u) 0)
      (iteratedDeriv 2 (w ∘ u) 0) (iteratedDeriv 3 (w ∘ u) 0) (iteratedDeriv 4 (w ∘ u) 0) k =
    iteratedDeriv k.val w (u 0) := by
  have hu_c (m : ℕ) : ∀ᶠ t in 𝓝 (0 : ℝ), DifferentiableAt ℝ (iteratedDeriv m u) t :=
    (((contDiffAt_iteratedDeriv hu m).of_le (show (1 : ℕ∞ω) ≤ ∞ by simp)).eventually (by simp)).mono
      fun _ ht => ht.differentiableAt (by simp)
  have hw_c (m : ℕ) : ∀ᶠ t in 𝓝 (0 : ℝ), DifferentiableAt ℝ (iteratedDeriv m w) (u t) :=
    (hu.continuousAt.tendsto.eventually
      (((contDiffAt_iteratedDeriv hw m).of_le (show (1 : ℕ∞ω) ≤ ∞ by simp)).eventually (by simp))).mono
      fun _ ht => ht.differentiableAt (by simp)
  have h1_ev : deriv (w ∘ u) =ᶠ[𝓝 (0 : ℝ)] fun t => deriv w (u t) * deriv u t := by
    filter_upwards [hw_c 0, hu_c 0] with t hwt hut
    exact deriv_comp t (by simpa using hwt) (by simpa using hut)
  have h2_ev : iteratedDeriv 2 (w ∘ u) =ᶠ[𝓝 (0 : ℝ)] fun t =>
      iteratedDeriv 2 w (u t) * (deriv u t) ^ 2 + deriv w (u t) * iteratedDeriv 2 u t := by
    have h1' := h1_ev.eventuallyEq_nhds
    filter_upwards [h1', hw_c 1, hu_c 0, hu_c 1] with t hdt hwt1 hut0 hut1
    rw [iteratedDeriv_succ, iteratedDeriv_one, hdt.deriv_eq]
    have hd1 : HasDerivAt (fun r => deriv w (u r)) (iteratedDeriv 2 w (u t) * deriv u t) t := by
      have hcomp : HasDerivAt (deriv w) (iteratedDeriv 2 w (u t)) (u t) := by
        rw [iteratedDeriv_succ, iteratedDeriv_one]
        exact (by simpa using hwt1 : DifferentiableAt ℝ (deriv w) (u t)).hasDerivAt
      exact hcomp.comp t (by simpa using hut0 : DifferentiableAt ℝ u t).hasDerivAt
    have hd2 : HasDerivAt (deriv u) (iteratedDeriv 2 u t) t := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
      exact (by simpa using hut1 : DifferentiableAt ℝ (deriv u) t).hasDerivAt
    rw [(hd1.fun_mul hd2).deriv]; ring
  have h3_ev : iteratedDeriv 3 (w ∘ u) =ᶠ[𝓝 (0 : ℝ)] fun t =>
      iteratedDeriv 3 w (u t) * (deriv u t) ^ 3 +
      3 * deriv u t * iteratedDeriv 2 u t * iteratedDeriv 2 w (u t) +
      iteratedDeriv 3 u t * deriv w (u t) := by
    have h2' := h2_ev.eventuallyEq_nhds
    filter_upwards [h2', hw_c 1, hw_c 2, hu_c 0, hu_c 1, hu_c 2] with t hdt hwt1 hwt2 hut0 hut1 hut2
    rw [iteratedDeriv_succ (n := 2), hdt.deriv_eq]
    have du0 : HasDerivAt u (deriv u t) t := (by simpa using hut0 : DifferentiableAt ℝ u t).hasDerivAt
    have du1 : HasDerivAt (deriv u) (iteratedDeriv 2 u t) t := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
      exact (by simpa using hut1 : DifferentiableAt ℝ (deriv u) t).hasDerivAt
    have du2 : HasDerivAt (iteratedDeriv 2 u) (iteratedDeriv 3 u t) t := by
      rw [iteratedDeriv_succ (n := 2)]; exact hut2.hasDerivAt
    have dw1 : HasDerivAt (fun r => deriv w (u r)) (iteratedDeriv 2 w (u t) * deriv u t) t := by
      have hcomp : HasDerivAt (deriv w) (iteratedDeriv 2 w (u t)) (u t) := by
        rw [iteratedDeriv_succ, iteratedDeriv_one]
        exact (by simpa using hwt1 : DifferentiableAt ℝ (deriv w) (u t)).hasDerivAt
      exact hcomp.comp t du0
    have dw2 : HasDerivAt (fun r => iteratedDeriv 2 w (u r)) (iteratedDeriv 3 w (u t) * deriv u t) t := by
      have hcomp : HasDerivAt (iteratedDeriv 2 w) (iteratedDeriv 3 w (u t)) (u t) := by
        rw [iteratedDeriv_succ (n := 2)]; exact hwt2.hasDerivAt
      exact hcomp.comp t du0
    have htot := (dw2.fun_mul (du1.fun_pow 2)).fun_add (dw1.fun_mul du2)
    rw [htot.deriv]; ring
  have h4_0 :
      iteratedDeriv 4 (w ∘ u) 0 =
        iteratedDeriv 4 w (u 0) * (deriv u 0) ^ 4 +
        6 * (deriv u 0) ^ 2 * iteratedDeriv 2 u 0 * iteratedDeriv 3 w (u 0) +
        (4 * deriv u 0 * iteratedDeriv 3 u 0 + 3 * (iteratedDeriv 2 u 0) ^ 2) * iteratedDeriv 2 w (u 0) +
        iteratedDeriv 4 u 0 * deriv w (u 0) := by
    rw [iteratedDeriv_succ, h3_ev.deriv_eq]
    have du0 : HasDerivAt u (deriv u 0) 0 := (by simpa using (hu_c 0).self_of_nhds : DifferentiableAt ℝ u 0).hasDerivAt
    have du1 : HasDerivAt (deriv u) (iteratedDeriv 2 u 0) 0 := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
      exact (by simpa using (hu_c 1).self_of_nhds : DifferentiableAt ℝ (deriv u) 0).hasDerivAt
    have du2 : HasDerivAt (iteratedDeriv 2 u) (iteratedDeriv 3 u 0) 0 := by
      rw [iteratedDeriv_succ (n := 2)]; exact (hu_c 2).self_of_nhds.hasDerivAt
    have du3 : HasDerivAt (iteratedDeriv 3 u) (iteratedDeriv 4 u 0) 0 := by
      rw [iteratedDeriv_succ (n := 3)]; exact (hu_c 3).self_of_nhds.hasDerivAt
    have dw1 : HasDerivAt (fun r => deriv w (u r)) (iteratedDeriv 2 w (u 0) * deriv u 0) 0 := by
      have hcomp : HasDerivAt (deriv w) (iteratedDeriv 2 w (u 0)) (u 0) := by
        rw [iteratedDeriv_succ (n := 1), iteratedDeriv_one]
        exact (by simpa using (hw_c 1).self_of_nhds : DifferentiableAt ℝ (deriv w) (u 0)).hasDerivAt
      exact hcomp.comp 0 du0
    have dw2 : HasDerivAt (fun r => iteratedDeriv 2 w (u r)) (iteratedDeriv 3 w (u 0) * deriv u 0) 0 := by
      have hcomp : HasDerivAt (iteratedDeriv 2 w) (iteratedDeriv 3 w (u 0)) (u 0) := by
        rw [iteratedDeriv_succ (n := 2)]; exact (hw_c 2).self_of_nhds.hasDerivAt
      exact hcomp.comp 0 du0
    have dw3 : HasDerivAt (fun r => iteratedDeriv 3 w (u r)) (iteratedDeriv 4 w (u 0) * deriv u 0) 0 := by
      have hcomp : HasDerivAt (iteratedDeriv 3 w) (iteratedDeriv 4 w (u 0)) (u 0) := by
        rw [iteratedDeriv_succ (n := 3)]; exact (hw_c 3).self_of_nhds.hasDerivAt
      exact hcomp.comp 0 du0
    have hterm1 := dw3.fun_mul (du1.fun_pow 3)
    have hterm2 := (((du1.const_mul 3).fun_mul du2).fun_mul dw2)
    have hterm3 := du3.fun_mul dw1
    rw [((hterm1.fun_add hterm2).fun_add hterm3).deriv]; ring
  have hc0 : iteratedDeriv 0 (w ∘ u) 0 = w (u 0) := by simp
  have hc1 : iteratedDeriv 1 (w ∘ u) 0 = deriv w (u 0) * deriv u 0 := by
    rw [iteratedDeriv_one]; exact h1_ev.self_of_nhds
  have hc2 : iteratedDeriv 2 (w ∘ u) 0 =
      iteratedDeriv 2 w (u 0) * (deriv u 0) ^ 2 + deriv w (u 0) * iteratedDeriv 2 u 0 := h2_ev.self_of_nhds
  have hc3 : iteratedDeriv 3 (w ∘ u) 0 =
      iteratedDeriv 3 w (u 0) * (deriv u 0) ^ 3 +
      3 * deriv u 0 * iteratedDeriv 2 u 0 * iteratedDeriv 2 w (u 0) +
      iteratedDeriv 3 u 0 * deriv w (u 0) := h3_ev.self_of_nhds
  have hu1' : iteratedDeriv 1 u 0 = deriv u 0 := congrFun iteratedDeriv_one 0
  fin_cases k
  · simp [bellInvert, hc0]
  · simp only [bellInvert, bellW1, hc1, hu1', iteratedDeriv_one]
    field_simp [hu1]
  · simp only [bellInvert, bellW1, bellW2, hc1, hc2, hu1']
    field_simp [hu1]; ring
  · simp only [bellInvert, bellW1, bellW2, bellW3, hc1, hc2, hc3, hu1']
    field_simp [hu1]; ring
  · simp only [bellInvert, bellW1, bellW2, bellW3, bellW4, hc1, hc2, hc3, h4_0, hu1']
    field_simp [hu1]; ring

/-- Explicit smooth/analytic conversion of a 5th-order graph jet `(X, d_1..d_5)` with `d_2 ≠ 0`
into `(θ₀, (H ∘ direction)^{(0..5)}(θ₀))`. -/
def graphToAngle (b σ : Bool) (d : Fin 5 → ℝ) : ℝ := angle b σ (d 0)

def jetU5 (b σ : Bool) (n : ℕ) (p : P × (Fin 5 → ℝ)) : ℝ :=
  iteratedDeriv n (normalAngle b σ (poly5 p.2)) 0

def jetC5 (b σ : Bool) (n : ℕ) (p : P × (Fin 5 → ℝ)) : ℝ :=
  iteratedDeriv n (fun t => inner ℝ (dirDeriv (normalAngle b σ (poly5 p.2) t)) (arc p.1 b (poly5 p.2) t)) 0

def graphToSupportJet5Pair (b σ : Bool) (p : P × (Fin 5 → ℝ)) : Fin 6 → ℝ :=
  fun m => match m with
    | ⟨0, _⟩ => inner ℝ (direction (angle b σ (p.2 0))) p.1
    | ⟨k + 1, hk⟩ => bellInvert (jetU5 b σ 1 p) (jetU5 b σ 2 p) (jetU5 b σ 3 p) (jetU5 b σ 4 p)
        (jetC5 b σ 0 p) (jetC5 b σ 1 p) (jetC5 b σ 2 p) (jetC5 b σ 3 p) (jetC5 b σ 4 p) ⟨k, by omega⟩

def graphToSupportJet5 (b σ : Bool) (X : P) (d : Fin 5 → ℝ) : Fin 6 → ℝ :=
  graphToSupportJet5Pair b σ (X, d)

theorem graphToAngle_smooth (b σ : Bool) : ContDiff ℝ ω (graphToAngle b σ) :=
  (angle_analytic b σ).comp (contDiff_apply ℝ (fun _ : Fin 5 => ℝ) 0)

theorem param_iteratedDeriv_smooth {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → ℝ → ℝ} (hF : ContDiff ℝ ω (uncurry F)) (n : ℕ) :
    ContDiff ℝ ω (fun x : E => iteratedDeriv n (F x) 0) := by
  have h1 := param_jets hF n
  have h2 : ContDiff ℝ ω (fun x : E => iteratedFDeriv ℝ n (F x) 0) :=
    h1.comp (contDiff_id.prodMk contDiff_const)
  have h3 : ContDiff ℝ ω (fun x : E => iteratedFDeriv ℝ n (F x) 0 (fun _ => (1 : ℝ))) :=
    (ContinuousMultilinearMap.apply ℝ (fun _ : Fin n => ℝ) ℝ (fun _ => (1 : ℝ))).contDiff.comp h2
  have heq : (fun x : E => iteratedDeriv n (F x) 0) =
      fun x : E => iteratedFDeriv ℝ n (F x) 0 (fun _ => (1 : ℝ)) :=
    funext fun x => iteratedDeriv_eq_iteratedFDeriv
  rwa [heq]

private theorem bellInvert_contDiffAt {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u1 u2 u3 u4 c0 c1 c2 c3 c4 : E → ℝ} {x : E}
    (hu1 : ContDiffAt ℝ ω u1 x) (hu2 : ContDiffAt ℝ ω u2 x)
    (hu3 : ContDiffAt ℝ ω u3 x) (hu4 : ContDiffAt ℝ ω u4 x)
    (hc0 : ContDiffAt ℝ ω c0 x) (hc1 : ContDiffAt ℝ ω c1 x)
    (hc2 : ContDiffAt ℝ ω c2 x) (hc3 : ContDiffAt ℝ ω c3 x) (hc4 : ContDiffAt ℝ ω c4 x)
    (hne : u1 x ≠ 0) (k : Fin 5) :
    ContDiffAt ℝ ω (fun y => bellInvert (u1 y) (u2 y) (u3 y) (u4 y)
      (c0 y) (c1 y) (c2 y) (c3 y) (c4 y) k) x := by
  have hw1 : ContDiffAt ℝ ω (fun y => bellW1 (u1 y) (c1 y)) x := hc1.div hu1 hne
  have hw2 : ContDiffAt ℝ ω (fun y => bellW2 (u1 y) (u2 y) (c1 y) (c2 y)) x := by
    have hnum : ContDiffAt ℝ ω (fun y => c2 y - bellW1 (u1 y) (c1 y) * u2 y) x :=
      hc2.sub (hw1.mul hu2)
    exact hnum.div (hu1.pow 2) (pow_ne_zero 2 hne)
  have hw3 : ContDiffAt ℝ ω (fun y => bellW3 (u1 y) (u2 y) (u3 y) (c1 y) (c2 y) (c3 y)) x := by
    have ht1 : ContDiffAt ℝ ω (fun y => 3 * u1 y * u2 y * bellW2 (u1 y) (u2 y) (c1 y) (c2 y)) x :=
      (((contDiffAt_const (c := (3 : ℝ))).mul hu1).mul hu2).mul hw2
    have ht2 : ContDiffAt ℝ ω (fun y => u3 y * bellW1 (u1 y) (c1 y)) x := hu3.mul hw1
    exact ((hc3.sub ht1).sub ht2).div (hu1.pow 3) (pow_ne_zero 3 hne)
  have hw4 : ContDiffAt ℝ ω (fun y => bellW4 (u1 y) (u2 y) (u3 y) (u4 y) (c1 y) (c2 y) (c3 y) (c4 y)) x := by
    have ht1 : ContDiffAt ℝ ω (fun y => 6 * u1 y ^ 2 * u2 y * bellW3 (u1 y) (u2 y) (u3 y) (c1 y) (c2 y) (c3 y)) x :=
      (((contDiffAt_const (c := (6 : ℝ))).mul (hu1.pow 2)).mul hu2).mul hw3
    have ht2a : ContDiffAt ℝ ω (fun y => 4 * u1 y * u3 y + 3 * u2 y ^ 2) x :=
      (((contDiffAt_const (c := (4 : ℝ))).mul hu1).mul hu3).add ((contDiffAt_const (c := (3 : ℝ))).mul (hu2.pow 2))
    have ht2 : ContDiffAt ℝ ω (fun y => (4 * u1 y * u3 y + 3 * u2 y ^ 2) * bellW2 (u1 y) (u2 y) (c1 y) (c2 y)) x :=
      ht2a.mul hw2
    have ht3 : ContDiffAt ℝ ω (fun y => u4 y * bellW1 (u1 y) (c1 y)) x := hu4.mul hw1
    exact (((hc4.sub ht1).sub ht2).sub ht3).div (hu1.pow 4) (pow_ne_zero 4 hne)
  fin_cases k
  · exact hc0
  · exact hw1
  · exact hw2
  · exact hw3
  · exact hw4

private theorem normalAngle_poly5_smooth (b σ : Bool) :
    ContDiff ℝ ω (fun p : (P × (Fin 5 → ℝ)) × ℝ => normalAngle b σ (poly5 p.1.2) p.2) := by
  have hder : ContDiff ℝ ω (fun p : (P × (Fin 5 → ℝ)) × ℝ => deriv (poly5 p.1.2) p.2) := by
    have heq : (fun p : (P × (Fin 5 → ℝ)) × ℝ => deriv (poly5 p.1.2) p.2) =
        fun p => p.1.2 0 + p.1.2 1 * p.2 + (p.1.2 2 / 2) * p.2 ^ 2 +
          (p.1.2 3 / 6) * p.2 ^ 3 + (p.1.2 4 / 24) * p.2 ^ 4 := by
      funext ⟨⟨_, d'⟩, t⟩
      have hd : HasDerivAt (poly5 d')
          (d' 0 + d' 1 * t + (d' 2 / 2) * t ^ 2 + (d' 3 / 6) * t ^ 3 + (d' 4 / 24) * t ^ 4) t := by
        unfold poly5
        have h0 := (hasDerivAt_id' t).const_mul (d' 0)
        have h1 := ((hasDerivAt_id' t).pow 2).const_mul (d' 1 / 2)
        have h2 := ((hasDerivAt_id' t).pow 3).const_mul (d' 2 / 6)
        have h3 := ((hasDerivAt_id' t).pow 4).const_mul (d' 3 / 24)
        have h4 := ((hasDerivAt_id' t).pow 5).const_mul (d' 4 / 120)
        convert (((h0.add h1).add h2).add h3).add h4 using 1
        ring
      exact hd.deriv
    rw [heq]
    have hd (k : Fin 5) : ContDiff ℝ ω (fun p : (P × (Fin 5 → ℝ)) × ℝ => p.1.2 k) :=
      (contDiff_apply ℝ (fun _ : Fin 5 => ℝ) k).comp contDiff_fst.snd
    exact (((((hd 0).add ((hd 1).mul contDiff_snd)).add
      (((hd 2).div_const 2).mul (contDiff_snd.pow 2))).add
      (((hd 3).div_const 6).mul (contDiff_snd.pow 3))).add
      (((hd 4).div_const 24).mul (contDiff_snd.pow 4)))
  exact (angle_analytic b σ).comp hder

private theorem jetU5_smooth (b σ : Bool) (n : ℕ) : ContDiff ℝ ω (jetU5 b σ n) := by
  let F : (P × (Fin 5 → ℝ)) → ℝ → ℝ := fun p t => normalAngle b σ (poly5 p.2) t
  have hF : ContDiff ℝ ω (uncurry F) := by
    have heq : uncurry F = fun p : (P × (Fin 5 → ℝ)) × ℝ => normalAngle b σ (poly5 p.1.2) p.2 := by
      funext ⟨⟨_, _⟩, _⟩; rfl
    rw [heq]
    exact normalAngle_poly5_smooth b σ
  have hres := param_iteratedDeriv_smooth (E := P × (Fin 5 → ℝ)) (F := F) hF n
  have heq2 : jetU5 b σ n = fun p : P × (Fin 5 → ℝ) => iteratedDeriv n (F p) 0 := by
    funext ⟨_, _⟩; rfl
  rwa [heq2]

private theorem jetC5_smooth (b σ : Bool) (n : ℕ) : ContDiff ℝ ω (jetC5 b σ n) := by
  let F : (P × (Fin 5 → ℝ)) → ℝ → ℝ := fun p t =>
    inner ℝ (dirDeriv (normalAngle b σ (poly5 p.2) t)) (arc p.1 b (poly5 p.2) t)
  have hc_all : ContDiff ℝ ω (fun p : (P × (Fin 5 → ℝ)) × ℝ =>
      inner ℝ (dirDeriv (normalAngle b σ (poly5 p.1.2) p.2))
        (arc p.1.1 b (poly5 p.1.2) p.2)) := by
    have hdd : ContDiff ℝ ω dirDeriv := by
      apply contDiff_euclidean.mpr; intro i; fin_cases i
      · exact Real.contDiff_sin.neg
      · exact Real.contDiff_cos
    have harc : ContDiff ℝ ω (fun p : (P × (Fin 5 → ℝ)) × ℝ => arc p.1.1 b (poly5 p.1.2) p.2) := by
      unfold arc
      exact contDiff_fst.fst.add ((contDiff_snd.smul contDiff_const).add
        ((poly5_smooth.comp (contDiff_fst.snd.prodMk contDiff_snd)).smul contDiff_const))
    exact (hdd.comp (normalAngle_poly5_smooth b σ)).inner ℝ harc
  have hF : ContDiff ℝ ω (uncurry F) := by
    have heq : uncurry F = fun p : (P × (Fin 5 → ℝ)) × ℝ =>
        inner ℝ (dirDeriv (normalAngle b σ (poly5 p.1.2) p.2))
          (arc p.1.1 b (poly5 p.1.2) p.2) := by
      funext ⟨⟨_, _⟩, _⟩; rfl
    rw [heq]
    exact hc_all
  have hres := param_iteratedDeriv_smooth (E := P × (Fin 5 → ℝ)) (F := F) hF n
  have heq2 : jetC5 b σ n = fun p : P × (Fin 5 → ℝ) => iteratedDeriv n (F p) 0 := by
    funext ⟨_, _⟩; rfl
  rwa [heq2]

private theorem jetU5_one_ne (b σ : Bool) {X : P} {d : Fin 5 → ℝ} (hd2 : d 1 ≠ 0) :
    jetU5 b σ 1 (X, d) ≠ 0 := by
  dsimp only [jetU5]
  rw [iteratedDeriv_one]
  have hsm : ContDiffAt ℝ ∞ (poly5 d) 0 :=
    (poly5_smooth.of_le (by simp)).contDiffAt.comp (f := fun t => (d, t)) 0
      (contDiffAt_const.prodMk contDiffAt_id)
  have ha := ((angle_analytic b σ).differentiable (by simp) (deriv (poly5 d) 0)).hasDerivAt
  have hd : HasDerivAt (deriv (poly5 d)) (iteratedDeriv 2 (poly5 d) 0) 0 := by
    have hdf : ContDiffAt ℝ ∞ (deriv (poly5 d)) 0 := by
      simpa [iteratedDeriv_one] using contDiffAt_iteratedDeriv hsm 1
    simpa [iteratedDeriv_succ, iteratedDeriv_one] using (hdf.differentiableAt (by simp)).hasDerivAt
  change deriv (angle b σ ∘ deriv (poly5 d)) 0 ≠ 0
  rw [(ha.comp 0 hd).deriv, show iteratedDeriv 2 (poly5 d) 0 = d 1 from poly5_iteratedDeriv d 1]
  exact mul_ne_zero (angle_ne b σ _) hd2

theorem graphToSupportJet5_smooth (b σ : Bool) {X : P} {d : Fin 5 → ℝ} (hd2 : d 1 ≠ 0) :
    ContDiffAt ℝ ω (fun p : P × (Fin 5 → ℝ) => graphToSupportJet5 b σ p.1 p.2) (X, d) := by
  change ContDiffAt ℝ ω (graphToSupportJet5Pair b σ) (X, d)
  have hu1_ne : jetU5 b σ 1 (X, d) ≠ 0 := jetU5_one_ne b σ hd2
  have hu (n : ℕ) : ContDiffAt ℝ ω (jetU5 b σ n) (X, d) := (jetU5_smooth b σ n).contDiffAt
  have hc (n : ℕ) : ContDiffAt ℝ ω (jetC5 b σ n) (X, d) := (jetC5_smooth b σ n).contDiffAt
  have h0 : ContDiffAt ℝ ω (fun p : P × (Fin 5 → ℝ) =>
      inner ℝ (direction (angle b σ (p.2 0))) p.1) (X, d) := by
    have hdir : ContDiff ℝ ω direction := by
      apply contDiff_euclidean.mpr; intro i; fin_cases i
      · exact Real.contDiff_cos
      · exact Real.contDiff_sin
    exact ((hdir.comp (angle_analytic b σ)).contDiffAt.comp (X, d)
      ((contDiff_apply ℝ (fun _ : Fin 5 => ℝ) 0).contDiffAt.comp (X, d) contDiffAt_snd)).inner ℝ
        contDiffAt_fst
  apply contDiffAt_pi.mpr
  intro m
  rcases m with ⟨m, hm⟩
  cases m with
  | zero => exact h0
  | succ r =>
    dsimp only [graphToSupportJet5Pair]
    exact bellInvert_contDiffAt (hu 1) (hu 2) (hu 3) (hu 4)
      (hc 0) (hc 1) (hc 2) (hc 3) (hc 4) hu1_ne ⟨r, by omega⟩

/-- Matching lemma: if two smooth 1D functions agree through order `N` at `0`, their compositions
with any smooth outer function agree through order `N` at `0`. -/
theorem iteratedDeriv_comp_eq_of_jet_eq {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : ℝ → E} {f g : ℝ → ℝ} {N : ℕ}
    (hT : ContDiffAt ℝ ∞ T (f 0)) (hf : ContDiffAt ℝ ∞ f 0) (hg : ContDiffAt ℝ ∞ g 0)
    (hfg : ∀ k ≤ N, iteratedDeriv k f 0 = iteratedDeriv k g 0) :
    ∀ k ≤ N, iteratedDeriv k (T ∘ f) 0 = iteratedDeriv k (T ∘ g) 0 := by
  have h0 : f 0 = g 0 := by simpa using hfg 0 (Nat.zero_le N)
  intro k hk
  rw [iteratedDeriv_vcomp_eq_sum_orderedFinpartition (i := k) hT hf (by simp),
    iteratedDeriv_vcomp_eq_sum_orderedFinpartition (i := k) (h0 ▸ hT) hg (by simp), h0]
  refine Finset.sum_congr rfl fun c _ => ?_
  congr 1
  funext j
  exact hfg (c.partSize j) ((c.partSize_le j).trans hk)

theorem graphToSupportJet5_eq {H : P → ℝ} {X : P} {b σ : Bool} {f : ℝ → ℝ}
    (hH : ContDiff ℝ ∞ (H ∘ direction)) (hf0 : f 0 = 0) (hf : ContDiffAt ℝ ∞ f 0)
    (hf2 : iteratedDeriv 2 f 0 ≠ 0)
    (hsup : ∀ᶠ t in 𝓝 (0 : ℝ), H (direction (normalAngle b σ f t)) =
      inner ℝ (direction (normalAngle b σ f t)) (arc X b f t)) :
    let d : Fin 5 → ℝ := fun k => iteratedDeriv (k.val + 1) f 0
    graphToAngle b σ d = normalAngle b σ f 0 ∧
    ∀ m : Fin 6, iteratedDeriv m.val (H ∘ direction) (normalAngle b σ f 0) =
      graphToSupportJet5 b σ X d m := by
  intro d
  have hd_eq : ∀ k ≤ 5, iteratedDeriv k (poly5 d) 0 = iteratedDeriv k f 0 := by
    intro k hk
    cases k with
    | zero => simp [poly5_zero, hf0]
    | succ r => exact poly5_iteratedDeriv d ⟨r, by omega⟩
  have hfp_sm : ContDiffAt ℝ ∞ (poly5 d) 0 :=
    (poly5_smooth.of_le (by simp)).contDiffAt.comp (f := fun t => (d, t)) 0
      (contDiffAt_const.prodMk contDiffAt_id)
  have hdfp_sm : ContDiffAt ℝ ∞ (deriv (poly5 d)) 0 := by
    simpa [iteratedDeriv_one] using contDiffAt_iteratedDeriv hfp_sm 1
  have hdf_sm : ContDiffAt ℝ ∞ (deriv f) 0 := by
    simpa [iteratedDeriv_one] using contDiffAt_iteratedDeriv hf 1
  have hder_eq : ∀ k ≤ 4, iteratedDeriv k (deriv (poly5 d)) 0 = iteratedDeriv k (deriv f) 0 := by
    intro k hk; simp only [← iteratedDeriv_succ']; exact hd_eq (k + 1) (by omega)
  have hθ_eq : ∀ k ≤ 4, iteratedDeriv k (normalAngle b σ (poly5 d)) 0 =
      iteratedDeriv k (normalAngle b σ f) 0 :=
    iteratedDeriv_comp_eq_of_jet_eq ((angle_analytic b σ).of_le (by simp)).contDiffAt hdfp_sm hdf_sm hder_eq
  have hθ0 : graphToAngle b σ d = normalAngle b σ f 0 := by
    simp [graphToAngle, normalAngle, d, iteratedDeriv_one]
  refine ⟨hθ0, fun m => ?_⟩
  have hθ_sm : ContDiffAt ℝ ∞ (normalAngle b σ f) 0 :=
    ((angle_analytic b σ).of_le (by simp)).contDiffAt.comp 0 hdf_sm
  have hθ'_0 : deriv (normalAngle b σ f) 0 ≠ 0 := by
    have ha := ((angle_analytic b σ).differentiable (by simp) (deriv f 0)).hasDerivAt
    have hd : HasDerivAt (deriv f) (iteratedDeriv 2 f 0) 0 := by
      simpa [iteratedDeriv_succ, iteratedDeriv_one] using (hdf_sm.differentiableAt (by simp)).hasDerivAt
    change deriv (angle b σ ∘ deriv f) 0 ≠ 0
    rw [(ha.comp 0 hd).deriv]; exact mul_ne_zero (angle_ne b σ _) hf2
  have hc_eq : ∀ k ≤ 4,
      iteratedDeriv k (fun t => inner ℝ (dirDeriv (normalAngle b σ (poly5 d) t)) (arc X b (poly5 d) t)) 0 =
      iteratedDeriv k (deriv (H ∘ direction) ∘ normalAngle b σ f) 0 := by
    have hsup_d := support_deriv_eq_inner hH hf hf2 hsup
    intro k hk
    rw [hsup_d.iteratedDeriv_eq k]
    have hθp_sm : ContDiffAt ℝ ∞ (normalAngle b σ (poly5 d)) 0 :=
      ((angle_analytic b σ).of_le (by simp)).contDiffAt.comp 0 hdfp_sm
    let Ψ : (ℝ × ℝ) × ℝ → ℝ := fun q =>
      inner ℝ (dirDeriv q.1.1) (X + (q.2 • basisVec b + q.1.2 • basisVec (!b)))
    have hΨ : ContDiff ℝ ∞ Ψ := by
      unfold Ψ
      have hdd : ContDiff ℝ ∞ dirDeriv := by
        apply contDiff_euclidean.mpr; intro i; fin_cases i
        · exact Real.contDiff_sin.neg
        · exact Real.contDiff_cos
      exact (hdd.comp contDiff_fst.fst).inner ℝ
        (contDiff_const.add ((contDiff_snd.smul contDiff_const).add
          (contDiff_fst.snd.smul contDiff_const)))
    have hq_eq : ∀ j ≤ 4,
        iteratedDeriv j (fun t => ((normalAngle b σ (poly5 d) t, poly5 d t), t)) 0 =
        iteratedDeriv j (fun t => ((normalAngle b σ f t, f t), t)) 0 := by
      intro j hj
      have hcomp (u : ℝ → ℝ) (v : ℝ → ℝ) (hu : ContDiffAt ℝ ∞ u 0) (hv : ContDiffAt ℝ ∞ v 0) :
          iteratedDeriv j (fun t => ((u t, v t), t)) 0 =
          ((iteratedDeriv j u 0, iteratedDeriv j v 0), iteratedDeriv j id 0) := by
        have hp : ContDiffAt ℝ ∞ (fun t => ((u t, v t), t)) 0 := (hu.prodMk hv).prodMk contDiffAt_id
        apply Prod.ext
        · apply Prod.ext
          · simp only [iteratedDeriv_eq_iteratedFDeriv]
            exact (DFunLike.congr_fun (((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
              (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ)).iteratedFDeriv_comp_left hp (i := j) (by simp)) _).symm
          · simp only [iteratedDeriv_eq_iteratedFDeriv]
            exact (DFunLike.congr_fun (((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
              (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ)).iteratedFDeriv_comp_left hp (i := j) (by simp)) _).symm
        · simp only [iteratedDeriv_eq_iteratedFDeriv]
          exact (DFunLike.congr_fun ((ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ).iteratedFDeriv_comp_left hp
            (i := j) (by simp)) _).symm
      rw [hcomp _ _ hθp_sm hfp_sm, hcomp _ _ hθ_sm hf, hθ_eq j hj, hd_eq j (by omega)]
    have h0q : ((normalAngle b σ (poly5 d) 0, poly5 d 0), (0 : ℝ)) =
        ((normalAngle b σ f 0, f 0), 0) := by
      simpa using hq_eq 0 (Nat.zero_le 4)
    have hp1 : ContDiffAt ℝ ∞ (fun t : ℝ => ((normalAngle b σ (poly5 d) t, poly5 d t), t)) 0 :=
      (hθp_sm.prodMk hfp_sm).prodMk contDiffAt_id
    have hp2 : ContDiffAt ℝ ∞ (fun t : ℝ => ((normalAngle b σ f t, f t), t)) 0 :=
      (hθ_sm.prodMk hf).prodMk contDiffAt_id
    change iteratedDeriv k (Ψ ∘ fun t => ((normalAngle b σ (poly5 d) t, poly5 d t), t)) 0 =
      iteratedDeriv k (Ψ ∘ fun t => ((normalAngle b σ f t, f t), t)) 0
    rw [iteratedDeriv_vcomp_eq_sum_orderedFinpartition (i := k) hΨ.contDiffAt hp1 (by simp),
      iteratedDeriv_vcomp_eq_sum_orderedFinpartition (i := k) hΨ.contDiffAt hp2 (by simp), h0q]
    refine Finset.sum_congr rfl fun c _ => ?_
    congr 1; funext j; exact hq_eq (c.partSize j) ((c.partSize_le j).trans hk)
  rcases m with ⟨m, hm⟩
  cases m with
  | zero =>
    have h0 := hsup.self_of_nhds
    simpa [graphToSupportJet5, graphToSupportJet5Pair, ← hθ0, graphToAngle, arc, hf0] using h0
  | succ r =>
    have hw_sm : ContDiffAt ℝ ∞ (deriv (H ∘ direction)) (normalAngle b σ f 0) := by
      simpa [iteratedDeriv_one] using contDiffAt_iteratedDeriv hH.contDiffAt 1
    have hbi := bellInvert_correct hθ_sm hw_sm hθ'_0 ⟨r, by omega⟩
    dsimp only [graphToSupportJet5, graphToSupportJet5Pair, jetU5, jetC5]
    rw [hθ_eq 1 (by decide), hθ_eq 2 (by decide), hθ_eq 3 (by decide), hθ_eq 4 (by decide),
      hc_eq 0 (by decide), hc_eq 1 (by decide), hc_eq 2 (by decide), hc_eq 3 (by decide), hc_eq 4 (by decide),
      hbi, iteratedDeriv_succ']

end MinkowskiBilliard.V4
