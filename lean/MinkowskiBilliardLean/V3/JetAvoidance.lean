module

public import MinkowskiBilliardLean.V3.PlanarSpec
public import Mathlib.Topology.MetricSpace.HausdorffDimension

/-! The dimension and compactness steps for simultaneous genericity. -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace MinkowskiBilliard.V3.Planar

/-- Countably many differentiable 36-parameter lists can be avoided in every
neighborhood of the origin of the 39-dimensional coefficient space. -/
theorem dense_avoid (D : ℕ → Set Inputs) (u : ℕ → Inputs → JetList)
    (hu : ∀ n, DifferentiableOn ℝ (u n) (D n)) :
    Dense (⋃ n, u n '' D n)ᶜ := by
  apply dense_compl_of_dimH_lt_finrank
  rw [dimH_iUnion]
  refine lt_of_le_of_lt (b := (Module.finrank ℝ Inputs : ENNReal)) (iSup_le fun n =>
    (hu n).dimH_image_le.trans ((dimH_mono (subset_univ _)).trans_eq
      (Real.dimH_univ_eq_finrank Inputs))) ?_
  apply Nat.cast_lt.mpr
  simp [Inputs, JetList, Module.finrank_pi_fintype]

def jetValues (g : P → ℝ) (t : Fin 3 → ℝ) : JetList :=
  fun i j => iteratedDeriv j.val (g ∘ direction) (t i)

theorem jetValues_close {g h : P → ℝ} {ε : ℝ} (he : 0 < ε) (hc : Near g h 12 ε)
    (t : Fin 3 → ℝ) : dist (jetValues g t) (jetValues h t) < ε := by
  apply (dist_pi_lt_iff he).mpr
  intro i
  apply (dist_pi_lt_iff he).mpr
  intro j
  rw [Real.dist_eq]
  exact hc (t i) j.val (by omega)

theorem avoid_open {K : Set Inputs} (hk : IsCompact K) (θ : Inputs → Fin 3 → ℝ)
    {J : Inputs → JetList} {g : P → ℝ} (hc : ContinuousOn (fun x => jetValues g (θ x)) K)
    (hj : ContinuousOn J K) (h : ∀ x ∈ K, jetValues g (θ x) ≠ J x) :
    ∃ ε > 0, ∀ f, Near g f 12 ε → ∀ x ∈ K, jetValues f (θ x) ≠ J x := by
  by_cases hn : K.Nonempty
  · obtain ⟨y, hy, hm⟩ := hk.exists_isMinOn hn (continuous_dist.comp_continuousOn (hc.prodMk hj))
    have he := dist_pos.mpr (h y hy)
    refine ⟨_, he, ?_⟩
    intro f hf x hx heq
    have hlt := jetValues_close he hf (θ x)
    rw [heq] at hlt
    exact hlt.not_ge (hm hx)
  exact ⟨1, one_pos, fun _ _ x hx => (hn ⟨x, hx⟩).elim⟩

/-- A smooth interpolation formula assigns to a putative jet match its
perturbation coefficients. On each parameter domain a small perturbation avoids every match. -/
theorem generic_of_jet_lists {α : Type} {valid : α → Prop} {H : α → P → ℝ}
    {goal : α → Prop} {D : ℕ → Set Inputs} {θ : ℕ → Inputs → Fin 3 → ℝ}
    {J : ℕ → Inputs → JetList}
    (hd : ∀ n, IsOpen (D n)) (hj : ∀ n, ContinuousOn (J n) (D n))
    (hc : ∀ a, valid a → ∀ n, ContinuousOn (fun x => jetValues (H a) (θ n x)) (D n))
    (hbad : ∀ a, valid a → ¬ goal a → ∃ n x, x ∈ D n ∧ jetValues (H a) (θ n x) = J n x)
    (hp : ∀ a, valid a → ∀ n k ε, 0 < ε →
      ∃ (f : JetList → α) (u : Inputs → JetList),
        DifferentiableOn ℝ u (D n) ∧
        ∀ᶠ c in 𝓝 0, valid (f c) ∧ Near (H a) (H (f c)) k ε ∧
          ∀ x ∈ D n, jetValues (H (f c)) (θ n x) = J n x → c = u x) :
    Generic valid H goal := by
  have hσ (n : ℕ) : IsSigmaCompact (D n) := by
    let _ := (hd n).locallyCompactSpace
    exact isSigmaCompact_iff_sigmaCompactSpace.mpr inferInstance
  choose K hk he using hσ
  have sub (n m : ℕ) : K n m ⊆ D n := (subset_iUnion (K n) m).trans_eq (he n)
  let U (p : ℕ) : Set α := {a | ∀ x ∈ K p.unpair.1 p.unpair.2,
    jetValues (H a) (θ p.unpair.1 x) ≠ J p.unpair.1 x}
  refine ⟨U, fun p => ⟨?_, ?_⟩, ?_⟩
  · intro a ha hmem
    obtain ⟨ε, hε, h⟩ := avoid_open (hk p.unpair.1 p.unpair.2) (θ p.unpair.1)
      ((hc a ha _).mono (sub _ _)) ((hj _).mono (sub _ _)) hmem
    exact ⟨12, ε, hε, fun b _ => h (H b)⟩
  · intro a ha k ε hε
    obtain ⟨f, u, hu, h⟩ := hp a ha p.unpair.1 k ε hε
    obtain ⟨c, hc', hv, hn, hs⟩ := (dense_avoid (fun _ => D p.unpair.1) (fun _ => u) (fun _ => hu)).inter_nhds_nonempty h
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

end MinkowskiBilliard.V3.Planar
