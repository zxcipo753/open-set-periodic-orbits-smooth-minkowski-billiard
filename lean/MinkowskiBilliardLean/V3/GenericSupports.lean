module

public import MinkowskiBilliardLean.V3.JetPerturbation

/-! Passing from finite lists of forbidden jets to simultaneous genericity. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff
namespace MinkowskiBilliard.V3.Planar

variable {α : Type} {valid : α → Prop} {H : α → P → ℝ} {goal : α → Prop}

def Lists (valid : α → Prop) (H : α → P → ℝ) (goal : α → Prop) : Prop :=
  ∃ (D : ℕ → Set Inputs) (θ : ℕ → Inputs → Fin 3 → ℝ) (J : ℕ → Inputs → JetList),
    (∀ n, IsOpen (D n) ∧ ContDiffOn ℝ ∞ (θ n) (D n) ∧ ContDiffOn ℝ ∞ (J n) (D n) ∧
      ∀ x ∈ D n, Separate (θ n x)) ∧
    ∀ a, valid a → ¬ goal a → ∃ n x, x ∈ D n ∧ jetValues (H a) (θ n x) = J n x

def StableSupports (valid : α → Prop) (H : α → P → ℝ) : Prop :=
  ∀ a, valid a → (∀ x, x ≠ 0 → ContDiffAt ℝ ∞ (H a) x) ∧
    ∀ b : BasisFamily, ∀ᶠ c in 𝓝 0, ∃ a', valid a' ∧ H a' = b.perturb (H a) c

theorem jets_differentiable {f : P → ℝ} (hf : ContDiff ℝ ∞ (f ∘ direction)) :
    Differentiable ℝ (jetValues f) :=
  differentiable_pi.mpr fun i => differentiable_pi.mpr fun j =>
    (hf.differentiable_iteratedDeriv j.val
      (by exact_mod_cast WithTop.coe_lt_top j.val)).comp (differentiable_apply i)

theorem generic_of_lists (hs : StableSupports valid H) (hl : Lists valid H goal) :
    Generic valid H goal := by
  classical
  obtain ⟨D,θ,J,hd,hbad⟩ := hl
  obtain ⟨b,hb⟩ := BasisFamily.countable_cover
  let D' := fun n : ℕ => D n.unpair.1 ∩ (θ n.unpair.1) ⁻¹' (b n.unpair.2).patch
  have hang (a) (ha : valid a) : ContDiff ℝ ∞ (H a ∘ direction) :=
    contDiff_iff_contDiffAt.mpr fun t =>
      ((hs a ha).1 _ (direction_ne t)).comp t direction_smooth.contDiffAt
  have sub (n : ℕ) : D' n ⊆ D n.unpair.1 := inter_subset_left
  apply generic_of_jet_lists (D := D') (θ := fun n => θ n.unpair.1) (J := fun n => J n.unpair.1)
  · exact fun n => (hd _).2.1.continuousOn.isOpen_inter_preimage (hd _).1
      (b n.unpair.2).patch_open
  · exact fun n => (hd _).2.2.1.continuousOn.mono (sub n)
  · exact fun a ha n => (jets_differentiable (hang a ha)).continuous.comp_continuousOn
      ((hd _).2.1.continuousOn.mono (sub n))
  · intro a ha hg
    obtain ⟨n,x,hx,he⟩ := hbad a ha hg
    obtain ⟨m,hm⟩ := hb _ ((hd n).2.2.2 x hx)
    exact ⟨Nat.pair n m,x,by simpa [D'] using
      (show x ∈ D n ∩ (θ n) ⁻¹' (b m).patch ∧ jetValues (H a) (θ n x) = J n x from
        ⟨⟨hx,hm⟩,he⟩)⟩
  intro a ha n k ε hε
  let B := b n.unpair.2
  let t := θ n.unpair.1
  let j := J n.unpair.1
  let u := fun x => (B.matrix (t x)).inverse (j x - jetValues (H a) (t x))
  have hh : ∀ c, ∃ y, (∃ z, valid z ∧ H z = B.perturb (H a) c) →
      valid y ∧ H y = B.perturb (H a) c := by
    intro c
    by_cases h : ∃ z, valid z ∧ H z = B.perturb (H a) c
    · exact ⟨h.choose,fun _ => h.choose_spec⟩
    exact ⟨a,fun h' => (h h').elim⟩
  choose f hf using hh
  have hinv (x) (hx : x ∈ D' n) : (B.matrix (t x)).IsInvertible := hx.2
  refine ⟨f,u,?_,?_⟩
  · intro x hx
    have hθ : DifferentiableWithinAt ℝ t (D' n) x :=
      ((hd _).2.1.differentiableOn (by simp) x hx.1).mono (sub n)
    have hj : DifferentiableWithinAt ℝ j (D' n) x :=
      ((hd _).2.2.1.differentiableOn (by simp) x hx.1).mono (sub n)
    exact (((hinv x hx).contDiffAt_map_inverse.differentiableAt (n := 1) one_ne_zero).comp_differentiableWithinAt
      x ((B.matrix_diff (t x)).comp_differentiableWithinAt x hθ)).clm_apply
        (hj.sub ((jets_differentiable (hang a ha) (t x)).comp_differentiableWithinAt x hθ))
  filter_upwards [(hs a ha).2 B, eventually_near (B.perturb_smooth (hs a ha).1 0) k hε]
    with c hc hn
  obtain ⟨hv,he⟩ := hf c hc
  rw [B.perturb_zero] at hn
  refine ⟨hv,he.symm ▸ hn,?_⟩
  intro x hx h
  rw [he,B.perturb_jets (hang a ha)] at h
  symm
  apply (hinv x hx).inverse_apply_eq.mpr
  dsimp only [j,t]
  rw [← h,add_sub_cancel_left]

theorem genericNorms_of_finiteObstruction (hl : FiniteObstruction) : GenericNorms := by
  unfold GenericNorms
  apply generic_of_lists
  · intro F hF
    have hf := norm_variation hF
    exact ⟨hf.smooth,fun b => stable_norm hF b.perturb_zero
      (b.perturb_hom hf.hom) (b.perturb_smooth hf.smooth)⟩
  obtain ⟨D,θ,J,hd,h⟩ := hl
  refine ⟨D,θ,J,hd,?_⟩
  intro F hF hn
  push Not at hn
  obtain ⟨Ω,hΩ,hp,hb⟩ := hn
  obtain ⟨n,x,hx,he⟩ := h F hF Ω hΩ hp hb
  exact ⟨n,x,hx,funext fun i => funext (he i)⟩

end MinkowskiBilliard.V3.Planar
