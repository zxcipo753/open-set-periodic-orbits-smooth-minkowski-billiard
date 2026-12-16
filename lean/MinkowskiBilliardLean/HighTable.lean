module

public import MinkowskiBilliardLean.TransverseSegments

/-! Realization of arbitrary smooth contact germs in dimensions at least three by a single sheared ball. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff
namespace MinkowskiBilliard

open Shear

variable {I : Type} {d : ℕ} {σ : Equiv.Perm I} {Q : I → V d} {g : I → V d → ℝ}

structure ContactData (σ : Equiv.Perm I) (Q : I → V d) (g : I → V d → ℝ) : Prop where
  distinct : Injective Q
  clear : ∀ i j, Q i ∉ openSegment ℝ (Q j) (Q (σ j))
  smooth : ∀ i, ∀ᶠ y in 𝓝 (Q i), ContDiffAt ℝ ∞ (g i) y
  zero : ∀ i, g i (Q i) = 0
  out : ∀ i, fderiv ℝ (g i) (Q i) (Q (σ i) - Q i) < 0
  back : ∀ i, fderiv ℝ (g (σ i)) (Q (σ i)) (Q i - Q (σ i)) < 0

theorem ContactData.nonzero (h : ContactData σ Q g) (i : I) :
    fderiv ℝ (g i) (Q i) ≠ 0 := by
  intro he
  have h₁ := h.out i
  rw [he,zero_apply] at h₁
  exact lt_irrefl _ h₁

theorem ContactData.incident (h : ContactData σ Q g) {i j : I}
    (hx : Q i ∈ segment ℝ (Q j) (Q (σ j))) : i = j ∨ i = σ j := by
  obtain ⟨a,b,ha,hb,he,hq⟩ := hx
  rcases ha.eq_or_lt with e|e
  · subst a
    rw [zero_add] at he
    exact Or.inr (h.distinct (by simpa [he] using hq.symm))
  rcases hb.eq_or_lt with f|f
  · subst b
    rw [add_zero] at he
    exact Or.inl (h.distinct (by simpa [he] using hq.symm))
  exact False.elim (h.clear i j ⟨a,b,e,f,he,hq⟩)

theorem ContactData.local_clear [Finite I] (h : ContactData σ Q g) (i : I) :
    ∀ᶠ x in 𝓝 (Q i), x ∈ skeleton σ Q → x ∉ range Q → g i x < 0 := by
  have he (j : I) : ∀ᶠ x in 𝓝 (Q i), x ∈ segment ℝ (Q j) (Q (σ j)) →
      x ∉ range Q → g i x < 0 := by
    by_cases hq : Q i ∈ segment ℝ (Q j) (Q (σ j))
    · rcases h.incident hq with e|e
      · subst j
        filter_upwards [segment_entry (h.smooth i).self_of_nhds (h.zero i) (h.out i)] with x hx
        exact fun hy hn => hx hy fun e => hn ⟨i,e.symm⟩
      · subst i
        filter_upwards [segment_entry (h.smooth (σ j)).self_of_nhds (h.zero (σ j))
          (h.back j)] with x hx
        intro hy hn
        exact hx (by rw [segment_symm]; exact hy) fun e => hn ⟨σ j,e.symm⟩
    · have hc : IsCompact (segment ℝ (Q j) (Q (σ j))) := by
        rw [segment_eq_image']; exact isCompact_Icc.image (by fun_prop)
      filter_upwards [hc.isClosed.isOpen_compl.mem_nhds hq] with x hx
      exact fun hy => False.elim (hx hy)
  filter_upwards [eventually_all.mpr he] with x hx
  intro hm
  obtain ⟨j,hj⟩ := mem_iUnion.mp hm
  exact hx j hj

theorem realize_high [Fintype I] [Nonempty I] (hd : 3 ≤ d) (h : ContactData σ Q g) :
    ∃ Ω : Set (V d), Table Ω ∧ IsConnected (frontier Ω) ∧
      (∀ i, Defining Ω (Q i) (g i)) ∧
      (∀ i, openSegment ℝ (Q i) (Q (σ i)) ⊆ Ω) ∧
      ∀ i, ∀ᶠ p in 𝓝 (Q i,Q (σ i)), g i p.1 = 0 → g (σ i) p.2 = 0 →
        openSegment ℝ p.1 p.2 ⊆ Ω := by
  obtain ⟨w,hw,hn,hf⟩ := projection hd σ Q _ h.nonzero
  let K := skeleton σ Q
  have hk : IsCompact K := skeleton_compact σ Q
  obtain ⟨r,hr⟩ := hk.exists_bound_of_continuousOn continuousOn_id
  let R := r+1
  have hb (x : V d) (hx : x ∈ K) : ‖x‖ < R := lt_of_le_of_lt (hr x hx) (by unfold R; linarith)
  have hq (i : I) := hb _ (vertex_mem σ Q i)
  have hR := (norm_nonneg _).trans_lt (hq (Classical.arbitrary I))
  choose s hs he using fun i => contact_germ hw (hq i) (h.zero i) (h.smooth i) (hn i)
  let P := fun (y : V d) (a : ℝ) => ∀ x ∈ K, base w x = y → x ∉ range Q → ‖x - a • w‖ < R
  have h₀ (y : V d) : P y 0 := fun x hx _ _ => by simpa using hb x hx
  have hc (y : V d) (a : ℝ) (ha : P y a) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : P y (t*a) := by
    intro x hx hy hne
    have hx' : x ∈ Metric.ball (0:V d) R := by simpa [Metric.mem_ball] using hb x hx
    have hx'' : x - a • w ∈ Metric.ball (0:V d) R := by
      simpa [Metric.mem_ball] using ha x hx hy hne
    have hz := (convex_ball (0:V d) R) hx' hx'' (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel _ _)
    rw [show (1-t) • x + t • (x-a • w) = x - (t*a) • w by module,
      Metric.mem_ball,dist_zero_right] at hz
    exact hz
  have hh (i : I) : ∀ᶠ y in 𝓝 (base w (Q i)), ContDiffAt ℝ ∞ (s i) y ∧ P y (s i y) := by
    filter_upwards [hs i,projected_neighborhood hk w (hf i)
      ((he i).and (h.local_clear i))] with y hy hxy
    refine ⟨hy,?_⟩
    intro x hx heq hne
    subst y
    exact (hxy x hx rfl).1.mpr ((hxy x hx rfl).2 hx hne)
  have hi : Injective (fun i => base w (Q i)) :=
    fun i j hij => h.distinct (hf j (Q i) (vertex_mem σ Q i) hij)
  obtain ⟨S,hS,hl,hp⟩ := interpolate hi s P h₀ hc hh
  obtain ⟨ht,hconn⟩ := Shear.table (by omega : 2 ≤ d) hw hS hR
  let Ω := region w S R
  have hg (i : I) : Defining Ω (Q i) (g i) := by
    refine ⟨h.zero i,h.nonzero i,?_⟩
    filter_upwards [h.smooth i,he i,(base w).continuous.continuousAt.eventually (hl i)] with x hx hm hu
    refine ⟨hx,?_⟩
    rw [show Ω = region w S R from rfl,mem_region,← hm,move,move,hu]
  have hs' (i : I) : openSegment ℝ (Q i) (Q (σ i)) ⊆ Ω := by
    intro x hx
    apply (mem_region _).mpr
    apply hp _ x (mem_iUnion.mpr ⟨i,openSegment_subset_segment _ _ _ hx⟩) rfl
    rintro ⟨j,rfl⟩
    exact h.clear j i hx
  exact ⟨Ω,ht,hconn,hg,hs',fun i => stable_chord ht.2.2.1 (hg i) (hg (σ i))
    (h.out i) (h.back i) (hs' i)⟩

end MinkowskiBilliard
