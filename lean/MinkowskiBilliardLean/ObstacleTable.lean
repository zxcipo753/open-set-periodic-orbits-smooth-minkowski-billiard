module

public import MinkowskiBilliardLean.RemoveObstacle

/-! Realizing a nonincident contact polygon by disjoint interior obstacles. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff
namespace MinkowskiBilliard

open Shear Obstacle

variable {I : Type} [Fintype I] [Nonempty I] {d : ℕ}
  {σ : Equiv.Perm I} {Q : I → V d} {g : I → V d → ℝ}

theorem realize_obstacles (hd : 2 ≤ d) (h : ContactData σ Q g) :
    ∃ Ω : Set (V d), Table Ω ∧
      (∃ x ∈ interior Ωᶜ, Bornology.IsBounded (connectedComponentIn Ωᶜ x)) ∧
      (∀ i, Defining Ω (Q i) (g i)) ∧
      (∀ i, openSegment ℝ (Q i) (Q (σ i)) ⊆ Ω) ∧
      ∀ i, ∀ᶠ p in 𝓝 (Q i,Q (σ i)), g i p.1 = 0 → g (σ i) p.2 = 0 →
        openSegment ℝ p.1 p.2 ⊆ Ω := by
  let K := skeleton σ Q
  have hk : IsCompact K := skeleton_compact σ Q
  obtain ⟨r,hr⟩ := hk.exists_bound_of_continuousOn continuousOn_id
  let R := r+1
  let D := Metric.ball (0:V d) R
  have hb (x : V d) (hx : x ∈ K) : ‖x‖ < R := lt_of_le_of_lt (hr x hx) (by unfold R; linarith)
  have hq (i : I) := hb _ (vertex_mem σ Q i)
  have hR := (norm_nonneg _).trans_lt (hq (Classical.arbitrary I))
  have hD : Table D := by
    obtain ⟨w,hw⟩ := (isConnected_sphere
      (Module.one_lt_rank_of_one_lt_finrank (R := ℝ) (M := V d) (by simp [V]; omega))
      (0:V d) (by norm_num : (0:ℝ) ≤ 1)).1
    rw [Metric.mem_sphere,dist_zero_right] at hw
    have he : region w (fun _ => 0) R = D := by
      ext x
      simp [mem_region,D,move,Metric.mem_ball]
    rw [← he]
    exact (Shear.table hd hw (contDiff_const (c := (0:ℝ))) hR).1
  let W := fun (i : I) => {x : V d | x ∈ D ∧
    (x ∈ K → x ∉ range Q → g i x < 0) ∧ ∀ j, j ≠ i → dist x (Q i) < dist x (Q j)}
  have hw (i : I) : W i ∈ 𝓝 (Q i) := by
    have near : ∀ᶠ x in 𝓝 (Q i), ∀ j, j ≠ i → dist x (Q i) < dist x (Q j) := by
      refine eventually_all.mpr fun j => ?_
      by_cases e : j = i
      · exact Eventually.of_forall fun _ h' => False.elim (h' e)
      have hlt : dist (Q i) (Q i) < dist (Q i) (Q j) := by
        rw [dist_self]; exact dist_pos.mpr (h.distinct.ne (Ne.symm e))
      have hd' (k : I) : ContinuousAt (fun y => dist y (Q k)) (Q i) :=
        continuousAt_id.dist continuousAt_const
      exact ((hd' i).eventually_lt (hd' j) hlt).mono fun _ hy _ => hy
    exact inter_mem (hD.2.2.1.mem_nhds (by simpa [D,Metric.mem_ball] using hq i))
      ((h.local_clear i).and near)
  choose p hp using fun i => patch_exists hd (h.zero i) (h.smooth i) (h.out i) (hw i)
  have hsep {i j : I} (hij : i ≠ j) {x : V d} (hx : x ∈ (p i).U) : x ∉ (p j).K := by
    intro hx'
    exact ((hp i hx).2.2 j hij.symm).not_ge ((hp j ((p j).subset hx')).2.2 i hij).le
  let A := fun s : Finset I => {x : V d | x ∈ D ∧ ∀ i ∈ s, x ∉ (p i).K}
  have hA (s : Finset I) : Table (A s) := by
    classical
    induction s using Finset.induction_on with
    | empty => simpa [A] using hD
    | @insert i s hin ih =>
      have heq : A (insert i s) = A s \ (p i).K := by
        ext x
        change (x ∈ D ∧ ∀ j ∈ insert i s, x ∉ (p j).K) ↔
          (x ∈ D ∧ ∀ j ∈ s, x ∉ (p j).K) ∧ x ∉ (p i).K
        rw [Finset.forall_mem_insert]
        exact ⟨fun h => ⟨⟨h.1,h.2.2⟩,h.2.1⟩,fun h => ⟨h.1.1,h.2,h.1.2⟩⟩
      rw [heq]
      apply (p i).remove ih
      exact fun x hx => ⟨(hp i hx).1,fun j hj => hsep (show i ≠ j from fun e => hin (e.symm ▸ hj)) hx⟩
  let Ω := A Finset.univ
  have ht : Table Ω := hA _
  have hh (i : I) : (p i).U \ (p i).K ⊆ Ω := by
    intro x hx
    refine ⟨(hp i hx.1).1,fun j _ => ?_⟩
    by_cases he : i = j
    · subst j; exact hx.2
    exact hsep he hx.1
  have hex (i : I) : (p i).K ⊆ Ωᶜ := fun x hx h' => h'.2 i (Finset.mem_univ i) hx
  have hg (i : I) : Defining Ω (Q i) (g i) := by
    refine ⟨h.zero i,h.nonzero i,?_⟩
    filter_upwards [h.smooth i,(p i).neighborhood,(p i).local_eq] with x hx hu he
    exact ⟨hx,⟨fun hy => he.mp (lt_of_not_ge fun hle => hex i hle hy),
      fun hy => hh i ⟨hu,(he.mpr hy).not_ge⟩⟩⟩
  have hseg (i : I) : openSegment ℝ (Q i) (Q (σ i)) ⊆ Ω := by
    intro x hx
    have hK : x ∈ K := mem_iUnion.mpr ⟨i,openSegment_subset_segment _ _ _ hx⟩
    have hne : x ∉ range Q := by rintro ⟨j,rfl⟩; exact h.clear j i hx
    refine ⟨by simpa [D,Metric.mem_ball] using hb x hK,fun j _ hy => ?_⟩
    have hu := (p j).subset hy
    exact ((p j).free x hu ((hp j hu).2.1 hK hne)).not_ge hy
  let i := Classical.arbitrary I
  exact ⟨Ω,ht,(p i).component (hD.1.subset (fun x hx => (hp i hx).1)) (hex i) (hh i),
    hg,hseg,fun j => stable_chord ht.2.2.1 (hg j) (hg (σ j)) (h.out j) (h.back j) (hseg j)⟩

omit [Fintype I] [Nonempty I] in
theorem realize_planar {J : Type} [Fintype J] [Nonempty J] {τ : Equiv.Perm J} {P : J → V 2}
    {G : J → V 2 → ℝ} (h : ContactData τ P G) :
    ∃ Ω : Set (V 2), Table Ω ∧ InteriorObstacles Ω ∧ (∀ i, Defining Ω (P i) (G i)) ∧
      (∀ i, openSegment ℝ (P i) (P (τ i)) ⊆ Ω) ∧
      ∀ i, ∀ᶠ p in 𝓝 (P i,P (τ i)), G i p.1 = 0 → G (τ i) p.2 = 0 →
        openSegment ℝ p.1 p.2 ⊆ Ω :=
  realize_obstacles le_rfl h

end MinkowskiBilliard
