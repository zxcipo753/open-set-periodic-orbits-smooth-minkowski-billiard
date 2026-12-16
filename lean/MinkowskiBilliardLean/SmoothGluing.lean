module

public import MinkowskiBilliardLean.PreparedPatch

/-! Simultaneous realization of the prescribed momenta, preserving Euclidean germs outside the selected cones and uniform jet bounds. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff
namespace MinkowskiBilliard

namespace Circular

open Real

open Caps Shear

variable {m : ℕ} {I : Type} [Fintype I] {u : I → E m} {w : I → U m → E m}
  {r ε : ℝ} {k : ℕ} {x : E m}

def Outside (r : ℝ) (u : I → E m) (x : E m) := ∀ i, ¬ Cone r (u i) x

theorem reserve (ha : Axes u) {B : Set (E m)} (hb : B.Finite)
    (he : ∀ x ∈ B, ∀ i, x ∉ Submodule.span ℝ {u i}) :
    ∃ r : ℝ, 0 < r ∧ Separated r u ∧ ∀ x ∈ B, Outside r u x := by
  obtain ⟨s,hs,-,hs'⟩ := ha.separated
  have hh : ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ x ∈ B, Outside r u x := by
    let : Fintype B := hb.fintype
    suffices h : ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ x : B, ∀ i,
        r * |height (u i) x.val| < ‖base (u i) x.val‖ from
      h.mono fun _ h' x hx i => not_le.mpr (h' ⟨x,hx⟩ i)
    apply eventually_all.mpr
    intro x
    apply eventually_all.mpr
    intro i
    have hp : base (u i) x.val ≠ 0 := by
      intro h
      exact he _ x.property i (Submodule.mem_span_singleton.mpr
        ⟨_,by simpa [h] using Shear.split (u i) x.val⟩)
    exact ((continuous_id.mul continuous_const).continuousAt.eventually
      (gt_mem_nhds (by simpa using norm_pos_iff.mpr hp))).filter_mono nhdsWithin_le_nhds
  obtain ⟨r,h₁,h₂,h₃⟩ := (hh.and ((show ∀ᶠ r in 𝓝[>] (0:ℝ), r < s from mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hs)).and self_mem_nhdsWithin)).exists
  refine ⟨r,h₃,?_,h₁⟩
  intro j y hy hj i hij
  have hle (a : I) : r * |height (u a) y| ≤ s * |height (u a) y| :=
    mul_le_mul_of_nonneg_right (le_of_lt h₂) (abs_nonneg _)
  exact lt_of_le_of_lt (hle i) (hs' j y hy (le_trans hj (hle j)) i hij)

theorem outside_round {G : I → E m → ℝ} (ho : Round r 1 G) (he : Outside r u x) :
    patched 1 u G =ᶠ[𝓝 x] fun y => ‖y‖ := by
  filter_upwards [eventually_all.mpr (fun i => correction_near ho (lt_of_not_ge (he i)))] with y hy
  simp [patched,hy]

theorem glue_caps (ha : Axes u) (hs : Separated r u) (hε : 0 < ε)
    {G : I → E m → ℝ} (hg : ∀ i, Cap r k ε (u i) (G i)) :
    ∃ F : Gauge (m+1), SmoothNorm F ∧ Close k ε F ∧
      (∀ x, Outside r u x → (F : E m → ℝ) =ᶠ[𝓝 x] fun y => ‖y‖) ∧
      ∀ i x, Cone r (u i) x → 0 < height (u i) x → (F : E m → ℝ) =ᶠ[𝓝 x] lift (u i) (G i) := by
  have ho : Round r 1 G := fun i y hy => by rw [(hg i).round y hy,one_mul]
  have hp (x : E m) (hx : x ≠ 0) : Projected (patched 1 u G) x := by
    by_cases e : ∃ i, Cone r (u i) x
    · obtain ⟨i,hi⟩ := e
      exact ⟨_,_,_,(hg i).strong,cone_ne hx hi,separate (u i),patched_cone ha ho hs hx hi⟩
    push Not at e
    exact round_profile one_pos hx (by simpa only [one_mul] using outside_round ho e)
  obtain ⟨F,hF,hf⟩ := projected_norm patched_hom hp
  refine ⟨F,hF,?_,fun x h => by rw [hf]; exact outside_round ho h,?_⟩
  · rw [hf]
    intro x hx j hj
    have hn : x ≠ 0 := by intro e; simp [e] at hx
    by_cases e : ∃ i, Cone r (u i) x
    · obtain ⟨i,hi⟩ := e
      have he : patched 1 u G =ᶠ[𝓝 x] singleCap (u i) (G i) := by
        filter_upwards [patched_cone ha ho hs hn hi,
          (height (u i)).continuous.continuousAt.eventually_ne (cone_ne hn hi)] with y hy hy'
        rw [hy,cap_eq (ha.1 i) hy']
      rw [(he.iteratedFDeriv (𝕜 := ℝ) j).eq_of_nhds]
      exact (hg i).close x hx j hj
    push Not at e
    rw [((outside_round ho e).iteratedFDeriv (𝕜 := ℝ) j).eq_of_nhds,dist_self]
    exact hε
  intro i x hi hn
  rw [hf]
  have hx : x ≠ 0 := fun h => hn.ne' (by rw [h,map_zero])
  filter_upwards [patched_cone ha ho hs hx hi,(height (u i)).continuous.continuousAt.eventually
    (lt_mem_nhds hn)] with y hy hy'
  rw [hy,abs_of_pos hy']; rfl

theorem realize_caps (ha : Axes u) (hs : Separated r u) (hε : 0 < ε)
    (hw : ∀ i, Ready r k ε (u i) (w i)) :
    ∃ F : Gauge (m+1), SmoothNorm F ∧ Close k ε F ∧
      (∀ x, Outside r u x → (F : E m → ℝ) =ᶠ[𝓝 x] fun y => ‖y‖) ∧
      ∀ i, momentum F ∘ normal (u i) (w i) =ᶠ[𝓝 0] form (w i) := by
  choose G hg ht using fun i => (hw i).2.2.2
  obtain ⟨F,hF,hc,ho,he⟩ := glue_caps ha hs hε hg
  exact ⟨F,hF,hc,ho,fun i => ht i F (he i _ (hw i).2.1 (hw i).2.2.1)⟩

end Circular
end MinkowskiBilliard
