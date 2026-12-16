module

public import MinkowskiBilliardLean.PatchAssembly
public import MinkowskiBilliardLean.ConvexGluing

/-! A strict supporting covector suffices to exclude all other contacts
from a chord. Convexity then turns nearby transverse chords into first hits. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff
namespace MinkowskiBilliard

variable {d : ℕ} {I : Type} {σ : Equiv.Perm I} {g : I → V d → ℝ}
  {Q : I → V d} {Ω : Set (V d)}

theorem supported_contacts (hσ : ∀ i, σ i ≠ i)
    (hs : ∀ i, ContDiff ℝ ∞ (g i)) (hz : ∀ i, g i (Q i) = 0)
    (h : ∀ i j, i ≠ j → fderiv ℝ (g i) (Q i) (Q j - Q i) < 0) :
    ContactData σ Q g := by
  refine ⟨?_,?_,fun i => Eventually.of_forall fun _ => (hs i).contDiffAt,
    hz,fun i => h i _ (hσ i).symm,fun i => h _ i (hσ i)⟩
  · intro i j he
    by_contra hn
    have hu := h i j hn
    rw [he,sub_self,map_zero] at hu
    exact lt_irrefl _ hu
  intro i j hm
  obtain ⟨a,b,ha,hb,hab,he⟩ := hm
  let L := fderiv ℝ (g i) (Q i)
  have hd (k : I) (hk : i ≠ k) : L (Q k) < L (Q i) := by
    have := h i k hk
    rwa [map_sub,sub_neg] at this
  have hw (k : I) : L (Q k) ≤ L (Q i) := by
    by_cases hk : i = k
    · rw [hk]
    exact (hd k hk).le
  have hg : a * L (Q j) + b * L (Q (σ j)) < a * L (Q i) + b * L (Q i) := by
    by_cases hi : i = j
    · exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left (hw _) ha.le)
        (mul_lt_mul_of_pos_left (hd _ (hi ▸ (hσ j).symm)) hb)
    exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left (hd _ hi) ha)
      (mul_le_mul_of_nonneg_left (hw _) hb.le)
  rw [← add_mul,hab,one_mul] at hg
  have he' := congrArg L he
  rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul] at he'
  exact hg.ne he'

theorem Defining.near_zero {x : V d} {f : V d → ℝ} (h : Defining Ω x f) :
    ∀ᶠ y in 𝓝 x, f y = 0 → Defining Ω y f := by
  have hc := (h.2.2.self_of_nhds.1.fderiv_right (by simp : (1:ℕ∞ω)+1 ≤ ∞)).continuousAt
  filter_upwards [hc.eventually_ne h.2.1,eventually_eventually_nhds.mpr h.2.2] with y hy he
  exact fun hz => ⟨hz,hy,he⟩

theorem Defining.open_chord {x y : V d} {f : V d → ℝ} (h : Defining Ω x f)
    (ho : IsOpen Ω) (hc : Convex ℝ Ω) (hy : y ∈ frontier Ω)
    (hn : fderiv ℝ f x (y-x) < 0) : openSegment ℝ x y ⊆ Ω := by
  have hy' : x + (1:ℝ) • (y-x) ∈ frontier Ω := by simpa using hy
  have hf := convex_firstFlight ho hc h hn one_pos hy'
  obtain ⟨-,t,ht,he,hi⟩ := hf
  have hne : y - x ≠ 0 := fun e => by rw [e,map_zero] at hn; exact lt_irrefl _ hn
  have ht' : t = 1 := (smul_left_injective ℝ hne) (add_left_cancel he.symm)
  subst t
  rw [openSegment_eq_image']
  rintro _ ⟨r,hr,rfl⟩
  exact hi r hr

theorem ContactData.convex_stable {P : Type} [NormedAddCommGroup P] {X : I → P → V d}
    (h : ContactData σ (fun i => X i 0) g) (ho : IsOpen Ω) (hc : Convex ℝ Ω)
    (hd : ∀ i, Defining Ω (X i 0) (g i)) : Assembly.Stable σ X g Ω := by
  intro i
  have hj (j : I) : ContinuousAt (fderiv ℝ (g j)) (X j 0) :=
    (((h.smooth j).self_of_nhds.fderiv_right (by simp : (1:ℕ∞ω)+1 ≤ ∞)).continuousAt)
  have h₁ : ContinuousAt (fun p : V d × V d => fderiv ℝ (g i) p.1 (p.2 - p.1))
      (X i 0,X (σ i) 0) :=
    ((hj i).comp (f := Prod.fst) continuousAt_fst).clm_apply (continuousAt_snd.sub continuousAt_fst)
  have h₂ : ContinuousAt (fun p : V d × V d => fderiv ℝ (g (σ i)) p.2 (p.1 - p.2))
      (X i 0,X (σ i) 0) :=
    ((hj (σ i)).comp (f := Prod.snd) continuousAt_snd).clm_apply (continuousAt_fst.sub continuousAt_snd)
  filter_upwards [continuousAt_fst.eventually (hd i).near_zero,
    continuousAt_snd.eventually (hd (σ i)).near_zero,
    h₁.eventually (gt_mem_nhds (h.out i)),h₂.eventually (gt_mem_nhds (h.back i))]
    with p hx hy h₁' h₂'
  intro hx' hy'
  exact (hx hx').open_chord ho hc (frontier_of_defining (hy hy') h₂') h₁'

end MinkowskiBilliard
