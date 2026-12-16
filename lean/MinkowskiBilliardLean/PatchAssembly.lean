module

public import MinkowskiBilliardLean.PatchClosure

/-! From active momentum patches, contacts and constant signed action to regular families with exact period. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff
namespace MinkowskiBilliard

namespace Assembly

variable {d : ℕ} {F : Gauge d} {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
  {σ : Equiv.Perm I} {label : I × K → J}
  {p : I → (J → ℝ) → V d →L[ℝ] ℝ} {M : I → K → (J → ℝ) → V d →L[ℝ] ℝ}
  {v Q : I → (J → ℝ) → V d} {g : I → V d → ℝ}
  {B : I → Submodule ℝ (V d)}

structure Construction (σ : Equiv.Perm I) (label : I × K → J)
    (p : I → (J → ℝ) → V d →L[ℝ] ℝ) (M : I → K → (J → ℝ) → V d →L[ℝ] ℝ)
    (v Q : I → (J → ℝ) → V d) (B : I → Submodule ℝ (V d)) (g : I → V d → ℝ) : Prop where
  labels : Labels σ label
  cycle : σ.IsCycleOn (↑(Finset.univ : Finset I))
  patch : PatchSystem label p M v
  walls : OnWalls σ p Q B g
  count : Fintype.card J = 2*(d-1)
  dim : (∑ i, Module.finrank ℝ (B i)) + Fintype.card J = Fintype.card I * Fintype.card K
  center : ∀ i, ∃ t : ℝ, 0 < t ∧ Q (σ i) 0 - Q i 0 = t • v i 0
  constant : ∃ C, ∀ᶠ a in 𝓝 (0:J → ℝ), action σ (fun i => p i a) (fun i => Q i a) = C

def Retains (F : Gauge d) (v : I → (J → ℝ) → V d) (p : I → (J → ℝ) → V d →L[ℝ] ℝ) :=
  ∀ i, momentum F ∘ v i =ᶠ[𝓝 0] p i

theorem Construction.nonzero (h : Construction σ label p M v Q B g) (i : I) : v i 0 ≠ 0 := by
  obtain ⟨t,-,ht⟩ := h.center i
  intro he
  have hh := h.walls.contact.out i
  rw [ht,he,smul_zero,map_zero] at hh
  exact lt_irrefl _ hh

theorem Construction.motion (h : Construction σ label p M v Q B g)
    (hf : SmoothNorm F) (he : Retains F v p) :
    ∃ X W : I → (J → ℝ) → V d, Motion F σ X W g ∧ Detects F W := by
  obtain ⟨C,hC⟩ := h.constant
  obtain ⟨f,h₀,hf'⟩ := h.walls.close h.patch h.labels h.cycle h.dim h.center hC
  let X := fun i a => Q i a + offset B i (f a)
  let W := fun i => normalized F ∘ v i
  have hx : (fun i => X i 0) = fun i => Q i 0 := by ext i : 1; simp [X,h₀]
  have hv (i : I) := (h.patch.regular i).continuousAt.eventually_ne (h.nonzero i)
  have hm (i : I) : momentum F ∘ W i =ᶠ[𝓝 0] p i := by
    filter_upwards [hv i,he i] with a ha ha'
    exact (hf.momentum_unit ha).trans ha'
  refine ⟨X,W,?_,detects_of_columns h.labels.used hm h.patch.columns.self_of_nhds h.patch.rank⟩
  constructor
  · rw [hx]; exact h.walls.contact
  · intro i
    exact ((h.walls.along.self_of_nhds i).1.add
      ((offset B i).contDiff.contDiffAt.comp 0 hf'.self_of_nhds.1)).of_le (by simp : (1:ℕ∞ω) ≤ ∞)
  · intro i
    exact ((hf.unit_smooth (h.nonzero i)).of_le (by simp : (1:ℕ∞ω) ≤ ∞)).comp 0 (h.patch.regular i)
  · exact fun i => (hv i).mono fun _ hne => hf.unit hne
  · intro i
    filter_upwards [hf',hv i] with a ha hn
    obtain ⟨t,ht,hch⟩ := ha.2 i
    obtain ⟨s,hs,hs'⟩ := hf.flight_time hn ht hch
    exact ⟨s,hs,by rw [show X (σ i) a = X i a + s • W i a from hs', add_sub_cancel_left]⟩
  · exact fun i => h.walls.along.mono fun a ha => ((ha i).2 (f a i)).1
  · intro i
    filter_upwards [h.walls.along,hm i,hm (σ i)] with a ha hi hj
    obtain ⟨c,hc⟩ := ((ha (σ i)).2 (f a (σ i))).2
    rw [Equiv.symm_apply_apply] at hc
    simp only [comp_apply] at hi hj
    exact ⟨c,by rw [hi,hj]; exact hc⟩

variable [Nonempty I]

theorem Construction.high (h : Construction σ label p M v Q B g)
    (hf : SmoothNorm F) (he : Retains F v p) (hd : 3 ≤ d) :
    ∃ Ω, Table Ω ∧ IsConnected (frontier Ω) ∧ OpenFamily F Ω (Fintype.card I) := by
  obtain ⟨_,_,hm,hd'⟩ := h.motion hf he
  exact high_family hm hf hd ((Module.finrank_pi ℝ).trans h.count) h.cycle hd'

theorem Construction.planar {G : Gauge 2} {r : I → (J → ℝ) → V 2 →L[ℝ] ℝ}
    {D : I → K → (J → ℝ) → V 2 →L[ℝ] ℝ} {w R : I → (J → ℝ) → V 2}
    {H : I → Submodule ℝ (V 2)} {f : I → V 2 → ℝ}
    (h : Construction σ label r D w R H f) (hf : SmoothNorm G) (he : Retains G w r) :
    ∃ Ω, Table Ω ∧ InteriorObstacles Ω ∧ OpenFamily G Ω (Fintype.card I) := by
  obtain ⟨_,_,hm,hd'⟩ := h.motion hf he
  exact planar_family hm hf ((Module.finrank_pi ℝ).trans h.count) h.cycle hd'

end Assembly
end MinkowskiBilliard
