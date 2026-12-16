module

public import MinkowskiBilliardLean.ActivePatches

/-! Reduction to finite reference geometry and the local momentum, reflection and action identities. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff
namespace MinkowskiBilliard

namespace Assembly

variable {d : ℕ} {F : Gauge d} {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

open Caps

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
  {σ : Equiv.Perm I} {label : I × K → J}
  {q : I → (K → ℝ) → V d →L[ℝ] ℝ} {N : I → (K → ℝ) → V d} {u : I → V d}
  {Q : I → (J → ℝ) → V d} {g : I → V d → ℝ} {B : I → Submodule ℝ (V d)}


structure Data (σ : Equiv.Perm I) (label : I × K → J)
    (u : I → V d) (q : I → (K → ℝ) → V d →L[ℝ] ℝ)
    (Q : I → (J → ℝ) → V d) (B : I → Submodule ℝ (V d)) (g : I → V d → ℝ) : Prop where
  labels : Labels σ label
  cycle : σ.IsCycleOn (↑(Finset.univ : Finset I))
  dual : ∀ i, Dual (u i) (q i)
  walls : OnWalls σ (pull label q) Q B g
  count : Fintype.card J = 2*(d-1)
  dim : (∑ i, Module.finrank ℝ (B i)) + Fintype.card J = Fintype.card I * Fintype.card K
  center : ∀ i, ∃ t : ℝ, 0 < t ∧ Q (σ i) 0 - Q i 0 = t • u i
  constant : ∃ C, ∀ᶠ a in 𝓝 (0:J → ℝ), action σ (fun i => pull label q i a) (fun i => Q i a) = C

theorem Data.build (h : Data σ label u q Q B g) (hn : ∀ i, Normal (u i) (q i) (N i)) :
    Construction σ label (pull label q) (columns label q) (directions label N) Q B g := by
  refine ⟨h.labels,h.cycle,active_system label h.dual hn,h.walls,h.count,h.dim,?_,h.constant⟩
  intro i
  simpa only [directions,comp_apply,map_zero,(hn i).zero] using h.center i

variable [Nonempty I]

theorem Data.realize_high (h : Data σ label u q Q B g) (hd : 3 ≤ d)
    (ha : Axes u) :
    ∃ G : Gauge d, SmoothNorm G ∧
      ∃ Ω, Table Ω ∧ IsConnected (frontier Ω) ∧ OpenFamily G Ω (Fintype.card I) := by
  obtain ⟨G,N,hG,hn⟩ := realize_dual ha q h.dual
  exact ⟨G,hG,(h.build fun i => (hn i).1).high hG (active_retains label fun i => (hn i).2) hd⟩

theorem Data.high_for_norm (h : Data σ label u q Q B g) (hd : 3 ≤ d)
    (hf : SmoothNorm F) (hn : ∀ i, Normal (u i) (q i) (N i))
    (hr : ∀ i, momentum F ∘ N i =ᶠ[𝓝 0] q i) :
    ∃ Ω, Table Ω ∧ IsConnected (frontier Ω) ∧ OpenFamily F Ω (Fintype.card I) :=
  (h.build hn).high hf (active_retains label hr) hd

theorem Data.plane_for_norm {G : Gauge 2} {a : I → V 2}
    {r : I → (K → ℝ) → V 2 →L[ℝ] ℝ} {w : I → (K → ℝ) → V 2}
    {R : I → (J → ℝ) → V 2} {H : I → Submodule ℝ (V 2)} {f : I → V 2 → ℝ}
    (h : Data σ label a r R H f) (hf : SmoothNorm G) (hn : ∀ i, Normal (a i) (r i) (w i))
    (hr : ∀ i, momentum G ∘ w i =ᶠ[𝓝 0] r i) :
    ∃ Ω, Table Ω ∧ InteriorObstacles Ω ∧ OpenFamily G Ω (Fintype.card I) :=
  (h.build hn).planar hf (active_retains label hr)

end Assembly
end MinkowskiBilliard
