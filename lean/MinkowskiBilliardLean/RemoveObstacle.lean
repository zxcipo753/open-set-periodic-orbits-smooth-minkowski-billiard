module

public import MinkowskiBilliardLean.ObstaclePatch

/-! Excision through a connected collar preserves the table axioms and creates a bounded complementary component. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff
namespace MinkowskiBilliard

namespace Obstacle
open Smoothing Shear
variable {d : ℕ} {w x q : V d}

theorem remove_connected {Ω K U : Set (V d)}
    (hc : IsConnected Ω) (hk : IsClosed K) (hu : IsOpen U)
    (hkU : K ⊆ U) (huΩ : U ⊆ Ω) (ha : IsConnected (U \ K)) :
    IsConnected (Ω \ K) := by
  have hsub : U \ K ⊆ Ω \ K := fun _ hx => ⟨huΩ hx.1,hx.2⟩
  refine ⟨ha.1.mono hsub,?_⟩
  intro u v h₁ h₂ he hx hy
  obtain ⟨p,hp⟩ := ha.1
  have fill (a b : Set (V d)) (ho : IsOpen a) (ho' : IsOpen b)
      (hs : Ω \ K ⊆ a ∪ b) (hb : ((Ω \ K) ∩ b).Nonempty) (hpa : p ∈ a) :
      ((Ω \ K) ∩ (a ∩ b)).Nonempty := by
    have he' : Ω ⊆ (a ∪ U) ∪ (b \ K) := by
      intro z hz
      by_cases hm : z ∈ K
      · exact Or.inl (Or.inr (hkU hm))
      rcases hs ⟨hz,hm⟩ with h|h
      · exact Or.inl (Or.inl h)
      · exact Or.inr ⟨h,hm⟩
    obtain ⟨y,⟨hyΩ,hyK⟩,hyb⟩ := hb
    obtain ⟨z,hz,hzu,hzb,hzk⟩ := hc.2 _ _ (ho.union hu) (ho'.sdiff hk) he'
      ⟨p,huΩ hp.1,Or.inl hpa⟩ ⟨y,hyΩ,hyb,hyK⟩
    rcases hzu with h|h
    · exact ⟨z,⟨hz,hzk⟩,h,hzb⟩
    obtain ⟨t,ht,ha',hb'⟩ := ha.2 _ _ ho ho' (hsub.trans hs) ⟨p,hp,hpa⟩
      ⟨z,⟨h,hzk⟩,hzb⟩
    exact ⟨t,hsub ht,ha',hb'⟩
  rcases he (hsub hp) with h|h
  · exact fill u v h₁ h₂ he hy h
  · rw [inter_comm u v]
    exact fill v u h₂ h₁ (by rw [union_comm]; exact he) hx h

variable {g : V d → ℝ} {Ω : Set (V d)}

def Patch.K (p : Patch q g) := {x | p.f x ≤ 0}

theorem Patch.closed (p : Patch q g) : IsClosed p.K :=
  isClosed_le p.smooth.continuous continuous_const

theorem Patch.subset (p : Patch q g) : p.K ⊆ p.U := fun _ hx => p.small _ hx

theorem Patch.remove (p : Patch q g) (ht : Table Ω) (hs : p.U ⊆ Ω) :
    Table (Ω \ p.K) := by
  have ho := ht.2.2.1.sdiff p.closed
  refine ⟨ht.1.subset sdiff_subset,
    remove_connected ht.2.1 p.closed p.isOpen p.subset hs p.collar,ho,?_⟩
  intro y hy
  rw [ho.frontier_eq] at hy
  by_cases hm : y ∈ p.K
  · have he : p.f y = 0 := by
      have hc : closure (Ω \ p.K) ⊆ {x | 0 ≤ p.f x} :=
        closure_minimal (fun x hx => (show (0:ℝ) ≤ p.f x from (lt_of_not_ge hx.2).le))
          (isClosed_le continuous_const p.smooth.continuous)
      exact le_antisymm hm (hc hy.1)
    refine ⟨-p.f,by simp [he],?_,?_⟩
    · rw [fderiv_neg]
      exact neg_ne_zero.mpr (p.regular y he)
    · filter_upwards [ht.2.2.1.mem_nhds (hs (p.subset hm))] with z hz
      exact ⟨p.smooth.neg.contDiffAt,by simp [hz,Patch.K]⟩
  · have hy' : y ∈ frontier Ω := by
      rw [ht.2.2.1.frontier_eq]
      exact ⟨closure_mono sdiff_subset hy.1,fun h => hy.2 ⟨h,hm⟩⟩
    obtain ⟨f,hf⟩ := ht.2.2.2 y hy'
    refine ⟨f,hf.1,hf.2.1,?_⟩
    filter_upwards [hf.2.2,p.closed.isOpen_compl.mem_nhds hm] with z hz hk
    exact ⟨hz.1,⟨fun h => hz.2.mp h.1,fun h => ⟨hz.2.mpr h,hk⟩⟩⟩

theorem Patch.component (p : Patch q g) (hb : Bornology.IsBounded p.U)
    (hk : p.K ⊆ Ωᶜ) (hs : p.U \ p.K ⊆ Ω) :
    ∃ x ∈ _root_.interior Ωᶜ, Bornology.IsBounded (connectedComponentIn Ωᶜ x) := by
  obtain ⟨z,hz⟩ := p.interior
  have hm : z ∈ p.K := hz.le
  have ho := isOpen_lt p.smooth.continuous (continuous_const (y := (0:ℝ)))
  refine ⟨z,mem_interior_iff_mem_nhds.mpr (mem_of_superset (ho.mem_nhds hz)
    (fun _ h => hk (le_of_lt h))),hb.subset ?_⟩
  intro y hy
  by_contra h
  have hm' : y ∈ p.Kᶜ := fun he => h (p.subset he)
  have hu : connectedComponentIn Ωᶜ z ⊆ p.U ∪ p.Kᶜ := by
    intro x _
    by_cases ht : x ∈ p.K
    · exact Or.inl (p.subset ht)
    · exact Or.inr ht
  obtain ⟨t,ht,ht₁,ht₂⟩ := isPreconnected_connectedComponentIn p.U p.Kᶜ p.isOpen
    p.closed.isOpen_compl hu ⟨z,mem_connectedComponentIn (hk hm),p.subset hm⟩ ⟨y,hy,hm'⟩
  exact connectedComponentIn_subset Ωᶜ z ht (hs ⟨ht₁,ht₂⟩)

end Obstacle
end MinkowskiBilliard
