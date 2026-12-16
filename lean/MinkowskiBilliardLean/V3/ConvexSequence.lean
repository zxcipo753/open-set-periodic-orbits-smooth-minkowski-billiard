module

public import MinkowskiBilliardLean.V3.ExistenceSpec
public import MinkowskiBilliardLean.ConvexApproximation
public import MinkowskiBilliardLean.SmoothSelection

/-! Passage from finite-order approximants to sequences of convex tables. -/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace MinkowskiBilliard.V3

variable {d : ℕ} {Ω : Set (V d)}

theorem Domain.simplyConnected (h : Domain Ω) : IsSimplyConnected Ω := by
  let : ContractibleSpace Ω := h.2.contractibleSpace h.1.2.1.nonempty
  exact (inferInstance : SimplyConnectedSpace Ω)

theorem theorem_2ii : Theorem2ii := by
  obtain ⟨F,hF,hl,h⟩ := convex_approximation
  refine ⟨F,hF,hl,fun n hn => ?_⟩
  obtain ⟨Ω,ht,hc,hp⟩ := h n hn
  exact ⟨Ω,⟨ht,hc⟩,hp⟩

theorem planar_sequence :
    ∃ (F : ℕ → Gauge 2) (Ω : ℕ → Set (V 2)), (∀ n, SmoothNorm (F n)) ∧
      (∀ k ≤ 2, JetLimit F k) ∧ ∀ n ≥ 2, Domain (Ω n) ∧ IsSimplyConnected (Ω n) ∧
        OpenFamily (F n) (Ω n) (4*n+1) := by
  obtain ⟨F,hF,hl,h⟩ := theorem_2ii
  choose Ω hΩ using fun n => h (max 2 n) (le_max_left _ _)
  refine ⟨F,Ω,hF,hl,fun n hn => ?_⟩
  have h' := hΩ n
  rw [max_eq_right hn] at h'
  exact ⟨h'.1,h'.1.simplyConnected,h'.2⟩

theorem approximation_iff : Theorem1 ↔ ConvexDraft.Approximation := by
  constructor
  · intro h d hd
    obtain ⟨F,Ω,hF,hl,hp⟩ := h d hd
    exact ⟨F,hF,hl,fun n => ⟨Ω n,(hp n).1.1,(hp n).1.2,(hp n).2.2⟩⟩
  intro h d hd
  obtain ⟨F,hF,hl,hp⟩ := h d hd
  choose Ω ht hc ho using hp
  exact ⟨F,Ω,hF,hl,fun n => ⟨⟨ht n,hc n⟩,fun _ => Domain.simplyConnected ⟨ht n,hc n⟩,ho n⟩⟩

def Admits (F : Gauge d) : Prop :=
  ∃ Ω, Domain Ω ∧ ∃ q, OpenFamily F Ω q

theorem smooth_of_finite (h : ∀ d : ℕ, 2 ≤ d → ∀ k : ℕ, ∀ ε : ℝ, 0 < ε →
    ∃ F : Gauge d, SmoothNorm F ∧ Circular.Close k ε F ∧ Admits F) : Theorem1 := by
  apply approximation_iff.mpr
  intro d hd
  obtain ⟨F,hF,hl,ho⟩ := Circular.all_indices (R := Admits (d := d))
    (fun k ε hε => Eventually.of_forall fun _ => h d hd k ε hε)
  refine ⟨F,hF,hl,fun n => ?_⟩
  obtain ⟨Ω,ht,hp⟩ := ho n
  exact ⟨Ω,ht.1,ht.2,hp⟩

theorem nonagon_disjoint {F : Gauge 2} {T : Set (V 2)} {U : Set (State 2)}
    (h : Nonagon F T U) :
    Pairwise (fun i j : Fin 9 => Disjoint ((billiard F T)^[i.val] '' U)
      ((billiard F T)^[j.val] '' U)) := by
  obtain ⟨-,-,A,C,-,ha,hp⟩ := h
  intro i j hij
  rw [disjoint_left]
  rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,he⟩
  have h' := (hp j).2.2.2 y hy
  rw [he] at h'
  exact disjoint_left.mp (ha hij) ((hp i).2.2.2 x hx) h'

theorem quantitative_iff : Theorem2i ↔ ConvexDraft.Quantitative := by
  constructor
  · rintro ⟨F,hF,T,⟨ht,hc⟩,U,hu,hs,γ,L,hγ,-,h⟩
    exact ⟨F,hF,T,ht,hc,U,hu,hs,γ,L,hγ,h⟩
  rintro ⟨F,hF,T,ht,hc,U,hu,hs,γ,L,hγ,h⟩
  exact ⟨F,hF,T,⟨ht,hc⟩,U,hu,hs,γ,L,hγ,nonagon_disjoint hu,h⟩

end MinkowskiBilliard.V3
