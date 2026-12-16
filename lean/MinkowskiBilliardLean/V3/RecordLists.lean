module

public import MinkowskiBilliardLean.V3.SupportRecords

/-! Countably many smooth parameter domains for the support jets of all recorded sheets. -/

@[expose] public section
noncomputable section
open Filter Topology Function Set
open scoped ContDiff
namespace MinkowskiBilliard.V3.Planar

theorem Separate.near {θ : Inputs → Fin 3 → ℝ} {x : Inputs}
    (h : Separate (θ x)) (hc : ContinuousAt θ x) : ∀ᶠ y in 𝓝 x, Separate (θ y) := by
  have hd (i : Fin 3) : ContinuousAt (fun y => direction (θ y i)) x :=
    direction_smooth.continuous.continuousAt.comp ((continuous_apply i).continuousAt.comp hc)
  unfold Separate Pairwise
  apply eventually_all.mpr
  intro i
  apply eventually_all.mpr
  intro j
  apply eventually_all.mpr
  intro hij
  have h1 := ((hd i).sub (hd j)).eventually_ne (sub_ne_zero.mpr (h hij).1)
  have h2 := ((hd i).sub (hd j).neg).eventually_ne (sub_ne_zero.mpr (h hij).2)
  exact (h1.and h2).mono fun _ hy => ⟨sub_ne_zero.mp hy.1,sub_ne_zero.mp hy.2⟩

structure JetDomain where
  D : Set Inputs
  θ : Inputs → Fin 3 → ℝ
  J : Inputs → JetList
  valid : IsOpen D ∧ ContDiffOn ℝ ∞ θ D ∧ ContDiffOn ℝ ∞ J D ∧ ∀ x ∈ D, Separate (θ x)

def JetDomain.matches (d : JetDomain) (H : P → ℝ) :=
  ∃ x ∈ d.D, jetValues H (d.θ x) = d.J x

variable {k : Bool} {b : Axis} {σ : Fin 3 → Bool}

theorem Record.local_list (a : Record k b σ) : ∃ d : JetDomain, a.data ∈ d.D ∧
    ∀ r : Record k b σ, r.data ∈ d.D → d.matches r.H := by
  have hθ : Formula Record.data a Record.angles := Formula.pi fun j => (a.normal j).zero
  obtain ⟨θ,ht,he⟩ := hθ
  obtain ⟨J,hJ,hj⟩ := a.outputs
  have hs : Separate (θ a.data) := by rw [he.self_of_nhds a rfl]; exact a.separate
  have hh := (hs.near ht.continuousAt).and ((ht.eventually (by simp)).and
    ((hJ.eventually (by simp)).and (he.and hj)))
  obtain ⟨D,hd,ho,hm⟩ := mem_nhds_iff.mp hh
  let d : JetDomain := ⟨D,θ,J,ho,fun _ h => ((hd h).2.1.of_le (by simp)).contDiffWithinAt,
    fun _ h => ((hd h).2.2.1.of_le (by simp)).contDiffWithinAt,fun _ h => (hd h).1⟩
  refine ⟨d,hm,fun r hr => ⟨r.data,hr,?_⟩⟩
  obtain ⟨h1,h2⟩ := (hd hr).2.2.2
  change jetValues r.H (θ r.data) = J r.data
  rw [h1 r rfl,h2 r rfl]

theorem record_cover (k : Bool) (b : Axis) (σ : Fin 3 → Bool) :
    ∃ ds : ℕ → JetDomain, ∀ r : Record k b σ, ∃ n, (ds n).matches r.H := by
  cases isEmpty_or_nonempty (Record k b σ) with
  | inl h =>
    exact ⟨fun _ => ⟨∅,0,0,isOpen_empty,contDiffOn_empty,contDiffOn_empty,
      fun _ h => h.elim⟩,fun r => isEmptyElim r⟩
  | inr h =>
    choose d hm he using fun r : Record k b σ => r.local_list
    have hl : IsLindelof (range (Record.data (k := k) (b := b) (σ := σ))) :=
      isLindelof_iff_lindelofSpace.mpr inferInstance
    obtain ⟨p,hp⟩ := hl.indexed_countable_subcover (fun r => (d r).D)
      (fun r => (d r).valid.1) (by rintro _ ⟨r,rfl⟩; exact mem_iUnion.mpr ⟨r,hm r⟩)
    refine ⟨d ∘ p,fun r => ?_⟩
    obtain ⟨n,hn⟩ := mem_iUnion.mp (hp (mem_range_self r))
    exact ⟨n,he _ r hn⟩

def Recorded (k : Bool) (H : P → ℝ) := ∃ b σ, ∃ r : Record k b σ, r.H = H

theorem lists_of_recorded {α : Type} {valid : α → Prop} {H : α → P → ℝ}
    {goal : α → Prop} (k : Bool)
    (h : ∀ a, valid a → ¬ goal a → Recorded k (H a)) : Lists valid H goal := by
  choose d hd using record_cover k
  obtain ⟨p,hp⟩ := exists_surjective_nat (Axis × (Fin 3 → Bool) × ℕ)
  let D := fun n => d (p n).1 (p n).2.1 (p n).2.2
  refine ⟨fun n => (D n).D,fun n => (D n).θ,fun n => (D n).J,fun n => (D n).valid,?_⟩
  intro a ha hn
  obtain ⟨b,σ,r,hr⟩ := h a ha hn
  obtain ⟨m,hm⟩ := hd b σ r
  obtain ⟨n,he⟩ := hp (b,σ,m)
  refine ⟨n,?_⟩
  change (D n).matches (H a)
  rw [← hr,show D n = d b σ m by simp [D,he]]
  exact hm

theorem obstruction_of_recorded
    (h : ∀ F : Gauge 2, SmoothNorm F → ∀ Ω, Domain Ω → Positive Ω →
      ¬ CollisionNull F Ω (triangles F Ω) → Recorded true F) : FiniteObstruction := by
  have hl : Lists (SmoothNorm (d := 2)) (fun F => F)
      (fun F => ∀ Ω, Domain Ω → Positive Ω → CollisionNull F Ω (triangles F Ω)) := by
    apply lists_of_recorded true
    intro F hF hn
    push Not at hn
    obtain ⟨Ω,hΩ,hp,hb⟩ := hn
    exact h F hF Ω hΩ hp hb
  obtain ⟨D,θ,J,hd,he⟩ := hl
  refine ⟨D,θ,J,hd,?_⟩
  intro F hF Ω hΩ hp hn
  obtain ⟨n,x,hx,hh⟩ := he F hF (fun h => hn (h Ω hΩ hp))
  exact ⟨n,x,hx,fun i j => congrFun (congrFun hh i) j⟩

end MinkowskiBilliard.V3.Planar
