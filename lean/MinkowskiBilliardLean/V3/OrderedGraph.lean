module

public import MinkowskiBilliardLean.V3.ReverseGraph

/-! Order the three side lengths of a flat return without any assumption on the chosen initial state. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff
namespace MinkowskiBilliard.V3.Triangle


variable {d r : ℕ} {Ω : Set (V d)} {F : Gauge d} {a b c : State d}
  {A : Wall Ω a.1} {B : Wall Ω b.1} {C : Wall Ω c.1} {Z : Two d → U d}

def SideData (F : Gauge d) (Ω : Set (V d)) (r : ℕ) (x y z : ℝ) : Prop :=
  ∃ (a b c : State d), Step F Ω a b ∧ Step F Ω b c ∧ Step F Ω c a ∧
    ‖b.1-a.1‖ = x ∧ ‖c.1-b.1‖ = y ∧ ‖a.1-c.1‖ = z ∧
    ∃ (A : Wall Ω a.1) (B : Wall Ω b.1) (C : Wall Ω c.1) (Z : Two d → U d),
      Stationary F A B C (graph Z) 0 r

variable {x y z : ℝ}

theorem SideData.next (h : SideData F Ω (r+1) x y z) (hd : 2 ≤ d)
    (hΩ : Domain Ω) (hF : SmoothNorm F) : SideData F Ω (r+1) y z x := by
  obtain ⟨a,b,c,ha,hb,hc,hx,hy,hz,A,B,C,Z,hs⟩ := h
  exact ⟨b,c,a,hb,hc,ha,hy,hz,hx,B,C,A,hs.relabel hd hΩ hF ha hb hc⟩

theorem SideData.flip (h : SideData F Ω r x y z) (hF : SmoothNorm F) :
    SideData F Ω r x z y := by
  obtain ⟨a,b,c,ha,hb,hc,hx,hy,hz,A,B,C,Z,hs⟩ := h
  exact ⟨backwardState a b,backwardState c a,backwardState b c,
    backward_step hF ha hc,backward_step hF hc hb,backward_step hF hb ha,
    (norm_sub_rev _ _).trans hx,(norm_sub_rev _ _).trans hz,(norm_sub_rev _ _).trans hy,
    B,A,C,_,hs.backward hF ha hb hc⟩

theorem SideData.order (h : SideData F Ω (r+1) x y z) (hd : 2 ≤ d)
    (hΩ : Domain Ω) (hF : SmoothNorm F) :
    ∃ l m s : ℝ, s ≤ m ∧ m ≤ l ∧ SideData F Ω (r+1) l s m := by
  have arrange {i j k : ℝ} (hi : SideData F Ω (r+1) i j k) (hj : j ≤ i) (hk : k ≤ i) :
      ∃ l m s : ℝ, s ≤ m ∧ m ≤ l ∧ SideData F Ω (r+1) l s m := by
    rcases le_total j k with e|e
    · exact ⟨i,k,j,e,hk,hi⟩
    exact ⟨i,j,k,e,hj,hi.flip hF⟩
  have h' := h.next hd hΩ hF
  have h'' := h'.next hd hΩ hF
  rcases le_total x y with e|e
  · rcases le_total y z with f|f
    · exact arrange h'' (e.trans f) f
    exact arrange h' f e
  rcases le_total x z with f|f
  · exact arrange h'' f (e.trans f)
  exact arrange h e f

theorem ordered_of_return (hd : 2 ≤ d) (hΩ : Domain Ω) (hF : SmoothNorm F)
    (hs : a ∈ triangles F Ω) (hn : ¬ OrderLE F Ω a (r+1)) :
    ∃ l m s : ℝ, s ≤ m ∧ m ≤ l ∧ SideData F Ω (r+1) l s m := by
  obtain ⟨h₁,h₂,h₃⟩ := Polar.three_steps hs
  obtain ⟨A⟩ := wall_exists hd hΩ h₁.1.1
  obtain ⟨B⟩ := wall_exists hd hΩ h₂.1.1
  obtain ⟨C⟩ := wall_exists hd hΩ h₃.1.1
  obtain ⟨Z,hZ⟩ := (stationary_iff hd hF hΩ hs h₁ h₂ h₃ A B C).mp hn
  exact SideData.order ⟨_,_,_,h₁,h₂,h₃,rfl,rfl,rfl,A,B,C,Z,hZ⟩ hd hΩ hF

end MinkowskiBilliard.V3.Triangle
