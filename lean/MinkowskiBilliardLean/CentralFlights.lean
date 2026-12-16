module

public import MinkowskiBilliardLean.WordRoute

/-! Exact projection coefficients and matching across the two corrected flights of each central list. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff
namespace MinkowskiBilliard

namespace Circular

open Real

variable {m : ℕ} {F : Gauge (m+1)} {p : Control} {H : Repair m}
  {i : K m} {b : Bool} {a c : Pair} {g : U m → U m}

def price (x : Shot m) :=
  inner ℝ x.speed (x.body (fun _ _ => 1) 0) - 1

structure Central (p : Control) (i : K m) (b : Bool) (x : Shot m) : Prop where
  valid : Valid p x
  nonneg : 0 ≤ price x
  proj : ∀ H u, inner ℝ x.speed (x.body H u) =
    radial (target i b u) + H (i,b) (target i b u) * price x

theorem repaired_price (i : K m) (b t : Bool) : price (fixedArc i b t) = 1 - (peak b).1 := by
  simp only [price,fixedArc,comp_apply,target_zero,repaired_inner i b (peak_unit b) t,radial_zero]
  ring

theorem repaired_central (p : Control) (i : K m) (b t : Bool) :
    Central p i b (fixedArc i b t) := by
  refine ⟨fixed_valid _ _ _ _,by rw [repaired_price]; exact (sub_pos.mpr (peak_pos b).2.1).le,?_⟩
  intro H u
  rw [repaired_price]
  exact repaired_inner _ _ (peak_unit b) t _

theorem ordinary_price (i : K m) (b : Bool) (ha : UnitPair a) (hg : Regular g) :
    price (ordinary i b a g) = 0 := by
  simp only [price,ordinary,comp_apply,hg.zero,chart_inner i b ha,radial_zero,sub_self]

theorem ordinary_central (p : Control) (i j : K m) (b t : Bool) (ha : Plain a)
    (hg : Regular g) (he : ∀ u, radial (g u) = radial (target i b u)) :
    Central p i b (ordinary j t a g) := by
  refine ⟨(ordinary_aux _ _ _ ha hg).1,(ordinary_price j t ha.unit hg).symm.le,?_⟩
  intro H u
  rw [ordinary_price _ _ ha.unit hg,mul_zero,add_zero,← he]
  exact chart_inner _ _ ha.unit _

theorem main_central (p : Control) (i : K m) (b t : Bool) (ha : Plain a) :
    Central p i b (ordinary i t a (target i b)) :=
  ordinary_central p i i b t ha (target_regular i b) (fun _ => rfl)

theorem correction_turns (i : K m) (b : Bool) :
    Turn (mainVisit i b) (fixedArc i b false) ∧
    Turn (fixedArc i b false) (fixedArc i b true) ∧
    Turn (fixedArc i b true) (ordinary i (!b) west (target i b)) := by
  have hl (H : Repair m) (hH : ZeroJet H) :=
    repair_laws i b (peak_unit b) (peak_pos b).1.ne' (peak_pos b).2.2.ne' (hH (i,b)).zero
  have hg := target_regular i b
  exact ⟨⟨plain_avoid i plain_east ((i,b),.inr false),fun H hH => (hl H hH).1.comp hg⟩,
    ⟨special_apart (j := ((i,b),.inr false)) (l := ((i,b),.inr true)) (by simp),
      fun H hH => (hl H hH).2.1.comp hg⟩,
    ⟨(plain_avoid i plain_west ((i,b),.inr true)).symm,
      fun H hH => (hl H hH).2.2.comp hg⟩⟩

theorem ordinary_back (i : K m) (b : Bool) (ha : UnitPair a) (hc : UnitPair c)
    (h : det a c ≠ 0) (hg : Regular g) : Turn (ordinary i (!b) a g) (ordinary i b c g) := by
  simpa only [Bool.not_not] using ordinary_turn i (!b) ha hc h hg

def core (i : K m) (b : Bool) :=
  [fixedArc i b false,fixedArc i b true,ordinary i (!b) west (target i b),
    ordinary i b south (target i b),ordinary i (!b) east (target i b),
    ordinary i b north (target i b),ordinary i (!b) via (target i b)]

theorem core_chain (i : K m) (b : Bool) :
    Chain (mainVisit i b) (core i b) (mainVisit i b) := by
  obtain ⟨h₁,h₂,h₃⟩ := correction_turns i b
  have hg := target_regular i b
  simp only [Chain,core,List.cons_append,List.nil_append,List.isChain_cons_cons]
  exact ⟨h₁,h₂,h₃,ordinary_back i b west_unit south_unit (by norm_num [det,west,south]) hg,
    ordinary_turn i b south_unit east_unit (by norm_num [det,south,east]) hg,
    ordinary_back i b east_unit north_unit (by norm_num [det,east,north]) hg,
    ordinary_turn i b north_unit via_unit (by norm_num [det,north,via]) hg,
    ordinary_back i b via_unit east_unit (by norm_num [det,via,east]) hg,List.isChain_singleton _⟩

theorem core_central (p : Control) (i : K m) (b : Bool) : ∀ x ∈ core i b, Central p i b x := by
  intro x hx
  simp only [core,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact repaired_central _ _ _ _
  · exact repaired_central _ _ _ _
  · exact main_central _ _ _ _ plain_west
  · exact main_central _ _ _ _ plain_south
  · exact main_central _ _ _ _ plain_east
  · exact main_central _ _ _ _ plain_north
  exact main_central _ _ _ _ plain_via

end Circular
end MinkowskiBilliard
