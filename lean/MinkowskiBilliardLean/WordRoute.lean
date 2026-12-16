module

public import MinkowskiBilliardLean.FlatRoute

/-! The exact sequence of four-turn words and its reversal, with the exact number of turns for every sufficiently large index. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff
namespace MinkowskiBilliard

namespace Circular

open Real

variable {m : ℕ} {F : Gauge (m+1)} {p : Control} {H : Repair m}
  {i : K m} {b : Bool} {a c : Pair} {g : U m → U m}

variable {h : U m → U m} {n : ℕ}

theorem four_turns (i : K m) (b : Bool) (w : Move)
    (hg : Regular g) (hh : Regular h) (he : h =ᶠ[𝓝 0] changeSlot i b w p ∘ g) :
    Route p (ordinary i b east g) (ordinary i b east h) 4 := by
  have hv : UnitPair (mark b w) := loc_unit b (.inl w)
  have hy : (mark b w).2 ≠ 0 := (loc_pos b (.inl w)).ne'
  have ha := altered_aux p i b w hg
  have h₁ : Turn (ordinary i b east g) (altered p i b w g) :=
    ⟨(plain_avoid i plain_east ((i,b),.inl w)),fun _ _ => (first_law i b hv hy w p).comp hg⟩
  have h₂ : Turn (altered p i b w g) (ordinary i b west h) := by
    refine ⟨(plain_avoid i plain_west ((i,b),.inl w)).symm,fun _ _ => ?_⟩
    exact ((second_law i b hv hy w p).comp hg).congr EventuallyEq.rfl
      (he.mono fun _ h' => congrArg (chart i b west) h')
  have l₁ := one_turn (ordinary_aux p i b plain_east hg) ha h₁
  have l₂ := one_turn ha (ordinary_aux p i b plain_west hh) h₂
  have l₃ := plain_turn p i b plain_west plain_north (by norm_num [det,west,north]) hh
  have l₄ := plain_back p i b plain_north plain_east (by norm_num [det,north,east]) hh
  exact ((l₁.join l₂).join l₃).join l₄

theorem run_turns (i : K m) (b : Bool) (hr : ∀ w, Regular (changeSlot i b w p))
    (ws : List Move) (hw : ws ≠ []) (hg : Regular g) (hh : Regular h)
    (he : h =ᶠ[𝓝 0] run i b p ws ∘ g) :
    Route p (ordinary i b east g) (ordinary i b east h) (4*ws.length) := by
  induction ws generalizing g with
  | nil => contradiction
  | cons w ws ih =>
    by_cases hws : ws = []
    · subst ws
      exact four_turns i b w hg hh he
    have h₁ := four_turns (p := p) i b w hg ((hr w).comp hg) EventuallyEq.rfl
    have h₂ := ih hws ((hr w).comp hg) he
    rw [List.length_cons,mul_add,mul_one,add_comm]
    exact h₁.join h₂

def initial (i : K m) (b : Bool) := ordinary i b east id
def mainVisit (i : K m) (b : Bool) := ordinary i b east (target i b)
def terminal (j : K m) := ordinary j false north id

theorem central_route (i : K m) (b : Bool) (hn : 3 ≤ n)
    (hr : ∀ w, Regular (changeSlot i b w (control n))) :
    Route (control n) (initial i b) (mainVisit i b) (4*n) := by
  have he := length_schedule (show 0 < n by omega)
  have hne : schedule n ≠ [] := by intro h; rw [h,List.length_nil] at he; omega
  have ht := run_turns i b hr (schedule n) hne reg_id (target_regular i b) (exact_run i b hn).symm
  rw [he] at ht
  exact ht

theorem lead_route (p : Control) (i : K m) (b : Bool) :
    Route p (initial i b) (initial i b) 2 := by
  have h := plain_turn p i b plain_east plain_north (by norm_num [det,east,north]) reg_id
  exact h.join h.reverse

theorem exit_same (p : Control) (i : K m) :
    Route p (initial i false) (terminal i) 2 :=
  (plain_turn p i false plain_east plain_via (by norm_num [det,east,via]) reg_id).join
    (plain_back p i false plain_via plain_north (by norm_num [det,via,north]) reg_id)

theorem exit_short (p : Control) (i : K m) :
    Route p (initial i true) (terminal i) 1 :=
  plain_turn p i true plain_east plain_north (by norm_num [det,east,north]) reg_id

theorem exit_long (p : Control) (i j : K m) :
    Route p (initial i true) (terminal j) 5 := by
  have hh : initial i false = initial j false := by rw [initial,initial,ord_false,ord_false]
  have h := (exit_short p i).join (exit_same p i).reverse
  rw [hh] at h
  exact h.join (exit_same p j)

end Circular
end MinkowskiBilliard
