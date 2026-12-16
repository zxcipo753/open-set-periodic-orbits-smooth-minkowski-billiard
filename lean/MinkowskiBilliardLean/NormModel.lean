module

public import MinkowskiBilliardLean.ReservedAxes

/-! The two scales of the construction. First fix the repeated changes, then take arbitrary sufficiently small coefficients for the central corrections. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff
namespace MinkowskiBilliard

namespace Circular

open Real

variable {m : ℕ} {F : Gauge (m+1)} {p : Control} {r ε : ℝ} {k : ℕ}

open Caps Shear

abbrev Repair (m : ℕ) := J m → U m → ℝ

def tiltNormal (i : K m) (b : Bool) (w : Move) (p : Control) :=
  normal (plane i (mark b w)) (modified i b (mark b w) w p) 0

def source (p : Control) (H : Repair m) (j : Index m) : U m → E m :=
  match j.2 with
  | .inl w => modified j.1.1 j.1.2 (mark j.1.2 w) w p
  | .inr t => repaired j.1.1 j.1.2 (peak j.1.2) t (H j.1)

structure Model (F : Gauge (m+1)) (p : Control) (H : Repair m) : Prop where
  norm : SmoothNorm F
  regular : ∀ i b w, Regular (changeSlot (m := m) i b w p)
  critical : ∀ j, Critical (H j)
  ordinary : ∀ (i : K m) b a, Plain a → Realized F (chart i b a) (plane i a)
  moving : ∀ (i : K m) b w,
    Realized F (modified i b (mark b w) w p) (tiltNormal i b w p)
  tilted : ∀ (i : K m) b w, tiltNormal i b w p ≠ 0
  restored : ∀ (i : K m) b t, Realized F (repaired i b (peak b) t (H (i,b)))
    (plane i (centerPair (peak b) t))

structure Inputs (m : ℕ) (r : ℝ) (k : ℕ) (ε : ℝ) (p : Control) : Prop where
  radius : Radius m r
  tol : 0 < ε
  reg : ∀ (i : K m) b w, Regular (changeSlot i b w p)
  moves : ∀ (i : K m) b w, Ready r k ε (plane i (mark b w)) (modified i b (mark b w) w p)

theorem eventually_inputs (hr : Radius m r) (k : ℕ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, Inputs m r k ε (control n) := by
  apply control_limit.eventually
  have hr' : ∀ᶠ p in 𝓝 0, ∀ (i : K m) b w, Regular (changeSlot i b w p) :=
    eventually_all.mpr fun i => eventually_all.mpr fun b => eventually_all.mpr (change_regular i b)
  have hm : ∀ᶠ p in 𝓝 0, ∀ (i : K m) b w,
      Ready r k ε (plane i (mark b w)) (modified i b (mark b w) w p) :=
    eventually_all.mpr fun i => eventually_all.mpr fun b => eventually_all.mpr fun w =>
      (modified_family i b (loc_unit b (.inl w)) w).ready hr.pos k hε
  exact (hr'.and hm).mono fun _ h => ⟨hr,hε,h.1,h.2⟩

theorem Inputs.model (h : Inputs m r k ε p) {H : Repair m} (hc : ∀ j, Critical (H j))
    (ha : ∀ (i : K m) b t, Ready r k ε (plane i (centerPair (peak b) t))
      (repaired i b (peak b) t (H (i,b)))) : ∃ F, Model F p H ∧ Close k ε F := by
  have hh (j : Index m) : Ready r k ε (special j) (source p H j) := by
    rcases j with ⟨⟨i,b⟩,w|t⟩
    · exact h.moves i b w
    exact ha i b t
  obtain ⟨G,hG,he,ho,hs⟩ := realize_caps special_axes h.radius.separate h.tol hh
  refine ⟨G,⟨hG,h.reg,hc,?_,?_,?_,?_⟩,he⟩
  · intro i b a ht
    exact round_realized (chart_smooth _ _ _) (chart_zero _ _ _) (chart_norm i b ht.unit)
      (chart_full i b ht.unit) (ho _ (h.radius.outside i a ht))
  · intro i b w
    exact ⟨_,rfl,(h.moves i b w).1,hs ((i,b),.inl w)⟩
  · intro i b w hz
    have hp : 0 < height (plane i (mark b w)) (tiltNormal i b w p) := (h.moves i b w).2.2.1
    rw [hz,map_zero] at hp
    exact lt_irrefl _ hp
  intro i b t
  exact ⟨_,repair_normal i b t (peak_unit b) (hc (i,b)),(ha i b t).1,hs ((i,b),.inr t)⟩

theorem Inputs.vary {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    (h : Inputs m r k ε p) {H : P → Repair m} (hc : ∀ j, Corrections (fun z => H z j)) :
    ∀ᶠ z in 𝓝 0, ∃ F, Model F p (H z) ∧ Close k ε F := by
  have ha : ∀ᶠ z in 𝓝 0, ∀ (i : K m) b t, Ready r k ε (plane i (centerPair (peak b) t))
      (repaired i b (peak b) t (H z (i,b))) :=
    eventually_all.mpr fun i => eventually_all.mpr fun b => eventually_all.mpr fun t =>
      (repair_family i b t (peak_unit b) (hc (i,b))).ready h.radius.pos k h.tol
  exact ha.mono fun z hz => h.model (fun j => (hc j).critical z) hz

theorem Inputs.base (h : Inputs m r k ε p) : ∃ F : Gauge (m+1), Model F p 0 := by
  have hc (j : J m) : Corrections (fun _ : ℝ => (0:Repair m) j) :=
    ⟨rfl,fun _ => ⟨rfl,Eventually.of_forall fun _ => contDiffAt_const,by simp⟩,
      Eventually.of_forall fun _ => contDiffAt_const⟩
  obtain ⟨G,hG,-⟩ := (h.vary (H := fun _ : ℝ => (0:Repair m)) hc).self_of_nhds
  exact ⟨G,hG⟩

end Circular
end MinkowskiBilliard
