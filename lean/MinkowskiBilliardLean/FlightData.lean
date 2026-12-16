module

public import MinkowskiBilliardLean.ActualTurns

/-! Flights carry a central momentum, the actual central velocity, and a momentum germ depending on the scalar corrections. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff
namespace MinkowskiBilliard

namespace Circular

open Real

variable {m : ℕ} {F : Gauge (m+1)} {p : Control} {H : Repair m}
  {i : K m} {b : Bool} {a c : Pair} {g : U m → U m}

structure Shot (m : ℕ) where
  center : E m
  speed : E m
  body : Repair m → U m → E m

def ZeroJet (H : Repair m) : Prop := ∀ j, Critical (H j)

theorem zero_jet (m : ℕ) : ZeroJet (0:Repair m) :=
  fun _ => ⟨rfl,Eventually.of_forall fun _ => contDiffAt_const,by simp⟩

structure Valid (p : Control) (x : Shot m) : Prop where
  center : ∀ H, ZeroJet H → x.body H 0 = x.center
  nonzero : ∀ {F : Gauge (m+1)} {H}, Model F p H → x.speed ≠ 0
  realizes : ∀ {F : Gauge (m+1)} {H}, Model F p H → Realized F (x.body H) x.speed

def Fixed (x : Shot m) := ∀ H, x.body H = x.body 0
def Aux (p : Control) (x : Shot m) := Valid p x ∧ Fixed x

structure Turn (x y : Shot m) : Prop where
  apart : Apart x.center y.center
  flat : ∀ H, ZeroJet H → Flat (x.body H) (y.body H)

def ordinary (i : K m) (b : Bool) (a : Pair) (g : U m → U m) : Shot m :=
  ⟨plane i a,plane i a,fun _ => chart i b a ∘ g⟩

def altered (p : Control) (i : K m) (b : Bool) (w : Move) (g : U m → U m) : Shot m :=
  ⟨plane i (mark b w),tiltNormal i b w p,fun _ => modified i b (mark b w) w p ∘ g⟩

def fixedArc (i : K m) (b t : Bool) : Shot m :=
  let v := plane i (centerPair (peak b) t)
  ⟨v,v,fun H => repaired i b (peak b) t (H (i,b)) ∘ target i b⟩

theorem ordinary_aux (p : Control) (i : K m) (b : Bool) (ha : Plain a) (hg : Regular g) :
    Aux p (ordinary i b a g) := by
  refine ⟨⟨fun _ _ => ?_,fun _ => norm_ne_zero_iff.mp ((ha.unit.norm i).trans_ne one_ne_zero),
    fun h => (h.ordinary i b a ha).comp hg⟩,fun _ => rfl⟩
  simp [ordinary,hg.zero]

theorem altered_aux (p : Control) (i : K m) (b : Bool) (w : Move) (hg : Regular g) :
    Aux p (altered p i b w g) := by
  refine ⟨⟨fun _ _ => ?_,fun h => h.tilted i b w,fun h => (h.moving i b w).comp hg⟩,fun _ => rfl⟩
  simp [altered,hg.zero]

theorem fixed_valid (p : Control) (i : K m) (b t : Bool) : Valid p (fixedArc i b t) := by
  refine ⟨?_,fun _ => norm_ne_zero_iff.mp (((peak_unit b).center t).norm i |>.trans_ne one_ne_zero),
    fun h => (h.restored i b t).comp (target_regular i b)⟩
  intro H hH
  simp only [fixedArc,comp_apply,target_zero,repaired_zero i b _ t (hH (i,b)).zero]

variable {x y : Shot m}

theorem Turn.symm (h : Turn x y) : Turn y x := ⟨h.apart.symm,fun H he => (h.flat H he).symm⟩

theorem ordinary_turn (i : K m) (b : Bool) (ha : UnitPair a) (hc : UnitPair c)
    (h : det a c ≠ 0) (hg : Regular g) : Turn (ordinary i b a g) (ordinary i (!b) c g) :=
  ⟨plane_apart i h,fun _ _ => (circular_flat i b ha hc (fun he =>
    (plane_apart i h).1 (congrArg _ he))).comp hg⟩

theorem ord_false (i : K m) (g : U m → U m) :
    ordinary i false east g = ⟨axis,axis,fun _ => baseS ∘ g⟩ := by
  simp only [ordinary,base_eq,plane_east]

theorem ord_base (i : K m) (b : Bool) (g : U m → U m) :
    ordinary i b east g = ⟨axis,axis,fun _ => baseS ∘ (orient i b ∘ g)⟩ := by
  simp only [ordinary,base_oriented,plane_east,comp_assoc]

theorem switch_plane (i j : K m) (b : Bool) (g : U m → U m) :
    ordinary i b east g = ordinary j false east (orient i b ∘ g) := by rw [ord_base,ord_false]

theorem Turn.independent (h : Turn x y) (hv : Valid p x) (hw : Valid p y) (hm : Model F p H) :
    LinearIndependent ℝ ![x.speed,y.speed] :=
  actual_turn hm.norm (hv.nonzero hm) (hw.nonzero hm) (hv.realizes hm) (hw.realizes hm)
    (by rw [hv.center _ hm.critical,hw.center _ hm.critical]; exact h.apart)

theorem Turn.signs (h : Turn x y) (hv : Valid p x) (hw : Valid p y) (hm : Model F p H) :
    0 < inner ℝ (x.center-y.center) x.speed ∧ inner ℝ (x.center-y.center) y.speed < 0 := by
  rw [← hv.center H hm.critical,← hw.center H hm.critical]
  have hn : x.body H 0 ≠ y.body H 0 := by rw [hv.center _ hm.critical,hw.center _ hm.critical]; exact h.apart.1
  refine ⟨dual_crossing hm.norm (hv.nonzero hm) (hw.nonzero hm) (hv.realizes hm) (hw.realizes hm) hn,?_⟩
  rw [← neg_sub,inner_neg_left,neg_lt_zero]
  exact dual_crossing hm.norm (hw.nonzero hm) (hv.nonzero hm) (hw.realizes hm) (hv.realizes hm) hn.symm

end Circular
end MinkowskiBilliard
