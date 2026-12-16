module

public import MinkowskiBilliardLean.PathDeficits

/-! Global parameters, signed central crossing, flat jumps and action of the reference polygon. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff
namespace MinkowskiBilliard

namespace Circular

open Real

variable {m : ℕ} {F : Gauge (m+1)} {p : Control} {H : Repair m}
  {i : K m} {b : Bool} {a c : Pair} {g : U m → U m}

namespace Paths

variable (D : Paths m) {n : ℕ}


open Assembly

def label (a : D.Edge × K m) : J m := (a.2,slot a.1.1 a.2)

theorem labels : Labels D.step D.label := by
  constructor
  · rintro ⟨i,b⟩
    refine ⟨(D.start (i,b),i),?_⟩
    change (i,slot (i,b) i) = _
    simp [slot]
  · exact fun _ _ _ _ h => congrArg Prod.fst h
  intro i
  refine ⟨D.start (i,false),?_⟩
  change D.label (D.prev (D.start _),i) ≠ _
  rw [prev_start,prev_a]
  change (i,slot ((finRotate m).symm i,true) i) ≠ (i,slot (i,false) i)
  simp [slot]

def mom (H : Repair m) (a : D.Edge) (x : Param m) := D.patch H a (tuple a.1 x)
def jump (H : Repair m) (a : D.Edge) (x : Param m) := D.mom H (D.prev a) x - D.mom H a x
def normalAt (a : D.Edge) := (D.shot (D.prev a)).center - (D.shot a).center

theorem pull_mom (H : Repair m) (a : D.Edge) (x : Param m) :
    pull D.label (form ∘ D.patch H) a x = innerSL ℝ (D.mom H a x) := rfl

theorem pull_jump (H : Repair m) (a : D.Edge) (x : Param m) :
    pull D.label (form ∘ D.patch H) (D.step.symm a) x - pull D.label (form ∘ D.patch H) a x =
      innerSL ℝ (D.jump H a x) := by rw [pull_mom,pull_mom,jump,map_sub]; rfl

theorem switch_normal (j : J m) : D.normalAt (D.start j) = e j.1 - axis := by
  rw [normalAt,prev_start,last_shot,Equiv.apply_symm_apply,first_shot]
  simp [terminal,initial,ordinary,plane_east,plane_north]

variable {D : Paths m} {L : D.Edge → ℝ} {Q : D.Edge → E m}

theorem Sound.signs (h : D.Sound p n) (hm : Model F p H) (a : D.Edge) :
    0 < inner ℝ (D.normalAt a) (D.speed (D.prev a)) ∧ inner ℝ (D.normalAt a) (D.speed a) < 0 := by
  have hv := h.valid (D.prev a)
  have hw := h.valid a
  have hn : (D.shot (D.prev a)).body H 0 ≠ (D.shot a).body H 0 := by
    rw [hv.center _ hm.critical,hw.center _ hm.critical]
    exact (h.apart a).1
  rw [normalAt,← hv.center _ hm.critical,← hw.center _ hm.critical]
  refine ⟨dual_crossing hm.norm (hv.nonzero hm) (hw.nonzero hm) (hv.realizes hm) (hw.realizes hm) hn,?_⟩
  rw [← neg_sub,inner_neg_left,neg_lt_zero]
  exact dual_crossing hm.norm (hw.nonzero hm) (hv.nonzero hm) (hw.realizes hm) (hv.realizes hm) hn.symm

theorem Sound.flat (h : D.Sound p n) (hz : ZeroJet H) (a : D.Edge) (ha : a.2.val ≠ 0) :
    ∀ᶠ x in 𝓝 (0:Param m), ∃ t : ℝ, D.jump H a x = t • D.normalAt a := by
  filter_upwards [(tuple_limit a.1).eventually ((h.turn a ha).flat H hz)] with x hx
  obtain ⟨t,ht⟩ := hx
  rw [(h.valid _).center H hz,(h.valid _).center H hz] at ht
  refine ⟨t,?_⟩
  unfold jump mom
  rw [congrArg (fun j => tuple j x) (D.prev_inside a ha).1]
  exact ht

def base (D : Paths m) (H : Repair m) (x : Param m) (Q : D.Edge → E m) :=
  action D.step (fun a => pull D.label (form ∘ D.patch H) a x) Q

theorem Sound.base_cost (h : D.Sound p n) (hb : D.Balanced L Q) (hz : ZeroJet (D.corrected L)) :
    ∀ᶠ x in 𝓝 (0:Param m), D.base (D.corrected L) x Q = D.base (D.corrected L) 0 Q -
      ∑ j : J m, deficit j.1 j.2 (tuple j x) := by
  filter_upwards [h.loss_sum hb hz] with x hx
  rw [← hx,base,base,action,action,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro a _
  rw [pull_mom,pull_mom,innerSL_apply_apply,innerSL_apply_apply,hb.ref.chord,
    inner_smul_right,inner_smul_right,real_inner_comm (D.speed a),real_inner_comm (D.speed a)]
  simp only [loss,mom,tuple_zero,inner_sub_right]
  ring

end Paths

end Circular
end MinkowskiBilliard
