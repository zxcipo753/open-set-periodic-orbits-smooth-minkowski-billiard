module

public import MinkowskiBilliardLean.TupleChanges
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! Three smooth families of small changes and one identity word. The multiplier on the zero section may depend on all the passive coordinates. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff
namespace MinkowskiBilliard

namespace Circular

open Real

variable {m : ℕ}


inductive Move
  | grow | bend | shrink | idle
  deriving DecidableEq

instance : Fintype Move :=
  ⟨{.grow,.bend,.shrink,.idle},by intro x; cases x <;> simp⟩

abbrev Control := ℝ × ℝ × ℝ

def slope (i : K m) (b : Bool) (u : U m) := scale i b (dilate i 0 u)
def multiplier (i : K m) (b : Bool) (w : Move) (p : Control) (u : U m) : ℝ :=
  match w with
  | .grow => exp p.1
  | .bend => scale i b (dilate i p.2.1 u) / slope i b u
  | .shrink => exp (-p.1 + p.2.2 * log (slope i b u))
  | .idle => 1

def changeSlot (i : K m) (b : Bool) (w : Move) (p : Control) :=
  adjust i (multiplier i b w p)

@[simp] theorem slope_zero (i : K m) (b : Bool) : slope i b 0 = scale i b 0 := by
  rw [slope,dilate_zero]

theorem slope_same (i : K m) (b : Bool) (a : ℝ) (u : U m) :
    slope i b (dilate i a u) = slope i b u := by rw [slope,slope,dilate_mul,zero_mul]

theorem slope_near (i : K m) (b : Bool) :
    ∀ᶠ u in 𝓝 (0:U m), ContDiffAt ℝ ∞ (slope i b) u ∧ 0 < slope i b u := by
  have hs (u : U m) : ContDiffAt ℝ ∞ (dilate i 0) u := smooth_dilate i contDiffAt_const contDiffAt_id
  have ht : Tendsto (dilate i 0) (𝓝 0) (𝓝 0) := by
    simpa only [dilate_zero] using (hs 0).continuousAt.tendsto
  filter_upwards [ht.eventually (scale_near i b),ht.eventually
    ((scale_near i b).self_of_nhds.1.continuousAt.eventually (lt_mem_nhds (scale_pos i b)))]
    with u hu hv
  exact ⟨hu.1.comp _ (hs _),hv⟩

theorem multiplier_zero (i : K m) (b : Bool) (w : Move) (p : Control) :
    0 < multiplier i b w p 0 := by
  cases w
  · exact exp_pos _
  · simp only [multiplier,dilate_zero,slope_zero]; exact div_pos (scale_pos i b) (scale_pos i b)
  · exact exp_pos _
  · exact one_pos

theorem change_identity (i : K m) (b : Bool) (w : Move) :
    changeSlot i b w 0 =ᶠ[𝓝 0] id := by
  filter_upwards [slope_near i b] with u hu
  have h : multiplier i b w 0 u = 1 := by
    cases w
    · simp [multiplier]
    · exact div_self hu.2.ne'
    · simp [multiplier]
    · rfl
  rw [changeSlot,adjust,h,dilate_one,id_eq]

theorem multiplier_near (i : K m) (b : Bool) (w : Move) :
    ∀ᶠ x in 𝓝 (0:Control × U m),
      ContDiffAt ℝ ∞ (fun y : Control × U m => multiplier i b w y.1 y.2) x := by
  let D := fun y : Control × U m => dilate i y.1.2.1 y.2
  have hd (x) : ContDiffAt ℝ ∞ D x := smooth_dilate i (by fun_prop) contDiffAt_snd
  have ht : Tendsto D (𝓝 0) (𝓝 0) := by
    simpa only [D,Prod.snd_zero,dilate_zero] using (hd 0).continuousAt.tendsto
  have hz : Tendsto (Prod.snd : Control × U m → U m) (𝓝 0) (𝓝 0) := continuous_snd.tendsto _
  filter_upwards [ht.eventually (scale_near i b),hz.eventually (slope_near i b)] with x hs hp
  have he : ContDiffAt ℝ ∞ (fun y : Control × U m => slope i b y.2) x := hp.1.comp x contDiffAt_snd
  cases w
  · simp only [multiplier]; fun_prop
  · exact (hs.1.comp _ (hd _)).div he hp.2.ne'
  · have hl := he.log hp.2.ne'
    simp only [multiplier]; fun_prop
  · exact contDiffAt_const

theorem change_near (i : K m) (b : Bool) (w : Move) :
    ∀ᶠ x in 𝓝 (0:Control × U m),
      ContDiffAt ℝ ∞ (fun y : Control × U m => changeSlot i b w y.1 y.2) x :=
  (multiplier_near i b w).mono fun _ h => smooth_dilate i h contDiffAt_snd

theorem change_regular (i : K m) (b : Bool) (w : Move) :
    ∀ᶠ p in 𝓝 (0:Control), Regular (changeSlot i b w p) := by
  have ht : Tendsto (fun p : Control => (p,(0:U m))) (𝓝 0) (𝓝 0) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  filter_upwards [ht.eventually (eventually_eventually_nhds.mpr (multiplier_near i b w))] with p hp
  apply adjust_regular _ _ (multiplier_zero i b w p).ne'
  have hv : Tendsto (fun u : U m => (p,u)) (𝓝 0) (𝓝 (p,0)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  exact (hv.eventually hp).mono fun u hu => hu.comp u (contDiffAt_const.prodMk contDiffAt_id)

end Circular
end MinkowskiBilliard
