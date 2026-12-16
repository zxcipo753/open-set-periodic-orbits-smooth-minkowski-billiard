module

public import MinkowskiBilliardLean.CircleTurns

/-! Two exact planar projection equations implement one smooth coordinate change, with every passive direction fixed. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff
namespace MinkowskiBilliard

namespace Circular

open Real

variable {m : ℕ}


variable {a : Pair}

def along (a : Pair) (x y : ℝ) := (x-(a.1+1)*(y/a.2))/2

theorem resolve (ha : a.2 ≠ 0) (x y : ℝ) :
    (x,y) + along a x y • (a-east) = (along a x y + y/a.2) • (a-west) := by
  ext <;> simp only [along,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,
    Prod.fst_sub,Prod.snd_sub,east,west] <;> field_simp <;> ring

def tilt (i : K m) (b : Bool) (a : Pair) (u v : U m) :=
  along a (radial v-radial u) (sgn b * (v i-u i))

def modified (i : K m) (b : Bool) (a : Pair) (w : Move) (p : Control) (u : U m) :=
  chart i (!b) a u + tilt i b a u (changeSlot i b w p u) • (plane i a - axis)

@[simp] theorem tilt_self (i : K m) (b : Bool) (a : Pair) (u : U m) : tilt i b a u u = 0 := by
  simp [tilt,along]

@[simp] theorem change_zero (i : K m) (b : Bool) (w : Move) (p : Control) :
    changeSlot i b w p 0 = 0 := adjust_zero _ _

@[simp] theorem modified_zero (i : K m) (b : Bool) (a : Pair) (w : Move) (p : Control) :
    modified i b a w p 0 = plane i a := by simp [modified]

theorem change_passive (i : K m) (b : Bool) (w : Move) (p : Control) (u : U m)
    (j : K m) (h : j ≠ i) : changeSlot i b w p u j = u j := dilate_other h _ _

theorem change_difference (i : K m) (b : Bool) {u v : U m} (h : ∀ j, j ≠ i → v j = u j) :
    chart i b west u - chart i b west v =
      plane i (radial v-radial u,sgn b * (v i-u i)) := by
  rw [chart,chart,transverse_apply,transverse_apply,off_same i h,plane_west,
    show rot west = south by simp [rot,west,south],plane_south,plane]
  module

theorem first_law (i : K m) (b : Bool) (ha : UnitPair a) (hne : a.2 ≠ 0)
    (w : Move) (p : Control) : Flat (chart i b east) (modified i b a w p) := by
  have hh : east ≠ a := fun e => hne (by rw [← e]; rfl)
  filter_upwards [circular_flat i b east_unit ha hh] with u hu
  obtain ⟨t,ht⟩ := hu
  rw [chart_zero,chart_zero,plane_east] at ht
  refine ⟨t + tilt i b a u (changeSlot i b w p u),?_⟩
  rw [chart_zero,plane_east,modified_zero,modified,eq_add_of_sub_eq ht]
  module

theorem second_law (i : K m) (b : Bool) (ha : UnitPair a) (hne : a.2 ≠ 0)
    (w : Move) (p : Control) : Flat (modified i b a w p) (chart i b west ∘ changeSlot i b w p) := by
  have hh : a ≠ west := fun e => hne (by rw [e]; rfl)
  have hf := circular_flat i (!b) ha west_unit hh
  rw [Bool.not_not] at hf
  filter_upwards [hf] with u hu
  obtain ⟨t,ht⟩ := hu
  rw [chart_zero,chart_zero] at ht
  let v := changeSlot i b w p u
  have he := congrArg (plane i) (resolve hne (radial v-radial u) (sgn b * (v i-u i)))
  rw [plane_add,plane_smul,plane_smul,plane_sub,plane_sub,plane_east,
    ← change_difference i b (change_passive i b w p u)] at he
  refine ⟨t + (tilt i b a u v + sgn b * (v i-u i)/a.2),?_⟩
  rw [comp_apply,comp_apply,change_zero,chart_zero,modified_zero,modified,eq_add_of_sub_eq ht]
  change _ + chart i b west u + tilt i b a u v • _ - chart i b west v = _
  unfold tilt
  linear_combination (norm := module) he

theorem modified_family (i : K m) (b : Bool) (ha : UnitPair a) (w : Move) :
    Deform (plane i a) (modified i b a w) := by
  apply chart_deform i (!b) ha
  · let G := fun y : Control × U m => changeSlot i b w y.1 y.2
    have ht : Tendsto G (𝓝 0) (𝓝 0) := by
      simpa only [Prod.snd_zero,change_zero] using
        (change_near i b w).self_of_nhds.continuousAt.tendsto
    have hu : Tendsto (Prod.snd : Control × U m → U m) (𝓝 0) (𝓝 0) := continuous_snd.tendsto _
    filter_upwards [change_near i b w,ht.eventually radial_near,hu.eventually radial_near,
      hu.eventually (chart_smooth i (!b) a)] with z hz hr hs hc
    have hg : ContDiffAt ℝ ∞ G z := hz
    have hv : ContDiffAt ℝ ∞ (fun y : Control × U m => G y i) z :=
      (ContinuousLinearMap.proj i : U m →L[ℝ] ℝ).contDiff.contDiffAt.comp z hg
    have hd : ContDiffAt ℝ ∞ (fun y : Control × U m => tilt i b a y.2 (G y)) z := by
      have h₁ : ContDiffAt ℝ ∞ (radial ∘ G) z := hr.1.comp z hg
      have h₂ : ContDiffAt ℝ ∞ (radial ∘ (Prod.snd : Control × U m → U m)) z := hs.1.comp z contDiffAt_snd
      unfold tilt along
      exact ((h₁.sub h₂).sub (contDiffAt_const.mul
        ((contDiffAt_const.mul (hv.sub (by fun_prop))).div_const _))).div_const _
    exact (hc.comp z contDiffAt_snd).add (hd.smul contDiffAt_const)
  filter_upwards [change_identity i b w] with u hu
  rw [modified,hu,id_eq,tilt_self,zero_smul,add_zero]

end Circular
end MinkowskiBilliard
