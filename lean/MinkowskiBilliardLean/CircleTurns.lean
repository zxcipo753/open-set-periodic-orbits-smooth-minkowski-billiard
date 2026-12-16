module

public import MinkowskiBilliardLean.OrientedChart

/-! Fixed conormal lines under circular reflections and reversal. Three ordinary turns can reverse one slot at the common central direction. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff
namespace MinkowskiBilliard

namespace Circular

open Real

variable {m : ℕ}


def east : Pair := (1,0)
def west : Pair := (-1,0)
def north : Pair := (0,1)
def south : Pair := (0,-1)
def via : Pair := (3/5,4/5)

@[simp] theorem east_unit : UnitPair east := by norm_num [UnitPair,east]
@[simp] theorem west_unit : UnitPair west := by norm_num [UnitPair,west]
@[simp] theorem north_unit : UnitPair north := by norm_num [UnitPair,north]
@[simp] theorem south_unit : UnitPair south := by norm_num [UnitPair,south]
@[simp] theorem via_unit : UnitPair via := by norm_num [UnitPair,via]
@[simp] theorem plane_east (i : K m) : plane i east = axis := by simp [plane,east]
@[simp] theorem plane_north (i : K m) : plane i north = e i := by simp [plane,north]
@[simp] theorem plane_west (i : K m) : plane i west = -axis := by simp [plane,west]
@[simp] theorem plane_south (i : K m) : plane i south = -e i := by simp [plane,south]

def Flat (p q : U m → E m) : Prop :=
  ∀ᶠ u in 𝓝 0, ∃ t : ℝ, p u - q u = t • (p 0 - q 0)

variable {p q p' q' : U m → E m} {a c : Pair}

theorem Flat.symm (h : Flat p q) : Flat q p := by
  filter_upwards [h] with u hu
  obtain ⟨t,ht⟩ := hu
  exact ⟨t,by rw [← neg_sub,ht,← smul_neg,neg_sub]⟩

theorem Flat.comp (h : Flat p q) {g : U m → U m} (hg : Regular g) : Flat (p ∘ g) (q ∘ g) := by
  simpa only [Flat,comp_apply,hg.zero] using hg.limit.eventually h

theorem Flat.congr (h : Flat p q) (hp : p' =ᶠ[𝓝 0] p) (hq : q' =ᶠ[𝓝 0] q) : Flat p' q' := by
  filter_upwards [h,hp,hq] with u hu he he'
  rw [he,he',hp.eq_of_nhds,hq.eq_of_nhds]
  exact hu

theorem det_collinear (h : det a c = 0) (hc : c ≠ 0) : ∃ t : ℝ, a = t • c := by
  unfold det at h
  by_cases h₁ : c.1 = 0
  · have h₂ : c.2 ≠ 0 := fun he => hc (Prod.ext h₁ he)
    rw [h₁,mul_zero,sub_zero] at h
    refine ⟨a.2/c.2,Prod.ext ?_ ?_⟩
    · rw [Prod.smul_fst,h₁,smul_zero]; exact (mul_eq_zero.mp h).resolve_right h₂
    · rw [Prod.smul_snd,smul_eq_mul,div_mul_cancel₀ _ h₂]
  refine ⟨a.1/c.1,Prod.ext ?_ ?_⟩
  · rw [Prod.smul_fst,smul_eq_mul,div_mul_cancel₀ _ h₁]
  rw [Prod.smul_snd,smul_eq_mul,div_mul_eq_mul_div,eq_div_iff h₁]
  exact (sub_eq_zero.mp h).symm

theorem turn_identity (ha : UnitPair a) (hc : UnitPair c) (hne : a ≠ c) :
    ∃ t : ℝ, rot a + rot c = t • (a-c) := by
  apply det_collinear _ (sub_ne_zero.mpr hne)
  simp only [det,rot,Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub]
  unfold UnitPair at *
  linear_combination hc - ha

theorem circular_flat (i : K m) (b : Bool) (ha : UnitPair a) (hc : UnitPair c) (hne : a ≠ c) :
    Flat (chart i b a) (chart i (!b) c) := by
  obtain ⟨t,ht⟩ := turn_identity ha hc hne
  have hh := congrArg (plane i) ht
  rw [plane_add,plane_smul,plane_sub] at hh
  apply Eventually.of_forall
  intro u
  refine ⟨radial u + sgn b*u i*t,?_⟩
  rw [chart_zero,chart_zero,chart,chart,transverse_apply,transverse_apply,sgn_flip,
    eq_sub_of_add_eq hh]
  module

def baseS (u : U m) := radial u • axis + ∑ j, u j • e j
def orient (i : K m) (b : Bool) := dilate i (sgn b)

theorem orient_regular (i : K m) (b : Bool) : Regular (orient i b) :=
  adjust_regular (a := fun _ => sgn b) i (Eventually.of_forall fun _ => contDiffAt_const)
    (by cases b <;> simp [sgn])

theorem orient_radial (i : K m) (b : Bool) (u : U m) : radial (orient i b u) = radial u := by
  have he : passive i (orient i b u) = passive i u := by
    apply Finset.sum_congr rfl
    intro j hj
    rw [orient,dilate_other (Finset.mem_erase.mp hj).1]
  rw [radial,radial,split_norm i,he,orient,dilate_self,mul_pow,sign_sq,one_mul,← split_norm]

theorem base_oriented (i : K m) (b : Bool) : chart i b east = baseS ∘ orient i b := by
  funext u
  have he := off_same i (u := orient i b u) (w := u) fun _ h => dilate_other h _ _
  rw [comp_apply,baseS,orient_radial,← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    ← off_apply,he,chart,transverse_apply,show rot east = north by simp [rot,east,north],
    plane_east,plane_north,orient,dilate_self]

theorem base_eq (i : K m) : chart i false east = baseS := by
  rw [base_oriented]
  funext u
  simp [orient,sgn]

theorem base_inner (i : K m) (u : U m) : inner ℝ axis (baseS u) = radial u := by
  simpa only [base_eq i,plane_east] using chart_inner i false east_unit u

end Circular
end MinkowskiBilliard
