module

public import MinkowskiBilliardLean.V4.Odd4n3.OddNormals
public import MinkowskiBilliardLean.Positions
public import Mathlib.GroupTheory.Perm.Fin

/-! The two active slots and remaining free coordinates in the polygon. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff
namespace MinkowskiBilliard

namespace V4.Many4n3
open Real Size
variable [sz : Size]

abbrev Param := ℝ × ℝ
abbrev FreeIdx := {j : Idx // j ≠ 0 ∧ j ≠ mid}
abbrev Free := FreeIdx → ℝ

def label (r : Idx × Unit) : Bool := decide (r.1.val < cut)
def dir (l : Bool) : Param := if l then (1,0) else (0,1)
def slot (j : Idx) : Param →L[ℝ] ℝ :=
  if j.val < cut then ContinuousLinearMap.fst ℝ ℝ ℝ else ContinuousLinearMap.snd ℝ ℝ ℝ

def mom (j : Idx) (a : Param) := p a.1 a.2 j
def col (j : Idx) (_ : Unit) (a : Param) := M j (slot j a)
def vel (j : Idx) (a : Param) := ray j (slot j a)
def base (j : Idx) (a : Param) := X a.1 a.2 0 j
def wall (j : Idx) : Cov := -(innerSL ℝ (w j))
def free (j : Idx) : Free →L[ℝ] V 2 :=
  if h : j ≠ 0 ∧ j ≠ mid then (ContinuousLinearMap.proj (⟨j,h⟩ : FreeIdx)).smulRight (e j) else 0

theorem free_flat {j : Idx} (h : j ≠ 0 ∧ j ≠ mid) (z : Free) :
    free j z = z ⟨j,h⟩ • e j := by rw [free,dite_eq_left h]; rfl

@[simp] theorem free_zero : free 0 = 0 := by simp [free]
@[simp] theorem free_mid : free mid = 0 := by simp [free]

theorem free_coords (z : Free) (h : ∀ i, free i z = 0) : z = 0 := by
  ext ⟨i,hi⟩
  have hz := congrArg (inner ℝ (e i)) (h i)
  rw [free_flat hi,inner_smul_right,ee,mul_one,inner_zero_right] at hz
  exact hz

theorem free_tangent (j : Idx) (z : Free) : wall j (free j z) = 0 := by
  by_cases hj : j ≠ 0 ∧ j ≠ mid
  · rw [free_flat hj,wall,neg_apply,innerSL_apply_apply,inner_smul_right,we,mul_zero,neg_zero]
  · simp [free,dite_eq_right hj]

theorem mom_slot (j : Idx) : mom j = arc j ∘ slot j := by
  ext a
  unfold mom
  rw [arc_single]
  by_cases h : j.val < cut <;> simp [slot,h]

theorem mom_diff (j : Idx) (a : Param) : DifferentiableAt ℝ (mom j) a := by
  rw [mom_slot]
  exact ((arc_smooth j).differentiable (by simp) _).comp a (slot j).differentiableAt

theorem columns (a : Param) (i : Idx) (l : Bool) :
    fderiv ℝ (mom i) a (dir l) =
      ∑ k, if label (i,k) = l then col i k a else 0 := by
  rw [mom_slot]
  have h := ((arc_smooth i).differentiable (by simp) (slot i a)).hasDerivAt.hasFDerivAt
  rw [(h.comp a (slot i).hasFDerivAt).fderiv]
  change (slot i (dir l)) • M i (slot i a) = _
  by_cases he : i.val < cut <;> cases l <;> simp [col,label,slot,dir,he]

theorem flat_free (a : Param) (i : Idx) (z : Free) :
    mom (step.symm i) a (free i z) = mom i a (free i z) := by
  by_cases hi : i ≠ 0 ∧ i ≠ mid
  · rw [free_flat hi,map_smul,map_smul,mom,mom,flat _ _ _ hi.1 hi.2]
  · simp [free,dite_eq_right hi]

theorem match_cols (z : Free) (i : Idx) (k : Unit) :
    col (step.symm i) k 0 (free i z) = col i k 0 (free i z) := by
  have he : (fun s => arc (step.symm i) s (free i z)) = fun s => arc i s (free i z) :=
    funext fun s => flat_free (s,s) i z
  have hd (j : Idx) : HasDerivAt (fun s => arc j s (free i z)) (M j 0 (free i z)) 0 := by
    simpa [M] using (((arc_smooth j).differentiable (by simp) 0).hasDerivAt.clm_apply
      (hasDerivAt_const (0:ℝ) (free i z)))
  have h := hd (step.symm i)
  rw [he] at h
  simpa [col] using h.unique (hd i)

theorem base_zero (i : Idx) : base i 0 = q i := by
  unfold base X move
  split_ifs <;> norm_num [shift,slope,gain]

theorem base_smooth (i : Idx) : ContDiff ℝ ∞ (base i) := by
  unfold base X move
  split_ifs
  · unfold shift slope gain; fun_prop
  · unfold shift slope gain; fun_prop
  · fun_prop

theorem wall_cross (i : Idx) : wall i (vel i 0) < 0 := by
  rw [wall, vel,map_zero,ray_zero,neg_apply,innerSL_apply_apply,departure]
  exact neg_lt_zero.mpr b_pos

theorem vel_smooth (i : Idx) : ∀ᶠ a in 𝓝 (0:Param), ContDiffAt ℝ ∞ (vel i) a ∧
    ∀ y, (∀ k, col i k a y = 0) ↔ ∃ t : ℝ, y = t • vel i a := by
  have hc := ((M_smooth i).contDiffAt (x := 0)).clm_apply
    (contDiffAt_const (c := Jv i))
  have h : ∀ᶠ a in 𝓝 (0:Param), M i (slot i a) (Jv i) ≠ 0 := by
    have hs := (slot i).continuous.continuousAt (x := (0:Param))
    rw [ContinuousAt,map_zero] at hs
    exact hs.eventually (hc.continuousAt.eventually (isOpen_ne.mem_nhds (M_Jv_ne i)))
  filter_upwards [h] with a ha
  refine ⟨(ray_smooth _ _ ha).comp a (slot i).contDiff.contDiffAt, fun y => ?_⟩
  simpa [col,vel] using kernel_line i (slot i a) ha y

theorem cyclic : step.IsCycleOn (↑(Finset.univ : Finset Idx)) := by
  have eq : step = finRotate count := by ext i; exact congrArg Fin.val (finRotate_apply i).symm
  rw [eq]
  have hs : (↑(Finset.univ : Finset Idx) : Set Idx) = {i | finRotate count i ≠ i} := by
    ext i
    simp only [Finset.coe_univ,mem_univ,mem_ofPred_eq,true_iff]
    rw [finRotate_apply]
    have hne : (1:Idx) ≠ 0 := by
      intro hh
      have ht := congrArg Fin.val hh
      rw [show (1:Idx).val = 1 from Nat.mod_eq_of_lt (by have := count_large; omega : 1 < count),
        Fin.val_zero] at ht
      omega
    exact fun hh => hne (add_left_cancel (hh.trans (add_zero i).symm))
  rw [hs]
  exact (isCycle_finRotate_of_le (by have := count_large; omega : 2 ≤ count)).isCycleOn

theorem free_dim : Module.finrank ℝ Free + Fintype.card Bool =
    Fintype.card Idx * Fintype.card Unit := by
  rw [Module.finrank_pi, show Fintype.card FreeIdx =
      (Finset.univ.filter fun j : Idx => j ≠ 0 ∧ j ≠ mid).card from Fintype.card_subtype _]
  have he : (Finset.univ.filter fun j : Idx => j ≠ 0 ∧ j ≠ mid) =
      (Finset.univ : Finset Idx) \ {0,mid} := by
    ext i
    simp
  rw [he,Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,
    Finset.card_pair (Ne.symm mid_ne)]
  simp only [Fintype.card_bool,Fintype.card_unit,mul_one,Idx,Fintype.card_fin]
  have := count_large
  omega

end V4.Many4n3
end MinkowskiBilliard
