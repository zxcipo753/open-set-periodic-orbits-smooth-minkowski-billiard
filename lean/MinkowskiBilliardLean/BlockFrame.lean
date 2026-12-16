module

public import MinkowskiBilliardLean.BlockGeometry

/-! The two active transverse columns and the untouched passive axes form a full orthonormal frame. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff
namespace MinkowskiBilliard

namespace Blocks

open Rank
variable [rk : Rank]


def col (a : Edge) (i : K) : E :=
  if i = a.1.2 then embed a.1 (entry a).X else
    if i = (next a.1).2 then embed a.1 (entry a).Y else e i

theorem col_one (a : Edge) : col a a.1.2 = embed a.1 (entry a).X :=
  ite_eq_left rfl

theorem col_two (a : Edge) : col a (next a.1).2 = embed a.1 (entry a).Y := by
  rw [col,ite_eq_right (different a.1).symm,ite_eq_left rfl]

theorem col_rest (a : Edge) {i : K} (h : i ≠ a.1.2) (h' : i ≠ (next a.1).2) :
    col a i = e i := by rw [col,ite_eq_right h,ite_eq_right h']

theorem frame (a : Edge) : Frame (entry a) := (data (key a)).frame

@[simp] theorem v_col (a : Edge) (i : K) : inner ℝ (velocity a) (col a i) = 0 := by
  obtain ⟨-,-,-,hx,hy,-⟩ := frame a
  by_cases h : i = a.1.2
  · rw [h,col_one,velocity,embed_inner,hx]
  by_cases h' : i = (next a.1).2
  · rw [h',col_two,velocity,embed_inner,hy]
  rw [col_rest a h h',velocity,real_inner_comm,passive _ _ h h']

theorem col_same (a : Edge) (i : K) : inner ℝ (col a i) (col a i) = 1 := by
  obtain ⟨-,hx,hy,-⟩ := frame a
  by_cases h : i = a.1.2
  · rw [h,col_one,embed_inner,hx]
  by_cases h' : i = (next a.1).2
  · rw [h',col_two,embed_inner,hy]
  rw [col_rest a h h',e_same]

theorem passive_col (a : Edge) {i j : K} (hi : i ≠ a.1.2) (hi' : i ≠ (next a.1).2)
    (he : i ≠ j) : inner ℝ (col a i) (col a j) = 0 := by
  rw [col_rest a hi hi',col]
  split
  · exact passive _ _ hi hi'
  split
  · exact passive _ _ hi hi'
  rw [e_e,ite_eq_right he]

theorem col_inner (a : Edge) (i j : K) :
    inner ℝ (col a i) (col a j) = if i = j then 1 else 0 := by
  by_cases he : i = j
  · rw [ite_eq_left he,he,col_same]
  rw [ite_eq_right he]
  have hp : inner ℝ (col a a.1.2) (col a (next a.1).2) = 0 := by
    rw [col_one,col_two,embed_inner]
    exact (frame a).2.2.2.2.2
  by_cases h : i = a.1.2
  · by_cases h' : j = (next a.1).2
    · rw [h,h']; exact hp
    rw [real_inner_comm]
    exact passive_col a (h ▸ (Ne.symm he)) h' (Ne.symm he)
  by_cases h' : i = (next a.1).2
  · by_cases hj : j = a.1.2
    · rw [h',hj,real_inner_comm]; exact hp
    rw [real_inner_comm]
    exact passive_col a hj (h' ▸ (Ne.symm he)) (Ne.symm he)
  exact passive_col a h h' he

def transverse (a : Edge) : (K → ℝ) →L[ℝ] E :=
  ∑ i : K, (ContinuousLinearMap.proj i).smulRight (col a i)

theorem transverse_apply (a : Edge) (u : K → ℝ) :
    transverse a u = ∑ i, u i • col a i := by
  simp only [transverse,sum_apply,ContinuousLinearMap.smulRight_apply,ContinuousLinearMap.proj_apply]

@[simp] theorem v_transverse (a : Edge) (u : K → ℝ) :
    inner ℝ (velocity a) (transverse a u) = 0 := by
  simp only [transverse_apply,inner_sum,inner_smul_right,v_col,mul_zero,Finset.sum_const_zero]

@[simp] theorem col_transverse (a : Edge) (u : K → ℝ) (i : K) :
    inner ℝ (col a i) (transverse a u) = u i := by
  simp [transverse_apply,inner_sum,inner_smul_right,col_inner,mul_ite]

theorem full_frame (a : Edge) (y : E) (hv : inner ℝ (velocity a) y = 0)
    (ht : ∀ u, inner ℝ (transverse a u) y = 0) : y = 0 := by
  let T : (ℝ × (K → ℝ)) →L[ℝ] E := (ContinuousLinearMap.fst ℝ ℝ (K → ℝ)).smulRight (velocity a)
    + (transverse a).comp (ContinuousLinearMap.snd ℝ ℝ (K → ℝ))
  have hd : Module.finrank ℝ (ℝ × (K → ℝ)) = Module.finrank ℝ E := by
    simp [E,V,Module.finrank_prod,K,add_comm]
  have hi : T.IsInvertible := by
    apply Caps.invertible _ hd
    rintro ⟨t,u⟩ he
    change t • velocity a + transverse a u = 0 at he
    have hh := congrArg (fun z => inner ℝ (velocity a) z) he
    simp only [inner_add_right,inner_smul_right,real_inner_self_eq_norm_sq,v_unit,one_pow,
      v_transverse,inner_zero_right,mul_one,add_zero] at hh
    subst t
    rw [zero_smul,zero_add] at he
    have hu : u = 0 := funext fun i => by rw [← col_transverse a u i,he,inner_zero_right]; rfl
    exact Prod.ext rfl hu
  have he := (hi.inverse_apply_eq (y := y)).mp rfl
  have he' : y = (T.inverse y).1 • velocity a + transverse a (T.inverse y).2 := he
  have hz : inner ℝ y y = 0 := by
    conv_lhs => lhs; rw [he']
    rw [inner_add_left,real_inner_smul_left,hv,ht,mul_zero,add_zero]
  exact inner_self_eq_zero.mp hz

end Blocks
end MinkowskiBilliard
