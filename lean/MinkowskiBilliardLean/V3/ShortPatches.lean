module

public import MinkowskiBilliardLean.V3.ShortGeometry
public import MinkowskiBilliardLean.QuarticJet

/-! Orthonormal frames, immersion and normal curvature of the quartic dual patches. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff
namespace MinkowskiBilliard.V3.Poly

open Blocks (Rank K J Node E next m_ge mpos active active_self active_next active_other
  different axis e embed Triple Row Frame passive embed_inner e_same e_e quartic covector_jet)
open Blocks.Rank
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


abbrev Tuple := K → ℝ
abbrev Param := J → ℝ

def norm2 (u : Tuple) := ∑ i, (u i)^2
def cubic (b : Node) (u : Tuple) := ∑ i, (if active b i then (-4/3:ℝ) else 0)*(u i)^3
def fourth (b : Node) (u : Tuple) := ∑ i, (sign (active b i)/3)*(u i)^4
def weight (b : Node) (u : Tuple) := cubic b u + fourth b u

def vector (a : Edge) (u : Tuple) : E :=
  velocity a + (2:ℝ) • transverse a u + (norm2 u/2) • acc a + weight a.1 u • corr a

def patch (a : Edge) (u : Tuple) : E →L[ℝ] ℝ := innerSL ℝ (vector a u)

theorem patch_smooth (a : Edge) : ContDiff ℝ ∞ (patch a) := by
  have ht : ContDiff ℝ ∞ (transverse a) := (transverse a).contDiff
  have hs : ContDiff ℝ ∞ norm2 := by unfold norm2; fun_prop
  have hg : ContDiff ℝ ∞ (weight a.1) := by unfold weight cubic fourth; fun_prop
  have hv : ContDiff ℝ ∞ (vector a) := by unfold vector; fun_prop
  exact (innerSL ℝ (E := E)).contDiff.comp hv

theorem norm2_pos {u : Tuple} (hu : u ≠ 0) : 0 < norm2 u := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hu
  exact Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨i,Finset.mem_univ _,sq_pos_of_ne_zero hi⟩

theorem norm2_scale (t : ℝ) (u : Tuple) : norm2 (t • u) = t^2 * norm2 u := by
  simp only [norm2,Finset.mul_sum,Pi.smul_apply,smul_eq_mul,mul_pow]

theorem weight_scale (b : Node) (t : ℝ) (u : Tuple) :
    weight b (t • u) = t^3*cubic b u + t^4*fourth b u := by
  simp only [weight,cubic,fourth,Finset.mul_sum,Pi.smul_apply,smul_eq_mul,mul_pow]
  congr 1 <;> apply Finset.sum_congr rfl <;> intros <;> ring

theorem patch_line (a : Edge) (u : Tuple) (y : E) (t : ℝ) :
    patch a (t • u) y = quartic (inner ℝ (velocity a) y) (2 * inner ℝ (transverse a u) y)
      ((norm2 u/2) * inner ℝ (acc a) y) (cubic a.1 u * inner ℝ (corr a) y)
      (fourth a.1 u * inner ℝ (corr a) y) t := by
  simp only [patch,innerSL_apply_apply,vector,map_smul,norm2_scale,weight_scale,inner_add_left,
    real_inner_smul_left,quartic]
  ring

theorem patch_first (a : Edge) (u : Tuple) (y : E) :
    fderiv ℝ (patch a) 0 u y = 2 * inner ℝ (transverse a u) y :=
  (covector_jet (patch_smooth a) (patch_line a u y)).1

theorem patch_second (a : Edge) (u : Tuple) :
    fderiv ℝ (fderiv ℝ (patch a)) 0 u u (velocity a) =
      norm2 u * inner ℝ (acc a) (velocity a) := by
  rw [(covector_jet (patch_smooth a) (patch_line a u (velocity a))).2]
  ring

theorem patch_dual (a : Edge) : Caps.Dual (velocity a) (patch a) := by
  refine ⟨by simp [Tuple,K],v_unit a,Eventually.of_forall fun _ => (patch_smooth a).contDiffAt,
    ?_,?_,?_,?_⟩
  · simp [patch,vector,norm2,weight,cubic,fourth,Shear.height]
  · intro u
    rw [patch_first,real_inner_comm,v_transverse,mul_zero]
  · intro y hy ht
    apply full_frame a y hy
    intro u
    have hh := ht u
    rw [patch_first] at hh
    exact (mul_eq_zero.mp hh).resolve_left two_ne_zero
  · intro u hu
    rw [patch_second]
    exact mul_neg_of_pos_of_neg (norm2_pos hu) (radial a)

end MinkowskiBilliard.V3.Poly
