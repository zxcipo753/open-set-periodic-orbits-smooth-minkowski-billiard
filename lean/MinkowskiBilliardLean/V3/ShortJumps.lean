module

public import MinkowskiBilliardLean.V3.ShortPatches

/-! The reflection law along the two sweeps, including the passive coordinates. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff
namespace MinkowskiBilliard.V3.Poly

open Blocks (Rank K J Node E next m_ge mpos active active_self active_next active_other
  different axis e embed Triple Row Turn embed_diff embed_scale embed_plus axis_e axis_axis e_axis e_same step_end)
open Blocks.Rank
variable [rk : Rank]

def tuple (b : Node) (x : Param) : Tuple := fun i => x (i,active b i)
def mom (a : Edge) (x : Param) := vector a (tuple a.1 x)
def jump (a : Edge) (x : Param) := mom (step.symm a) x - mom a x
def wallNormal (a : Edge) := velocity (step.symm a) - velocity a

theorem pull_apply (a : Edge) (x : Param) : Assembly.pull label patch a x = innerSL ℝ (mom a x) := rfl

theorem jump_apply (a : Edge) (x : Param) :
    Assembly.pull label patch (step.symm a) x - Assembly.pull label patch a x =
    innerSL ℝ (jump a x) := by rw [pull_apply,pull_apply,jump,map_sub]

theorem mom_zero (a : Edge) : mom a 0 = velocity a := by
  have ht : tuple a.1 0 = 0 := rfl
  simp [mom,ht,vector,norm2,weight,cubic,fourth]

theorem zero_jump (a : Edge) : jump a 0 = wallNormal a := by
  rw [jump,mom_zero,mom_zero]; rfl

theorem next_ne (a : Edge) : step a ≠ a := by
  intro e
  have hh : point (step a) - point a ≠ 0 := by
    rw [chord]
    exact smul_ne_zero (data (key a)).pos.ne' (norm_ne_zero_iff.mp ((v_unit a).trans_ne one_ne_zero))
  apply hh
  rw [e,sub_self]

theorem crossing (a : Edge) :
    inner ℝ (wallNormal a) (velocity a) < 0 ∧
    0 < inner ℝ (wallNormal (step a)) (velocity a) := by
  have hc (i j : Edge) (h : i ≠ j) : inner ℝ (velocity i) (velocity j) < 1 := by
    have hn : velocity i ≠ velocity j := fun he => axes.2 i j h
      (Submodule.mem_span_singleton.mpr ⟨1,by rw [one_smul,he]⟩)
    have ht := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hn))
    rw [norm_sub_sq_real,v_unit,v_unit] at ht
    linarith
  have hp : step.symm a ≠ a := by
    intro he
    exact next_ne a ((congrArg step he.symm).trans (step.apply_symm_apply a))
  rw [wallNormal,wallNormal,Equiv.symm_apply_apply,inner_sub_left,inner_sub_left,
    real_inner_self_eq_norm_sq,v_unit,one_pow]
  exact ⟨sub_neg.mpr (hc _ _ hp),sub_pos.mpr (hc _ _ (next_ne a))⟩

variable {a b : Edge}

theorem col_difference (he : b.1 = a.1) (ht : Turn (entry a) (entry b)) (i : K) :
    ∃ t : ℝ, col b i - col a i = t • (velocity b - velocity a) := by
  by_cases hi : i = a.1.2
  · have hi' : i = b.1.2 := by rw [he]; exact hi
    obtain ⟨t,h⟩ := ht.colX
    refine ⟨t,?_⟩
    rw [show col b i = _ from hi'.symm ▸ col_one b,hi,col_one,velocity,velocity,he,
      ← embed_diff,← embed_diff,h,embed_scale]
  by_cases hj : i = (next a.1).2
  · have hj' : i = (next b.1).2 := by rw [he]; exact hj
    obtain ⟨t,h⟩ := ht.colY
    refine ⟨t,?_⟩
    rw [show col b i = _ from hj'.symm ▸ col_two b,hj,col_two,velocity,velocity,he,
      ← embed_diff,← embed_diff,h,embed_scale]
  exact ⟨0,by rw [col_rest b (by rwa [he]) (by rwa [he]),col_rest a hi hj,sub_self,zero_smul]⟩

theorem flat_difference (he : b.1 = a.1) (ht : Turn (entry a) (entry b)) (x : Param) :
    ∃ t : ℝ, mom a x - mom b x = t • (velocity a - velocity b) := by
  obtain ⟨d,hd⟩ := ht.colD
  obtain ⟨c,hc⟩ := ht.colE
  have hD : acc b - acc a = d • (velocity b - velocity a) := by
    rw [acc,acc,velocity,velocity,he,← embed_diff,← embed_diff,hd,embed_scale]
  have hE : corr b - corr a = c • (velocity b - velocity a) := by
    rw [corr,corr,velocity,velocity,he,← embed_diff,← embed_diff,hc,embed_scale]
  choose t ht' using col_difference he ht
  let u := tuple a.1 x
  let z := ∑ i, u i*t i
  have hT : transverse b u - transverse a u = z • (velocity b - velocity a) := by
    rw [transverse_apply,transverse_apply,← Finset.sum_sub_distrib,show z = ∑ i, u i*t i from rfl,Finset.sum_smul]
    apply Finset.sum_congr rfl
    intro i _
    rw [← smul_sub,ht',smul_smul]
  refine ⟨1+2*z+(norm2 u/2)*d+weight a.1 u*c,?_⟩
  rw [mom,mom,he,vector,vector,he,← show u = tuple a.1 x from rfl,eq_add_of_sub_eq hT,eq_add_of_sub_eq hD,eq_add_of_sub_eq hE]
  module

theorem flat_jump (a : Edge) (ha : a.2.val ≠ 0) (x : Param) :
    ∃ t : ℝ, jump a x = t • wallNormal a := by
  let b := step.symm a
  have he : step b = a := step.apply_symm_apply a
  have hi : b.2.val+1 < countEdge b.1 := by
    by_contra h
    have hb : b.2.val < countEdge b.1 := b.2.isLt
    have e : step b = start (next b.1) := step_end edge_pos next b (le_antisymm hb (le_of_not_gt h))
    exact ha (congrArg (fun a : Edge => a.2.val) (he.symm.trans e))
  obtain ⟨hb,ht⟩ := row_step b hi
  rw [he] at hb ht
  exact flat_difference hb ht x


def vin (b : Node) := C b.1 • axis + (-S b.1) • e b.2
def vout (b : Node) := S b.1 • axis + C b.1 • e b.2
def N (b : Node) := vin b - vout b
def T (b : Node) := (-sign b.1) • (vin b + vout b)

theorem orthogonal (b : Node) :
    inner ℝ (vin b) (vin b) = 1 ∧ inner ℝ (vout b) (vout b) = 1 ∧
    inner ℝ (vin b) (vout b) = 0 ∧ inner ℝ (vout b) (vin b) = 0 := by
  simp only [vin,vout,inner_add_left,inner_add_right,real_inner_smul_left,inner_smul_right,
    axis_e,axis_axis,e_axis,e_same]
  constructor
  · linear_combination CS b.1
  constructor
  · linear_combination CS b.1
  constructor <;> ring

theorem planes (b : Node) : inner ℝ (N b) (N b) = 2 ∧ inner ℝ (T b) (T b) = 2 ∧
    inner ℝ (N b) (T b) = 0 ∧ inner ℝ (T b) (N b) = 0 := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := orthogonal b
  simp only [N,T,inner_sub_left,inner_sub_right,inner_add_left,inner_add_right,
    real_inner_smul_left,inner_smul_right,h₁,h₂,h₃,h₄]
  cases hs : b.1 <;> norm_num [sign]

theorem at_start (b : Node) :
    velocity (start b) = vout b ∧ acc (start b) = (-2:ℝ) • (vin b + vout b) ∧
    corr (start b) = 0 ∧ col (start b) b.2 = sign b.1 • vin b ∧
    ∀ i : K, i ≠ b.2 → col (start b) i = e i := by
  obtain ⟨-,hv,hx,hy,hd,he⟩ := initial_frame b.1 (next b).1
  have h : entry (start b) = row b.1 (next b).1 0 := rfl
  have hc := col_one (start b)
  have hc' := col_two (start b)
  rw [h,hx,embed_scale] at hc
  rw [h,hy] at hc'
  have hs : (start b).1 = b := rfl
  rw [hs] at hc hc'
  rw [velocity,acc,corr,h,hv,hd,he,hs,embed_scale,embed_plus,hc]
  simp only [embed,vin,vout,zero_smul,one_smul,zero_add,add_zero] at hc' ⊢
  refine ⟨trivial,trivial,trivial,trivial,?_⟩
  intro i hi
  by_cases hj : i = (next b).2
  · rwa [hj]
  exact col_rest _ hi hj

theorem at_finish (b : Node) :
    velocity (finish b) = vin (next b) ∧
    acc (finish b) = (-2:ℝ) • (vin (next b) + vout (next b)) ∧
    corr (finish b) = 0 ∧ col (finish b) (next b).2 = -vout (next b) ∧
    ∀ i : K, i ≠ (next b).2 → col (finish b) i = e i := by
  have hl : (finish b).2.val+1 = countEdge b := Nat.sub_add_cancel (edge_pos b)
  obtain ⟨-,hv,hx,hy,hd,he⟩ := final_frame b.1 (next b).1 _ hl
  have h : entry (finish b) = row b.1 (next b).1 (finish b).2.val := rfl
  have hc := col_two (finish b)
  have hc' := col_one (finish b)
  rw [h,hy,embed_scale,neg_one_smul] at hc
  rw [h,hx] at hc'
  have hs : (finish b).1 = b := rfl
  rw [hs] at hc hc'
  rw [velocity,acc,corr,h,hv,hd,he,hs,embed_scale,embed_plus,hc]
  simp only [embed,vin,vout,zero_smul,one_smul,zero_add,add_zero] at hc' ⊢
  refine ⟨trivial,trivial,trivial,trivial,?_⟩
  intro i hi
  by_cases hj : i = b.2
  · rwa [hj]
  exact col_rest _ hj hi


def rate (b : Node) (x : Param) := x (b.2,true) + sign b.1*x (b.2,false)
def amp (b : Node) (x : Param) := 1 + x (b.2,true) - sign b.1*x (b.2,false)

theorem scalar_change (b : Node) (x : Param) :
    norm2 (tuple b x) - norm2 (tuple (next b) x) =
      x ((next b).2,!(next b).1)^2 - x ((next b).2,(next b).1)^2 := by
  rw [norm2,norm2,← Finset.sum_sub_distrib,Fintype.sum_eq_single (next b).2]
  · simp only [tuple,active_self,active_next]
  intro i hi
  simp only [tuple,active_other b i hi,sub_self]

theorem column_change (b : Node) (x : Param) :
    transverse (finish b) (tuple b x) - transverse (start (next b)) (tuple (next b) x) =
      x ((next b).2,!(next b).1) • (-vout (next b)) -
      x ((next b).2,(next b).1) • (sign (next b).1 • vin (next b)) := by
  obtain ⟨-,-,-,ho,hp⟩ := at_start (next b)
  obtain ⟨-,-,-,hi,hq⟩ := at_finish b
  rw [transverse_apply,transverse_apply,← Finset.sum_sub_distrib,Fintype.sum_eq_single (next b).2]
  · simp only [tuple,active_self,active_next,ho,hi]
  intro i hj
  simp only [tuple,active_other b i hj,hp i hj,hq i hj,sub_self]

theorem jump_algebra (s : Bool) (x : Bool → ℝ) (A B U W : E) (p q : ℝ)
    (hp : p - q = x (!s)^2 - x s^2)
    (hu : U - W = x (!s) • (-B) - x s • (sign s • A)) :
    (A + (2:ℝ) • U + (p/2) • ((-2:ℝ) • (A+B))) -
    (B + (2:ℝ) • W + (q/2) • ((-2:ℝ) • (A+B))) =
    (1+x true-sign s*x false) • (A-B+(x true+sign s*x false) • ((-sign s) • (A+B))) := by
  rw [eq_add_of_sub_eq hp,eq_add_of_sub_eq hu]
  cases s <;> simp only [Bool.not_true,Bool.not_false,sign,Bool.false_eq_true,↓reduceIte] <;> module

theorem jump_start (b : Node) (x : Param) :
    jump (start b) x = amp b x • (N b + rate b x • T b) := by
  obtain ⟨a,rfl⟩ := next.surjective b
  obtain ⟨ho,hd,he,-⟩ := at_start (next a)
  obtain ⟨hi,hd',he',-⟩ := at_finish a
  have hh : step.symm (start (next a)) = finish a := by rw [←step_finish,Equiv.symm_apply_apply]
  rw [jump,hh,mom,mom,vector,vector,ho,hd,he,hi,hd',he',smul_zero,smul_zero,add_zero,add_zero]
  exact jump_algebra (next a).1 (fun s => x ((next a).2,s)) _ _ _ _ _ _
    (scalar_change a x) (column_change a x)

theorem wall_start (b : Node) : wallNormal (start b) = N b := by
  rw [← zero_jump,jump_start]
  simp [amp,rate]

end MinkowskiBilliard.V3.Poly
