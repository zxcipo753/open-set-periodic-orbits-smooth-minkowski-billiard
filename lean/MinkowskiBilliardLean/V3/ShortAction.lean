module

public import MinkowskiBilliardLean.V3.ShortJumps

/-! Constancy of the action. Reference lengths vary from one block to another. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff
namespace MinkowskiBilliard.V3.Poly

open Blocks (Rank K J Node E next m_ge mpos active active_self active_next active_other
  different axis e embed Triple Row embed_inner)
open Blocks.Rank
variable [rk : Rank]

def cost (s : Bool) (t : ℝ) := t^2 - (if s then (-4/3:ℝ) else 0)*t^3 - sign s / 3*t^4
def pairCost (x : Param) (i : K) := cost false (x (i,false)) + cost true (x (i,true))
def blockCost (x : Param) (b : Node) := ∑ i, cost (active b i) (tuple b x i)

theorem sum_cost (b : Node) (x : Param) :
    blockCost x b = norm2 (tuple b x) - weight b (tuple b x) := by
  simp only [blockCost,cost,norm2,weight,cubic,fourth,Finset.sum_sub_distrib]
  ring

theorem complementary (i : K) (x : Param) :
    blockCost x ⟨true,i⟩ + blockCost x ⟨false,i⟩ = ∑ j, pairCost x j := by
  rw [blockCost,blockCost,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : j.val ≤ i.val <;> simp [tuple,active,h,pairCost,add_comm]

def baseAction (x : Param) (a : Edge) :=
  Assembly.pull label patch a x (point (step a) - point a)

theorem base_flight (x : Param) (a : Edge) :
    baseAction x a = (entry a).L +
      ((entry a).L*(entry a).D.dot (entry a).v)*(norm2 (tuple a.1 x)/2) +
      ((entry a).L*(entry a).E.dot (entry a).v)*weight a.1 (tuple a.1 x) := by
  rw [baseAction,chord,pull_apply,innerSL_apply_apply,mom,vector,inner_smul_right]
  simp only [inner_add_left,real_inner_smul_left,real_inner_self_eq_norm_sq,v_unit]
  rw [real_inner_comm (velocity a) (transverse a (tuple a.1 x)),v_transverse,acc,corr,velocity,embed_inner,embed_inner]
  ring

def baseLength (b : Node) := ∑ k : Fin (countEdge b), (entry ⟨b,k⟩).L

theorem base_block (x : Param) (b : Node) :
    ∑ k : Fin (countEdge b), baseAction x ⟨b,k⟩ = baseLength b - blockCost x b := by
  obtain ⟨hd,he⟩ := totals b.1 (next b).1
  simp only [base_flight,baseLength,entry,rowK,key,Finset.sum_add_distrib,← Finset.sum_mul]
  unfold countEdge
  rw [hd,he,sum_cost]
  ring

theorem base_total (x : Param) :
    action step (fun i => Assembly.pull label patch i x) point =
      (∑ b, baseLength b) - (m:ℝ)*(∑ j, pairCost x j) := by
  change (∑ a : Edge, baseAction x a) = _
  rw [Fintype.sum_sigma]
  simp only [base_block,Finset.sum_sub_distrib]
  congr 1
  rw [Fintype.sum_sigma,Fintype.sum_bool,← Finset.sum_add_distrib]
  simp only [complementary,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]

def arg (r : ℝ) := (1+r)^2-1
def height (r : ℝ) := r^2+2*r^3/3
def shift (b : Node) (r : ℝ) := ((m:ℝ)/4) • (arg r • T b - height r • N b)
def place (a : Edge) (x : Param) :=
  point a + if a.2.val = 0 then shift a.1 (rate a.1 x) else 0

theorem shift_projections (b : Node) (r : ℝ) :
    inner ℝ (N b) (shift b r) = -(m:ℝ)/2*height r ∧
    inner ℝ (T b) (shift b r) = (m:ℝ)/2*arg r := by
  obtain ⟨hn,ht,hnt,htn⟩ := planes b
  simp only [shift,inner_sub_right,inner_smul_right,hn,ht,hnt,htn]
  constructor <;> ring

theorem rate_smooth (b : Node) : ContDiff ℝ ∞ (rate b) := by unfold rate; fun_prop

theorem place_smooth (a : Edge) : ContDiff ℝ ∞ (place a) := by
  have hr := rate_smooth a.1
  unfold place
  by_cases h : a.2.val = 0 <;> simp only [h,↓reduceIte,shift,arg,height] <;> fun_prop

@[simp] theorem place_zero (a : Edge) : place a 0 = point a := by
  simp [place,rate,shift,arg,height]

theorem place_start (b : Node) (x : Param) : place (start b) x = point (start b) + shift b (rate b x) :=
  congrArg (point (start b) + ·) (ite_eq_left (show (start b).2.val = 0 from rfl))

theorem place_flat (a : Edge) (h : a.2.val ≠ 0) (x : Param) : place a x = point a := by
  rw [place,ite_eq_right h,add_zero]

def gain (x : Param) (a : Edge) :=
  (Assembly.pull label patch (step.symm a) x - Assembly.pull label patch a x) (place a x - point a)

theorem gain_first (x : Param) (b : Node) :
    gain x (start b) = amp b x * ((m:ℝ)/6) * (3*rate b x^2+rate b x^3) := by
  rw [gain,jump_apply,innerSL_apply_apply,place_start,add_sub_cancel_left,jump_start,
    real_inner_smul_left,inner_add_left,real_inner_smul_left,(shift_projections _ _).1,
    (shift_projections _ _).2,arg,height]
  ring

theorem gain_block (x : Param) (b : Node) :
    ∑ k : Fin (countEdge b), gain x ⟨b,k⟩ = gain x (start b) := by
  rw [Fintype.sum_eq_single (⟨0,edge_pos b⟩ : Fin (countEdge b))]
  · rfl
  intro k hk
  have hn : (⟨b,k⟩ : Edge).2.val ≠ 0 := fun he => hk (Fin.ext he)
  rw [gain,place_flat _ hn,sub_self,map_zero]

theorem gain_pair (x : Param) (i : K) :
    gain x (start ⟨true,i⟩) + gain x (start ⟨false,i⟩) = (m:ℝ) * pairCost x i := by
  simp only [gain_first,amp,rate,pairCost,cost,sign,Bool.false_eq_true,↓reduceIte]
  ring

theorem gain_total (x : Param) : (∑ a, gain x a) = (m:ℝ)*(∑ i, pairCost x i) := by
  rw [Fintype.sum_sigma]
  simp only [gain_block]
  rw [Fintype.sum_sigma,Fintype.sum_bool,← Finset.sum_add_distrib,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => gain_pair x i

theorem constant (x : Param) :
    action step (fun a => Assembly.pull label patch a x) (fun a => place a x) = ∑ b, baseLength b := by
  rw [action_shift _ _ point,base_total]
  change (∑ b, baseLength b) - _ + (∑ a, gain x a) = _
  rw [gain_total,sub_add_cancel]


def two (b : Node) : E →ₗ[ℝ] ℝ × ℝ :=
  (innerSL ℝ (N b)).toLinearMap.prod (innerSL ℝ (T b)).toLinearMap
def one (a : Edge) : E →ₗ[ℝ] ℝ := (innerSL ℝ (wallNormal a)).toLinearMap
def free (a : Edge) := if a.2.val = 0 then LinearMap.ker (two a.1) else LinearMap.ker (one a)

theorem two_surj (b : Node) : Surjective (two b) := by
  rintro ⟨r,s⟩
  obtain ⟨hn,ht,hnt,htn⟩ := planes b
  refine ⟨(r/2) • N b + (s/2) • T b,Prod.ext ?_ ?_⟩ <;>
    simp only [two,LinearMap.prod_apply,Function.prod,ContinuousLinearMap.coe_coe,innerSL_apply_apply,
      inner_add_right,inner_smul_right,hn,ht,hnt,htn] <;> ring

theorem one_surj (a : Edge) : Surjective (one a) := by
  intro t
  have hh : one a (velocity a) ≠ 0 := (crossing a).1.ne
  refine ⟨(t / one a (velocity a)) • velocity a,?_⟩
  rw [map_smul,smul_eq_mul,div_mul_cancel₀ _ hh]

theorem free_start (b : Node) {z : E} (hz : z ∈ free (start b)) :
    inner ℝ (N b) z = 0 ∧ inner ℝ (T b) z = 0 := by
  rw [free,ite_eq_left (show (start b).2.val = 0 from rfl),LinearMap.mem_ker] at hz
  exact ⟨congrArg Prod.fst hz,congrArg Prod.snd hz⟩

theorem free_flat (a : Edge) (h : a.2.val ≠ 0) {z : E} (hz : z ∈ free a) :
    inner ℝ (wallNormal a) z = 0 := by
  rw [free,ite_eq_right h] at hz
  exact LinearMap.mem_ker.mp hz

def defect (a : Edge) : ℕ := if a.2.val = 0 then 1 else 0

theorem free_rank (a : Edge) : Module.finrank ℝ (free a) + defect a = m := by
  by_cases h : a.2.val = 0
  · have hh := (two a.1).finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr (two_surj _),finrank_top,Module.finrank_prod,
      Module.finrank_self,show Module.finrank ℝ E = m+1 from finrank_euclideanSpace_fin] at hh
    rw [free,defect,ite_eq_left h,ite_eq_left h]
    omega
  have hh := (one a).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (one_surj _),finrank_top,Module.finrank_self,
    show Module.finrank ℝ E = m+1 from finrank_euclideanSpace_fin] at hh
  rw [free,defect,ite_eq_right h,ite_eq_right h]
  omega

theorem sum_defect : ∑ a, defect a = Fintype.card J := by
  have hh (b : Node) : ∑ k : Fin (countEdge b), defect ⟨b,k⟩ = 1 := by
    rw [Fintype.sum_eq_single (⟨0,edge_pos b⟩ : Fin (countEdge b))]
    · exact ite_eq_left rfl
    intro k hk
    exact ite_eq_right (fun he => hk (Fin.ext he))
  rw [Fintype.sum_sigma]
  simp [hh,Node,Blocks.Pieces,J,K,Fintype.card_sigma,mul_comm]

theorem dimension : (∑ a, Module.finrank ℝ (free a)) + Fintype.card J =
    Fintype.card Edge * Fintype.card K := by
  rw [← sum_defect,← Finset.sum_add_distrib]
  simp [free_rank,K]

end MinkowskiBilliard.V3.Poly
