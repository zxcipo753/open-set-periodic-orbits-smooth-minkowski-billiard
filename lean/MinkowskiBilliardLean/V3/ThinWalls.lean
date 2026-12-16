module

public import MinkowskiBilliardLean.V3.ThinModel

/-! Strong convexity margins for the quadratic contact germs. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff RealInnerProductSpace
namespace MinkowskiBilliard.V3.Triangle.Isosceles



def left (u : E) := X u + 1/2
def right (u : E) := X u - 1/2
def normal (s i : ℝ) (u : E) := left u + (i * Y u + s) / (1-s)
def side (s i : ℝ) (u : E) :=
  (-2) * normal s i u + 1 * (left u)^2 + (1/4:ℝ) * (normal s i u)^2
def tip (s : ℝ) (u : E) :=
  1 * right u + p s * (Y u)^2 + (1/4:ℝ) * (right u)^2

def Aff (L : E → ℝ) : Prop := ∀ x y : E, ∀ r t : ℝ, r+t=1 →
  L (r • x + t • y) = r*L x + t*L y

theorem affX : Aff X := by
  intro x y r t _
  rw [map_add,map_smul,map_smul];rfl

theorem affY : Aff Y := by
  intro x y r t _
  rw [map_add,map_smul,map_smul];rfl

theorem affLeft : Aff left := by
  intro x y r t h
  rw [left,left,left,affX x y r t h];linarith

theorem affRight : Aff right := by
  intro x y r t h
  rw [right,right,right,affX x y r t h];linarith

theorem affNormal (s i : ℝ) : Aff (normal s i) := by
  intro x y r t h
  rw [normal,normal,normal,affLeft x y r t h,affY x y r t h]
  simp only [div_eq_mul_inv]
  linear_combination (-s*(1-s)⁻¹) * h

def adjust (M : ℝ) (g : E → ℝ) (u : E) := M * g u - ‖u‖^2 + 11

theorem gap {r t : ℝ} (h : r+t=1) (u v : ℝ) :
    (r*u+t*v)^2 = r*u^2+t*v^2-r*t*(u-v)^2 := by
  linear_combination (r*u^2+t*v^2) * h

theorem adjusted {L N : E → ℝ} {m n M : ℝ} (hL : Aff L) (hN : Aff N)
    (h : ∀ x y, (X x-X y)^2 + (Y x-Y y)^2 ≤ M * (n*(L x-L y)^2 + 1/4*(N x-N y)^2)) :
    ConvexOn ℝ univ (adjust M (fun x => m*N x + n*(L x)^2 + 1/4*(N x)^2)) := by
  refine ⟨convex_univ,?_⟩
  intro x _ y _ r t hr ht he
  simp only [adjust,norm_sq,smul_eq_mul,affX x y r t he,affY x y r t he,hL x y r t he,
    hN x y r t he,gap he]
  linarith only [mul_le_mul_of_nonneg_left (h x y) (mul_nonneg hr ht),he]

theorem bound {a b s i : ℝ} (hs : Small s) (hi : i^2 = 1) :
    a^2 + b^2 ≤ 8 * (a^2 + 1/4*(a + i*b/(1-s))^2) := by
  have ht : b^2 ≤ (i*b/(1-s))^2 := by
    rw [div_pow,mul_pow,hi,one_mul,le_div_iff₀ (pow_pos hs.sp 2)]
    exact mul_le_of_le_one_right (sq_nonneg _) (by nlinarith [hs.1,hs.2])
  linarith [sq_nonneg (2*a+i*b/(1-s)),sq_nonneg a]

theorem side_convex {s i M : ℝ} (hs : Small s) (hi : i^2 = 1) (hm : 8 ≤ M) :
    ConvexOn ℝ univ (adjust M (side s i)) := by
  apply adjusted affLeft (affNormal s i)
  intro x y
  rw [show normal s i x - normal s i y = X x - X y + i*(Y x-Y y)/(1-s) by
    unfold normal left; ring,show left x - left y = X x - X y by unfold left;ring,one_mul]
  exact (bound hs hi).trans (mul_le_mul_of_nonneg_right hm (by positivity))

theorem tip_convex {s M : ℝ} (hs : Small s) (hm : 8 ≤ M) :
    ConvexOn ℝ univ (adjust M (tip s)) := by
  apply adjusted affY affRight
  intro x y
  rw [show right x-right y = X x-X y by unfold right;ring]
  have hp := hs.pp.1
  have : 0 < p s := by linarith
  apply le_trans _ (mul_le_mul_of_nonneg_right hm (by positivity))
  linarith [mul_le_mul_of_nonneg_right hp.le (sq_nonneg (Y x-Y y)),sq_nonneg (X x-X y),
    sq_nonneg (Y x-Y y)]

end MinkowskiBilliard.V3.Triangle.Isosceles
