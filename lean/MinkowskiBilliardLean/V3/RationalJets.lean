module

public import MinkowskiBilliardLean.V3.ExistenceSpec
public import MinkowskiBilliardLean.RationalArithmetic

/-! A coefficient calculus for polynomials in the four switch parameters. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
namespace MinkowskiBilliard.V3

namespace InField
variable {x y : ℝ}

theorem rat (x : ℚ) : InField x := ⟨x,0,by simp⟩
theorem zero : InField 0 := ⟨0,0,by simp⟩
theorem one : InField 1 := ⟨1,0,by simp⟩
theorem frac (r : Blocks.Frac) : InField r.coe :=
  ⟨r.z / (r.den : ℚ),0,by simp [Blocks.Frac.coe]⟩

theorem add (hx : InField x) (hy : InField y) : InField (x+y) := by
  obtain ⟨a,b,rfl⟩ := hx
  obtain ⟨c,d,rfl⟩ := hy
  exact ⟨a+c,b+d,by push_cast; ring⟩

theorem mul (hx : InField x) (hy : InField y) : InField (x*y) := by
  obtain ⟨a,b,rfl⟩ := hx
  obtain ⟨c,d,rfl⟩ := hy
  refine ⟨a*c+2*b*d,a*d+b*c,?_⟩
  push_cast
  linear_combination (b:ℝ)*d*Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)

theorem sum {α : Type} (s : Finset α) {f : α → ℝ} (h : ∀ a, InField (f a)) :
    InField (∑ a ∈ s, f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero
  | @insert a s ha ih => rw [Finset.sum_insert ha]; exact (h a).add ih

end InField

namespace Quartic
variable {p q : (Four → ℝ) → ℝ}

theorem const {c : ℝ} (hc : InField c) : Quartic (fun _ => c) :=
  ⟨c,0,hc,fun _ _ => InField.zero,by simp⟩

theorem monomial (i : Four) (k : Fin 4) :
    Quartic (fun x => (x i)^(k.val+1)) := by
  refine ⟨0,fun j l => if i = j then (if k = l then 1 else 0) else 0,InField.zero,?_,?_⟩
  · intro j l
    dsimp only
    split_ifs <;> first | exact InField.one | exact InField.zero
  intro x
  simp [ite_mul]

theorem coord (i : Four) : Quartic (fun x => x i) := by
  simpa using monomial i 0

theorem add (hp : Quartic p) (hq : Quartic q) : Quartic (fun x => p x + q x) := by
  obtain ⟨c,A,hc,hA,hp⟩ := hp
  obtain ⟨d,B,hd,hB,hq⟩ := hq
  refine ⟨c+d,fun j l => A j l + B j l,hc.add hd,fun j l => (hA j l).add (hB j l),?_⟩
  intro x
  simp only [hp,hq,add_mul,Finset.sum_add_distrib]
  ring

theorem mul {c : ℝ} (hp : Quartic p) (hc : InField c) : Quartic (fun x => p x * c) := by
  obtain ⟨b,A,hb,hA,hp⟩ := hp
  refine ⟨b*c,fun j l => A j l*c,hb.mul hc,fun j l => (hA j l).mul hc,?_⟩
  intro x
  dsimp only
  rw [hp,add_mul,Finset.sum_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => mul_right_comm _ _ _

theorem scale {c : ℝ} (hc : InField c) (hp : Quartic p) : Quartic (fun x => c * p x) := by
  simpa only [mul_comm c] using hp.mul hc

theorem sum {α : Type} (s : Finset α) {f : α → (Four → ℝ) → ℝ}
    (h : ∀ a, Quartic (f a)) : Quartic (fun x => ∑ a ∈ s, f a x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const InField.zero
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a).add ih

end Quartic
end MinkowskiBilliard.V3
