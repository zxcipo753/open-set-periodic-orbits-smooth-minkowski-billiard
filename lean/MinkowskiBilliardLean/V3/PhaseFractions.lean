module

public import MinkowskiBilliardLean.V3.CommonQuadrics

/-! Rational expressions in either a position–momentum pair or an
intermediate pair, with nonvanishing denominators on the specified set. -/

@[expose] public section
noncomputable section
open Set Function
open scoped RealInnerProductSpace
namespace MinkowskiBilliard.V3.Chord

variable {d : ℕ} {U : Set (State d)} {S T : State d → State d}
    {f g : State d → ℝ} {X Y : State d → V d}

def Scalar (U : Set (State d)) (S : State d → State d) (f : State d → ℝ) : Prop :=
  ∃ p q : MvPolynomial (Vars d) ℝ, ∀ s ∈ U,
    MvPolynomial.eval (coord (S s)) q ≠ 0 ∧
    f s = MvPolynomial.eval (coord (S s)) p / MvPolynomial.eval (coord (S s)) q

def Vector (U : Set (State d)) (S : State d → State d) (X : State d → V d) : Prop :=
  ∀ i, Scalar U S (fun s => X s i)

def Pair (U : Set (State d)) (S T : State d → State d) : Prop :=
  ∀ i, Scalar U S (fun s => coord (T s) i)

namespace Scalar

theorem congr (h : Scalar U S f) (he : EqOn f g U) : Scalar U S g := by
  obtain ⟨p, r, hpr⟩ := h
  exact ⟨p, r, fun s hs => ⟨(hpr s hs).1, (he hs).symm.trans (hpr s hs).2⟩⟩

theorem const (c : ℝ) : Scalar U S (fun _ => c) :=
  ⟨MvPolynomial.C c, 1, fun _ _ => by simp⟩

theorem add (hf : Scalar U S f) (hg : Scalar U S g) :
    Scalar U S (fun s => f s + g s) := by
  obtain ⟨a, b, hab⟩ := hf
  obtain ⟨c, e, hce⟩ := hg
  refine ⟨a*e+b*c, b*e, ?_⟩
  intro s hs
  obtain ⟨hb, he⟩ := hab s hs
  obtain ⟨hd, he'⟩ := hce s hs
  simp only [map_mul, map_add, he, he']
  exact ⟨mul_ne_zero hb hd, div_add_div _ _ hb hd⟩

theorem mul (hf : Scalar U S f) (hg : Scalar U S g) :
    Scalar U S (fun s => f s * g s) := by
  obtain ⟨a, b, hab⟩ := hf
  obtain ⟨c, e, hce⟩ := hg
  refine ⟨a*c, b*e, ?_⟩
  intro s hs
  simp only [map_mul, (hab s hs).2, (hce s hs).2]
  exact ⟨mul_ne_zero (hab s hs).1 (hce s hs).1, div_mul_div_comm ..⟩

theorem sub (hf : Scalar U S f) (hg : Scalar U S g) :
    Scalar U S (fun s => f s - g s) :=
  (hf.add ((const (-1)).mul hg)).congr fun _ _ => by simp [sub_eq_add_neg]

theorem inv (hf : Scalar U S f) (hne : ∀ s ∈ U, f s ≠ 0) :
    Scalar U S (fun s => (f s)⁻¹) := by
  obtain ⟨a, b, hab⟩ := hf
  refine ⟨b, a, ?_⟩
  intro s hs
  have hn := hne s hs
  dsimp only
  rw [(hab s hs).2] at hn ⊢
  exact ⟨fun h => hn (by rw [h, zero_div]), inv_div ..⟩

theorem sum {ι : Type} (J : Finset ι) (u : ι → State d → ℝ)
    (h : ∀ i ∈ J, Scalar U S (u i)) :
    Scalar U S (fun s => ∑ i ∈ J, u i s) := by
  classical
  induction J using Finset.induction_on with
  | empty => simpa using const (S := S) (U := U) 0
  | @insert i J hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self ..)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem coordinate (i : Vars d) : Scalar U S (fun s => coord (S s) i) :=
  ⟨MvPolynomial.X i,1,fun s _ => by simp⟩

theorem eval (h : Pair U S T) (p : MvPolynomial (Vars d) ℝ) :
    Scalar U S (fun s => MvPolynomial.eval (coord (T s)) p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simpa using const (U := U) (S := S) c
  | add _ _ ha hb => simpa only [map_add] using ha.add hb
  | mul_X _ i ha => simpa using ha.mul (h i)

theorem transfer (hf : Scalar U T f) (h : Pair U S T) : Scalar U S f := by
  obtain ⟨p,q,hpq⟩ := hf
  refine ((eval h p).mul ((eval h q).inv (fun s hs => (hpq s hs).1))).congr ?_
  intro s hs
  rw [(hpq s hs).2,div_eq_mul_inv]

end Scalar

theorem pair_iff : Pair U S T ↔ Vector U S (fun s => (T s).1) ∧ Vector U S (fun s => (T s).2) := by
  constructor
  · exact fun h => ⟨fun i => h (false,i),fun i => h (true,i)⟩
  rintro ⟨h,k⟩ ⟨_|_,i⟩
  · exact h i
  exact k i

theorem Pair.refl : Pair U S S := Scalar.coordinate

theorem Pair.trans {R : State d → State d} (h : Pair U S T) (k : Pair U T R) :
    Pair U S R := fun i => (k i).transfer h

namespace Vector

theorem first : Vector U S (fun s => (S s).1) := (pair_iff.mp Pair.refl).1
theorem last : Vector U S (fun s => (S s).2) := (pair_iff.mp Pair.refl).2

theorem const (v : V d) : Vector U S (fun _ => v) := fun i => Scalar.const (v i)

theorem add (hx : Vector U S X) (hy : Vector U S Y) :
    Vector U S (fun s => X s + Y s) := fun i => (hx i).add (hy i)

theorem sub (hx : Vector U S X) (hy : Vector U S Y) :
    Vector U S (fun s => X s - Y s) := fun i => (hx i).sub (hy i)

theorem smul (hf : Scalar U S f) (hx : Vector U S X) :
    Vector U S (fun s => f s • X s) := fun i => hf.mul (hx i)

theorem inner (hx : Vector U S X) (hy : Vector U S Y) :
    Scalar U S (fun s => ⟪X s,Y s⟫) := by
  refine (Scalar.sum Finset.univ (fun i s => Y s i * X s i)
    (fun i _ => (hy i).mul (hx i))).congr ?_
  intro s _
  simp only [PiLp.inner_apply,RCLike.inner_apply,conj_trivial]

theorem linear (L : V d →L[ℝ] V d) (hx : Vector U S X) :
    Vector U S (fun s => L (X s)) := by
  let B := EuclideanSpace.basisFun (Fin d) ℝ
  intro i
  refine (Scalar.sum Finset.univ (fun j s => X s j * L (B j) i)
    (fun j _ => (hx j).mul (Scalar.const _))).congr ?_
  intro s _
  let M := (EuclideanSpace.proj i : V d →L[ℝ] ℝ).comp L
  have e := congrArg M (B.sum_repr (X s))
  simp only [map_sum,map_smul,smul_eq_mul] at e
  exact e

theorem normal (Q : Quadric d) (hx : Vector U S X) :
    Vector U S (fun s => Q.normal (X s)) := (hx.linear Q.A).add (const Q.w)

theorem transfer (hx : Vector U T X) (h : Pair U S T) : Vector U S X :=
  fun i => (hx i).transfer h

end Vector
end MinkowskiBilliard.V3.Chord
