module

public import MinkowskiBilliardLean.V3.GraphDifferentials

/-! Determination of all graph jets from four derivatives on stationary surfaces. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff
namespace MinkowskiBilliard.V3.Planar

def rate (u : Surface) (i : Idx) := fderiv ℝ (u i) 0

def jac (R : ContactData → Six) (f : Arcs) (u : Surface) :=
  fderiv ℝ R (contact f u 0)

/-- The two coordinates at the initial position and momentum are free.
The linearized equations determine the remaining four coordinates, and
the parameter velocities are left null vectors of the Hessian. -/
structure StationarySheet (R : ContactData → Six) (f : Arcs) (u : Surface) : Prop
    extends RegularSurface f u where
  free : ∀ b : Bool, u (0,b) = fun v => along b v
  rows : ContDiffAt ℝ ∞ R (contact f u 0)
  flat : ∀ n, iteratedFDeriv ℝ n (R ∘ contact f u) 0 = 0
  solve : ∀ a : Six, (∀ b, a (0,b) = 0) → jac R f u (tangent f a) = 0 → a = 0
  kernel : ∀ a : Six, ∀ v, ∑ i, rate u i v * jac R f u (tangent f a) i = 0
  normal : ∃ c : Six, (∀ i, c i ≠ 0) ∧ ∀ a : Six, ∀ i, jac R f u (slopes a) i = c i * a i
  separate : Pairwise fun i j => ∃ v, rate u j v = 0 ∧ rate u i v ≠ 0

namespace StationarySheet

variable {R : ContactData → Six} {f g : Arcs} {u w : Surface} {n : ℕ}
  (a : StationarySheet R f u) (b : StationarySheet R g w)

include a b

theorem base_eq (he : SameJet f g n) (hn : 1 ≤ n) : contact f u 0 = contact g w 0 := by
  have hv (i) : f i 0 = g i 0 := by simpa using he i 0 (Nat.zero_le _)
  have hd (i) : deriv (f i) 0 = deriv (g i) 0 := by simpa using he i 1 hn
  funext p
  simp only [contact,a.base,b.base,hv,hd]

theorem linearized (he : SameJet f g n) (hn : 1 ≤ n)
    (h : ∀ i, ∀ m < n, iteratedFDeriv ℝ m (u i) 0 = iteratedFDeriv ℝ m (w i) 0)
    (hc : ∀ m < n, iteratedFDeriv ℝ m (contact f u) 0 = iteratedFDeriv ℝ m (contact g w) 0)
    (v : Fin n → P) :
    jac R g w (tangent g (delta u w v)) + jac R g w (slopes (highest f g u v)) = 0 := by
  have hz := Jets.inner a.rows a.regular b.regular (a.base_eq b he hn) hc v
  rw [a.flat,b.flat,zero_apply,sub_zero,a.base_eq b he hn,
    a.difference b.toRegularSurface he h v,map_add] at hz
  exact hz.symm

theorem lower (he : SameJet f g (n+1)) :
    (∀ i, iteratedFDeriv ℝ n (u i) 0 = iteratedFDeriv ℝ n (w i) 0) ∧
    iteratedFDeriv ℝ n (contact f u) 0 = iteratedFDeriv ℝ n (contact g w) 0 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n = 0
    · subst n
      constructor
      · intro i
        apply ContinuousMultilinearMap.ext
        intro v
        simp only [iteratedFDeriv_zero_apply,a.base,b.base]
      apply ContinuousMultilinearMap.ext
      intro v
      rw [iteratedFDeriv_zero_apply,iteratedFDeriv_zero_apply,a.base_eq b he le_rfl]
    have h (m) (hm : m < n) := ih m hm (fun i j hj => he i j (by omega))
    have hu (i) (m) (hm : m < n) := (h m hm).1 i
    have hc (m) (hm : m < n) := (h m hm).2
    have he' : SameJet f g n := fun i j hj => he i j (by omega)
    have hz (v : Fin n → P) : slopes (highest f g u v) = 0 := by
      funext p
      rcases p with ⟨i,j⟩
      fin_cases j <;> simp [slopes,highest,he i (n+1) le_rfl]
    have hd (v : Fin n → P) : delta u w v = 0 := by
      apply b.solve
      · intro k
        simp [delta,a.free,b.free]
      have hh := a.linearized b he' (by omega) hu hc v
      rwa [hz,map_zero,add_zero] at hh
    constructor
    · intro i
      apply ContinuousMultilinearMap.ext
      intro v
      exact sub_eq_zero.mp (congrFun (hd v) i)
    apply ContinuousMultilinearMap.ext
    intro v
    apply sub_eq_zero.mp
    rw [a.difference b.toRegularSurface he' hu v,hd,hz,add_zero]
    funext p
    rcases p with ⟨i,j⟩
    fin_cases j <;> simp [tangent]

theorem recover (he : SameJet f g n) (hn : 4 ≤ n) (i : Idx) :
    iteratedDeriv (n+1) (f i) 0 = iteratedDeriv (n+1) (g i) 0 := by
  have h (m) (hm : m < n) := a.lower b (n := m) (fun j k hk => he j k (by omega))
  have hu (j) (m) (hm : m < n) := (h m hm).1 j
  have hc (m) (hm : m < n) := (h m hm).2
  have hr (j) (v : P) : rate u j v = rate w j v := by
    simpa [iteratedFDeriv_one_apply,rate] using
      congrArg (fun L : P [×1]→L[ℝ] ℝ => L (fun _ => v)) (hu j 1 (by omega))
  obtain ⟨c,hc',hdiag⟩ := b.normal
  let s := fun j => c j * (iteratedDeriv (n+1) (f j) 0 - iteratedDeriv (n+1) (g j) 0)
  have hz (v : Fin (n+1) → P) : ∑ j, s j * ∏ k, rate u j (v k) = 0 := by
    have hh := a.linearized b he (by omega) hu hc (fun k => v k.succ)
    have ht := b.kernel (delta u w (fun k => v k.succ)) (v 0)
    rw [eq_neg_of_add_eq_zero_left hh] at ht
    rw [← neg_zero,← ht,← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [Pi.neg_apply,hdiag,Fin.prod_univ_succ,← hr]
    unfold s highest rate
    ring
  exact sub_eq_zero.mp ((mul_eq_zero.mp (six_powers (by omega) a.separate hz i)).resolve_left
    (hc' i))

end StationarySheet

theorem stationary_determines (R : (Idx → P) → Axis → ContactData → Six) :
    Determines (fun X b f => ∃ u, StationarySheet (R X b) f u) := by
  apply determines_of_succ
  rintro _ _ _ _ ⟨u,hu⟩ ⟨w,hw⟩ n hn he
  exact hu.recover hw he hn

end MinkowskiBilliard.V3.Planar
