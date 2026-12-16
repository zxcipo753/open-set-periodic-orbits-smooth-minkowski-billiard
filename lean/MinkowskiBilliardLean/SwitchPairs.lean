module

public import MinkowskiBilliardLean.CentralSpan

/-! Alternating switch pairs and the two input tuples. Each passage through the two contacts changes only the selected slot. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff
namespace MinkowskiBilliard

namespace Circular

open Real

variable {m : ℕ}


def next : Equiv.Perm (J m) where
  toFun z := if z.2 then (finRotate m z.1,false) else (z.1,true)
  invFun z := if z.2 then (z.1,false) else ((finRotate m).symm z.1,true)
  left_inv := by rintro ⟨i,_|_⟩ <;> simp [-finRotate_apply,-finRotate_symm_apply]
  right_inv := by rintro ⟨i,_|_⟩ <;> simp [-finRotate_apply,-finRotate_symm_apply]

@[simp] theorem next_a (i : K m) : next (i,false) = (i,true) := rfl
@[simp] theorem next_b (i : K m) : next (i,true) = (finRotate m i,false) := rfl
@[simp] theorem prev_a (i : K m) : next.symm (i,false) = ((finRotate m).symm i,true) := rfl
@[simp] theorem prev_b (i : K m) : next.symm (i,true) = (i,false) := rfl

theorem next_orbit [NeZero m] (j : J m) :
    next.SameCycle ((0:K m),false) j := by
  have h (i : K m) : next.SameCycle ((0:K m),false) (i,false) := by
    obtain ⟨k,hk⟩ := i
    induction k with
    | zero => exact Equiv.Perm.SameCycle.refl _ _
    | succ k ih =>
      have he := (ih (Nat.lt_of_succ_lt hk)).apply_right.apply_right
      have hh : finRotate m (⟨k,Nat.lt_of_succ_lt hk⟩ : Fin m) = ⟨k+1,hk⟩ := by
        rw [finRotate_apply]
        apply Fin.ext
        rw [Fin.val_add,show (1 : Fin m).val = 1 by simp [Nat.mod_eq_of_lt (show 1 < m by omega)]]
        exact Nat.mod_eq_of_lt hk
      rwa [next_a,next_b,hh] at he
  rcases j with ⟨i,_|_⟩
  · exact h i
  exact (h i).apply_right

theorem next_cycle [NeZero m] : Lengths.Cyclic (next (m := m)) :=
  ⟨by rw [Finset.coe_univ]; exact next.bijective.bijOn_univ,
    fun x _ y _ => (next_orbit x).symm.trans (next_orbit y)⟩

def slot (j : J m) (l : K m) := if l = j.1 then j.2 else true
def tuple (j : J m) (x : Param m) : U m := fun l => x (l,slot j l)
def common (x : Param m) : U m := fun l => x (l,true)

@[simp] theorem tuple_self (j : J m) (x : Param m) : tuple j x j.1 = x j := by simp [tuple,slot]
@[simp] theorem tuple_true (i : K m) (x : Param m) : tuple (i,true) x = common x := by
  ext j; simp [tuple,slot,common]

theorem tuple_other {i l : K m} (h : l ≠ i) (b : Bool) (x : Param m) :
    tuple (i,b) x l = common x l := by simp [tuple,slot,h,common]

theorem tuple_rho (i : K m) (b : Bool) (x : Param m) :
    rho i (tuple (i,b) x) = rho i (common x) :=
  rho_same i fun _ h => tuple_other h b x

theorem tuple_off (i : K m) (b : Bool) (x : Param m) :
    off i (tuple (i,b) x) = off i (common x) :=
  off_same i fun _ h => tuple_other h b x

@[simp] theorem tuple_zero (j : J m) : tuple j 0 = 0 := rfl

theorem tuple_smooth (j : J m) : ContDiff ℝ ∞ (tuple j) := by unfold tuple; fun_prop
theorem tuple_limit (j : J m) : Tendsto (tuple j) (𝓝 0) (𝓝 0) := (tuple_smooth j).continuous.tendsto 0

def exits (m : ℕ) (b : Bool) := if b then (if m = 1 then 1 else 5) else 2

theorem exit_route (p : Control) (j : J m) :
    Route p (initial j.1 j.2) (terminal (next j).1) (exits m j.2) := by
  rcases j with ⟨i,_|_⟩
  · exact exit_same p i
  change Route p (initial i true) (terminal (finRotate m i)) (exits m true)
  by_cases hm : m = 1
  · subst m
    rw [Subsingleton.elim (finRotate 1 i) i]
    exact exit_short p i
  simp only [exits,hm,↓reduceIte]
  exact exit_long p i _

end Circular
end MinkowskiBilliard
