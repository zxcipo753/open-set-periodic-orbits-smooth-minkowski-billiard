module

public import MinkowskiBilliardLean.V3.StationarySheets
public import MinkowskiBilliardLean.V3.OvalGraphs

/-! The cyclic Hessian of the signed action on three positions and three momenta. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff
namespace MinkowskiBilliard.V3.Planar

def forward (i : Idx) : Idx := if i.2 then (i.1+1,false) else (i.1,true)
def back (i : Idx) : Idx := if i.2 then (i.1,false) else (i.1-1,true)
def sign (i : Idx) : ℝ := if i.2 then 1 else -1

@[simp] theorem back_forward (i : Idx) : back (forward i) = i := by
  rcases i with ⟨j,_|_⟩ <;> simp [back,forward]

@[simp] theorem forward_back (i : Idx) : forward (back i) = i := by
  rcases i with ⟨j,_|_⟩ <;> simp [back,forward]

theorem sign_back (i : Idx) : sign (back i) = -sign i := by
  rcases i with ⟨j,_|_⟩ <;> simp [sign,back]

def basisVec (b : Bool) : P := if b then !₂[0,1] else !₂[1,0]
def velocity (b : Bool) (s : ℝ) := basisVec b + s • basisVec (!b)

def point (X : Idx → P) (b : Axis) (z : ContactData) (i : Idx) : P :=
  X i + (z (i,0) • basisVec (b i) + z (i,1) • basisVec (!(b i)))

def rows (X : Idx → P) (b : Axis) (z : ContactData) : Six := fun i =>
  sign i * inner ℝ (velocity (b i) (z (i,2)))
    (point X b z (forward i) - point X b z (back i))

def dir (b : Axis) (f : Arcs) (i : Idx) := velocity (b i) (deriv (f i) 0)
def normalCoeff (X : Idx → P) (b : Axis) (i : Idx) :=
  sign i * inner ℝ (basisVec (!(b i))) (X (forward i) - X (back i))
def edge (b : Axis) (f : Arcs) (i : Idx) :=
  sign i * inner ℝ (dir b f i) (dir b f (forward i))

def cyclic (d e a : Six) : Six := fun i =>
  d i * a i + e i * a (forward i) + e (back i) * a (back i)

theorem cyclic_symm (d e a t : Six) :
    ∑ i, t i * cyclic d e a i = ∑ i, a i * cyclic d e t i := by
  let E : Idx ≃ Idx := ⟨forward,back,back_forward,forward_back⟩
  have h (a t : Six) : ∑ i, t i * (e i * a (forward i)) =
      ∑ i, a i * (e (back i) * t (back i)) := by
    apply Fintype.sum_equiv E
    intro i
    simp [E]
    ring
  simp only [cyclic,mul_add,Finset.sum_add_distrib,h a t,h t a]
  have he : ∑ i, t i * (d i * a i) = ∑ i, a i * (d i * t i) := by
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [he]
  ring

theorem cyclic_solve {d e a : Six} (he : ∀ i, e i ≠ 0)
    (h : ∀ b, a (0,b) = 0) (hz : cyclic d e a = 0) : a = 0 := by
  have step (i : Idx) (hi : a i = 0) (hj : a (back i) = 0) : a (forward i) = 0 := by
    have hh := congrFun hz i
    simp only [cyclic,hi,hj,mul_zero,zero_add,add_zero,Pi.zero_apply] at hh
    exact (mul_eq_zero.mp hh).resolve_left (he i)
  have h1 : a (1,false) = 0 := step (0,true) (h true) (h false)
  have h2 : a (1,true) = 0 := step (1,false) h1 (h true)
  have h3 : a (2,false) = 0 := step (1,true) h2 h1
  have h4 : a (2,true) = 0 := step (2,false) h3 h2
  funext i
  rcases i with ⟨j,k⟩
  fin_cases j <;> cases k
  · exact h false
  · exact h true
  · exact h1
  · exact h2
  · exact h3
  · exact h4

variable {X : Idx → P} {b : Axis} {f : Arcs} {u : Surface}

theorem rows_smooth (X : Idx → P) (b : Axis) : ContDiff ℝ ∞ (rows X b) := by
  unfold rows point velocity
  apply contDiff_pi.mpr
  intro i
  apply ContDiff.mul contDiff_const
  apply ContDiff.inner <;> fun_prop

def shift (b : Axis) (z : ContactData) (i : Idx) : P :=
  z (i,0) • basisVec (b i) + z (i,1) • basisVec (!(b i))

theorem rows_deriv (X : Idx → P) (b : Axis) (z y : ContactData) (i : Idx) :
    fderiv ℝ (rows X b) z y i =
      sign i * (inner ℝ (velocity (b i) (z (i,2))) (shift b y (forward i) - shift b y (back i)) +
        inner ℝ (y (i,2) • basisVec (!(b i))) (point X b z (forward i) - point X b z (back i))) := by
  let L := fun p => (ContinuousLinearMap.proj p : ContactData →L[ℝ] ℝ)
  have hd (j) := ((((L (j,0)).hasFDerivAt (x := z)).smul_const (basisVec (b j))).add
    ((L (j,1)).hasFDerivAt.smul_const (basisVec (!(b j))))).const_add (X j)
  have hv := ((L (i,2)).hasFDerivAt (x := z)).smul_const (basisVec (!(b i)))
  have hr := (((hv.const_add (basisVec (b i))).inner ℝ
    ((hd (forward i)).sub (hd (back i)))).const_mul (sign i))
  let π := (ContinuousLinearMap.proj i : Six →L[ℝ] ℝ)
  have hπ := π.hasFDerivAt.comp z ((rows_smooth X b).differentiable (by simp) z).hasFDerivAt
  have he := DFunLike.congr_fun (hπ.unique hr) y
  exact he

variable (a : RegularSurface f u) (hf : ∀ i, f i 0 = 0)

theorem shift_tangent (b : Axis) (f : Arcs) (r : Six) (j) :
    shift b (tangent f r) j = r j • dir b f j := by
  change r j • basisVec (b j) + (deriv (f j) 0 * r j) • basisVec (!(b j)) = _
  rw [dir,velocity,smul_add,smul_smul,mul_comm]

theorem shift_slopes (b : Axis) (r : Six) (j) : shift b (slopes r) j = 0 := by
  change (0:ℝ) • basisVec (b j) + (0:ℝ) • basisVec (!(b j)) = _
  simp

include a hf

theorem point_base (X : Idx → P) (b : Axis) (j) : point X b (contact f u 0) j = X j := by
  simp [point,contact,a.base,hf]

theorem rows_slopes (X : Idx → P) (b : Axis) (r : Six) (i) :
    jac (rows X b) f u (slopes r) i = normalCoeff X b i * r i := by
  rw [jac,rows_deriv,shift_slopes,shift_slopes,sub_zero,inner_zero_right,zero_add,
    point_base a hf,point_base a hf,real_inner_smul_left]
  change sign i * (r i * _) = _
  unfold normalCoeff
  ring

theorem rows_tangent (X : Idx → P) (b : Axis) (r : Six) :
    jac (rows X b) f u (tangent f r) =
      cyclic (fun j => normalCoeff X b j * iteratedDeriv 2 (f j) 0) (edge b f) r := by
  funext i
  rw [jac,rows_deriv,shift_tangent,shift_tangent,point_base a hf,point_base a hf,
    inner_sub_right,inner_smul_right,inner_smul_right,real_inner_smul_left]
  have hv : velocity (b i) (contact f u 0 (i,2)) = dir b f i := by
    change velocity (b i) (deriv (f i) (u i 0)) = _
    rw [a.base]; rfl
  rw [hv,show tangent f r (i,2) = iteratedDeriv 2 (f i) 0 * r i from rfl,
    cyclic,edge,edge,forward_back,sign_back,normalCoeff,real_inner_comm (dir b f (back i))]
  ring

omit hf in
theorem contact_deriv (v : P) :
    fderiv ℝ (contact f u) 0 v = tangent f (fun i => rate u i v) := by
  let w : Surface := fun _ _ => 0
  have hw : RegularSurface f w := ⟨fun _ => rfl,fun _ => contDiffAt_const,a.graph⟩
  have h := a.difference hw (n := 1) (fun _ _ _ => rfl)
    (fun i m hm => by
      have : m = 0 := by omega
      subst m
      apply ContinuousMultilinearMap.ext
      intro z
      rw [iteratedFDeriv_zero_apply,iteratedFDeriv_zero_apply,a.base])
    (fun _ => v)
  have hs : slopes (highest f f u (fun _ : Fin 1 => v)) = 0 := by
    funext p
    rcases p with ⟨i,j⟩
    fin_cases j <;> simp [slopes,highest]
  have he : contact f w = fun _ => contact f w 0 := rfl
  rw [hs,add_zero,he,iteratedFDeriv_one_apply,iteratedFDeriv_const_of_ne one_ne_zero] at h
  have hd : delta u w (fun _ : Fin 1 => v) = fun i => rate u i v := by
    funext i
    simp [delta,rate,iteratedFDeriv_one_apply,w]
  rw [hd] at h
  simpa using h

theorem sheet_of_flat_rows
    (free : ∀ k : Bool, u (0,k) = fun v => along k v)
    (flat : ∀ n, iteratedFDeriv ℝ n (rows X b ∘ contact f u) 0 = 0)
    (hn : ∀ i, normalCoeff X b i ≠ 0) (he : ∀ i, edge b f i ≠ 0)
    (sep : Pairwise fun i j => ∃ v, rate u j v = 0 ∧ rate u i v ≠ 0) :
    StationarySheet (rows X b) f u := by
  refine ⟨a,free,(rows_smooth X b).contDiffAt,flat,?_,?_,⟨_,hn,rows_slopes a hf X b⟩,sep⟩
  · intro t ht h
    rw [rows_tangent a hf] at h
    exact cyclic_solve he ht h
  intro t v
  have h : fderiv ℝ (rows X b ∘ contact f u) 0 v = 0 := by
    rw [← iteratedFDeriv_one_apply (fun _ => v),flat,zero_apply]
  rw [fderiv_comp _ ((rows_smooth X b).differentiable (by simp) _)
    (a.regular.differentiableAt (by simp)),ContinuousLinearMap.comp_apply,contact_deriv a,
    ← jac,rows_tangent a hf] at h
  rw [rows_tangent a hf,cyclic_symm,h]
  simp

end MinkowskiBilliard.V3.Planar
