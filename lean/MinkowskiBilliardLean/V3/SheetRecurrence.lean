module

public import MinkowskiBilliardLean.V3.SheetInputs

/-! Reconstructing the terms linear in the two unknown jets at each order. -/

@[expose] public section
noncomputable section
open Filter Topology Function
open scoped ContDiff
namespace MinkowskiBilliard.V3.Planar.Sheet

variable {b : Axis} {n : ℕ}

def part (t : Sheet b) (v : Fin n → P) : Six := fun i => t.U i v

def weight (t : Sheet b) (v : Fin n → P) (i : Idx) := ∏ j, rate t.u i (v j)

def top (t : Sheet b) (v : Fin n → P) : Six := fun i => t.D i (n+1) * t.weight v i

def principal (t : Sheet b) (v : Fin n → P) :=
  tangent t.f (t.part v) + slopes (t.top v)

structure Known (a : Sheet b) (n : ℕ) : Prop where
  graph : ∀ i m, m ≤ n → Formula data a (fun t => t.D i m)
  param : ∀ i m, m < n → ∀ v : Fin m → P, Formula data a (fun t => t.U i v)
  contacts : ∀ m < n, ∀ v : Fin m → P, Formula data a (fun t => iteratedFDeriv ℝ m t.C 0 v)

namespace Known

variable {a : Sheet b} (h : Known a n)
include h

theorem speed (hn : 1 < n) (i : Idx) (v : P) :
    Formula data a (fun t => rate t.u i v) :=
  (h.param i 1 hn (fun _ => v)).congr fun _ => iteratedFDeriv_one_apply _

theorem weights (hn : 1 < n) {m : ℕ} (v : Fin m → P) (i : Idx) :
    Formula data a (fun t => t.weight v i) :=
  Formula.prod (F := fun (t : Sheet b) j => rate t.u i (v j)) fun _ => h.speed hn i _

theorem lower_terms (hn : 1 < n) (v : Fin n → P) :
    Formula data a (fun t => iteratedFDeriv ℝ n t.C 0 v - t.principal v) := by
  apply Formula.pi
  rintro ⟨i,j⟩
  have hu (t : Sheet b) := t.stat.smooth i
  have h0 (t : Sheet b) := t.stat.base i
  have hp := h.param i
  fin_cases j
  · apply (Formula.const 0).congr
    intro t
    rw [Pi.sub_apply,C,t.stat.entry]
    change 0 = t.U i v - (t.U i v + 0)
    simp
  · have hg (t : Sheet b) := t.stat.graph i
    have hh := Formula.scalar_rest hn hu h0 hg (fun m hm => h.graph i m hm.le) hp v
    apply (hh.add ((h.graph i n le_rfl).mul (h.weights hn v i))).congr
    intro t
    rw [Pi.sub_apply,C,t.stat.entry,D,weight,rate,sub_add_cancel]
    change _ = iteratedFDeriv ℝ n (t.f i ∘ t.u i) 0 v - (deriv (t.f i) 0 * t.U i v + 0)
    rw [add_zero]; rfl
  have hg (t : Sheet b) := t.stat.slope_smooth i
  have hj (m) (hm : m < n) : Formula data a (fun t => iteratedDeriv m (deriv (t.f i)) 0) := by
    simp_rw [← iteratedDeriv_succ']
    exact h.graph i (m+1) hm
  apply (Formula.scalar_rest hn hu h0 hg hj hp v).congr
  intro t
  rw [Pi.sub_apply,C,t.stat.entry,← iteratedDeriv_succ',← sub_add_eq_sub_sub]
  change _ = iteratedFDeriv ℝ n (deriv (t.f i) ∘ t.u i) 0 v -
    (iteratedDeriv 2 (t.f i) 0 * t.U i v + t.top v i)
  rw [iteratedDeriv_succ (n := 1),iteratedDeriv_one]
  rfl

theorem leading (hn : 1 < n) (v : Fin n → P) :
    Formula data a (fun t => t.J (t.principal v)) := by
  have hc := Formula.chain_rest (T := fun t : Sheet b => rows t.X b) (u := C)
    (by omega : 0 < n) (fun t => t.stat.regular) (fun t => t.stat.rows)
    (fun m _ _ => a.coefficients m) h.contacts v
  have hr := a.jacobian.applyL (h.lower_terms hn v)
  apply (((Formula.const (0:Six)).sub hc).sub hr).congr
  intro t
  rw [show iteratedFDeriv ℝ n (rows t.X b ∘ t.C) 0 = 0 from t.stat.flat n,
    zero_apply,map_sub,zero_sub,zero_sub,neg_neg]
  exact sub_sub_cancel (t.J (iteratedFDeriv ℝ n t.C 0 v)) (t.J (t.principal v))

end Known

def system (t : Sheet b) : Six →L[ℝ] (Six × (Bool → ℝ)) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun r => (t.J (tangent t.f r),fun k => r (0,k))
      map_add' := by
        intro r s
        have he : tangent t.f (r+s) = tangent t.f r + tangent t.f s := by
          funext p
          rcases p with ⟨i,j⟩
          fin_cases j <;> simp [tangent,mul_add]
        rw [he,map_add]; rfl
      map_smul' := by
        intro c r
        have he : tangent t.f (c • r) = c • tangent t.f r := by
          funext p
          rcases p with ⟨i,j⟩
          fin_cases j <;> simp [tangent,mul_left_comm]
        rw [he,map_smul]; rfl }

theorem recover_param (a : Sheet b) (v : Fin n → P)
    (hv : Formula data a (fun t => t.J (tangent t.f (t.part v)))) :
    Formula data a (fun t => t.part v) := by
  have hs : Formula data a system := by
    apply Formula.clm
    intro r
    exact (a.jacobian.applyL (a.tangents r)).pair (Formula.const (fun k => r (0,k)))
  apply Formula.solve hs
  · intro r hr
    exact a.stat.solve r (fun k => congrFun (congrArg Prod.snd hr) k) (congrArg Prod.fst hr)
  have hf : Formula data a (fun t => fun k => t.part v (0,k)) := by
    apply Formula.pi
    intro k
    apply (Formula.const (iteratedFDeriv ℝ n (fun x => along k x) 0 v)).congr
    intro t
    rw [part,U,t.stat.free]
  exact hv.pair hf

end MinkowskiBilliard.V3.Planar.Sheet
