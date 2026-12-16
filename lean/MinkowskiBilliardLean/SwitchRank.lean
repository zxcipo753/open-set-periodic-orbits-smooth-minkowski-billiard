module

public import MinkowskiBilliardLean.SwitchValues

/-! The free displacement is orthogonal to a plane at switches and to a line elsewhere. Count the total rank over the subdivided cycle. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff
namespace MinkowskiBilliard

namespace Circular

open Real

variable {m : ℕ} {F : Gauge (m+1)} {p : Control} {H : Repair m}
  {i : K m} {b : Bool} {a c : Pair} {g : U m → U m}

namespace Paths

variable (D : Paths m) {n : ℕ}


def two (j : J m) : E m →ₗ[ℝ] ℝ × ℝ :=
  (innerSL ℝ axis).toLinearMap.prod (innerSL ℝ (e j.1)).toLinearMap

def one (a : D.Edge) : E m →ₗ[ℝ] ℝ := (innerSL ℝ (D.normalAt a)).toLinearMap

def free (a : D.Edge) :=
  if a.2.val = 0 then LinearMap.ker (two a.1) else LinearMap.ker (D.one a)

def defect (a : D.Edge) : ℕ := if a.2.val = 0 then 1 else 0

theorem two_surj (j : J m) : Surjective (two j) := by
  rintro ⟨r,s⟩
  refine ⟨r • axis + s • e j.1,Prod.ext ?_ ?_⟩ <;>
    simp only [two,LinearMap.prod_apply,Function.prod,ContinuousLinearMap.coe_coe,innerSL_apply_apply,
      inner_add_right,inner_smul_right,axis_axis,e_same,axis_e,e_axis,mul_one,mul_zero,add_zero,zero_add]

theorem free_start (j : J m) {z : E m} (hz : z ∈ D.free (D.start j)) :
    inner ℝ axis z = 0 ∧ inner ℝ (e j.1) z = 0 := by
  rw [free,ite_eq_left (show (D.start j).2.val = 0 from rfl),LinearMap.mem_ker] at hz
  exact ⟨congrArg Prod.fst hz,congrArg Prod.snd hz⟩

theorem free_flat (a : D.Edge) (ha : a.2.val ≠ 0) {z : E m} (hz : z ∈ D.free a) :
    inner ℝ (D.normalAt a) z = 0 := by
  rw [free,ite_eq_right ha] at hz
  exact LinearMap.mem_ker.mp hz

theorem sum_defect : ∑ a, D.defect a = Fintype.card (J m) := by
  have hh (j : J m) : ∑ k : Fin (D.count j), D.defect ⟨j,k⟩ = 1 := by
    rw [Fintype.sum_eq_single (⟨0,D.pos j⟩ : Fin (D.count j))]
    · exact ite_eq_left rfl
    intro k hk
    exact ite_eq_right (fun he => hk (Fin.ext he))
  rw [Fintype.sum_sigma]
  simp [hh]

variable {D : Paths m}

theorem Sound.one_surj (h : D.Sound p n) (hm : Model F p H) (a : D.Edge) : Surjective (D.one a) := by
  intro t
  have hh : D.one a (D.speed a) ≠ 0 := (h.signs hm a).2.ne
  refine ⟨(t / D.one a (D.speed a)) • D.speed a,?_⟩
  rw [map_smul,smul_eq_mul,div_mul_cancel₀ _ hh]

theorem Sound.free_rank (h : D.Sound p n) (hm : Model F p H) (a : D.Edge) :
    Module.finrank ℝ (D.free a) + D.defect a = m := by
  by_cases ha : a.2.val = 0
  · have hh := (two a.1).finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr (two_surj _),finrank_top,Module.finrank_prod,
      Module.finrank_self,show Module.finrank ℝ (E m) = m+1 from finrank_euclideanSpace_fin] at hh
    rw [free,defect,ite_eq_left ha,ite_eq_left ha]
    omega
  have hh := (D.one a).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (h.one_surj hm _),finrank_top,Module.finrank_self,
    show Module.finrank ℝ (E m) = m+1 from finrank_euclideanSpace_fin] at hh
  rw [free,defect,ite_eq_right ha,ite_eq_right ha]
  omega

theorem Sound.dimension (h : D.Sound p n) (hm : Model F p H) :
    (∑ a, Module.finrank ℝ (D.free a)) + Fintype.card (J m) = Fintype.card D.Edge * m := by
  rw [← D.sum_defect,← Finset.sum_add_distrib]
  simp [h.free_rank hm]

end Paths

end Circular
end MinkowskiBilliard
