module

public import MinkowskiBilliardLean.PathCorrections

/-! Exact cancellation between the auxiliary losses and the repaired middle flights, before summing over the switch pairs. -/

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


open Lengths

def corrected (L : D.Edge → ℝ) := D.repair (D.coeff L)
def part (j : J m) := Finset.univ.filter fun a : D.Edge => a.1 = j

variable {D : Paths m} {L : D.Edge → ℝ} {Q : D.Edge → E m}

theorem Balanced.middle (hb : D.Balanced L Q) (hz : ZeroJet H) (j : J m) (u : U m) :
    ∑ a ∈ D.group j, L a * D.loss H a u =
      central m * (1-radial (target j.1 j.2 u)) - H j (target j.1 j.2 u) * D.den L j := by
  have ht : ∑ a ∈ D.group j, L a = central m := hb.sum j
  rw [← ht,Finset.sum_mul,den,Finset.mul_sum,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro a ha
  have he := (center_flight 0 ha).proj
  simp only [loss,patch,speed,inner_sub_right,he,target_zero,radial_zero,(hz _).zero]
  ring

theorem Sound.partition (h : D.Sound p n) (hb : D.Balanced L Q) (j : J m)
    (u : U m) (hu : undo j (target j.1 j.2 u) = u) :
    ∑ a ∈ D.part j, L a * D.loss H a u =
      (∑ a ∈ D.group j, L a * D.loss H a u) +
      D.repair (D.coeff L) j (target j.1 j.2 u) * D.den L j := by
  classical
  rw [part,group,Finset.sum_filter,Finset.sum_filter,repair,Finset.sum_mul,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a _
  by_cases hj : a.1 = j
  · by_cases ha : D.inside a
    · simp [hj,ha,coeff]
    have he : D.loss H a u = D.loss 0 a u := by
      simp only [loss,patch,(h.aux ha).2 H]
    simp only [hj,ha,he,term,coeff,↓reduceIte,comp_apply,hu,zero_add,and_false]
    have hp := (hb.positive j).ne'
    field_simp
  simp [hj,term]

theorem Sound.deficit_sum (h : D.Sound p n) (hb : D.Balanced L Q) (hz : ZeroJet (D.corrected L))
    (j : J m) : ∀ᶠ u in 𝓝 (0:U m),
      ∑ a ∈ D.part j, L a * D.loss (D.corrected L) a u = deficit j.1 j.2 u := by
  filter_upwards [undo_target j,target_cost j.1 j.2] with u hu ht
  rw [h.partition hb j u hu,hb.middle hz,corrected,sub_add_cancel,ht]

theorem Sound.loss_sum (h : D.Sound p n) (hb : D.Balanced L Q) (hz : ZeroJet (D.corrected L)) :
    ∀ᶠ x in 𝓝 (0:Param m), ∑ a : D.Edge, L a * D.loss (D.corrected L) a (tuple a.1 x) =
      ∑ j : J m, deficit j.1 j.2 (tuple j x) := by
  filter_upwards [eventually_all.mpr fun j => (tuple_limit j).eventually (h.deficit_sum hb hz j)]
    with x hx
  rw [← Finset.sum_fiberwise Finset.univ (fun a : D.Edge => a.1)]
  apply Finset.sum_congr rfl
  intro j _
  rw [← hx j]
  apply Finset.sum_congr rfl
  intro a ha
  rw [(Finset.mem_filter.mp ha).2]

end Paths

end Circular
end MinkowskiBilliard
