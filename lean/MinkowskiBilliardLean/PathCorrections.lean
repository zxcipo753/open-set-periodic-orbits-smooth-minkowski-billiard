module

public import MinkowskiBilliardLean.BalancedPaths

/-! A finite-dimensional family of scalar corrections, pulled back by the inverse of the target chart. -/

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

def undo (j : J m) := (target_regular j.1 j.2).inverse.choose

theorem undo_regular (j : J m) : Regular (undo j) :=
  (target_regular j.1 j.2).inverse.choose_spec.1

theorem undo_target (j : J m) : ∀ᶠ u in 𝓝 0, undo j (target j.1 j.2 u) = u :=
  (target_regular j.1 j.2).inverse.choose_spec.2.1

def loss (H : Repair m) (a : D.Edge) (u : U m) :=
  inner ℝ (D.speed a) (D.patch H a 0 - D.patch H a u)

def term (j : J m) (a : D.Edge) : U m → ℝ :=
  if a.1 = j then D.loss 0 a ∘ undo j else 0

def repair (z : D.Edge → ℝ) : Repair m := fun j u => ∑ a, z a * D.term j a u

open scoped Classical in
def coeff (L : D.Edge → ℝ) (a : D.Edge) := if D.inside a then 0 else L a / D.den L a.1

variable {D : Paths m} {L : D.Edge → ℝ} {Q : D.Edge → E m}

theorem Sound.admissible (h : D.Sound p n) (hm : Model F p 0) (j : J m) :
    Corrections (fun z => D.repair z j) := by
  apply critical_combo (G := D.term j)
  intro a
  by_cases ha : a.1 = j
  · rw [term,ite_eq_left ha]
    exact ((h.valid a).realizes hm).loss (undo_regular j)
  rw [term,ite_eq_right ha]
  exact zero_jet m j

theorem Balanced.positive (hb : D.Balanced L Q) (j : J m) : 0 < D.den L j :=
  den_pos _ _ fun a _ => hb.ref.pos a

theorem Sound.small [NeZero m] (h : D.Sound p n) (hm : Model F p 0) (δ : ℝ) (hd : 0 < δ) :
    ∃ (L : D.Edge → ℝ) (Q : D.Edge → E m), D.Balanced L Q ∧ ‖D.coeff L‖ < δ := by
  classical
  obtain ⟨l,hl,hL⟩ := h.lengths hm
  have hs : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ j, ε < δ * D.den (l j) j :=
    eventually_all.mpr fun j => (gt_mem_nhds (mul_pos hd (den_pos _ _ (hl j))) :
      ∀ᶠ ε in 𝓝 0, ε < δ * D.den (l j) j).filter_mono nhdsWithin_le_nhds
  obtain ⟨ε,he,he'⟩ := (hs.and (show ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε from self_mem_nhdsWithin)).exists
  obtain ⟨L,Q,hb,ha,hb'⟩ := hL ε he'
  refine ⟨L,Q,hb,(pi_norm_lt_iff hd).mpr fun a => ?_⟩
  by_cases hx : D.inside a
  · simpa [coeff,hx] using hd
  have ht : L a ≤ total (auxSet D.group) L :=
    Finset.single_le_sum (f := L) (fun i _ => (hb.ref.pos i).le) (mem_aux.mpr (outside.mpr hx))
  rw [coeff,ite_eq_right hx,Real.norm_of_nonneg (div_pos (hb.ref.pos a) (hb.positive _)).le,
    div_lt_iff₀ (hb.positive _)]
  exact lt_of_le_of_lt ht (ha.trans ((he a.1).trans_le
    (mul_le_mul_of_nonneg_left (den_mono a.1 (hb' a.1)) hd.le)))

theorem Sound.realization [NeZero m] {r ε : ℝ} {k : ℕ} (h : D.Sound p n) (hi : Inputs m r k ε p) :
    ∃ (L : D.Edge → ℝ) (Q : D.Edge → E m) (F : Gauge (m+1)), D.Balanced L Q ∧
      Model F p (D.repair (D.coeff L)) ∧ Close k ε F := by
  obtain ⟨G,hG⟩ := hi.base
  have hv := hi.vary (H := D.repair) (h.admissible hG)
  obtain ⟨δ,hδ,hd⟩ := Metric.mem_nhds_iff.mp hv
  obtain ⟨L,Q,hb,hs⟩ := h.small hG δ hδ
  obtain ⟨F,hm,hc⟩ := hd (show D.coeff L ∈ Metric.ball _ δ by rwa [Metric.mem_ball,dist_zero_right])
  exact ⟨L,Q,F,hb,hm,hc⟩

end Paths

end Circular
end MinkowskiBilliard
