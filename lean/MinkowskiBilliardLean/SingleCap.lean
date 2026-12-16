module

public import MinkowskiBilliardLean.BlendFamily

/-! A two-sided conic patch has uniformly small errors of all prescribed jet orders, including at the equator. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff
namespace MinkowskiBilliard

namespace Circular

open Real

variable {d : ℕ} {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {H : P → V d → ℝ} {v x : V d} {r ε : ℝ} {k : ℕ}

open Caps Shear Smoothing

def singleCap (v : V d) (h : V d → ℝ) (x : V d) :=
  ‖x‖ + |height v x| * (h (side v x) - bowl 1 (side v x))

structure Cap (r : ℝ) (k : ℕ) (ε : ℝ) (v : V d) (h : V d → ℝ) : Prop where
  strong : Strong h
  round : ∀ y, r ≤ ‖y‖ → h y = bowl 1 y
  close : Close k ε (singleCap v h)

theorem cap_eq (hv : ‖v‖ = 1) (hx : height v x ≠ 0) (h : V d → ℝ) :
    singleCap v h x = |height v x| * h (side v x) := by
  rw [singleCap,norm_from_side hv hx]; ring

theorem cap_vanish (h : V d → ℝ) (hr : ∀ y, r ≤ ‖y‖ → h y = bowl 1 y)
    (hx : r * |height v x| < ‖base v x‖) : singleCap v h x = ‖x‖ := by
  by_cases he : height v x = 0
  · simp [singleCap,he]
  have hh : r ≤ ‖side v x‖ := by
    rw [side_norm,le_div_iff₀ (abs_pos.mpr he)]
    exact hx.le
  rw [singleCap,hr _ hh,sub_self,mul_zero,add_zero]

theorem cap_smooth (hx : x ≠ 0)
    (ho : ∀ p y, r ≤ ‖y‖ → H p y = bowl 1 y)
    (hs : ∀ y, ContDiffAt ℝ ∞ (uncurry H) (0,y)) :
    ContDiffAt ℝ ∞ (uncurry (fun p => singleCap v (H p))) (0,x) := by
  have hsnd : ContDiffAt ℝ ∞ Prod.snd ((0:P),x) := contDiffAt_snd
  have hn : ContDiffAt ℝ ∞ (fun z : P × V d => ‖z.2‖) (0,x) := hsnd.norm ℝ hx
  by_cases hh : height v x = 0
  · have ht : r * |height v x| < ‖base v x‖ := by
      rw [hh,abs_zero,mul_zero]
      exact norm_pos_iff.mpr fun h => hx (separate v x hh h)
    have he := ((continuous_const.mul (height v).continuous.abs).continuousAt.eventually_lt
      (base v).continuous.norm.continuousAt ht)
    exact hn.congr_of_eventuallyEq ((continuousAt_snd.eventually he).mono
      fun z hz => cap_vanish _ (ho z.1) hz)
  have hl : ContDiffAt ℝ ∞ (fun z : P × V d => |height v z.2|) (0,x) :=
    ((height v).contDiff.contDiffAt.comp _ hsnd).norm ℝ hh
  have ht : ContDiffAt ℝ ∞ (fun z : P × V d => side v z.2) (0,x) :=
    (coord_smooth _ hh).comp _ hsnd
  have hg : ContDiffAt ℝ ∞ (fun z : P × V d => H z.1 (side v z.2)) (0,x) :=
    ContDiffAt.comp (g := uncurry H) (f := fun z : P × V d => (z.1,side v z.2)) (0,x) (hs _) (contDiffAt_fst.prodMk ht)
  exact hn.add (hl.mul (hg.sub ((bowl_smooth one_pos).contDiffAt.comp _ ht)))

theorem local_caps (v : V d) (hr : 0 < r)
    (hs : ∀ᶠ z in 𝓝 (0:P × V d), ContDiffAt ℝ ∞ (uncurry H) z)
    (he : H 0 =ᶠ[𝓝 0] bowl 1) (k : ℕ) (hε : 0 < ε) :
    ∃ G : P → V d → ℝ, (∀ᶠ y in 𝓝 0, ∀ p, G p y = H p y) ∧
      ∀ᶠ p in 𝓝 0, Cap r k ε v (G p) := by
  obtain ⟨G,hG,hc,ho,hd,ht⟩ := blend_deform hs he hr
  have hz : singleCap v (G 0) = fun x => ‖x‖ := by ext y; simp [singleCap,hG]
  have hj := eventually_close (g := fun p => singleCap v (G p)) hz
    (fun _ hx => cap_smooth hx ho (fun y => (hd y).self_of_nhds)) k hε
  exact ⟨G,hc,(ht.and hj).mono fun _ h => ⟨h.1,ho _,h.2⟩⟩

end Circular
end MinkowskiBilliard
