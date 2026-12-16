module

public import MinkowskiBilliardLean.V3.EdgeTransport

@[expose] public section
noncomputable section
open Set Filter Topology Function Real
open scoped ContDiff RealInnerProductSpace
namespace MinkowskiBilliard.V3.Triangle.Regular.Edge

open Tilt

def ta (p : Track 2) (_ : ℝ) := tangentField p.A 1 0
def tb (p : Track 2) (t : ℝ) := tangentField p.B 1 (p.γ t)
def tc (p : Track 2) (t : ℝ) := tangentField p.C 1 (p.δ t)
def ref (p : Track 2) (_ : ℝ) := p.z.dir 0
def nn (p : Track 2) := ev (N p) (ref p)
def aa (p : Track 2) := cr (ref p) (ta p) 0

theorem through {Ω : Set Plane} {F : Gauge 2} {a b c : State 2}
    {A : Wall Ω a.1} {B : Wall Ω b.1} {C : Wall Ω c.1} {P : Two 2 → Three 2}
    (hF : SmoothNorm F) (ha : Step F Ω a b) (hb : Step F Ω b c) (hc : Step F Ω c a)
    (h : Stationary F A B C P 0 2) {γ : ℝ → Two 2} (hd : ContDiffAt ℝ ∞ γ 0)
    (hz : γ 0 = 0) :
    VanishThrough (fun t => impulse F A B C P (γ t) (tangentField A 1 (P (γ t)).1)) 0 2 := by
  have ht : ContDiffAt ℝ ∞ (tangentField A 1) (P 0).1 := by rw [h.base];exact tangentField_smooth _ _
  have hs := (h.impulse_smooth hF ha hc).clm_apply (ht.comp (f := fun q => (P q).1) 0 h.smooth.fst)
  have hv := h.tangent_jet hF ha hb hc 1
  rw [← hz] at hs hv
  exact hv.comp hs hd

variable (p : Track 2)

theorem vanishA : VanishThrough (ev (N p) (ta p)) 0 2 := by
  apply (through p.norm p.ab p.bc p.ca p.stat (γ := fun t => (0,p.γ t))
    (contDiffAt_const.prodMk p.diff) (by rw [p.base];rfl)).congr
  filter_upwards with t
  rw [ev,n_eq];rfl

theorem vanishB : VanishThrough (ev (B p) (tb p)) 0 2 := by
  apply (through p.norm p.bc p.ca p.ab (p.stat.cycle p.norm p.ab p.bc p.ca)
    (γ := fun t => (0,p.γ t)) (contDiffAt_const.prodMk p.diff) (by rw [p.base];rfl)).congr
  filter_upwards with t
  change (momentum p.F (p.B.pt (p.γ t)-p.A.pt 0)-_) _ = _
  rw [p.A.base];rfl

theorem vanishC : VanishThrough (ev (C p) (tc p)) 0 2 := by
  apply (through p.norm p.ca p.ab p.bc
    ((p.stat.cycle p.norm p.ab p.bc p.ca).cycle p.norm p.bc p.ca p.ab)
    (γ := fun t => (0,p.γ t)) (contDiffAt_const.prodMk p.diff) (by rw [p.base];rfl)).congr
  filter_upwards with t
  change (_ - momentum p.F (p.A.pt 0-p.C.pt (p.δ t))) _ = _
  rw [p.A.base];rfl

theorem jumpS {F : Gauge 2} (hf : SmoothNorm F) (x y : Side 2) :
    ContDiffAt ℝ ∞ (jump F x y) 0 :=
  ((show ContDiffAt ℝ ∞ (momentum F) (x.edge 0) from
    (hf.2.2 _ x.nz).1.fderiv_right (by simp)).comp 0 x.smooth).sub
      ((show ContDiffAt ℝ ∞ (momentum F) (y.edge 0) from
    (hf.2.2 _ y.nz).1.fderiv_right (by simp)).comp 0 y.smooth)

theorem lenS (x : Side 2) : ContDiffAt ℝ ∞ x.len 0 := x.smooth.norm ℝ x.nz
theorem radS {F : Gauge 2} (hf : SmoothNorm F) (x : Side 2) : ContDiffAt ℝ ∞ (rad F x) 0 := by
  have h := direction_smooth x
  have k := R.contDiff.contDiffAt.comp 0 h
  exact (((H_smooth hf x.dn).comp 0 h).clm_apply k).clm_apply k

theorem tbS : ContDiffAt ℝ ∞ (tb p) 0 := by
  have h := tangentField_smooth p.B 1
  rw [← p.base] at h
  exact h.comp 0 p.diff

theorem tcS : ContDiffAt ℝ ∞ (tc p) 0 := by
  have h := tangentField_smooth p.C 1
  rw [← p.zero] at h
  exact h.comp 0 p.diffδ

theorem block {F : Gauge 2} (hf : SmoothNorm F) (x : Side 2) :
    ∀ᶠ t in 𝓝 0, ∀ u v, H F (x.edge t) u v =
      rad F x t * ⟪R (x.dir t),u⟫ * ⟪R (x.dir t),v⟫ / x.len t := by
  filter_upwards [unit_near x,x.matrix_eq hf,x.lenD.continuousAt.eventually_ne x.pos.ne'] with t ht he hn u v
  rw [eq_div_iff hn,mul_comm,← smul_eq_mul,← smul_apply,← smul_apply,← he,matrix hf ht];rfl

theorem aaN : aa p ≠ 0 := by
  have hh := mixed_scalar_ne p.norm p.dom p.ca p.C p.A
  rw [← p.baseZ,(block p.norm p.z).self_of_nhds] at hh
  intro h
  change ⟪R (p.z.dir 0),tangentField p.A 1 0⟫ = 0 at h
  rw [h,mul_zero,zero_mul,zero_div] at hh
  exact hh rfl

theorem transverse : cr p.y.dir (tb p) 0 ≠ 0 ∧ cr p.y.dir (tc p) 0 ≠ 0 := by
  have hh := mixed_scalar_ne p.norm p.dom p.bc p.B p.C
  rw [← p.baseY,(block p.norm p.y).self_of_nhds] at hh
  unfold cr tb tc
  rw [p.base,p.zero]
  constructor <;> intro h <;> apply hh <;> simp [h]

theorem incoming : ∃ d : ℝ, d ≠ 0 ∧ p.c.2 = d • p.z.dir 0 := by
  obtain ⟨t,ht,he,-⟩ := p.ca.2.1.2
  refine ⟨p.z.len 0/t,(div_pos p.z.pos ht).ne',?_⟩
  rw [div_eq_inv_mul,mul_smul,p.z.expand,p.baseZ,he,add_sub_cancel_left,inv_smul_smul₀ ht.ne']

theorem nnN : nn p 0 ≠ 0 := by
  obtain ⟨d,-,hd⟩ := incoming p
  have h := n_pos p
  rw [hd,map_smul,smul_eq_mul] at h
  exact right_ne_zero_of_mul h.ne'

end MinkowskiBilliard.V3.Triangle.Regular.Edge
