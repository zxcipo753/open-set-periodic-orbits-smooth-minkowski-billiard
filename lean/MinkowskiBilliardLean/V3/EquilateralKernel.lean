module

public import MinkowskiBilliardLean.V3.EquilateralVariation

/-! The kernel is a graph over the first two contacts. The sum of the
three transverse velocities and the sum of their angular rates both vanish. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff RealInnerProductSpace
namespace MinkowskiBilliard.V3.Triangle.Equilateral

variable {d : ℕ} {a b c : V d} {F : Gauge d}

def closeVelocity (a b u v : V d) :=
  (2 * ⟪b,u⟫) • b + (2 * ⟪a,v⟫) • a - u - v

theorem Frame.closing (h : Frame a b c) {u v : V d} (hu : ⟪a,u⟫ = 0) (hv : ⟪b,v⟫ = 0) :
    ⟪c,closeVelocity a b u v⟫ = 0 ∧
    ⟪a,closeVelocity a b u v⟫ = -⟪b,u⟫ - ⟪c,v⟫ := by
  simp only [closeVelocity,inner_add_right,inner_sub_right,real_inner_smul_right,h.unit,
    h.ca,h.ab,h.third hu,h.rot.third hv,hu,real_inner_comm b c,h.bc]
  constructor <;> ring

theorem Frame.jump_accel (h : Frame a b c) (p q r : V d) :
    ⟪b-a,q-p⟫ + ⟪c-b,r-q⟫ + ⟪a-c,p-r⟫ =
      3 * (⟪a,p⟫ + ⟪b,q⟫ + ⟪c,r⟫) := by
  rw [show c = -(a+b) from eq_neg_of_add_eq_zero_right h.sum]
  simp only [inner_sub_right,inner_sub_left,inner_neg_left,inner_add_left]
  ring

theorem Frame.side_rate (h : Frame a b c) {u v : V d} (hu : ⟪a,u⟫ = 0) (hv : ⟪b,v⟫ = 0) :
    ⟪b-a,v-u⟫ = ⟪c,v⟫ - ⟪b,u⟫ := by
  rw [inner_sub_left,inner_sub_right,inner_sub_right,hu,hv,h.rot.third hv]
  ring

set_option maxHeartbeats 800000 in
theorem Frame.cancel (h : Frame a b c) (hF : SmoothNorm F) (he : (F : V d → ℝ) = norm)
    {u v w x y z p q r : V d}
    (hu : ⟪a,u⟫ = 0) (hv : ⟪b,v⟫ = 0) (hw : ⟪c,w⟫ = 0)
    (hx : ⟪a,x⟫ = 0) (hy : ⟪b,y⟫ = 0) (hz : ⟪c,z⟫ = 0)
    (hp : ⟪a,p⟫ = ⟪b,u⟫ * ⟪b,x⟫ - ⟪u,x⟫)
    (hq : ⟪b,q⟫ = ⟪c,v⟫ * ⟪c,y⟫ - ⟪v,y⟫)
    (hr : ⟪c,r⟫ = ⟪a,w⟫ * ⟪a,z⟫ - ⟪w,z⟫)
    (hclose : w = closeVelocity a b u v) :
    edgeForm F (b-a) (v-u) (y-x) (q-p) + edgeForm F (c-b) (w-v) (z-y) (r-q) +
      edgeForm F (a-c) (u-w) (x-z) (p-r) = 0 := by
  have hs : ⟪u+v+w,x+y+z⟫ =
      2 * (⟪b,u⟫ * ⟪b,x⟫ + ⟪c,v⟫ * ⟪c,y⟫ + ⟪a,w⟫ * ⟪a,z⟫) := by
    rw [hclose,(h.closing hu hv).2,
      show u+v+closeVelocity a b u v = (2 * ⟪b,u⟫) • b + (2 * ⟪a,v⟫) • a by
        unfold closeVelocity; abel]
    simp only [inner_add_left,real_inner_smul_left,inner_add_right,hx,hy,
      h.rot.third hv,h.rot.third hy,h.rot.rot.third hz]
    ring
  have hs' : ⟪a,w⟫ = -⟪b,u⟫ - ⟪c,v⟫ := hclose.symm ▸ (h.closing hu hv).2
  apply mul_left_cancel₀ (show Real.sqrt 3 ≠ 0 by positivity)
  rw [mul_add,mul_add,mul_zero,edge_form hF he h.edge,edge_form hF he h.rot.edge,
    edge_form hF he h.rot.rot.edge,h.side_rate hu hv,h.side_rate hx hy,
    h.rot.side_rate hv hw,h.rot.side_rate hy hz,h.rot.rot.side_rate hw hu,
    h.rot.rot.side_rate hz hx]
  have ht := h.jump_accel p q r
  rw [hp,hq,hr,hs'] at ht
  rw [hs'] at hs ⊢
  simp only [inner_add_left,inner_add_right] at hs
  simp only [inner_sub_left,inner_sub_right] at ht ⊢
  linear_combination ht - hs

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem Frame.vanish (h : Frame a b c) (hF : SmoothNorm F) (he : (F : V d → ℝ) = norm)
    {X Y Z : E → V d} (hx : ContDiffAt ℝ ∞ X 0) (hy : ContDiffAt ℝ ∞ Y 0)
    (hz : ContDiffAt ℝ ∞ Z 0) (ha : X 0 = a) (hb : Y 0 = b) (hc : Z 0 = c)
    (hX : ∀ᶠ t in 𝓝 0, X t ∈ frontier (table a b c))
    (hY : ∀ᶠ t in 𝓝 0, Y t ∈ frontier (table a b c))
    (hZ : ∀ᶠ t in 𝓝 0, Z t ∈ frontier (table a b c))
    (u : E) (hu : fderiv ℝ Z 0 u = closeVelocity a b (fderiv ℝ X 0 u) (fderiv ℝ Y 0 u)) :
    second (fun t => F (Y t-X t) + F (Z t-Y t) + F (X t-Z t)) u = 0 := by
  have hn : Y 0 - X 0 ≠ 0 := norm_ne_zero_iff.mp (by rw [ha,hb,h.edge]; positivity)
  have hm : Z 0 - Y 0 ≠ 0 := norm_ne_zero_iff.mp (by rw [hb,hc,h.rot.edge]; positivity)
  have hl : X 0 - Z 0 ≠ 0 := norm_ne_zero_iff.mp (by rw [ha,hc,h.rot.rot.edge]; positivity)
  have sx : ContDiffAt ℝ ∞ (fun t => F (Y t-X t)) 0 := (hF.2.2 _ hn).1.comp 0 (hy.sub hx)
  have sy : ContDiffAt ℝ ∞ (fun t => F (Z t-Y t)) 0 := (hF.2.2 _ hm).1.comp 0 (hz.sub hy)
  have sz : ContDiffAt ℝ ∞ (fun t => F (X t-Z t)) 0 := (hF.2.2 _ hl).1.comp 0 (hx.sub hz)
  apply ContinuousLinearMap.ext
  intro v
  rw [second_add (sx.add sy) sz,second_add sx sy,add_apply,add_apply,add_apply,add_apply,
    edge_variation hF hx hy hn,edge_variation hF hy hz hm,edge_variation hF hz hx hl,
    ha,hb,hc,zero_apply]
  obtain ⟨h1,h2,h3⟩ := h.boundary hx ha hX u v
  obtain ⟨h4,h5,h6⟩ := h.rot.boundary hy hb (by rw [table_rot]; exact hY) u v
  obtain ⟨h7,h8,h9⟩ := h.rot.rot.boundary hz hc (by rw [table_rot,table_rot]; exact hZ) u v
  exact h.cancel hF he h1 h4 h7 h2 h5 h8 h3 h6 h9 hu

end MinkowskiBilliard.V3.Triangle.Equilateral
