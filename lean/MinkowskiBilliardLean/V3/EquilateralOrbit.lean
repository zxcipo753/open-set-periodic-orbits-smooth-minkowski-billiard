module

public import MinkowskiBilliardLean.V3.EquilateralTable
public import MinkowskiBilliardLean.V3.LowerReturn

/-! The Euclidean equilateral orbit, including first hits and minimal period. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff RealInnerProductSpace
namespace MinkowskiBilliard.V3.Triangle.Equilateral

variable {d : ℕ} {a b c : V d} {F : Gauge d}

theorem round_exists (d : ℕ) : ∃ F : Gauge d, SmoothNorm F ∧ (F : V d → ℝ) = norm := by
  apply Caps.projected_norm norm_smul
  intro x hx
  exact Caps.round_profile one_pos hx (by simp)

theorem momentum_norm (he : (F : V d → ℝ) = norm) {x : V d} (hx : x ≠ 0) (v : V d) :
    ‖x‖ * momentum F x v = ⟪x,v⟫ := by
  have hd := (contDiffAt_norm (𝕜 := ℝ) (n := 1) hx).differentiableAt one_ne_zero
  have hh := DFunLike.congr_fun ((hd.hasFDerivAt.mul hd.hasFDerivAt).unique
    ((hasStrictFDerivAt_norm_sq x).hasFDerivAt.congr_of_eventuallyEq
      (Eventually.of_forall fun y => (sq ‖y‖).symm))) v
  rw [momentum,he]
  simp only [add_apply,smul_apply,smul_eq_mul,two_smul,innerSL_apply_apply] at hh
  linarith

def ray (a b : V d) := (Real.sqrt 3)⁻¹ • (b-a)
def state (a b : V d) : State d := (a,ray a b)

theorem Frame.edge (h : Frame a b c) : ‖b-a‖ = Real.sqrt 3 := by
  rw [← Real.sqrt_sq (norm_nonneg (b-a)),← real_inner_self_eq_norm_sq,
    inner_sub_left,inner_sub_right,inner_sub_right,h.next,h.unit,h.ab,real_inner_comm,h.ab]
  norm_num

theorem Frame.speed (h : Frame a b c) : ‖ray a b‖ = 1 := by
  rw [ray,norm_smul,h.edge,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ (by positivity)]

theorem Frame.outward (h : Frame a b c) :
    fderiv ℝ (localLevel (perp a b c) a) a (ray a b) < 0 := by
  rw [at_center _ h.zero,ray,real_inner_smul_right,inner_sub_right,h.ab,h.unit]
  exact mul_neg_of_pos_of_neg (by norm_num) (mul_neg_of_pos_of_neg (by positivity) (by norm_num))

theorem Frame.front (h : Frame a b c) : a ∈ frontier (table a b c) :=
  frontier_of_defining h.defining h.outward

theorem Frame.step (h : Frame a b c) (he : (F : V d → ℝ) = norm) :
    Step F (table a b c) (state a b) (state b c) := by
  have hΩ := (table_positive a b c).1
  have hB := h.rot.defining
  have hb := h.rot.front
  rw [table_rot] at hB hb
  have heq : a + Real.sqrt 3 • ray a b = b := by
    rw [ray,smul_inv_smul₀ (by positivity),add_sub_cancel]
  have hf := convex_firstFlight hΩ.1.2.2.1 hΩ.2 h.defining h.outward
    (show 0 < Real.sqrt 3 by positivity) (heq.symm ▸ hb)
  rw [heq] at hf
  refine ⟨⟨h.front,show F (ray a b) = 1 by rw [he,h.speed],_,h.defining,h.outward⟩,
    hf,show F (ray b c) = 1 by rw [he,h.rot.speed],_,hB,?_,h.rot.outward,?_⟩
  · change 0 < fderiv ℝ (localLevel (perp b c a) b) b (ray a b)
    rw [at_center _ h.rot.zero,ray,real_inner_smul_right,inner_sub_right,h.next,
      real_inner_comm,h.ab]
    positivity
  intro v hv
  change fderiv ℝ (localLevel (perp b c a) b) b v = 0 at hv
  rw [at_center _ h.rot.zero] at hv
  have hv' : ⟪b,v⟫ = 0 := by linarith
  have hz := congrArg (fun z => ⟪z,v⟫) h.sum
  simp only [inner_add_left,inner_zero_left,hv'] at hz
  have hm (x : V d) (hx : ‖x‖ = 1) : momentum F x v = ⟪x,v⟫ := by
    have hn : x ≠ 0 := norm_ne_zero_iff.mp (hx.symm ▸ one_ne_zero)
    simpa only [hx,one_mul] using momentum_norm he hn v
  change momentum F (ray a b) v = momentum F (ray b c) v
  rw [hm _ h.speed,hm _ h.rot.speed,ray,ray,real_inner_smul_left,real_inner_smul_left,
    inner_sub_left,inner_sub_left,hv']
  congr 1
  linarith

theorem Frame.triangle (h : Frame a b c) (hF : SmoothNorm F) (he : (F : V d → ℝ) = norm) :
    state a b ∈ triangles F (table a b c) := by
  let S : ℕ → State d := fun i => if i = 1 then state b c else
    if i = 2 then state c a else state a b
  have hb := h.rot.step he
  have hc := h.rot.rot.step he
  rw [table_rot] at hb
  rw [table_rot,table_rot] at hc
  have hp : Polygon F (table a b c) 3 S := by
    refine ⟨by decide,rfl,?_,?_⟩
    · intro i hi hj
      interval_cases i
      · intro e
        have ez : b = a := e
        have hh := h.edge
        rw [ez,sub_self,norm_zero] at hh
        exact (show 0 < Real.sqrt 3 by positivity).ne hh
      · intro e
        have ez : c = a := e
        have hh := h.rot.rot.edge
        rw [ez,sub_self,norm_zero] at hh
        exact (show 0 < Real.sqrt 3 by positivity).ne hh
    intro i hi
    interval_cases i
    · exact h.step he
    · exact hb
    · exact hc
  exact hp.regular hF (table_positive a b c).1.1.2.2.1

end MinkowskiBilliard.V3.Triangle.Equilateral
