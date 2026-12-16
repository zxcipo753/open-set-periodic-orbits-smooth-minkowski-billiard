module

public import MinkowskiBilliardLean.V3.ThinModel

/-! A homogeneous interpolation of two quadratic norms with prescribed conic germs. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff RealInnerProductSpace
namespace MinkowskiBilliard.V3.Triangle.Isosceles



open Real

def cutoff (u : E) := smoothTransition (4 * Y u ^ 2 / ‖u‖^2 - 1)
def weight (q : ℝ × ℝ) (u : E) :=
  (1-cutoff u)*exp q.1 + cutoff u*exp q.2
def gauge (q : ℝ × ℝ) (u : E) := √(quad (weight q u) u)

theorem weight_pos (q : ℝ × ℝ) (u : E) : 0 < weight q u := by
  have hn : 0 ≤ cutoff u := smoothTransition.nonneg _
  have he : 0 ≤ 1-cutoff u := sub_nonneg.mpr (smoothTransition.le_one _)
  rcases hn.eq_or_lt with h|h
  · rw [weight,← h]; simpa using exp_pos q.1
  exact add_pos_of_nonneg_of_pos (mul_nonneg he (exp_pos _).le) (mul_pos h (exp_pos _))

theorem nonnegative {l : ℝ} (hl : 0 < l) (u : E) : 0 ≤ quad l u :=
  add_nonneg (mul_nonneg hl.le (sq_nonneg _)) (sq_nonneg _)

theorem positive {l : ℝ} (hl : 0 < l) {u : E} (hu : u ≠ 0) : 0 < quad l u := by
  by_cases h : X u = 0
  · have hy : Y u ≠ 0 := fun e => hu (coords (by rw [map_zero,h]) (by rw [map_zero,e]))
    unfold quad; positivity
  unfold quad; positivity

theorem zero_norm : gauge 0 = fun x => ‖x‖ := by
  ext u
  simp only [gauge,weight,Prod.fst_zero,Prod.snd_zero,exp_zero,mul_one,sub_add_cancel,
    quad,one_mul,← norm_sq,sqrt_sq (norm_nonneg u)]

theorem homogeneous (q : ℝ × ℝ) : Homogeneous (gauge q) := by
  intro a u
  by_cases ha : a = 0
  · simp [ha,gauge,quad]
  have he : cutoff (a • u) = cutoff u := by
    rw [cutoff,cutoff,map_smul,smul_eq_mul,norm_smul,Real.norm_eq_abs,mul_pow,mul_pow,sq_abs,
      mul_left_comm, mul_div_mul_left _ _ (pow_ne_zero 2 ha)]
  rw [gauge,gauge,show weight q (a • u) = weight q u by rw [weight,he,weight],
    show quad (weight q u) (a • u) = a^2 * quad (weight q u) u by
      simp only [quad,map_smul,smul_eq_mul]; ring,
    Real.sqrt_mul (sq_nonneg a),Real.sqrt_sq_eq_abs,Real.norm_eq_abs]

theorem cutoff_smooth {u : E} (hu : u ≠ 0) : ContDiffAt ℝ ∞ cutoff u :=
  (smoothTransition.contDiff (n := ⊤)).contDiffAt.comp u
    (((contDiffAt_const.mul (Y.contDiff.contDiffAt.pow 2)).div
      (contDiffAt_id.norm_sq ℝ) (pow_ne_zero 2 (norm_ne_zero_iff.mpr hu))).sub contDiffAt_const)

theorem gauge_smooth (q : ℝ × ℝ) (u : E) (hu : u ≠ 0) :
    ContDiffAt ℝ ∞ (uncurry gauge) (q,u) := by
  have h : ContDiffAt ℝ ∞ (fun t : (ℝ × ℝ) × E => cutoff t.2) (q,u) :=
    (cutoff_smooth hu).comp (f := Prod.snd) (q,u) contDiffAt_snd
  have hw : ContDiffAt ℝ ∞ (uncurry weight) (q,u) :=
    ((contDiffAt_const.sub h).mul contDiffAt_fst.fst.exp).add (h.mul contDiffAt_fst.snd.exp)
  have hx : ContDiffAt ℝ ∞ (fun t : (ℝ × ℝ) × E => X t.2) (q,u) :=
    X.contDiff.contDiffAt.comp _ contDiffAt_snd
  have hy : ContDiffAt ℝ ∞ (fun t : (ℝ × ℝ) × E => Y t.2) (q,u) :=
    Y.contDiff.contDiffAt.comp _ contDiffAt_snd
  exact ((hw.mul (hx.pow 2)).add (hy.pow 2)).sqrt (positive (weight_pos q u) hu).ne'

theorem eventual_norm (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ q in 𝓝 (0:ℝ × ℝ), ∃ F : Gauge 2, SmoothNorm F ∧ Circular.Close n ε F ∧
      (F : E → ℝ) = gauge q := by
  obtain ⟨G,hG,hg⟩ := Equilateral.round_exists 2
  filter_upwards [stable_norm (G := gauge) hG (zero_norm.trans hg.symm) homogeneous gauge_smooth,
    Circular.eventually_close zero_norm (gauge_smooth 0) n hε] with q h hh
  obtain ⟨F,hF,hf⟩ := h
  exact ⟨F,hF,by rwa [hf],hf⟩

end MinkowskiBilliard.V3.Triangle.Isosceles
