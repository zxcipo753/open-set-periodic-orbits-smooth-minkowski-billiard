module

public import MinkowskiBilliardLean.V3.TriangleLimits
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc

/-! Uniform separation of the two planar derivative tests, including the
corner where both angles vanish. Clearing the determinant first removes
the uncontrolled quotient of the support perturbation by the small angle. -/

@[expose] public section
noncomputable section
open Set Filter Topology Real
namespace MinkowskiBilliard.V3.PlanarGap

def first (a t : ℝ) := -6 * cos (a*t)^2 * sinc (a*t) * t
def second (a t : ℝ) := 12 * cos (a*t) * sin (a*t)^2 - 6 * cos (a*t)^3
def left (t h : ℝ) := ((6*t-4)*(1-t) + 2*t*(1-h)) * (1-t)
def right (t h j : ℝ) := 4*(1-h)^2 - 2*j*(1-t)
def scale (t : ℝ) := 3*(1-t)^3

abbrev Data := (ℝ × ℝ) × (ℝ × ℝ)

def system (p z : Data) : Prop :=
  let a := z.1.1
  let t := z.1.2
  let h := t + (a + p.1.1) * z.2.1
  let j := (a + p.1.1) * z.2.2
  let A := first a t + p.2.1
  let C := second a t + p.2.2
  a * A * scale t + p.1.2 * left t h = 0 ∧
  a * C * scale t + p.1.2 * right t h j = 0 ∧
  A * right t h j = C * left t h

theorem closed_system : IsClosed {u : Data × Data | system u.1 u.2} := by
  unfold system first second scale left right
  dsimp only
  rw [ofPred_and,ofPred_and]
  have hs := continuous_sinc
  exact (isClosed_eq (by fun_prop) continuous_const).inter
    ((isClosed_eq (by fun_prop) continuous_const).inter (isClosed_eq (by fun_prop) (by fun_prop)))

theorem separated {a t x y : ℝ} (ha : a ∈ Icc (0:ℝ) (11/10)) (ht : t ∈ Icc (0:ℝ) (11/20)) :
    ¬ system 0 ((a,t),(x,y)) := by
  have ht' : 0 < 1-t := by linarith [ht.2]
  have hp : 0 < scale t := by unfold scale; positivity
  intro h
  simp only [system,Prod.fst_zero,Prod.snd_zero,zero_mul,add_zero] at h
  rcases ha.1.eq_or_lt with he|ha'
  · subst a
    have hn := h.2.2
    simp only [first,second,left,right,zero_mul,add_zero,sinc_zero,sin_zero,cos_zero] at hn
    have : (1-t)^3 = 0 := by linear_combination (-1/24) * hn
    exact (pow_ne_zero 3 ht'.ne') this
  have h1 := (mul_eq_zero.mp ((mul_eq_zero.mp h.1).resolve_right hp.ne')).resolve_left ha'.ne'
  have h2 := (mul_eq_zero.mp ((mul_eq_zero.mp h.2.1).resolve_right hp.ne')).resolve_left ha'.ne'
  have hab : 0 ≤ a*t := mul_nonneg ha.1 ht.1
  have hu := mul_le_mul ha.2 ht.2 ht.1 (by norm_num)
  have hc : 0 < cos (a*t) := cos_pos_of_mem_Ioo
    ⟨by linarith [Real.two_le_pi],by linarith [Real.two_le_pi]⟩
  have hs : 0 < sinc (a*t) := sinc_pos (by rw [abs_of_nonneg hab]; linarith [Real.two_le_pi])
  have hz := (mul_eq_zero.mp (show -6 * cos (a*t)^2 * sinc (a*t) * t = 0 from h1)
    ).resolve_left (mul_ne_zero (mul_ne_zero (by norm_num) (by positivity)) hs.ne')
  subst t
  norm_num [second] at h2

theorem margin (M : ℝ) : ∃ δ : ℝ, 0 < δ ∧ ∀ (p : Data), ‖p‖ < δ →
    ∀ a ∈ Icc (0:ℝ) (11/10), ∀ t ∈ Icc (0:ℝ) (11/20),
    ∀ x y : ℝ, |x| ≤ M → |y| ≤ M → ¬ system p ((a,t),(x,y)) := by
  let K : Set Data := (Icc (0:ℝ) (11/10) ×ˢ Icc (0:ℝ) (11/20)) ×ˢ
    (Icc (-M) M ×ˢ Icc (-M) M)
  have hk : IsCompact K := (isCompact_Icc.prod isCompact_Icc).prod
    (isCompact_Icc.prod isCompact_Icc)
  have hn : ∀ᶠ p in 𝓝 (0 : Data), ∀ z ∈ K, ¬ system p z := by
    apply hk.eventually_forall_of_forall_eventually
    intro z hz
    exact closed_system.isOpen_compl.eventually_mem (separated hz.1.1 hz.1.2)
  obtain ⟨δ,hδ,h⟩ := Metric.mem_nhds_iff.mp hn
  refine ⟨δ,hδ,fun p hp a ha t ht x y hx hy => ?_⟩
  exact h (Metric.mem_ball.mpr (by rwa [dist_zero_right])) ((a,t),(x,y))
    ⟨⟨ha,ht⟩,abs_le.mp hx,abs_le.mp hy⟩

end MinkowskiBilliard.V3.PlanarGap
