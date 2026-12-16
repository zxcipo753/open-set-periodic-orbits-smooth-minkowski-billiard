module

public import MinkowskiBilliardLean.V3.RigidityCriteria

/-! Scalar Taylor coefficients through degree three for paths in the collision charts. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff RealInnerProductSpace
namespace MinkowskiBilliard.V3.Triangle.Isosceles



structure J (f : ℝ → ℝ) (a b c e : ℝ) : Prop where
  smooth : ContDiffAt ℝ ∞ f 0
  val : f 0 = a
  one : deriv f 0 = b
  two : deriv (deriv f) 0 = 2*c
  three : deriv (deriv (deriv f)) 0 = 6*e

theorem jets {f : ℝ → ℝ} (h : ContDiffAt ℝ ∞ f 0) :
    J f (f 0) (deriv f 0) (deriv (deriv f) 0 / 2) (deriv (deriv (deriv f)) 0 / 6) :=
  ⟨h,rfl,rfl,by ring,by ring⟩

theorem ds {f : ℝ → ℝ} (h : ContDiffAt ℝ ∞ f 0) : ContDiffAt ℝ ∞ (deriv f) 0 :=
  (h.fderiv_right (by simp)).clm_apply (contDiffAt_const (c := (1:ℝ)))

theorem df {f : ℝ → ℝ} (h : ContDiffAt ℝ ∞ f 0) : DifferentiableAt ℝ f 0 :=
  h.differentiableAt (by simp)

theorem dmul {f g : ℝ → ℝ} (h : ContDiffAt ℝ ∞ f 0) (k : ContDiffAt ℝ ∞ g 0) :
    deriv (fun t => f t * g t) =ᶠ[𝓝 0] fun t => deriv f t * g t + f t * deriv g t := by
  filter_upwards [(h.of_le (show (1:ℕ∞ω) ≤ ∞ by simp)).eventually (by simp),
    (k.of_le (show (1:ℕ∞ω) ≤ ∞ by simp)).eventually (by simp)] with t ht ht'
  exact ((ht.differentiableAt one_ne_zero).hasDerivAt.fun_mul
    (ht'.differentiableAt one_ne_zero).hasDerivAt).deriv

theorem dadd {f g : ℝ → ℝ} (h : ContDiffAt ℝ ∞ f 0) (k : ContDiffAt ℝ ∞ g 0) :
    deriv (fun t => f t + g t) =ᶠ[𝓝 0] fun t => deriv f t + deriv g t := by
  filter_upwards [(h.of_le (show (1:ℕ∞ω) ≤ ∞ by simp)).eventually (by simp),
    (k.of_le (show (1:ℕ∞ω) ≤ ∞ by simp)).eventually (by simp)] with t ht ht'
  exact ((ht.differentiableAt one_ne_zero).hasDerivAt.add
    (ht'.differentiableAt one_ne_zero).hasDerivAt).deriv

theorem ddmul {f g : ℝ → ℝ} (h : ContDiffAt ℝ ∞ f 0) (k : ContDiffAt ℝ ∞ g 0) :
    deriv (deriv (fun t => f t * g t)) =ᶠ[𝓝 0] fun t =>
      (deriv (deriv f) t * g t + deriv f t * deriv g t) +
      (deriv f t * deriv g t + f t * deriv (deriv g) t) := by
  apply (dmul h k).deriv.trans
  apply (dadd ((ds h).mul k) (h.mul (ds k))).trans
  filter_upwards [dmul (ds h) k,dmul h (ds k)] with t ht ht'
  exact congrArg₂ (· + ·) ht ht'

namespace J
variable {f g : ℝ → ℝ} {a b c e x y z w : ℝ}

theorem unique (h : J f a b c e) (k : J f x y z w) : a = x ∧ b = y ∧ c = z ∧ e = w :=
  ⟨h.val.symm.trans k.val,h.one.symm.trans k.one,by linarith [h.two,k.two],by linarith [h.three,k.three]⟩

theorem congr (h : J f a b c e) (he : g =ᶠ[𝓝 0] f) : J g a b c e :=
  ⟨h.smooth.congr_of_eventuallyEq he,he.eq_of_nhds.trans h.val,he.deriv_eq.trans h.one,
    he.deriv.deriv_eq.trans h.two,he.deriv.deriv.deriv_eq.trans h.three⟩

theorem const (a : ℝ) : J (fun _ => a) a 0 0 0 := by
  refine ⟨contDiffAt_const,rfl,?_,?_,?_⟩ <;> simp

theorem add (h : J f a b c e) (k : J g x y z w) :
    J (fun t => f t + g t) (a+x) (b+y) (c+z) (e+w) := by
  have hh := dadd h.smooth k.smooth
  have ht := hh.deriv.trans (dadd (ds h.smooth) (ds k.smooth))
  have hu := ht.deriv.trans (dadd (ds (ds h.smooth)) (ds (ds k.smooth)))
  exact ⟨h.smooth.add k.smooth,congrArg₂ (· + ·) h.val k.val,
    hh.eq_of_nhds.trans (congrArg₂ (· + ·) h.one k.one),
    ht.eq_of_nhds.trans (by rw [h.two,k.two];ring),
    hu.eq_of_nhds.trans (by rw [h.three,k.three];ring)⟩

theorem mul (h : J f a b c e) (k : J g x y z w) :
    J (fun t => f t * g t) (a*x) (b*x+a*y) (c*x+b*y+a*z) (e*x+c*y+b*z+a*w) := by
  have H := h.smooth
  have K := k.smooth
  refine ⟨H.mul K,congrArg₂ (· * ·) h.val k.val,?_,?_,?_⟩
  · rw [(dmul H K).eq_of_nhds,h.one,k.one,h.val,k.val]
  · rw [(ddmul H K).eq_of_nhds,h.two,k.two,h.one,k.one,h.val,k.val];ring
  rw [(ddmul H K).deriv_eq,
    (dadd (((ds (ds H)).mul K).add ((ds H).mul (ds K)))
      (((ds H).mul (ds K)).add (H.mul (ds (ds K))))).eq_of_nhds,
    (dadd ((ds (ds H)).mul K) ((ds H).mul (ds K))).eq_of_nhds,
    (dadd ((ds H).mul (ds K)) (H.mul (ds (ds K)))).eq_of_nhds,
    (dmul (ds (ds H)) K).eq_of_nhds,(dmul (ds H) (ds K)).eq_of_nhds,
    (dmul H (ds (ds K))).eq_of_nhds,h.three,k.three,h.two,k.two,h.one,k.one,h.val,k.val]
  ring

theorem scale (h : J f a b c e) (t : ℝ) :
    J (fun s => t * f s) (t*a) (t*b) (t*c) (t*e) := by
  simpa only [zero_mul,zero_add,add_zero] using (const t).mul h

theorem sub (h : J f a b c e) (k : J g x y z w) :
    J (fun t => f t - g t) (a-x) (b-y) (c-z) (e-w) := by
  simpa only [neg_one_mul,sub_eq_add_neg] using h.add (k.scale (-1))

theorem sq (h : J f a b c e) :
    J (fun t => f t ^ 2) (a^2) (2*a*b) (b^2+2*a*c) (2*a*e+2*b*c) := by
  rw [show 2*a*b = b*a+a*b by ring,show b^2+2*a*c = c*a+b*b+a*c by ring,
    show 2*a*e+2*b*c = e*a+c*b+b*c+a*e by ring]
  simp only [pow_two]
  exact h.mul h

end J

end MinkowskiBilliard.V3.Triangle.Isosceles
