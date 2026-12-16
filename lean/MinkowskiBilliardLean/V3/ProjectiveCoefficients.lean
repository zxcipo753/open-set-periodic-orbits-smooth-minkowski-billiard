module

public import MinkowskiBilliardLean.V3.ProjectiveTangency

/-! Fifth-order tangency of the projective field on a normalized source graph. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff
namespace MinkowskiBilliard.V3.Planar.Projective

def field (g : ℝ → ℝ) (x y z B r u t : ℝ) :=
  B*g t + (r*t + u*g t)*(y-g t) -
  deriv g t * (z+B*t+(r*t+u*g t)*(x-t))

structure Normalized (g : ℝ → ℝ) (b c d : ℝ) : Prop where
  smooth : ContDiffAt ℝ ∞ g 0
  base : g 0 = 0
  tangent : iteratedDeriv 1 g 0 = 0
  two : iteratedDeriv 2 g 0 = 2
  three : iteratedDeriv 3 g 0 = 0
  four : iteratedDeriv 4 g 0 = 24*b
  five : iteratedDeriv 5 g 0 = 120*c
  six : iteratedDeriv 6 g 0 = 720*d

variable {g : ℝ → ℝ} {b c d x y z B r u : ℝ}

theorem field_coeff (hg : ContDiffAt ℝ ∞ g 0) (m : ℕ) :
    iteratedDeriv m (field g x y z B r u) 0 =
      B * iteratedDeriv m g 0 +
        ∑ i ∈ Finset.range (m+1), (m.choose i : ℝ) *
          (r * iteratedDeriv i id (0:ℝ) + u * iteratedDeriv i g 0) *
          ((if m-i = 0 then y else 0) - iteratedDeriv (m-i) g 0) -
        ∑ i ∈ Finset.range (m+1), (m.choose i : ℝ) * iteratedDeriv (i+1) g 0 *
          (((if m-i = 0 then z else 0) + B * iteratedDeriv (m-i) id (0:ℝ)) +
            ∑ j ∈ Finset.range (m-i+1), ((m-i).choose j : ℝ) *
              (r * iteratedDeriv j id (0:ℝ) + u * iteratedDeriv j g 0) *
              ((if m-i-j = 0 then x else 0) - iteratedDeriv (m-i-j) id (0:ℝ))) := by
  have hd : ContDiffAt ℝ ∞ (deriv g) 0 :=
    (hg.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const
  have h (n : ℕ) : ContDiffAt ℝ (n : ℕ∞ω) g 0 := hg.of_le (by simp)
  have hL (n : ℕ) : ContDiffAt ℝ (n : ℕ∞ω) (fun t => r*t+u*g t) 0 :=
    (contDiffAt_const.mul contDiffAt_id).add (contDiffAt_const.mul (h n))
  have hR (n : ℕ) : ContDiffAt ℝ (n : ℕ∞ω) (fun t => z+B*t+(r*t+u*g t)*(x-t)) 0 :=
    (contDiffAt_const.add (contDiffAt_const.mul contDiffAt_id)).add
      ((hL n).mul (contDiffAt_const.sub contDiffAt_id))
  unfold field
  rw [iteratedDeriv_fun_sub ((contDiffAt_const.mul (h m)).add
      ((hL m).mul (contDiffAt_const.sub (h m)))) ((hd.of_le (by simp)).mul (hR m)),
    iteratedDeriv_fun_add (contDiffAt_const.mul (h m)) ((hL m).mul (contDiffAt_const.sub (h m))),
    iteratedDeriv_fun_mul (hL m) (contDiffAt_const.sub (h m)),
    iteratedDeriv_fun_mul (hd.of_le (by simp)) (hR m)]
  have hi (n : ℕ) : ContDiffAt ℝ (n : ℕ∞ω) (fun t : ℝ => t) 0 := contDiffAt_id
  have hl (n : ℕ) : iteratedDeriv n (fun t => r*t+u*g t) 0 =
      r * iteratedDeriv n id (0:ℝ) + u * iteratedDeriv n g 0 := by
    rw [iteratedDeriv_fun_add (contDiffAt_const.mul (hi n)) (contDiffAt_const.mul (h n)),
      iteratedDeriv_const_mul_field,iteratedDeriv_const_mul_field]
    rfl
  have hr (n : ℕ) : iteratedDeriv n (fun t => z+B*t+(r*t+u*g t)*(x-t)) 0 =
      ((if n = 0 then z else 0) + B * iteratedDeriv n id (0:ℝ)) +
      ∑ j ∈ Finset.range (n+1), (n.choose j : ℝ) *
        (r * iteratedDeriv j id (0:ℝ) + u * iteratedDeriv j g 0) *
        ((if n-j = 0 then x else 0) - iteratedDeriv (n-j) id (0:ℝ)) := by
    rw [iteratedDeriv_fun_add (contDiffAt_const.add (contDiffAt_const.mul (hi n)))
      ((hL n).mul (contDiffAt_const.sub (hi n))),
      iteratedDeriv_fun_add contDiffAt_const (contDiffAt_const.mul (hi n)),
      iteratedDeriv_fun_mul (hL n) (contDiffAt_const.sub (hi n))]
    simp only [hl,fun j => iteratedDeriv_fun_sub (f := fun _ => x) contDiffAt_const (hi j),iteratedDeriv_const]
    rw [iteratedDeriv_const_mul_field]
    rfl
  simp only [hl,hr,fun n => iteratedDeriv_fun_sub (f := fun _ => y) contDiffAt_const (h n),
    iteratedDeriv_const,iteratedDeriv_const_mul_field,← iteratedDeriv_succ']

set_option maxHeartbeats 1500000 in
theorem constraints_of_field (hg : Normalized g b c d) (hz : z ≠ 0)
    (he : ∀ m ≤ 5, iteratedDeriv m (field g x y z B r u) 0 = 0) :
    Constraints b c d x y := by
  refine ⟨z,B,r,u,hz,?_,?_,?_,?_,?_⟩
  · have h := he 1 (by decide)
    rw [field_coeff hg.smooth] at h
    norm_num [Finset.sum_range_succ,Nat.choose,iteratedDeriv_id,hg.base,hg.tangent,hg.two,
      hg.three,hg.four,hg.five,hg.six] at h
    linear_combination h / 1
  · have h := he 2 (by decide)
    rw [field_coeff hg.smooth] at h
    norm_num [Finset.sum_range_succ,Nat.choose,iteratedDeriv_id,hg.base,hg.tangent,hg.two,
      hg.three,hg.four,hg.five,hg.six] at h
    linear_combination h / 2
  · have h := he 3 (by decide)
    rw [field_coeff hg.smooth] at h
    norm_num [Finset.sum_range_succ,Nat.choose,iteratedDeriv_id,hg.base,hg.tangent,hg.two,
      hg.three,hg.four,hg.five,hg.six] at h
    linear_combination h / 6
  · have h := he 4 (by decide)
    rw [field_coeff hg.smooth] at h
    norm_num [Finset.sum_range_succ,Nat.choose,iteratedDeriv_id,hg.base,hg.tangent,hg.two,
      hg.three,hg.four,hg.five,hg.six] at h
    linear_combination h / 24
  · have h := he 5 (by decide)
    rw [field_coeff hg.smooth] at h
    norm_num [Finset.sum_range_succ,Nat.choose,iteratedDeriv_id,hg.base,hg.tangent,hg.two,
      hg.three,hg.four,hg.five,hg.six] at h
    linear_combination h / 120

end MinkowskiBilliard.V3.Planar.Projective
