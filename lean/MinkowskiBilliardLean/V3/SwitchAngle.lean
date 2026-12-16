module

public import MinkowskiBilliardLean.V3.NineClip
public import MinkowskiBilliardLean.CircularLoss

/-! General-angle switch geometry: exact action separation, analytic sine factorization,
and global smooth convex wall realization converging to the tangent hyperplane as δ → 0. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff
namespace MinkowskiBilliard.V3

open Real Smoothing

def swF (β U : ℝ) : ℝ := (cos β * sin (U - β) - (U - β) * cos U) / 2
def swFp (β U : ℝ) : ℝ := (cos β * cos (U - β) - cos U + (U - β) * sin U) / 2

@[simp] theorem swF_zero (β : ℝ) : swF β β = 0 := by simp [swF]
@[simp] theorem swFp_zero (β : ℝ) : swFp β β = 0 := by simp [swFp]

theorem hasDerivAt_sin_sub (β U : ℝ) : HasDerivAt (fun x => sin (x - β)) (cos (U - β)) U := by
  convert (hasDerivAt_sin (U - β)).comp U ((hasDerivAt_id' U).sub_const β) using 1
  · funext x; simp [sub_eq_add_neg]
  · ring

theorem hasDerivAt_cos_sub (β U : ℝ) : HasDerivAt (fun x => cos (x - β)) (-sin (U - β)) U := by
  convert (hasDerivAt_cos (U - β)).comp U ((hasDerivAt_id' U).sub_const β) using 1
  · funext x; simp [sub_eq_add_neg]
  · ring

theorem hasDerivAt_sin_add (a U : ℝ) : HasDerivAt (fun x => sin (a + x)) (cos (a + U)) U := by
  convert (hasDerivAt_sin (a + U)).comp U ((hasDerivAt_id' U).const_add a) using 1
  · funext x; rfl
  · ring

theorem hasDerivAt_cos_add (a U : ℝ) : HasDerivAt (fun x => cos (a + x)) (-sin (a + U)) U := by
  convert (hasDerivAt_cos (a + U)).comp U ((hasDerivAt_id' U).const_add a) using 1
  · funext x; rfl
  · ring

theorem hasDerivAt_tan_of_cos_ne {x : ℝ} (hc : cos x ≠ 0) :
    HasDerivAt tan (1 / cos x ^ 2) x := by
  have he : tan = fun y => sin y / cos y := funext tan_eq_sin_div_cos
  rw [he]
  convert (hasDerivAt_sin x).fun_div (hasDerivAt_cos x) hc using 1
  have h1 : cos x * cos x - sin x * -sin x = 1 := by linear_combination sin_sq_add_cos_sq x
  rw [h1]

theorem hasDerivAt_swF (β U : ℝ) : HasDerivAt (swF β) (swFp β U) U := by
  have hsub : HasDerivAt (fun x => x - β) 1 U := (hasDerivAt_id' U).sub_const β
  have h1 : HasDerivAt (fun x => cos β * sin (x - β)) (cos β * cos (U - β)) U :=
    (hasDerivAt_sin_sub β U).const_mul (cos β)
  have h2 : HasDerivAt (fun x => (x - β) * cos x) (cos U - (U - β) * sin U) U := by
    convert hsub.fun_mul (hasDerivAt_cos U) using 1
    ring
  convert (h1.fun_sub h2).div_const 2 using 1
  · funext x; rfl
  · unfold swFp; ring

theorem hasDerivAt_swFp (β U : ℝ) : HasDerivAt (swFp β) (sin U - swF β U) U := by
  have hsub : HasDerivAt (fun x => x - β) 1 U := (hasDerivAt_id' U).sub_const β
  have h1 : HasDerivAt (fun x => cos β * cos (x - β)) (-cos β * sin (U - β)) U := by
    convert (hasDerivAt_cos_sub β U).const_mul (cos β) using 1
    ring
  have h2 : HasDerivAt (fun x => (x - β) * sin x) (sin U + (U - β) * cos U) U := by
    convert hsub.fun_mul (hasDerivAt_sin U) using 1
    ring
  convert ((h1.fun_sub (hasDerivAt_cos U)).fun_add h2).div_const 2 using 1
  · funext x; rfl
  · unfold swF; ring

def swH (β t s : ℝ) : ℝ :=
  2 * sin (s - t) * swF β (s + t) + 2 * sin (s + t) * swF β (s - t)

def swD (β : ℝ) (b : Bool) (x : ℝ) : ℝ :=
  if b then cos β * (cos β - cos (β + 2 * x)) - x * sin (2 * β + 2 * x)
  else cos β ^ 2 * (cos (2 * x) - 1) + x * sin (2 * x)

theorem swH_sep (β t z : ℝ) : swH β t (β + z) = swD β false t + swD β true z := by
  unfold swH swF swD
  simp only [Bool.false_eq_true, ↓reduceIte]
  have h1 : β + z + t - β = z + t := by ring
  have h2 : β + z - t - β = z - t := by ring
  rw [h1, h2]
  have hsum : sin (β + z - t) * cos (β + z + t) + sin (β + z + t) * cos (β + z - t) =
      sin (2 * β + 2 * z) := by
    have := sin_add (β + z - t) (β + z + t)
    rw [show (β + z - t) + (β + z + t) = 2 * β + 2 * z by ring] at this
    linarith
  have hdiff : sin (β + z - t) * cos (β + z + t) - sin (β + z + t) * cos (β + z - t) =
      -sin (2 * t) := by
    have := sin_sub (β + z + t) (β + z - t)
    rw [show β + z + t - (β + z - t) = 2 * t by ring] at this
    linarith
  have hss1 : 2 * (sin (β + z - t) * sin (z + t)) = cos (β - 2 * t) - cos (β + 2 * z) := by
    have ha := cos_sub (β + z - t) (z + t)
    have hb := cos_add (β + z - t) (z + t)
    rw [show β + z - t - (z + t) = β - 2 * t by ring] at ha
    rw [show β + z - t + (z + t) = β + 2 * z by ring] at hb
    linarith
  have hss2 : 2 * (sin (β + z + t) * sin (z - t)) = cos (β + 2 * t) - cos (β + 2 * z) := by
    have ha := cos_sub (β + z + t) (z - t)
    have hb := cos_add (β + z + t) (z - t)
    rw [show β + z + t - (z - t) = β + 2 * t by ring] at ha
    rw [show β + z + t + (z - t) = β + 2 * z by ring] at hb
    linarith
  have hcc : cos (β - 2 * t) + cos (β + 2 * t) = 2 * cos β * cos (2 * t) := by
    rw [cos_sub, cos_add]; ring
  linear_combination (cos β / 2) * (hss1 + hss2 + hcc) - z * hsum - t * hdiff

theorem swD_zero (β : ℝ) (b : Bool) : swD β b 0 = 0 := by
  cases b <;> simp [swD]

theorem swD_analytic (β : ℝ) (b : Bool) : AnalyticAt ℝ (fun x => swD β b (x / 2)) 0 := by
  cases b
  · have he : (fun x : ℝ => swD β false (x / 2)) =
        fun x => cos β ^ 2 * (cos x - 1) + (x / 2) * sin x := by
      funext x
      simp only [swD, Bool.false_eq_true, ↓reduceIte, mul_div_cancel₀ x (two_ne_zero : (2 : ℝ) ≠ 0)]
    rw [he]
    exact (analyticAt_const.mul (analyticAt_cos.sub analyticAt_const)).add
      ((analyticAt_id.div analyticAt_const two_ne_zero).mul analyticAt_sin)
  · have he : (fun x : ℝ => swD β true (x / 2)) =
        fun x => cos β * (cos β - cos (β + x)) - (x / 2) * sin (2 * β + x) := by
      funext x
      simp only [swD, ↓reduceIte, mul_div_cancel₀ x (two_ne_zero : (2 : ℝ) ≠ 0)]
    rw [he]
    have hc1 : AnalyticAt ℝ (fun x => cos (β + x)) 0 := by
      have : (fun x => cos (β + x)) = fun x => cos β * cos x - sin β * sin x := by
        funext x; exact cos_add β x
      rw [this]
      exact (analyticAt_const.mul analyticAt_cos).sub (analyticAt_const.mul analyticAt_sin)
    have hs1 : AnalyticAt ℝ (fun x => sin (2 * β + x)) 0 := by
      have : (fun x => sin (2 * β + x)) = fun x => sin (2 * β) * cos x + cos (2 * β) * sin x := by
        funext x; exact sin_add (2 * β) x
      rw [this]
      exact (analyticAt_const.mul analyticAt_cos).add (analyticAt_const.mul analyticAt_sin)
    exact (analyticAt_const.mul (analyticAt_const.sub hc1)).sub
      ((analyticAt_id.div analyticAt_const two_ne_zero).mul hs1)

theorem swD_half_deriv (β : ℝ) (b : Bool) :
    deriv (fun x => swD β b (x / 2)) =
      fun x => if b then cos β * sin (β + x) - sin (2 * β + x) / 2 - x * cos (2 * β + x) / 2
               else sin β ^ 2 * sin x + x * cos x / 2 - sin x / 2 := by
  ext x
  have hx := hasDerivAt_id' x
  cases b
  · have he : (fun y : ℝ => swD β false (y / 2)) =
        fun y => cos β ^ 2 * (cos y - 1) + (y / 2) * sin y := by
      funext y
      simp only [swD, Bool.false_eq_true, ↓reduceIte, mul_div_cancel₀ y (two_ne_zero : (2 : ℝ) ≠ 0)]
    rw [he]
    have hd : HasDerivAt (fun y : ℝ => cos β ^ 2 * (cos y - 1) + (y / 2) * sin y)
        (cos β ^ 2 * (-sin x) + (1 / 2) * sin x + (x / 2) * cos x) x := by
      convert (((hasDerivAt_cos x).sub_const 1).const_mul (cos β ^ 2)).fun_add
        ((hx.div_const 2).fun_mul (hasDerivAt_sin x)) using 1
      ring
    rw [hd.deriv]
    simp only [Bool.false_eq_true, ↓reduceIte]
    linear_combination -sin x * sin_sq_add_cos_sq β
  · have he : (fun y : ℝ => swD β true (y / 2)) =
        fun y => cos β * (cos β - cos (β + y)) - (y / 2) * sin (2 * β + y) := by
      funext y
      simp only [swD, ↓reduceIte, mul_div_cancel₀ y (two_ne_zero : (2 : ℝ) ≠ 0)]
    rw [he]
    have hc1 := hasDerivAt_cos_add β x
    have hs1 := hasDerivAt_sin_add (2 * β) x
    have hd : HasDerivAt (fun y : ℝ => cos β * (cos β - cos (β + y)) - (y / 2) * sin (2 * β + y))
        (cos β * sin (β + x) - sin (2 * β + x) / 2 - x * cos (2 * β + x) / 2) x := by
      convert (((hasDerivAt_const x (cos β)).fun_sub hc1).const_mul (cos β)).fun_sub
        ((hx.div_const 2).fun_mul hs1) using 1
      ring
    exact hd.deriv

theorem swD_half_deriv_zero (β : ℝ) (b : Bool) :
    deriv (fun x => swD β b (x / 2)) 0 = 0 := by
  rw [swD_half_deriv]
  cases b
  · simp
  · simp [sin_two_mul]
    ring

theorem swD_half_second_zero (β : ℝ) (b : Bool) :
    iteratedDeriv 2 (fun x => swD β b (x / 2)) 0 = sin β ^ 2 := by
  rw [iteratedDeriv_succ, iteratedDeriv_one, swD_half_deriv]
  have hx := hasDerivAt_id' (0 : ℝ)
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hd : HasDerivAt (fun x : ℝ => sin β ^ 2 * sin x + x * cos x / 2 - sin x / 2)
        (sin β ^ 2 * cos 0 + (1 * cos 0 + 0 * (-sin 0)) / 2 - cos 0 / 2) 0 :=
      (((hasDerivAt_sin 0).const_mul (sin β ^ 2)).fun_add
        ((hx.fun_mul (hasDerivAt_cos 0)).div_const 2)).fun_sub ((hasDerivAt_sin 0).div_const 2)
    rw [hd.deriv]
    norm_num
  · simp only [↓reduceIte]
    have hs1 := hasDerivAt_sin_add β 0
    have hs2 := hasDerivAt_sin_add (2 * β) 0
    have hc2 := hasDerivAt_cos_add (2 * β) 0
    have hd : HasDerivAt
        (fun x : ℝ => cos β * sin (β + x) - sin (2 * β + x) / 2 - x * cos (2 * β + x) / 2)
        (cos β * cos (β + 0) - cos (2 * β + 0) / 2 - (1 * cos (2 * β + 0) + 0 * (-sin (2 * β + 0))) / 2) 0 :=
      ((hs1.const_mul (cos β)).fun_sub (hs2.div_const 2)).fun_sub ((hx.fun_mul hc2).div_const 2)
    rw [hd.deriv]
    simp only [add_zero, one_mul, zero_mul, cos_two_mul]
    linear_combination -sin_sq_add_cos_sq β

theorem swD_smooth_division (β : ℝ) (b : Bool) :
    ∃ g : ℝ → ℝ, g 0 = sin β ^ 2 / 2 ∧
      ∀ᶠ x in 𝓝 (0 : ℝ), ContDiffAt ℝ ∞ g x ∧ swD β b (arcsin x / 2) = x ^ 2 * g x := by
  obtain ⟨G, hG, he⟩ := (swD_analytic β b).exists_eq_sum_add_pow_mul 3
  have hG0 : ∀ x, swD β b (x / 2) = x ^ 2 * (sin β ^ 2 / 2 + x * G x) := by
    intro x
    rw [he]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      iteratedDeriv_zero, iteratedDeriv_one, swD_half_deriv_zero,
      swD_half_second_zero, Nat.factorial]
    norm_num [swD_zero]
    ring
  obtain ⟨H, hH, hH0, hh⟩ := Circular.sin_factor
  have hp : H 0 ≠ 0 := hH0.trans_ne one_ne_zero
  have ht : Tendsto arcsin (𝓝 0) (𝓝 0) := by simpa using continuous_arcsin.tendsto 0
  let Fg := fun x => (sin β ^ 2 / 2 + arcsin x * G (arcsin x)) / H (arcsin x) ^ 2
  refine ⟨Fg, by simp [Fg, hH0], ?_⟩
  filter_upwards [ht.eventually hG.eventually_analyticAt, ht.eventually hH.eventually_analyticAt,
    ht.eventually (hH.continuousAt.eventually_ne hp),
    Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1)] with x hg' hh' hne hx
  have hd : ContDiffAt ℝ ∞ arcsin x := contDiffAt_arcsin hx.1.ne' hx.2.ne
  refine ⟨(contDiffAt_const.add (hd.mul (hg'.contDiffAt.comp x hd))).div
    ((hh'.contDiffAt.comp x hd).pow 2) (pow_ne_zero _ hne), ?_⟩
  have hx' : x = arcsin x * H (arcsin x) := (sin_arcsin hx.1.le hx.2.le).symm.trans (hh _)
  rw [hG0 (arcsin x)]
  dsimp only [Fg]
  conv_rhs => lhs; rw [hx']
  field_simp

section Geometry

variable {d : ℕ}

def swNormal (β : ℝ) (e w : V d) (σ : ℝ) (U : ℝ) : V d :=
  (σ * sin (U - β)) • e + (-cos (U - β)) • w

def swTangent (β : ℝ) (e w : V d) (σ : ℝ) (U : ℝ) : V d :=
  (σ * cos (U - β)) • e + sin (U - β) • w

def swShift (β : ℝ) (e w : V d) (σ : ℝ) (U : ℝ) : V d :=
  swF β U • swNormal β e w σ U + swFp β U • swTangent β e w σ U

def swRay (β : ℝ) (e w : V d) (u : ℝ) : V d :=
  cos (β - 2 * u) • e + sin (β - 2 * u) • w

@[simp] theorem swNormal_zero (β : ℝ) (e w : V d) (σ : ℝ) :
    swNormal β e w σ β = -w := by simp [swNormal]

@[simp] theorem swShift_zero (β : ℝ) (e w : V d) (σ : ℝ) :
    swShift β e w σ β = 0 := by simp [swShift]

theorem swJump_false (β : ℝ) (e w : V d) (t z : ℝ) :
    swRay β e w (β + z) - swRay β e w t =
      (2 * sin (β + z - t)) • swNormal β e w (-1) (β + z + t) := by
  unfold swRay swNormal
  have he : cos (β - 2 * (β + z)) - cos (β - 2 * t) =
      2 * sin (β + z - t) * (-1 * sin (β + z + t - β)) := by
    have h1 : β - 2 * (β + z) = -(β + 2 * z) := by ring
    have h2 : β + z + t - β = z + t := by ring
    rw [h1, h2, cos_neg]
    have ha : cos (β + 2 * z) = cos (β + z - t) * cos (z + t) - sin (β + z - t) * sin (z + t) := by
      rw [show β + 2 * z = (β + z - t) + (z + t) by ring, cos_add]
    have hb : cos (β - 2 * t) = cos (β + z - t) * cos (z + t) + sin (β + z - t) * sin (z + t) := by
      rw [show β - 2 * t = (β + z - t) - (z + t) by ring, cos_sub]
    rw [ha, hb]; ring
  have hw : sin (β - 2 * (β + z)) - sin (β - 2 * t) =
      2 * sin (β + z - t) * (-cos (β + z + t - β)) := by
    have h1 : β - 2 * (β + z) = -(β + 2 * z) := by ring
    have h2 : β + z + t - β = z + t := by ring
    rw [h1, h2, sin_neg]
    have ha : sin (β + 2 * z) = sin (β + z - t) * cos (z + t) + cos (β + z - t) * sin (z + t) := by
      rw [show β + 2 * z = (β + z - t) + (z + t) by ring, sin_add]
    have hb : sin (β - 2 * t) = sin (β + z - t) * cos (z + t) - cos (β + z - t) * sin (z + t) := by
      rw [show β - 2 * t = (β + z - t) - (z + t) by ring, sin_sub]
    rw [ha, hb]; ring
  rw [smul_add, smul_smul, smul_smul, ← he, ← hw]
  module

theorem swJump_true (β : ℝ) (e w : V d) (t z : ℝ) :
    swRay β e w (β + t) - swRay β e w (-z) =
      (2 * sin (β + t + z)) • swNormal β e w 1 (β + z - t) := by
  unfold swRay swNormal
  have he : cos (β - 2 * (β + t)) - cos (β - 2 * (-z)) =
      2 * sin (β + t + z) * (1 * sin (β + z - t - β)) := by
    have h1 : β - 2 * (β + t) = -(β + 2 * t) := by ring
    have h2 : β + z - t - β = z - t := by ring
    have h3 : β - 2 * (-z) = β + 2 * z := by ring
    rw [h1, h2, h3, cos_neg]
    have ha : cos (β + 2 * t) = cos (β + t + z) * cos (z - t) + sin (β + t + z) * sin (z - t) := by
      rw [show β + 2 * t = (β + t + z) - (z - t) by ring, cos_sub]
    have hb : cos (β + 2 * z) = cos (β + t + z) * cos (z - t) - sin (β + t + z) * sin (z - t) := by
      rw [show β + 2 * z = (β + t + z) + (z - t) by ring, cos_add]
    rw [ha, hb]; ring
  have hw : sin (β - 2 * (β + t)) - sin (β - 2 * (-z)) =
      2 * sin (β + t + z) * (-cos (β + z - t - β)) := by
    have h1 : β - 2 * (β + t) = -(β + 2 * t) := by ring
    have h2 : β + z - t - β = z - t := by ring
    have h3 : β - 2 * (-z) = β + 2 * z := by ring
    rw [h1, h2, h3, sin_neg]
    have ha : sin (β + 2 * t) = sin (β + t + z) * cos (z - t) - cos (β + t + z) * sin (z - t) := by
      rw [show β + 2 * t = (β + t + z) - (z - t) by ring, sin_sub]
    have hb : sin (β + 2 * z) = sin (β + t + z) * cos (z - t) + cos (β + t + z) * sin (z - t) := by
      rw [show β + 2 * z = (β + t + z) + (z - t) by ring, sin_add]
    rw [ha, hb]; ring
  rw [smul_add, smul_smul, smul_smul, ← he, ← hw]
  module

theorem swSupport {e w : V d} (hee : inner ℝ e e = 1) (hww : inner ℝ w w = 1)
    (hew : inner ℝ e w = 0) {σ : ℝ} (hσ : σ ^ 2 = 1) (β U : ℝ) :
    inner ℝ (swNormal β e w σ U) (swShift β e w σ U) = swF β U := by
  have hwe : inner ℝ w e = 0 := by rw [real_inner_comm, hew]
  have hnn : inner ℝ (swNormal β e w σ U) (swNormal β e w σ U) = 1 := by
    simp only [swNormal, inner_add_left, inner_add_right, real_inner_smul_left, inner_smul_right,
      hee, hww, hew, hwe, mul_one, mul_zero, add_zero, zero_add]
    linear_combination sin (U - β) ^ 2 * hσ + sin_sq_add_cos_sq (U - β)
  have hnt : inner ℝ (swNormal β e w σ U) (swTangent β e w σ U) = 0 := by
    simp only [swNormal, swTangent, inner_add_left, inner_add_right, real_inner_smul_left,
      inner_smul_right, hee, hww, hew, hwe, mul_one, mul_zero, add_zero, zero_add]
    linear_combination sin (U - β) * cos (U - β) * hσ
  simp only [swShift, inner_add_right, inner_smul_right, hnn, hnt, mul_one, mul_zero, add_zero]

def swAbsc (β σ U : ℝ) : ℝ := σ * (swF β U * sin (U - β) + swFp β U * cos (U - β))
def swOrd (β U : ℝ) : ℝ := -swF β U * cos (U - β) + swFp β U * sin (U - β)

theorem hasDerivAt_swAbsc (β σ U : ℝ) :
    HasDerivAt (swAbsc β σ) (σ * sin U * cos (U - β)) U := by
  have h1 := (hasDerivAt_swF β U).fun_mul (hasDerivAt_sin_sub β U)
  have h2 := (hasDerivAt_swFp β U).fun_mul (hasDerivAt_cos_sub β U)
  convert (h1.fun_add h2).const_mul σ using 1
  · funext x; unfold swAbsc; ring
  · ring

theorem hasDerivAt_swOrd (β U : ℝ) :
    HasDerivAt (swOrd β) (sin U * sin (U - β)) U := by
  have h1 := (hasDerivAt_swF β U).neg.fun_mul (hasDerivAt_cos_sub β U)
  have h2 := (hasDerivAt_swFp β U).fun_mul (hasDerivAt_sin_sub β U)
  convert h1.fun_add h2 using 1
  · funext x; unfold swOrd; simp
  · simp; ring

theorem swShift_coords {e w : V d} (hee : inner ℝ e e = 1) (hww : inner ℝ w w = 1)
    (hew : inner ℝ e w = 0) (β σ U : ℝ) :
    inner ℝ e (swShift β e w σ U) = swAbsc β σ U ∧
    inner ℝ w (swShift β e w σ U) = swOrd β U := by
  have hwe : inner ℝ w e = 0 := by rw [real_inner_comm, hew]
  constructor <;>
    simp only [swShift, swNormal, swTangent, swAbsc, swOrd, inner_add_right,
      inner_smul_right, hee, hww, hew, hwe] <;> ring

theorem swGraph_exists {β σ : ℝ} (hβ0 : 0 < β) (hβ1 : β < π / 2) (hσ : σ ^ 2 = 1) :
    ∃ r₀ : ℝ, 0 < r₀ ∧
      ∀ δ ∈ Ioo (0 : ℝ) (r₀ / 2), ∃ G : ℝ → ℝ,
        ContDiff ℝ ∞ G ∧ ConvexOn ℝ univ G ∧ G 0 = 0 ∧ deriv G 0 = 0 ∧
        (∀ x, |G x| ≤ |x| * (2 * tan (2 * δ / (sin (β / 2) * cos (β / 2))))) ∧
        ∀ᶠ U in 𝓝 β, G (swAbsc β σ U) = swOrd β U ∧ deriv G (swAbsc β σ U) = σ * tan (U - β) := by
  have hσne : σ ≠ 0 := fun h => by rw [h] at hσ; norm_num at hσ
  have hsin_pos : 0 < sin β := sin_pos_of_pos_of_lt_pi hβ0 (by linarith)
  have hsmooth_absc : ContDiff ℝ ∞ (swAbsc β σ) := by
    unfold swAbsc swF swFp; fun_prop
  have hsmooth_ord : ContDiff ℝ ∞ (swOrd β) := by
    unfold swOrd swF swFp; fun_prop
  have hderiv0 : deriv (swAbsc β σ) β ≠ 0 := by
    rw [(hasDerivAt_swAbsc β σ β).deriv, sub_self, cos_zero, mul_one]
    exact mul_ne_zero hσne hsin_pos.ne'
  have h0 : swAbsc β σ β = 0 := by simp [swAbsc]
  have hstrict := (hsmooth_absc.contDiffAt (x := β)).hasStrictDerivAt (by simp)
  let Ufun := hstrict.localInverse (swAbsc β σ) (deriv (swAbsc β σ) β) β hderiv0
  have hUleft : ∀ᶠ U in 𝓝 β, Ufun (swAbsc β σ U) = U := hstrict.eventually_left_inverse hderiv0
  have hU0 : Ufun 0 = β := by rw [← h0]; exact hUleft.self_of_nhds
  have hUright : ∀ᶠ x in 𝓝 (0 : ℝ), swAbsc β σ (Ufun x) = x := by
    rw [← h0]; exact hstrict.eventually_right_inverse hderiv0
  have hUsmooth : ∀ᶠ x in 𝓝 (0 : ℝ), ContDiffAt ℝ ∞ Ufun x := by
    rw [← h0, ← hstrict.map_nhds_eq hderiv0, eventually_map]
    have hn := ((contDiff_infty_iff_deriv.mp hsmooth_absc).2.continuous.continuousAt).eventually
      (isOpen_ne.mem_nhds hderiv0)
    filter_upwards [hn, eventually_eventually_nhds.mpr hUleft] with t hne het
    have ht := hsmooth_absc.contDiffAt (x := t)
    have de := (ht.differentiableAt (by simp)).hasDerivAt.hasFDerivAt_equiv hne
    have hc := ht.to_localInverse de (by simp)
    exact hc.congr_of_eventuallyEq
      (((ht.hasStrictDerivAt (by simp)).hasStrictFDerivAt_equiv hne).localInverse_unique het)
  have hUcont : ContinuousAt Ufun 0 := hUsmooth.self_of_nhds.continuousAt
  have hUband : ∀ᶠ x in 𝓝 (0 : ℝ), |Ufun x - β| < β / 2 := by
    have h1 : Tendsto (fun x => |Ufun x - β|) (𝓝 0) (𝓝 0) := by
      simpa [hU0] using (hUcont.sub (continuousAt_const (y := β))).abs.tendsto
    exact h1.eventually (gt_mem_nhds (by linarith))
  have hboth := (hUsmooth.and hUright).and hUband
  obtain ⟨r₀, hr₀, hball⟩ := Metric.eventually_nhds_iff.mp hboth
  refine ⟨min r₀ (sin (β / 2) * cos (β / 2) * (β / 4)),
    lt_min hr₀ (by
      have h1 : 0 < sin (β / 2) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
      have h2 : 0 < cos (β / 2) := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
      positivity),
    fun δ hδ => ?_⟩
  have hδ0 : 0 < δ := hδ.1
  have h2δ : 2 * δ < r₀ := by
    have := hδ.2
    linarith [min_le_left r₀ (sin (β / 2) * cos (β / 2) * (β / 4))]
  have h2δb : 2 * δ < sin (β / 2) * cos (β / 2) * (β / 4) := by
    have := hδ.2
    linarith [min_le_right r₀ (sin (β / 2) * cos (β / 2) * (β / 4))]
  have hsin_half : 0 < sin (β / 2) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hcos_half : 0 < cos (β / 2) := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hlow_sin : ∀ x, |x| ≤ 2 * δ → sin (β / 2) ≤ sin (Ufun x) ∧ cos (β / 2) ≤ cos (Ufun x - β) := by
    intro x hx
    have hmem : dist x 0 < r₀ := by rw [dist_zero_right, Real.norm_eq_abs]; linarith
    have hband := (hball hmem).2
    have hlo : β / 2 < Ufun x := by linarith [(abs_lt.mp hband).1]
    have hhi : Ufun x < 3 * β / 2 := by linarith [(abs_lt.mp hband).2]
    constructor
    · by_cases hle : Ufun x ≤ π / 2
      · exact sin_le_sin_of_le_of_le_pi_div_two (by linarith) hle hlo.le
      · have hpi : π - Ufun x ≥ β / 2 := by linarith
        have hpi2 : π - Ufun x ≤ π / 2 := by linarith
        rw [← sin_pi_sub (Ufun x)]
        exact sin_le_sin_of_le_of_le_pi_div_two (by linarith) hpi2 hpi
    · rw [← cos_abs (Ufun x - β)]
      exact cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith) hband.le
  have hq_info : ∀ x, |x| ≤ 2 * δ →
      ContDiffAt ℝ ∞ (fun y => σ * tan (Ufun y - β)) x ∧
      0 < deriv (fun y => σ * tan (Ufun y - β)) x ∧
      HasDerivAt Ufun (σ / (sin (Ufun x) * cos (Ufun x - β))) x := by
    intro x hx
    have hmem : dist x 0 < r₀ := by rw [dist_zero_right, Real.norm_eq_abs]; linarith
    have hUsm : ContDiffAt ℝ ∞ Ufun x := (hball hmem).1.1
    have hcos_pos : 0 < cos (Ufun x - β) := lt_of_lt_of_le hcos_half (hlow_sin x hx).2
    have hsin_u : 0 < sin (Ufun x) := lt_of_lt_of_le hsin_half (hlow_sin x hx).1
    have hU_eq : ∀ᶠ y in 𝓝 x, swAbsc β σ (Ufun y) = y := by
      filter_upwards [Metric.isOpen_ball.mem_nhds (show x ∈ Metric.ball 0 r₀ from hmem)] with y hy
      exact (hball hy).1.2
    have hd_comp : HasDerivAt (fun y => swAbsc β σ (Ufun y))
        (σ * sin (Ufun x) * cos (Ufun x - β) * deriv Ufun x) x :=
      (hasDerivAt_swAbsc β σ (Ufun x)).comp x (hUsm.differentiableAt (by simp)).hasDerivAt
    have hd_id : HasDerivAt (fun y => swAbsc β σ (Ufun y)) 1 x :=
      (hasDerivAt_id' x).congr_of_eventuallyEq hU_eq
    have heq : σ * sin (Ufun x) * cos (Ufun x - β) * deriv Ufun x = 1 := hd_comp.unique hd_id
    have hdU_val : deriv Ufun x = σ / (sin (Ufun x) * cos (Ufun x - β)) := by
      have hden : sin (Ufun x) * cos (Ufun x - β) ≠ 0 := mul_ne_zero hsin_u.ne' hcos_pos.ne'
      rw [eq_div_iff hden]
      have hmul := congrArg (fun z => σ * z) heq
      linear_combination hmul - sin (Ufun x) * cos (Ufun x - β) * deriv Ufun x * hσ
    have hdU : HasDerivAt Ufun (σ / (sin (Ufun x) * cos (Ufun x - β))) x :=
      hdU_val ▸ (hUsm.differentiableAt (by simp)).hasDerivAt
    have hq_sm : ContDiffAt ℝ ∞ (fun y => σ * tan (Ufun y - β)) x := by
      have he : (fun y => σ * tan (Ufun y - β)) = fun y => σ * (sin (Ufun y - β) / cos (Ufun y - β)) := by
        funext y; rw [tan_eq_sin_div_cos]
      rw [he]
      have hsub := hUsm.sub (contDiffAt_const (c := β))
      exact contDiffAt_const.mul ((Real.contDiff_sin.contDiffAt.comp x hsub).div
        (Real.contDiff_cos.contDiffAt.comp x hsub) hcos_pos.ne')
    have hq_deriv : HasDerivAt (fun y => σ * tan (Ufun y - β))
        (1 / (sin (Ufun x) * cos (Ufun x - β) ^ 3)) x := by
      have hdtan := hasDerivAt_tan_of_cos_ne hcos_pos.ne'
      convert ((hdtan.comp x (hdU.sub_const β)).const_mul σ) using 1
      · funext y; rfl
      · field_simp [hsin_u.ne', hcos_pos.ne']
        exact hσ.symm
    refine ⟨hq_sm, ?_, hdU⟩
    rw [hq_deriv.deriv]
    exact div_pos one_pos (mul_pos hsin_u (pow_pos hcos_pos 3))
  let tr := Nine.Wide.trim (-δ) δ δ
  have htr_sm : ContDiff ℝ ∞ tr := Nine.Wide.trim_diff (-δ) δ δ
  have htr_range : ∀ x, |tr x| ≤ 2 * δ := fun x => by
    have hr := Nine.Wide.trim_range (by linarith : -δ ≤ δ) hδ0 x
    rw [abs_le]
    exact ⟨by linarith [hr.1], by linarith [hr.2]⟩
  have htr_rate : ∀ x, deriv tr x ∈ Icc (0 : ℝ) 1 := Nine.Wide.trim_rate (by linarith) hδ0
  have htr_eq : ∀ x, |x| ≤ δ → tr x = x := fun x hx =>
    Nine.Wide.trim_eq hδ0 (abs_le.mp hx)
  let q := fun x => σ * tan (Ufun (tr x) - β)
  have hq_sm : ContDiff ℝ ∞ q := by
    rw [contDiff_iff_contDiffAt]
    intro x
    exact (hq_info (tr x) (htr_range x)).1.comp x htr_sm.contDiffAt
  have hq_deriv_nonneg : ∀ x, 0 ≤ deriv q x := fun x => by
    have h1 := ((hq_info (tr x) (htr_range x)).1.differentiableAt (by simp)).hasDerivAt
    have h2 := (htr_sm.differentiable (by simp) x).hasDerivAt
    have hcomp : HasDerivAt q (deriv (fun y => σ * tan (Ufun y - β)) (tr x) * deriv tr x) x :=
      h1.comp x h2
    rw [hcomp.deriv]
    exact mul_nonneg (hq_info (tr x) (htr_range x)).2.1.le (htr_rate x).1
  have hq_bound : ∀ x, |q x| ≤ 2 * tan (2 * δ / (sin (β / 2) * cos (β / 2))) := by
    intro x
    have htx : |tr x| ≤ 2 * δ := htr_range x
    have hUdiff : |Ufun (tr x) - β| ≤ 2 * δ / (sin (β / 2) * cos (β / 2)) := by
      have hm : ∀ y ∈ Icc (-(2 * δ)) (2 * δ),
          ‖deriv Ufun y‖ ≤ 1 / (sin (β / 2) * cos (β / 2)) := by
        intro y hy
        have hy' : |y| ≤ 2 * δ := abs_le.mpr hy
        rw [(hq_info y hy').2.2.deriv, Real.norm_eq_abs, abs_div,
          show |σ| = 1 by nlinarith [sq_abs σ, abs_nonneg σ, hσ],
          abs_of_pos (mul_pos (lt_of_lt_of_le hsin_half (hlow_sin y hy').1)
            (lt_of_lt_of_le hcos_half (hlow_sin y hy').2))]
        exact one_div_le_one_div_of_le (mul_pos hsin_half hcos_half)
          (mul_le_mul (hlow_sin y hy').1 (hlow_sin y hy').2 hcos_half.le
            (hsin_half.le.trans (hlow_sin y hy').1))
      have hdiff_at : ∀ y ∈ Icc (-(2 * δ)) (2 * δ), DifferentiableAt ℝ Ufun y := fun y hy =>
        (hq_info y (abs_le.mpr hy)).2.2.differentiableAt
      have hmv := (convex_Icc (-(2 * δ)) (2 * δ)).norm_image_sub_le_of_norm_deriv_le
        hdiff_at hm (by constructor <;> linarith : (0 : ℝ) ∈ Icc (-(2 * δ)) (2 * δ))
        (abs_le.mp htx)
      rw [hU0, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at hmv
      calc |Ufun (tr x) - β| ≤ (1 / (sin (β / 2) * cos (β / 2))) * |tr x| := hmv
        _ ≤ (1 / (sin (β / 2) * cos (β / 2))) * (2 * δ) :=
          mul_le_mul_of_nonneg_left htx (by positivity)
        _ = 2 * δ / (sin (β / 2) * cos (β / 2)) := by ring
    have harg_lt : 2 * δ / (sin (β / 2) * cos (β / 2)) < π / 2 := by
      rw [div_lt_iff₀ (mul_pos hsin_half hcos_half)]
      calc 2 * δ < sin (β / 2) * cos (β / 2) * (β / 4) := h2δb
        _ < (π / 2) * (sin (β / 2) * cos (β / 2)) := by
          have : β / 4 < π / 2 := by linarith
          nlinarith [mul_pos hsin_half hcos_half]
    have htan_mono : |tan (Ufun (tr x) - β)| ≤ tan (2 * δ / (sin (β / 2) * cos (β / 2))) := by
      rw [abs_le]
      have hle1 : -(2 * δ / (sin (β / 2) * cos (β / 2))) ≤ Ufun (tr x) - β := (abs_le.mp hUdiff).1
      have hle2 : Ufun (tr x) - β ≤ 2 * δ / (sin (β / 2) * cos (β / 2)) := (abs_le.mp hUdiff).2
      have htan_l := strictMonoOn_tan.monotoneOn
        (show -(2 * δ / (sin (β / 2) * cos (β / 2))) ∈ Ioo (-(π / 2)) (π / 2) by
          constructor <;> linarith [div_nonneg (by linarith : 0 ≤ 2 * δ) (mul_pos hsin_half hcos_half).le])
        (show Ufun (tr x) - β ∈ Ioo (-(π / 2)) (π / 2) by constructor <;> linarith) hle1
      have htan_r := strictMonoOn_tan.monotoneOn
        (show Ufun (tr x) - β ∈ Ioo (-(π / 2)) (π / 2) by constructor <;> linarith)
        (show 2 * δ / (sin (β / 2) * cos (β / 2)) ∈ Ioo (-(π / 2)) (π / 2) by
          constructor <;> linarith [div_nonneg (by linarith : 0 ≤ 2 * δ) (mul_pos hsin_half hcos_half).le]) hle2
      rw [tan_neg] at htan_l
      exact ⟨htan_l, htan_r⟩
    have htan_nn : 0 ≤ tan (2 * δ / (sin (β / 2) * cos (β / 2))) :=
      tan_nonneg_of_nonneg_of_le_pi_div_two
        (div_nonneg (by linarith) (mul_pos hsin_half hcos_half).le) harg_lt.le
    dsimp only [q]
    rw [abs_mul, show |σ| = 1 by nlinarith [sq_abs σ, abs_nonneg σ, hσ], one_mul]
    linarith
  let G := primitive q
  have hG_sm : ContDiff ℝ ∞ G := smooth_primitive hq_sm
  have hG_deriv : deriv G = q := funext fun x => (primitive_deriv hq_sm.continuous x).deriv
  have hG_conv : ConvexOn ℝ univ G :=
    convexOn_of_deriv2_nonneg convex_univ hG_sm.continuous.continuousOn
      (hG_sm.differentiable (by simp)).differentiableOn
      ((contDiff_infty_iff_deriv.mp hG_sm).2.differentiable (by simp)).differentiableOn
      (fun x _ => by
        simp only [Function.iterate_succ, Function.iterate_zero, comp_apply, id_eq, hG_deriv]
        exact hq_deriv_nonneg x)
  have hG0 : G 0 = 0 := by simp [G, primitive]
  have hdG0 : deriv G 0 = 0 := by
    rw [hG_deriv]
    dsimp only [q]
    rw [htr_eq 0 (by simp [hδ0.le]), hU0, sub_self, tan_zero, mul_zero]
  have hG_bnd : ∀ x, |G x| ≤ |x| * (2 * tan (2 * δ / (sin (β / 2) * cos (β / 2)))) := by
    intro x
    have hmv := convex_univ.norm_image_sub_le_of_norm_deriv_le
      (f := G) (fun y _ => hG_sm.differentiable (by simp) y)
      (fun y _ => by rw [hG_deriv, Real.norm_eq_abs]; exact hq_bound y)
      (mem_univ (0 : ℝ)) (mem_univ x)
    rw [hG0, sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at hmv
    linarith
  refine ⟨G, hG_sm, hG_conv, hG0, hdG0, hG_bnd, ?_⟩
  have habsc_tend : Tendsto (swAbsc β σ) (𝓝 β) (𝓝 0) := by
    simpa [h0] using hsmooth_absc.continuous.tendsto β
  have hnear_nhds : ∀ᶠ U in 𝓝 β,
      Ufun (swAbsc β σ U) = U ∧ |swAbsc β σ U| < δ ∧ |U - β| < β / 2 := by
    filter_upwards [hUleft, habsc_tend.eventually (Metric.ball_mem_nhds 0 hδ0),
      Metric.ball_mem_nhds β (show (0 : ℝ) < β / 2 by linarith)] with U h1 h2 h3
    rw [dist_zero_right, Real.norm_eq_abs] at h2
    rw [Metric.mem_ball, Real.dist_eq] at h3
    exact ⟨h1, h2, h3⟩
  obtain ⟨η, hη, hη_sub⟩ := Metric.eventually_nhds_iff.mp hnear_nhds
  have hG_comp : EqOn (G ∘ swAbsc β σ) (swOrd β) (Metric.ball β η) := by
    apply Metric.isOpen_ball.eqOn_of_deriv_eq (convex_ball β η).isPreconnected
      ((hG_sm.comp hsmooth_absc).differentiable (by simp)).differentiableOn
      (hsmooth_ord.differentiable (by simp)).differentiableOn _ (Metric.mem_ball_self hη)
      (by simp [h0, hG0, swOrd])
    intro U hU
    obtain ⟨h1, h2, h3⟩ := hη_sub hU
    have hcos_ne : cos (U - β) ≠ 0 := (cos_pos_of_mem_Ioo ⟨by linarith [(abs_lt.mp h3).1],
      by linarith [(abs_lt.mp h3).2]⟩).ne'
    have hcomp : HasDerivAt (G ∘ swAbsc β σ)
        (q (swAbsc β σ U) * (σ * sin U * cos (U - β))) U :=
      (primitive_deriv hq_sm.continuous (swAbsc β σ U)).comp U (hasDerivAt_swAbsc β σ U)
    rw [hcomp.deriv, (hasDerivAt_swOrd β U).deriv]
    dsimp only [q]
    rw [htr_eq (swAbsc β σ U) h2.le, h1, tan_eq_sin_div_cos]
    field_simp [hcos_ne]
    linear_combination sin U * sin (U - β) * hσ
  filter_upwards [Metric.ball_mem_nhds β hη] with U hU
  obtain ⟨h1, h2, _⟩ := hη_sub hU
  refine ⟨hG_comp hU, ?_⟩
  rw [hG_deriv]
  dsimp only [q]
  rw [htr_eq (swAbsc β σ U) h2.le, h1]

theorem swWall_exists {β σ : ℝ} (hβ0 : 0 < β) (hβ1 : β < π / 2) (hσ : σ ^ 2 = 1)
    {e w Q : V d} (hee : inner ℝ e e = 1) (hww : inner ℝ w w = 1) (hew : inner ℝ e w = 0)
    (pts : Finset (V d)) (h0 : inner ℝ (-w) (0 - Q) < 0)
    (hpts : ∀ p ∈ pts, inner ℝ (-w) (p - Q) < 0) :
    ∃ W : V d → ℝ, ContDiff ℝ ∞ W ∧ ConvexOn ℝ univ W ∧
      W Q = 0 ∧ fderiv ℝ W Q = innerSL ℝ (-w) ∧
      W 0 < 0 ∧ (∀ p ∈ pts, W p < 0) ∧
      ∀ᶠ U in 𝓝 β, ∀ z : V d, inner ℝ e z = 0 → inner ℝ w z = 0 →
        W (Q + swShift β e w σ U + z) = 0 ∧
        fderiv ℝ W (Q + swShift β e w σ U + z) =
          (cos (U - β))⁻¹ • innerSL ℝ (swNormal β e w σ U) := by
  obtain ⟨r₀, hr₀, hGex⟩ := swGraph_exists hβ0 hβ1 hσ
  have hsin_half : 0 < sin (β / 2) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hcos_half : 0 < cos (β / 2) := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  let scale := fun δ : ℝ => 2 * tan (2 * δ / (sin (β / 2) * cos (β / 2)))
  have hscale_lim : Tendsto scale (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun δ : ℝ => 2 * δ / (sin (β / 2) * cos (β / 2))) (𝓝 0) (𝓝 0) := by
      have hc : Continuous (fun δ : ℝ => 2 * δ / (sin (β / 2) * cos (β / 2))) :=
        (continuous_const.mul continuous_id).div_const _
      simpa using hc.tendsto 0
    have h2 : ContinuousAt tan 0 := (hasDerivAt_tan_of_cos_ne (by simp)).continuousAt
    have h3 : Tendsto scale (𝓝 0) (𝓝 0) := by
      have ht : Tendsto (tan ∘ fun δ => 2 * δ / (sin (β / 2) * cos (β / 2))) (𝓝 0) (𝓝 0) := by
        simpa using h2.tendsto.comp h1
      simpa [scale] using ht.const_mul 2
    exact h3.mono_left nhdsWithin_le_nhds
  have hsmall : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      δ ∈ Ioo (0 : ℝ) (r₀ / 2) ∧
      |inner ℝ e (0 - Q)| * scale δ + inner ℝ (-w) (0 - Q) < 0 ∧
      ∀ p ∈ pts, |inner ℝ e (p - Q)| * scale δ + inner ℝ (-w) (p - Q) < 0 := by
    refine (eventually_mem_set.mpr (Ioo_mem_nhdsGT (by linarith : (0 : ℝ) < r₀ / 2))).and ?_
    refine Eventually.and ?_ ?_
    · have h1 := (hscale_lim.const_mul |inner ℝ e (0 - Q)|).add_const (inner ℝ (-w) (0 - Q))
      rw [mul_zero, zero_add] at h1
      exact h1.eventually (gt_mem_nhds h0)
    · rw [eventually_all_finset]
      intro p hp
      have h1 := (hscale_lim.const_mul |inner ℝ e (p - Q)|).add_const (inner ℝ (-w) (p - Q))
      rw [mul_zero, zero_add] at h1
      exact h1.eventually (gt_mem_nhds (hpts p hp))
  obtain ⟨δ, hδ, h0_lt, hpts_lt⟩ := hsmall.exists
  obtain ⟨G, hG_sm, hG_conv, hG0, hdG0, hG_bnd, hG_near⟩ := hGex δ hδ
  let W : V d → ℝ := fun y => G (inner ℝ e (y - Q)) - inner ℝ w (y - Q)
  have hW_sm : ContDiff ℝ ∞ W :=
    (hG_sm.comp ((innerSL ℝ e).contDiff.comp (contDiff_id.sub contDiff_const))).sub
      ((innerSL ℝ w).contDiff.comp (contDiff_id.sub contDiff_const))
  have hW_conv : ConvexOn ℝ univ W := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
    have hlin : a • x + b • y - Q = a • (x - Q) + b • (y - Q) := by
      rw [smul_sub, smul_sub, sub_add_sub_comm, ← add_smul, hab, one_smul]
    dsimp only [W]
    rw [hlin, inner_add_right, inner_smul_right, inner_smul_right,
      inner_add_right, inner_smul_right, inner_smul_right]
    have hgc := hG_conv.2 (mem_univ (inner ℝ e (x - Q))) (mem_univ (inner ℝ e (y - Q))) ha hb hab
    simp only [smul_eq_mul] at hgc ⊢
    linarith
  have hW_fderiv (y : V d) :
      fderiv ℝ W y = deriv G (inner ℝ e (y - Q)) • innerSL ℝ e - innerSL ℝ w := by
    have h1 : HasFDerivAt (fun z => inner ℝ e (z - Q)) (innerSL ℝ e) y := by
      convert (innerSL ℝ e).hasFDerivAt.comp y ((hasFDerivAt_id y).sub_const Q) using 1
      · funext z; rfl
      · ext v; simp
    have h2 : HasFDerivAt (fun z => inner ℝ w (z - Q)) (innerSL ℝ w) y := by
      convert (innerSL ℝ w).hasFDerivAt.comp y ((hasFDerivAt_id y).sub_const Q) using 1
      · funext z; rfl
      · ext v; simp
    have h3 := ((hG_sm.differentiable (by simp) (inner ℝ e (y - Q))).hasDerivAt.comp_hasFDerivAt y h1).sub h2
    exact h3.fderiv
  have hW_le (p : V d) : W p ≤ |inner ℝ e (p - Q)| * scale δ + inner ℝ (-w) (p - Q) := by
    dsimp only [W]
    rw [inner_neg_left]
    linarith [(abs_le.mp (hG_bnd (inner ℝ e (p - Q)))).2]
  refine ⟨W, hW_sm, hW_conv, by simp [W, hG0], ?_,
    lt_of_le_of_lt (hW_le 0) h0_lt, fun p hp => lt_of_le_of_lt (hW_le p) (hpts_lt p hp), ?_⟩
  · rw [hW_fderiv, sub_self, inner_zero_right, hdG0, zero_smul, zero_sub]
    ext v; simp [innerSL_apply_apply]
  · filter_upwards [hG_near,
      Metric.ball_mem_nhds β (show (0 : ℝ) < β / 2 by linarith)] with U hU hUball
    intro z hze hzw
    have hcos_ne : cos (U - β) ≠ 0 := by
      rw [Metric.mem_ball, Real.dist_eq] at hUball
      exact (cos_pos_of_mem_Ioo ⟨by linarith [(abs_lt.mp hUball).1],
        by linarith [(abs_lt.mp hUball).2]⟩).ne'
    have hdiff : Q + swShift β e w σ U + z - Q = swShift β e w σ U + z := by abel
    have hcoords := swShift_coords hee hww hew β σ U
    have he_val : inner ℝ e (Q + swShift β e w σ U + z - Q) = swAbsc β σ U := by
      rw [hdiff, inner_add_right, hze, add_zero, hcoords.1]
    have hw_val : inner ℝ w (Q + swShift β e w σ U + z - Q) = swOrd β U := by
      rw [hdiff, inner_add_right, hzw, add_zero, hcoords.2]
    constructor
    · dsimp only [W]
      rw [he_val, hw_val, hU.1, sub_self]
    · rw [hW_fderiv, he_val, hU.2]
      ext v
      simp only [sub_apply, smul_apply, smul_eq_mul, innerSL_apply_apply,
        swNormal, inner_add_left, real_inner_smul_left, tan_eq_sin_div_cos]
      field_simp [hcos_ne]
      ring

end Geometry

end MinkowskiBilliard.V3
