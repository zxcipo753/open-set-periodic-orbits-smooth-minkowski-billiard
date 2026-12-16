module

public import MinkowskiBilliardLean.V3.PhaseFractions

/-! Rational recovery of either endpoint of a chord on a common quadric.
Strict curvature rules out the vanishing quadratic coefficient. -/

@[expose] public section
noncomputable section
open Set Function
open scoped RealInnerProductSpace
namespace MinkowskiBilliard.V3.Chord

variable {d : ℕ} {U : Set (State d)} {S T : State d → State d}
  {X Y W : State d → V d} {Q : Quadric d} {Ω : Set (V d)}

def Directed (Ω : Set (V d)) (x v : V d) : Prop :=
  ∃ g, Defining Ω x g ∧ ∃ t : ℝ, t ≠ 0 ∧ innerSL ℝ v = t • fderiv ℝ g x

theorem Directed.scale {x v w : V d} (hv : Directed Ω x v) (hw : Directed Ω x w)
    (hΩ : Domain Ω) (hp : Positive Ω) (hx : x ∈ frontier Ω)
    {y : V d} (hy : y ∈ frontier Ω) (hne : y ≠ x) :
    ∃ r : ℝ, r ≠ 0 ∧ w = r • v := by
  obtain ⟨f,hf,t,ht,ev⟩ := hv
  obtain ⟨g,hg,u,hu,ew⟩ := hw
  have h₁ := Quadric.strict_normal hΩ hp hx hy hne hf
  have h₂ := Quadric.strict_normal hΩ hp hx hy hne hg
  let b := fderiv ℝ g x (y-x) / fderiv ℝ f x (y-x)
  have hb : b ≠ 0 := div_ne_zero h₂.ne h₁.ne
  have he : fderiv ℝ g x = b • fderiv ℝ f x := by
    apply ContinuousLinearMap.ext
    intro z
    let c := fderiv ℝ f x z / fderiv ℝ f x (y-x)
    have hz : fderiv ℝ f x (z - c • (y-x)) = 0 := by
      rw [map_sub,map_smul,smul_eq_mul,div_mul_cancel₀ _ h₁.ne,sub_self]
    have hz' := hf.tangent hg h₁ hz
    rw [map_sub,map_smul,smul_eq_mul,sub_eq_zero] at hz'
    rw [hz',smul_apply,smul_eq_mul]
    unfold c b
    ring
  refine ⟨u*b/t,div_ne_zero (mul_ne_zero hu hb) ht,Quadric.inner_injective ?_⟩
  rw [ew,he,map_smul,ev,smul_smul,smul_smul,div_mul_cancel₀ _ ht]

theorem other_endpoint (hd : 2 ≤ d) (hΩ : Domain Ω) (hp : Positive Ω)
    {x y v : V d} (hx : Q.Patch Ω x) (hy : Q.Patch Ω y)
    (hn : y ≠ x) {t : ℝ} (ht : t ≠ 0) (he : y - x = t • v) :
    ⟪Q.A v,v⟫ ≠ 0 ∧ y = x + ((-2 * ⟪Q.normal x,v⟫) * ⟪Q.A v,v⟫⁻¹) • v := by
  obtain ⟨g,hg⟩ := hΩ.1.2.2.2 _ hx.1
  obtain ⟨u,hu,eu⟩ := hx.conormal hd hΩ hg
  have hv : ⟪Q.normal x,y-x⟫ ≠ 0 := by
    rw [← innerSL_apply_apply,eu,smul_apply,smul_eq_mul]
    exact mul_ne_zero hu (Quadric.strict_normal hΩ hp hx.1 hy.1 hn hg).ne
  have hh := Q.secant (hy.eq.trans hx.eq.symm)
  have hz := mul_ne_zero (by norm_num : (-2:ℝ) ≠ 0) hv
  rw [← hh,he,map_smul,real_inner_smul_left,real_inner_smul_right] at hz
  have hh' := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hz).2).2
  rw [he,map_smul,real_inner_smul_left,real_inner_smul_right,real_inner_smul_right] at hh
  have ht' : -2 * ⟪Q.normal x,v⟫ = t * ⟪Q.A v,v⟫ := by
    apply mul_left_cancel₀ ht
    rw [hh]
    ring
  exact ⟨hh',by rw [ht',mul_inv_cancel_right₀ hh',← he,add_sub_cancel]⟩

theorem recover (hd : 2 ≤ d) (hΩ : Domain Ω) (hp : Positive Ω)
    (hx : Vector U S X) (hw : Vector U S W)
    (hc : ∀ s ∈ U, Q.Patch Ω (X s) ∧ Q.Patch Ω (Y s) ∧ Y s ≠ X s ∧
      ∃ t : ℝ, t ≠ 0 ∧ Y s - X s = t • W s) : Vector U S Y := by
  have hr (s) (hs : s ∈ U) : ⟪Q.A (W s),W s⟫ ≠ 0 ∧
      Y s = X s + ((-2 * ⟪Q.normal (X s),W s⟫) * ⟪Q.A (W s),W s⟫⁻¹) • W s := by
    obtain ⟨ha,hb,hn,t,ht,he⟩ := hc s hs
    exact other_endpoint hd hΩ hp ha hb hn ht he
  have h₁ := (Scalar.const (-2)).mul ((hx.normal Q).inner hw)
  have h₂ := ((hw.linear Q.A).inner hw).inv (fun s hs => (hr s hs).1)
  intro i
  apply (hx.add (Vector.smul (h₁.mul h₂) hw) i).congr
  intro s hs
  exact congrArg (fun z : V d => z i) (hr s hs).2.symm

end MinkowskiBilliard.V3.Chord
