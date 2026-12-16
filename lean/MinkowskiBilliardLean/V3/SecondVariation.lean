module

public import MinkowskiBilliardLean.V3.LowerReturn

/-! Second variation of the perimeter in arbitrary wall coordinates. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff RealInnerProductSpace
namespace MinkowskiBilliard.V3.Triangle

section Calculus
variable {E Y Z : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]

theorem second_at_comp {p : E → Y} {f : Y → Z}
    (hp : ContDiffAt ℝ ∞ p 0) (hf : ContDiffAt ℝ ∞ f (p 0)) (v w : E) :
    second (f ∘ p) v w = fderiv ℝ f (p 0) (second p v w) +
      fderiv ℝ (fderiv ℝ f) (p 0) (fderiv ℝ p 0 v) (fderiv ℝ p 0 w) := by
  have hg : ContDiffAt ℝ ∞ (fderiv ℝ f) (p 0) := hf.fderiv_right (by simp)
  have hh : ContDiffAt ℝ ∞ (fderiv ℝ p) 0 := hp.fderiv_right (by simp)
  have he : fderiv ℝ (f ∘ p) =ᶠ[𝓝 0] fun y => (fderiv ℝ f (p y)).comp (fderiv ℝ p y) := by
    filter_upwards [(hp.of_le (show (1:ℕ∞ω) ≤ ∞ by simp)).eventually (by simp),
      hp.continuousAt.eventually ((hf.of_le (show (1:ℕ∞ω) ≤ ∞ by simp)).eventually (by simp))]
      with y h h'
    exact fderiv_comp _ (h'.differentiableAt (by simp)) (h.differentiableAt (by simp))
  have hd := ((hg.differentiableAt (by simp)).hasFDerivAt.comp 0
    (hp.differentiableAt (by simp)).hasFDerivAt).clm_comp
      (hh.differentiableAt (by simp)).hasFDerivAt
  rw [second,(hd.congr_of_eventuallyEq he).fderiv]
  rfl

theorem second_add {f g : E → Y} (hf : ContDiffAt ℝ ∞ f 0) (hg : ContDiffAt ℝ ∞ g 0) :
    second (fun x => f x + g x) = second f + second g := by
  have he : fderiv ℝ (fun x => f x + g x) =ᶠ[𝓝 0] fderiv ℝ f + fderiv ℝ g := by
    filter_upwards [(hf.of_le (show (1:ℕ∞ω) ≤ ∞ by simp)).eventually (by simp),
      (hg.of_le (show (1:ℕ∞ω) ≤ ∞ by simp)).eventually (by simp)] with x h k
    exact (h.differentiableAt one_ne_zero).hasFDerivAt.add
      (k.differentiableAt one_ne_zero).hasFDerivAt |>.fderiv
  exact ((((hf.fderiv_right (m := 1) (by simp)).differentiableAt one_ne_zero).hasFDerivAt.add
    ((hg.fderiv_right (m := 1) (by simp)).differentiableAt one_ne_zero).hasFDerivAt
    ).congr_of_eventuallyEq he).fderiv

theorem second_sub {f g : E → Y} (hf : ContDiffAt ℝ ∞ f 0) (hg : ContDiffAt ℝ ∞ g 0) :
    second (fun x => f x - g x) = second f - second g := by
  have he : fderiv ℝ (fun x => f x - g x) =ᶠ[𝓝 0] fderiv ℝ f - fderiv ℝ g := by
    filter_upwards [(hf.of_le (show (1:ℕ∞ω) ≤ ∞ by simp)).eventually (by simp),
      (hg.of_le (show (1:ℕ∞ω) ≤ ∞ by simp)).eventually (by simp)] with x h k
    exact (h.differentiableAt one_ne_zero).hasFDerivAt.sub
      (k.differentiableAt one_ne_zero).hasFDerivAt |>.fderiv
  exact ((((hf.fderiv_right (m := 1) (by simp)).differentiableAt one_ne_zero).hasFDerivAt.sub
    ((hg.fderiv_right (m := 1) (by simp)).differentiableAt one_ne_zero).hasFDerivAt
    ).congr_of_eventuallyEq he).fderiv

end Calculus

variable {d : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def edgeForm (F : Gauge d) (x u v w : V d) :=
  momentum F x w + fderiv ℝ (momentum F) x u v

theorem edge_variation {F : Gauge d} (hF : SmoothNorm F) {X Y : E → V d}
    (hx : ContDiffAt ℝ ∞ X 0) (hy : ContDiffAt ℝ ∞ Y 0) (hne : Y 0 - X 0 ≠ 0)
    (u v : E) :
    second (fun p => F (Y p - X p)) u v = edgeForm F (Y 0 - X 0)
      (fderiv ℝ Y 0 u - fderiv ℝ X 0 u) (fderiv ℝ Y 0 v - fderiv ℝ X 0 v)
      (second Y u v - second X u v) := by
  have hh := second_at_comp (hy.sub hx) (hF.2.2 _ hne).1 u v
  have hd := ((hy.differentiableAt (by simp)).hasFDerivAt.sub
    (hx.differentiableAt (by simp)).hasFDerivAt).fderiv
  change fderiv ℝ (fun x => Y x - X x) 0 = _ at hd
  simp only [second_sub hy hx,hd,sub_apply] at hh
  exact hh

end MinkowskiBilliard.V3.Triangle
