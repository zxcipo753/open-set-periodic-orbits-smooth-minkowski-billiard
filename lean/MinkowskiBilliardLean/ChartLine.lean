module

public import MinkowskiBilliardLean.ChartExtend

/-! Restrict a multidimensional perspective to a flight line by an actual scalar projective coordinate. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff
namespace MinkowskiBilliard

namespace Caps
open Real Smoothing

variable {d : ℕ} {x v : V d} {f g : V d → ℝ}


variable {L : V d →L[ℝ] ℝ} {T : V d →L[ℝ] V d} {H : V d → ℝ}

def coord (L : V d →L[ℝ] ℝ) (T : V d →L[ℝ] V d) (x : V d) := (L x)⁻¹ • T x

def liftChart (L : V d →L[ℝ] ℝ) (T : V d →L[ℝ] V d) (H : V d → ℝ) (x : V d) :=
  L x * H (coord L T x)

theorem Strong.smooth (h : Strong H) : ContDiff ℝ ∞ H :=
  contDiff_iff_contDiffAt.mpr fun x => (h x).2.1

theorem Strong.line (h : Strong H) (x : V d) (hv : v ≠ 0) :
    StrongProfile (fun t : ℝ => H (x + t • v)) := by
  refine ⟨h.smooth.comp (f := fun t : ℝ => x+t • v) (by fun_prop),fun t => ⟨(h _).1,?_⟩⟩
  rw [(dd_line (h _).2.1).deriv]
  exact (h _).2.2 v hv

theorem coord_smooth (T : V d →L[ℝ] V d) (hl : L x ≠ 0) : ContDiffAt ℝ ∞ (coord L T) x :=
  (L.contDiff.contDiffAt.inv hl).fun_smul T.contDiff.contDiffAt

theorem Strong.lift (h : Strong H) (T : V d →L[ℝ] V d) (hl : L x ≠ 0) :
    ContDiffAt ℝ ∞ (liftChart L T H) x :=
  L.contDiff.contDiffAt.mul (h.smooth.contDiffAt.comp x (coord_smooth T hl))

theorem coord_line (hl : L x ≠ 0) (T : V d →L[ℝ] V d) (v : V d) {t : ℝ}
    (ht : L (x+t • v) ≠ 0) :
    coord L T (x+t • v) = coord L T x + (t/L (x+t • v)) • (T v - L v • coord L T x) := by
  apply smul_right_injective (M := V d) ht
  beta_reduce
  rw [coord,smul_inv_smul₀ ht,smul_add,smul_smul,mul_div_cancel₀ _ ht]
  rw [map_add,map_smul,map_add,map_smul,smul_eq_mul,add_smul,
    show L x • coord L T x = T x from smul_inv_smul₀ hl (T x)]
  module

theorem Strong.restrict (h : Strong H) (hl : L x ≠ 0) (T : V d →L[ℝ] V d) (v : V d) :
    ∃ (R : V d →L[ℝ] ℝ) (G : ℝ → ℝ), StrongProfile G ∧ R x = 0 ∧
      (L v = 0 → R v = 0 → T v = 0) ∧
      (fun t : ℝ => liftChart L T H (x+t • v)) =ᶠ[𝓝 0]
        (fun t : ℝ => liftProfile L R G (x+t • v)) := by
  let y := coord L T x
  let z := T v - L v • y
  have hx : L (x+(0:ℝ) • v) ≠ 0 := by simpa
  have he : ∀ᶠ t in 𝓝 (0:ℝ), L (x+t • v) ≠ 0 :=
    (L.continuous.continuousAt.comp (line_hasDerivAt x v 0).continuousAt).eventually_ne hx
  by_cases hz : z = 0
  · refine ⟨0,fun t => H y*circ t,scaled_circ _ (h y).1,rfl,?_,?_⟩
    · intro hv _
      simpa [z,hv] using hz
    · filter_upwards [he] with t ht
      simp only [liftChart,coord_line hl T v ht,liftProfile,ratio,zero_apply,zero_div,circ_at_zero,
        mul_one,show T v - L v • coord L T x = 0 from hz,smul_zero,add_zero,y]
  let B := (‖z‖^2)⁻¹ • innerSL ℝ z
  let R := B.comp (T - L.smulRight y)
  have rx : R x = 0 := by
    change B (T x - L x • y) = 0
    rw [show L x • y = T x from smul_inv_smul₀ hl (T x),sub_self,map_zero]
  have rv : R v = 1 := by
    change B z = 1
    rw [show B = (‖z‖^2)⁻¹ • innerSL ℝ z from rfl,smul_apply,smul_eq_mul,
      innerSL_apply_apply,real_inner_self_eq_norm_sq,inv_mul_cancel₀ (pow_ne_zero _ (norm_ne_zero_iff.mpr hz))]
  refine ⟨R,fun t => H (y+t • z),h.line y hz,rx,fun _ he => False.elim (one_ne_zero (rv.symm.trans he)),?_⟩
  filter_upwards [he] with t ht
  rw [liftChart,coord_line hl T v ht,liftProfile,ratio,map_add R,map_smul R,rx,rv,smul_eq_mul,
    mul_one,zero_add]

theorem hessian_line_eq (hf : ContDiffAt ℝ ∞ f x) (hg : ContDiffAt ℝ ∞ g x)
    (he : (fun t : ℝ => f (x+t • v)) =ᶠ[𝓝 0] (fun t : ℝ => g (x+t • v))) :
    hessianDiag f x v = hessianDiag g x v := by
  rw [← line_second hf,← line_second hg,he.deriv.deriv_eq]

end Caps
end MinkowskiBilliard
