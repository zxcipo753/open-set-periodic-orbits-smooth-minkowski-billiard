module

public import MinkowskiBilliardLean.V3.RayDerivatives

/-! A tangent line with a residual source intersection can be perturbed to have a transverse one, preserving any open direction condition. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff
namespace MinkowskiBilliard.V3.Chord
open MvPolynomial

variable {d : ℕ} {p g : MvPolynomial (Fin d) ℂ} {x y v : Fin d → ℂ}
  {a : ℂ} {S : Set (Fin d → ℂ)}

abbrev valueAt (p : MvPolynomial (Fin d) ℂ) := fun z => eval z p

theorem regular_residual (hp : Irreducible p) (hx : eval x p = 0)
    (hc : CurvedContact (valueAt g) y v) (ha : a ≠ 0) (he : x = y + a • v)
    (hs : S ∈ 𝓝 v) :
    ∃ z w, Residual (valueAt p) (valueAt g) (z,w) ∧ w ∈ S := by
  obtain ⟨B,hb,hB,-,hh⟩ := contact_lift hc (eval_analytic g y) ha he
  let V := fun z => a⁻¹ • (z-B z)
  have h0 : V x = v := by unfold V; rw [hb,he,add_sub_cancel_left,inv_smul_smul₀ ha]
  have hv : Tendsto V (𝓝 x) (𝓝 v) :=
    ((continuousAt_const (y := a⁻¹)).smul (continuousAt_id.sub hB.continuousAt) :
      ContinuousAt V x).tendsto.mono_right (show 𝓝 (V x) ≤ 𝓝 v by rw [h0])
  have hl : Tendsto (fun z => (B z,V z)) (𝓝 x) (𝓝 (y,v)) :=
    (hB.continuousAt.tendsto.prodMk_nhds hv).mono_right (by rw [hb])
  obtain ⟨z,⟨hz,hr⟩,⟨h₀,h₁⟩,ht,hs'⟩ := ((smooth_near hp hx).and_eventually
    (hh.and ((hl.eventually (hc.near (eval_analytic g y))).and
      (hv.eventually (eventually_mem_set.mpr hs))))).exists
  refine ⟨z,V z,⟨hz,hr,B z,ht h₀ ?_,a,ha,?_⟩,hs'⟩
  · change fderiv ℂ (valueAt g) (B z) (a⁻¹ • (z-B z)) = 0
    rw [map_smul,h₁,smul_zero]
  change z = B z + a • V z
  rw [show V z = _ from rfl,smul_inv_smul₀ ha,add_sub_cancel]

theorem transverse_residual (hp : Irreducible p) (hx : eval x p = 0)
    (hc : CurvedContact (valueAt g) y v) (ha : a ≠ 0) (he : x = y + a • v)
    (hs : S ∈ 𝓝 v) (hv : eval v (topForm p) ≠ 0) :
    ∃ z w b, w ∈ S ∧ b ≠ (0:ℂ) ∧ eval z p = 0 ∧ fderiv ℂ (valueAt p) z w ≠ 0 ∧
      CurvedContact (valueAt g) (z + b • w) w := by
  let D := S ∩ {w | eval w (topForm p) ≠ 0}
  have hn : D ∈ 𝓝 v :=
    inter_mem hs ((eval_smooth (topForm p)).continuous.continuousAt.eventually_ne hv)
  obtain ⟨z,w,hr,hw⟩ := regular_residual hp hx hc ha he (interior_mem_nhds.mpr hn)
  by_contra! hh
  obtain ⟨t,ht⟩ := line_not_zero z (interior_subset hw).2
  apply ht
  refine line_of_persistent (eval_analytic p) (eval_analytic g) isOpen_interior ?_ hr hw t
  rintro u r ⟨hu,-,b,hb,c,hc',e⟩ hd
  change u = b + c • r at e
  by_contra h
  exact hh u r (-c) (interior_subset hd).1 (neg_ne_zero.mpr hc') hu h
    (by rw [e,neg_smul,add_neg_cancel_right]; exact hb)

end MinkowskiBilliard.V3.Chord
