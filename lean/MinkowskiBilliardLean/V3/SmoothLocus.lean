module

public import MinkowskiBilliardLean.V3.NearbyRoots

/-! Local polynomial density at arbitrary points of an irreducible complex hypersurface. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff
namespace MinkowskiBilliard.V3.Chord
open MvPolynomial

variable {σ : Type} [DecidableEq σ] {i : σ} {v : σ → ℂ}

def shear (i : σ) (a z : σ → ℂ) := z + z i • a

def shearing (i : σ) (a : σ → ℂ) :=
  aeval (R := ℂ) (fun j => X j + X i * C (a j))

omit [DecidableEq σ] in
theorem eval_shear (i : σ) (a z : σ → ℂ) (p : MvPolynomial σ ℂ) :
    eval z (shearing i a p) = eval (shear i a z) p := by
  rw [shearing,substitute_eval]
  simp [shear,Pi.add_def,Pi.smul_def]

omit [DecidableEq σ] in
theorem undo_shear (i : σ) (a b : σ → ℂ) (h : a + (1+a i) • b = 0) (z : σ → ℂ) :
    shear i b (shear i a z) = z := by
  unfold shear
  rw [Pi.add_apply,Pi.smul_apply,smul_eq_mul,show z i + z i * a i = z i * (1+a i) by ring,
    mul_smul,add_assoc,← smul_add,h,smul_zero,add_zero]

omit [DecidableEq σ] in
theorem shear_comp (i : σ) (a b : σ → ℂ) (h : a + (1+a i) • b = 0) :
    (shearing i a).comp (shearing i b) = AlgHom.id ℂ _ := by
  apply AlgHom.ext
  intro p
  apply MvPolynomial.funext
  intro z
  rw [AlgHom.comp_apply,eval_shear,eval_shear,undo_shear i a b h,AlgHom.id_apply]

theorem align_direction (hi : v i ≠ 0) :
    ∃ (e : MvPolynomial σ ℂ ≃ₐ[ℂ] MvPolynomial σ ℂ) (S : (σ → ℂ) → σ → ℂ),
      (∀ z p, eval z (e p) = eval (S z) p) ∧ Surjective S ∧ Continuous S ∧
      ∀ z (t : ℂ), S (z+t • Pi.single i 1) = S z + t • v := by
  let a := v - Pi.single i 1
  let b := (-(v i)⁻¹) • a
  have ha : 1 + a i = v i := by simp [a]
  have h : a + (1+a i) • b = 0 := by
    rw [ha,show b = _ from rfl,smul_smul,mul_neg,mul_inv_cancel₀ hi,neg_smul,one_smul,add_neg_cancel]
  have k : b + (1+b i) • a = 0 := by
    have hb : 1 + b i = (v i)⁻¹ := by
      simp only [b,Pi.smul_apply,smul_eq_mul,a,Pi.sub_apply,Pi.single_eq_same]
      field_simp
      ring
    rw [hb]
    simp [b]
  refine ⟨AlgEquiv.ofAlgHom _ _ (shear_comp i a b h) (shear_comp i b a k),
    shear i a,fun z p => eval_shear i a z p,fun z => ⟨_,undo_shear i b a k z⟩,?_,?_⟩
  · exact continuous_id.add ((continuous_apply i).smul continuous_const)
  intro z t
  simp only [shear,Pi.add_apply,Pi.smul_apply,Pi.single_eq_same,smul_eq_mul,mul_one,a]
  module

variable [Fintype σ] {p q : MvPolynomial σ ℂ} {x : σ → ℂ}

omit [DecidableEq σ] in
theorem local_dvd (hp : Irreducible p) (hx : eval x p = 0)
    (hh : ∀ᶠ z in 𝓝 x, eval z p = 0 → eval z q = 0) : p ∣ q := by
  classical
  obtain ⟨w,hw,hw'⟩ := top_direction hp.ne_zero hx
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hw'
  obtain ⟨e,S,ev,hs,hc,he⟩ := align_direction (v := w) (i := j) hj
  obtain ⟨z,rfl⟩ := hs x
  suffices h : e p ∣ e q by simpa using map_dvd e.symm h
  apply projection_dvd (i := j) ((MulEquiv.irreducible_iff e).mpr hp)
  · obtain ⟨t,ht⟩ := line_not_zero (S z) hw
    refine ⟨z+t • Pi.single j 1,z,drop_shift (RingHom.id ℂ) j z t,?_⟩
    rwa [ev,ev,he,hx]
  intro r hr
  let W := {y | eval y p = 0 → eval y q = 0}
  obtain ⟨u,hu,t,ht,ht'⟩ := ((dense_box (RingHom.id ℂ) (x := z) hr).and_eventually
    (hc.continuousAt.eventually (roots_near hx hw (W := W) hh))).exists
  refine ⟨u+t • Pi.single j 1,by rwa [ev,he],by rw [ev,he]; exact ht ht',?_⟩
  exact (show dropCoord j (u+t • Pi.single j 1) = dropCoord j u from
    drop_shift (RingHom.id ℂ) j u t) ▸ (show eval (dropCoord j u) r ≠ 0 from hu)

theorem smooth_near {d : ℕ} {p : MvPolynomial (Fin d) ℂ} {x : Fin d → ℂ}
    (hp : Irreducible p) (hx : eval x p = 0) :
    ∃ᶠ z in 𝓝 x, eval z p = 0 ∧ fderiv ℂ (fun y => eval y p) z ≠ 0 := by
  obtain ⟨j,hj⟩ := nonzero_partial hp.ne_zero hx
  intro hn
  apply (partial_degree hj).not_ge
  apply totalDegree_le_of_dvd_of_isDomain _ hj
  apply local_dvd hp hx
  filter_upwards [hn] with z hz he
  have h0 := not_ne_iff.mp (fun h => hz ⟨he,h⟩)
  rw [← eval_partial,h0]
  rfl

end MinkowskiBilliard.V3.Chord
