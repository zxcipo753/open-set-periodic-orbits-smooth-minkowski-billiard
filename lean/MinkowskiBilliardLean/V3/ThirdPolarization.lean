module

public import MinkowskiBilliardLean.V3.ThinWallJet

/-! Polarization of the actual second and third Fréchet derivatives from scalar restrictions. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped ContDiff RealInnerProductSpace
namespace MinkowskiBilliard.V3.Triangle.Isosceles



variable {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
    {L : D → ℝ}

theorem line_at (q : D) (t : ℝ) : HasDerivAt (fun r : ℝ => r • q) q t := by
  simpa only [one_smul] using! (hasDerivAt_id' t).smul_const q

theorem along_deriv {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {g : D → Y} (h : ContDiffAt ℝ ∞ g 0) (q : D) :
    deriv (fun t : ℝ => g (t • q)) =ᶠ[𝓝 0] fun t => fderiv ℝ g (t • q) q := by
  have hp : Tendsto (fun t : ℝ => t • q) (𝓝 0) (𝓝 0) := by
    simpa only [zero_smul] using (lineD q).continuousAt.tendsto
  filter_upwards [hp.eventually ((h.of_le (show (1:ℕ∞ω) ≤ ∞ by simp)).eventually
    (by simp))] with t hh
  exact ((hh.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt
    (f := fun r : ℝ => r • q) t (line_at q t)).deriv

theorem along_apply {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {g : ℝ → D →L[ℝ] Y} (h : ContDiffAt ℝ ∞ g 0) (q : D) :
    deriv (fun t => g t q) =ᶠ[𝓝 0] fun t => deriv g t q := by
  filter_upwards [(h.of_le (show (1:ℕ∞ω) ≤ ∞ by simp)).eventually (by simp)] with t hh
  have he := ((hh.differentiableAt one_ne_zero).hasDerivAt.clm_apply
    (hasDerivAt_const t q)).deriv
  rw [map_zero,add_zero] at he
  exact he

theorem on_line (h : ContDiffAt ℝ ∞ L 0) (q : D) :
    let f := fun t : ℝ => L (t • q)
    deriv (deriv f) 0 = second L q q ∧
    deriv (deriv (deriv f)) 0 = second (fderiv ℝ L) q q q := by
  let p := fun t : ℝ => t • q
  have hp : ContDiffAt ℝ ∞ p 0 := contDiffAt_id.smul contDiffAt_const
  have h0 : p 0 = 0 := zero_smul _ _
  have hs : ContDiffAt ℝ ∞ (fderiv ℝ L) 0 := h.fderiv_right (by simp)
  have ht : ContDiffAt ℝ ∞ (fderiv ℝ (fderiv ℝ L)) 0 := hs.fderiv_right (by simp)
  have hs' : ContDiffAt ℝ ∞ (fderiv ℝ L) (p 0) := by rwa [h0]
  have ht' : ContDiffAt ℝ ∞ (fderiv ℝ (fderiv ℝ L)) (p 0) := by rwa [h0]
  have h₂ : deriv (deriv (L ∘ p)) =ᶠ[𝓝 0] fun t => fderiv ℝ (fderiv ℝ L) (p t) q q := by
    apply (along_deriv h q).deriv.trans
    apply (along_apply (hs'.comp 0 hp) q).trans
    filter_upwards [along_deriv hs q] with t he
    exact DFunLike.congr_fun he q
  have h₃ : deriv (deriv (deriv (L ∘ p))) =ᶠ[𝓝 0] fun t =>
      fderiv ℝ (fderiv ℝ (fderiv ℝ L)) (p t) q q q := by
    apply h₂.deriv.trans
    apply (along_apply ((ht'.comp 0 hp).clm_apply (contDiffAt_const (c := q))) q).trans
    filter_upwards [along_apply (ht'.comp 0 hp) q,along_deriv ht q] with t ha hb
    exact DFunLike.congr_fun (ha.trans (DFunLike.congr_fun hb q)) q
  have he := h₂.eq_of_nhds
  have he' := h₃.eq_of_nhds
  rw [h0] at he he'
  exact ⟨he,he'⟩

theorem swap_last (h : ContDiffAt ℝ ∞ L 0) (x y z : D) :
    second (fderiv ℝ L) x y z = second (fderiv ℝ L) x z y := by
  let H := fderiv ℝ (fderiv ℝ L)
  have hs : ContDiffAt ℝ ∞ (fderiv ℝ L) 0 := h.fderiv_right (by simp)
  have hh : ContDiffAt ℝ ∞ H 0 := hs.fderiv_right (by simp)
  have he : (fun t => H t y z) =ᶠ[𝓝 0] fun t => H t z y := by
    filter_upwards [(h.of_le (show (2:ℕ∞ω) ≤ ∞ by simp)).eventually (by simp)] with t ht
    exact ht.isSymmSndFDerivAt (by simp) y z
  have hd (u v : D) := (((hh.differentiableAt (by simp)).hasFDerivAt.clm_apply
    (hasFDerivAt_const u 0)).clm_apply (hasFDerivAt_const v 0))
  have e := DFunLike.congr_fun ((hd y z).unique ((hd z y).congr_of_eventuallyEq he)) x
  change H 0 y 0 + (H 0 0 + fderiv ℝ H 0 x y) z = H 0 z 0 + (H 0 0 + fderiv ℝ H 0 x z) y at e
  rw [map_zero,map_zero,map_zero,zero_add,zero_add,zero_add,zero_add] at e
  exact e

theorem polarize (h : ContDiffAt ℝ ∞ L 0)
    (hd : ∀ v, second L v = 0 → second (fderiv ℝ L) v v v = 0) :
    ∀ x y z, second L x = 0 → second L y = 0 → second L z = 0 →
      second (fderiv ℝ L) x y z = 0 := by
  intro x y z hx hy hz
  let T := second (fderiv ℝ L)
  have he (v w u : D) : T v w u = T w v u :=
    DFunLike.congr_fun ((show ContDiffAt ℝ ∞ (fderiv ℝ L) 0 from
      h.fderiv_right (by simp)).isSymmSndFDerivAt (by simp) v w) u
  have ht (v w u : D) : T v w u = T v u w := swap_last h v w u
  have e : 6*T x y z = T (x+y+z) (x+y+z) (x+y+z) -
      T (x+y) (x+y) (x+y) - T (x+z) (x+z) (x+z) - T (y+z) (y+z) (y+z) +
      T x x x + T y y y + T z z z := by
    simp only [map_add,add_apply]
    linarith only [he x y z,ht x z y,he z x y,ht z y x,ht y z x]
  unfold T at e
  rw [hd _ (by simp [hx,hy,hz]),hd _ (by simp [hx,hy]),hd _ (by simp [hx,hz]),
    hd _ (by simp [hy,hz]),hd _ hx,hd _ hy,hd _ hz] at e
  linarith

end MinkowskiBilliard.V3.Triangle.Isosceles
