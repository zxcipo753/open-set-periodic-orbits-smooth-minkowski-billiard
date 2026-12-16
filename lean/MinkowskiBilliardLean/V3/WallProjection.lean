module

public import MinkowskiBilliardLean.V3.PrimePatch
public import MinkowskiBilliardLean.V3.SectionCharts

/-! A real open piece of any smooth wall projects densely in a suitable
coordinate direction. Thus any irreducible polynomial relation on this
piece generates its entire complex vanishing ideal. -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace MinkowskiBilliard.V3.Chord
open MvPolynomial

variable {d : ℕ} {Ω A : Set (V d)} {x : V d}

def RichProjection (A : Set (V d)) (i : Fin d) :=
  ∀ r : MvPolynomial (Rest i) ℂ, r ≠ 0 → ∃ y ∈ A, eval (dropCoord i (complexPoint y)) r ≠ 0

theorem rich_projection (hΩ : Table Ω) (hx : x ∈ frontier Ω)
    (h : ∀ᶠ y in 𝓝 x, y ∈ frontier Ω → y ∈ A) :
    ∃ i, RichProjection A i := by
  obtain ⟨g,hg⟩ := hΩ.2.2.2 x hx
  let B := EuclideanSpace.basisFun (Fin d) ℝ
  obtain ⟨i,hi⟩ : ∃ i, fderiv ℝ g x (B i) ≠ 0 := by
    by_contra! hn
    apply hg.2.1
    ext w
    have e := congrArg (fderiv ℝ g x) (B.sum_repr w)
    simp only [map_sum,map_smul,hn,smul_zero,Finset.sum_const_zero] at e
    exact e.symm
  refine ⟨i,fun r hr => ?_⟩
  let W := {y | g y = 0 → y ∈ A}
  have hw : W ∈ 𝓝 x := by
    filter_upwards [h,Defining.frontier_iff hg] with y hy he hz
    exact hy (he.mpr hz)
  have hp := project_near hg.2.2.self_of_nhds.1 hg.1 hi hw
  have ht : Tendsto (WithLp.toLp 2 : (Fin d → ℝ) → V d)
      (𝓝 (fun j => x j)) (𝓝 x) :=
    (PiLp.continuous_toLp 2 (fun _ : Fin d => ℝ)).tendsto _
  obtain ⟨z,hz,t,hw',he⟩ := ((dense_box (algebraMap ℝ ℂ) hr).and_eventually
    (ht.eventually hp)).exists
  refine ⟨_,hw' he,?_⟩
  have he' : dropCoord i (complexPoint (WithLp.toLp 2 z + t • B i)) =
      dropCoord i ((algebraMap ℝ ℂ) ∘ z) := by
    ext j
    simp [dropCoord,complexPoint,B,EuclideanSpace.basisFun_apply,j.2]
  rwa [he']

theorem RichProjection.ideal {i : Fin d} (ha : RichProjection A i)
    {p : MvPolynomial (Fin d) ℂ} (hp : Irreducible p)
    (he : ∀ y ∈ A, eval (complexPoint y) p = 0) (q : MvPolynomial (Fin d) ℂ) :
    (∀ y ∈ A, eval (complexPoint y) q = 0) ↔ p ∣ q := by
  constructor
  · intro hq
    apply projection_dvd (i := i) hp
    · by_contra! hn
      let t : Fin d → MvPolynomial (Rest i) ℂ := fun j =>
        if e : j = i then 0 else X ⟨j,e⟩
      have et (v : Fin d → ℂ) : eval (dropCoord i v) (aeval t p) = eval v p := by
        rw [substitute_eval]
        apply hn
        ext j
        simp [dropCoord,t,j.2]
      have hz : aeval t p = 0 := by
        by_contra hh
        obtain ⟨y,hy,hy'⟩ := ha _ hh
        exact hy' ((et _).trans (he y hy))
      apply hp.ne_zero
      apply MvPolynomial.funext
      intro v
      rw [← et,hz,map_zero,map_zero]
    intro r hr
    obtain ⟨y,hy,hy'⟩ := ha _ hr
    exact ⟨_,he y hy,hq y hy,hy'⟩
  rintro ⟨m,rfl⟩ y hy
  rw [map_mul,he y hy,zero_mul]

end MinkowskiBilliard.V3.Chord
